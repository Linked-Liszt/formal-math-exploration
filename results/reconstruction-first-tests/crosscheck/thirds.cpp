// Three-colour integer moment sieve. Input maps are derived by lattice.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Map{
    int rows=0;
    array<int,9> mod{};
    int col[90][9]{};
    void read(istream &in,int n){
        in>>rows;
        for(int j=0;j<rows;++j){
            in>>mod[j];
            for(int i=0;i<n;++i)in>>col[i][j];
        }
    }
    U key(const array<int,9> &v)const{
        U key=0;
        for(int j=0;j<rows;++j){
            int r=v[j]%mod[j]; if(r<0)r+=mod[j];
            key=key*mod[j]+r;
        }
        return key;
    }
};
struct Half{unsigned self,opposite; array<int,9> cross; U fp;};
U weight[90];
vector<Half> make(const Map&self,const Map&cross,const vector<int>&positions,int fixed){
    vector<Half> halves;
    auto visit=[&](auto&&rec,int j,array<int,9>a,array<int,9>b,U h)->void{
        if(j<0){
            auto opp=a;for(int &z:opp)z=-z;
            halves.push_back({(unsigned)self.key(a),(unsigned)self.key(opp),b,h});
            return;
        }
        int i=positions[j];
        for(int d=0;d<=2;++d){
            int v=d==2?-1:d;
            auto c=a,e=b;
            for(int t=0;t<self.rows;++t)c[t]+=v*self.col[i][t];
            for(int t=0;t<cross.rows;++t)e[t]+=v*cross.col[i][t];
            if(i!=0||v==fixed)rec(rec,j-1,c,e,h+v*weight[i]);
        }
    };
    visit(visit,positions.size()-1,{},{},0);
    return halves;
}
struct Record{U key,fp,code;};
static_assert(sizeof(Record)==24);
U mix(U x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
template<class T>void emit(ostream &out,const T &v){out.write((const char*)&v,sizeof v);}
template<class T>vector<T> load(const filesystem::path &p){
    size_t size=filesystem::file_size(p);assert(size%sizeof(T)==0);
    vector<T> v(size/sizeof(T));ifstream in(p,ios::binary);
    if(size){in.read((char*)v.data(),size);assert(in);}
    return v;
}
int main(int argc,char**argv){
    int n=stoi(argv[1]),k=stoi(argv[2]);ifstream in(argv[3]);Map maps[4];
    for(auto&m:maps)m.read(in,n);
    // An additive projection is only a necessary equality. Literal moments follow each hit.
    U c[10]={1},seed=1234567;array<U,10> h{};
    for(auto &v:h){seed=seed*6364136223846793005ull+1; v=seed^(seed>>29);}
    for(int i=0;i<n;++i){
        for(int j=0;j<k;++j)weight[i]+=h[j]*c[j];
        for(int j=k-1;j>0;--j)c[j]+=c[j-1];
    }
    filesystem::path dir=argv[4]; filesystem::create_directories(dir);
    string phase=argv[5];
    if(phase=="join"){
        int shard=stoi(argv[6]);
        auto a=load<Record>(dir/("0-"+to_string(shard)));
        auto b=load<Record>(dir/("1-"+to_string(shard)));
        auto order=[](Record u,Record v){return u.key<v.key;};
        sort(a.begin(),a.end(),order);sort(b.begin(),b.end(),order);
        // Prescreen by 32 low bits. A later pass checks the entire fingerprint.
        auto bits=load<U>(dir/"bits");
        size_t i=0,j=0;U comparisons=0,hits=0;
        ofstream out(dir/("hit-"+to_string(shard)+".part"),ios::binary);
        while(i<a.size()&&j<b.size()){
            if(a[i].key<b[j].key){++i;continue;}if(a[i].key>b[j].key){++j;continue;}
            size_t ii=i+1,jj=j+1;
            while(ii<a.size()&&a[ii].key==a[i].key)++ii;
            while(jj<b.size()&&b[jj].key==b[j].key)++jj;
            for(size_t x=i;x<ii;++x)for(size_t y=j;y<jj;++y){
                U fp=0-a[x].fp-b[y].fp;uint32_t z=fp;
                if(bits[z>>6]>>(z%64)&1){emit(out,Record{fp,a[x].code,b[y].code});++hits;}
                ++comparisons;
            }
            i=ii;j=jj;
        }
        out.close();filesystem::rename(dir/("hit-"+to_string(shard)+".part"),dir/("hit-"+to_string(shard)));
        cout<<shard<<" joined "<<comparisons<<" passed "<<hits<<endl;return 0;
    }
    if(phase=="filter"){
        // Repartition the surviving partials by the same prefix as colour 2.
        array<ofstream,128> files;
        for(int j=0;j<128;++j)files[j].open(dir/("want-"+to_string(j)),ios::binary);
        for(int j=0;j<128;++j)for(auto v:load<Record>(dir/("hit-"+to_string(j))))emit(files[v.key>>57],v);
        return 0;
    }
    if(phase=="finish"){
        for(int j=0;j<128;++j){
            auto cands=load<Record>(dir/("want-"+to_string(j)));
            auto last=load<array<U,2>>(dir/("2-"+to_string(j)));
            sort(last.begin(),last.end());
            for(auto v:cands){
                auto it=lower_bound(last.begin(),last.end(),array<U,2>{v.key,0});
                for(;it!=last.end()&&(*it)[0]==v.key;++it){
                    array<U,3> codes={v.fp,v.code,(*it)[1]};
                    vector<int> signs(n);
                    for(int t=0;t<n;++t){
                        int digit=codes[t%3]%3;codes[t%3]/=3;signs[t]=digit==2?-1:digit;
                    }
                    array<int64_t,10> sums{},bin{};bin[0]=1;
                    for(int i=0;i<n;++i){
                        for(int l=0;l<k;++l)sums[l]+=signs[i]*bin[l];
                        for(int l=k-1;l>0;--l)bin[l]+=bin[l-1];
                    }
                    if(all_of(sums.begin(),sums.end(),[](auto x){return x==0;})){
                        for(int v:signs)cout<<(v==1?'+':v==-1?'-':'.');cout<<'\n';
                    }
                }
            }
        }
        return 0;
    }
    int r=stoi(phase);
    {
        vector<int>pos;
        for(int i=r;i<n;i+=3)pos.push_back(i);
        int mid=pos.size()/2;
        auto a=make(maps[r],maps[3],{pos.begin(),pos.begin()+mid},1);
        auto b=make(maps[r],maps[3],{pos.begin()+mid,pos.end()},1);
        size_t bins=1;for(int j=0;j<maps[r].rows;++j)bins*=maps[r].mod[j];
        vector<vector<unsigned>> by(bins); for(unsigned i=0;i<a.size();++i)by[a[i].self].push_back(i);
        U count=0;for(auto &v:b)count+=by[v.opposite].size();
        cout<<r<<" count "<<count<<endl;
        array<ofstream,128> files;
        for(int j=0;j<128;++j)files[j].open(dir/(to_string(r)+"-"+to_string(j)+".part"),ios::binary);
        vector<U> bits;
        if(r==2)bits.resize(1u<<26);
        U factor=1;for(int j=0;j<mid;++j)factor*=3;
        for(auto &v:a)for(int j=0;j<maps[3].rows;++j){int m=maps[3].mod[j];v.cross[j]=(v.cross[j]%m+m)%m;}
        for(size_t t=0;t<b.size();++t){
            auto v=b[t];
            for(int j=0;j<maps[3].rows;++j){int m=maps[3].mod[j];v.cross[j]=(v.cross[j]%m+m)%m;}
            for(auto i:by[v.opposite]){
                U code=t*factor+(r==0?3ull*i+1:i),fp=a[i].fp+v.fp;
                if(r==2){
                    emit(files[fp>>57],array<U,2>{fp,code});
                    uint32_t z=fp; bits[z>>6]|=1ULL<<(z%64);continue;
                }
                U key=0;for(int j=0;j<maps[3].rows;++j){
                    int m=maps[3].mod[j],val=v.cross[j]+a[i].cross[j];
                    if(val>=m)val-=m;if(r==1&&val)val=m-val;
                    key=key*m+val;
                }
                emit(files[mix(key)%128],Record{key,fp,code});
            }
        }
        if(r==2){ofstream out(dir/"bits",ios::binary);out.write((char*)bits.data(),bits.size()*sizeof(U));assert(out);}
        for(int j=0;j<128;++j){
            files[j].close();assert(files[j]);auto p=dir/(to_string(r)+"-"+to_string(j));
            filesystem::rename(p.string()+".part",p);
        }
    }
}
