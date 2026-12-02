// Independent real-gap cover. Compile with C++20, keep assertions enabled.
// Memory: primarily the cache of nontrivial specialization bases (<6 GiB).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Ray=array<int,8>;       // Nonnegative gap parameters of the reference
using Basis=vector<Ray>;      // Extreme rays, possibly dependent
using Bits=uint64_t;
using Points=vector<int>;    // Indices into the list of candidate coordinates
int n,dim,full,width,required,limit,first_piece=-1;
bool circle;
vector<int> masks,edges,reference_sites;
vector<int> id(256,-1);
long long walks=0,bases=0;
int maximum=0;
set<Basis> seen;

int coord(int mask){
    if(id[mask]<0){id[mask]=masks.size(); masks.push_back(mask);}
    return id[mask];
}
Bits bit(int i){return Bits(1)<<i;}
int supp(const Ray& r){
    int mask=0;
    for(int i=0;i<dim;i++)if(r[i])mask|=1<<i;
    return mask;
}
struct GapCone{
    Basis rays;
    vector<int> supports;
    vector<array<int,80>> value;
    explicit GapCone(Basis b):rays(move(b)){
        for(auto r:rays){
            supports.push_back(supp(r));
            array<int,80> row{};
            // Convert slack coordinates to physical gaps. The last outer
            // gap >= first on the line, and gap zero is shortest on a circle.
            if(circle){for(int i=1;i<dim;i++)r[i]+=r[0];}
            else r[dim-1]+=r[0];
            for(size_t p=0;p<masks.size();p++)
                for(int m=masks[p];m;m&=m-1)row[p]+=r[countr_zero((unsigned)m)];
            value.push_back(row);
        }
    }
    // Signs of p-q-t on the whole cone, plus union of supports on its zeros.
    bool possible(int p,int q,int t,bool &identity)const{
        bool neg=false,pos=false;
        int zero_support=0;
        for(size_t i=0;i<value.size();i++){
            const auto& v=value[i];
            int d=v[p]-v[q]-v[t];
            if(d<0)neg=true;
            if(d>0)pos=true;
            if(!d)zero_support|=supports[i];
        }
        identity=!pos&&!neg;
        return (pos&&neg)||((zero_support&required)==required);
    }
    bool can_exceed(int p,int q,int t=0)const{
        for(const auto& v:value)if(v[p]>v[q]+v[t])return true;
        return false;
    }
    // Two extreme rays span a 2-face iff the smallest face containing
    // them has no third extreme ray. Its forced zeros are their common zeros.
    Basis section(int p,int q,int t)const{
        Basis out;
        vector<int> val;
        for(size_t i=0;i<rays.size();i++){
            const auto& v=value[i];
            int z=v[p]-v[q]-v[t];val.push_back(z);
            if(!z)out.push_back(rays[i]);
        }
        for(size_t i=0;i<rays.size();i++)if(val[i]>0)
        for(size_t j=0;j<rays.size();j++)if(val[j]<0){
            int both=supports[i]|supports[j];
            bool adjacent=true;
            for(size_t h=0;h<rays.size();h++)
                if(h!=i&&h!=j&&(supports[h]&~both)==0){adjacent=false;break;}
            if(!adjacent)continue;
            array<long long,8> raw{};long long div=0;
            for(int k=0;k<dim;k++){
                raw[k]=1LL*val[i]*rays[j][k]-1LL*val[j]*rays[i][k];
                div=gcd(div,raw[k]);
            }
            Ray ray{};
            for(int k=0;k<dim;k++){
                long long a=raw[k]/div;
                assert(a<1000000); ray[k]=a; // also bounds sums and products above
            }
            out.push_back(ray);
        }
        sort(out.begin(),out.end());
        return out;
    }
};
using Word=vector<vector<int>>;
Word key(const GapCone& c,const Points& y){
    Word gaps;
    for(int i=1;i<int(y.size())+int(circle);i++){
        vector<int> column;
        for(const auto& v:c.value)
            column.push_back(v[i==int(y.size())?width:y[i]]-v[y[i-1]]);
        gaps.push_back(column);
    }
    Word best=gaps;
    for(int dir=0;dir<2;dir++){
        for(int j=0;j<(circle?int(gaps.size()):1);j++){
            best=min(best,gaps);
            if(circle)rotate(gaps.begin(),gaps.begin()+1,gaps.end());
        }
        reverse(gaps.begin(),gaps.end());
    }
    return best;
}
void solve(const Basis&,bool);
struct Search{
    const GapCone& base;
    set<Word> answers;
    bool root;
    unsigned cut_number=0;
    // One jump determines each successive coordinate. Remove its edge now,
    // then match differences to every other placed site, in either orientation
    // on a circle. A surviving nontrivial specialization starts a fresh census.
    void place(const GapCone& c,const Points& y,Bits left,int split_at){
        walks++;
        if(!left){
            assert(int(y.size())==n);
            auto w=key(c,y);
            if(&base==&c)answers.insert(w);
            else if(w!=key(c,reference_sites))solve(c.rays,false);
            return;
        }
        for(Bits pool=left;pool;pool&=pool-1){
            int e=countr_zero(pool),d=edges[e];
            bool discard=false;
            for(Bits others=left;others;others&=others-1){
                int h=countr_zero(others);
                if(e==h)continue;
                int f=edges[h];
                if(!c.can_exceed(d,f)){
                    if((!circle&&c.can_exceed(f,d))||(!c.can_exceed(f,d)&&h<e)){
                        discard=true;break;
                    }
                }
            }
            if(discard)continue;
            for(bool flip:{false,true}){
                int p=flip?id[full^masks[d]]:d;
                int pos=circle?y.size():split_at;
                assert(pos>=1 && pos<=int(y.size()) && (circle||pos<int(y.size())));
                if(!c.can_exceed(p,y[pos-1]) || !c.can_exceed(circle?width:y[pos],p))continue;
                Points z=y;z.push_back(p);
                rotate(z.begin()+pos,z.end()-1,z.end());
                vector<pair<int,int>> demand;
                for(int j=0;j<int(y.size());j++){
                    if(circle?j==0:(!flip?j==0:j==int(y.size())-1))continue;
                    demand.emplace_back(j<pos?p:y[j],j<pos?y[j]:p);
                }
                match(c,z,left^bit(e),move(demand),pos+int(!circle&&flip));
            }
        }
    }
    struct Option{int edge,arc;};
    void match(const GapCone& c,const Points& y,Bits left,vector<pair<int,int>> need,int pos){
        vector<Option> best;
        int which=-1;
        for(int i=int(need.size())-1;i>=0;i--){
            auto [p,q]=need[i];
            vector<Option> choices;

            for(Bits pool=left;pool;pool&=pool-1){
                int e=countr_zero(pool),f=edges[e];
                for(int k=0;k<=int(circle);k++){
                    int arc=k?id[full^masks[f]]:f;
                    bool same;
                    if(!c.possible(p,q,arc,same))continue;
                    if(same){
                        need.erase(need.begin()+i);
                        match(c,y,left^bit(e),move(need),pos);
                        return;
                    }
                    choices.push_back({e,arc});
                }
            }
            if(choices.empty())return;
            if(which<0||choices.size()<best.size()){which=i;best=move(choices);}
        }
        if(need.empty()){place(c,y,left,pos);return;}
        auto [p,q]=need[which];need.erase(need.begin()+which);
        for(auto opt:best){
            if(root && &c==&base && first_piece>=0 && int(cut_number++%(circle?8:16))!=first_piece)continue;
            auto b=c.section(p,q,opt.arc);
            assert(!b.empty());
            GapCone child(move(b));
            match(child,y,left^bit(opt.edge),need,pos);
        }
    }
};
void solve(const Basis& rays,bool root){
    if(!root&&!seen.insert(rays).second)return;
    bases++;
    GapCone c(rays);
    Search search{c,{},root};
    Bits left=bit(edges.size())-1;
    Points y={0,reference_sites[1]};
    auto drop=[&](int p){
        auto i=find(edges.begin(),edges.end(),p);
        assert(i!=edges.end());left^=bit(i-edges.begin());
    };
    drop(reference_sites[1]);
    if(!circle){y.push_back(width);drop(width);drop(id[full^masks[reference_sites[1]]]);}
    search.place(c,y,left,2);
    int count=search.answers.size();
    maximum=max(maximum,count);
    if(count>limit){cerr<<"fiber over limit: "<<count<<"\n";exit(2);}
    if(circle&&n==6&&count==5){
        assert(rays.size()==1);
        auto v=c.value.front();
        vector<int> s;
        for(int d:edges)s.push_back(min(v[d],v[width]-v[d]));
        sort(s.begin(),s.end());
        for(int i=0;i<15;i++)assert(31LL*s[i]==(i+1LL)*v[width]);
    }
}
int main(int argc,char** argv){
    assert(argc>=3);
    circle=string(argv[1])=="circle";n=atoi(argv[2]);
    assert(n>=4&&n<=(circle?6:9));
    dim=circle?n:n-1;full=(1<<dim)-1;
    required=circle?1:((1<<(dim-1))-1);
    limit=circle?(n==6?5:n==5?3:2):(n>=6?2:1);
    if(argc>3)first_piece=atoi(argv[3]);
    if(argc>4)limit=atoi(argv[4]); // falsification controls
    for(int i=0;i<n;i++)reference_sites.push_back(coord((1<<i)-1));
    width=coord(full);
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        int m=((1<<j)-1)^((1<<i)-1);
        edges.push_back(coord(m));coord(full^m);
    }
    assert(masks.size()<=80);
    Basis b;
    for(int i=0;i<dim;i++){Ray r{};r[i]=1;b.push_back(r);}
    if(argc==6){
        string input=argv[5];replace(input.begin(),input.end(),',',' ');
        istringstream stream(input);
        Ray r{};
        for(int i=0;i<dim;i++){stream>>r[i];assert(stream&&r[i]>0&&r[i]<1000000);}
        if(circle){for(int i=1;i<dim;i++)r[i]-=r[0];}
        else r[dim-1]-=r[0];
        assert(*min_element(r.begin(),r.end())>=0);
        b={r};
    }
    solve(b,true);
    cout<<argv[1]<<" "<<n<<" cut shard "<<first_piece<<" bases "<<bases
        <<" placements "<<walks<<" maximum "<<maximum<<endl;
}
