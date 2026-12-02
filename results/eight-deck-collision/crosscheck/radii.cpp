// Independent reversal differences. For each exact still-required first moment,
// a knapsack DP bounds linear functions of the remaining three moments.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using I=int64_t;using U=uint64_t;using M=array<I,4>;
M operator+(M a,M b){for(int j=0;j<4;j++)a[j]+=b[j];return a;}
M operator-(M a){for(auto& x:a)x=-x;return a;}
I dot(M a,M b){I s=0;for(int j=0;j<4;j++)s+=a[j]*b[j];return s;}
U hashMoment(M a){
    U h=U(a[0])*0x96afceb23fc67a1dULL+U(a[1])*0x874c961a332dfdf7ULL+
        U(a[2])*0xb52ac5688f17ec53ULL+U(a[3])*0x9e3779b97f4a7c15ULL;
    h^=h>>33;h*=0xff51afd7ed558ccdULL;return h^(h>>31);
}
const I missing=numeric_limits<I>::min()/2;
struct Bound{
    M polynomial{};vector<I> maximum;
    Bound(const vector<M>& col,int count,const vector<int>& roots,int offset){
        polynomial[0]=1;
        int degree=0;
        for(int r:roots){
            I a=col[count-1][0]*col[count-1][0]*r/100;
            for(int j=degree+1;j>=0;j--)
                polynomial[j]=(j?polynomial[j-1]:0)-a*polynomial[j];
            degree++;
        }
        maximum.assign(2*offset+1,missing);maximum[offset]=0;
        int span=0;
        for(int j=0;j<count;j++){
            auto next=maximum;
            int radius=col[j][0];I value=dot(polynomial,col[j]);
            for(int t=offset-span;t<=offset+span;t++)if(maximum[t]!=missing){
                next[t+radius]=max(next[t+radius],maximum[t]+value);
                next[t-radius]=max(next[t-radius],maximum[t]-value);
            }
            maximum.swap(next);span+=radius;
        }
    }
};
struct Search{
    int cut,k;
    vector<M> col,lo,hi;
    vector<int> offset;
    vector<vector<Bound>> planes;
    vector<unsigned> start,codes;
    U mask;
    vector<M> block(int l,int r){
        vector<M> v(1);
        for(int i=l;i<r;i++){
            int size=v.size();v.resize(3*size);
            for(int j=0;j<size;j++){
                v[j+size]=v[j]+col[i];v[j+2*size]=v[j]+(-col[i]);
            }
        }
        return v;
    }
    Search(int maxN,int order,int size):cut(size),k(order),col(maxN/2),offset(col.size()+1),planes(col.size()+1){
        for(int i=0;i<int(col.size());i++){
            I t=maxN%2?i+1:2*i+1;
            col[i][0]=t;
            for(int j=1;j<4;j++)col[i][j]=(j==3 && k==7)?0:col[i][j-1]*t*t;
            offset[i+1]=offset[i]+t;
            int count=i+1;
            if(count<cut)continue;
            vector<vector<int>> roots;
            if(k==9)roots={{5,37,82},{2,21,68},{17,60,95},{5,60,91},{12,42,96}};
            for(auto v:vector<vector<int>>{{19,73},{6,49},{37,89},{50}})roots.push_back(v);
            for(const auto& r:roots)planes[count].emplace_back(col,count,r,offset[count]);
        }
        lo=block(0,cut/2);hi=block(cut/2,cut);
        unsigned total=lo.size()*hi.size(),bins=bit_ceil(total)/2;
        mask=bins-1;start.resize(bins+1);codes.resize(total);
        for(auto b:hi)for(auto a:lo)++start[(hashMoment(a+b)&mask)+1];
        for(unsigned j=0;j<bins;j++)start[j+1]+=start[j];
        auto next=start;
        unsigned code=0;
        for(auto b:hi)for(auto a:lo)codes[next[hashMoment(a+b)&mask]++]=code++;
    }
    void visit(int n,int count,M goal,string& v,ostream& out)const{
        int offsetHere=offset[count],s=goal[0];
        if(abs(s)>offsetHere)return;
        for(const auto& p:planes[count]){
            I val=dot(p.polynomial,goal);
            if(val>p.maximum[offsetHere+s]||-val>p.maximum[offsetHere-s])return;
        }
        if(count==cut){
            auto h=hashMoment(goal)&mask;
            for(auto j=start[h];j<start[h+1];j++){
                unsigned c=codes[j];
                if(lo[c%lo.size()]+hi[c/lo.size()]!=goal)continue;
                for(int i=0;i<cut;i++){
                    int a=c%3;c/=3;
                    v[n/2-1-i]=".+-"[a];v[n-n/2+i]=".-+"[a];
                }
                out<<v<<'\n';
            }
            return;
        }
        int i=count-1,l=n/2-1-i,r=n-1-l;
        for(int sign:{0,1,-1}){
            v[l]=sign==0?'.':(sign>0?'+':'-');
            v[r]=sign==0?'.':(sign>0?'-':'+');
            visit(n,i,sign==0?goal:goal+(sign>0?-col[i]:col[i]),v,out);
        }
    }
    void run(int n,const string& dir)const{
        filesystem::create_directories(dir);
        atomic<int> counter=0;
        auto work=[&](){
            while(true){
                int job=counter++;if(job>=81)return;
                string path=dir+"/"+to_string(job)+".ok";
                if(filesystem::exists(path))continue;
                string v(n,'.');v.front()='+';v.back()='-';int m=n/2;
                M goal=-col[m-1];int code=job;
                for(int j=1;j<=4;j++){
                    int a=code%3;code/=3;
                    v[j]=".+-"[a];v[n-1-j]=".-+"[a];
                    if(a)goal=goal+(a==1?-col[m-1-j]:col[m-1-j]);
                }
                ofstream out(path+".part");out.exceptions(ios::failbit|ios::badbit);
                visit(n,m-5,goal,v,out);
                out.close();filesystem::rename(path+".part",path);
            }
        };
        vector<thread> workers;for(int t=0;t<4;t++)workers.emplace_back(work);
        for(auto& t:workers)t.join();
        cout<<"complete reversal differences "<<n<<" "<<k<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    int lo=stoi(argv[1]),hi=stoi(argv[2]),k=stoi(argv[3]),cut=stoi(argv[4]);
    if(lo<30||lo>hi||(lo-hi)%2||hi>109||cut<5||cut>16||lo/2<cut+5||(k!=7&&k!=9))return 2;
    Search s(hi,k,cut);
    for(int n=lo;n<=hi;n+=2)s.run(n,string(argv[5])+"/r-"+to_string(n));
}
