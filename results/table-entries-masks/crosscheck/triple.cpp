// All coordinates use site 3*i+j, including at period 57. Index middle
// row profiles. All row translations restored via full-period bit masks.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <unordered_map>
#include <vector>
using U=uint64_t;
int n,v,k,L;
U shift(U x,int d,int len){return ((x>>d)|(x<<(len-d)))&((U(1)<<len)-1);}
struct Row{U x,key; bool canonical; std::array<U,21> translates;};
std::vector<Row> classes[22];
void rows(){
    std::vector<bool> seen(1<<n);
    for(unsigned x=0;x<1u<<n;x++)if(!seen[x]){
        Row r={x,0,true,{}};
        for(int i=0;i<n;i++){
            unsigned y=shift(x,i,n);seen[y]=true;
            for(int j=0;j<n;j++)if(y>>j&1)r.translates[i]|=U(1)<<(3*j);
        }
        for(int d=1;d<=n/2;d++)r.key|=U(std::popcount(U(x)&shift(x,d,n)))<<(6*d-6);
        for(int u=1;u<v && r.canonical;u+=3)if(std::gcd(u,v)==1){
            U y=0;for(int i=0;i<n;i++)if(x>>i&1)y|=U(1)<<(u*i%n);
            for(int i=0;i<n;i++)if(shift(y,i,n)<x)r.canonical=false;
        }
        classes[std::popcount(x)].push_back(r);
    }
}
bool solve(){
    L=k*(k-1)/(v-1);
    for(int a=0;3*a<=k;a++)for(int b=a;b<=(k-a)/2;b++){
        int c=k-a-b;
        if(c>n)continue;
        int high=(a*(a-1)+b*(b-1)+c*(c-1))/2-L*(n/2);
        if(high<0||high>n/2||a*b+b*c+c*a<n*L||a*b+b*c+c*a>n*(L+1))continue;
        std::unordered_map<U,std::vector<const Row*>> table;
        for(auto& row:classes[c])table[row.key].push_back(&row);
        std::vector<U> targets;
        for(unsigned bits=0;bits<(1u<<(n/2));bits++)if(std::popcount(bits)==high){
            U t=0;
            for(int j=0;j<n/2;j++)t|=U(L+((bits>>j)&1))<<(6*j);
            targets.push_back(t);
        }
        for(auto& x:classes[a])if(x.canonical)for(auto t:targets)for(auto& y:classes[b]){
            auto it=table.find(t-x.key-y.key);
            if(it==table.end())continue;
            for(auto z:it->second)for(int e=0;e<n;e++){
                U xy=x.translates[0]|(y.translates[e]<<1);
                for(int f=0;f<n;f++){
                    U D=xy|(z->translates[f]<<2);bool good=true;
                    for(int d=1;d<=v/2;d++)if(d%3){
                        int h=std::popcount(D&shift(D,d,v));
                        if(h<L||h>L+1){good=false;break;}
                    }
                    if(good){printf(" hit %llu",(unsigned long long)D);return true;}
                }
            }
        }
    }
    return false;
}
int main(int argc,char**argv){
    v=atoi(argv[1]);n=v/3;rows();
    for(int i=2;i<argc;i++){k=atoi(argv[i]);printf("%d %d",v,k);fflush(stdout);
        auto ok=solve();puts(ok?" yes":" no");fflush(stdout);}
}
