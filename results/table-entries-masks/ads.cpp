// Adapted from cyclic-masks-and-correlations/ads54.cpp. C++20.
// Split by parity in natural index order: positions 2i and 2i+1.
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
#include <string>
using Row=uint32_t;
using Key=uint64_t;
int n;
Row limit;
Row rot(Row a,int d){return ((a<<d)&(limit-1))|(a>>(n-d));}
int count(Row a,int d){return std::popcount(a&rot(a,d));}
std::vector<Row> reps(int w,bool affine){
    if(!w)return {0};
    std::vector<bool> seen(limit);
    std::vector<Row> out;
    for(Row a=(1u<<w)-1;a<limit;){
        if(!seen[a]){
            out.push_back(a);
            for(int u=1;u<n;++u){
                if(std::gcd(u,n)!=1 || (!affine && u!=1))continue;
                Row b=0;
                for(int i=0;i<n;i++)if(a>>i&1)b|=1u<<(u*i%n);
                for(int i=0;i<n;i++)seen[rot(b,i)]=true;
            }
        }
        Row bit=a&-a,carry=a+bit;
        a=carry|(((a^carry)>>2)/bit);
    }
    return out;
}
bool profile(Row a,int high,Key &key){
    key=0;
    for(int i=1;i<=n/2;i++){
        int c=count(a,i);
        if(c>high)return false;
        key=key*(high+1)+c;
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    n=std::stoi(argv[1])/2;
    int k=std::stoi(argv[2]), aWeight=std::stoi(argv[3]), bWeight=k-aWeight;
    if(n<2 || n>31 || k<1 || k>n || aWeight<0 || aWeight>bWeight)return 2;
    limit=1u<<n;
    int low=k*(k-1)/(2*n-1), high=low+1;
    int within=aWeight*(aWeight-1)+bWeight*(bWeight-1);
    int cross=2*aWeight*bWeight;
    if(cross<n*low || cross>n*high){std::cout<<"cross sum impossible\n";return 0;}
    std::vector<Key> targets;
    for(Row bits=0;bits<(1u<<(n/2));bits++){
        int sum=0; Key key=0;
        for(int i=1;i<=n/2;i++){
            int c=low+int(bits>>(i-1)&1);
            if(2*i==n && c%2){sum=-1000;break;}
            sum+=(2*i==n?1:2)*c;
            key=key*(high+1)+c;
        }
        if(sum==within)targets.push_back(key);
    }
    if(targets.empty()){std::cout<<"within sum impossible\n";return 0;}
    auto A=reps(aWeight,true),B=reps(bWeight,false);
    std::unordered_map<Key,std::vector<Row>> table;
    for(Row b:B){Key key;if(profile(b,high,key))table[key].push_back(b);}
    uint64_t pairs=0;
    for(Row a:A){
        Key p;
        if(!profile(a,high,p))continue;
        for(Key target:targets){
            auto it=table.find(target-p);
            if(it==table.end())continue;
            for(Row b:it->second){
                bool ok=true;
                Key digits=target;
                for(int i=n/2;i>=1;i--){
                    if(count(a,i)+count(b,i)!=int(digits%(high+1))){ok=false;break;}
                    digits/=high+1;
                }
                if(!ok)continue;
                ++pairs;
                for(int d=0;d<n;d++){
                    Row v=rot(b,d);
                    ok=true;
                    for(int i=0;i<(n+1)/2;i++){
                        int c=std::popcount(a&rot(v,i+1))+std::popcount(v&rot(a,i));
                        if(c<low || c>high){ok=false;break;}
                    }
                    if(ok){
                        std::cout<<"FOUND";
                        for(int j=0;j<2*n;j++)if((j%2?v:a)>>(j/2)&1)std::cout<<" "<<j;
                        std::cout<<"\n";return 0;
                    }
                }
            }
        }
    }
    std::cout<<"exhaust A="<<A.size()<<" B="<<B.size()<<" targets="<<targets.size()<<" pairs="<<pairs<<"\n";
}
