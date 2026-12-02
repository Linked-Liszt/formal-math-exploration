// g++ -O3 -march=native -std=c++20 ads54.cpp -o ads54
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using U=uint32_t;
using Key=uint64_t;
constexpr U endmask=1u<<27, mask=endmask-1;
U rot(U a,int s){return ((a<<s)&mask)|(a>>(27-s));}
int overlap(U a,U b){return std::popcount(a&b);}
std::vector<U> reps(int weight,bool affine){
    std::vector<bool> seen(endmask);
    std::vector<U> result;
    for(U a=(1u<<weight)-1;a<endmask;){
        if(!seen[a]){
            result.push_back(a);
            for(int u=1;u<27;u++){
                if(std::gcd(u,27)!=1 || (!affine && u!=1))continue;
                U b=0;
                for(int i=0;i<27;i++) if(a&(1u<<i)) b|=1u<<((i*u)%27);
                for(int s=0;s<27;s++)seen[rot(b,s)]=true;
            }
        }
        U bit=a&-a, carry=a+bit;
        a=carry|(((a^carry)>>2)/bit);
    }
    return result;
}
Key prof(U a){
    Key key=0;
    for(int s=1;s<=13;s++)key|=Key(overlap(a,rot(a,s)))<<(4*(s-1));
    return key;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    int k=atoi(argv[1]),wa=atoi(argv[2]),chunk=atoi(argv[3]), wb=k-wa;
    int low=k*(k-1)/53, high=low+1;
    // Per orientation, the sum of within-half overlaps counts unordered pairs.
    int lows=13*high-wa*(wa-1)/2-wb*(wb-1)/2;
    if(lows<0 || lows>13)return 2;
    auto A=reps(wa,true),B=reps(wb,false);
    std::unordered_map<Key,std::vector<U>> table;
    for(U b:B)table[prof(b)].push_back(b);
    std::vector<Key> targets;
    for(U d=0;d<(1u<<13);d++)if(std::popcount(d)==lows){
        Key key=0;
        for(int i=0;i<13;i++)key|=Key(high-((d>>i)&1))<<(4*i);
        targets.push_back(key);
    }
    size_t pairs=0;
    for(size_t idx=0;idx<A.size();idx++){
        if(chunk>=0 && int(idx%8)!=chunk)continue;
        U a=A[idx]; Key p=prof(a);
        for(Key target:targets){
            // If a digit exceeds its target, a borrow could create a false hit.
            // Guard by verifying the sum digitwise before testing all odd shifts.
            auto it=table.find(target-p);
            if(it==table.end())continue;
            for(U b:it->second){
                bool good=true;
                for(int h=1;h<=13;h++){
                    int c=overlap(a,rot(a,h))+overlap(b,rot(b,h));
                    if(c<low||c>high){good=false;break;}
                }
                if(!good)continue;
                ++pairs;
                for(int s=0;s<27;s++){
                    U v=rot(b,s); good=true;
                    for(int h=0;h<=13;h++){
                        int c=overlap(a,rot(v,h))+overlap(a,rot(v,(27-h)%27));
                        if(c<low||c>high){good=false;break;}
                    }
                    if(good){
                        std::cout<<"FOUND";
                        for(int j=0;j<54;j++)if(((j%2?v:a)>>(j%27))&1)std::cout<<" "<<j;
                        std::cout<<std::endl;return 0;
                    }
                }
            }
        }
    }
    std::cout<<"EXHAUST "<<k<<" "<<wa<<" "<<chunk<<" A="<<A.size()<<" B="<<B.size()<<" pairs="<<pairs<<std::endl;
}
