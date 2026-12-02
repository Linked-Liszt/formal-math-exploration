// Count packings with maximum possible size. The pivot may be left unused.
// Maintain all and hole-free counts at once. No hole orbit enumeration.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=uint64_t;
struct Result{U all,perfect;};
struct Item{U mask,mult;};
constexpr int width=10;
std::vector<Item> choices[36][4][1<<width];
constexpr int slots=1<<23;
struct Cached{U key;Result result;};
std::vector<Cached> cache;
int h,shift;
std::vector<Result> tail;
Result count(U f){
    int size=std::popcount(f);
    if(size<4)return {1,U(size==0)};
    int p=std::countr_zero(f);
    auto hash=(f*0x9e3779b97f4a7c15ULL)>>(64-23);
    if(p>=shift && tail[f>>shift].all)return {tail[f>>shift].all-1,tail[f>>shift].perfect};
    if(cache[hash].key==f)return cache[hash].result;
    int spare=size%4;
    Result ans={0,0};
    if(spare)ans.all=count(f&(f-1)).all;
    int pattern=(f>>(p+1))% (1<<width);
    for(int excess=0;excess<=spare;excess++)
        for(auto item:choices[p][excess][pattern])if((item.mask&f)==item.mask){
            auto sub=count(f^item.mask);
            ans.all+=item.mult*sub.all;
            ans.perfect+=item.mult*sub.perfect;
        }
    if(p>=shift)tail[f>>shift]={ans.all+1,ans.perfect};
    else cache[hash]={f,ans};
    return ans;
}
int main(int argc,char**argv){
    h=atoi(argv[1]);shift=std::max(0,h-24);
    cache.resize(slots);tail.resize(1<<std::min(24,h));
    U m,w;
    while(std::cin>>m>>w){
        int p=std::countr_zero(m), required=(m>>(p+1))% (1<<width);
        int rest=((1<<width)-1)^required;
        for(int extra=rest;;extra=(extra-1)&rest){
            choices[p][std::popcount(m)%4][extra|required].push_back({m,w});
            if(extra==0)break;
        }
    }
    auto ans=count((U(1)<<h)-1);
    std::cout<<ans.all<<" "<<ans.perfect<<"\n";
}
