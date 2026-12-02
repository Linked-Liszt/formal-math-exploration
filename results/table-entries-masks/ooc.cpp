// Each query asks for an exact cover of available colors with floor(card/4)
// words. The total excess over four colors per word is at most three.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=uint64_t;
struct Edge {U mask, mult;};
struct Batch {
    std::vector<Edge> edges;
    // allowed[chunk][pattern] has a bit per edge contained on this chunk.
    std::array<std::array<U,128>,6> allowed{};
    void prepare(){
        for(unsigned i=0;i<edges.size();i++){
            for(int c=0;c<6;c++){
                int required=(edges[i].mask>>(7*c))&127;
                for(int j=0;j<128;j++)if((j&required)==required)allowed[c][j]|=U(1)<<i;
            }
        }
    }
};
std::array<std::array<std::vector<Batch>,4>,37> batches;
constexpr unsigned cacheSize=1<<23;
std::vector<std::pair<U,U>> cache(cacheSize);
// Direct table for suffixes. Zero means uncached; stored counts are offset by one.
std::vector<U> suffix;
int shift;
constexpr U keyMask=(U(1)<<37)-1;
std::vector<U> small;
unsigned smallSlot(U m){
    unsigned pos=(m*11400714819323198485ull)>>(64-24);
    while(small[pos] && (small[pos]&keyMask)!=m)pos=(pos+1)&((1<<24)-1);
    return pos;
}
void smallAdd(U m,U w){
    auto &entry=small[smallSlot(m)];
    U value=(entry>>37)+w;
    if(value>=(U(1)<<27))throw std::overflow_error("small cover");
    entry=(value<<37)|m;
}
U covers(U free){
    if(!free)return 1;
    int size=std::popcount(free), excess=size%4;
    if(size<4)return 0;
    if(size<=11)return small[smallSlot(free)]>>37;
    bool tail=(free&((U(1)<<shift)-1))==0;
    if(tail && suffix[free>>shift])return suffix[free>>shift]-1;
    auto slot=(free*11400714819323198485ull)>>(64-23);
    if(cache[slot].first==free)return cache[slot].second;
    U sum=0;
    int pivot=std::countr_zero(free);
    for(int e=0;e<=excess;e++)for(auto &batch:batches[pivot][e]){
        U options=~U(0);
        for(int c=pivot/7;c<6 && options;c++)
            options&=batch.allowed[c][(free>>(7*c))&127];
        while(options){
            int i=std::countr_zero(options);options&=options-1;
            auto [m,w]=batch.edges[i];
            U term;
            if(__builtin_mul_overflow(w,covers(free^m),&term) || __builtin_add_overflow(sum,term,&sum))
                throw std::overflow_error("fixed count");
        }
    }
    if(tail)suffix[free>>shift]=sum+1;
    cache[slot]={free,sum};
    return sum;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int skip=std::stoi(argv[1]),ne,nt;std::cin>>ne>>nt;
    small.resize(1<<24);
    std::vector<Edge> single;
    for(int i=0;i<ne;i++){
        U m,w;int k;std::cin>>m>>k>>w;
        if(k<=2)smallAdd(m,w);
        if(k==1)single.push_back({m,w});
        int excess=std::popcount(m)-4*k;
        if(excess<0 || excess>3)throw std::logic_error("excess");
        auto &bs=batches[std::countr_zero(m)][excess];
        if(bs.empty()||bs.back().edges.size()==64)bs.emplace_back();
        bs.back().edges.push_back({m,w});
    }
    for(size_t i=0;i<single.size();i++)for(size_t j=0;j<i;j++){
        auto a=single[i],b=single[j];
        if(!(a.mask&b.mask) && std::popcount(a.mask|b.mask)<=11)smallAdd(a.mask|b.mask,a.mult*b.mult);
    }
    for(auto &a:batches)for(auto &bs:a)for(auto &b:bs)b.prepare();
    for(int i=0;i<nt;i++){
        U m,o;std::cin>>m>>o;
        if(i==0){
            int retained=std::min(25,int(std::bit_width(m)));
            shift=int(std::bit_width(m))-retained;
            suffix.resize(size_t(1)<<retained);
        }
        if(i>=skip)std::cout<<m<<" "<<o<<" "<<covers(m)<<std::endl;
    }
}
