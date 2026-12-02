// Second implementation of the binary quotient search, specialized to side 15.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask = std::array<uint64_t,4>;
constexpr int side = 15;

Mask combine(Mask a, const Mask& b) {
    for (int i=0; i<4; ++i) a[i] ^= b[i];
    return a;
}
void flip(Mask& m,int x,int y) {
    int b = x + side*y;
    m[b/64] ^= uint64_t(1) << (b%64);
}
int weight(Mask a, const Mask& allowed) {
    int total=0;
    for (int i=0;i<4;++i) total+=std::popcount(a[i]&allowed[i]);
    return total;
}
using Buckets = std::array<std::vector<Mask>,23>;
Buckets halves(const std::vector<Mask>& shifts,Mask fringe) {
    Buckets groups;
    Mask current{};
    for (uint64_t i=0;i<(uint64_t(1)<<shifts.size());++i) {
        if (i) current=combine(current,shifts[std::countr_zero(i)]);
        int w=weight(current,fringe);
        if(w<=22) groups[w].push_back(current);
    }
    return groups;
}
int main() {
    auto start=std::chrono::steady_clock::now();
    uint64_t reps=0, pairs=0, tested=0;
    std::array<uint64_t,23> hits{};
    std::array<std::pair<int,int>,8> ds;
    while(std::cin>>ds[0].first>>ds[0].second) {
        for(int j=1;j<8;++j) std::cin>>ds[j].first>>ds[j].second;
        std::array<std::array<bool,side>,side> base{};base[0][0]=true;
        int sx=0,sy=0;
        for(auto [a,b]:ds) {
            decltype(base) next{};
            for(int y=0;y<=sy;++y) for(int x=0;x<=sx;++x) if(base[y][x]) {
                next[y+std::max(0,b)][x+a]^=true;
                next[y+std::max(0,-b)][x]^=true;
            }
            base=next;sx+=a;sy+=std::abs(b);
        }
        int w=side-sx,h=side-sy,cut=h/2;
        std::vector<Mask> low,high;
        for(int j=0;j<h;++j) for(int i=0;i<w;++i) {
            Mask shift{};
            for(int y=0;y<=sy;++y) for(int x=0;x<=sx;++x)
                if(base[y][x]) flip(shift,x+i,y+j);
            (j<cut?low:high).push_back(shift);
        }
        Mask lower{},upper{},all{};
        for(int y=0;y<side;++y) for(int x=0;x<side;++x) {
            flip(all,x,y);
            if(y<cut) flip(lower,x,y);
            if(y>=cut+sy) flip(upper,x,y);
        }
        auto left=halves(low,lower),right=halves(high,upper);
        for(int i=0;i<=22;++i) for(int j=0;j+i<=22;++j) {
            tested+=left[i].size()*right[j].size();
            for(auto& a:left[i]) for(auto& b:right[j]) {
                int total=weight(combine(a,b),all);
                if(total==18||total==20||total==22) ++hits[total];
            }
        }
        ++reps;pairs+=(uint64_t(1)<<(w*h))-1;
    }
    std::cout<<"representatives "<<reps<<" nonzero quotients "<<pairs
             <<" pairs tested incl zeros "<<tested<<" hits "<<hits[18]<<" "<<hits[20]<<" "<<hits[22]
             <<" secs "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
