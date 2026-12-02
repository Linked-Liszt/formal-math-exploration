// Witness discovery only. Finite seeded annealing over weight-preserving swaps.
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <algorithm>
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int v=std::stoi(argv[1]),k=std::stoi(argv[2]),batch=std::stoi(argv[3]),runs=std::stoi(argv[4]);
    std::mt19937_64 rng(1234567+v*10000+k*100+batch);
    int lo=k*(k-1)/(v-1);
    std::array<int,64> penalty{},order{};
    std::iota(order.begin(),order.end(),0);
    for(int i=0;i<64;i++){
        int d=std::max({0,lo-i,i-lo-1});
        penalty[i]=d*d;
    }
    auto cost=[&](uint64_t mask){
        int score=0;
        for(int d=1;d<=v/2;d++)
            score+=penalty[std::popcount(mask&((mask>>d)|(mask<<(v-d))))];
        return score;
    };
    std::array<std::array<double,256>,32> chances;
    for(int t=0;t<32;t++)for(int s=0;s<256;s++)
        chances[t][s]=std::exp(-s/(2.7*std::pow(0.14,t/31.0)));
    int best=1000;
    for(int r=0;r<runs;r++){
        std::shuffle(order.begin(),order.begin()+v,rng);
        uint64_t mask=0;
        for(int i=0;i<k;i++)mask|=uint64_t(1)<<order[i];
        int value=cost(mask);
        for(int t=0;t<32;t++)for(int z=0;z<384;z++){
            int i=rng()%k,j=k+rng()%(v-k);
            uint64_t next=mask^((uint64_t(1)<<order[i])|(uint64_t(1)<<order[j]));
            int score=cost(next);
            if(score==0){
                std::cout<<"FOUND";
                for(int a=0;a<v;a++)if(next>>a&1)std::cout<<" "<<a;
                std::cout<<"\n";return 0;
            }
            best=std::min(best,score);
            int delta=score-value;
            if(delta<=0 || (delta<256 && std::generate_canonical<double,53>(rng)<chances[t][delta])){
                std::swap(order[i],order[j]);mask=next;value=score;
            }
        }
    }
    std::cout<<"trial best="<<best<<" proposals="<<uint64_t(runs)*32*384<<"\n";
}
