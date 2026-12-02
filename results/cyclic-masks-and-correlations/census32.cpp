// Fixed-weight binary necklaces, reflection quotient, then exact key sort.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using U=uint32_t;
struct Entry {
    std::array<uint32_t,3> key{};
    U mask;
};
std::vector<Entry> entries;
int bits[33]{};
void emit(U mask){
    U mirror=0;
    for(int i=0;i<32;i++)mirror=(mirror<<1)|((mask>>i)&1u);
    for(int i=0;i<32;i++)if(std::rotl(mirror,i)<mask)return;
    Entry e{{},mask};
    for(int s=1;s<=16;s++)e.key[(s-1)/6]|=
        uint32_t(std::popcount(mask&std::rotl(mask,s)))<<(5*((s-1)%6));
    for(int j=1;j<32;j++)if(std::rotl(mask,j)<mask)
        throw std::logic_error("nonminimal rotation");
    if(!entries.empty() && mask<=entries.back().mask)
        throw std::logic_error("nonincreasing representatives");
    entries.push_back(e);
}
void necklaces(int t,int p,int left,U mask){
    if(left<0 || left>33-t)return;
    if(t==33){if(32%p==0)emit(mask);return;}
    int copy=bits[t-p];
    bits[t]=copy;
    necklaces(t+1,p,left-copy,(mask<<1)|copy);
    if(!copy){
        bits[t]=1;
        necklaces(t+1,t,left-1,(mask<<1)|1u);
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int k=atoi(argv[1]);if(k<0||k>16)return 2;
    necklaces(1,1,k,0);
    std::sort(entries.begin(),entries.end(),[](auto& a,auto& b){
        return a.key==b.key?a.mask<b.mask:a.key<b.key;
    });
    std::map<size_t,size_t> hist;
    size_t largest=0,start=0;
    for(size_t i=0;i<entries.size();){
        size_t j=i+1;
        while(j<entries.size()&&entries[j].key==entries[i].key)++j;
        ++hist[j-i];if(j-i>largest){largest=j-i;start=i;}
        i=j;
    }
    for(auto [r,count]:hist)std::cout<<k<<" "<<r<<" "<<count<<"\n";
    std::cout<<"# largest example";
    for(size_t j=start;j<start+largest;j++)std::cout<<" "<<entries[j].mask;
    std::cout<<"\n";
}
