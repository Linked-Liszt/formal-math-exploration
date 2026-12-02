// Test unions of complete multiplier orbits, at all three target weights.
#include <bit>
#include <vector>
#include <iostream>
#include <numeric>
#include <cstdint>
#include <cstdlib>
using U=uint64_t;
constexpr U full=(U(1)<<55)-1;
std::vector<U> orbits;
bool found[27]{};
void visit(int i,U a,int k,int available){
    if(k>26 || k+available<24)return;
    if(i==int(orbits.size())){
        if(found[k])return;
        int lo=k*(k-1)/54;
        for(int s=1;s<=27;s++){
            int c=std::popcount(a&((a>>s)|(a<<(55-s))));
            if(c<lo || c>lo+1)return;
        }
        found[k]=true;
        std::cout<<"FOUND "<<k;
        for(int j=0;j<55;j++)if(a&(U(1)<<j))std::cout<<" "<<j;
        std::cout<<std::endl;
        return;
    }
    U b=orbits[i];int n=std::popcount(b);
    visit(i+1,a,k,available-n);visit(i+1,a|b,k+n,available-n);
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int u=atoi(argv[1]);
    if(std::gcd(u,55)!=1||u<=1||u>=55)return 2;
    U used=0;
    for(int i=0;i<55;i++)if(!(used&(U(1)<<i))){
        U b=0;int j=i;
        do{b|=U(1)<<j;j=j*u%55;}while(j!=i);
        orbits.push_back(b);used|=b;
    }
    visit(0,0,0,55);
    std::cout<<"complete multiplier "<<u<<std::endl;
}
