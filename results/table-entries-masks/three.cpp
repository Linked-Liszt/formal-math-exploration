// Quotient by 3. CRT rows at 57 and 51, consecutive row indices at 63.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using U=uint64_t;
int n;
U rotate(U a,int h,int m){return ((a<<h)&((U(1)<<m)-1))|(a>>(m-h));}
struct Row { unsigned mask; U profile; std::array<U,21> lifts; };
std::vector<Row> rows(int w,bool affine,int part,int high){
    std::vector<bool> seen(1<<n);
    std::vector<Row> out;
    for(unsigned a=0;a<(1u<<n);a++){
        if(std::popcount(a)!=w||seen[a])continue;
        for(int u=1;u<(affine?n:2);u++){
            if(std::gcd(u,n)!=1 || (n%3==0 && u%3!=1))continue;
            U b=0;
            for(int i=0;i<n;i++)if(a>>i&1)b|=U(1)<<(i*u%n);
            for(int i=0;i<n;i++)seen[rotate(b,i,n)]=true;
        }
        Row r{a,0,{}};
        bool ok=true;
        for(int i=1;i<=n/2;i++){
            int c=std::popcount(U(a)&rotate(a,i,n));
            if(c>high){ok=false;break;}
            r.profile|=U(c)<<(5*(i-1));
        }
        if(!ok)continue;
        for(int d=0;d<n;d++)
            for(int j=part;j<3*n;j+=3)if(rotate(a,d,n)>>(n%3==0?j/3:j%n)&1)r.lifts[d]|=U(1)<<j;
        out.push_back(r);
    }
    return out;
}
int main(int argc,char**argv){
    if(argc!=7)return 2;
    n=std::stoi(argv[1]);int k=std::stoi(argv[2]),a=std::stoi(argv[3]),b=std::stoi(argv[4]),
        c=k-a-b,chunk=std::stoi(argv[5]),chunks=std::stoi(argv[6]);
    if((n!=17&&n!=19&&n!=21)||a<0||a>b||b>c||c>n||chunk<0||chunk>=chunks)return 2;
    int v=3*n,lo=k*(k-1)/(v-1),hi=lo+1;
    int highs=(a*(a-1)+b*(b-1)+c*(c-1))/2-(n/2)*lo;
    int across=a*b+b*c+c*a;
    if(highs<0||highs>n/2||across<n*lo||across>n*hi)return 0;
    auto A=rows(a,true,0,hi),B=rows(b,false,1,hi),C=rows(c,false,2,hi);
    std::unordered_multimap<U,int> table;
    for(int i=0;i<int(C.size());i++)table.emplace(C[i].profile,i);
    std::vector<U> targets;
    for(int m=0;m<(1<<(n/2));m++)if(std::popcount(unsigned(m))==highs){
        U p=0;
        for(int j=0;j<n/2;j++)p|=U(lo+((m>>j)&1))<<(5*j);
        targets.push_back(p);
    }
    uint64_t triples=0;
    for(size_t i=chunk;i<A.size();i+=chunks)for(const auto &y:B)for(U t:targets){
        auto range=table.equal_range(t-A[i].profile-y.profile);
        for(auto it=range.first;it!=range.second;++it){
            const Row &z=C[it->second];
            ++triples;
            for(int e=0;e<n;e++){
                U xy=A[i].lifts[0]|y.lifts[e];
                for(int f=0;f<n;f++){
                    U mask=xy|z.lifts[f];
                    bool ok=true;
                    for(int d=1;d<=v/2;d++){
                        if(d%3==0)continue;
                        int p=std::popcount(mask&rotate(mask,d,v));
                        if(p<lo||p>hi){ok=false;break;}
                    }
                    if(ok){
                        // Also validate the within-row lags before accepting.
                        for(int d=3;d<=v/2;d+=3){
                            int p=std::popcount(mask&rotate(mask,d,v));
                            if(p<lo||p>hi)ok=false;
                        }
                        if(ok){
                            std::cout<<"FOUND";
                            for(int j=0;j<v;j++)if(mask>>j&1)std::cout<<" "<<j;
                            std::cout<<"\n";return 0;
                        }
                    }
                }
            }
        }
    }
    std::cout<<"exhaust triples="<<triples<<"\n";
}
