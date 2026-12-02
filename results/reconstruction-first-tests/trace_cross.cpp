// Independent census. Enumerate literal masks and use coarse-grained trace laws.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Law {
    array<int,128> prefix{},suffix{};
    vector<pair<int,int>> support;
};
int coarse(const array<int,128>& a,const array<int,128>& b){
    int total=0;
    for(int i=0;i<128;i++)total+=abs(a[i]-b[i]);
    return total;
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    int n=stoi(argv[1]);
    if(n<1||n>15)return 2;
    int N=1<<n;
    vector<Law> laws(N);
    for(int x=0;x<N;x++){
        vector<int> hist(2*N);
        for(int mask=0;mask<N;mask++){
            int t=1;
            for(int bits=mask;bits;bits&=bits-1){
                int j=countr_zero(unsigned(bits));
                t=2*t+((x>>(n-1-j))&1);
            }
            hist[t]++;
        }
        for(int t=1;t<2*N;t++)if(hist[t]){
            int len=bit_width(unsigned(t))-1;
            laws[x].support.emplace_back(t,hist[t]);
            laws[x].prefix[t>>max(0,len-6)]+=hist[t];
            laws[x].suffix[len<6?t:64+(t%64)]+=hist[t];
        }
    }
    filesystem::path dir=argv[2];
    filesystem::create_directories(dir);
    for(int lo=0;lo<N;lo+=32){
        auto path=dir/(to_string(lo)+".ok");
        if(filesystem::exists(path))continue;
        int best=2*N;
        vector<pair<int,int>> winners;
        for(int x=lo;x<min(lo+32,N);x++)for(int y=x+1;y<N;y++){
            auto &a=laws[x],&b=laws[y];
            if(coarse(a.prefix,b.prefix)>best||coarse(a.suffix,b.suffix)>best)continue;
            size_t i=0,j=0;
            int shared=0;
            while(i<a.support.size()&&j<b.support.size()){
                auto [u,p]=a.support[i];auto [v,q]=b.support[j];
                if(u==v)shared+=min(p,q);
                i+=(u<=v);j+=(v<=u);
            }
            int v=2*(N-shared);
            if(v<best){best=v;winners.clear();}
            if(v==best)winners.emplace_back(x,y);
        }
        ofstream out(path.string()+".part");out.exceptions(ios::badbit|ios::failbit);
        for(auto [x,y]:winners)out<<x<<' '<<y<<' '<<best<<'\n';
        out.close();filesystem::rename(path.string()+".part",path);
    }
}
