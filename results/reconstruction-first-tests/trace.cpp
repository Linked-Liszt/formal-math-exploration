// Exact fair-deletion L1 census, n <= 15. One atomic checkpoint per 32 input words.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    int n=stoi(argv[1]);
    if(n<1 || n>15) return 2;
    int words=1<<n, dim=2*words;
    vector<uint16_t> counts(size_t(words)*dim);
    for(int x=0;x<words;x++){
        auto row=&counts[size_t(x)*dim];
        row[1]=1;
        for(int j=n-1;j>=0;j--)
            for(int t=(1<<(n-j))-1;t>0;t--)
                row[2*t+((x>>j)&1)]+=row[t];
        assert(accumulate(row,row+dim,0)==words);
    }
    auto dist=[&](int x,int y,int bound){
        const auto a=&counts[size_t(x)*dim], b=&counts[size_t(y)*dim];
        int sum=0;
        for(int i=0;i<dim && sum<=bound;i+=64)
            for(int j=i;j<min(dim,i+64);j++)
                sum+=abs(int(a[j])-int(b[j]));
        return sum;
    };
    int a=n==1?0:1<<(n/2-1), b=n==1?1:2*a;
    int bound=dist(a,b,2*words);
    filesystem::path dir=argv[2];
    filesystem::create_directories(dir);
    for(int first=0;first<words;first+=32){
        auto path=dir/(to_string(first)+".ok");
        if(filesystem::exists(path))continue;
        ofstream out(path.string()+".part");out.exceptions(ios::badbit|ios::failbit);
        for(int x=first;x<min(words,first+32);x++)
            for(int y=x+1;y<words;y++){
                int v=dist(x,y,bound);
                if(v<=bound)out<<x<<' '<<y<<' '<<v<<'\n';
            }
        out.close();filesystem::rename(path.string()+".part",path);
    }
    cout<<"complete "<<n<<" bound "<<bound<<'\n';
}
