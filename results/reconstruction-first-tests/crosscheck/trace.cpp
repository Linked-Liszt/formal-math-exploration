// Independent complete-trace census. Count subsequences by concatenating two half traces.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Sparse=vector<pair<int,int>>;
Sparse masks(int x,int n){
    map<int,int> count;
    for(int mask=0;mask<(1<<n);++mask){
        int t=1;
        for(int i=n-1;i>=0;--i) if(mask>>i&1)t=2*t+(x>>i&1);
        ++count[t];
    }
    return {count.begin(),count.end()};
}
int main(int argc,char**argv){
    int n=stoi(argv[1]),size=1<<n, half=n/2;
    vector<Sparse> hist(size);
    // Four observations of a trace: its ends, its prefix, its suffix, and a hash of the whole trace.
    using Bins=array<unsigned short,64>;
    vector<array<Bins,4>> projected(size);
    vector<Sparse> left,right;
    for(int x=0;x<(1<<(n-half));++x)left.push_back(masks(x,n-half));
    for(int y=0;y<(1<<half);++y)right.push_back(masks(y,half));
    for(int x=0;x<size;++x){
        vector<unsigned short> counts(2*size);
        for(auto [a,i]:left[x>>half])for(auto [b,j]:right[x% (1<<half)]){
            int length=bit_width((unsigned)b)-1;
            counts[(a<<length)+(b^(1<<length))]+=i*j;
        }
        int mass=0;
        for(unsigned t=1;t<counts.size();++t)if(int c=counts[t]){
            int len=bit_width(t)-1;
            auto &p=projected[x];
            unsigned raw=t^(1u<<len);
            p[0][((raw>>max(0,len-3))%8)*8+(raw%8)]+=c;
            p[1][(t>>max(0,len-6))%64]+=c;
            p[2][t%64]+=c;
            p[3][(t*2654435761u)>>26]+=c;
            hist[x].push_back({t,c}); mass+=c;
        }
        assert(mass==size);
    }
    filesystem::path dir=argv[2]; filesystem::create_directories(dir);
    uint64_t compared=0,full=0;
    for(int block=0;block<size;block+=256){
        auto file=dir/(to_string(n)+"-"+to_string(block));
        if(filesystem::exists(file))continue;
        // A known trial value is safe provided a literal pair attains it, checked at aggregation.
        int m=n/2,central=1;for(int i=1;i<=m;++i)central=central*(m+i)/i;
        int bound=central*(n%2?2:1);
        ofstream out(file.string()+".part");
        for(int x=block;x<min(block+256,size);++x)for(int y=x+1;y<size;++y){
            ++compared;
            bool skip=false;
            for(int p=0;p<4;++p){
                int score=0;
                for(int j=0;j<64;++j)score+=abs(projected[x][p][j]-projected[y][p][j]);
                if(score>bound){skip=true;break;}
            }
            if(skip)continue;
            ++full;
            auto &a=hist[x],&b=hist[y]; size_t i=0,j=0; int overlap=0;
            while(i<a.size()&&j<b.size()){
                if(a[i].first<b[j].first)++i;
                else if(b[j].first<a[i].first)++j;
                else{overlap+=min(a[i].second,b[j].second);++i;++j;}
            }
            if(2*(size-overlap)<=bound)out<<x<<' '<<y<<' '<<2*(size-overlap)<<'\n';
        }
        out.close();filesystem::rename(file.string()+".part",file);
    }
    cout<<n<<" newly visited "<<compared<<" full sparse comparisons "<<full<<endl;
}
