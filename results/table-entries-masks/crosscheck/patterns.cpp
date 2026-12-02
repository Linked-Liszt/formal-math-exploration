// Generate necklaces on the *logarithms* of the colors, then change basis to
// the submission's numeric lag labels. Independent of inverse-anchor testing.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>
using W=uint32_t;
int p,h,w,lag[31];
W full;
std::vector<W> keys;
void generate(int next,int left,W bits){
    if(left){
        for(;next+left<=h;next++)generate(next+1,left-1,bits|(1u<<next));
        return;
    }
    auto x=bits;
    for(int i=0;i<h;i++){
        if(x<bits)return;
        x=((x<<1)|(x>>(h-1)))&full;
    }
    W best=UINT32_MAX;
    for(int i=0;i<h;i++){
        if(!bits || (x&1)){
            W y=0;for(W b=x;b;b&=b-1)y|=1u<<(lag[std::countr_zero(b)]-1);
            best=std::min(best,y);
        }
        x=((x<<1)|(x>>(h-1)))&full;
    }
    keys.push_back(best);
}
int main(int argc,char**argv){
    p=atoi(argv[1]);w=atoi(argv[2]);h=p/2;full=(1u<<h)-1;
    int a=1;
    for(int i=0;i<h;i++){lag[i]=std::min(a,p-a);a=2*a%p;}
    generate(0,w,0);
    std::sort(keys.begin(),keys.end());
    if(std::adjacent_find(keys.begin(),keys.end())!=keys.end())return 2;
    return fwrite(keys.data(),4,keys.size(),stdout)!=keys.size();
}
