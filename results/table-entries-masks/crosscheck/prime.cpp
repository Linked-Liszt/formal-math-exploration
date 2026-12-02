// Arithmetic in F2[x]/(1+x+...+x^(p-1)), degree p-1 coordinates.
// A regular p-gon maps two-to-one to this quotient (mask and complement).
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <immintrin.h>
#include <vector>
using U=uint64_t;
int p,h,k,small,high_count,lo,colors[32],stride=1;
U full,gen,cosets,examined,visited;
U reduce(U a){return (a>>(p-1))?(a^full):a;}
U mul(U a,U b){
    auto prod=_mm_clmulepi64_si128(_mm_set_epi64x(0,a),_mm_set_epi64x(0,b),0);
    U left=_mm_extract_epi64(prod,1),right=_mm_cvtsi128_si64(prod);
    return reduce((right&full)^(right>>p)^(left<<(64-p)));
}
U power(U a,U e){
    U r=1;
    while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;
}
void setup(){
    assert(p==11||p==59||p==61);
    full=(U(1)<<p)-1;h=p/2;
    U orbit=0;int x=1;
    for(int i=0;i<h;i++){
        colors[i]=std::min(x,p-x);orbit|=U(1)<<colors[i];x=x*2%p;
    }
    assert(std::popcount(orbit)==h && x==p-1);
    U q=U(1)<<h, order=q+1;
    std::vector<U> factors;U tmp=order;
    for(U t=2;t*t<=tmp;t++)if(tmp%t==0){factors.push_back(t);while(tmp%t==0)tmp/=t;}
    if(tmp>1)factors.push_back(tmp);
    for(U a=2;;a++){
        gen=power(a,q-1);
        assert(power(gen,order)==1);
        bool ok=true;
        for(U d:factors)if(power(gen,order/d)==1)ok=false;
        if(ok)break;
    }
    cosets=order/p;
}
bool examine(unsigned b){
    unsigned rotated=b;
    for(int i=1;i<h;i++){
        rotated=(rotated>>1)|((rotated&1)<<(h-1));
        if(rotated<b)return false;
    }
    if(visited++ % stride)return false;
    examined++;
    U goal=k%2;
    for(int i=0;i<h;i++){
        int c=lo+(((b>>i)&1)^(small!=high_count));
        if(c%2)goal|=(U(1)<<colors[i])|(U(1)<<(p-colors[i]));
    }
    U root=power(reduce(goal),U(1)<<(p-2));
    assert(mul(root,root)==reduce(goal));
    // Test all translation cosets, both orientations included. Eight independent
    // progressions reduce the latency of multiply-by-generator.
    U masks[8];masks[0]=root;
    for(int i=1;i<8;i++)masks[i]=mul(masks[i-1],gen);
    U step=power(gen,8);
    for(U j=0;j<(root?cosets:1);j+=8)for(int i=0;i<8 && j+i<(root?cosets:1);i++){
        U a=masks[i];masks[i]=mul(a,step);
        int w=std::popcount(a);
        if(w==p-k)a^=full;
        else if(w!=k)continue;
        bool ok=true;
        for(int s=1;s<=h;s++){
            int m=std::popcount(a&((a>>s)|(a<<(p-s))));
            if(m<lo||m>lo+1){ok=false;break;}
        }
        if(ok){printf(" hit %llu",(unsigned long long)a);return true;}
    }
    return false;
}
bool choose(int i,int left,unsigned mask){
    if(!left)return examine(mask);
    for(;i+left<=h;i++)if(choose(i+1,left-1,mask|(1u<<i)))return true;
    return false;
}
int main(int argc,char**argv){
    if(auto s=getenv("ORBIT_STRIDE"))stride=atoi(s);
    assert(stride>=1);p=atoi(argv[1]);setup();
    for(int i=2;i<argc;i++){
        k=atoi(argv[i]);lo=k*(k-1)/(p-1);high_count=k*(k-1)%(p-1)/2;
        small=std::min(high_count,h-high_count);examined=visited=0;
        printf("%d %d",p,k);fflush(stdout);bool ok=choose(0,small,0);
        printf(" %s patterns=%llu\n",ok?"yes":(stride==1?"no":"sample only"),(unsigned long long)examined);fflush(stdout);
    }
    return 0;
}
