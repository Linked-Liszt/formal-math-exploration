// F₂[C_p] cyclic convolution. The even-parity ideal is F_(2^(p-1))
// for the supported primes. CPU needs x86 PCLMULQDQ.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <immintrin.h>
using U=uint64_t;
int p,h;
U full,one;
U prod(U a,U b){
    auto v=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
    U l=_mm_cvtsi128_si64(v), r=_mm_extract_epi64(v,1);
    return (l&full)^(l>>p)^(r<<(64-p));
}
U power(U a,U n){
    U r=one;
    while(n){if(n&1)r=prod(r,a);a=prod(a,a);n>>=1;}
    return r;
}
U scale(U a,int u){
    U b=0;
    while(a){int i=std::countr_zero(a);a&=a-1;b|=U(1)<<(i*u%p);}
    return b;
}

bool validate(U mask,int k,int lo,U high){
    if(std::popcount(mask)!=k)return false;
    for(int d=1;d<=h;d++){
        U rot=((mask<<d)&full)|(mask>>(p-d));
        if(std::popcount(mask&rot)!=lo+int(high>>d&1))return false;
    }
    std::cout<<"FOUND";
    for(int d=0;d<p;d++)if(mask>>d&1)std::cout<<" "<<d;
    std::cout<<"\n";
    return true;
}
bool scan(const std::vector<U> &units,U root,int k,int lo,U high){
    U sign=(k%2)?full:0;
    if(!root)return validate(sign,k,lo,high);
    size_t i=0;
#if defined(__AVX512VPOPCNTDQ__) && defined(__VPCLMULQDQ__)
    const auto R=_mm512_set1_epi64(root),F=_mm512_set1_epi64(full);
    const auto shift=_mm_cvtsi64_si128(p),back=_mm_cvtsi64_si128(64-p);
    auto folded=[&](__m512i product){
        auto lower=_mm512_xor_si512(_mm512_and_si512(product,F),_mm512_srl_epi64(product,shift));
        auto upper=_mm512_sll_epi64(_mm512_bsrli_epi128(product,8),back);
        return _mm512_xor_si512(lower,upper); // low limb of each lane
    };
    for(;i+8<=units.size();i+=8){
        auto u=_mm512_loadu_si512(units.data()+i);
        auto e=folded(_mm512_clmulepi64_epi128(u,R,0x00));
        auto o=folded(_mm512_clmulepi64_epi128(u,R,0x01));
        auto joined=_mm512_mask_blend_epi64(0xaa,e,_mm512_bslli_epi128(o,8));
        auto masks=_mm512_xor_si512(joined,_mm512_set1_epi64(sign));
        if(i==0){
            U check[8];_mm512_storeu_si512(check,masks);
            for(int j=0;j<8;j++)if(check[j]!=(prod(root,units[j])^sign))
                throw std::logic_error("vector convolution");
        }
        unsigned hits=_mm512_cmpeq_epi64_mask(_mm512_popcnt_epi64(masks),_mm512_set1_epi64(k));
        if(!hits)continue;
        // Two cheap integer-lag filters before inspecting surviving lanes.
        auto screen=[&](auto rot,int d){
            return _mm512_cmpeq_epi64_mask(_mm512_popcnt_epi64(_mm512_and_si512(masks,rot)),
                                           _mm512_set1_epi64(lo+int(high>>d&1)));
        };
        hits&=screen(_mm512_or_si512(_mm512_slli_epi64(masks,1),_mm512_srl_epi64(masks,_mm_cvtsi64_si128(p-1))),1);
        if(!hits)continue;
        hits&=screen(_mm512_or_si512(_mm512_slli_epi64(masks,2),_mm512_srl_epi64(masks,_mm_cvtsi64_si128(p-2))),2);
        while(hits){
            unsigned j=std::countr_zero(hits);hits&=hits-1;
            if(validate(prod(root,units[i+j])^sign,k,lo,high))return true;
        }
    }
#endif
    for(;i<units.size();i++)if(validate(prod(root,units[i])^sign,k,lo,high))return true;
    return false;
}
int main(int argc,char**argv){
    if(argc!=5 && argc!=6)return 2;
    p=std::stoi(argv[1]);h=p/2;
    if(p!=59 && p!=61 && p!=11)return 2;
    int k=std::stoi(argv[2]),start=std::stoi(argv[3]),stop=std::stoi(argv[4]);
    full=(U(1)<<p)-1; one=full^1;
    U group=(U(1)<<h)+1, step=group/p;
    std::vector<U> primes;
    U x=group;
    for(U d=2;d*d<=x;++d)if(x%d==0){
        primes.push_back(d);while(x%d==0)x/=d;
    }
    if(x>1)primes.push_back(x);
    U gen=0;
    for(U raw=2;!gen;++raw){
        U r=raw^((std::popcount(raw)%2)?full:0);
        U b=power(r,group-2);
        bool good=(power(b,group)==one);
        for(U d:primes)if(power(b,group/d)==one)good=false;
        if(good)gen=b;
    }
    // Confirm our quotient order and the implementation's Frobenius action.
    U t=1;
    for(int i=1;i<p-1;i++){t=2*t%p;if(t==1)throw std::logic_error("reducible");}
    if(2*t%p!=1 || power(gen,U(1)<<h)!=scale(gen,p-1))throw std::logic_error("field");
    std::vector<U> units(step/2+1); units[0]=one;
    for(U j=1;j<units.size();++j)units[j]=prod(units[j-1],gen);
    int lo=k*(k-1)/(p-1),nh=k*(k-1)%(p-1)/2,rare=std::min(nh,h-nh);
    auto test=[&](U sym){
        U high=(rare==nh)?sym:(sym^(full^1));
        U target=high^((lo%2)?(full^1):0)^(k%2);
        // Project to the even ideal, then take the unique square root.
        U even=target^((k%2)?full:0);
        U root=scale(even,(p+1)/2);
        if(prod(root,scale(root,p-1))!=even)throw std::logic_error("root");
        return scan(units,root,k,lo,high);
    };
    if(argc==6){
        std::ifstream f(argv[5],std::ios::binary|std::ios::ate);
        if(!f || f.tellg()%4)throw std::runtime_error("pattern file");
        int total=f.tellg()/4;
        f.seekg(start*4);
        int id=start;
        for(;id<std::min(total,stop);++id){
            uint32_t bits;if(!f.read(reinterpret_cast<char*>(&bits),4))throw std::runtime_error("short pattern file");
            U pos=U(bits)<<1;
            if(test(pos|scale(pos,p-1)))return 0;
        }
        std::cout<<(id==total?"END":"PART")<<" ids ["<<start<<","<<id<<") units="<<step<<"\n";
        return 0;
    }
    U m=(U(1)<<rare)-1;
    int id=0;
    while(m<(U(1)<<h)){
        U sym=(m<<1)|scale(m<<1,p-1);
        bool first=true;
        // Normalize *among representatives containing lag 1*. All nonempty
        // exceptions can be moved there by a unit.
        if(m && !(m&1))first=false;
        for(int u=2;u<=h&&first;u++){
            U b=scale(sym,u);
            if((b&2) && (b&((U(2)<<h)-2))<(m<<1))first=false;
        }
        if(first){
            if(id>=stop)break;
            if(id++>=start){
                if(test(sym))return 0;
            }
        }
        if(!m){m=U(1)<<h;break;}
        U bit=m&-m,carry=m+bit;m=carry|(((carry^m)>>2)/bit);
    }
    std::cout<<(m>=(U(1)<<h)?"END":"PART")<<" ids ["<<start<<","<<id<<") units="<<step<<"\n";
}
