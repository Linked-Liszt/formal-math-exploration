// Batched counterpart to prime.cpp. Uses Hamming distances, invariant under
// complementation, to screen both lifts simultaneously. Needs AVX512 VPOPCNT
// and VPCLMUL. Output is a half-open range of patterns exhausted, or a witness.
#define main prime_scalar_main
#include "prime.cpp"
#undef main
#include <fstream>
constexpr unsigned block=16384;
alignas(64) U prefix[block];
U stride_power;
bool test(U raw){
    int weight=std::popcount(raw);
    if(weight!=k && weight!=p-k)return false;
    U mask=weight==k?raw:raw^full;
    for(int s=1;s<=h;s++){
        int c=std::popcount(mask&((mask<<(p-s))|(mask>>s)));
        if(c<lo||c>lo+1)return false;
    }
    printf("FOUND %llu\n",(unsigned long long)mask);return true;
}
bool fiber(unsigned pattern){
    U goal=k%2;
    for(int i=0;i<h;i++){
        int c=lo+(((pattern>>i)&1)^(small!=high_count));
        if(c%2)goal|=(U(1)<<(i+1))|(U(1)<<(p-i-1));
    }
    U root=power(reduce(goal),U(1)<<(p-2));
    if(!root)return test(0);
    assert(mul(root,root)==reduce(goal));
    // Reversal fixes the unique square root and inverts the norm kernel.
    const U count=cosets/2+1;
    const auto mask=_mm512_set1_epi64(full);
    const auto even_lo=_mm512_setr_epi64(0,8,2,10,4,12,6,14);
    const auto even_hi=_mm512_setr_epi64(1,9,3,11,5,13,7,15);
    auto right=_mm_cvtsi64_si128(p), fold=_mm_cvtsi64_si128(64-p);
    auto one_wrap=_mm_cvtsi64_si128(p-1), two_wrap=_mm_cvtsi64_si128(p-2);
    for(U base=0;base<count;base+=block,root=mul(root,stride_power)){
        auto r=_mm512_set1_epi64(root);
        unsigned stop=std::min<U>(block,count-base),i=0;
        for(;i+8<=stop;i+=8){
            auto u=_mm512_load_si512(prefix+i);
            auto a=_mm512_clmulepi64_epi128(u,r,0), b=_mm512_clmulepi64_epi128(u,r,1);
            auto l=_mm512_permutex2var_epi64(a,even_lo,b);
            auto hiword=_mm512_permutex2var_epi64(a,even_hi,b);
            auto bits=_mm512_and_si512(mask,l)^_mm512_srl_epi64(l,right)^_mm512_sll_epi64(hiword,fold);
            if(!base&&!i){
                alignas(64) U samples[8];_mm512_store_si512(samples,bits);
                for(unsigned j=0;j<8;j++)assert(reduce(samples[j])==mul(root,prefix[j]));
            }
            auto weights=_mm512_popcnt_epi64(bits);
            unsigned hits=_mm512_cmpeq_epi64_mask(weights,_mm512_set1_epi64(k)) |
                          _mm512_cmpeq_epi64_mask(weights,_mm512_set1_epi64(p-k));
            if(!hits)continue;
            auto match=[&](auto rot,int s){
                int delta=2*(k-lo-(((pattern>>(s-1))&1)^(small!=high_count)));
                return _mm512_cmpeq_epi64_mask(_mm512_popcnt_epi64((rot^bits)&mask),_mm512_set1_epi64(delta));
            };
            hits&=match(_mm512_slli_epi64(bits,1)|_mm512_srl_epi64(bits,one_wrap),1);
            if(!hits)continue;
            hits&=match(_mm512_slli_epi64(bits,2)|_mm512_srl_epi64(bits,two_wrap),2);
            while(hits){
                int j=std::countr_zero(hits);hits&=hits-1;
                if(test(mul(root,prefix[i+j])))return true;
            }
        }
        for(;i<stop;i++)if(test(mul(root,prefix[i])))return true;
    }
    return false;
}
int main(int argc,char**argv){
    p=atoi(argv[1]);k=atoi(argv[2]);setup();lo=k*(k-1)/(p-1);
    high_count=k*(k-1)%(p-1)/2;small=std::min(high_count,h-high_count);
    prefix[0]=1;
    for(unsigned j=1;j<block;j++)prefix[j]=mul(prefix[j-1],gen);
    stride_power=mul(prefix[block-1],gen);
    unsigned start=atoi(argv[4]),end=atoi(argv[5]);
    std::ifstream in(argv[3],std::ios::binary);in.seekg(4ULL*start);
    for(unsigned j=start;j<end;j++){
        unsigned m;in.read((char*)&m,4);assert(in && std::popcount(m)==small && (m>>h)==0);
        if(fiber(m))return 0;
    }
    printf("exhaust %u %u\n",start,end);
}
