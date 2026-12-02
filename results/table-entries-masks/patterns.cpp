// Emit exception-lag orbit representatives in norm.cpp ID order as uint32s.
// The group acts on unsigned nonzero residues by multiplication.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using Word=uint32_t;
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int p=std::stoi(argv[1]), w=std::stoi(argv[2]), h=p/2;
    if((p!=59&&p!=61&&p!=11)||w<0||w>h/2)return 2;
    std::array<std::array<std::array<Word,1024>,3>,31> images{};
    for(int d=1;d<=h;d++){
        int inv=1;while(inv*d%p!=1)++inv;
        for(int c=0;c<3;c++)for(int s=1;s<1024;s++){
            int i=c*10+std::countr_zero(unsigned(s))+1;
            Word b=0;
            if(i<=h){int t=i*inv%p;b=Word(1)<<(std::min(t,p-t)-1);}
            images[d][c][s]=images[d][c][s&(s-1)]|b;
        }
    }
    auto emit=[](Word m){std::cout.write(reinterpret_cast<const char*>(&m),sizeof(m));};
    if(!w){emit(0);return 0;}
    Word x=(1u<<(w-1))-1;
    while(x<(1u<<(h-1))){
        Word m=(x<<1)|1;
        bool first=true;
        for(Word bits=m&~1u;bits;bits&=bits-1){
            auto &a=images[std::countr_zero(bits)+1];
            if((a[0][m&1023]|a[1][(m>>10)&1023]|a[2][m>>20])<m){first=false;break;}
        }
        if(first)emit(m);
        if(!x)break;
        Word bit=x&-x,carry=x+bit;x=carry|(((carry^x)>>2)/bit);
    }
    if(!std::cout)throw std::runtime_error("write");
}
