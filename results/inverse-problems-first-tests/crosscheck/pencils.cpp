// Exact injectivity by parity. One uint64_t encodes one incidence row (side <= 7).
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
using Mask = std::uint64_t;
Mask line[49][49];
int center[7], n;
long long checked, full_rank, empty_support;

bool independent(Mask sites) {
    std::array<Mask,49> basis{};
    int rank = 0;
    for (int i=0; i<7; ++i) {
        Mask todo=sites;
        while(todo) {
            Mask row=sites & line[center[i]][std::countr_zero(todo)];
            todo &= ~row;
            while(row) {
                int pivot=std::countr_zero(row);
                if(!basis[pivot]) {basis[pivot]=row; ++rank; break;}
                row ^= basis[pivot];
            }
        }
        if(rank==std::popcount(sites)) return true;
    }
    return false;
}

void enumerate(int depth, int start, Mask forbidden) {
    if(depth==7) {
        ++checked;
        Mask sites=((Mask(1)<<n)-1) & ~forbidden;
        if (!sites) {++empty_support; return;}
        // No cardinality bound and no singleton peeling. If columns are
        // independent over F2, different binary images give different counts.
        if(!independent(sites)) {std::cerr<<"parity kernel\n"; std::exit(1);}
        ++full_rank;
        return;
    }
    for(int p=start;p<=n-(7-depth);++p) {
        if((forbidden>>p)&1) continue;
        Mask joined=forbidden;
        for(int i=0;i<depth;++i) joined |= line[p][center[i]];
        center[depth]=p;
        enumerate(depth+1,p+1,joined);
    }
}

int main() {
    for(int side : {6,7}) {
        n=side*side;
        for(int a=0;a<n;++a) for(int b=0;b<n;++b) if(a!=b) {
            Mask sites=0;
            for(int p=0;p<n;++p)
                if((p%side-a%side)*(b/side-a/side)==(p/side-a/side)*(b%side-a%side))
                    sites |= Mask(1)<<p;
            line[a][b]=sites;
        }
        checked=empty_support=full_rank=0;
        enumerate(0,0,0);
        std::cout<<side<<" total "<<checked<<" empty "<<empty_support
                 <<" full positive rank "<<full_rank<<std::endl;
    }
}
