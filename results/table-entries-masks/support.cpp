// Filter graph6 output of genbg -cd2 n n, with 2 <= n <= 7.
// Input numbering is first color class followed by second color class.
#include <cstdint>
#include <array>
#include <algorithm>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <string>

constexpr std::array<int,8> fact{1,1,2,6,24,120,720,5040};
uint64_t labeled(int n,const std::array<unsigned,7> &row){
    // Row permutations preserve the multiset of incident column degrees.
    std::array<unsigned,7> cols{},signature{},options{},images{};
    std::array<int,128> multiplicity{};
    int colFactor=1;
    for(int j=0;j<n;j++){
        for(int i=0;i<n;i++)cols[j]|=((row[i]>>j)&1)<<i;
        colFactor*=++multiplicity[cols[j]];
        int degree=std::popcount(cols[j]);
        for(int i=0;i<n;i++)if(row[i]>>j&1)signature[i]+=1u<<(3*(degree-1));
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(signature[i]==signature[j])options[i]|=1u<<j;
    int rowCount=0;
    auto search=[&](auto &&self,int i,unsigned used)->void {
        if(i==n){
            std::array<unsigned,7> moved{};
            for(int j=0;j<n;j++){
                for(unsigned v=cols[j];v;v&=v-1)moved[j]|=images[std::countr_zero(v)];
                if(!multiplicity[moved[j]])return;
            }
            // A row permutation is a bijection on column types, so distinct
            // input column types stay distinct.
            for(int j=0;j<n;j++)
                if(multiplicity[moved[j]]!=multiplicity[cols[j]])return;
            ++rowCount;return;
        }
        for(unsigned opt=options[i]&~used;opt;opt&=opt-1){
            unsigned bit=opt&-opt;images[i]=bit;self(self,i+1,used|bit);
        }
    };
    search(search,0,0);
    int group=rowCount*colFactor;
    if(!group || fact[n]*fact[n]%group)throw std::logic_error("stabilizer");
    return fact[n]*fact[n]/group;
}

int main(int argc,char** argv){
    if(argc!=2)return 2;
    int n=std::stoi(argv[1]), limit=1<<n;
    if(n<2||n>7)return 2;
    uint64_t input=0,blocks=0,mass=0;
    for(std::string line;std::getline(std::cin,line);){
        if(line.size()!=size_t(1+(n*(2*n-1)+5)/6)||line[0]!=63+2*n)
            throw std::runtime_error("graph6 header");
        std::array<unsigned,7> row{};
        for(int j=1,bit=0;j<2*n;j++)for(int i=0;i<j;i++,bit++){
            if(!((line[1+bit/6]-63)>>(5-bit%6)&1))continue;
            if(i>=n||j<n)throw std::runtime_error("unexpected colors");
            row[i]|=1u<<(j-n);
        }
        std::array<unsigned,128> nbr{};
        bool strong=true;
        for(int s=1;s<limit-1;s++){
            nbr[s]=nbr[s&(s-1)]|row[std::countr_zero(unsigned(s))];
            if(std::popcount(nbr[s])<=std::popcount(unsigned(s))){strong=false;break;}
        }
        input++;blocks+=strong;
        if(strong)mass+=labeled(n,row);
    }
    if(!std::cin.eof())return 3;
    std::cout<<input<<" "<<blocks<<" "<<mass<<"\n";
}
