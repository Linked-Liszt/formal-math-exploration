// Exact search in F2[C55], followed by integer overlap tests.
// g++ -O3 -march=native -std=c++20 ads55.cpp -o ads55
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <vector>
using U=uint64_t;
constexpr int q=(1<<20)-1;
constexpr U full=(U(1)<<55)-1;
std::vector<int> power(2*q),lg(q+1);
std::vector<U> leftPart(q),rightPart(2*q);
U reflect(U b,int n){
    U v=0;
    for(int j=0;j<n;j++)if((b>>j)&1)v|=U(1)<<((n-j)%n);
    return v;
}
void init(){
    std::fill(lg.begin(),lg.end(),-1);
    int v=1;
    for(int i=0;i<q;i++){
        if(lg[v]>=0)throw std::logic_error("generator order");
        power[i]=power[i+q]=v;lg[v]=i;
        v<<=1;if(v&(1<<20))v^=(1<<20)|9;
    }
    if(v!=1)throw std::logic_error("generator period");
    // Inverse Fourier transform for the Frobenius orbit of a primitive root.
    // Linearity lets us expand all masks with one xor per field element.
    U basis[20]{};
    for(int h=0;h<20;h++)for(int j=0;j<55;j++){
        int x=power[lg[1<<h]+((55-j)%55)*(q/55)],trace=0;
        for(int i=0;i<20;i++){trace^=x;x=power[2*lg[x]];}
        if(trace>1)throw std::logic_error("trace");
        basis[h]|=U(trace)<<j;
    }
    std::vector<U> linear(q+1);
    for(int x=1;x<=q;x++)linear[x]=linear[x&(x-1)]^basis[std::countr_zero(unsigned(x))];
    for(int i=0;i<q;i++){
        leftPart[i]=linear[power[i]];
        rightPart[i]=rightPart[i+q]=reflect(leftPart[i],55);
    }
}
U rotate(U a,int s,int n){return ((a<<s)&((U(1)<<n)-1))|(a>>(n-s));}
int evaluate(U a,int n){
    int v=0;
    for(int j=0;j<n;j++)if((a>>j)&1)v^=power[j*(q/n)];
    return v;
}
std::vector<U> smallParts(U target,int n){
    // Enumerate even-parity length-n blocks, one per rotation; their 55-site
    // repetitions have only the nontrivial order-n Fourier component.
    std::vector<U> result;
    for(U b=0;b<(U(1)<<n);b++){
        if(std::popcount(b)%2)continue;
        bool ok=true;
        for(int j=1;j<n;j++)if(rotate(b,j,n)<b)ok=false;
        if(!ok)continue;
        int f=evaluate(b,n),g=evaluate(reflect(b,n),n);
        int norm=f?power[lg[f]+lg[g]]:0;
        if(norm!=evaluate(target,n))continue;
        U block=0;
        for(int j=0;j<55;j+=n)block|=b<<j;
        result.push_back(block);
    }
    return result;
}
U multiplyShifts(U m,int u){
    U b=0;
    while(m){int j=std::countr_zero(m);m&=m-1;b|=U(1)<<((u*j)%55);}
    return b;
}
bool test(U b,int k,U high){
    if(std::popcount(b)!=k)return false;
    int lo=k*(k-1)/54;
    for(int j=1;j<=27;j++)
        if(std::popcount(b&rotate(b,j,55))!=lo+int((high>>j)&1))return false;
    std::cout<<"FOUND "<<k;
    for(int j=0;j<55;j++)if((b>>j)&1)std::cout<<" "<<j;
    std::cout<<std::endl;return true;
}
// Check the inverse-transform tables on a basis of the entire group algebra.
// At a unit impulse j, the two primitive evaluations are z^j and z^-j.
// Its other inverse components are the constant one and two folded blocks,
// each made even by complementing the impulse's order-5 or order-11 block.
void basisControl(){
    for(int j=0;j<55;j++){
        int e=(q/55)*j;
        U small=full;
        for(int i=0;i<55;i++){
            if(i%5!=j%5)small^=U(1)<<i;
            if(i%11!=j%11)small^=U(1)<<i;
        }
        if((small^leftPart[e]^rightPart[q-e])!=(U(1)<<j))
            throw std::logic_error("inverse transform of a unit impulse");
    }
    std::cout<<"all 55 impulse round trips passed"<<std::endl;
}
int main(int argc,char**argv){
    if(argc==2 && std::string_view(argv[1])=="--control"){
        init();basisControl();return 0;
    }
    if(argc!=4)return 2;
    int k=atoi(argv[1]),chunk=atoi(argv[2]),chunks=atoi(argv[3]);
    if((k!=2 && k!=3 && (k<24 || k>26)) || chunk<0 || chunk>=chunks)return 2;
    init();int lo=k*(k-1)/54,ones=(k*(k-1)%54)/2,cases=0,done=0;
    for(U m=(U(1)<<ones)-1;m<(U(1)<<27);){
        U h=(m<<1)|reflect(m<<1,55);
        U bit=m&-m,carry=m+bit;m=carry|(((m^carry)>>2)/bit);
        bool first=true;
        for(int u=2;u<55;u++)if(std::gcd(u,55)==1 && multiplyShifts(h,u)<h){first=false;break;}
        if(!first)continue;
        if(cases++%chunks!=chunk)continue;
        ++done;
        U parity=h ^ ((lo%2)?full-1:0) ^ (k%2);
        int t=evaluate(parity,55);
        auto fold=[&](int n){
            U b=0;
            for(int j=0;j<55;j++)if((parity>>j)&1)b^=U(1)<<(j%n);
            return b;
        };
        for(U a:smallParts(fold(5),5))for(U b:smallParts(fold(11),11)){
            U small=a^b^((k%2)?full:0);
            if(t){
                const U* rev=&rightPart[q+lg[t]];
                for(int i=0;i<q;i++)
                    if(test(small^leftPart[i]^rev[-i],k,h))return 0;
            }else{
                if(test(small,k,h))return 0;
                for(int i=0;i<q;i++)
                    if(test(small^leftPart[i],k,h)||test(small^rightPart[i],k,h))return 0;
            }
        }
    }
    std::cout<<"EXHAUST "<<k<<" chunk "<<chunk<<"/"<<chunks<<" cases "<<done<<" of "<<cases<<std::endl;
}
