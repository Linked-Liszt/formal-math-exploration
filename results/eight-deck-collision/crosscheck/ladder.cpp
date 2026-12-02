// Enumerate one-mark differences by a sequence of nested interpolation lattices.
// Compile with GNU C++20. The largest run (72,9) uses under 4 GiB.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using Wide = __uint128_t;
struct Packing {
    Wide mask=0,guard=0;
    Wide neg(Wide v) const {return (guard-v)&mask;}
};
Packing halfKey,quarterKey;
struct Sum {Wide half=0,quarter=0; U eighth=0,moment=0;};
Sum operator+(Sum a,Sum b){
    return {(a.half+b.half)&halfKey.mask,(a.quarter+b.quarter)&quarterKey.mask,
            a.eighth+b.eighth,a.moment+b.moment};
}
Sum operator-(Sum a){
    return {halfKey.neg(a.half),quarterKey.neg(a.quarter),0-a.eighth,0-a.moment};
}
int n,k;
U binom[74][10];
vector<Sum> cols;
U mix(U x){
    x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;
    return x*0xc4ceb9fe1a85ec53ULL^(x>>17);
}
// The odd part of j! is invertible modulo every power of two.
U scaled(int i,int offset,int step,int j){
    U prod=1,odd=1;
    for(int a=0;a<j;a++){
        prod*=U(i-offset-step*a);
        unsigned t=a+1;
        odd*=t>>__builtin_ctz(t);
    }
    U inv=1;
    for(int a=0;a<6;a++) inv*=2-odd*inv;
    return prod*inv;
}
void init(){
    cols.resize(n);
    for(int i=0;i<n;i++){
        binom[i][0]=1;
        for(int j=1;j<=min(i,k);j++)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];
        for(int j=0;j<k;j++)cols[i].moment+=mix(0x97b68ab80a7133f5ULL+j)*binom[i][j];
    }
    for(int level=1;level<=3;level++){
        int off=0;
        for(int j=1;j<k;j++){
            int bits=level*j+j-__builtin_popcount(unsigned(j));
            U mod=U(1)<<bits;
            if(level==3){
                if(j!=k-1)continue;
                for(int i=0;i<n;i++)
                    cols[i].eighth=scaled(i,7,8,j)<<(64-bits);
            }else{
                auto& pack=level==1?halfKey:quarterKey;
                pack.mask|=Wide(mod-1)<<off;
                pack.guard|=Wide(mod)<<off;
                for(int i=0;i<n;i++){
                    Wide val=scaled(i,(1<<level)-1,1<<level,j)&(mod-1);
                    (level==1?cols[i].half:cols[i].quarter)|=val<<off;
                }
                off+=bits+1;
            }
        }
        assert(off<=128);
    }
}
struct Group {
    vector<int> pos;
    vector<Sum> lo,hi;
    uint32_t size,base;
    vector<Sum> block(int l,int r){
        vector<Sum> rows(1);
        for(int i=l;i<r;i++){
            int len=rows.size();rows.resize(3*len);
            for(int j=0;j<len;j++){
                rows[j+len]=rows[j]+cols[pos[i]];
                rows[j+2*len]=rows[j]+(-cols[pos[i]]);
            }
        }
        return rows;
    }
    Group(vector<int> p):pos(p){
        int mid=p.size()/2;
        lo=block(0,mid);hi=block(mid,p.size());
        base=lo.size();size=base*hi.size();
        assert(uint64_t(base)*hi.size()==size);
    }
    Sum at(uint32_t code)const{return lo[code%base]+hi[code/base];}
    void decode(uint32_t code,string& d)const{
        for(int i:pos){d[i]=".+-"[code%3];code/=3;}
    }
};
Wide key(Sum a,int stage){
    switch(stage){case 0:return a.half;case 1:return a.quarter;
                 case 2:return a.eighth;default:return a.moment;}
}
// Store only the trit code. Recompute the complete key after bucket retrieval.
struct Table{
    const Group& g;
    int stage;
    uint32_t mask;
    vector<uint32_t> start,codes;
    uint32_t bin(Wide v)const{return mix(U(v)^mix(U(v>>64)))&mask;}
    Table(const Group& group,int s):g(group),stage(s){
        uint32_t buckets=1;
        while(buckets<g.size/2 && buckets<(1u<<26))buckets*=2;
        mask=buckets-1;start.resize(buckets+1);codes.resize(g.size);
        for(auto high:g.hi)for(auto low:g.lo)++start[bin(key(high+low,stage))+1];
        for(unsigned j=0;j<buckets;j++)start[j+1]+=start[j];
        auto cursor=start;
        uint32_t code=0;
        for(auto high:g.hi)for(auto low:g.lo)
            codes[cursor[bin(key(high+low,stage))]++]=code++;
    }
    template<class F>void matches(Sum prev,F f)const{
        Wide target=key(-prev,stage);auto b=bin(target);
        for(auto i=start[b];i<start[b+1];i++){
            auto code=codes[i];auto a=g.at(code);
            if(key(a,stage)==target)f(code,prev+a);
        }
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;
    n=stoi(argv[1]);k=stoi(argv[2]);
    if(n<k||n>72||k<3||k>9)return 2;
    init();vector<int> even,others[3];
    for(int i=1;i<n;i++){
        if(i%2==0)even.push_back(i);
        else if(i%4==1)others[0].push_back(i);
        else if(i%8==3)others[1].push_back(i);
        else others[2].push_back(i);
    }
    auto mid=even.begin()+even.size()/2;
    Group a({even.begin(),mid}),b({mid,even.end()}),
        c(others[0]),d(others[1]),e(others[2]);
    // Store the smaller even piece, scan the larger in restartable ranges.
    Table tb(a,0),tc(c,1),td(d,2),te(e,3);
    string dir=argv[3];filesystem::create_directories(dir);
    uint32_t stride=max(1u,(b.size+80)/81);
    for(uint32_t l=0;l<b.size;l+=stride){
        string path=dir+"/"+to_string(l)+".ok";
        if(filesystem::exists(path))continue;
        ofstream out(path+".part");out.exceptions(ios::badbit|ios::failbit);
        for(uint32_t ib=l;ib<min(l+stride,b.size);ib++){
            tb.matches(b.at(ib)+cols[0],[&](auto ia,Sum ab){
                tc.matches(ab,[&](auto ic,Sum abc){
                    td.matches(abc,[&](auto id,Sum abcd){
                        te.matches(abcd,[&](auto ie,Sum){
                            string v(n,'.');v[0]='+';
                            a.decode(ia,v);b.decode(ib,v);c.decode(ic,v);
                            d.decode(id,v);e.decode(ie,v);
                            for(int j=0;j<k;j++){
                                int64_t s=0;
                                for(int i=0;i<n;i++)
                                    s+=int64_t(binom[i][j])*((v[i]=='+')-(v[i]=='-'));
                                if(s)return;
                            }
                            out<<v<<'\n';
                        });
                    });
                });
            });
        }
        out.close();filesystem::rename(path+".part",path);
    }
    cout<<"COMPLETE "<<n<<" "<<k<<" "<<b.size<<" "<<stride<<endl;
}
