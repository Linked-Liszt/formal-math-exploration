// Exact autocorrelation censuses. Peak storage one sorted vector per (span,weight).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using Deck=array<unsigned char,40>;
U reflect(U s,int last){
    U r=0;
    for(U a=s;a;a&=a-1)r|=U(1)<<(last-countr_zero(a));
    return r;
}
U rotate_mask(U s,int m,int k){return ((s>>k)|(s<<(m-k)))&((U(1)<<m)-1);}
bool least(U s,int m,bool circle){
    if(!circle)return s<=reflect(s,m);
    for(U t:{s,reflect(s,m-1)})for(U bits=t;bits;bits&=bits-1)
        if(rotate_mask(t,m,countr_zero(bits))<s)return false;
    return true;
}
Deck profile(U s,int m,bool circle){
    Deck d{};
    for(int i=1;i<=(circle?m/2:m);i++)
        d[i]=circle?popcount(s&rotate_mask(s,m,i))/(2*i==m?2:1):popcount(s&(s>>i));
    return d;
}
map<int,int> count_row(int m,int n,bool circle){
    vector<Deck> v;
    int k=n-(circle?1:2);
    U ceiling=U(1)<<(m-1);
    for(U inner=(U(1)<<k)-1;inner<ceiling;){
        U s=1|(inner<<1);
        if(!circle)s|=U(1)<<m;
        if(least(s,m,circle))v.push_back(profile(s,m,circle));
        if(!inner)break;
        U lo=inner&-inner,raised=inner+lo;
        inner=raised|(((raised^inner)>>2)/lo);
    }
    sort(v.begin(),v.end());
    map<int,int> h;
    for(size_t i=0;i<v.size();){
        size_t j=i+1;while(j<v.size()&&v[j]==v[i])j++;
        h[j-i]++;
        if(circle&&n==6&&j-i>=5){
            assert(j-i==5&&m%31==0);
            for(int a=1;a<=m/2;a++)assert(v[i][a]==(a%(m/31)==0));
        }
        i=j;
    }
    return h;
}
int main(){
    // Difference histograms count occurrences, including coincident distances.
    auto mask=[](initializer_list<int> x){U m=0;for(int a:x)m|=U(1)<<a;return m;};
    for(auto [a,b]:{pair{mask({0,1,2,6,8,11}),mask({0,1,6,7,9,11})},
                    pair{mask({0,1,4,10,12,17}),mask({0,1,8,11,13,17})}}){
        int d=bit_width(a)-1;
        assert(a!=b&&a!=reflect(b,d)&&profile(a,d,false)==profile(b,d,false));
        assert(profile(a,d,false)!=profile(b^6,d,false)); // move one mark one slot
    }
    for(int m=1;m<=29;m++){
        map<int,int> histogram;
        for(int n=2;n<=min(m+1,m==26?27:9);n++){
            auto h=count_row(m,n,false);
            if(n<=9)assert(h.rbegin()->first<=(n<=5?1:2));
            for(auto [k,v]:h)histogram[k]+=v;
            if(n>=6&&n<=9)cout<<"line "<<m<<" "<<n<<" double "<<h[2]<<"\n";
            if(m==26&&h.count(4))assert(n==14);
        }
        if(m==26){assert(histogram[2]==5769&&histogram[4]==1&&histogram.rbegin()->first==4);}
    }
    for(int m=6;m<=36;m++){
        auto h=count_row(m,6,true);cout<<"circle "<<m;
        for(auto [k,v]:h)cout<<" "<<k<<"x"<<v;
        cout<<"\n";
        if(m==31)assert(h[5]==1);
        if(m==33)assert((h==map<int,int>{{1,16493},{2,285}}));
    }
}
