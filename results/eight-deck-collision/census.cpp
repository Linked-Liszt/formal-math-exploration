// C++17, n <= 63. Bit i is the i-th symbol read, starting at the left.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using U = uint64_t;
using namespace std;
struct Pair { U plus=0, minus=0; };
using Key = array<unsigned short,8>;
int n,k;
U C[65][9], singlePos[65], twoPos[65][65], seed=7;
U fresh(){ seed ^= seed<<13; seed ^= seed>>7; seed ^= seed<<17; return seed; }
U bit(int i){return U(1)<<i;}
U all;
struct Item {Pair p; U moment;};
struct Record {Key key; Item v;};
U counts[4]; // even halves, odd halves, difference candidates, full comparisons
string word(U a){string s; for(int i=0;i<n;++i)s+=a&bit(i)?'1':'0'; return s;}
vector<U> deck(U a){
    vector<U> d(2<<k); d[1]=1;
    for(int i=0;i<n;++i)
        for(int j=(1<<k)-1;j>=1;--j)d[2*j+bool(a&bit(i))]+=d[j];
    return d;
}
using Subset=pair<U,U>;
void subsets(const vector<pair<int,U>>& cols, int l,int r,U sum,U mask,vector<Subset>& out){
    if(l==r){out.emplace_back(sum,mask);return;}
    subsets(cols,l+1,r,sum,mask,out);
    subsets(cols,l+1,r,sum+cols[l].second,mask|bit(cols[l].first),out);
}
void complete(Pair p){
    ++counts[2];
    U constant=0;
    vector<pair<int,U>> cols;
    for(int i=0;i<n;++i){
        U coeff=0;
        for(int j=0;j<n;++j){
            U h=twoPos[min(i,j)][max(i,j)];
            if(p.plus&bit(j))coeff+=h;
            if(p.minus&bit(j))coeff-=h;
            if(j>=i)continue;
            if((p.plus&bit(j)) && (p.plus&bit(i)))constant+=h;
            if((p.minus&bit(j)) && (p.minus&bit(i)))constant-=h;
        }
        if(!((p.plus|p.minus)&bit(i)))cols.emplace_back(i,coeff);
    }
    vector<Subset> a,b;
    int mid=cols.size()/2;
    subsets(cols,0,mid,0,0,a); subsets(cols,mid,cols.size(),0,0,b);
    sort(a.begin(),a.end());
    for(auto [s,m]:b){
        U target=0-constant-s;
        for(auto it=lower_bound(a.begin(),a.end(),Subset{target,0});it!=a.end()&&it->first==target;++it){
            U common=m|it->second;
            ++counts[3];
            if(deck(p.plus|common)==deck(p.minus|common))
                cout<<"PAIR "<<word(p.plus|common)<<" "<<word(p.minus|common)<<'\n';
        }
    }
}
int denom;
int weights[65][8];
void quarters(const vector<int>& pos,int l,int r,Key sum,Item v,vector<Record>& out,bool neg){
    if(l==r){
        if(neg)for(int j=0;j<k;++j)sum[j]=(-sum[j])&(denom-1);
        out.push_back({sum,v});return;
    }
    int i=pos[l];
    // Trim common ends; exchange words so the first difference is positive.
    if(i!=0 && i!=n-1)quarters(pos,l+1,r,sum,v,out,neg);
    for(int sign:{1,-1}){
        if(i==0 && sign<0)continue;
        Key t=sum; Item w=v;
        for(int j=0;j<k;++j)t[j]=(sum[j]+sign*weights[i][j])&(denom-1);
        if(sign>0){w.p.plus|=bit(i);w.moment+=singlePos[i];}
        else{w.p.minus|=bit(i);w.moment-=singlePos[i];}
        quarters(pos,l+1,r,t,w,out,neg);
    }
}
void halves(int parity,unordered_multimap<U,Pair>& even){
    vector<int> pos;
    // Scaled coefficients of (1+t)^(+/- 1/2) mod t^k.
    int64_t scale[8]; scale[0]=denom;
    for(int j=1;j<k;++j)scale[j]=scale[j-1]*((parity?1:-1)-2*(j-1))/(2*j);
    for(int i=parity;i<n;i+=2){
        pos.push_back(i);
        for(int j=0;j<k;++j){
            int64_t v=0;
            for(int a=0;a<=j;++a)v+=int64_t(C[i/2][a])*scale[j-a];
            weights[i][j]=v&(denom-1);
        }
    }
    vector<Record>a,b;
    // Keep constrained endpoints on separate sides when possible.
    quarters(pos,0,pos.size()/2,{}, {},a,false);
    quarters(pos,pos.size()/2,pos.size(),{}, {},b,true);
    auto cmp=[](const Record& x,const Record& y){return x.key<y.key;};
    sort(a.begin(),a.end(),cmp);
    for(const Record& y:b){
        auto range=equal_range(a.begin(),a.end(),y,cmp);
        for(auto it=range.first;it!=range.second;++it){
            ++counts[parity];
            U m=y.v.moment+it->v.moment;
            Pair p{y.v.p.plus|it->v.p.plus,y.v.p.minus|it->v.p.minus};
            if(!parity){even.emplace(m,p);continue;}
            auto match=even.equal_range(-m);
            for(auto t=match.first;t!=match.second;++t)
                complete({p.plus|t->second.plus,p.minus|t->second.minus});
        }
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    n=atoi(argv[1]); k=atoi(argv[2]); if(k<1||k>8||n<k||n>63)return 2;
    denom=1<<(2*(k-1)); all=bit(n)-1;
    for(int i=0;i<=63;++i){
        C[i][0]=1;
        for(int j=1;j<=min(i,8);++j)C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    for(int a=0;a<k;++a){
        U h=fresh();
        for(int i=0;i<n;++i)singlePos[i]+=h*C[i][a];
        for(int b=0;a+b+2<=k;++b){
            h=fresh();
            for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)
                twoPos[i][j]+=h*C[i][a]*C[j-i-1][b];
        }
    }
    unordered_multimap<U,Pair> even;
    halves(0,even); halves(1,even);
    cout<<"DONE "<<n<<" "<<k;
    for(U c:counts)cout<<" "<<c;
    cout<<'\n';
}
