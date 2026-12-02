// Binary common-bit solve. Remove only trailing padding on unrestricted rows.
// Input lines are signed differences of equal length (leading +). Output core pairs.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
int k; bool mirror;
U C[110][10];
U hash64(U x){
    x+=0x369dea0f31a53f85ULL;x^=x>>31;x*=0x9e3779b97f4a7c15ULL;return x^(x>>28);
}
using Vec=array<U,36>;
struct Weights{
    int n;
    vector<vector<Vec>> h;
    vector<vector<U>> fingerprint;
    Weights(int len):n(len),h(n,vector<Vec>(n)),fingerprint(n,vector<U>(n)){
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            int r=0;
            // Choose extra indices before the first and AFTER the second mark.
            for(int a=0;a<k-1;a++)for(int b=0;b<k-1-a;b++,r++){
                U w=C[i][a]*C[n-1-j][b];
                h[i][j][r]=w;fingerprint[i][j]+=hash64(99+r)*w;
            }
        }
    }
};
vector<U> deck(const string& w){
    vector<U> a(2<<k);a[1]=1;
    for(char ch:w)for(int j=(1<<k)-1;j>0;j--)a[2*j+int(ch-'0')]+=a[j];
    return a;
}
void solve(const string& v,const Weights& wt){
    int n=v.size(),f=0;
    vector<int> index(n,-1);
    for(int i=0;i<n;i++)if(v[i]=='.')
        index[i]=mirror&&2*i>=n ? index[n-1-i]:f++;
    assert(f<64);
    vector<U> col(f);
    U rhs=0;
    // Use binary variables b (common ones). All equations have a fixed term.
    // Pack the parity of every row for cheap Gaussian elimination over F2.
    vector<U> parity(f);
    U target=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        int a=(v[i]=='+')-(v[i]=='-'), b=(v[j]=='+')-(v[j]=='-');
        if(a==-b)continue;
        U *x,*bits;int s;
        if(a && b){x=&rhs;bits=&target;s=-a;}
        else {int id=index[a?j:i];x=&col[id];bits=&parity[id];s=a+b;}
        *x+=s*wt.fingerprint[i][j];
        U mask=0;
        for(int r=0;r<k*(k-1)/2;r++)mask|=(wt.h[i][j][r]&1)<<r;
        *bits^=mask;
    }
    auto test=[&](U mask){
        string x(n,'0'),y(n,'0');
        for(int i=0;i<n;i++){
            if(index[i]>=0)x[i]=y[i]='0'+((mask>>index[i])&1);
            else {x[i]+=(v[i]=='+');y[i]+=(v[i]=='-');}
        }
        if(deck(x)==deck(y))cout<<x<<' '<<y<<'\n';
    };
    array<U,36> basis{},repr{};
    vector<U> null;
    for(int j=0;j<=f;j++){
        U s=j==f?target:parity[j], bits=j==f?0:U(1)<<j;
        while(s){
            int p=countr_zero(s);
            if(!basis[p])break;
            s^=basis[p];bits^=repr[p];
        }
        if(j==f){
            if(s)return;
            // For small nullity list the entire affine F2 solution space.
            if(null.size()<=unsigned(min(15,(f+1)/2+1))){
                auto visit=[&](auto&& self,int i,U m)->void{
                    if(i<int(null.size())){
                        self(self,i+1,m);self(self,i+1,m^null[i]);return;
                    }
                    U sum=0;
                    for(U t=m;t;t&=t-1)sum+=col[countr_zero(t)];
                    if(sum==rhs)test(m);
                };
                visit(visit,0,bits);return;
            }
        }else if(s){
            int p=countr_zero(s);basis[p]=s;repr[p]=bits;
        }else null.push_back(bits);
    }
    // Large nullity: count all complementary subset sums modulo 2^64.
    int mid=f/2;
    // In a solution, negating all common signs (complement and swap)
    // gives another solution with the same difference. Here enumerate both directly.
    vector<U> sums(size_t(1)<<mid);
    vector<int> head(2*sums.size(),-1),next(sums.size());
    for(unsigned i=0;i<sums.size();i++){
        if(i)sums[i]=sums[i&(i-1)]+col[countr_zero(i)];
        auto bucket=hash64(sums[i])&(head.size()-1);next[i]=head[bucket];head[bucket]=i;
    }
    U sum=0;
    for(U i=0;i<(U(1)<<(f-mid));i++){
        U gray=i^(i>>1);
        if(i){int b=countr_zero(i);sum+=((gray>>b)&1)?col[mid+b]:0-col[mid+b];}
        U want=rhs-sum;
        for(int j=head[hash64(want)&(head.size()-1)];j!=-1;j=next[j])
            if(sums[j]==want)test((gray<<mid)|unsigned(j));
    }
}
int main(int argc,char**argv){
    if(argc!=2&&argc!=3)return 2;
    k=stoi(argv[1]);mirror=argc==3&&string(argv[2])=="reverse";
    if(k<3||k>9)return 2;
    for(int i=0;i<110;i++){C[i][0]=1;for(int j=1;j<=min(i,9);j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
    vector<vector<string>> rows(110);
    for(string v;cin>>v;){
        if(v.size()>109||v[0]!='+'||v.find_first_not_of(".+-")!=string::npos)return 3;
        if(!mirror)v.resize(v.find_last_not_of('.')+1);
        rows[v.size()].push_back(v);
    }
    for(int n=k;n<110;n++)if(!rows[n].empty()){
        Weights wt(n);
        for(const auto& v:rows[n])solve(v,wt);
        cerr<<"core "<<n<<" differences "<<rows[n].size()<<'\n';
    }
}
