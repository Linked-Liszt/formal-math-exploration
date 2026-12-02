// Recover common bits by intersecting sign constraints in a linear code over F_17.
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
constexpr int P=17;
int mod(int a){return (a%P+P)%P;}
using Row=vector<int>;
using U=uint64_t;
vector<U> deck(const string&w,int k){
    vector<U> d(2<<k);d[1]=1;
    for(char b:w)for(int t=(1<<k)-1;t>=1;--t)d[2*t+(b-'0')]+=d[t];
    return d;
}
void solve(string v,int k){
    v.erase(v.find_last_not_of('.')+1);assert(v[0]=='+');
    int n=v.size();Row d(n),blank;
    for(int i=0;i<n;++i){d[i]=(v[i]=='+')-(v[i]=='-');if(!d[i])blank.push_back(i);}
    vector<Row> bin(n+1,Row(k+1));for(int i=0;i<=n;++i){bin[i][0]=1;if(i)for(int j=1;j<=k;++j)bin[i][j]=mod(bin[i-1][j]+bin[i-1][j-1]);}
    vector<Row> a;
    for(int h=0;h+2<=k;++h)for(int l=0;l+h+2<=k;++l){
        Row row;
        for(int i:blank){
            int val=0;
            for(int j=0;j<n;++j)val+=d[j]*bin[min(i,j)][h]*bin[n-1-max(i,j)][l];
            row.push_back(mod(val));
        }
        a.push_back(row);
    }
    Row pivot,free;int size=blank.size(),rank=0;
    for(int j=0;j<size;++j){
        int u=rank;while(u<(int)a.size()&&!a[u][j])++u;
        if(u==(int)a.size()){free.push_back(j);continue;}
        swap(a[rank],a[u]);int inv=1;while(a[rank][j]*inv%P!=1)++inv;
        for(auto&cell:a[rank])cell=cell*inv%P;
        for(int i=0;i<(int)a.size();++i)if(i!=rank&&a[i][j]){
            int f=a[i][j];for(int s=j;s<size;++s)a[i][s]=mod(a[i][s]-f*a[rank][s]);
            // Earlier NONpivot columns may also have coefficients.
            for(int s:free)a[i][s]=mod(a[i][s]-f*a[rank][s]);
        }
        pivot.push_back(j);++rank;
    }
    a.resize(rank);
    // A pivot must be a nonzero sign. Its residue is the negative of its free-variable sum.
    for(auto &row:a)if(all_of(free.begin(),free.end(),[&](int j){return row[j]==0;}))return;
    int f=free.size(),right=min(12,f/2),left=f-right;
    assert(left<40);
    auto sums=[&](int offset,int count,U mask){
        Row sum(rank);
        for(int t=0;t<count;++t)for(int j=0;j<rank;++j)sum[j]+=((mask>>t&1)?1:-1)*a[j][free[offset+t]];
        for(int &x:sum)x=mod(x);return sum;
    };
    // For each pivot/residue store the bitset of suffix assignments attaining it.
    int states=1<<right,blocks=(states+63)/64;
    vector<vector<U>> bank(rank*P,vector<U>(blocks));
    for(int mask=0;mask<states;++mask){
        auto s=sums(left,right,mask);
        for(int j=0;j<rank;++j)bank[j*P+s[j]][mask/64]|=1ULL<<(mask%64);
    }
    Row initial=sums(0,left,0);
    for(U idx=0;idx<(1ULL<<left);++idx){
        U mask=idx^(idx>>1);
        if(idx){
            int t=countr_zero(idx);int change=(mask>>t&1)?2:-2;
            for(int j=0;j<rank;++j)initial[j]=mod(initial[j]+change*a[j][free[t]]);
        }
        vector<U> allowed(blocks,~0ULL);
        if(states%64)allowed.back()=(1ULL<<(states%64))-1;
        for(int j=0;j<rank;++j){
            int p=mod(1-initial[j]),q=mod(-1-initial[j]);
            U nonempty=0;
            for(int b=0;b<blocks;++b)nonempty|=(allowed[b]&=bank[j*P+p][b]|bank[j*P+q][b]);
            if(!nonempty)break;
        }
        for(int b=0;b<blocks;++b)while(allowed[b]){
            int suffix=64*b+countr_zero(allowed[b]);allowed[b]&=allowed[b]-1;
            auto s=sums(left,right,suffix);Row signs(size);
            for(int j=0;j<rank;++j){int t=mod(-s[j]-initial[j]);assert(t==1||t==P-1);signs[pivot[j]]=t==1;}
            U bits=mask+(U(suffix)<<left);for(int t=0;t<f;++t)signs[free[t]]=bits>>t&1;
            string x(n,'0'),y(n,'0');for(int i=0;i<n;++i){x[i]+=d[i]>0;y[i]+=d[i]<0;}
            for(int t=0;t<size;++t)x[blank[t]]=y[blank[t]]='0'+signs[t];
            if(deck(x,k)==deck(y,k))cout<<x<<" "<<y<<'\n';
        }
    }
}
int main(int argc,char**argv){
    int k=stoi(argv[1]);string line;size_t total=0;
    while(cin>>line){solve(line,k);++total;}
    cerr<<"completed "<<total<<" signed differences\n";
}
