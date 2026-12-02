// Read normalized antisymmetric signs. Before/after two-mark weights,
// separate binary support table for + and - signs. All sums modulo 2^64.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
int n,k,m;
U masks[55][7][256],chooseN[110][10];
U randomWeight(U x){
    x+=0x94d049bb133111ebULL;x^=x>>31;x*=0xd6e8feb86659fd93ULL;return x^(x>>32);
}
void init(){
    U h[109][109]{};
    for(int i=0;i<=n;i++){
        chooseN[i][0]=1;
        for(int j=1;j<=min(i,k);j++)chooseN[i][j]=chooseN[i-1][j]+chooseN[i-1][j-1];
    }
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        U w=0;
        for(int a=0;a<k-1;a++)for(int b=0;a+b+2<=k;b++)
            w+=randomWeight(13*a+b)*chooseN[i][a]*chooseN[n-1-j][b];
        h[i][j]=h[j][i]=w;
    }
    for(int i=0;i<(n+1)/2;i++)for(int g=0;g<(m+7)/8;g++){
        U col[8]{};
        for(int t=0;t<8 && 8*g+t<m;t++){
            int j=8*g+t,r=n-1-i;
            col[t]=h[i][j]-h[i][n-1-j];
            if(r!=i)col[t]+=h[r][j]-h[r][n-1-j];
        }
        for(unsigned b=1;b<256;b++)
            masks[i][g][b]=masks[i][g][b&(b-1)]+col[countr_zero(b)];
    }
}
vector<U> literal(const string& w){
    vector<U> a(2<<k);a[1]=1;
    for(char ch:w)for(int p=(1<<k)-1;p;p--)a[2*p+int(ch-'0')]+=a[p];
    return a;
}
struct Solver{
    vector<U> sums;
    vector<int> next,head;
    void run(const string& v){
        U pos=0,neg=0;
        array<int,55> orbit{};array<U,55> c{};
        int f=0;
        for(int i=0;i<(n+1)/2;i++){
            if(v[i]=='.')orbit[f++]=i;
            if(v[i]=='+')pos|=U(1)<<i;
            if(v[i]=='-')neg|=U(1)<<i;
        }
        U rhs=0;
        for(int j=0;j<f;j++){
            U a=0,p=pos,q=neg;
            for(int g=0;g<(m+7)/8;g++,p>>=8,q>>=8)
                a+=masks[orbit[j]][g][p&255]-masks[orbit[j]][g][q&255];
            rhs+=a;c[j]=2*a;
        }
        if(rhs&1)return;
        int bits=max(0,f-1),mid=bits/2;
        int len=1<<mid,nb=2*len;
        sums.resize(len);next.resize(len);head.assign(nb,-1);sums[0]=0;
        auto bin=[&](U x){return int((x^(x>>31)^(x>>52))&(nb-1));};
        for(int b=0;b<len;b++){
            if(b)sums[b]=sums[b&(b-1)]+c[countr_zero(unsigned(b))];
            auto h=bin(sums[b]);next[b]=head[h];head[h]=b;
        }
        U s=0;
        for(U j=0;j<(U(1)<<(bits-mid));j++){
            U g=j^(j>>1);
            if(j){int a=countr_zero(j);s+=g>>a&1?c[mid+a]:0-c[mid+a];}
            U want=rhs-s;
            for(int b=head[bin(want)];b!=-1;b=next[b])if(sums[b]==want){
                U mask=(g<<mid)|unsigned(b);
                for(int flip=0;flip<=int(f>0);flip++){
                    string x(n,'0');
                    for(int i=0;i<n;i++)x[i]+=(v[i]=='+');
                    for(int a=0;a<f;a++)x[orbit[a]]=x[n-1-orbit[a]]='0'+(((mask>>a)&1)^flip);
                    string y(x.rbegin(),x.rend());if(literal(x)==literal(y))cout<<x<<' '<<y<<'\n';
                }
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;n=stoi(argv[1]);k=stoi(argv[2]);m=n/2;
    if(n<20||n>109||(k!=7&&k!=9))return 2;
    init();Solver solver;U count=0;
    for(string v;cin>>v;){
        if(v.size()!=size_t(n)||v.front()!='+')return 3;
        for(int i=0;i<n;i++){
            char b=v[i],r=v[n-1-i];
            if(!((b=='+'&&r=='-')||(b=='-'&&r=='+')||(b=='.'&&r=='.')))return 3;
        }
        solver.run(v);count++;
    }
    cerr<<n<<' '<<k<<' '<<count<<'\n';
}
