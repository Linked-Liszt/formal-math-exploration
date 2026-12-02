// Odd centered moments of a reversal difference. One ternary sign per mirror pair.
// Enumerate large radii first; a fixed inner table joins on a linear hash.
// Unsigned collisions only add work. Every resulting word is checked exactly.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string>
#include <unordered_map>
using namespace std;
using I=int64_t;
using U=uint64_t;
int n,k,m,cut;
using Mom=array<I,4>;
Mom col[70], limitPoly[70], lin[70];
I bound[70];
Mom plane[70][10]; I cap[70][10];
int shard=-1,splitDepth=5;
U hcol[70], seen, candidates, filled,hits;
constexpr U mult[4]={0xb67cbe4de189a71dULL,0xd0d3df2dc211e12bULL,0x31deb8933642add7ULL,0x43987f388a832845ULL};
vector<int> d;
unordered_multimap<U,unsigned> inner;
U chooseN[142][10],two[142][142];
U mix(U x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
vector<U> deck(const string& w){
 vector<U> v(2<<k);v[1]=1;
 for(char c:w) for(int j=(1<<k)-1;j;--j)v[j*2+(c-'0')]+=v[j];
 return v;
}
// Hash each exact two-mark equation with one fixed 64-bit weight. Summing
// five ternary columns by lookup only regroups unsigned additions.
constexpr int block=5, states=243;
U pieces[70][14][states];
void setupPieces(){
 for(int i=0;i<(n+1)/2;++i)for(int g=0;g<(m+block-1)/block;++g){
  for(int code=0;code<states;++code){
   int rest=code;
   U value=0;
   for(int t=0;t<block;++t){
    int j=block*g+t,s=rest%3-1;rest/=3;if(j>=m||!s)continue;
    for(int a:{i,n-1-i}){
     value+=s*(two[min(a,j)][max(a,j)]-two[min(a,n-1-j)][max(a,n-1-j)]);
     if(a==n-1-a)break;
    }
   }
   pieces[i][g][code]=value;
  }
 }
}
void complete(){
 ++candidates;
 vector<int> free;
 for(int i=0;i<(n+1)/2;++i)if(!d[i])free.push_back(i);
 int code[14]{},ng=(m+block-1)/block;
 for(int g=0;g<ng;++g){
  for(int t=block-1;t>=0;--t){
   int i=block*g+t;code[g]=3*code[g]+(i<m?1+d[i]:1);
  }
 }
 U total=0;vector<U> co;
 for(int i:free){
  U a=0;for(int g=0;g<ng;++g)a+=pieces[i][g][code[g]];
  co.push_back(a);total+=a;
 }
 // With common sign +/-1, the total signed column sum must be zero.
 // Enumerate the free positions carrying +1, so twice their sum is total.
 // Both residues modulo 2^64 are retained by working modulo 2^63.
 if(total&1)return;
 constexpr U low=~U(0)>>1;
 U target=total>>1;
 // Negating all signs complements and swaps the two words. Fix one
 // common sign to -1, then explicitly emit its partner on each hit.
 int f=free.size(),fixed=(f!=0),mid=(f-fixed)/2;
 size_t size=size_t(1)<<mid;
 if(mid>25)throw runtime_error("subset table exceeds configured limit");
 vector<U> sums(size);
 for(size_t j=1;j<size;++j)sums[j]=(sums[j&(j-1)]+co[__builtin_ctzll(j)])&low;
 // A small chained table avoids a binary search for every subset.
 static thread_local vector<int> first,next;
 size_t bins=2*size;first.assign(bins,-1);next.resize(size);
 for(size_t j=0;j<size;++j){auto h=mix(sums[j])&(bins-1);next[j]=first[h];first[h]=j;}
 int r=f-fixed-mid;U value=0;
 for(U t=0;t<(1ULL<<r);++t){
  U b=t^(t>>1);
  if(t){int bit=__builtin_ctzll(t);value+=(b>>bit&1)?co[mid+bit]:0-co[mid+bit];}
  U need=(target-value)&low;
  for(int j=first[mix(need)&(bins-1)];j>=0;j=next[j])if(sums[j]==need){
   U common=(b<<mid)|j;
   for(int flip=0;flip<=fixed;++flip){
    ++filled;
    string w(n,'0');
    for(int i=0;i<n;++i)w[i]+=(d[i]>0);
    for(int l=0;l<f;++l)w[free[l]]=w[n-1-free[l]]='0'+(((common>>l)&1)^flip);
    string v(w.rbegin(),w.rend());
    if(deck(w)==deck(v)){++hits;cout<<"PAIR "<<w<<" "<<v<<'\n';}
   }
  }
 }
}
void innerRows(int i,U h,unsigned code){
 if(i==cut){inner.emplace(h,code);return;}
 for(int s=-1;s<=1;++s)innerRows(i+1,h+s*hcol[i],3*code+s+1);
}
// x = positive doubled radius, t = x^2. Use x times a monic
// cubic with roots spread across the squared radii still available.
void visit(int i,Mom moment,U h){
 I val=0;
 for(int j=0;j<4;++j)val+=lin[i][j]*moment[j];
 if(abs(val)>bound[i])return;
 for(int j=3;j>=0;--j)if(abs(moment[j])>limitPoly[i][j])return;
 for(int t=0;t<10;++t){
  const auto& p=plane[i][t];
  I v=p[0]*moment[0]+p[1]*moment[1]+p[2]*moment[2]+p[3]*moment[3];
  if(abs(v)>cap[i][t])return;
 }
 if(i==cut-1){
  ++seen;
  auto range=inner.equal_range(0-h);
  for(auto it=range.first;it!=range.second;++it){
   unsigned code=it->second;Mom total=moment;
   for(int l=cut-1;l>=0;--l){
    int s=int(code%3)-1;code/=3;
    d[m-1-l]=s;d[n-m+l]=-s;
    for(int j=0;j<4;++j)total[j]+=s*col[l][j];
   }
   if(total==Mom{})complete();
  }
  return;
 }
 for(int s=(i==m-1?1:-1);s<=1;++s){
  if(shard>=0 && i<m-1 && i>=m-1-splitDepth){
   int trit=shard;for(int a=m-2;a>i;--a)trit/=3;
   if(s+1!=trit%3)continue;
  }
  d[m-1-i]=s;d[n-m+i]=-s;Mom next=moment;
  for(int j=0;j<4;++j)next[j]+=s*col[i][j];
  visit(i-1,next,h+s*hcol[i]);
 }
}
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;
 if(argc==4){shard=atoi(argv[3]);if(shard<0||shard>=243)return 2;}
 n=atoi(argv[1]);k=atoi(argv[2]);
 if(n<20||n>109||(k!=7&&k!=8&&k!=9))return 2;
 m=n/2;cut=min(m-1,12);d.resize(n);
 for(int i=0;i<m;++i){
  I x=2*i+1+(n%2);
  for(int j=0;j<4;++j){
   col[i][j]=(j?col[i][j-1]*x*x:x);
   if(j==3&&k==7)col[i][j]=0;
   hcol[i]+=mult[j]*col[i][j];
   limitPoly[i][j]=col[i][j]+(i?limitPoly[i-1][j]:0);
  }
  // Integer roots from three quantiles of the squared-radius interval.
  I u=x*x/8,v=x*x/2,w=7*x*x/8;
  lin[i]= k==7 ? Mom{u*v,-(u+v),1,0} : Mom{-u*v*w,u*v+u*w+v*w,-(u+v+w),1};
  // Additional integer supporting planes for the remaining moment zonotope.
  // Each plane is independently valid for every choice of its roots.
  const int roots[10][3]={{50,-1,-1},{23,76,-1},{9,56,-1},{35,88,-1},
   {2,34,73},{12,65,97},{20,48,98},{2,67,90},{30,72,98},{2,25,93}};
  for(int t=0;t<10;++t){
   Mom p={1,0,0,0};int deg=0;
   for(int pct:roots[t]){
    if(pct<0||(k==7&&deg==2))break;
    I root=x*x*pct/100;
    for(int j=deg+1;j>=0;--j)p[j]=(j?p[j-1]:0)-root*p[j];
    ++deg;
   }
   plane[i][t]=p;
   for(int z=0;z<=i;++z){
    I v=0;for(int j=0;j<4;++j)v+=p[j]*col[z][j];
    cap[i][t]+=abs(v);
   }
  }
  for(int z=0;z<=i;++z){
   I val=0;for(int j=0;j<4;++j)val+=lin[i][j]*col[z][j];
   bound[i]+=abs(val);
  }
 }
 for(int i=0;i<=n;++i){
  chooseN[i][0]=1;for(int j=1;j<=min(k,i);++j)chooseN[i][j]=chooseN[i-1][j-1]+chooseN[i-1][j];
 }
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)
  for(int a=0;a<k-1;++a)for(int b=0;a+b+2<=k;++b)
    two[i][j]+=mix(10*a+b)*chooseN[i][a]*chooseN[j-i-1][b];
 setupPieces();innerRows(0,0,0);visit(m-1,{},0);
 cout<<"DONE "<<n<<" "<<k<<" "<<seen<<" "<<candidates<<" "<<filled<<" "<<hits<<'\n';
}
