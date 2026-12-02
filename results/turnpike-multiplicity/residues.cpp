// Exact residue-deck and conditional power-sum rank test. See PROOF.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
#ifndef MODULUS
#define MODULUS 7
#endif
constexpr int m=MODULUS, prime=1000003;
int weights[7][11], inv[prime], rp[m][7];
using Row=array<int,m>;
using Deck=array<Row,11>;
int n,s,pivot;
long long power(long long a,int b,int mod){
 long long v=1;
 for(;b;b/=2,a=a*a%mod) if(b%2)v=v*a%mod;
 return v;
}
struct Key {Row deck, moments; bool operator<(const Key& b) const {
 return tie(deck,moments)<tie(b.deck,b.moments);
}};
// A hash collision only enlarges the exception list. Save the representative
// count vector even when it was the first entry in a colliding bucket.
unordered_map<uint64_t,Row> seen;
uint64_t hashkey(const Key& k){
 uint64_t h=14695981039346656037ULL;
 for(int x:k.deck)h=(h^x)*1099511628211ULL;
 for(int x:k.moments)h=(h^x)*1099511628211ULL;
 return h;
}
set<Row> collisions, deficient;
int tested=0,orders[7]={};
int rank_test(const Row& counts,const Deck& e,int k){
 int col=0, a[m][m]={};
 for(int r=0;r<m;r++) if(counts[r]>=k){
  for(int t=0;t<m;t++){
   long long v=0;
   for(int j=1;j<=s;j++) v+=(long long)weights[k][j]*e[s-j][(t-j*r%m+m)%m];
   a[t][col]=(v%prime+prime)%prime;
  }
  col++;
 }
 for(int i=0;i<col;i++){
  int h=i;
  while(h<m && !a[h][i])h++;
  if(h==m)return false;
  for(int j=i;j<col;j++)swap(a[i][j],a[h][j]);
  long long inverse=inv[a[i][i]];
  for(h=i+1;h<m;h++){
   long long f=inverse*a[h][i]%prime;
   for(int j=i;j<col;j++)a[h][j]=((a[h][j]-f*a[i][j])%prime+prime)%prime;
  }
 }
 return true;
}
Row permute(const Row& r,int u){
 Row a;for(int i=0;i<m;i++)a[i*u%m]=r[i];return a;
}
void examine(const Row& c){
 Key key{};
 for(int u=2;u<m;u++)if(gcd(u,m)==1 && permute(c,u)<c)return;
 for(int k=1;k<pivot;k++)for(int i=0;i<m;i++)
  key.moments[k]=(key.moments[k]+c[i]*rp[i][k])%m;
 Deck e{}; e[0][0]=1;
 for(int r=0;r<m;r++)for(int i=0;i<c[r];i++)
  for(int j=s;j>=1;j--)for(int t=0;t<m;t++) e[j][(t+r)%m]+=e[j-1][t];
 tested++;
 uint64_t best=UINT64_MAX; Row first{};bool tied=false;
 for(int u=1;u<m;u++)if(gcd(u,m)==1){
  Key h=key;
  for(int k=1;k<pivot;k++)h.moments[k]=h.moments[k]*rp[u][k]%m;
  h.deck=permute(e[s],u);
  uint64_t val=hashkey(h);
  if(val<best){best=val;first=permute(c,u);tied=false;}
  else if(val==best && first!=permute(c,u))tied=true;
 }
 if(tied)collisions.insert(c);
 auto [it,added]=seen.emplace(best,c);
 if(!added){collisions.insert(c);collisions.insert(it->second);}
 for(int k=1;k<=pivot;k++)if(!rank_test(c,e,k)){
  deficient.insert(c);orders[k]++;break;
 }
}
void enumerate(Row& c,int i,int left,int sum){
 if(i==m-2){
  int start=(sum+(m-1)*left)%m;
  for(c[i]=start;c[i]<=left;c[i]+=m){c[i+1]=left-c[i];examine(c);}
  return;
 }
 for(c[i]=0;c[i]<=left;c[i]++)enumerate(c,i+1,left-c[i],sum+i*c[i]);
}
int main(int argc,char**argv){
 n=argc>1?stoi(argv[1]):27;
 assert(n==27||n==32);s=n==27?6:10;pivot=n==27?4:6;
 assert(gcd(n,m)==1 && m>=pivot);
 inv[1]=1;for(int i=2;i<prime;i++)inv[i]=prime-(long long)(prime/i)*inv[prime%i]%prime;
 for(int k=1;k<=pivot;k++)for(int j=1;j<=s;j++)weights[k][j]=(j%2?1:-1)*power(j,k-1,prime);
 for(int i=0;i<m;i++)for(int k=1;k<pivot;k++)rp[i][k]=power(i,k,m);
 Row c{};enumerate(c,0,n,0);
 cout<<n<<" tested "<<tested<<" distinct keys "<<seen.size()<<" colliding histograms "<<collisions.size()<<" deficient "<<deficient.size()<<"\n";
 for(int k=1;k<=pivot;k++)cout<<"order "<<k<<" "<<orders[k]<<"\n";
 for(auto v:deficient){cout<<"def";for(int x:v)cout<<" "<<x;cout<<"\n";}
 for(auto v:collisions){cout<<"col";for(int x:v)cout<<" "<<x;cout<<"\n";}
}
