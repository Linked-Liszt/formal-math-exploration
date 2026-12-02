// Exhaustive partial subdivision after normalising a diameter to (0,0)--(8,0).
// Usage: shape lower_chain_count prefix (prefix fixes first six bisections).
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct I {int l,h;};
struct P {I x,y;};
using Box=array<I,8>;
I diff(I a,I b){return {a.l-b.h,a.h-b.l};}
I mul(I a,I b){
 int t[]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};
 return {*min_element(t,t+4),*max_element(t,t+4)};
}
int near0(I a){return max({0,a.l,-a.h});}
int absmax(I a){return max(-a.l,a.h);}
P diff(P a,P b){return {diff(a.x,b.x),diff(a.y,b.y)};}
bool fits(P u,P v){
 int d=mul(u.x,v.x).l+mul(u.y,v.y).l;
 int c=absmax(diff(mul(u.x,v.y),mul(u.y,v.x)));
 return d>0 && d*d>=3*c*c;
}
using Tri=array<int,3>;
using Tiling=vector<Tri>;
vector<Tiling> tilings(int i,int j){
 if(j==i+1)return {Tiling{}};
 vector<Tiling> out;
 for(int k=i+1;k<j;k++)for(auto a:tilings(i,k))for(auto b:tilings(k,j)){
  Tiling t=a;t.insert(t.end(),b.begin(),b.end());t.push_back({i,k,j});out.push_back(t);
 }
 return out;
}
const auto choices=tilings(0,5);
int classify(const Box& b,int lower){
 array<P,6> p{};p[0]={{0,0},{0,0}};p[lower+1]={{8,8},{0,0}};
 for(int k=0;k<4;k++){
  bool bottom=k<lower;int i=bottom?k+1:k+2;
  I y=b[2*k+1];
  p[i]={b[2*k],bottom?I{-y.h,-y.l}:y};
 }
 int up=0,down=0;
 for(auto a:p){up=max(up,a.y.h);down=max(down,-a.y.l);}
 // Opposing diameter lights cover the half furthest from each light.
 int d=64-4*up*down,c=16*(up+down);
 if(d>0 && 3*c*c<=d*d)return 1;
 P ray[6][6];
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){
  ray[i][j]=diff(p[j],p[i]);
  int x=near0(ray[i][j].x),y=near0(ray[i][j].y);
  if(x*x+y*y>64)return 0;
 }
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
  P u=ray[i][j],v=ray[i][k];
  if(mul(u.x,v.y).h<=mul(u.y,v.x).l)return 0;
 }
 int pairs[6][6]{};
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)for(int k=j+1;k<6;k++){
  if(i==j||i==k||fits(ray[i][j],ray[i][k]))pairs[j][k]|=1<<i;
 }
 for(auto& t:choices){
  int eligible[4];bool ok=true;
  for(int j=0;j<4;j++){
   auto [a,b,c]=t[j];eligible[j]=pairs[a][b]&pairs[a][c]&pairs[b][c];
   if(!eligible[j]){ok=false;break;}
  }
  if(!ok)continue;
  // Hall's criterion on four triangles versus six possible apices.
  int unions[16]{};
  for(int s=1;s<16;s++){
   unions[s]=unions[s&(s-1)]|eligible[__builtin_ctz(s)];
   if(__builtin_popcount(unions[s])<__builtin_popcount(s)){ok=false;break;}
  }
  if(ok)return 2;
 }
 return 3;
}
long long cnt[4]{};
void solve(Box b,int depth,int lower,int prefix){
 if(depth>=6){
  int k=classify(b,lower);
  if(k!=3||depth==24){cnt[k]+=1LL<<(24-depth);return;}
 }
 int i=depth%8,m=(b[i].l+b[i].h)/2;
 Box c=b;b[i].h=m;c[i].l=m;
 if(depth>=6||!(prefix&(1<<depth)))solve(b,depth+1,lower,prefix);
 if(depth>=6||(prefix&(1<<depth)))solve(c,depth+1,lower,prefix);
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int l=atoi(argv[1]),s=atoi(argv[2]);
 if(l<0||l>2||s<0||s>=64)return 2;
 Box b;b.fill({0,8});solve(b,0,l,s);
 if(cnt[0]+cnt[1]+cnt[2]+cnt[3]!=(1<<18))return 2;
 printf("%d %d %lld %lld %lld %lld\n",l,s,cnt[0],cnt[1],cnt[2],cnt[3]);
}
