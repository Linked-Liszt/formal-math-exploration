// Optional exact accelerator for the budgeted bipartite graph test.
// Input is little-endian uint32 headers and bit-packed matrices, no floating point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
// Two unsigned 128-bit limbs, least significant limb first.
struct Bits{
 using Limb=__uint128_t;
 Limb lo,hi;
 constexpr Bits(Limb l=0,Limb h=0):lo(l),hi(h){}
 explicit operator bool()const{return lo||hi;}
 friend bool operator==(Bits a,Bits b){return a.lo==b.lo&&a.hi==b.hi;}
 friend bool operator!=(Bits a,Bits b){return !(a==b);}
 friend Bits operator&(Bits a,Bits b){return {a.lo&b.lo,a.hi&b.hi};}
 friend Bits operator|(Bits a,Bits b){return {a.lo|b.lo,a.hi|b.hi};}
 friend Bits operator~(Bits a){return {~a.lo,~a.hi};}
 friend Bits operator-(Bits a,int n){return {a.lo-n,a.hi-(a.lo<(unsigned)n)};}
 Bits& operator&=(Bits b){return *this=*this&b;}
 Bits& operator|=(Bits b){return *this=*this|b;}
 friend Bits operator<<(Bits a,int n){
  if(!n)return a;
  if(n>=128)return {0,a.lo<<(n-128)};
  return {a.lo<<n,(a.hi<<n)|(a.lo>>(128-n))};
 }
 friend Bits operator>>(Bits a,int n){
  if(!n)return a;
  if(n>=128)return {a.hi>>(n-128),0};
  return {(a.lo>>n)|(a.hi<<(128-n)),a.hi>>n};
 }
};
constexpr int NBIT=256;
using Matrix=std::vector<Bits>;
static int R,C,A,B,Q;
int limbpop(Bits::Limb x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int limblow(Bits::Limb x){return (uint64_t)x ? __builtin_ctzll((uint64_t)x) : 64+__builtin_ctzll((uint64_t)(x>>64));}
int pop(Bits x){return limbpop(x.lo)+limbpop(x.hi);}
int low(Bits x){return x.lo?limblow(x.lo):128+limblow(x.hi);}
unsigned read32(){unsigned v=0;for(int i=0;i<4;i++){int c=getchar();if(c==EOF)exit(2);v|=unsigned(c)<<(8*i);}return v;}
Matrix read_matrix(){
 Matrix m(R+C);
 for(int i=0;i<R;i++)for(int k=0;k<(C+7)/8;k++){
  int c=getchar();if(c==EOF)exit(2);
  m[i]|=Bits(c)<<(8*k);
 }
 for(int i=0;i<R;i++)for(Bits x=m[i];x;x&=x-1)m[R+low(x)]|=Bits(1)<<i;
 return m;
}
struct Node{Matrix m; int child[2];};
std::array<std::vector<Node>,3> trees;
int build(std::vector<Node>& tree,int size){
 if(size==1){tree.push_back({read_matrix(),{-1,-1}});return tree.size()-1;}
 int l=build(tree,size/2),r=build(tree,size-size/2);
 Matrix m=tree[l].m;
 for(int j=0;j<R+C;j++)m[j]|=tree[r].m[j];
 tree.push_back({m,{l,r}});return tree.size()-1;
}
bool bip(const Matrix& rows,int a,int b){
 if(a<0||b<0)return false;
 Matrix kept; Bits used=0, pivot=0;int deg=0;
 for(Bits m:rows){
  int d=pop(m);
  if(d>b){if(--a<0)return false;}
  else if(m){kept.push_back(m);used|=m;if(d>deg){deg=d;pivot=m;}}
 }
 if(int(kept.size())<=a||pop(used)<=b)return true;
 if(!a)return false;
 Matrix rest;int copies=0;
 for(Bits m:kept){if(m==pivot)copies++;else rest.push_back(m);}
 if(bip(rest,a-copies,b))return true;
 for(Bits& m:rest)m&=~pivot;
 return bip(rest,a,b-deg);
}
struct Block{std::vector<int> rows,cols;};
std::vector<Block> blocks;
void components(const Matrix& full){
 Bits seen=0;
 for(int i=0;i<R;i++)if(full[i]&&!(seen&(Bits(1)<<i))){
  Bits r=Bits(1)<<i,c=0,old;
  do{
   old=r;
   for(Bits x=r;x;x&=x-1)c|=full[low(x)];
   for(Bits x=c;x;x&=x-1)r|=full[R+low(x)];
  }while(old!=r);
  Block b;seen|=r;
  for(;r;r&=r-1)b.rows.push_back(low(r));
  for(;c;c&=c-1)b.cols.push_back(low(c));
  blocks.push_back(b);
 }
}
int cost(Bits m){
 int k=0;while(m){int i=low(m);m=i+Q>=NBIT?0:m&(~Bits(0)<<(i+Q));k++;}return k;
}
// A minimal greedy block cover of a paid index set has disjoint blocks.
// At most one block per axis can cross the boundary between the two sides.
Bits neighborhood(int cut){
 Bits m=0;
 for(int i=std::max(0,cut-Q+1);i<std::min(NBIT,cut+Q-1);i++)m|=Bits(1)<<i;
 return m;
}
bool phase_bound(const Matrix& m){
 if(blocks.size()!=2)return true;
 int cutR=blocks[0].rows.back()+1,cutC=blocks[0].cols.back()+1;
 if(cutR>blocks[1].rows.front()||cutC>blocks[1].cols.front())return true;
 const Bits rd=neighborhood(cutR),cd=neighborhood(cutC);
 for(int takeR=0;takeR<=1;takeR++)for(int takeC=0;takeC<=1;takeC++){
  Bits skipR=takeR?rd:0,skipC=takeC?cd:0;
  int a=A-takeR,b=B-takeC;if(a<0||b<0)continue;
  int lower[2][NBIT+1]{};
  for(int t=0;t<2;t++){
   Bits byR[NBIT+2]{},byC[NBIT+2]{};
   for(int i:blocks[t].rows)if(!((skipR>>i)&1))
    byR[std::min(b+1,cost(m[i]&~skipC))]|=Bits(1)<<i;
   for(int j:blocks[t].cols)if(!((skipC>>j)&1))
    byC[std::min(a+1,cost(m[R+j]&~skipR))]|=Bits(1)<<j;
   Bits mask=0;for(int k=b;k>=0;k--){mask|=byR[k+1];lower[t][k]=cost(mask);}
   int dual[NBIT+1];mask=0;
   for(int k=a;k>=0;k--){mask|=byC[k+1];dual[k]=cost(mask);}
   int x=0;
   for(int k=b;k>=0;k--){
    while(x<=a&&dual[x]>k)x++;
    lower[t][k]=std::max(lower[t][k],x);
   }
  }
  for(int k=0;k<=b;k++)if(lower[0][k]+lower[1][b-k]<=a)return true;
 }
 return false;
}
struct IntervalCover {
 const Matrix& m;
 Bits forced[NBIT+1][NBIT+1]{};
 int visits=0,limit;
 IntervalCover(const Matrix& matrix,int limit):m(matrix),limit(limit){
  Bits suffix=~Bits(0);
  for(int i=0;i<R;i++){
   for(int j=0;j<C;j++){
    int need=cost(m[R+j]&suffix);
    if(need)forced[i][std::min(need-1,A)]|=Bits(1)<<j;
   }
   for(int a=A;a>0;a--)forced[i][a-1]|=forced[i][a];
   suffix &= ~(Bits(1)<<i);
  }
 }
 bool run(int i,int a,Bits cols){
  if(i>=R)return true;
  if(limit>0&&++visits>limit)return true; // internal tree nodes may be left undecided
  cols|=forced[i][a];
  if(cost(cols)>B)return false;
  while(i<R&&!(m[i]&~cols))i++;
  if(i>=R)return true;
  Bits req=0;
  for(int j=i;j<R;j++)if(cost(cols|m[j])>B)req|=Bits(1)<<j;
  if(cost(req)>a)return false;
  if(a&&run(i+Q,a-1,cols))return true;
  return cost(cols|m[i])<=B&&run(i+1,a,cols|m[i]);
 }
};
bool partsolve(const Matrix& m,const Block& part,Bits active,Bits availableCols,Bits required,int a,int b,int& fuel){
 if(!active)return true;
 if(fuel==0)return true;
 if(fuel>0)fuel--;
 for(int j:part.cols)if((availableCols>>j)&1)
  if(cost(m[R+j]&active)>a)required|=Bits(1)<<j;
 if(cost(required)>b)return false;
 Bits outstanding=0,forced=0;
 for(Bits x=active;x;x&=x-1){
  int i=low(x);Bits row=m[i]&availableCols;
  if(row&~required)outstanding|=Bits(1)<<i;
  if(cost(row|required)>b)forced|=Bits(1)<<i;
 }
 if(!outstanding||cost(outstanding)<=a)return true;
 if(cost(forced)>a)return false;
 // Normalize an interval covering the first outstanding row to start there,
 // or omit the row and commit every remaining neighbor to the column cover.
 int i=low(outstanding);
 Bits rest=i+Q>=NBIT?0:outstanding&(~Bits(0)<<(i+Q));
 if(a>0&&partsolve(m,part,rest,availableCols,required,a-1,b,fuel))return true;
 required|=m[i]&availableCols;
 return cost(required)<=b&&partsolve(m,part,outstanding&(outstanding-1),availableCols,required,a,b,fuel);
}
bool divided(const Matrix& m,int limit){
 if(blocks.size()!=2)return IntervalCover(m,limit).run(0,A,0);
 int cutR=blocks[0].rows.back()+1,cutC=blocks[0].cols.back()+1;
 if(cutR>blocks[1].rows.front()||cutC>blocks[1].cols.front())return IntervalCover(m,limit).run(0,A,0);
 int fuel=limit?3000:-1;
 // sr/sc=0 denotes no crossing; otherwise the block starts that many
 // indices below the cut and spends one lamp on the corresponding axis.
 for(int sr=0;sr<Q;sr++)for(int sc=0;sc<Q;sc++){
  if(sr>cutR||sc>cutC)continue;
  Bits span=Q==NBIT?~Bits(0):(Bits(1)<<Q)-1;
  Bits skipR=sr?(span<<(cutR-sr)):0,skipC=sc?(span<<(cutC-sc)):0;
  int a=A-(sr!=0),b=B-(sc!=0);if(a<0||b<0)continue;
  int lower[2][NBIT+1]{};Bits rs[2]{},cs[2]{};
  for(int t=0;t<2;t++){
   Bits dr[NBIT+2]{},dc[NBIT+2]{};
   for(int i:blocks[t].rows)if(!((skipR>>i)&1)){
    rs[t]|=Bits(1)<<i;dr[std::min(b+1,cost(m[i]&~skipC))]|=Bits(1)<<i;
   }
   for(int j:blocks[t].cols)if(!((skipC>>j)&1)){
    cs[t]|=Bits(1)<<j;dc[std::min(a+1,cost(m[R+j]&~skipR))]|=Bits(1)<<j;
   }
   Bits mask=0;for(int k=b;k>=0;k--){mask|=dr[k+1];lower[t][k]=cost(mask);}
   int dual[NBIT+1];mask=0;for(int k=a;k>=0;k--){mask|=dc[k+1];dual[k]=cost(mask);}
   int x=0;
   for(int k=b;k>=0;k--){while(x<=a&&dual[x]>k)x++;lower[t][k]=std::max(lower[t][k],x);}
  }
  for(int k=0;k<=b;k++)for(int x=lower[0][k];x<=a-lower[1][b-k];x++)
   if(partsolve(m,blocks[0],rs[0],cs[0],0,x,k,fuel)&&partsolve(m,blocks[1],rs[1],cs[1],0,a-x,b-k,fuel))return true;
 }
 return false;
}

bool feasible(const Matrix& m,int limit){
 if(Q>1)return phase_bound(m) && divided(m,limit);
 if(blocks.size()!=2)return bip(Matrix(m.begin(),m.begin()+R),A,B);
 std::array<Matrix,2> parts;
 int bound[2][NBIT+1]={};
 for(int t=0;t<2;t++){
  std::vector<int> cd,rd;
  for(int i:blocks[t].rows){parts[t].push_back(m[i]);rd.push_back(pop(m[i]));}
  for(int j:blocks[t].cols)cd.push_back(pop(m[R+j]));
  std::sort(rd.begin(),rd.end());
  std::sort(cd.rbegin(),cd.rend());
  for(int b=0;b<=B;b++){
   int forced=rd.end()-std::upper_bound(rd.begin(),rd.end(),b);
   bound[t][b]=std::max(forced,b<int(cd.size())?cd[b]:0);
  }
 }
 for(int b=0;b<=B;b++)
  for(int a=bound[0][b];a<=A-bound[1][B-b];a++)
   if(bip(parts[0],a,b)&&bip(parts[1],A-a,B-b))return true;
 return false;
}
Matrix full;
bool visit(std::array<int,3> p){
 Matrix m(R+C);
 std::array<int,3> weight{};int split=-1;
 for(int j=0;j<R+C;j++){
  Bits mask=0;
  for(int t=0;t<3;t++){
   Bits u=trees[t][p[t]].m[j];mask|=u;
   if(j<R)weight[t]+=pop(u);
  }
  m[j]=full[j]&~mask;
 }

 for(int t=0;t<3;t++)if(trees[t][p[t]].child[0]>=0&&(split<0||weight[t]>weight[split]))split=t;
 if(!feasible(m,split<0?0:800))return false;
 if(split<0)return true;
 auto branches=trees[split][p[split]].child;
 int l=branches[0],r=branches[1];
 p[split]=l;if(visit(p))return true;
 p[split]=r;return visit(p);
}
int main(){
 R=read32();C=read32();A=read32();B=read32();Q=read32();
 if(R<1||R>NBIT||C<1||C>NBIT||A<0||A>NBIT||B<0||B>NBIT||Q<1||Q>NBIT)return 2;
 full=read_matrix();components(full);
 std::array<int,3> roots;
 std::vector<int> first;
 for(int t=0;t<3;t++){
  int size=read32();
  if(size<1)return 2;
  if(t==0){
   // Independent first-observer ranges cover its entire option list.
   int parts=Q>=6?std::min(32,size):1;
   for(int j=0;j<parts;j++){
    int count=int((long long)size*(j+1)/parts)-int((long long)size*j/parts);
    first.push_back(build(trees[0],count));
   }
  }else roots[t]=build(trees[t],size);
 }
 if(getchar()!=EOF)return 2;
 for(int node:first){
  roots[0]=node;
  if(visit(roots)){puts("survives");return 0;}
 }
 puts("excluded");
}
