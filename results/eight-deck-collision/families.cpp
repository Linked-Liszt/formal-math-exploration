// Enumerate every pure product with k positive exponents and sum n-1.
// Test symmetric common bits first: both words palindromes (even k) or
// reversals (odd k). Modular elimination followed by exact deck comparison.
// The optional "all" argument instead consumes signed differences on stdin,
// giving every common position an independent sign. "mirror" ties its two signs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
constexpr int p=65521;
bool mirrorCommon=true;
int n,k;I products,systems,tests,hits;
int norm(I a){return (a%p+p)%p;}
int inv(int a){int b=1;for(int e=p-2;e;e/=2,a=norm(I(a)*a))if(e&1)b=norm(I(b)*a);return b;}
vector<I> deck(const string& w){
 vector<I> v(2<<k);v[1]=1;
 for(char c:w)for(int j=(1<<k)-1;j;--j)v[2*j+c-'0']+=v[j];
 return v;
}
using Row=vector<int>;
vector<vector<Row>> H;
void complete(const vector<int>& d){
 vector<int> f;
 for(int i=0;i<n;++i)
  if(!d[i] && (!mirrorCommon || i<=n-1-i || d[n-1-i]))f.push_back(i);
 int t=f.size();
 vector<Row> mat(H[0][1].size(),Row(t));
 for(int j=0;j<t;++j)for(int i:{f[j],n-1-f[j]}){
  if(d[i])continue; // The reflected site may be fixed by the input.
  for(int l=0;l<n;++l)if(d[l]){
   const auto& h=H[min(i,l)][max(i,l)];
   for(size_t a=0;a<h.size();++a)mat[a][j]+=d[l]*h[a];
  }
  if(!mirrorCommon || 2*i==n-1)break;
 }
 for(auto& row:mat)for(int& a:row)a=norm(a);
 // Each row of H gives a homogeneous equation in the common signs.
 // Reduced pivot columns form the identity. Other columns parameterize
 // every solution, so enumerating their binary signs loses no word pair.
 vector<int> pivot,other;int rank=0;
 for(int j=0;j<t;++j){
  int l=rank;while(l<int(mat.size())&&!mat[l][j])++l;
  if(l==int(mat.size())){other.push_back(j);continue;}
  swap(mat[l],mat[rank]);int h=inv(mat[rank][j]);
  for(int& a:mat[rank])a=norm(I(a)*h);
  for(int a=0;a<int(mat.size());++a)if(a!=rank&&mat[a][j]){
   int c=mat[a][j];
   for(int b=0;b<t;++b)mat[a][b]=norm(mat[a][b]-I(c)*mat[rank][b]);
  }
  pivot.push_back(j);++rank;
 }
 ++systems;
 // For a homogeneous system of full column rank no +/-1 vector exists.
 if(t && rank==t)return;
 vector<int> signs(t);
 auto finish=[&](){
  for(int a=0;a<rank;++a){
   I v=0;for(int b:other)v-=mat[a][b]*signs[b];int u=norm(v);
   if(u!=1&&u!=p-1)return;
   signs[pivot[a]]=u==1?1:-1;
  }
  string w(n,'0'),v(n,'0');
  for(int i=0;i<n;++i){w[i]+=(d[i]>0);v[i]+=(d[i]<0);}
  for(int j=0;j<t;++j)if(signs[j]>0)
   {w[f[j]]=v[f[j]]='1';if(mirrorCommon && !d[n-1-f[j]])w[n-1-f[j]]=v[n-1-f[j]]='1';}
  ++tests;
  if(w==v){cerr<<"identical words in completion"<<endl;exit(3);}
  if(deck(w)==deck(v)){++hits;cout<<"PAIR "<<w<<" "<<v<<endl;}
 };
 if(other.size()<=13 || other.size()>64 || rank<2){
  auto solve=[&](auto&& self,int j)->void{
   if(j==int(other.size())){finish();return;}
   for(int b:{-1,1}){signs[other[j]]=b;self(self,j+1);}
  };
  solve(solve,0);return;
 }
 // The first two eliminated variables each have only two possible values.
 // Join the remaining signs on those two rows; keep every duplicate key.
 using Entry=pair<uint32_t,uint64_t>;vector<Entry> left;
 auto key=[](int a,int b){return (uint32_t(a)<<16)|uint32_t(b);};
 int mid=other.size()/2;
 auto gen=[&](auto&& self,int j,int end,int a,int b,uint64_t bits,bool lookup)->void{
  if(j!=end){
   for(int v:{-1,1})self(self,j+1,end,a+v*mat[0][other[j]],b+v*mat[1][other[j]],bits|(uint64_t(v>0)<<j),lookup);
   return;
  }
  if(!lookup){left.emplace_back(key(norm(a),norm(b)),bits);return;}
  for(int v:{-1,1})for(int w:{-1,1}){
   auto target=key(norm(v-a),norm(w-b));
   for(auto it=lower_bound(left.begin(),left.end(),Entry{target,0});it!=left.end()&&it->first==target;++it){
    uint64_t value=it->second|bits;
    for(size_t h=0;h<other.size();++h)signs[other[h]]=(value>>h&1)?1:-1;
    finish();
   }
  }
 };
 gen(gen,0,mid,0,0,0,false);sort(left.begin(),left.end());
 gen(gen,mid,other.size(),0,0,0,true);
}
void generate(int left,int low,int sum,const vector<int>& poly){
 if(!left){
  if(sum==0&&all_of(poly.begin(),poly.end(),[](int v){return abs(v)<=1;})){++products;complete(poly);}
  return;
 }
 for(int a=(left==1?sum:low);a*left<=sum;++a){
  if(a<low)break;
  // Remaining factors cannot change coefficients below degree a.
  bool ok=true;for(int j=0;j<min(a,int(poly.size()));++j)if(abs(poly[j])>1){ok=false;break;}
  if(!ok)break;
  vector<int> next=poly;next.resize(poly.size()+a);
  for(size_t j=0;j<poly.size();++j)next[j+a]-=poly[j];
  generate(left-1,a,sum-a,next);
 }
}
bool parameter(const char* text,int low,int high,int& out){
 char* end;
 long value=strtol(text,&end,10);
 if(end==text || *end || value<low || value>high)return false;
 out=static_cast<int>(value);return true;
}
int main(int argc,char**argv){
 if(argc!=3 && argc!=4)return 2;
 if(!parameter(argv[1],2,136,n)){cerr<<"word length must be an integer from 2 to 136"<<endl;return 2;}
 if(!parameter(argv[2],2,min(n,9),k)){cerr<<"invalid integer deck order"<<endl;return 2;}
 int c[137][10]{};for(int i=0;i<=n;++i){c[i][0]=1;for(int j=1;j<=min(i,k);++j)c[i][j]=(c[i-1][j-1]+c[i-1][j])%p;}
 H.resize(n,vector<Row>(n));
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)
  for(int a=0;a<k-1;++a)for(int b=0;a+b+2<=k;++b)H[i][j].push_back(norm(I(c[i][a])*c[j-i-1][b]));
 if(argc==4){
  string mode=argv[3];if(mode!="all"&&mode!="mirror")return 2;
  mirrorCommon=(mode=="mirror");
  for(string line;getline(cin,line);){
   if(line.starts_with("MATCH "))continue;
   if(int(line.size())!=n || line.find_first_not_of("+-.")!=string::npos)return 3;
   if(line.find_first_not_of('.')==string::npos){cerr<<"nonzero difference required\n";return 3;}
   vector<int> d;for(char c:line)d.push_back(c=='+'?1:c=='-'?-1:0);
   complete(d);
  }
 }else generate(k,1,n-1,{1});
 cout<<"DONE "<<n<<" "<<k<<" "<<products<<" "<<systems<<" "<<tests<<" "<<hits<<'\n';
}
