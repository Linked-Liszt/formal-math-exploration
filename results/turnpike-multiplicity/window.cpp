// Enumerate actual multiplicities on [0,L] from necessary modular histograms.
// Arguments: n L primary-log secondary-log. The logs come from residues.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using V=vector<int>;
int n,s,L,p,q;
using Moment=array<uint32_t,4>;
set<V> populations(const char* file,int m){
 ifstream in(file);assert(in);string line;
 set<V> rows;
 while(getline(in,line)){
  istringstream a(line);string tag;a>>tag;if(tag!="def"&&tag!="col")continue;
  V c(m);for(int& x:c){a>>x;assert(a);}
  assert(accumulate(c.begin(),c.end(),0)==n);
  if(*max_element(c.begin(),c.end())==n)continue;
  for(int u=1;u<m;u++)if(gcd(u,m)==1)for(int b=0;b<m;b++){
   V h(m);for(int r=0;r<m;r++)h[(u*r+b)%m]=c[r];
   rows.insert(h);
  }
 }
 assert(!rows.empty());return rows;
}
V deck(const V& c){
 vector<V> e(s+1,V(s*L+1));e[0][0]=1;
 for(int r=0;r<=L;r++)for(int i=0;i<c[r];i++)
  for(int k=s;k>=1;k--)for(int d=r;d<=k*L;d++)e[k][d]+=e[k-1][d-r];
 return e[s];
}
set<V> secondary;
vector<Moment> signatures;
map<Moment,vector<V>> repeated;
bool second_pass=false;
long long enumerated=0,filtered=0,comparisons=0;
void test(const V& a){
 if(!second_pass)enumerated++;
 V b(q);
 for(int i=0;i<=L;i++)b[i%q]+=a[i];
 if(!secondary.count(b))return;
 // For either size every primitive survivor occupies every residue modulo 11.
 array<int,11> c{};for(int i=0;i<=L;i++)c[i%11]+=a[i];
 if(*min_element(c.begin(),c.end())==0)return;
 if(!second_pass)filtered++;
 Moment h{};
 for(int i=0;i<=L;i++){
  long long t=i;for(int k=0;k<3;k++,t*=i)h[k]+=a[i]*t;
 }
 // Evaluate the deck at a specified base in Z/(1000000007), using
 // elementary symmetric updates. A modular collision is resolved exactly.
 constexpr long long field=1000000007;
 array<long long,11> e{};e[0]=1;
 long long z=1;
 for(int i=0;i<=L;i++,z=z*181%field)for(int j=0;j<a[i];j++)
  for(int k=s;k>=1;k--)e[k]=(e[k]+z*e[k-1])%field;
 h[3]=e[s];
 if(!second_pass){signatures.push_back(h);return;}
 auto it=repeated.find(h);
 if(it==repeated.end())return;
 auto& bucket=it->second;
 for(auto& prev:bucket){comparisons++;if(deck(prev)==deck(a))throw runtime_error("distinct witnesses in window");}
 bucket.push_back(a);
}
void lift(const V& c,V& a,int r,int i,int left){
 if(i+p>L){
  a[i]=left;
  if(r+1==p)test(a);
  else lift(c,a,r+1,r+1,c[r+1]);
  return;
 }
 for(int t=0;t<=left;t++){a[i]=t;lift(c,a,r,i+p,left-t);}
}
int main(int argc,char**argv){
 assert(argc==5);n=stoi(argv[1]);L=stoi(argv[2]);assert(n==27||n==32);
 s=n==27?6:10;p=n==27?11:7;q=n==27?7:9;assert(L>=p-1&&L<=32);
 auto primary=populations(argv[3],p);secondary=populations(argv[4],q);
 V a(L+1);
 for(auto& c:primary)lift(c,a,0,0,c[0]);
 sort(signatures.begin(),signatures.end());
 for(size_t i=1;i<signatures.size();i++)
  if(signatures[i-1]==signatures[i])repeated.try_emplace(signatures[i]);
 if(!repeated.empty()){
  second_pass=true;
  for(auto& c:primary)lift(c,a,0,0,c[0]);
 }
 cout<<"n "<<n<<" L "<<L<<" input "<<enumerated<<" filtered "<<filtered<<" full comparisons "<<comparisons<<"\n";
}
