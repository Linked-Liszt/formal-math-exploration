// Disk-sharded extension of the A6 parity join. Usage: stream N DIRECTORY STAGE.
// STAGE = even, odd, or a bucket number (0..127). One directory per n.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
// The order-nine build allows any last sign. Padding then covers all
// shorter lengths in one run. Its packed carry fields require 67 bits.
#ifdef ORDER_NINE
constexpr int k=9;
using F=__uint128_t;
#else
constexpr int k=8;
using F=uint64_t;
#endif
constexpr int B=128;
int n;
string dir;
U C[73][10],moment[73];
F frac[73],mask,guard;
U mix(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
void init(){
 for(int i=0;i<=n;++i){C[i][0]=1;for(int j=1;j<=min(k,i);++j)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 for(int a=0;a<k;++a)for(int i=0;i<n;++i)moment[i]+=mix(100+a)*C[i][a];
 // For degree j the half-binomial denominator divides 2^(j+v2(j!)).
 int off=0;
 for(int j=1;j<k;++j){
  int bits=j;for(int t=j/2;t;t/=2)bits+=t;
  int mod=1<<bits;
  mask|=F(mod-1)<<off;guard|=F(mod)<<off;
  for(int i=0;i<n;++i){
   int64_t scale[10]={mod};
   // Only the top coefficient needs the full degree-j denominator.
   for(int t=1;t<=j;++t)scale[t]=scale[t-1]*((i%2?1:-1)-2*(t-1))/(2*t);
   int64_t s=0;
   for(int t=0;t<=j;++t)s+=int64_t(C[i/2][t])*scale[j-t];
   frac[i]|=F(s&(mod-1))<<off;
  }
  off+=bits+1;
 }
 if(off>int(8*sizeof(F)))throw logic_error("fractional key too wide");
}
// Persist only the ordinary-moment hash and the base-three sign code.
struct Row {U key,code;};
struct Quarter {F residue;U hash,code;};
template<class Callback> void enumerate(const vector<int>& pos,int j,F r,U h,U code,Callback& f){
 if(j==int(pos.size())){f(r,h,code);return;}
 int i=pos[j];
 if(i!=0&&(k==9||i!=n-1))enumerate(pos,j+1,r,h,3*code,f);
 enumerate(pos,j+1,(r+frac[i])&mask,h+moment[i],3*code+1,f);
 if(i)enumerate(pos,j+1,((guard|r)-frac[i])&mask,h-moment[i],3*code+2,f);
}
string file(int parity,int b){return dir+"/"+to_string(parity)+"-"+to_string(b);}
void generate(int parity){
 vector<int> pos;
 for(int i=parity;i<n;i+=2)pos.push_back(i);
 size_t mid=pos.size()/2;
 if(k==9)mid=min(mid,size_t(parity==0 ? 18 : 17));
 vector<int>a(pos.begin(),pos.begin()+mid),b(pos.begin()+mid,pos.end());
 constexpr int buckets=1<<(k==9 ? 25 : 23);
 vector<unsigned> start(buckets+1);
 auto bin=[](F r){return unsigned(mix(U(r)^U(__uint128_t(r)>>64))&(buckets-1));};
 // Counting sort gives each residue bucket a contiguous range.
 auto count=[&](F r,U,U){++start[bin(r)+1];};
 enumerate(a,0,0,0,0,count);
 for(int j=1;j<=buckets;++j)start[j]+=start[j-1];
 vector<Quarter> rows(start.back());
 auto cursor=start;
 auto store=[&](F r,U h,U c){rows[cursor[bin(r)]++]={r,h,c};};
 enumerate(a,0,0,0,0,store);vector<unsigned>().swap(cursor);
 U stride=1;for(size_t j=0;j<b.size();++j)stride*=3;
 array<FILE*,B> files{};
 for(int j=0;j<B;++j){
  files[j]=fopen((file(parity,j)+".part").c_str(),"wb");
  if(!files[j])throw runtime_error("open for writing");
  setvbuf(files[j],nullptr,_IOFBF,1<<18);
 }
 U total=0;
 // Stream the second quarter once and retain every complementary first row.
 auto join=[&](F r,U h,U c){
  F need=(guard-r)&mask;
  unsigned v=bin(need);
  for(unsigned t=start[v];t<start[v+1];++t)if(rows[t].residue==need){
   U hash=rows[t].hash+h;if(parity)hash=0-hash;
   Row out{hash,rows[t].code*stride+c};
   if(fwrite(&out,sizeof(out),1,files[hash% B])!=1)throw runtime_error("write");
   ++total;
  }
 };
 enumerate(b,0,0,0,0,join);
 for(int j=0;j<B;++j){
  if(fclose(files[j]))throw runtime_error("close");
  filesystem::rename(file(parity,j)+".part",file(parity,j));
 }
 cout<<"HALVES "<<n<<" "<<parity<<" "<<total<<'\n';
}
vector<Row> read(int parity,int bucket){
 string path=file(parity,bucket);auto size=filesystem::file_size(path);
 if(size%sizeof(Row))throw runtime_error("truncated shard");
 vector<Row> rows(size/sizeof(Row));FILE* f=fopen(path.c_str(),"rb");
 if(!f||fread(rows.data(),sizeof(Row),rows.size(),f)!=rows.size())throw runtime_error("read");
 fclose(f);return rows;
}
void decode(U code,int parity,vector<int>& d){
 int last=n-1-((n-1-parity)%2);
 for(int i=last;i>=0;i-=2){int v=code%3;code/=3;d[i]=v==2?-1:v;}
 if(code)throw logic_error("bad code");
}
void match(int bucket){
 auto a=read(0,bucket),b=read(1,bucket);
 auto cmp=[](Row x,Row y){return x.key<y.key;};
 sort(a.begin(),a.end(),cmp);sort(b.begin(),b.end(),cmp);
 size_t l=0;U total=0;
 for(auto y:b){
  while(l<a.size()&&a[l].key<y.key)++l;
  for(size_t j=l;j<a.size()&&a[j].key==y.key;++j){
   vector<int>d(n);decode(a[j].code,0,d);decode(y.code,1,d);
   bool ok=true;
   for(int h=0;h<k;++h){int64_t s=0;for(int i=0;i<n;++i)s+=d[i]*int64_t(C[i][h]);if(s)ok=false;}
   if(ok){for(int v:d)cout<<(v==0?'.':v==1?'+':'-');cout<<'\n';++total;}
  }
 }
 cout<<"MATCH "<<n<<" "<<bucket<<" "<<total<<'\n';
}
int main(int argc,char** argv){
 if(argc!=4)return 2;n=atoi(argv[1]);if(n<k||n>(k==9?72:69))return 2;dir=argv[2];init();
 string stage=argv[3];
 if(stage=="even"||stage=="odd")generate(stage=="odd");
 else{int b=stoi(stage);if(b<0||b>=B)return 2;match(b);}
}
