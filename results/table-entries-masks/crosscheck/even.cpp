// Enumerate necklaces recursively. Index the larger row and search for
// complementary profiles for each admissible smaller-row representative.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using U=uint32_t;
using K=uint64_t;
int v,k,n,lo,hi;
U full;
std::vector<std::vector<U>> necklaces;
U rotate(U x,int s){return ((x>>s)|(x<<(n-s)))&full;}
int bit[33];
void generate(int pos,int period,int weight){
    if(pos>n){
        if(n%period==0){U x=0;for(int i=1;i<=n;i++)x=(x<<1)|bit[i];
            necklaces[weight].push_back(x);}
        return;
    }
    for(int b=bit[pos-period];b<=1;b++){
        bit[pos]=b;
        generate(pos+1,b==bit[pos-period]?period:pos,weight+b);
    }
}
K profile(U x){
    K key=0;
    for(int d=1;d<=n/2;d++){int c=std::popcount(x&rotate(x,d));
        if(c>hi)return UINT64_MAX;
        key=key*(hi+1)+c;}
    return key;
}
bool verify(U x,U y){
    uint64_t d=0;
    for(int i=0;i<n;i++){
        if((x>>i)&1)d|=K(1)<<(2*i);
        if((y>>i)&1)d|=K(2)<<(2*i);
    }
    for(int s=1;s<=n;s++){
        int c=std::popcount(d&((d>>s)|(d<<(v-s))));
        if(c<lo||c>hi)return false;
    }
    printf(" hit %llu",(unsigned long long)d);return true;
}
// Enumerate target minus this profile componentwise (no packed borrowing).
struct Entry{K key;U word;};
void targets(int s,int budget,K key,U x,std::vector<Entry>& idx){
    if(s>n/2){if(!budget)idx.push_back({key,x});return;}
    int c=std::popcount(x&rotate(x,s));
    for(int t=lo;t<=hi;t++){
        if(s*2==n && t%2)continue;
        int rem=budget-(t-lo)*(s*2==n?1:2);
        if(t>=c&&rem>=0&&rem<=n-1-2*s+(2*s==n))
            targets(s+1,rem,key*(hi+1)+t-c,x,idx);
    }
}
// Numeric orbit minimum among rotations is the lex least fixed-length word.
bool first(U x){
    for(int u=2;u<n;u++)if(std::gcd(u,n)==1){
        U y=0;
        for(U a=x;a;a&=a-1)y|=1u<<(std::countr_zero(a)*u%n);
        for(int j=0;j<n;j++)if(rotate(y,j)<x)return false;
    }
    return true;
}
bool search(){
    lo=k*(k-1)/(v-1);hi=lo+1;
    for(int a=0;a<=k/2;a++){
        int b=k-a,odd=2*a*b;
        int budget=k*(k-1)-odd-(n-1)*lo;
        if(odd<n*lo||odd>n*hi||budget<0||budget>=n)continue;
        // Sort B once. Use equality of the entire radix key for lookup;
        // cache a small directory of offsets keyed by the high digits.
        std::vector<Entry> bs;
        for(U y:necklaces[b]){K q=profile(y);if(q!=UINT64_MAX)bs.push_back({q,y});}
        std::sort(bs.begin(),bs.end(),[](auto i,auto j){return i.key<j.key;});
        if(bs.empty())continue;
        int shift=std::max(0,(int)std::bit_width(bs.back().key)-20);
        std::vector<int> offsets((bs.back().key>>shift)+2);
        for(auto item:bs)offsets[(item.key>>shift)+1]++;
        std::partial_sum(offsets.begin(),offsets.end(),offsets.begin());
        std::vector<Entry> wanted;
        targets(1,budget,0,0,wanted);
        // Every valid componentwise subtraction is also ordinary integer
        // subtraction. Test every full mask to exclude spurious borrow hits.
        std::vector<U> filter(1<<20);
        auto hash=[](K key){return (key*0x9e3779b97f4a7c15ULL)>>(64-25);};
        for(auto item:bs){auto h=hash(item.key);filter[h>>5]|=1u<<(h%32);}
        for(U x:necklaces[a])if(first(x)){
            auto xp=profile(x); if(xp==UINT64_MAX)continue;
            for(auto e:wanted){
                e.key-=xp;
                auto f=hash(e.key);if(!(filter[f>>5]>>(f%32)&1))continue;
                auto h=e.key>>shift;if(h+1>=offsets.size())continue;
                auto end=bs.begin()+offsets[h+1];
                auto first=std::lower_bound(bs.begin()+offsets[h],end,e.key,
                    [](Entry i,K key){return i.key<key;});
                for(auto j=first;j!=end && j->key==e.key;++j)
                    for(int r=0;r<n;r++)if(verify(x,rotate(j->word,r)))return true;
            }
        }
    }
    return false;
}
int main(int argc,char** argv){
    v=atoi(argv[1]);n=v/2;full=(1u<<n)-1;necklaces.resize(n+1);generate(1,1,0);
    for(int i=2;i<argc;i++){k=atoi(argv[i]);printf("%d %d",v,k);fflush(stdout);
        bool ok=search();printf(" %s\n",ok?"yes":"no");fflush(stdout);}
}
