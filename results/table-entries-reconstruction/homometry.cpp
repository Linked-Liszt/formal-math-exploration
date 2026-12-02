// Count one weight slice at one positive diameter, using endpoint halves.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
struct Half { U value, reverse; };
struct Record { U key, mask; bool operator<(const Record &r) const {return key<r.key;} };

bool same(U x,U y,int n) {
    for(int d=1;d<=n;d++)
        if(__builtin_popcountll(x&(x>>d))!=__builtin_popcountll(y&(y>>d))) return false;
    return true;
}

int main(int argc,char **argv) {
    if(argc!=3) return 2;
    int n=atoi(argv[1]), w=atoi(argv[2]);
    if(n<1||n>33||w<2||w>n+1) return 2;
    int h=(n+1)/2, center=(n+1)%2;
    vector<vector<Half>> halves(h+1);
    for(U v=1;v<(1ULL<<h);v+=2) {
        U rev=0;
        for(int i=0;i<h;i++) rev=(rev<<1)|((v>>i)&1);
        halves[__builtin_popcountll(v)].push_back({v,rev});
    }
    // Count before reserving so no transient reallocation exceeds the cap.
    size_t size=0;
    for(int c=0;c<=center;c++) for(int i=1;i<=h;i++) {
        int j=w-c-i;
        if(j<i||j>h) continue;
        U a=halves[i].size(), b=halves[j].size();
        size+= i==j?a*(a+1)/2:a*b;
    }
    vector<Record> records;
    records.reserve(size);
    for(int c=0;c<=center;c++) for(int i=1;i<=h;i++) {
        int j=w-c-i;
        if(j<i||j>h) continue;
        for(size_t t=0;t<halves[i].size();t++) {
            Half x=halves[i][t];
            for(size_t u=(i==j?t:0);u<halves[j].size();u++) {
                Half y=halves[j][u];
                U middle=U(c)<<h;
                U mask=x.value|middle|(y.reverse<<(h+center));
                U rev=y.value|middle|(x.reverse<<(h+center));
                records.push_back({mask*rev,mask});
            }
        }
    }
    if(records.size()!=size) return 3;
    sort(records.begin(),records.end());
    U candidates=0,pairs=0,first=0,second=0;
    for(size_t i=1;i<size;i++)
        for(size_t j=i;j>0 && records[j-1].key==records[i].key;j--) {
            candidates++;
            if(same(records[j-1].mask,records[i].mask,n)) {
                if(!pairs) {first=records[j-1].mask; second=records[i].mask;}
                pairs++;
            }
        }
    printf("%llu %llu %llu %llu %llu\n",(unsigned long long)size,
        (unsigned long long)candidates,(unsigned long long)pairs,
        (unsigned long long)first,(unsigned long long)second);
}
