// One inversion-number slice. All arithmetic in the filter is mod 2^64.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U = uint64_t;
using Record = pair<U,U>;
int n,k,chooseN[14][14];
U weight[13][13][13];
vector<Record> rows;

void generate(unsigned freeMask,int remaining,U hash,U word) {
    int left=__builtin_popcount(freeMask), pos=n-left;
    if (!left) {
        if(remaining==0) rows.emplace_back(hash,word);
        return;
    }
    int rank=0;
    for(unsigned bits=freeMask; bits; bits &= bits-1, ++rank) {
        if(rank>remaining) break;
        if(remaining-rank>(left-1)*(left-2)/2) continue;
        int v=__builtin_ctz(bits), pastBelow=v-rank;
        generate(freeMask^(1u<<v), remaining-rank, hash+weight[pos][v][pastBelow],
                 (word<<4)|v);
    }
}

vector<int> deck(U word) {
    vector<int> counts;
    int fact=1;
    for(int i=1;i<=k;i++) fact*=i;
    counts.resize(fact);
    for(unsigned mask=0; mask<(1u<<n); ++mask) {
        if(__builtin_popcount(mask)!=k) continue;
        unsigned used=0;
        int code=0, len=0;
        for(int i=0;i<n;i++) if(mask&(1u<<i)) {
            int v=(word>>(4*(n-1-i)))&15;
            code=code*(len+1)+__builtin_popcount(used>>v);
            used|=1u<<v;
            len++;
        }
        counts[code]++;
    }
    return counts;
}

int main(int argc,char**argv) {
    if(argc!=4) return 2;
    n=atoi(argv[1]); k=atoi(argv[2]); int inv=atoi(argv[3]);
    if(n<1||n>12||k<1||k>n||k>6||(k==1 && inv!=0)) return 2;
    for(int i=0;i<=n;i++) {
        chooseN[i][0]=1;
        for(int j=1;j<=i;j++) chooseN[i][j]=chooseN[i-1][j]+chooseN[i-1][j-1];
    }
    U seed=12345;
    for(int a=0;a<k;a++) for(int b=0;a+b<k;b++)
    for(int c=0;a+b+c<k;c++) {
        int d=k-1-a-b-c;
        seed=seed*6364136223846793005ULL+1442695040888963407ULL;
        U coeff=seed^(seed>>33);
        for(int i=0;i<n;i++) for(int v=0;v<n;v++)
        for(int s=max(0,i+v+1-n);s<=min(i,v);s++)
            weight[i][v][s]+=coeff*chooseN[s][a]*chooseN[i-s][b]*
                chooseN[v-s][c]*chooseN[n-1-i-v+s][d];
    }
    if(k==1) { // No inversion slicing is valid here.
        for(int j=0;j<=n*(n-1)/2;j++) generate((1u<<n)-1,j,0,0);
    } else generate((1u<<n)-1,inv,0,0);
    sort(rows.begin(),rows.end());
    U ties=0,pairs=0,first=0,second=0;
    for(size_t i=0,j;i<rows.size();i=j) {
        j=i+1;
        while(j<rows.size()&&rows[j].first==rows[i].first) j++;
        if(j==i+1) continue;
        ties+=j-i;
        map<vector<int>,pair<U,U>> seen;
        for(size_t t=i;t<j;t++) {
            auto &group=seen[deck(rows[t].second)];
            if(group.first && !pairs) {first=group.second; second=rows[t].second;}
            pairs+=group.first++;
            group.second=rows[t].second;
        }
    }
    cout<<rows.size()<<" "<<ties<<" "<<pairs<<" "<<first<<" "<<second<<"\n";
}
