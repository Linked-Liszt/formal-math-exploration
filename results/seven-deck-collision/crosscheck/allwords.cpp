// Full enumeration, using concatenation to evaluate a linear fingerprint of the deck.
// Equal fingerprints are always resolved by full integer decks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U = uint64_t;
using Deck = array<unsigned,64>;
int n,k;
U weight[6][2];

Deck exact(unsigned word){
    array<unsigned,128> tree{};
    tree[1]=1;
    for(int i=0;i<n;i++) for(int j=(1<<k)-1;j>0;j--)
        tree[2*j+((word>>i)&1)]+=tree[j];
    Deck d{};
    copy_n(tree.begin()+(1<<k),1<<k,d.begin());
    return d;
}
struct Half {unsigned bits; array<U,7> h{};};
constexpr int mod=8;
using Buckets = array<array<vector<Half>,mod>,16>;
Buckets halves(int start,int len,bool last){
    Buckets groups;
    for(unsigned w=0;w<(1u<<len);w++){
        int pop=0,sum=0;
        Half h{w<<start,{}};
        h.h[0]=1;
        for(int i=0;i<len;i++){
            int pos=last?len-1-i:i;
            int bit=(w>>pos)&1;
            pop+=bit;
            sum+=bit*(start+pos);
            for(int j=k;j>=1;j--)
                h.h[j]+=weight[last?k-j:j-1][bit]*h.h[j-1];
        }
        groups[pop][sum%mod].push_back(h);
    }
    return groups;
}
struct Entry {U key; unsigned word;};
int main(int argc,char** argv){
    if(argc!=3) return 2;
    n=atoi(argv[1]); k=atoi(argv[2]);
    if(k<3 || k>6 || n<k || n>30) return 2;
    U state=34781;
    for(auto& row:weight) for(auto& w:row){
        state^=state<<13;state^=state>>7;state^=state<<17;
        w=state;
    }
    auto left=halves(0,n/2,false),right=halves(n/2,n-n/2,true);
    U visited=0, decks=0, pairs=0, reduced=0;
    for(int ones=0;ones<=n;ones++) for(int rem=0;rem<mod;rem++){
        vector<Entry> rows;
        for(int l=max(0,ones-(n-n/2));l<=min(n/2,ones);l++)
            for(int m=0;m<mod;m++)
                for(const Half& a:left[l][m]) for(const Half& b:right[ones-l][(rem+mod-m)%mod]){
                    U fingerprint=0;
                    for(int j=0;j<=k;j++) fingerprint+=a.h[j]*b.h[k-j];
                    rows.push_back({fingerprint,a.bits|b.bits});
                }
        visited+=rows.size();
        sort(rows.begin(),rows.end(),[](Entry a,Entry b){return a.key<b.key;});
        for(size_t i=0;i<rows.size();){
            size_t j=i+1;
            while(j<rows.size() && rows[j].key==rows[i].key) j++;
            if(j==i+1) decks++;
            else{
                map<Deck,array<unsigned,4>> classes;
                for(size_t t=i;t<j;t++){
                    unsigned w=rows[t].word;
                    auto& ends=classes[exact(w)];
                    int e=2*(w&1)+(w>>(n-1));
                    for(auto c:ends) pairs+=c;
                    reduced+=ends[3-e];
                    ends[e]++;
                }
                decks+=classes.size();
            }
            i=j;
        }
    }
    assert(visited==(U(1)<<n));
    cout<<n<<' '<<k<<' '<<visited<<' '<<decks<<' '<<pairs<<' '<<reduced<<'\n';
}
