// Contiguous half-word search. Run as census N K, 3 <= K <= 7, K <= N <= 48.
// No tables from the submission, no parity cuts, no fixed ends, no reversal assumption.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Int = int64_t;
using Mask = uint64_t;
using Key = array<int,7>;
int n,k;
Int chooseN[49][8];
struct Signs { Mask pos,neg; };
map<Key,vector<Signs>> leftRows;
Int halfCount[2], differences, linearHits, pairs, spans[49];
array<Int,256> deck(Mask w){
    array<Int,256> a{};
    a[1]=1; // sentinel high bit encodes pattern length
    for(int i=0;i<n;i++)
        for(int t=(1<<k)-1;t>=1;t--)
            a[2*t+((w>>i)&1)] += a[t];
    return a;
}
string word(Mask w){
    string s(n,'0');
    for(int i=0;i<n;i++) s[i]+=(w>>i)&1;
    return s;
}

using Coeff = array<Int,21>; // 1 J^b 1 with a initial wildcards
struct FreeBit { int pos; Coeff col; };
void fill(const vector<FreeBit>& bits, const vector<Coeff>& lo, const vector<Coeff>& hi,
          int j, Coeff goal, Mask common, Signs d){
    for(size_t t=0;t<goal.size();t++)
        if(goal[t]<lo[j][t] || goal[t]>hi[j][t]) return;
    if(j==int(bits.size())){
        linearHits++;
        Mask x=d.pos|common,y=d.neg|common;
        if(deck(x)==deck(y)){
            pairs++;
            cout << word(x) << ' ' << word(y) << '\n';
        }
        return;
    }
    fill(bits,lo,hi,j+1,goal,common,d);
    for(size_t t=0;t<goal.size();t++) goal[t]-=bits[j].col[t];
    fill(bits,lo,hi,j+1,goal,common|(Mask(1)<<bits[j].pos),d);
}
void complete(Signs d){
    if(!d.pos || !d.neg) return;
    if(__builtin_ctzll(d.pos)>__builtin_ctzll(d.neg)) return; // swap only
    differences++;
    Mask used=d.pos|d.neg;
    spans[64-__builtin_clzll(used)-__builtin_ctzll(used)]++;
    vector<FreeBit> bits;
    Coeff fixed{}, columns[48]{};
    for(int i=0;i<n;i++){
        auto sign=[&](int j){return int((d.pos>>j)&1)-int((d.neg>>j)&1);};
        int a=sign(i);
        for(int j=i+1;j<n;j++){
            int b=sign(j);
            if(a==-b) continue; // opposite, or both free
            int t=0;
            for(int l=0;l<=k-2;l++) for(int m=0;m<=k-2-l;m++,t++){
                Int h=chooseN[i][l]*chooseN[j-i-1][m];
                if(a && b) fixed[t]-=a*h;
                else if(!a) columns[i][t]+=b*h;
                else columns[j][t]+=a*h;
            }
        }
        if(a==0) bits.push_back({i,{}}); 
    }
    for(auto& bit:bits) bit.col=columns[bit.pos];
    // Irrelevant free bits (e.g. padding) can be postponed until feasibility.
    sort(bits.begin(),bits.end(),[](const FreeBit& a,const FreeBit& b){
        auto norm=[](const Coeff& c){Int s=0; for(auto x:c) s+=abs(x); return s;};
        return norm(a.col)>norm(b.col);
    });
    vector<Coeff> lo(bits.size()+1),hi(bits.size()+1);
    for(int i=int(bits.size())-1;i>=0;i--)
        for(size_t t=0;t<fixed.size();t++){
            lo[i][t]=lo[i+1][t]+min<Int>(0,bits[i].col[t]);
            hi[i][t]=hi[i+1][t]+max<Int>(0,bits[i].col[t]);
        }
    fill(bits,lo,hi,0,fixed,0,d);
}

struct HalfSearch {
    bool right;
    int length;
    Int value[49][7]{}, limit[49][7]{};
    // Rounded positions of roots of U_j on [0,100]. Any integer roots are sound.
    const int fractions[7][6]={{},{50},{25,75},{15,50,85},{10,35,65,90},
                                {7,25,50,75,93},{5,19,39,61,81,95}};
    explicit HalfSearch(bool r):right(r),length(r?n-n/2:n/2){
        for(int i=n-1;i>=0;i--) for(int j=0;j<k;j++){
            Int v=1;
            for(int t=0;t<j;t++){
                int root=length+((n-1-length)*fractions[j][t]+50)/100;
                v*=i-root;
            }
            value[i][j]=v;
            limit[i][j]=limit[i+1][j]+abs(v);
        }
    }
    void visit(int i,array<Int,7> sums, Signs d){
        for(int j=k-1;j>=0;j--) if(abs(sums[j])>limit[i][j]) return;
        if(i==length){
            halfCount[right]++;
            Key key{};
            for(int pos=0;pos<n;pos++){
                int s=int((d.pos>>pos)&1)-int((d.neg>>pos)&1);
                if(s) for(int j=0;j<k;j++) key[j]+=(right?-s:s)*chooseN[pos][j];
            }
            if(!right) leftRows[key].push_back(d);
            else{
                auto it=leftRows.find(key);
                if(it!=leftRows.end()) for(auto other:it->second)
                    complete({d.pos|other.pos,d.neg|other.neg});
            }
            return;
        }
        visit(i+1,sums,d);
        Mask bit=Mask(1)<<(right?n-1-i:i);
        for(int j=0;j<k;j++) sums[j]+=value[i][j];
        visit(i+1,sums,{d.pos|bit,d.neg});
        for(int j=0;j<k;j++) sums[j]-=2*value[i][j];
        visit(i+1,sums,{d.pos,d.neg|bit});
    }
};

int main(int argc,char** argv){
    if(argc!=3) return 2;
    n=atoi(argv[1]);k=atoi(argv[2]);
    if(k<3 || k>7 || n<k || n>48) return 2;
    for(int i=0;i<=n;i++){
        chooseN[i][0]=1;
        for(int j=1;j<=min(i,7);j++) chooseN[i][j]=chooseN[i-1][j]+chooseN[i-1][j-1];
    }
    for(bool side:{false,true}) HalfSearch(side).visit(0,{},{});
    for(int len=1;len<=n;len++) if(spans[len])
        cout << "# span " << len << ' ' << spans[len] << '\n';
    cout << "# n k left right differences completions pairs\n# "
         << n<<' '<<k<<' '<<halfCount[0]<<' '<<halfCount[1]<<' '<<differences<<' '<<linearHits<<' '<<pairs<<'\n';
}
