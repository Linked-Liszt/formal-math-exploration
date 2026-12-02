// A reduced decision diagram for grids admitting a different grid with the same clues.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Node=array<int,4>;

struct NodeHash {
    size_t operator()(const Node &a) const {
        U h=0;
        for(unsigned x:a) h=(h^x)*0x9e3779b97f4a7c15ULL;
        return h^(h>>32);
    }
};
vector<Node> nodes(2);
unordered_map<Node,int,NodeHash> uniqueNode;
unordered_map<U,int> joins;
unordered_map<U,int> states;

int intern(const Node &a) {
    if(a[0]<2 && a[0]==a[1] && a[0]==a[2] && a[0]==a[3]) return a[0];
    auto [it,fresh]=uniqueNode.emplace(a,nodes.size());
    if(fresh) nodes.push_back(a);
    return it->second;
}
int unite(int a,int b) {
    if(a==b||b==0||a==1) return a;
    if(a==0||b==1) return b;
    if(a>b) swap(a,b);
    U key=(U(a)<<32)|b;
    auto hit=joins.find(key);
    if(hit!=joins.end()) return hit->second;
    Node out;
    for(int i=0;i<4;i++) out[i]=unite(nodes[a][i],nodes[b][i]);
    int id=intern(out);
    joins.emplace(key,id);
    return id;
}

int len(int queue) {return 31-__builtin_clz(abs(queue));}
// Sentinel at the high end, oldest event at the low end. Negative = alternate ahead.
int advance(int q,int a,int b) {
    if(q<0) {
        int v=advance(-q,b,a);
        return v==1?1:-v;
    }
    int other=1;
    if(a>=0) q+=(1+a)*(1<<len(q));
    if(b>=0) other=2+b;
    if(q>1 && other>1) {
        if((q^other)&1) return 0;
        q>>=1; other>>=1;
    }
    return other>1?-other:q;
}
bool canFinish(int q,int prev,int alt,int remaining) {
    if(q==1) return true;
    int lagPrev=q>0?alt:prev;
    int v=abs(q), l=len(v), events=v^(1<<l);
    if(!lagPrev && !(events&1)) return false;
    int required=l+__builtin_popcount(events)-(!lagPrev);
    return required<=remaining;
}
int ambiguous(int rem,int prev,int alt,int q,int p,bool changed) {
    if(!canFinish(q,prev&1,alt&1,rem)||!canFinish(p,prev>>1,alt>>1,rem)) return 0;
    if(!rem) return changed;
    if(changed && q==1 && p==1 && prev==alt) return 1;
    // At entry, surviving backlogs are <= floor(total length/2) <= 11 (n<=23).
    U key=((U(rem)*4+prev)*4+alt)*2+changed;
    key=(key*8192+(q+4095))*8192+(p+4095);
    auto hit=states.find(key);
    if(hit!=states.end()) return hit->second;
    Node out{};
    for(int x=0;x<4;x++) for(int y=0;y<4;y++) {
        if(__builtin_popcount(x)!=__builtin_popcount(y)) continue;
        int s=advance(q,(x&1)?!(prev&1):-1,(y&1)?!(alt&1):-1);
        int t=advance(p,(x&2)?!(prev&2):-1,(y&2)?!(alt&2):-1);
        if(s && t) out[x]=unite(out[x],ambiguous(rem-1,x,y,s,t,changed||x!=y));
    }
    int id=intern(out);
    states.emplace(key,id);
    return id;
}

unordered_map<U,U> counts;
U count(int id,int rem) {
    if(id<2) return id?(U(1)<<(2*rem)):0;
    U key=(U(id)<<5)|rem;
    auto hit=counts.find(key);
    if(hit!=counts.end()) return hit->second;
    U ans=0;
    for(int child:nodes[id]) ans+=count(child,rem-1);
    counts.emplace(key,ans);
    return ans;
}
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    int n=atoi(argv[1]);
    if(n<0||n>23) return 2;
    int root=ambiguous(n,0,0,1,1,false);
    U answer=(U(1)<<(2*n))-count(root,n);
    printf("%llu %zu %zu %zu\n",(unsigned long long)answer,states.size(),nodes.size(),joins.size());
}
