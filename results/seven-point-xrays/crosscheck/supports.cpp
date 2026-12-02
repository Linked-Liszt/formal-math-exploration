// Enumerate normalized noncollinear parity supports, with no symmetry quotient.
// Usage: supports SIDE > supports.txt (each row: site indices, -1, center coordinates).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using Mask=unsigned __int128;
using Pt=pair<int,int>;
using Eq=array<int,3>;
int n;
Mask leftEdge,bottomEdge;
int first(Mask m){
    auto lo=(unsigned long long)m;
    return lo ? __builtin_ctzll(lo) : 64+__builtin_ctzll((unsigned long long)(m>>64));
}
bool odd(Mask m){return __builtin_parityll((unsigned long long)(m^(m>>64)));}
struct Pencil{Pt p; vector<Mask> rows; Mask live=0; int dim=0;};
vector<Pencil> centers;
int joinId[100][100];
vector<vector<int>> meet;
vector<Mask> sitesOn;
set<Mask> seen;
void inspect(Mask m){
    if(!(m&leftEdge) || !(m&bottomEdge) || !seen.insert(m).second) return;
    int a=first(m);
    Mask rest=m^(Mask(1)<<a);
    if(!rest) return;
    int b=first(rest);
    if(!(m&~sitesOn[joinId[a][b]])) return;
    // Each center occurs at the intersection of a line from a and a
    // line from a support point off that line.
    set<int> candidates,used;
    for(Mask t=rest;t;t&=t-1){
        int l=joinId[a][first(t)];
        if(!used.insert(l).second) continue;
        Mask outside=m&~sitesOn[l];
        int c=first(outside);
        for(Mask u=m^(Mask(1)<<c);u;u&=u-1){
            int i=meet[l][joinId[c][first(u)]];
            if(i>=0) candidates.insert(i);
        }
    }
    vector<Pt> valid;
    for(int i:candidates){
        auto &p=centers[i];
        if(m&~p.live) continue;
        if(none_of(p.rows.begin(),p.rows.end(),[&](Mask row){return odd(row&m);}))
            valid.push_back(p.p);
    }
    if(valid.size()<3) return;
    for(Mask t=m;t;t&=t-1) printf("%d ",first(t));
    printf("-1");
    for(auto [x,y]:valid) printf(" %d %d",x,y);
    puts("");
}
// Given a basis for the currently possible indicator vectors, intersect
// its span with each new linear functional by canceling one odd generator.
void impose(vector<Mask>& basis,Mask row){
    size_t pivot=basis.size();
    for(size_t i=0;i<basis.size();i++) if(odd(row&basis[i])){
        if(pivot==basis.size()) pivot=i;
        else basis[i]^=basis[pivot];
    }
    if(pivot<basis.size()){basis[pivot]=basis.back();basis.pop_back();}
}
void expand(Mask m,const vector<Mask>& basis,int i){
    if(!i) {inspect(m);return;}
    expand(m,basis,i-1); expand(m^basis[i-1],basis,i-1);
}
vector<int> order;
void descend(vector<Mask> basis,int after,int depth){
    if(basis.empty()) return;
    Mask live=0;
    for(auto b:basis) live|=b;
    if(!(live&leftEdge) || !(live&bottomEdge)) return;
    if(depth==3 || basis.size()<=6){
        expand(0,basis,basis.size());return;
    }
    for(int j=after;j<(int)order.size();j++){
        const auto &p=centers[order[j]];
        Mask common=live&p.live;
        if(!(common&leftEdge) || !(common&bottomEdge)) continue;
        auto sub=basis;
        for(Mask t=live&~common;t;t&=t-1) impose(sub,t&-t);
        for(Mask row:p.rows) if(row&common) impose(sub,row);
        descend(sub,j+1,depth+1);
    }
}
int main(int argc,char**argv){
    assert(argc==2);n=atoi(argv[1]);assert(n>=2&&n<=10);
    map<Eq,int> numbers;
    vector<Eq> lines;
    for(int i=0;i<n*n;i++){
        if(i<n) leftEdge|=Mask(1)<<i;
        if(i%n==0) bottomEdge|=Mask(1)<<i;
        for(int j=0;j<i;j++){
            int a=i%n-j%n,b=j/n-i/n,g=gcd(a,b);
            if(a<0 || (a==0&&b<0))g=-g;
            a/=g;b/=g;
            Eq l={a,b,a*(i/n)+b*(i%n)};
            auto [it,added]=numbers.emplace(l,lines.size());
            if(added){lines.push_back(l);sitesOn.push_back(0);}
            int k=it->second;joinId[i][j]=joinId[j][i]=k;
            sitesOn[k]|=(Mask(1)<<i)|(Mask(1)<<j);
        }
    }
    map<Pt,int> lookup;
    meet.assign(lines.size(),vector<int>(lines.size(),-1));
    for(int i=0;i<(int)lines.size();i++) for(int j=0;j<i;j++){
        auto [a,b,c]=lines[i];auto [d,e,f]=lines[j];
        int den=a*e-b*d,x=c*e-b*f,y=a*f-c*d;
        if(!den || x%den || y%den)continue;
        Pt p={x/den,y/den};
        auto [it,added]=lookup.emplace(p,centers.size());
        if(added)centers.push_back({p,{}});
        meet[i][j]=meet[j][i]=it->second;
    }
    for(auto& p:centers){
        auto [x,y]=p.p;
        map<Pt,Mask> dirs;
        for(int i=0;i<n*n;i++){
            int u=i/n-x,v=i%n-y,g=gcd(u,v);
            if(!g)continue;
            if(u<0 || (!u&&v<0))g=-g;
            dirs[{u/g,v/g}]|=Mask(1)<<i;
        }
        for(auto [dir,m]:dirs) if(m&(m-1)){
            p.rows.push_back(m);p.live|=m;
            for(m&=m-1;m;m&=m-1)p.dim++;
        }
    }
    int viable=0;
    for(int i=0;i<(int)centers.size();i++){
        const auto &p=centers[i];
        if(p.rows.size()<2)continue;
        viable++;
        if((p.live&leftEdge)&&(p.live&bottomEdge))order.push_back(i);
    }
    fprintf(stderr,"pencils %d, both edges %zu\n",viable,order.size());
    sort(order.begin(),order.end(),[](int a,int b){return centers[a].dim<centers[b].dim;});
    for(int j=0;j<(int)order.size();j++){
        vector<Mask> basis;
        for(Mask row:centers[order[j]].rows){
            Mask start=row&-row;
            for(row-=start;row;row&=row-1)basis.push_back(start|(row&-row));
        }
        descend(basis,j+1,1);
    }
}
