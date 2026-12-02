// Enumerate connected tile sets by fixing the entire occupancy around each C.
// Compile with C++17 and assertions enabled. Each (root,mask) is an independent shard.
#include <algorithm>
#include <string>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int W=256, mid=128*W+128;
constexpr int X[]={1,-1,-1,1}, Y[]={1,1,-1,-1};
int cap,root,maskAt[W*W],blocked[W*W],fan[W*W];
int bits(int i){return __builtin_popcount((unsigned)i);}
int port(int c,int i){return c+W*X[i]+Y[i];}
bool isA(int p){return !(p/W%2 || p%W%2);}
int ring(int m,int i){return (m>>(i%8))&1;}
struct Stats{long long count=0,sharp=0,next=0,straight=0,bent=0;int minimum=10000;};
map<int,Stats> stats;
vector<int> centers;
const int step[]={W,W+1,1,1-W,-W,-W-1,-1,W-1};
using Pending=vector<pair<int,int>>;
int opposite(int i){return (i+2)%4;}

// The eighth-turn sectors start at east, anticlockwise. At the horizontal
// and vertical endpoints of a quadrant these are the sectors facing C.
const int horiz[]={3,0,7,4}, vert[]={6,5,2,1};
void audit(int T){
    vector<int> sites;
    for(int c:centers) for(int i=0;i<4;i++) if(maskAt[c]&(1<<i)){
        for(auto [p,k]: {pair{c+W*X[i],horiz[i]},pair{c+Y[i],vert[i]}}){
            if(!fan[p])sites.push_back(p);
            fan[p]|=1<<k;
        }
    }
    bool valid=true;
    int M=0,f=0,N=centers.size(),b=N;
    for(int p:sites){
        int m=fan[p],t=bits(m);
        int starts=0;
        for(int i=0;i<8;i++)starts+=ring(m,i)&&!ring(m,i+7);
        if(starts>1 || (!isA(p)&&(t==4 || t==8))){valid=false;break;}
        if(t==8){M++;if(root==0 && p<mid){valid=false;break;}}
        else {b++; if(t==4)f++; else N++;}
    }
    // Follow a boundary cycle with the interior on the left. Its length
    // equals the whole perimeter in elementary edges precisely for a disk.
    if(valid){
        for(int c:centers)for(int i=0;i<4;i++)if(maskAt[c]&(1<<i))fan[c]|=3<<(2*i);
        int start=centers.front(),v=start,length=0;
        do{
            int i=0;
            while(i<8 && !(ring(fan[v],i)&&!ring(fan[v],i+7)))i++;
            assert(i<8);v+=step[i];length++;
            assert(length<=b);
        }while(v!=start);
        valid=length==b;
        for(int c:centers)fan[c]=0;
    }
    if(valid){
        assert(2*(int)(sites.size()+centers.size())-(3*T+b)+2*T==2);
        map<int,set<int>> adj,in,out;
        int Q=0,U=0,internalFan=0;
        for(int p:sites)if(isA(p)){
            adj[p]; internalFan+=bits(fan[p])-(fan[p]!=255);
        }
        for(int c:centers){
            int m=maskAt[c];
            if(bits(m)==1){Q++;continue;}
            U++;
            int missing=__builtin_ctz((unsigned)(15^m));
            int toward=(c/W)%2 ? W*X[missing] : Y[missing];
            int u=c-toward,v=c+toward;
            assert(adj.count(u)&&adj.count(v));
            adj[u].insert(v); adj[v].insert(u); in[v].insert(u);out[u].insert(v);
        }
        set<int> seen;vector<int> stack={adj.begin()->first};
        while(!stack.empty()){
            int p=stack.back();stack.pop_back();
            if(seen.insert(p).second)for(int v:adj[p])stack.push_back(v);
        }
        assert(seen.size()==adj.size() && U+1==(int)adj.size());
        assert(internalFan+U==(3*T-b)/2);
        int z=0,one=0,merges=0,K=0;
        long long straight=0,bent=0;
        set<pair<int,int>> charges;
        auto braced=[&](int u,int v){
            int d=abs(u-v)==2 ? 2*W:2;
            return adj[u].count(u+d)&&adj[u].count(u-d);
        };
        for(auto &[p,neighbors]:adj){
            assert(in[p].size()+out[p].size()==neighbors.size());
            if(fan[p]==255){assert(out[p].size()==4);}
            else {K+=out[p].size();if(bits(fan[p])==4)assert(!out[p].empty());}
            for(int i=0;i<4;i++){
                int v=p+2*step[2*i];
                int occupied=ring(fan[p],2*i)+ring(fan[p],2*i+7);
                assert((out[p].count(v)!=0)==(occupied==2));
                if(in[p].count(v))assert(occupied==1);
            }
            for(int v:out[p])if(fan[p]==255)assert(braced(p,v));
            if(in[p].empty()){z++;continue;}
            if(in[p].size()==1){one++;continue;}
            assert(in[p].size()==2 && fan[p]!=255);merges++;
            int u=*in[p].begin(),v=*in[p].rbegin();
            pair<int,int> e;
            if(u+v==2*p){
                straight++;
                assert(out[p].size()==1);
                e={p,*out[p].begin()};assert(braced(e.first,e.second));
            }else{
                bent++;
                assert(!(adj[u].count(u+v-p)&&adj[v].count(u+v-p)));
                e={braced(u,p)?v:u,p};assert(!braced(e.first,p));
            }
            assert(fan[e.first]!=255 && charges.insert(e).second);
        }
        // Recompute the source-deleted components and their attachment counts.
        set<int> done;
        int excess=0,internal=0;
        for(auto &[p,neighbors]:adj)if(fan[p]!=255 && !done.count(p)){
            set<int> attached;vector<int> todo={p};int twice=0;
            while(!todo.empty()){
                int u=todo.back();todo.pop_back();
                if(!done.insert(u).second)continue;
                for(int v:adj[u])if(fan[v]==255){assert(attached.insert(v).second);}
                else {twice++;todo.push_back(v);}
            }
            int r=twice/2;
            if(r<=2)assert((int)attached.size()<=min(r+1,2));
            for(int s:attached)for(int t:attached){
                int distance=abs(s/W-t/W)+abs(s%W-t%W);
                assert(distance<=2*(r+2));
            }
            excess+=(int)attached.size()-1;internal+=twice/2;
        }
        assert(excess==M-1 && internal==K);
        assert(z+one+merges==(int)adj.size() && merges==z-1 && z>=M);
        assert(merges<=K && f<=K && U==4*M+K && T==3*U+Q);
        assert(N+2*M+f==T+2 && N>=12*M);
        auto &entry=stats[M];
        entry.count++;entry.minimum=min(entry.minimum,N);
        entry.sharp+=N==12*M;entry.next+=N==12*M+1;
        entry.straight+=straight;entry.bent+=bent;
    }
    for(int p:sites)fan[p]=0;
}
void grow(Pending pending,int T){
    while(!pending.empty()){
        auto [p,i]=pending.back();pending.pop_back();
        int q=port(p,i),bit=1<<opposite(i);
        if(q<root || maskAt[q] || (blocked[q]&bit))continue;
        // Close this port, permanently forbidding the sector across it.
        blocked[q]|=bit;grow(pending,T);blocked[q]^=bit;
        for(int m:{1,2,4,8,7,11,13,14}){
            if(!(m&bit)||(m&blocked[q])||T+bits(m)>cap)continue;
            Pending next=pending;
            for(int j=0;j<4;j++)if(m&(1<<j))next.emplace_back(q,j);
            maskAt[q]=m;centers.push_back(q);
            grow(next,T+bits(m));
            centers.pop_back();maskAt[q]=0;
        }
        return;
    }
    audit(T);
}
int main(int argc,char**argv){
    if(argc==2 && string(argv[1])=="--fixture"){
        int x,y,m,T=0;root=-1;
        while(cin>>x>>y>>m){
            assert(abs(x)<120 && abs(y)<120 && (x+y)%2!=0);
            assert(m>0 && m<16 && (bits(m)==1 || bits(m)==3));
            int c=mid+x*W+y;assert(!maskAt[c]);
            centers.push_back(c);maskAt[c]=m;T+=bits(m);
        }
        assert(!centers.empty());audit(T);
        assert(stats.size()==1);
        cout<<stats.begin()->first<<" "<<stats.begin()->second.minimum<<"\n";
        return 0;
    }
    assert(argc==4);
    cap=atoi(argv[1]);assert(cap>0&&cap<60);
    int kind=atoi(argv[2]),m=atoi(argv[3]);
    Pending pending;
    if(kind==2){
        // Full source at the origin. Fix the four wing choices independently.
        // Count a room once, by its lexicographically first interior A.
        assert(cap>=12 && m>=0 && m<16);root=0;
        for(int i=0;i<4;i++){
            int c=mid+step[2*i],omitted=(i+((m>>i)&1)+3)%4;
            maskAt[c]=15^(1<<omitted);
            centers.push_back(c);
            for(int j=0;j<4;j++)if(maskAt[c]&(1<<j))pending.emplace_back(c,j);
        }
        grow(pending,12);
    }else{
        assert((kind==0||kind==1)&&(bits(m)==1||bits(m)==3)&&m>0&&m<16);
        root=mid+(kind?W:1);maskAt[root]=m;centers={root};
        for(int i=0;i<4;i++)if(m&(1<<i))pending.emplace_back(root,i);
        if(bits(m)<=cap)grow(pending,bits(m));
    }
    for(auto [n,s]:stats)cout<<cap<<" "<<kind<<" "<<m<<" "<<n<<" "<<s.count<<" "<<s.minimum<<" "<<s.sharp<<" "<<s.next<<" "<<s.straight<<" "<<s.bent<<"\n";
}
