// Source-rooted C-cell growth, adapted from ../mirror-room-four-sources/crosscheck/rooms.cpp.
// One 4-bit root wing mask per shard. No retained list of rooms.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
constexpr int W=128, root=64*W+64;
const int X[]={1,-1,-1,1},Y[]={1,1,-1,-1};
const int horiz[]={3,0,7,4},vert[]={6,5,2,1},axis[]={W,1,-W,-1};
int mask[W*W],blocked[W*W],fan[W*W],cap,sidecap;
int maps[8][W*W],perms[8][16];
long long fixedsum[32];
vector<int> centers;
int bits(int m){return __builtin_popcount(unsigned(m));}
void count_room(int tiles){
    int sites[96],used=0,flats=0;
    for(int c:centers)for(int i=0;i<4;i++)if(mask[c]&(1<<i)){
        for(auto [p,b]:{pair{c+W*X[i],horiz[i]},pair{c+Y[i],vert[i]}}){
            if(!fan[p])sites[used++]=p;
            fan[p]|=1<<b;
        }
    }
    bool valid=true;
    for(int i=0;i<used;i++){
        int p=sites[i],m=fan[p];
        int starts=m & ~((m<<1)|(m>>7));
        if(bits(starts)>1 || (bits(m)==4 && (p/W%2 || p%W%2)) || (m==255 && p!=root))valid=false;
        flats+=bits(m)==4;
        fan[p]=0;
    }
    // With one interior vertex and simple local links, b=V-1.
    // 2V-(3T+b)+2T=2 is equivalent to a disk (connected by growth).
    int v=used+centers.size(),sides=v-1-flats;
    if(!valid || v!=tiles+1 || sides>sidecap)return;
    for(int g=0;g<8;g++){
        bool fixed=true;
        for(int c:centers)if(mask[maps[g][c]]!=perms[g][mask[c]]){fixed=false;break;}
        fixedsum[sides]+=fixed;
    }
}
using Ports=vector<pair<int,int>>;
void grow(Ports pending,int tiles){
    while(!pending.empty()){
        auto [p,i]=pending.back();pending.pop_back();
        int c=p+W*X[i]+Y[i],bit=1<<((i+2)%4);
        if(mask[c] || (blocked[c]&bit))continue;
        blocked[c]|=bit;grow(pending,tiles);blocked[c]^=bit;
        for(int m:{1,2,4,8,7,11,13,14}){
            if(!(m&bit)||(m&blocked[c])||tiles+bits(m)>cap)continue;
            Ports next=pending;
            for(int j=0;j<4;j++)if(m&(1<<j))next.emplace_back(c,j);
            mask[c]=m;centers.push_back(c);grow(next,tiles+bits(m));centers.pop_back();mask[c]=0;
        }
        return;
    }
    count_room(tiles);
}
int main(int argc,char**argv){
    assert(argc==3);sidecap=atoi(argv[1]);int shard=atoi(argv[2]);
    assert(sidecap>=12 && sidecap<=24 && shard>=0 && shard<16);
    cap=sidecap+(sidecap-12)/2;
    for(int g=0;g<8;g++){
        auto transform=[g](int x,int y){if(g&1)swap(x,y);return pair{(g&2)?-x:x,(g&4)?-y:y};};
        for(int x=-48;x<=48;x++)for(int y=-48;y<=48;y++){
            auto [u,v]=transform(x,y);maps[g][root+x*W+y]=root+u*W+v;}
        for(int m=0;m<16;m++)for(int i=0;i<4;i++)if(m&(1<<i)){
            auto d=transform(X[i],Y[i]);for(int j=0;j<4;j++)if(d==pair{X[j],Y[j]})perms[g][m]|=1<<j;}
    }
    Ports ports;
    for(int i=0;i<4;i++){
        int c=root+axis[i],omitted=(i+((shard>>i)&1)+3)%4;
        mask[c]=15^(1<<omitted);centers.push_back(c);
        for(int j=0;j<4;j++)if(mask[c]&(1<<j))ports.emplace_back(c,j);
    }
    grow(ports,12);
    for(int s=12;s<=sidecap;s++)cout<<s<<" "<<fixedsum[s]<<"\n";
}
