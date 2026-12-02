// Enumerate by A-site stars, with C constraints between adjacent stars.
// Compile with g++ -std=c++17 -O3. Args: M, maximum K, maximum Q,
// maximum K-f+Q, maximum 3K+Q, minimum K.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
constexpr int W=80, O=40*W+40;
const int step[]={1,W,-1,-W}, diag[]={0,-1,-W-1,-W};
int fan[W*W], forbidden[W*W], atB[W*W], maskpop[256], full[256], spoke[256][4], bm[256][4];
int rot[8][256], image[8][W*W];
bool consecutive[256];
vector<int> candidates[4][3],sites;
int M,K,Q,slack,weight,kmin;
using Row=tuple<int,int,int>;
map<Row,long long> counts;
void accept(int k,int q,int f) {
    int holes=4*M+k-int(sites.size())+1;
    int sides=10*M+2-2*holes+3*k+q-f;
    for(int p:sites)for(int d:diag){
        int b=atB[p+d];
        if(b && (!consecutive[b] || maskpop[b]==4 || b==255))return;
    }
    // Quotient by D4 when the unique source has fixed the translation.
    if(M==1){
        for(int g=1;g<8;g++){
            // Compare transformed masks in deterministic site-index order,
            // including sites outside the support of the untransformed room.
            int first=W*W,sign=0;
            for(int p:sites){
                int u=image[g][p], v=rot[g][fan[p]]-fan[u];
                if(v && u<first){first=u;sign=v;}
                // Also compare missing transformed sites (inverse site lookup).
                int inv=(4-g)%4;
                // reflections below are rotations AFTER reflection, self-inverse.
                if(g&4)inv=g;
                if(!fan[image[inv][p]] && p<first){first=p;sign=-1;}
            }
            if(sign<0)return;
        }
    }
    counts[{M,holes,sides}]++;
    int tiles=12*M+3*k+q;
    // For one source the four mandatory triples already form a module.
    if(M==1)assert((sides==12)==(tiles==12));
    // Two modules can have at most one connector (they have just one
    // common point and different connectors cannot meet). Test the actual
    // pieces on every 27-tile candidate as well as every equality room.
    if((M==2 && tiles==27) || (sides==12*M && (M<=2 || getenv("DUMP_THREE")))){
        // Recover triples by their full spokes. Check the actual module and
        // connector geometry separately using the emitted fans.
        cout<<(sides==12*M?"EQ":"ROOM");
        for(int p:sites)cout<<" "<<(p%W-40)<<","<<(p/W-40)<<","<<fan[p];
        cout<<"\n";
    }
}
void visit(int idx,int dir,int m,int k,int q,int f){
    if(k>K || q>Q || k-f+q>slack || 3*k+q>weight || m>M)return;
    while(idx<int(sites.size())){
        int p=sites[idx],d=dir,v=spoke[fan[p]][d],u=p+step[d],back=(d+2)%4;
        if(++dir==4){dir=0;idx++;}
        if(!v || fan[u] || (forbidden[u]&(1<<back)))continue;
        if(v==1){
            forbidden[u]|=1<<back;
            visit(idx,dir,m,k,q+1,f);
            forbidden[u]^=1<<back;
        }
        for(int x:candidates[back][3-v]){
            bool ok=true;
            int addq=0;
            for(int j=0;j<4;j++){
                int a=spoke[x][j],z=u+step[j];
                if((forbidden[u]&(1<<j)) && a){ok=false;break;}
                if(!fan[z])continue;
                int b=spoke[fan[z]][(j+2)%4];
                if(a+b==2 || a+b==4){ok=false;break;}
                if(a+b==1 && !(forbidden[u]&(1<<j)))addq++;
            }
            if(!ok)continue;
            int src=(x==255),dk=src?0:full[x],df=maskpop[x]==4;
            if(m+src>M || k+dk>K || k+dk-f-df+q+addq>slack || 3*(k+dk)+q+addq>weight)continue;
            fan[u]=x;sites.push_back(u);
            for(int j=0;j<4;j++)atB[u+diag[j]]^=bm[x][j];
            visit(idx,dir,m+src,k+dk,q+addq,f+df);
            for(int j=0;j<4;j++)atB[u+diag[j]]^=bm[x][j];
            sites.pop_back();fan[u]=0;
        }
        return;
    }
    if(m==M && k>=kmin)accept(k,q,f);
}
int main(int argc,char**argv){
    assert(argc==7);
    M=atoi(argv[1]);K=atoi(argv[2]);Q=atoi(argv[3]);slack=atoi(argv[4]);weight=atoi(argv[5]);kmin=atoi(argv[6]);
    assert(4*M+K+2<39); // star graph radius <= number of triples
    for(int x=1;x<256;x++){
        maskpop[x]=__builtin_popcount(x);
        int starts=0;
        for(int i=0;i<8;i++)if(x>>i&1){
            starts+=!(x>>((i+7)%8)&1);
            spoke[x][((i+1)/2)%4]++;
            bm[x][i/2]|=1<<(((i^1)+4)%8);
            for(int g=0;g<8;g++){
                int j=(g&4)?7-i:i;
                rot[g][x]|=1<<((j+2*(g&3))%8);
            }
        }
        consecutive[x]=starts<=1;
        if(!consecutive[x])continue;
        for(int d=0;d<4;d++){
            candidates[d][spoke[x][d]].push_back(x);
            full[x]+=spoke[x][d]==2;
        }
    }
    for(int y=-38;y<=38;y++)for(int x=-38;x<=38;x++)for(int g=0;g<8;g++){
        int a=x,b=(g&4)?-y:y;
        for(int i=0;i<(g&3);i++){int h=a;a=-b;b=h;}
        image[g][O+x+y*W]=O+a+b*W;
    }
    sites.push_back(O);fan[O]=255;
    for(int d=0;d<4;d++)atB[O+diag[d]]=bm[255][d];
    visit(0,0,1,0,0,0);
    for(auto [row,c]:counts){auto [m,h,n]=row;cout<<m<<" "<<h<<" "<<n<<" "<<c<<"\n";}
}
