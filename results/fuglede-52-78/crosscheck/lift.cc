// Reads row coordinates and a finite-slope mask. Domain propagation on rows,
// then direct projective dot-product tests on every proposed extension.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
using namespace std;
constexpr int p=13;
int mod(int n){return (n%p+p)%p;}
int inv[p], slope[13][13], code[13][13][13], mask;
using Point=array<int,3>;
using Bits=array<uint64_t,3>;
vector<Bits> pencils;
void init(){
    for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
    for(int x=1;x<p;x++)for(int h=0;h<p;h++)slope[x][h]=inv[x]*h%p;
    vector<Point> dirs;
    for(int n=1;n<2197;n++){
        Point v={n%p,n/p%p,n/169};
        if(*find_if(v.begin(),v.end(),[](int x){return x;})!=1)continue;
        int id=dirs.size();dirs.push_back(v);
        for(int k=1;k<p;k++)code[k*v[0]%p][k*v[1]%p][k*v[2]%p]=id;
    }
    for(auto a:dirs){
        Bits b{};
        for(int j=0;j<183;j++){
            auto v=dirs[j];if((a[0]*v[0]+a[1]*v[1]+a[2]*v[2])%p==0)b[j/64]|=1ULL<<(j%64);
        }
        pencils.push_back(b);
    }
}
struct Row{int t;vector<int> xs; vector<vector<int>> words;};
void shapes(Row &r,vector<int>&hs,vector<int> domains){
    int i=hs.size();if(i==int(r.xs.size())){r.words.push_back(hs);return;}
    for(int h=0;h<p;h++)if(domains[i]>>h&1){
        array<int,13> seen{};bool ok=true;
        for(int j=0;j<i;j++)if(++seen[slope[mod(r.xs[i]-r.xs[j])][mod(h-hs[j])]]==4){ok=false;break;}
        if(!ok)continue;
        auto next=domains;
        for(int j=i+1;j<int(next.size());j++){
            int bits=0;for(int k=0;k<p;k++)if(mask>>k&1)bits|=1<<mod(h+k*(r.xs[j]-r.xs[i]));
            if(!(next[j]&=bits)){ok=false;break;}
        }
        if(ok){hs.push_back(h);shapes(r,hs,next);hs.pop_back();}
    }
}
bool insert(const vector<Point>& chosen,Point q,Bits& dirs){
    array<int,183> mult{};
    for(auto a:chosen){
        int dx=mod(q[0]-a[0]),dy=mod(q[1]-a[1]),dt=mod(q[2]-a[2]);
        if(!dt && !(mask>>slope[dx][dy]&1))return false;
        int id=code[dx][dy][dt];if(++mult[id]>=4)return false;
        dirs[id/64]|=1ULL<<(id%64);
    }
    for(auto b:pencils)if(popcount(b[0]&dirs[0])+popcount(b[1]&dirs[1])+popcount(b[2]&dirs[2])>9)return false;
    return true;
}
long long cuts,live,solutions;int depth;
vector<Point> holes;
ofstream out;
void clause(const vector<int>& lits){if(out.is_open()){for(int i:lits)out<<i<<" ";out<<"0\n";}}
void recurse(vector<Point>& pts,Bits b,vector<int>&prefix,int d){
    depth=max(depth,d);
    int best=-1,score=14,values=0;
    for(int i=0;i<int(holes.size());i++){
        auto q=holes[i];if(q[1]<0)continue;
        int domain=0;
        for(int h=0;h<p;h++){
            auto copy=b;Point site{q[0],h,q[2]};
            if(insert(pts,site,copy))domain|=1<<h;
            if(popcount(unsigned(domain))>=score)break;
        }
        int count=popcount(unsigned(domain));
        if(count<score){best=i;score=count;values=domain;}
        if(score==0)break;
    }
    if(best<0){solutions++;return;}
    Point saved=holes[best];holes[best][1]=-1;
    for(int h=0;h<p;h++){
        prefix.push_back(-saved[1]-h);
        if(values>>h&1){
            Point q{saved[0],h,saved[2]};auto next=b;
            assert(insert(pts,q,next));pts.push_back(q);recurse(pts,next,prefix,d+1);pts.pop_back();
        }else clause(prefix);
        prefix.pop_back();
    }
    holes[best]=saved;
}
int main(int argc,char**argv){
    init();cin>>mask;if(argc>1)out.open(argv[1]);vector<Row> rows;
    for(int t=0;t<p;t++){
        int n;cin>>n;if(!n)continue;
        Row r{t};for(int i=0;i<n;i++){int x;cin>>x;r.xs.push_back(x);}
        vector<int> domains(n,8191),hs;domains[0]=1;shapes(r,hs,domains);
        if(r.words.empty()){clause({1});clause({-1});cout<<"0 0 0 0\n";return 0;}
        // Standardize output selector numbering by first-site secant slopes.
        auto key=[&](const vector<int>& v){vector<int> k;for(int i=1;i<n;i++)k.push_back(slope[mod(r.xs[i]-r.xs[0])][v[i]]);return k;};
        if(out.is_open())sort(r.words.begin(),r.words.end(),[&](auto &a,auto &b){return key(a)<key(b);});
        rows.push_back(move(r));
    }
    sort(rows.begin(),rows.end(),[](auto&a,auto&b){
        auto key=[](auto&r){int n=r.xs.size();return array<int,4>{n>=5?0:5-n,int(r.words.size()),-n,r.t};};
        return key(a)<key(b);
    });
    int var=1;auto domain=[&](int n){vector<int> list;for(int j=0;j<n;j++)list.push_back(var++);clause(list);};
    for(int i=0;i<2;i++)domain(rows.at(i).words.size());
    for(int i=2;i<int(rows.size());i++)for(int x:rows[i].xs){holes.push_back({x,var,rows[i].t});domain(p);}
    auto append=[](const Row&r,const vector<int>&h,vector<Point>&pts,Bits&b){
        for(int i=0;i<int(h.size());i++){Point q{r.xs[i],h[i],r.t};if(!insert(pts,q,b))return false;pts.push_back(q);}return true;
    };
    int a=0;
    for(auto &u:rows[0].words){
        ++a;vector<Point> base;Bits dirs{};assert(append(rows[0],u,base,dirs));
        int j=rows[0].words.size();
        for(auto& v:rows[1].words){
            ++j;auto pts=base;auto b=dirs;vector<int> prefix{-a,-j};
            if(append(rows[1],v,pts,b)){live++;recurse(pts,b,prefix,0);}
            else{cuts++;clause(prefix);}
        }
    }
    cout<<cuts<<" "<<live<<" "<<depth<<" "<<solutions<<"\n";
}
