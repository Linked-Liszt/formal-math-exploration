// Independent generator of necessary local clauses. The three-dimensional
// directions form an affine plane (ds=1) plus its line at infinity.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int p=13;
int residue(int v){return (v%p+p)%p;}
int inverse[p], direction[p][p][p], pencil[183][14], bound=9, cap=4;
void geometry(){
    for(int a=1;a<p;a++)for(int b=1;b<p;b++)if(a*b%p==1)inverse[a]=b;
    for(int x=0;x<p;x++)for(int h=0;h<p;h++)for(int s=0;s<p;s++){
        if(s)direction[x][h][s]=13*(x*inverse[s]%p)+h*inverse[s]%p;
        else direction[x][h][s]=169+(x?h*inverse[x]%p:13);
    }
    for(int d=0;d<183;d++){
        if(d<169){
            int x=d/13,h=d%13;
            for(int k=0;k<p;k++)pencil[d][k]=13*k+residue(h-k*x);
            pencil[d][13]=169+x;
        }else{
            int k=d-169;
            for(int t=0;t<p;t++)pencil[d][t]=13*k+t;
            pencil[d][13]=182;
        }
    }
}
struct Point{int x,h,s;};
struct Counts{array<unsigned char,183> marked{},load{};};
struct Row{int s;vector<int>x;vector<vector<int>> shapes;};
int allowed=0;
bool compatible_slope(int x,int h){return x && (allowed&(1<<(h*inverse[x]%p)));}
void row_shapes(Row &r,vector<int>& y){
    int i=y.size();
    if(i==(int)r.x.size()){r.shapes.push_back(y);return;}
    // Each candidate is determined by its secant to the first point.
    for(int k=0;k<p;k++)if(allowed&(1<<k)){
        int h=residue(k*(r.x[i]-r.x[0]));
        int multiplicity[p]{};
        bool good=true;
        for(int j=0;j<i;j++){
            int dx=residue(r.x[i]-r.x[j]), dh=residue(h-y[j]);
            int slope=dh*inverse[dx]%p;
            if(!(allowed&(1<<slope)) || ++multiplicity[slope]>=cap){good=false;break;}
        }
        if(good){y.push_back(h);row_shapes(r,y);y.pop_back();}
    }
}
bool attach(Counts& c,const vector<Point>& base,Point u){
    int on_line[183]{};
    for(auto v:base){
        int x=residue(u.x-v.x),h=residue(u.h-v.h),s=residue(u.s-v.s);
        if(!s && !compatible_slope(x,h))return false;
        int d=direction[x][h][s];
        if(++on_line[d]>=cap)return false;
        if(c.marked[d])continue;
        c.marked[d]=1;
        for(int l:pencil[d])if(++c.load[l]>bound)return false;
    }
    return true;
}
struct Site{int x,s,first;};
vector<Site> holes;
ofstream body;
long long clauses=0,cut_pairs=0,live_pairs=0,unblocked=0;
int nv=0,maximum_depth=0;
void emit(const vector<int>& prefix,int candidate){
    for(int a:prefix)body<<-a<<' ';
    body<<-candidate<<" 0\n";clauses++;
}
void some(int start,int length){
    for(int i=0;i<length;i++)body<<start+i<<' ';
    body<<"0\n";clauses++;
}
// Every conflict clause excludes a particular incompatible selection.
// A terminal compatible selection is left possible; SAT must see it.
void extend(const Counts& c,vector<Point>& base,vector<int>& prefix,vector<bool>& occupied,int depth){
    maximum_depth=max(maximum_depth,depth);
    if(depth==5){unblocked++;return;}
    int best=-1,fewest=14;
    array<bool,p> best_ok{};
    for(int i=0;i<(int)holes.size();i++)if(!occupied[i]){
        int n=0;array<bool,p> ok{};
        auto q=holes[i];
        for(int h=0;h<p;h++){
            Counts next=c;
            if(attach(next,base,{q.x,h,q.s})){ok[h]=true;if(++n>=fewest)break;}
        }
        if(n<fewest){best=i;fewest=n;best_ok=ok;}
        if(!n)break;
    }
    if(best<0){unblocked++;return;}
    Site q=holes[best];occupied[best]=true;
    for(int h=0;h<p;h++){
        int var=q.first+h;
        if(!best_ok[h])emit(prefix,var);
        else{
            Point u{q.x,h,q.s};Counts next=c;
            if(!attach(next,base,u))abort();
            base.push_back(u);prefix.push_back(var);
            extend(next,base,prefix,occupied,depth+1);
            prefix.pop_back();base.pop_back();
        }
    }
    occupied[best]=false;
}
int main(int argc,char**argv){
    if(argc<2)return 2;
    if(argc==4){bound=stoi(argv[2]);cap=stoi(argv[3]);}
    geometry();cin>>allowed;vector<Row> rows;
    for(int s=0;s<p;s++){
        int n;cin>>n;Row r;r.s=s;
        for(int i=0;i<n;i++){int x;cin>>x;r.x.push_back(x);}
        if(n){vector<int> y{0};row_shapes(r,y);rows.push_back(r);}
    }
    stable_sort(rows.begin(),rows.end(),[](const Row&a,const Row&b){
        bool aa=a.x.size()>=5,bb=b.x.size()>=5;
        if(aa!=bb)return aa;
        if(!aa && a.x.size()!=b.x.size())return a.x.size()>b.x.size();
        if(a.shapes.size()!=b.shapes.size())return a.shapes.size()<b.shapes.size();
        return a.x.size()>b.x.size();
    });
    string file=argv[1],temp=file+".body";body.open(temp);
    if(rows.size()<2)return 2;
    if(any_of(rows.begin(),rows.end(),[](auto&r){return r.shapes.empty();})){
        nv=1;body<<"1 0\n-1 0\n";clauses=2;
    }else{
        int na=rows[0].shapes.size(),nb=rows[1].shapes.size();
        some(1,na);some(na+1,nb);nv=na+nb;
        for(int i=2;i<(int)rows.size();i++)for(int x:rows[i].x){
            holes.push_back({x,rows[i].s,nv+1});some(nv+1,p);nv+=p;
        }
        vector<bool> occupied(holes.size());
        for(int a=0;a<na;a++){
            vector<Point> points;Counts state;
            for(int i=0;i<(int)rows[0].x.size();i++){
                Point u{rows[0].x[i],rows[0].shapes[a][i],rows[0].s};
                if(!attach(state,points,u))abort();
                points.push_back(u);
            }
            for(int b=0;b<nb;b++){
                int av=a+1,bv=na+1+b;
                auto full=points;Counts pair=state;bool good=true;
                for(int i=0;i<(int)rows[1].x.size();i++){
                    Point u{rows[1].x[i],rows[1].shapes[b][i],rows[1].s};
                    if(!attach(pair,full,u)){good=false;break;}
                    full.push_back(u);
                }
                if(!good){emit({av},bv);cut_pairs++;}
                else{live_pairs++;vector<int> chosen{av,bv};extend(pair,full,chosen,occupied,0);}
            }
        }
    }
    body.close();ifstream source(temp);ofstream cnf(file);
    cnf<<"p cnf "<<nv<<" "<<clauses<<"\n"<<source.rdbuf();
    source.close();cnf.close();remove(temp.c_str());
    cout<<cut_pairs<<" "<<live_pairs<<" "<<maximum_depth<<" "<<unblocked<<" "<<clauses<<"\n";
}
