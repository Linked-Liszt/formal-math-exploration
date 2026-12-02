// Necessary height test for one Boolean grid and one allowed slope mask.
// Input: 13-bit slope mask, then 13 rows each given by count and abscissas.
// A bit represents a projective difference. A pencil is a mask of 14 bits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

#include <vector>
using namespace std;
constexpr int P=13, N=52;
using Bits=array<uint64_t,3>;
using Vec=array<int,N>;
int inv[P], dir[P][P][P], slope_mask, site_count;
bool first_only=false;
array<Bits,183> pencils{};
int mod(int x){int r=x%P;return r<0?r+P:r;}
void put(Bits& b,int i){b[i/64]|=uint64_t(1)<<(i%64);}
void setup(){
    vector<array<int,3>> reps;
    for(int x=1;x<P;x++)for(int y=1;y<P;y++)if(x*y%P==1)inv[x]=y;
    for(int t=0;t<3;t++)for(int a=0;a<(t<2?P:1);a++)for(int b=0;b<(t==0?P:1);b++)
        reps.push_back(t==0?array<int,3>{1,a,b}:t==1?array<int,3>{0,1,a}:array<int,3>{0,0,1});
    for(int i=0;i<183;i++){
        auto [x,y,z]=reps[i];
        for(int k=1;k<P;k++)dir[k*x%P][k*y%P][k*z%P]=i;
        for(int j=0;j<183;j++){
            auto [a,b,c]=reps[j];
            if((x*a+y*b+z*c)%P==0)put(pencils[j],i);
        }
    }
}
struct Shape{array<uint8_t,P> h{}; Bits within{};};
struct Row{
    int s,begin=0;
    vector<int> xs;
    vector<Shape> anchored;
};
void shapes(Row& r,Shape h,int i){
    if(i==(int)r.xs.size()){r.anchored.push_back(h);return;}
    for(int z=0;z<(i?P:1);z++){
        int counts[P]{};bool ok=true;
        Shape v=h;v.h[i]=z;
        for(int j=0;j<i;j++){
            int dx=mod(r.xs[i]-r.xs[j]),dy=mod(z-h.h[j]);
            int m=dy*inv[dx]%P;
            if(!(slope_mask&(1<<m))||++counts[m]>=4){ok=false;break;}
            put(v.within,dir[dx][dy][0]);
        }
        if(ok)shapes(r,v,i+1);
    }
}
vector<Row> rows;
Vec X{},S{},H{};
void prepare(){
    for(auto &r:rows)shapes(r,Shape{},0);
    stable_sort(rows.begin(),rows.end(),[](const Row& a,const Row& b){
        if((a.xs.size()>=5)!=(b.xs.size()>=5))return a.xs.size()>=5;
        if(a.xs.size()<5 && a.xs.size()!=b.xs.size())return a.xs.size()>b.xs.size();
        if(a.anchored.size()!=b.anchored.size())return a.anchored.size()<b.anchored.size();
        return a.xs.size()>b.xs.size();
    });
    int n=0;
    for(auto &r:rows){
        r.begin=n;
        for(int x:r.xs){if(n==N)abort();X[n]=x;S[n++]=r.s;}
    }
    site_count=n;
}
uint64_t tested=0,limit=0,complete=0;
uint64_t point_trials=0;
bool used[N]{};
int peak=0,initial=0;
bool acceptable(const Bits& mask){
    for(const auto& l:pencils)if(popcount(l[0]&mask[0])+popcount(l[1]&mask[1])+popcount(l[2]&mask[2])>9)
        return false;
    return true;
}
bool insert_sites(int count,Bits mask){
    peak=max(peak,count-initial);
    if(count==site_count){complete++;return true;}
    int best=-1,bestn=14;
    array<int,P> best_height{};
    array<Bits,P> best_mask{};
    for(int q=0;q<site_count;q++)if(!used[q]){
        array<int,P> values{};
        array<Bits,P> masks{};
        int valid=0;
        for(int h=0;h<P;h++){
            if(limit && point_trials>=limit)return false;
            point_trials++;
            Bits m=mask;
            int multiplicity[183]{};
            bool ok=true;
            for(int k=0;k<site_count;k++)if(used[k]){
                int dx=mod(X[q]-X[k]),dy=mod(h-H[k]),dz=mod(S[q]-S[k]);
                if(dz==0 && !(slope_mask&(1<<(dy*inv[dx]%P)))){ok=false;break;}
                int d=dir[dx][dy][dz];
                if(++multiplicity[d]>=4){ok=false;break;}
                put(m,d);
            }
            if(ok && acceptable(m)){
                values[valid]=h;masks[valid++]=m;
                if(valid>=bestn)break;
            }
        }
        if(!valid)return true;
        if(valid<bestn){best=q;bestn=valid;best_height=values;best_mask=masks;}
    }
    used[best]=true;
    for(int j=0;j<bestn;j++){
        H[best]=best_height[j];
        if(!insert_sites(count+1,best_mask[j])){used[best]=false;return false;}
        if(first_only && complete)break;
    }
    used[best]=false;
    return true;
}
bool visit(int i,Bits mask){
    if(i==(int)rows.size()){complete++;return true;}
    if(i==2){
        int n=rows[i].begin;initial=n;
        for(int k=0;k<n;k++)used[k]=true;
        bool done=insert_sites(n,mask);
        for(int k=0;k<n;k++)used[k]=false;
        return done;
    }
    auto &r=rows[i];
    for(const Shape& h:r.anchored){
        if(limit && tested>=limit)return false;
        tested++;
        Bits next=mask;
        for(int j=0;j<3;j++)next[j]|=h.within[j];
        for(int j=0;j<(int)r.xs.size();j++){
            int at=r.begin+j;H[at]=h.h[j];
            for(int k=0;k<r.begin;k++)
                put(next,dir[mod(X[k]-X[at])][mod(H[k]-H[at])][mod(S[k]-r.s)]);
        }
        bool ok=true;
        for(const auto &l:pencils)
            if(popcount(l[0]&next[0])+popcount(l[1]&next[1])+popcount(l[2]&next[2])>9){
                ok=false;break;
            }
        if(ok && !visit(i+1,next))return false;
        if(first_only && complete)break;
    }
    return true;
}
int main(int argc,char**argv){
    if(argc>1 && string(argv[1])=="--first")first_only=true;
    else if(argc>1)limit=strtoull(argv[1],nullptr,10);
    if(!(cin>>slope_mask))return 2;
    for(int s=0;s<P;s++){
        int n;cin>>n;Row r;r.s=s;
        for(int j=0;j<n;j++){int x;cin>>x;r.xs.push_back(x);}
        if(n)rows.push_back(r);
    }
    setup();prepare();bool done=true;
    if(all_of(rows.begin(),rows.end(),[](const Row& r){return !r.anchored.empty();}))
        done=visit(0,Bits{});
    cout<<(done?"finished":"partial")<<" "<<tested<<" "<<complete<<" "<<point_trials<<" "<<peak<<"\n";
}
