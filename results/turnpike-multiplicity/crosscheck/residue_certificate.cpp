// Verify the supplied survivor lists independently.  Compile -O3 -std=c++20.
// RAM dominated by exact canonical signatures (~0.8 GiB for (32,11)).
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
template<int M> struct Audit {
    static constexpr int P=1000003;
    using Row=array<int,M>;
    using Layers=array<Row,11>;
    using Key=array<int,M+1>;
    int n,s,K;
    vector<int> units,inv;
    int weights[7][11]{}, powers[M][7]{}, choose[33][11]{};
    // Each exact key carries one bit saying the input has a survivor certificate.
    vector<pair<Key,bool>> catalog;
    set<Row> allow;
    Audit(int count,const char* path):n(count),s(n==27?6:10),K(n==27?4:6),inv(P){
        ifstream in(path);assert(in);
        for(string line;getline(in,line);){
            istringstream row(line);string tag;row>>tag;
            if(tag=="def"||tag=="col"){
                Row c;for(int& x:c){row>>x;assert(row);}
                allow.insert(c);
            }
        }
        for(int u=1;u<M;u++)if(gcd(u,M)==1)units.push_back(u);
        for(int k=1;k<=K;k++)for(int j=1;j<=s;j++){
            int v=j%2?1:-1;for(int i=1;i<k;i++)v*=j;
            weights[k][j]=v;
        }
        for(int x=0;x<M;x++){
            powers[x][0]=1;
            for(int k=1;k<K;k++)powers[x][k]=powers[x][k-1]*x%M;
        }
        for(int i=0;i<=n;i++){
            choose[i][0]=1;
            for(int j=1;j<=min(s,i);j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
        }
        inv[1]=1;
        for(int x=2;x<P;x++)inv[x]=P-1LL*(P/x)*inv[P%x]%P;
        if(M==11)catalog.reserve(n==32?13400000:3170000);
    }
    // Factor by residue in one binomial block (including all subsets of its
    // repeated positions). Work downwards so all lower layers are still old.
    Layers deck(const Row& c){
        Layers a{};a[0][0]=1;
        int used=0;
        for(int r=0;r<M;r++)if(c[r]){
            for(int k=min(s,used+c[r]);k>0;k--){
                for(int t=max(1,k-used);t<=min(k,c[r]);t++){
                    int shift=r*t%M;
                    for(int h=0;h<M;h++)
                        a[k][(h+shift)%M]+=choose[c[r]][t]*a[k-t][h];
                }
            }
            used+=c[r];
        }
        return a;
    }
    bool injective(const Row& c,const Layers& a,int k){
        // Incrementally reduce each column against a basis indexed by
        // its first nonzero row. Only unresolved support classes provide columns.
        array<Row,M> basis{};
        for(int r=0;r<M;r++)if(c[r]>=k){
            Row v{};
            for(int h=0;h<M;h++){
                long long z=0;
                for(int j=1;j<=s;j++)z+=1LL*weights[k][j]*a[s-j][(h+M*(s+1)-j*r)%M];
                v[h]=(z%P+P)%P;
            }
            int h=0;
            for(;h<M;h++)if(v[h]){
                if(!basis[h][h]){
                    int scale=inv[v[h]];
                    for(int i=h;i<M;i++)basis[h][i]=1LL*v[i]*scale%P;
                    break;
                }
                int scale=v[h];
                for(int i=h;i<M;i++)
                    v[i]=(v[i]+1LL*(P-scale)*basis[h][i])%P;
            }
            if(h==M)return false;
        }
        return true;
    }
    void check(const Row& c){
        // Take the lexicographically greatest population in each unit orbit.
        for(int u:units){
            int i=1;while(i<M&&c[i*u%M]==c[i])i++;
            if(i<M&&c[i*u%M]>c[i])return;
        }
        auto a=deck(c);
        Key best{}; Row first{};bool initialized=false,tie=false;
        for(int u:units){
            Key sig{};Row transformed{};
            for(int i=0;i<M;i++){sig[i]=a[s][u*i%M];transformed[i]=c[u*i%M];}
            for(int k=1;k<K;k++){
                int z=0;
                for(int i=1;i<M;i++)z+=transformed[i]*powers[i][k];
                sig[M]=M*sig[M]+z%M;
            }
            if(!initialized||sig<best){best=sig;first=transformed;tie=false;initialized=true;}
            else if(sig==best&&first!=transformed)tie=true;
        }
        // Convert the canonical population directly to the submitted orientation.
        Row small=c;
        for(int u:units){
            Row w;for(int i=0;i<M;i++)w[i]=c[u*i%M];
            small=min(small,w);
        }
        bool exceptional=allow.count(small);
        if(!exceptional){
            assert(!tie);
            for(int k=1;k<=K;k++)assert(injective(c,a,k));
        }
        catalog.emplace_back(best,exceptional);
    }
    // Counts in residues 0 and 1 follow from size and centering.
    void visit(Row& c,int r,int rest,int moment){
        if(r<2){
            for(int i=(M-moment%M)%M;i<=rest;i+=M){
                c[1]=i;c[0]=rest-i;check(c);
            }
            return;
        }
        for(int i=0;i<=rest;i++){c[r]=i;visit(c,r-1,rest-i,moment+i*r);}
    }
    void run(){
        Row c{};visit(c,M-1,n,0);
        sort(catalog.begin(),catalog.end());
        for(size_t i=1;i<catalog.size();i++)if(catalog[i-1].first==catalog[i].first)
            assert(catalog[i-1].second&&catalog[i].second);
        int distinct_min=M,max_repeat=0;
        for(auto v:allow)if(*max_element(v.begin(),v.end())<n){
            distinct_min=min(distinct_min,M-int(count(v.begin(),v.end(),0)));
            max_repeat=max(max_repeat,*max_element(v.begin(),v.end()));
        }
        cout<<n<<" "<<M<<" checked "<<catalog.size()<<" certified superset "<<allow.size()
            <<" nonconstant min support "<<distinct_min<<" max count "<<max_repeat<<endl;
        if(M==11)assert(distinct_min==11);
        if(n==27&&M==11)assert(max_repeat==7);
        if(n==32&&M==7){
            set<vector<int>> rows;
            for(auto v:allow)if(*max_element(v.begin(),v.end())<n)
                rows.emplace(v.begin(),v.end());
            assert((rows==set<vector<int>>{{8,4,4,4,4,4,4},{2,5,5,5,5,5,5}}));
        }
    }
};
int main(int argc,char**argv){
    assert(argc==4);int n=atoi(argv[1]),m=atoi(argv[2]);assert(n==27||n==32);
    if(m==7)Audit<7>(n,argv[3]).run();
    else if(m==9)Audit<9>(n,argv[3]).run();
    else {assert(m==11);Audit<11>(n,argv[3]).run();}
}
