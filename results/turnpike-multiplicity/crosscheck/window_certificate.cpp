// Independent join on exact low moments and the lowest/highest few subset
// sums. Resolve key collisions by sorting full decks. Expected RAM <2 GiB.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Hist=array<int,18>;
using Res=array<int,11>;
using Key=array<int,8>;
int binom[33][11]{};
int n,s,p,q;
set<Res> admissible(const char* path,int m){
    ifstream f(path);assert(f);
    set<Res> out;
    for(string l;getline(f,l);){
        istringstream in(l);string tag;in>>tag;
        if(tag!="def"&&tag!="col")continue;
        Res c{};for(int i=0;i<m;i++)in>>c[i];
        if(*max_element(c.begin(),c.end())==n)continue;
        for(int a=1;a<m;a++)if(gcd(a,m)==1)for(int b=0;b<m;b++){
            Res h{};for(int r=0;r<m;r++)h[(a*r+b)%m]=c[r];
            out.insert(h);
        }
    }return out;
}
vector<Key> keys;
using Deck=array<int,171>;
map<Key,set<Deck>> ties;
set<Res> secondary;
long long filtered=0,comparisons=0;
bool second=false;
void process(const Hist& x){
    Res h{};
    for(int i=0;i<18;i++)h[i%q]+=x[i];
    if(!secondary.count(h))return;
    for(int i=0;i<11;i++)if(x[i]+(i+11<18?x[i+11]:0)==0)return;
    Key k{};int lo=s,hi=s;
    for(int i=0;i<18;i++){
        k[0]+=x[i]*i;k[1]+=x[i]*i*i;k[2]+=x[i]*i*i*i;
        int l=min(lo,x[i]),r=min(hi,x[17-i]);
        if(lo&&lo==l)k[5]=binom[x[i]][l];
        if(hi&&hi==r)k[6]=binom[x[17-i]][r];
        k[3]+=l*i;k[4]+=r*(17-i);lo-=l;hi-=r;
    }
    // At zero mean the degree-five scalar deck identity involves only
    // p5 and p2*p3. Its p5 pivot is nonzero for both tickets.
    long long fifth=0;
    for(int i=0;i<18;i++){long long v=n*i-k[0];fifth+=x[i]*v*v*v*v*v;}
    k[7]=fifth%1000003;
    if(!second){keys.push_back(k);filtered++;return;}
    auto it=ties.find(k);if(it==ties.end())return;
    array<Deck,11> e{};e[0][0]=1;
    for(int i=0;i<18;i++)for(int z=0;z<x[i];z++){
        for(int t=s;t>=1;t--)for(int h=i;h<=t*i;h++)e[t][h]+=e[t-1][h-i];
    }
    comparisons+=it->second.size();
    assert(it->second.insert(e[s]).second);
}
void distribute(Hist& x,int j){
    if(j==18){process(x);return;}
    int r=j%p;
    int total=x[r];
    for(int t=0;t<=total;t++){
        x[j]=t;x[r]=total-t;distribute(x,j+1);
    }
    x[r]=total;x[j]=0;
}
int main(int argc,char** argv){
    assert(argc==4);n=atoi(argv[1]);assert(n==27||n==32);
    s=n==27?6:10;p=n==27?11:7;q=n==27?7:9;
    for(int i=0;i<=n;i++){binom[i][0]=1;for(int j=1;j<=min(i,s);j++)binom[i][j]=binom[i-1][j]+binom[i-1][j-1];}
    auto primary=admissible(argv[2],p);
    secondary=admissible(argv[3],q);
    keys.reserve(n==27?28000000:700000);
    auto visit=[&](){for(auto c:primary){Hist h{};copy(c.begin(),c.begin()+p,h.begin());distribute(h,p);}};
    visit();
    sort(keys.begin(),keys.end());
    for(size_t i=1;i<keys.size();i++)if(keys[i]==keys[i-1])ties.try_emplace(keys[i]);
    keys.clear();keys.shrink_to_fit();
    second=true;visit();
    cout<<"window "<<n<<" filtered "<<filtered<<" repeated exact keys "<<ties.size()
        <<" distinct pairs in repeated buckets "<<comparisons<<endl;
}
