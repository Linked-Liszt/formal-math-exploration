// Distinct binary k-decks. Classify by weight and 01, then by exact shuffle coordinates.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using U=uint64_t;using Half=array<uint16_t,128>;
struct Bucket{int ones,inv;vector<int> words;};
struct Entry{U key;unsigned x;};
struct Split{int a,b;};
vector<int> extra[7];vector<Split> cuts[128];
vector<Half> build(int n){
    vector<Half> out(1);out[0][1]=1;
    for(int i=0;i<n;++i){
        vector<Half> t(2*out.size());
        for(size_t x=0;x<out.size();++x)for(int b=0;b<2;++b){
            auto &row=t[2*x+b];row=out[x];
            for(int j=1;j<64;++j)row[2*j+b]+=out[x][j];
        }
        out.swap(t);
    }
    return out;
}
vector<Bucket> buckets(const vector<Half>&v,int n){
    vector<Bucket> out;
    for(int w=0;w<=n;++w)for(int a=0;a<=w*(n-w);++a){
        Bucket b{w,a,{}};
        for(size_t x=0;x<v.size();++x)if(v[x][3]==w&&v[x][5]==a)b.words.push_back(x);
        if(!b.words.empty())out.push_back(move(b));
    }
    return out;
}
int coefficient(int t,const Half&a,const Half&b){
    int c=a[t]+b[t];for(auto p:cuts[t])c+=a[p.a]*b[p.b];return c;
}
struct Refine{
    const vector<Half>&a;const vector<Half>&b;int right,maxK;array<U,7> count{};
    void split(vector<Entry>&words,size_t lo,size_t hi,int k,int first){
        if(hi==lo+1){for(int j=k;j<=maxK;++j)++count[j];return;}
        // Up to three counts fit losslessly: C(30,6)<2^20.
        int stop=min(first+3,(int)extra[k].size());
        for(size_t i=lo;i<hi;++i){
            unsigned x=words[i].x;
            const auto &u=a[x>>right],&v=b[x% (1<<right)];
            U key=0;for(int j=first;j<stop;++j)key=(key<<20)|coefficient(extra[k][j],u,v);
            words[i].key=key;
        }
        sort(words.begin()+lo,words.begin()+hi,[](auto &p,auto &q){return p.key<q.key;});
        for(size_t i=lo;i<hi;){
            size_t end=i+1;while(end<hi&&words[i].key==words[end].key)++end;
            if(stop<(int)extra[k].size())split(words,i,end,k,stop);
            else{++count[k];if(k<maxK)split(words,i,end,k+1,0);}
            i=end;
        }
    }
};
int main(int argc,char**argv){
    ifstream data(argv[1]);string line;
    while(getline(data,line)){istringstream in(line);int k,x;in>>k;while(in>>x)extra[k].push_back((1<<k)+x);}
    for(int k=3;k<=6;++k){
        assert((extra[k].size()==array<int,4>{2,3,6,9}.at(k-3)));
        for(int t:extra[k])for(int j=1;j<k;++j)cuts[t].push_back({t>>j,(1<<j)+(t% (1<<j))});
    }
    int n=stoi(argv[2]),r=n/2,m=n-r,K=min(n,6);auto a=build(m),b=build(r);
    auto A=buckets(a,m),B=buckets(b,r);
    vector<pair<int,int>> tasks;
    for(int w=0;2*w<=n;++w)for(int v=0;v<=w*(n-w);++v)
        if(2*w!=n||2*v<=w*(n-w))tasks.emplace_back(w,v);
    U total[7]={},visited=0;
    #pragma omp parallel for num_threads(3) schedule(dynamic) reduction(+:total[:7],visited)
    for(size_t ti=0;ti<tasks.size();++ti){
        auto [w,v]=tasks[ti];vector<Entry> words;
        for(auto &l:A)for(const auto &h:B){
            if(l.ones+h.ones!=w||l.inv+h.inv+(m-l.ones)*h.ones!=v)continue;
            for(int x:l.words)for(int y:h.words)words.push_back({0,unsigned((x<<r)+y)});
        }
        int factor=2*w==n&&2*v==w*(n-w)?1:2;
        visited+=words.size()*factor;
        Refine calc{a,b,r,K};
        if(!words.empty())calc.split(words,0,words.size(),3,0);
        for(int k=3;k<=K;++k)total[k]+=factor*calc.count[k];
    }
    assert(visited==1ULL<<n);
    cout<<n;for(int k=3;k<=K;++k)cout<<" "<<total[k];cout<<endl;
}
