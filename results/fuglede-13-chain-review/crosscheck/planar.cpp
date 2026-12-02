// Exhaust all graphs of size n having a missing direction and at most k
// directions overall. The AGL(1,13) actions affect only the abscissa list.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
constexpr int p=13;
struct Search {
    vector<int> x;
    int maxSlopes,lineBound;
    int height[13]{}, slope[13][13][13]{};
    uint64_t nodes=0;
    Search(vector<int> xs,int k,int h):x(xs),maxSlopes(k),lineBound(h){
        for(int i=1;i<int(x.size());i++) for(int j=0;j<i;j++)
            for(int s=0;s<p;s++) slope[i][j][(s*(x[i]-x[j]))%p]=s;
    }
    void visit(int i,unsigned mask,bool scaled){
        ++nodes;
        if(i==int(x.size())){assert(!scaled);return;}
        for(int y=0;y<(scaled?p:2);y++){
            int count[p]{};
            unsigned next=mask;
            bool ok=true;
            for(int j=0;j<i;j++){
                int s=slope[i][j][(y-height[j]+p)%p];
                if(++count[s]>=lineBound){ok=false;break;}
                next|=1u<<s;
            }
            if(ok && popcount(next)<=maxSlopes){
                height[i]=y;
                visit(i+1,next,scaled||y!=0);
            }
        }
    }
};
int main(){
    const vector<array<int,3>> cases={{5,8,5},{7,8,3},{8,10,3},{5,7,3},
        {4,6,6},{9,11,4},{9,11,5},{9,10,3},{10,12,3},{7,9,4}};
    for(auto [k,n,h]:cases){
        set<int> seen;
        int charts=0;
        uint64_t total=0;
        for(int m=0;m<(1<<p);m++){
            if(popcount(unsigned(m))!=n || seen.contains(m))continue;
            vector<int> xs;
            for(int i=0;i<p;i++)if((m>>i)&1)xs.push_back(i);
            for(int a=1;a<p;a++)for(int b=0;b<p;b++){
                int image=0;
                for(int t:xs)image|=1<<((a*t+b)%p);
                seen.insert(image);
            }
            Search search(xs,k,h);
            search.visit(2,1,false);
            total+=search.nodes;
            charts++;
        }
        cout<<k<<" "<<n<<" "<<h<<" "<<charts<<" "<<total<<endl;
    }
}
