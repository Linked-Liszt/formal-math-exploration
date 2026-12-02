// C++17. Enumerate every bitmap and compare exact ordered-pair histograms.
// Produces the same columns as images.csv in a different order. Memory < 1 GiB.
#include <algorithm>
#include <iostream>
#include <map>
#include <array>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

void census(int h, int w, bool periodic) {
    int area=h*w, count=1<<area;
    int width=periodic?w:2*w-1, height=periodic?h:2*h-1;
    vector<vector<int>> lag(area, vector<int>(area));
    for(int a=0;a<area;a++) for(int b=0;b<area;b++) {
        int i=a/w-b/w, j=a%w-b%w;
        lag[a][b]=periodic?((i+h)%h)*w+(j+w)%w:(i+h-1)*width+j+w-1;
    }
    vector<int> bucket(count,-1), fibre;
    unordered_map<string,int> keys;
    for(int mask=0;mask<count;mask++) {
        if(bucket[mask]>=0) continue;
        vector<int> points;
        for(int p=0;p<area;p++) if(mask>>p&1) points.push_back(p);
        string hist(width*height,0);
        for(int a:points) for(int b:points) hist[lag[a][b]]++;
        auto entry=keys.emplace(hist,keys.size());
        int id=entry.first->second;
        if(entry.second) fibre.push_back(0);
        fibre[id]++;
        for(int sign:{1,-1}) for(int i=1-h;i<2*h;i++) for(int j=1-w;j<2*w;j++) {
            int partner=0;
            for(int p:points) {
                int x=i+sign*(p/w), y=j+sign*(p%w);
                if(periodic) {x=(x+2*h)%h; y=(y+2*w)%w;}
                if(x<0 || x>=h || y<0 || y>=w) {partner=-1; break;}
                partner |= 1<<(x*w+y);
            }
            if(partner>=0) bucket[partner]=id;
        }
    }
    map<array<int,4>,int> groups;
    for(int mask=0;mask<count;mask++) {
        int a=-1,b=-1,sides=0;
        bool planar=false;
        for(int p=0;p<area;p++) if(mask>>p&1) {
            int x=p/w,y=p%w;
            sides |= (x==0) | ((x==h-1)<<1) | ((y==0)<<2) | ((y==w-1)<<3);
            if(a<0) a=p;
            else if(b<0) b=p;
            else if((x-a/w)*(b%w-a%w)!=(y-a%w)*(b/w-a/w)) planar=true;
        }
        groups[{__builtin_popcount((unsigned)mask),sides==15,planar,fibre.at(bucket.at(mask))}]++;
    }
    for(auto [key,n]:groups) {
        cout<<h<<','<<w<<','<<(periodic?"periodic":"padded");
        for(int x:key) cout<<','<<x;
        cout<<','<<n<<'\n';
    }
}
int main() {
    for(int h=2;h<=4;h++) for(int w=h;w<=(h==2?10:h==3?7:5);w++)
        for(bool periodic:{false,true}) census(h,w,periodic);
}
