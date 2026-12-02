// Search exact positive endpoint D; smaller cardinalities supply interval bounds.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=uint64_t;
int n,D,x[32],lowerBound[32],bestR;
long long nodes;
struct Planes { U ones=0,twos=0,fours=0;
    bool add(U bits) {
        if(bits & ones & fours) return false;
        U carry=ones&bits;
        fours ^= twos&carry;
        twos ^= carry;
        ones ^= bits;
        return true;
    }
};
int loss(int gap,int r) {
    int weight=0;
    for(int j=1;j<=r;j++)
        weight+=max(0,min(gap,n-1-j)-max(0,gap-j+1)+1);
    return r*(r+1)/2-weight;
}
int penalty[32], threshold;
int extra(int rankGap,int distance) {
    return rankGap<=bestR ? max(0,distance-threshold) : max(0,threshold-distance);
}
// Selected indices are [0,l] and [h,n-1]. slack pays for extra end gaps.
bool search(int l,int h,U mask,U reverse,Planes counts,int slack) {
    nodes++;
    if(l+1==h) return true;
    bool fromLeft=l<=n-1-h;
    int i=fromLeft?l+1:h-1;
    int lo=x[l]+1,hi=x[h]-1;
    for(int t=0;t<=l;t++) lo=max(lo,x[t]+lowerBound[i-t+1]);
    for(int t=h;t<n;t++) hi=min(hi,x[t]-lowerBound[t-i+1]);
    for(int step=0;step<=hi-lo;step++) {
        int v=fromLeft?lo+step:hi-step;
        int price=fromLeft?penalty[l]*(v-x[l]-1):penalty[i]*(x[h]-v-1);
        if(price>slack) continue;
        Planes next=counts;
        if(!next.add(mask>>v) || !next.add(reverse>>(63-v))) continue;
        for(int t=0;t<=l;t++) price+=extra(i-t,v-x[t]);
        for(int t=h;t<n;t++) price+=extra(t-i,x[t]-v);
        if(price>slack) continue;
        x[i]=v;
        if(search(fromLeft?i:l,fromLeft?h:i,mask|(U(1)<<v),
                  reverse|(U(1)<<(63-v)),next,slack-price)) return true;
    }
    return false;
}
int main(int argc,char**argv) {
    if(argc<3) return 2;
    n=atoi(argv[1]); D=atoi(argv[2]);
    if(n<2||n>20||D<1||D>63||argc!=n+2) return 2;
    for(int i=1;i<n;i++) lowerBound[i]=atoi(argv[i+2]);
    x[n-1]=D;
    int slack=1000000;
    for(int r=1;r<n;r++) {
        int num=r*n-r*(r+1)/2, minsum=0;
        for(int j=0;j<num;j++) minsum+=1+j/5;
        int room=r*(r+1)/2*D-minsum;
        for(int g=0;g<n-1;g++) room-=loss(g,r);
        if(room<slack) {slack=room; bestR=r;}
    }
    for(int g=0;g<n-1;g++) penalty[g]=loss(g,bestR);
    threshold=(bestR*n-bestR*(bestR+1)/2+4)/5;
    slack-=extra(n-1,D);
    Planes start; start.add(U(1)<<D);
    bool found=slack>=0 && search(0,n-1,1|(U(1)<<D),(U(1)<<63)|(U(1)<<(63-D)),start,slack);
    printf("%d %lld %d %d",int(found),nodes,bestR,slack);
    if(found) for(int i=0;i<n;i++) printf(" %d",x[i]);
    puts("");
}
