// Stream graph6 from genbg -qd1 n n (distinguished sides, possibly disconnected).
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <cstring>
int n,neighbors[7],owner[7];
bool augment(int r,int &seen){
    for(int cols=neighbors[r]&~seen;cols;cols&=cols-1){
        int c=std::countr_zero(unsigned(cols));
        if((seen>>c)&1)continue;
        seen|=1<<c;
        if(owner[c]<0||augment(owner[c],seen)){owner[c]=r;return true;}
    }
    return false;
}
bool supported(){
    std::fill(owner,owner+n,-1);
    for(int r=0;r<n;r++){int seen=0;if(!augment(r,seen))return false;}
    int reach[7]={};
    for(int r=0;r<n;r++)for(int c=0;c<n;c++)if(neighbors[r]>>c&1)reach[r]|=1<<owner[c];
    for(int i=0;i<n;i++)for(int r=0;r<n;r++)if(reach[r]>>i&1)reach[r]|=reach[i];
    for(int r=0;r<n;r++)for(int j=r+1;j<n;j++)
        if(((reach[r]>>j)^(reach[j]>>r))&1)return false;
    return true;
}
int main(int argc,char**argv){
    n=atoi(argv[1]);char s[40];int all=0,yes=0;
    while(fgets(s,sizeof(s),stdin)){
        if(s[0]!=63+2*n)return 2;
        std::fill(neighbors,neighbors+n,0);
        for(int c=0;c<n;c++)for(int r=0;r<n;r++){
            int bit=(n+c)*(n+c-1)/2+r;
            neighbors[r]|=(((s[1+bit/6]-63)>>(5-bit%6))&1)<<c;
        }
        all++;yes+=supported();
    }
    printf("%d %d %d\n",n,all,yes);
}
