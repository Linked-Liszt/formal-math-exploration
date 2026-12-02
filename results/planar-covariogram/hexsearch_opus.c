/* Exhaustive search over pairs of lattice triangles (T1,T2) with no parallel edges:
   A = (T1+T2) cap Z^2, B = (T2-T1) cap Z^2, |A| <= N. Reports pairs with equal covariograms.
   T1 in normal form conv{0,(a,0),(b,c)}, a>=1, c>=1, 0<=b<c; T2 any triangle (edge vectors f1,f2,f3 ccw),
   area(T1) <= area(T2).  Memory: a few MB.  Exact integer arithmetic throughout. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static int N;
static ll gcdl(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
static ll det(ll ax, ll ay, ll bx, ll by){ return ax*by - ay*bx; }
/* support function of triangle with vertices v[3] */
static ll hsup(ll nx, ll ny, ll v[3][2]){ ll m = nx*v[0][0]+ny*v[0][1]; for(int i=1;i<3;i++){ ll t=nx*v[i][0]+ny*v[i][1]; if(t>m)m=t;} return m; }
static ll hinf(ll nx, ll ny, ll v[3][2]){ ll m = nx*v[0][0]+ny*v[0][1]; for(int i=1;i<3;i++){ ll t=nx*v[i][0]+ny*v[i][1]; if(t<m)m=t;} return m; }
static int cmpll(const void*a,const void*b){ ll x=*(const ll*)a, y=*(const ll*)b; return (x>y)-(x<y); }
static ll *bufA, *bufB, *difA, *difB; static int cap;
/* fill polygon given 6 normals n and bounds h: points p with <n_k,p> <= h_k */
static int fillpoly(ll n[6][2], ll h[6], ll xlo, ll xhi, ll ylo, ll yhi, ll *out){
  int cnt=0;
  for(ll y=ylo;y<=yhi;y++) for(ll x=xlo;x<=xhi;x++){
    int ok=1; for(int k=0;k<6;k++) if(n[k][0]*x+n[k][1]*y>h[k]){ok=0;break;}
    if(ok){ if(cnt>=cap) return -1; out[2*cnt]=x; out[2*cnt+1]=y; cnt++; }
  }
  return cnt;
}
static int diffs(ll *pts, int n, ll *out){
  int k=0; for(int i=0;i<n;i++) for(int j=0;j<n;j++){ ll dx=pts[2*i]-pts[2*j], dy=pts[2*i+1]-pts[2*j+1]; out[k++]=(dx+4096)*8192+(dy+4096);} 
  qsort(out,k,sizeof(ll),cmpll); return k;
}
int main(int argc, char**argv){
  N = atoi(argv[1]);
  cap = N+16; bufA = malloc(sizeof(ll)*2*cap); bufB = malloc(sizeof(ll)*2*cap);
  difA = malloc(sizeof(ll)*cap*cap); difB = malloc(sizeof(ll)*cap*cap);
  ll ncand=0, narea=0, nhit=0, nmom=0;
  for(ll a=1; a<=N; a++) for(ll c=1; a*c<=N/2; c++) for(ll b=0;b<c;b++){
    /* T1 vertices 0,(a,0),(b,c); ccw edges e0=(a,0), e1=(b-a,c), e2=(-b,-c) */
    ll e[3][2]={{a,0},{b-a,c},{-b,-c}};
    ll v1[3][2]={{0,0},{a,0},{b,c}};
    ll area1x2 = a*c; /* twice area */
    ll bnd1 = gcdl(e[0][0],e[0][1])+gcdl(e[1][0],e[1][1])+gcdl(e[2][0],e[2][1]);
    /* |A| >= 4*area1 + ... ; quick bound: area(T1+T2) >= 4 area(T1) when area1<=area2 */
    if(2*area1x2 + bnd1/2 + 1 > N) continue;
    /* region: |det(e_i,f)| < N for all i. f_y in (-N/a, N/a); c f_x in (b f_y - N, b f_y + N) */
    ll ymax = (N-1)/a;
    for(ll f1y=-ymax; f1y<=ymax; f1y++){
      ll lo = (b*f1y - (N-1)); ll hi = (b*f1y + (N-1));
      /* f1x with c*f1x in [lo,hi] */
      ll xlo = (lo>=0)? (lo+c-1)/c : -((-lo)/c); ll xhi = (hi>=0)? hi/c : -((-hi+c-1)/c);
      for(ll f1x=xlo; f1x<=xhi; f1x++){
        if(f1x==0 && f1y==0) continue;
        int okr=1; for(int i=0;i<3;i++){ ll d=det(e[i][0],e[i][1],f1x,f1y); if(d<=-N||d>=N||d==0){okr=0;break;} }
        if(!okr) continue;
        for(ll f2y=-ymax; f2y<=ymax; f2y++){
          ll lo2=(b*f2y-(N-1)), hi2=(b*f2y+(N-1));
          ll x2lo = (lo2>=0)? (lo2+c-1)/c : -((-lo2)/c); ll x2hi = (hi2>=0)? hi2/c : -((-hi2+c-1)/c);
          for(ll f2x=x2lo; f2x<=x2hi; f2x++){
            ll d12 = det(f1x,f1y,f2x,f2y);
            if(d12<=0 || d12>=2*N) continue;
            if(d12 < area1x2) continue; /* area(T1)<=area(T2) */
            ll f3x=-f1x-f2x, f3y=-f1y-f2y;
            /* canonical rotation: (f1,f2,f3) cyclic; take f1 lexicographically smallest */
            if( (f2x<f1x)||(f2x==f1x&&f2y<f1y) ) continue;
            if( (f3x<f1x)||(f3x==f1x&&f3y<f1y) ) continue;
            int ok=1; ll f[3][2]={{f1x,f1y},{f2x,f2y},{f3x,f3y}};
            for(int i=0;i<3&&ok;i++) for(int j=0;j<3;j++){ ll d=det(e[i][0],e[i][1],f[j][0],f[j][1]); if(d==0||d<=-N||d>=N){ok=0;break;} }
            if(!ok) continue;
            ncand++;
            ll v2[3][2]={{0,0},{f1x,f1y},{f1x+f2x,f1y+f2y}};
            /* 2*MV(T1,T2) = sum_i h_T2(e_i^perp), e^perp=(e_y,-e_x) */
            ll mvp=0, mvm=0;
            for(int i=0;i<3;i++){ ll nx=e[i][1], ny=-e[i][0]; mvp += hsup(nx,ny,v2); mvm += hsup(-nx,-ny,v2); }
            if(mvp!=mvm) continue;
            narea++;
            ll bnd2 = gcdl(f1x,f1y)+gcdl(f2x,f2y)+gcdl(f3x,f3y);
            /* 2*area(T1+T2) = area1x2 + d12 + 2*mvp */
            ll twoarea = area1x2 + d12 + 2*mvp;
            ll npts = (twoarea + bnd1 + bnd2)/2 + 1;
            if(npts > N) continue;
            /* normals and bounds */
            ll nA[6][2], hA[6], nB[6][2], hB[6];
            for(int i=0;i<3;i++){ ll nx=e[i][1], ny=-e[i][0];
              nA[i][0]=nx; nA[i][1]=ny; hA[i]=hsup(nx,ny,v1)+hsup(nx,ny,v2);
              nB[i][0]=-nx; nB[i][1]=-ny; hB[i]= -hinf(-nx,-ny,v1) + hsup(-nx,-ny,v2); }
            for(int j=0;j<3;j++){ ll nx=f[j][1], ny=-f[j][0];
              nA[3+j][0]=nx; nA[3+j][1]=ny; hA[3+j]=hsup(nx,ny,v1)+hsup(nx,ny,v2);
              nB[3+j][0]=nx; nB[3+j][1]=ny; hB[3+j]= -hinf(nx,ny,v1) + hsup(nx,ny,v2); }
            /* bounding boxes from vertex sums */
            ll axlo=1LL<<60,axhi=-(1LL<<60),aylo=1LL<<60,ayhi=-(1LL<<60), bxlo=1LL<<60,bxhi=-(1LL<<60),bylo=1LL<<60,byhi=-(1LL<<60);
            for(int i=0;i<3;i++)for(int j=0;j<3;j++){ ll x=v1[i][0]+v2[j][0], y=v1[i][1]+v2[j][1];
              if(x<axlo)axlo=x; if(x>axhi)axhi=x; if(y<aylo)aylo=y; if(y>ayhi)ayhi=y;
              x=-v1[i][0]+v2[j][0]; y=-v1[i][1]+v2[j][1];
              if(x<bxlo)bxlo=x; if(x>bxhi)bxhi=x; if(y<bylo)bylo=y; if(y>byhi)byhi=y; }
            int na=fillpoly(nA,hA,axlo,axhi,aylo,ayhi,bufA); int nb=fillpoly(nB,hB,bxlo,bxhi,bylo,byhi,bufB);
            if(na<0||nb<0||na!=npts||nb!=npts){ fprintf(stderr,"count mismatch %lld %d %d\n",npts,na,nb); continue; }
            { ll sx=0,sy=0,sxx=0,sxy=0,syy=0,tx=0,ty=0,txx=0,txy=0,tyy=0;
              for(int i=0;i<na;i++){ ll x=bufA[2*i],y=bufA[2*i+1]; sx+=x;sy+=y;sxx+=x*x;sxy+=x*y;syy+=y*y; }
              for(int i=0;i<nb;i++){ ll x=bufB[2*i],y=bufB[2*i+1]; tx+=x;ty+=y;txx+=x*x;txy+=x*y;tyy+=y*y; }
              ll n_=na;
              if(n_*sxx-sx*sx != n_*txx-tx*tx || n_*sxy-sx*sy != n_*txy-tx*ty || n_*syy-sy*sy != n_*tyy-ty*ty) continue; }
            nmom++;
            int ka=diffs(bufA,na,difA), kb=diffs(bufB,nb,difB);
            if(memcmp(difA,difB,sizeof(ll)*ka)==0){ nhit++; printf("HIT n=%lld T1=%lld,%lld,%lld f1=%lld,%lld f2=%lld,%lld\n",npts,a,b,c,f1x,f1y,f2x,f2y); fflush(stdout);} 
          }
        }
      }
    }
  }
  fprintf(stderr,"N=%d candidates=%lld area_equal=%lld moment_equal=%lld hits=%lld\n",N,ncand,narea,nmom,nhit);
  printf("DONE N=%d candidates=%lld area_equal=%lld moment_equal=%lld hits=%lld\n",N,ncand,narea,nmom,nhit);
  return 0;
}
