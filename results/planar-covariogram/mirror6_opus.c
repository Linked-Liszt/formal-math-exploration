/* Exhaustive search: six-row lattice-convex sets A (rows j=0..5 all nonempty) with g_A = g_{phi(A)},
   phi(i,j) = (c0 + s*j - i, j), axis through the centres of rows 0 and 5 (d_0 = d_5 = 0).
   Row j: length n_j in [1,R], doubled displacement d_j, |d_j| <= n_j (convexity), parity fixed.
   Shear normalisation s in {0,1}.  Filters (necessary): lag-4 sine multiset identity (exact),
   lag-3 identity via meet-in-the-middle on evaluations mod p at 3 random points, then exact checks:
   lattice-convexity, full covariogram of A vs phi(A).  Prints every mirror-homometric A found with
   phi(A) not a translate of A (nontrivial or point-reflection; Python post-check sorts them out). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef unsigned long long ull;
static const ull P = 2305843009213693951ULL; /* 2^61-1 */
static ull mulm(ull a, ull b){ __uint128_t r=(__uint128_t)a*b; ull lo=(ull)(r&P), hi=(ull)(r>>61); ull s=lo+hi; if(s>=P)s-=P; return s; }
static ull addm(ull a, ull b){ ull s=a+b; if(s>=P)s-=P; return s; }
static ull subm(ull a, ull b){ return a>=b? a-b : a+P-b; }
static ull powm(ull a, ll e){ ull r=1; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
#define NZ 3
static ull zpow[NZ][512], zinv[NZ][512]; /* z^k, z^-k for k<512 */
static int R;
static ull sdf(int t, int k){ /* (z^k - z^-k), k may be negative */ if(k>=0) return subm(zpow[t][k], zinv[t][k]); return subm(zinv[t][-k], zpow[t][-k]); }
static ull trip(int t, int a, int b, int c){ return mulm(mulm(sdf(t,a),sdf(t,b)),sdf(t,c)); }
static int cmpll(const void*a,const void*b){ ll x=*(const ll*)a,y=*(const ll*)b; return (x>y)-(x<y); }
static ll cross(ll ox,ll oy,ll ax,ll ay,ll bx,ll by){ return (ax-ox)*(by-oy)-(ay-oy)*(bx-ox); }
static int lconvex(int *l, int *n){ /* rows j=0..5: [l_j, l_j+n_j-1]; check conv cap Z^2 == A */
  ll pts[24][2]; int np=0; for(int j=0;j<6;j++){ pts[np][0]=l[j]; pts[np][1]=j; np++; if(n[j]>1){ pts[np][0]=l[j]+n[j]-1; pts[np][1]=j; np++; } }
  /* for each row j and each candidate x just outside the row, test membership in hull: point in hull iff
     it is a convex combination; use: x in hull row-slice [L_j,R_j] computed from pairs of extreme points */
  for(int j=0;j<6;j++){
    /* real slice at height j: max over pairs (p,q) with p_y<=j<=q_y of interpolated x (right), min (left) */
    double Lmin=1e18, Rmax=-1e18;
    for(int a=0;a<np;a++) for(int b=0;b<np;b++){
      ll ya=pts[a][1], yb=pts[b][1]; if(!(ya<=j && j<=yb)) continue;
      double x; if(ya==yb) x=pts[a][0]; else x=pts[a][0]+(double)(pts[b][0]-pts[a][0])*(j-ya)/(double)(yb-ya);
      if(x<Lmin)Lmin=x; if(x>Rmax)Rmax=x; }
    /* exact test of the two neighbours l_j-1 and r_j+1 using integer arithmetic */
    for(int side=0;side<2;side++){
      ll X = side? (ll)l[j]+n[j] : (ll)l[j]-1;
      if((double)X < Lmin-1e-9 || (double)X > Rmax+1e-9) continue; /* clearly outside */
      /* exact: X in hull iff exists pair (a,b) with ya<=j<=yb and X between... use segment test:
         X,j lies in conv iff for some a,b with ya<=j<=yb: (X - xa)(yb-ya) and (xb - xa)(j-ya) relation;
         easier: X is in slice iff exists pairs giving left<=X and right>=X, slice = [Lmin,Rmax] exactly. */
      ll num, den; int inside=0, leftok=0, rightok=0;
      for(int a=0;a<np && !inside;a++) for(int b=0;b<np;b++){
        ll ya=pts[a][1], yb=pts[b][1]; if(!(ya<=j && j<=yb)) continue;
        /* x = xa + (xb-xa)(j-ya)/(yb-ya); compare with X exactly */
        if(ya==yb){ num=pts[a][0]; den=1; } else { num=pts[a][0]*(yb-ya)+(pts[b][0]-pts[a][0])*(j-ya); den=yb-ya; }
        if(num <= X*den) leftok=1; if(num >= X*den) rightok=1;
        if(leftok&&rightok){inside=1;break;}
      }
      if(inside) return 0;
    }
  }
  return 1;
}
static ll buf[2][4096]; static ll dif[2][4096*4096/8];
int main(int argc,char**argv){
  R=atoi(argv[1]);
  ull zs[NZ]={1234567891ULL, 987654321987ULL, 555555555123ULL};
  for(int t=0;t<NZ;t++){ ull zi=powm(zs[t],(ll)(P-2)); zpow[t][0]=zinv[t][0]=1; for(int k=1;k<512;k++){ zpow[t][k]=mulm(zpow[t][k-1],zs[t]); zinv[t][k]=mulm(zinv[t][k-1],zi);} }
  ll nouter=0, nlag3=0, nconv=0, nhit=0;
  int n[6], d[6], l[6];
  /* inner tables for lag-3 meet in the middle: keyed per outer (n0,n5) */
  typedef struct { ull k[NZ]; int dd, nn; } ent;
  ent *ta = malloc(sizeof(ent)*(R+1)*(2*R+3)), *tc = malloc(sizeof(ent)*(R+1)*(2*R+3));
  for(int s=0;s<2;s++)
  for(n[0]=1;n[0]<=R;n[0]++) for(n[5]=1;n[5]<=R;n[5]++){
    /* parity: d_j == n_j - n_0 - s*j (mod 2); need d_5=0: n_5 - n_0 - 5s even */
    if(((n[5]-n[0]-5*s)%2+2)%2) continue;
    for(n[1]=1;n[1]<=R;n[1]++) for(d[1]=-n[1];d[1]<=n[1];d[1]++){
      if((((d[1]-(n[1]-n[0]-s))%2)+2)%2) continue;
      /* lag 4: sin(d4) sin(n0) sin(n4) = sin(d1) sin(n1) sin(n5): multiset {|d4|,n0,n4} = {|d1|,n1,n5}, sign(d4)=sign(d1) */
      int ms[3]={abs(d[1]),n[1],n[5]};
      for(int pick=0;pick<3;pick++){ /* element of ms equal to n0 */
        if(ms[pick]!=n[0]) continue;
        int o1=ms[(pick+1)%3], o2=ms[(pick+2)%3];
        for(int sw=0;sw<2;sw++){
          int ad4 = sw? o2:o1, nn4 = sw? o1:o2;
          if(nn4<1||nn4>R) continue;
          if(d[1]==0){ if(ad4!=0) continue; }
          else if(ad4==0) continue;
          n[4]=nn4; d[4]= (d[1]>0)? ad4 : -ad4;
          if(abs(d[4])>n[4]) continue;
          if((((d[4]-(n[4]-n[0]-4*s))%2)+2)%2) continue;
          nouter++;
          /* lag 3: sin(d3)sin(n0)sin(n3) + sin(d4-d1)sin(n1)sin(n4) - sin(d2)sin(n2)sin(n5) = 0 */
          int na=0, nc=0;
          for(int nn=1;nn<=R;nn++) for(int dd=-nn;dd<=nn;dd++){
            if((((dd-(nn-n[0]-3*s))%2)+2)%2==0){ ent e; e.dd=dd; e.nn=nn; for(int t=0;t<NZ;t++) e.k[t]=addm(trip(t,dd,n[0],nn), trip(t,d[4]-d[1],n[1],n[4])); ta[na++]=e; }
            if((((dd-(nn-n[0]-2*s))%2)+2)%2==0){ ent e; e.dd=dd; e.nn=nn; for(int t=0;t<NZ;t++) e.k[t]=trip(t,dd,nn,n[5]); tc[nc++]=e; }
          }
          for(int i=0;i<na;i++) for(int k=0;k<nc;k++){
            if(ta[i].k[0]!=tc[k].k[0]||ta[i].k[1]!=tc[k].k[1]||ta[i].k[2]!=tc[k].k[2]) continue;
            nlag3++;
            n[3]=ta[i].nn; d[3]=ta[i].dd; n[2]=tc[k].nn; d[2]=tc[k].dd; d[0]=0; d[5]=0;
            /* rows: c_j = n0-1+s*j, l_j = (c_j + d_j - n_j + 1)/2 */
            for(int j=0;j<6;j++){ int cj=n[0]-1+s*j; l[j]=(cj+d[j]-n[j]+1)/2; }
            if(!lconvex(l,n)) continue;
            nconv++;
            /* exact covariogram A vs phi(A) */
            int cnt[2]={0,0};
            for(int j=0;j<6;j++){ int cj=n[0]-1+s*j; for(int x=l[j];x<l[j]+n[j];x++){ buf[0][2*cnt[0]]=x; buf[0][2*cnt[0]+1]=j; cnt[0]++; buf[1][2*cnt[1]]=cj-x; buf[1][2*cnt[1]+1]=j; cnt[1]++; } }
            int N=cnt[0];
            for(int w=0;w<2;w++){ int q=0; for(int a=0;a<N;a++) for(int b=0;b<N;b++){ ll dx=buf[w][2*a]-buf[w][2*b], dy=buf[w][2*a+1]-buf[w][2*b+1]; dif[w][q++]=(dx+2048)*4096+(dy+2048);} qsort(dif[w],q,sizeof(ll),cmpll); }
            if(memcmp(dif[0],dif[1],sizeof(ll)*N*N)!=0) continue;
            /* skip if phi(A) is a translate of A, i.e. all d_j = 0 */
            int alld0=1; for(int j=0;j<6;j++) if(d[j]) alld0=0;
            if(alld0) continue;
            nhit++;
            printf("HIT N=%d s=%d n=%d,%d,%d,%d,%d,%d d=%d,%d,%d,%d,%d,%d\n",N,s,n[0],n[1],n[2],n[3],n[4],n[5],d[0],d[1],d[2],d[3],d[4],d[5]); fflush(stdout);
          }
        }
      }
    }
  }
  printf("DONE R=%d outer=%lld lag3=%lld convex=%lld hits=%lld\n",R,nouter,nlag3,nconv,nhit);
  return 0;
}
