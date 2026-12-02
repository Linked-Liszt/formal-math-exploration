// cert_f1.c -- run F1, results/five-floodlights.  Exactly verified subdivision of the normalised space of
// convex pentagons (PROOF-f1.md, sections 5 and 6).
//
// Every box that ends as a leaf carries a label and a certificate, and the inequalities that make the
// certificate valid for ALL points of the box are checked in exact 128-bit integer arithmetic (function bil,
// Lemma 5.1).  Floating point is used only to guess certificates (functions score, caps_score, local_search,
// wide_search); a guess is accepted only if check_cert passes.
//
// Build:  gcc -O2 -fopenmp -o cert_f1 cert_f1.c -lm
// Run  :  lean/capped.sh -m 6G ./cert_f1 7265 10000 3249 10000 90 12 tree.bin
//         (tan(pi/5) > 7265/10000, tan(pi/10) > 3249/10000, depth limit 90, 12 threads; about 4 minutes,
//          under 1 GB of memory).  The tree file is checked independently by verify_f1.py.
// The output does not depend on the number of threads.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
typedef __int128 i128; typedef long long i64;
#define U 16384      /* base units per unit length */
#define SD 64        /* slider denominator */
static i64 Tn=7265, Td=10000, Hn=3249, Hd=10000;
static int MAXDEPTH=200;

typedef struct { int lo[6], hi[6]; } Box;                /* x2,y2,x3,y3,x4,y4, base units */
typedef struct { i64 cx[5], cy[5], rx[5], ry[5]; } Ctx;  /* doubled units: 2*centre, 2*halfwidth */

static void mkctx(const Box*b, Ctx*c){
  c->cx[0]=0; c->cy[0]=0; c->rx[0]=c->ry[0]=0; c->cx[1]=2*U; c->cy[1]=0; c->rx[1]=c->ry[1]=0;
  for(int m=2;m<5;m++){ int k=2*(m-2);
    c->cx[m]=(i64)b->lo[k]+b->hi[k];     c->rx[m]=(i64)b->hi[k]-b->lo[k];
    c->cy[m]=(i64)b->lo[k+1]+b->hi[k+1]; c->ry[m]=(i64)b->hi[k+1]-b->lo[k+1]; }
}
static inline i128 ab(i128 x){ return x<0?-x:x; }

/* Exact bounds over the box of F(u,w) = al*dot(u,w) + be*cross(u,w),
   u = sum_m cu[m] V_m + (kux,kuy),  w = sum_m cw[m] V_m + (kwx,kwy)   (V_m in doubled units). */
static void bil(const Ctx*c,const int*cu,const int*cw,i64 kux,i64 kuy,i64 kwx,i64 kwy,i64 al,i64 be,i128*lo,i128*hi){
  i128 ux=kux,uy=kuy,wx=kwx,wy=kwy;
  for(int m=0;m<5;m++){ ux+=(i128)cu[m]*c->cx[m]; uy+=(i128)cu[m]*c->cy[m]; wx+=(i128)cw[m]*c->cx[m]; wy+=(i128)cw[m]*c->cy[m]; }
  i128 Fc=al*(ux*wx+uy*wy)+be*(ux*wy-uy*wx);
  i128 first=0,off=0,dlo=0,dhi=0;
  for(int m=2;m<5;m++){ if(!cu[m]&&!cw[m]) continue;
    i128 gx=cu[m]*(al*wx+be*wy)+cw[m]*(al*ux-be*uy);
    i128 gy=cu[m]*(al*wy-be*wx)+cw[m]*(al*uy+be*ux);
    first+=c->rx[m]*ab(gx)+c->ry[m]*ab(gy); }
  for(int m=2;m<5;m++) for(int n=2;n<5;n++){ i128 cc=(i128)cu[m]*cw[n]; if(!cc) continue;
    if(m==n){ i128 d=cc*al*((i128)c->rx[m]*c->rx[m]+(i128)c->ry[m]*c->ry[m]); if(d>0) dhi+=d; else dlo+=d; }
    else off+=ab(cc)*( ab(al)*((i128)c->rx[m]*c->rx[n]+(i128)c->ry[m]*c->ry[n]) + ab(be)*((i128)c->rx[m]*c->ry[n]+(i128)c->ry[m]*c->rx[n]) ); }
  *lo=Fc-first-off+dlo; *hi=Fc+first+off+dhi;
}
static const int Z5[5]={0,0,0,0,0};
/* coefficient vector of SD*p_j for slider sg in [-2SD,2SD]:
   sg in [0,SD]: on [V_j,V_{j+1}];  (SD,2SD]: on [V_{j+1},V_{j+2}];  [-SD,0): on [V_j,V_{j-1}];  [-2SD,-SD): on [V_{j-1},V_{j-2}] */
static void pcoef(int j,int sg,int*c){ for(int m=0;m<5;m++) c[m]=0;
  if(sg>=0){ if(sg<=SD){ c[j]+=SD-sg; c[(j+1)%5]+=sg; } else { int s=sg-SD; c[(j+1)%5]+=SD-s; c[(j+2)%5]+=s; } }
  else { int t=-sg; if(t<=SD){ c[j]+=SD-t; c[(j+4)%5]+=t; } else { int s=t-SD; c[(j+4)%5]+=SD-s; c[(j+3)%5]+=s; } } }
static void ucoef(int i,const int*sg,int*cu){ pcoef((i+2)%5,sg[(i+2)%5],cu); cu[i]-=SD; }   /* SD*(p_{i+2}-V_i) */
static void wcoef(int i,const int*sg,int*cw){ pcoef((i+3)%5,sg[(i+3)%5],cw); cw[i]-=SD; }   /* SD*(p_{i+3}-V_i) */

/* ---- exact tests on a box ---- */
static const int TRI[10][3]={{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}};
static int test_nonconvex(const Ctx*c){ /* returns 1+index if some oriented triple is <=0 on the whole box */
  for(int t=0;t<10;t++){ int cu[5]={0},cw[5]={0}; cu[TRI[t][1]]+=1; cu[TRI[t][0]]-=1; cw[TRI[t][2]]+=1; cw[TRI[t][0]]-=1;
    i128 lo,hi; bil(c,cu,cw,0,0,0,0,0,1,&lo,&hi); if(hi<=0) return 1+t; }
  return 0; }
static int test_long(const Ctx*c){ /* some edge e_m, m=1..4, longer than 1 on the whole box */
  for(int m=1;m<5;m++){ int cu[5]={0}; cu[(m+1)%5]+=1; cu[m]-=1; i128 lo,hi; bil(c,cu,cu,0,0,0,0,1,0,&lo,&hi);
    if(lo>(i128)4*U*U) return m; }
  return 0; }
static int test_smallangle(const Ctx*c){ /* interior angle at V_i at most arctan(Tn/Td) for all convex pentagons in box */
  for(int i=0;i<5;i++){ int cu[5]={0},cw[5]={0}; cu[(i+1)%5]+=1; cu[i]-=1; cw[(i+4)%5]+=1; cw[i]-=1;
    i128 lo,hi; bil(c,cu,cw,0,0,0,0,Tn,-Td,&lo,&hi); if(lo>=0) return 1+i; }
  return 0; }
static const int PAIR[10][2]={{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
static int test_thin(const Ctx*c){ /* pair (a,b): every vertex within (Hn/Hd)/2*|ab| of line ab, for the whole box */
  for(int t=0;t<10;t++){ int a=PAIR[t][0],b=PAIR[t][1]; int cd[5]={0}; cd[b]+=1; cd[a]-=1;
    i128 dlo,dhi; bil(c,cd,cd,0,0,0,0,Hn,0,&dlo,&dhi); if(dlo<=0) continue;
    int ok=1;
    for(int m=0;m<5&&ok;m++){ if(m==a||m==b) continue; int cm[5]={0}; cm[m]+=1; cm[a]-=1;
      i128 lo,hi; bil(c,cd,cm,0,0,0,0,0,2*Hd,&lo,&hi); if(!(dlo+lo>=0 && dlo-hi>=0)) ok=0; }
    if(ok) return 1+t; }
  return 0; }

/* slider certificate.  sg[j] in [-2SD,2SD].  ta / tb say how the all-A / all-B regions are excluded:
   0 = by a slider rule (exists j: sg[j]<=0 and sg[j+2]<=SD  /  exists k: sg[k]>=0 and sg[k+3]>=-SD),
   1 = by a point O weakly left (A) / weakly right (B) of three chords whose directions positively span. */
typedef struct { int sg[5]; int ta,tb; int triA,triB; i64 OAx,OAy,OBx,OBy; } Cert;
static int ruleA(const int*sg){ for(int j=0;j<5;j++) if(sg[j]<=0 && sg[(j+2)%5]<=SD) return 1; return 0; }
static int ruleB(const int*sg){ for(int k=0;k<5;k++) if(sg[k]>=0 && sg[(k+3)%5]>=-SD) return 1; return 0; }
/* order condition (O) of PROOF-f1.md: |sg[j]| < 2SD and sg[j]-sg[j+1] < SD (both strict) */
static int crossing(const int*sg){ for(int j=0;j<5;j++){ if(sg[j]>=2*SD||sg[j]<=-2*SD) return 1; if(sg[j]-sg[(j+1)%5]>=SD) return 1; } return 0; }
static int check_apertures(const Ctx*c,const int*sg){
  if(crossing(sg)) return 0;
  for(int i=0;i<5;i++){ int cu[5],cw[5]; ucoef(i,sg,cu); wcoef(i,sg,cw); i128 lo,hi;
    bil(c,cu,cw,0,0,0,0,1,0,&lo,&hi); if(lo<=0) return 0;
    bil(c,cu,cw,0,0,0,0,Tn,-Td,&lo,&hi); if(lo<0) return 0; }
  return 1; }
/* chords: type 1 (A): d_m = SD*(p_{m+2}-V_m), need O weakly left;  type 2 (B): d_m = SD*(p_{m+3}-V_m), need O weakly right */
static int check_caps(const Ctx*c,const int*sg,int type,int tri,i64 Ox,i64 Oy){
  int d[3][5]; const int*T=TRI[tri];
  for(int q=0;q<3;q++){ if(type==1) ucoef(T[q],sg,d[q]); else wcoef(T[q],sg,d[q]); }
  int sgn=0;
  for(int q=0;q<3;q++){ i128 lo,hi; bil(c,d[(q+1)%3],d[(q+2)%3],0,0,0,0,0,1,&lo,&hi);
    int s= lo>0? 1 : (hi<0? -1 : 0); if(!s) return 0; if(!sgn) sgn=s; else if(s!=sgn) return 0; }
  for(int q=0;q<3;q++){ int cm[5]={0}; cm[T[q]]=-1; i128 lo,hi; bil(c,d[q],cm,0,0,Ox,Oy,0,1,&lo,&hi);
    if(type==1){ if(lo<0) return 0; } else { if(hi>0) return 0; } }
  return 1; }
static int check_cert(const Ctx*c,const Cert*k){
  if(!check_apertures(c,k->sg)) return 0;
  if(k->ta==0){ if(!ruleA(k->sg)) return 0; } else if(!check_caps(c,k->sg,1,k->triA,k->OAx,k->OAy)) return 0;
  if(k->tb==0){ if(!ruleB(k->sg)) return 0; } else if(!check_caps(c,k->sg,2,k->triB,k->OBx,k->OBy)) return 0;
  return 1; }

/* ---- heuristic score (floating guess of how far the exact tests are from passing) ---- */
static double d128(i128 x){ return (double)x; }
static double caps_score(const Ctx*c,const int*sg,int type,int*btri,i64*bOx,i64*bOy){
  double best=-1e30; int d[5][5]; double dx[5],dy[5];
  for(int m=0;m<5;m++){ if(type==1) ucoef(m,sg,d[m]); else wcoef(m,sg,d[m]);
    dx[m]=dy[m]=0; for(int n=0;n<5;n++){ dx[m]+=(double)d[m][n]*c->cx[n]; dy[m]+=(double)d[m][n]*c->cy[n]; } }
  for(int t=0;t<10;t++){ const int*T=TRI[t]; double X[3],Y[3]; int ok=1;
    for(int q=0;q<3&&ok;q++){ int a=T[q],b=T[(q+1)%3]; double den=dx[a]*dy[b]-dy[a]*dx[b]; if(fabs(den)<1e-9*(hypot(dx[a],dy[a])*hypot(dx[b],dy[b]))+1e-300){ok=0;break;}
      double wx=(double)c->cx[b]-c->cx[a], wy=(double)c->cy[b]-c->cy[a]; double s=(wx*dy[b]-wy*dx[b])/den; X[q]=c->cx[a]+s*dx[a]; Y[q]=c->cy[a]+s*dy[a]; }
    if(!ok) continue;
    i64 Ox=(i64)llround((X[0]+X[1]+X[2])/3), Oy=(i64)llround((Y[0]+Y[1]+Y[2])/3);
    double val=1e30; int sgn=0;
    for(int q=0;q<3;q++){ i128 lo,hi; int a=T[(q+1)%3],b=T[(q+2)%3]; bil(c,d[a],d[b],0,0,0,0,0,1,&lo,&hi);
      double sc=hypot(dx[a],dy[a])*hypot(dx[b],dy[b])+1; double v;
      if(d128(lo)+d128(hi)>=0){ v=d128(lo)/sc; if(sgn<0) v=-1e3; sgn=1; } else { v=-d128(hi)/sc; if(sgn>0) v=-1e3; sgn=-1; }
      if(v<val) val=v; }
    for(int q=0;q<3;q++){ int cm[5]={0}; cm[T[q]]=-1; i128 lo,hi; bil(c,d[T[q]],cm,0,0,Ox,Oy,0,1,&lo,&hi);
      double sc=hypot(dx[T[q]],dy[T[q]])*(2.0*U)+1; double v= type==1? d128(lo)/sc : -d128(hi)/sc; if(v<val) val=v; }
    if(val>best){ best=val; *btri=t; *bOx=Ox; *bOy=Oy; } }
  return best; }
static double score(const Ctx*c,Cert*k){
  const int*sg=k->sg; if(crossing(sg)) return -1e30;
  double val=1e30;
  for(int i=0;i<5;i++){ int cu[5],cw[5]; ucoef(i,sg,cu); wcoef(i,sg,cw); i128 lo,hi;
    double ux=0,uy=0,wx=0,wy=0; for(int n=0;n<5;n++){ ux+=(double)cu[n]*c->cx[n]; uy+=(double)cu[n]*c->cy[n]; wx+=(double)cw[n]*c->cx[n]; wy+=(double)cw[n]*c->cy[n]; }
    double sc=hypot(ux,uy)*hypot(wx,wy)+1;
    bil(c,cu,cw,0,0,0,0,1,0,&lo,&hi); double v=(d128(lo)-1)/sc; if(v<val) val=v;
    bil(c,cu,cw,0,0,0,0,Tn,-Td,&lo,&hi); v=d128(lo)/(sc*Td); if(v<val) val=v; }
  if(ruleA(sg)) k->ta=0; else { k->ta=1; double v=caps_score(c,sg,1,&k->triA,&k->OAx,&k->OAy); if(v<val) val=v; }
  if(ruleB(sg)) k->tb=0; else { k->tb=1; double v=caps_score(c,sg,2,&k->triB,&k->OBx,&k->OBy); if(v<val) val=v; }
  return val; }

static long long g_evals=0;
/* local search from k (in place); returns 1 if an exactly verified certificate was found */
static int local_search(const Ctx*c,Cert*k,int maxit){
  double cur=score(c,k); long long ev=1;
  if(cur>=0 && check_cert(c,k)) return 1;
  static const int STEPS[5]={24,10,4,2,1};
  for(int it=0;it<maxit;it++){ int improved=0;
    for(int si=0;si<5;si++){ int st=STEPS[si];
      for(int mv=0;mv<32;mv++){ Cert t=*k; int bad=0;
        if(mv<10){ int j=mv/2; t.sg[j]+= (mv&1)? st:-st; }
        else if(mv<12){ for(int j=0;j<5;j++) t.sg[j]+=(mv==10)? st:-st; }
        else { int q=mv-12; int j=q/4; int a=(q&1)?st:-st, b=(q&2)?st:-st; t.sg[j]+=a; t.sg[(j+1)%5]+=b; }
        for(int j=0;j<5;j++) if(t.sg[j]>=2*SD||t.sg[j]<=-2*SD) bad=1;
        if(bad) continue;
        double v=score(c,&t); ev++;
        if(v>cur+1e-12){ cur=v; *k=t; improved=1; if(cur>=0 && check_cert(c,k)){ __atomic_fetch_add(&g_evals,ev,__ATOMIC_RELAXED); return 1; } } } }
    if(!improved) break; }
  __atomic_fetch_add(&g_evals,ev,__ATOMIC_RELAXED);
  return 0; }
#define NSTART 29
static const int STARTS[NSTART][5]={{0,0,0,0,0},{24,24,24,24,24},{-24,-24,-24,-24,-24},{44,44,44,44,44},{-44,-44,-44,-44,-44},
  {10,10,10,10,10},{-10,-10,-10,-10,-10},{56,56,56,56,56},{-56,-56,-56,-56,-56},
  /* light i nearly alone: sg[i+2]=-60, sg[i+3]=+60 */
  {0,0,-60,60,0},{0,0,0,-60,60},{60,0,0,0,-60},{-60,60,0,0,0},{0,-60,60,0,0},
  {30,0,-60,60,30},{30,30,0,-60,60},{60,30,30,0,-60},{-60,60,30,30,0},{0,-60,60,30,30},
  /* light i hugging the edge towards V_{i-1} (sg[i+3]=+100), neighbour i+1 hugging the edge towards V_i (sg[i+4]=+64) */
  {30,30,-20,100,64},{64,30,30,-20,100},{100,64,30,30,-20},{-20,100,64,30,30},{30,-20,100,64,30},
  /* mirror: light i hugging the edge towards V_{i+1} (sg[i+2]=-100), neighbour i-1 hugging (sg[i+1]=-64) */
  {-30,-64,-100,20,-30},{-30,-30,-64,-100,20},{20,-30,-30,-64,-100},{-100,20,-30,-30,-64},{-64,-100,20,-30,-30}};
static unsigned long long mix64(unsigned long long x){ x+=0x9E3779B97F4A7C15ULL; x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL; x=(x^(x>>27))*0x94D049BB133111EBULL; return x^(x>>31); }
/* wider search: structured starts, then nrand pseudo-random starts (seeded by the box, so the run is deterministic) */
static int wide_search(const Ctx*c,Cert*k,int nrand){
  Cert bestk=*k; double bests=score(c,&bestk);
  for(int s=0;s<NSTART;s++){ Cert t; memset(&t,0,sizeof t); memcpy(t.sg,STARTS[s],sizeof t.sg);
    if(local_search(c,&t,40)){ *k=t; return 1; } double v=score(c,&t); if(v>bests){ bests=v; bestk=t; } }
  unsigned long long h=0; for(int m=2;m<5;m++){ h=mix64(h^(unsigned long long)c->cx[m]); h=mix64(h^(unsigned long long)c->cy[m]); h=mix64(h^(unsigned long long)c->rx[m]); }
  for(int s=0;s<nrand;s++){ Cert t; memset(&t,0,sizeof t);
    for(int j=0;j<5;j++){ h=mix64(h); t.sg[j]=(int)(h%(4*SD-1))-(2*SD-1); }
    if(crossing(t.sg)) continue;
    if(local_search(c,&t,40)){ *k=t; return 1; } double v=score(c,&t); if(v>bests){ bests=v; bestk=t; } }
  *k=bestk; return 0; }

/* ---- statistics and stream ---- */
enum { K_SPLIT=0,K_NONCONVEX=1,K_LONG=2,K_SYM=3,K_ANGLE=4,K_THIN=5,K_MIXED=6,K_AHEAD=7,K_BEHIND=8,K_OPEN=9,NK=10 };
/* K_MIXED: both regions excluded by slider rules; K_AHEAD: A-region by a point O; K_BEHIND: B-region by a point O (or both) */
typedef struct { long long cnt[NK]; double vol[NK]; int maxdepth; unsigned char*buf; size_t len,cap; int want; long long searches; } Out;
static void put(Out*o,const void*p,size_t n){ if(!o->want) return; if(o->len+n>o->cap){ o->cap=o->cap? o->cap*2:4096; while(o->len+n>o->cap) o->cap*=2; o->buf=realloc(o->buf,o->cap); if(!o->buf){fprintf(stderr,"oom\n");exit(2);} } memcpy(o->buf+o->len,p,n); o->len+=n; }
static void put1(Out*o,int v){ unsigned char b=(unsigned char)v; put(o,&b,1); }
static double boxvol(const Box*b){ double v=1; for(int k=0;k<6;k++) v*=(double)(b->hi[k]-b->lo[k])/U; return v; }
static void leaf(Out*o,const Box*b,int kind,int depth){ o->cnt[kind]++; o->vol[kind]+=boxvol(b); if(depth>o->maxdepth) o->maxdepth=depth; }

static int g_open_print=0;
static void solve(const Box*b,Cert inh,int depth,Out*o){
  Ctx c; mkctx(b,&c); int r;
  if(b->hi[1]<b->lo[5]){ leaf(o,b,K_SYM,depth); put1(o,K_SYM); return; }           /* y2 < y4 on the whole box */
  if((r=test_nonconvex(&c))){ leaf(o,b,K_NONCONVEX,depth); put1(o,K_NONCONVEX); put1(o,r-1); return; }
  if((r=test_long(&c))){ leaf(o,b,K_LONG,depth); put1(o,K_LONG); put1(o,r); return; }
  if((r=test_smallangle(&c))){ leaf(o,b,K_ANGLE,depth); put1(o,K_ANGLE); put1(o,r-1); return; }
  if((r=test_thin(&c))){ leaf(o,b,K_THIN,depth); put1(o,K_THIN); put1(o,r-1); return; }
  int wmax=0,kmax=0; for(int k=0;k<6;k++){ int w=b->hi[k]-b->lo[k]; if(w>wmax){wmax=w;kmax=k;} }
  int found=0; Cert k=inh;
  if(wmax<=U/3){
    o->searches++;
    found=local_search(&c,&k,40);
    if(!found && wmax<=U/8 && (depth%4==0)) found=wide_search(&c,&k, wmax<=U/64? (wmax<=U/512? 96:32) : 0); }
  if(found){ int kind= (k.ta==0&&k.tb==0)? K_MIXED : (k.ta? K_AHEAD : K_BEHIND); leaf(o,b,kind,depth); put1(o,K_MIXED);
    for(int j=0;j<5;j++){ int16_t s=(int16_t)k.sg[j]; put(o,&s,2); }
    put1(o,k.ta); if(k.ta){ put1(o,k.triA); int32_t ox=(int32_t)k.OAx,oy=(int32_t)k.OAy; put(o,&ox,4); put(o,&oy,4); }
    put1(o,k.tb); if(k.tb){ put1(o,k.triB); int32_t ox=(int32_t)k.OBx,oy=(int32_t)k.OBy; put(o,&ox,4); put(o,&oy,4); }
    return; }
  if(wmax<=1 || depth>=MAXDEPTH){ leaf(o,b,K_OPEN,depth); put1(o,K_OPEN);
    if(__atomic_fetch_add(&g_open_print,1,__ATOMIC_RELAXED)<40){
      #pragma omp critical
      { fprintf(stderr,"OPEN depth %d box:",depth); for(int q=0;q<6;q++) fprintf(stderr," [%.5f,%.5f]",(double)b->lo[q]/U,(double)b->hi[q]/U);
        fprintf(stderr," sg %d %d %d %d %d score %.4g\n",k.sg[0],k.sg[1],k.sg[2],k.sg[3],k.sg[4],score(&c,&k)); } }
    return; }
  put1(o,K_SPLIT); put1(o,kmax); o->cnt[K_SPLIT]++;
  Box b1=*b,b2=*b; int mid=b->lo[kmax]+(b->hi[kmax]-b->lo[kmax])/2; b1.hi[kmax]=mid; b2.lo[kmax]=mid;
  solve(&b1,k,depth+1,o); solve(&b2,k,depth+1,o);
}

int main(int argc,char**argv){
  if(argc<7){ fprintf(stderr,"usage: cert_f1 Tn Td Hn Hd maxdepth threads [treefile]\n"); return 1; }
  Tn=atoll(argv[1]); Td=atoll(argv[2]); Hn=atoll(argv[3]); Hd=atoll(argv[4]); MAXDEPTH=atoi(argv[5]); int nth=atoi(argv[6]);
  const char*sf=argc>7?argv[7]:NULL;
  omp_set_num_threads(nth);
  Box root={{0,0,-U,0,-U,0},{2*U,U,2*U,2*U,U,U}};
  /* top levels: forced splits (widest dimension, lowest index on ties) down to depth D0 */
  int D0=14; int nsub=1<<D0; Box*sub=malloc(sizeof(Box)*nsub); int*topdim=malloc(sizeof(int)*nsub); /* heap order */
  Box*heap=malloc(sizeof(Box)*2*nsub); heap[1]=root;
  for(int h=1;h<nsub;h++){ Box*b=&heap[h]; int wmax=0,kmax=0; for(int k=0;k<6;k++){ int w=b->hi[k]-b->lo[k]; if(w>wmax){wmax=w;kmax=k;} }
    topdim[h]=kmax; Box b1=*b,b2=*b; int mid=b->lo[kmax]+(b->hi[kmax]-b->lo[kmax])/2; b1.hi[kmax]=mid; b2.lo[kmax]=mid; heap[2*h]=b1; heap[2*h+1]=b2; }
  /* pre-order index of the leaves of the top tree */
  int*order=malloc(sizeof(int)*nsub); int no=0; { int*st=malloc(sizeof(int)*(D0+2)*2); int sp=0; st[sp++]=1;
    while(sp){ int h=st[--sp]; if(h>=nsub){ order[no++]=h; } else { st[sp++]=2*h+1; st[sp++]=2*h; } } free(st); }
  Out*outs=calloc(nsub,sizeof(Out)); long long done=0;
  double t0=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,1)
  for(int q=0;q<nsub;q++){ Out*o=&outs[q]; o->want= sf!=NULL; Cert z; memset(&z,0,sizeof z);
    solve(&heap[order[q]],z,D0,o);
    long long d=__atomic_add_fetch(&done,1,__ATOMIC_RELAXED);
    if(d%1024==0){
      #pragma omp critical
      { fprintf(stderr,"[%6.0fs] %lld/%d subtrees\n",omp_get_wtime()-t0,d,nsub); } } }
  Out tot; memset(&tot,0,sizeof tot); size_t slen=0;
  for(int q=0;q<nsub;q++){ for(int k=0;k<NK;k++){ tot.cnt[k]+=outs[q].cnt[k]; tot.vol[k]+=outs[q].vol[k]; } if(outs[q].maxdepth>tot.maxdepth) tot.maxdepth=outs[q].maxdepth; tot.searches+=outs[q].searches; slen+=outs[q].len; }
  static const char*NM[NK]={"split","nonconvex","long-edge","symmetry","small-angle","thin","mixed","ahead","behind","OPEN"};
  printf("aperture tan >= %lld/%lld  half tan >= %lld/%lld  maxdepth %d  threads %d  time %.1fs\n",Tn,Td,Hn,Hd,MAXDEPTH,nth,omp_get_wtime()-t0);
  double vt=0; for(int k=1;k<NK;k++) vt+=tot.vol[k];
  for(int k=0;k<NK;k++) printf("  %-12s %14lld  volume %.6e\n",NM[k],tot.cnt[k]+(k==0? nsub-1:0),tot.vol[k]);
  printf("  total leaf volume %.6f (root 24)  max depth %d  searches %lld  score evals %lld\n",vt,tot.maxdepth,tot.searches,g_evals);
  printf("RESULT: %s\n", tot.cnt[K_OPEN]==0? "ALL BOXES CERTIFIED" : "OPEN BOXES REMAIN");
  if(sf){ FILE*f=fopen(sf,"wb"); if(!f){perror("stream");return 2;}
    /* header: magic, U, SD, Tn,Td,Hn,Hd, D0 ; then the tree in pre-order */
    fwrite("FLD2",1,4,f); int32_t hd[7]={U,SD,(int32_t)Tn,(int32_t)Td,(int32_t)Hn,(int32_t)Hd,D0}; fwrite(hd,4,7,f);
    /* write top tree pre-order with split tags */
    int*st=malloc(sizeof(int)*(D0+2)*2); int sp=0; st[sp++]=1; int q=0;
    while(sp){ int h=st[--sp]; if(h>=nsub){ fwrite(outs[q].buf,1,outs[q].len,f); q++; } else { unsigned char t2[2]={K_SPLIT,(unsigned char)topdim[h]}; fwrite(t2,1,2,f); st[sp++]=2*h+1; st[sp++]=2*h; } }
    fclose(f); printf("stream written: %s (%zu bytes of subtree data)\n",sf,slen); }
  return tot.cnt[K_OPEN]==0?0:3;
}
