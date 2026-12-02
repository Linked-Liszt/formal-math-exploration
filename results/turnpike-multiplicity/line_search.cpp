#include "gap_cone.hpp"
int chunk=-1, parts=1, first_nodes=0;
long long nodes=0,leaves=0,concrete=0;
set<Row> tested;
void concrete_test(const Row& r){
 if(tested.count(r))return;
 if(tested.size()<1500000)tested.insert(r);
 concrete++;
 vector<I> xx(1,0),deck;
 for(int i=0;i<dim;i++)xx.push_back(xx.back()+r[i]);
 I w=xx.back();
 for(int j=1;j<n;j++)for(int i=0;i<j;i++)deck.push_back(xx[j]-xx[i]);
 sort(deck.begin(),deck.end());deck.pop_back();
 set<vector<I>> solutions;
 auto solve=[&](auto& rec,const vector<I>& placed,const vector<I>& rem)->void{
  if(rem.empty()){
   auto y=placed;sort(y.begin(),y.end());auto rev=y;
   for(int i=0;i<n;i++)rev[i]=w-y[n-1-i];
   solutions.insert(min(y,rev));return;
  }
  I d=rem.back();
  for(I p:{d,w-d}){
   auto rs=rem;
   bool ok=true;
   for(I y:placed){
    I t=abs(p-y);auto it=lower_bound(rs.begin(),rs.end(),t);
    if(it==rs.end()||*it!=t){ok=false;break;}
    rs.erase(it);
   }
   if(ok){auto ys=placed;ys.push_back(p);rec(rec,ys,rs);}
   if(2*d==w)break;
  }
 };
 solve(solve,{0,w},deck);
 if(solutions.size()>2){
  for(auto y:solutions){for(I t:y)cerr<<t<<" ";cerr<<"\n";}
  throw runtime_error("concrete witness");
 }
}
void place(const Cone&,const V&,const V&,const V&,const V&);
void start(const Cone& c,const V& exclude){
 int w=x.back(),a=x[1];auto deck=deck0;
 for(int f:{w,a,sub(w,a)})remove_one(deck,f);
 place(c,deck,{0,a},{w},exclude);
}
void match(const Cone& c,const V& diffs,V deck,const V& l,const V& r,const V& exclude){
 if(c.rays.size()==1){concrete_test(c.rays.front());return;}
 V missing;
 for(int d:diffs){
  auto it=find_if(deck.begin(),deck.end(),[&](int f){return c.eval(d)==c.eval(f);});
  if(it==deck.end())missing.push_back(d);else deck.erase(it);
 }
 if(missing.empty()){place(c,deck,l,r,exclude);return;}
 int pick=-1;V choices;
 for(int d:missing){
  V options;
  for(int f:deck){
   if(dominates(c.eval(f),c.eval(d),true)||dominates(c.eval(d),c.eval(f),true))continue;
   if(none_of(options.begin(),options.end(),[&](int g){return c.eval(g)==c.eval(f);}))options.push_back(f);
  }
  if(options.empty())return;
  if(pick==-1||options.size()<choices.size()){pick=d;choices=move(options);}
 }
 remove_one(missing,pick);
 for(int f:choices){
  auto child=cut(c,sub(pick,f));if(child.rays.empty())continue;
  auto rest=deck;remove_one(rest,f);
  match(child,missing,rest,l,r,exclude);
 }
}
void place(const Cone& c,const V& deck,const V& l,const V& r,const V& exclude){
 if(exclude.empty() && l.size()+r.size()==5){
  int id=first_nodes++;
  if(chunk!=-1 && id%parts!=chunk)return;
 }
 nodes++;
 if(c.rays.size()==1){concrete_test(c.rays.front());return;}
 int w=x.back();
 if(deck.empty()){
  V y=l;y.insert(y.end(),r.rbegin(),r.rend());
  for(auto other:{x,exclude}){
   if(other.empty())continue;
   bool direct=true,ref=true;
   for(int j=0;j<n;j++){
    direct &= c.eval(y[j])==c.eval(other[j]);
    ref &= c.eval(y[j])==c.eval(sub(w,other[n-1-j]));
   }
   if(direct||ref)return;
  }
  leaves++;
  if(!exclude.empty())throw runtime_error("unresolved symbolic triple");
  start(c,y);return;
 }
 V unique;
 for(int f:deck)if(none_of(unique.begin(),unique.end(),[&](int g){return c.eval(f)==c.eval(g);}))unique.push_back(f);
 for(int d:unique){
  if(any_of(unique.begin(),unique.end(),[&](int f){return f!=d&&dominates(c.eval(f),c.eval(d),false);}))continue;
  for(bool left:{true,false}){
   int p=left?sub(w,d):d;
   if(dominates(c.eval(l.back()),c.eval(p),false)||dominates(c.eval(p),c.eval(r.back()),false))continue;
   V diffs;for(int y:l)diffs.push_back(sub(p,y));for(int y:r)diffs.push_back(sub(y,p));
   remove_one(diffs,d);auto rest=deck;remove_one(rest,d);
   auto ll=l,rr=r;(left?ll:rr).push_back(p);
   match(c,diffs,rest,ll,rr,exclude);
  }
 }
}
int main(int argc,char**argv){
 assert(argc==2||argc==4);n=stoi(argv[1]);assert(n>=5&&n<=9);dim=n-1;
 if(argc==4){chunk=stoi(argv[2]);parts=stoi(argv[3]);assert(chunk>=0&&chunk<parts);}
 Row a{};Cone c;x.push_back(intern(a));
 for(int i=0;i<dim;i++){Row r{};r[i]=1;c.rays.push_back(r);a[i]=1;x.push_back(intern(a));}
 for(int j=1;j<n;j++)for(int i=0;i<j;i++)deck0.push_back(sub(x[j],x[i]));
 start(c,{});
 cout<<n<<" part "<<chunk<<"/"<<parts<<" split_nodes "<<first_nodes<<" nodes "<<nodes
     <<" pair_leaves "<<leaves<<" concrete_tests "<<concrete<<"\n";
}
