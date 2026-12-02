// Symbolic directed differences on an unknown circle. Shared exact cone routine.
#include "gap_cone.hpp"
using RingKey=vector<vector<I>>;
using Gaps=vector<vector<I>>;
set<vector<Row>> done;
long long nodes=0, endpoint_tests=0;
int bound=5, max_seen=0;
set<vector<I>> extremal;
int positive_dimensional=0;
int split=-1,parts=1, split_counter=0;
const Cone* root=nullptr;
void solve(const Cone& base);
Gaps bracelet(const Cone& c,const V& placed){
 V gaps;
 for(int i=1;i<n;i++)gaps.push_back(sub(placed[i],placed[i-1]));
 gaps.push_back(sub(x.back(),placed.back()));
 Gaps best;
 for(int dir:{1,-1})for(int j=0;j<n;j++){
  Gaps key;
  for(int i=0;i<n;i++)key.push_back(c.eval(gaps[(j+i*dir+n)%n]));
  if(best.empty()||key<best)best=key;
 }
 return best;
}
struct Walk{
 const Cone& base;
 set<Gaps> generic;
 void place(const Cone& c,const V& deck,const V& ys){
  nodes++;
  if(ys.size()==(size_t)n){
   assert(deck.empty());
   if(&c==&base){generic.insert(bracelet(c,ys));return;}
   // A specialized trivial partner adds nothing. Every new class at a
   // specialization must occur via at least one specialized nontrivial leaf.
   V src(x.begin(),x.end()-1);
   if(bracelet(c,ys)!=bracelet(c,src))solve(c);
   return;
  }
  int w=x.back();
  V unique;
  for(int edge:deck)for(int p:{edge,sub(w,edge)}){
   if(any_of(unique.begin(),unique.end(),[&](int f){return c.eval(f)==c.eval(p);}))continue;
   unique.push_back(p);
   if(dominates(c.eval(ys.back()),c.eval(p),false))continue;
   if(dominates(c.eval(p),c.eval(w),false))continue;
   int gap=sub(p,ys.back());
   if(dominates(c.eval(x[1]),c.eval(gap),true))continue;
   int remaining=sub(w,p);
   for(size_t j=ys.size();j<(size_t)n;j++)remaining=sub(remaining,x[1]);
   if(dominates(c.eval(0),c.eval(remaining),true))continue;
   V ds;for(int y:ys)ds.push_back(sub(p,y));
   V pos=ys;pos.push_back(p);
   match(c,ds,deck,pos);
  }
 }
 void match(const Cone& c,const V& diffs,V deck,const V& ys){
  V missing;
  for(int d:diffs){
   auto it=find_if(deck.begin(),deck.end(),[&](int f){return c.eval(f)==c.eval(d)||c.eval(sub(x.back(),f))==c.eval(d);});
   if(it==deck.end())missing.push_back(d);else deck.erase(it);
  }
  if(missing.empty()){place(c,deck,ys);return;}
  int sel=-1;vector<pair<int,int>> best;
  for(int d:missing){
   vector<pair<int,int>> opts;
   for(int edge:deck)for(int f:{edge,sub(x.back(),edge)}){
    if(dominates(c.eval(d),c.eval(f),true)||dominates(c.eval(f),c.eval(d),true))continue;
    if(none_of(opts.begin(),opts.end(),[&](auto y){return c.eval(y.second)==c.eval(f);}))opts.emplace_back(edge,f);
   }
   if(opts.empty())return;
   if(sel<0||opts.size()<best.size()){sel=d;best=move(opts);}
  }
  remove_one(missing,sel);
  for(auto [edge,f]:best){
   if(&c==root){int id=split_counter++;if(split!=-1&&id%parts!=split)continue;}
   Cone child=cut(c,sub(sel,f));if(child.rays.empty())continue;
   V rest=deck;remove_one(rest,edge);match(child,missing,rest,ys);
  }
 }
};
void solve(const Cone& base){
 if(base.rays.size()<size_t(n) || endpoint_tests>0){
  if(!done.insert(base.rays).second)return;
 }
 endpoint_tests++;
 V deck=deck0;remove_one(deck,x[1]);
 Walk run{base,{}};run.place(base,deck,{0,x[1]});
 int k=run.generic.size();max_seen=max(k,max_seen);
 if(n==6 && k==5){
  if(base.rays.size()!=1)positive_dimensional++;
  else{
   I period=base.eval(x.back()).front();
   vector<I> profile;
   for(int id:deck0){I d=base.eval(id).front();profile.push_back(min(d,period-d));}
   sort(profile.begin(),profile.end());
   I divisor=period;for(I a:profile)divisor=gcd(divisor,a);
   for(I& a:profile)a/=divisor;
   profile.insert(profile.begin(),period/divisor);
   extremal.insert(profile);
  }
 }
 if(k>bound){cerr<<"over "<<bound<<" got "<<k<<"\n";for(auto r:base.rays){for(I a:r)cerr<<a<<" ";cerr<<"\n";}throw runtime_error("larger fiber");}
}
int main(int argc,char**argv){
 assert(argc==2||argc==4);if(argc==4){split=stoi(argv[2]);parts=stoi(argv[3]);assert(split>=0&&split<parts);}
 n=stoi(argv[1]);assert(n>=4&&n<=6);dim=n;bound=n==4?2:n==5?3:5;
 Cone c;Row a{};x.push_back(intern(a));
 for(int i=0;i<n;i++){Row z{};z[i]=1;c.rays.push_back(z);a[0]++;if(i>0)a[i]++;if(i==n-1)a[1]++;x.push_back(intern(a));}
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){
  int f=sub(x[j],x[i]);deck0.push_back(f);
 }
 required_support=1;root=&c;solve(c);cout<<"circle "<<n<<" part "<<split<<"/"<<parts<<" split_edges "<<split_counter<<" cones "<<endpoint_tests<<" placement nodes "<<nodes<<" maximum "<<max_seen<<" positive_dimensional "<<positive_dimensional<<"\n";
 for(auto& p:extremal){cout<<"extremal";for(I v:p)cout<<" "<<v;cout<<"\n";}
}
