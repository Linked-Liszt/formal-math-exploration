#pragma once
// Real-gap branch cover. See PROOF.md. Use checked bounds before machine arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=int64_t;
using V=vector<int>;
using Row=array<I,8>;
int n,dim;
int required_support=-1; // default: all reference gaps strictly positive
map<Row,int> ids;
vector<Row> forms;
map<pair<int,int>,int> differences;
int intern(Row r){
 auto [it,fresh]=ids.emplace(r,int(forms.size()));
 if(fresh)forms.push_back(r);
 return it->second;
}
int sub(int a,int b){
 auto key=make_pair(a,b);
 auto it=differences.find(key);
 if(it!=differences.end())return it->second;
 Row r{};
 for(int i=0;i<dim;i++){
  r[i]=forms[a][i]-forms[b][i];
  if(abs(r[i])>32)throw overflow_error("form");
 }
 return differences[key]=intern(r);
}
V x,deck0;
struct Cone{
 vector<Row> rays;
 mutable map<int,vector<I>> vals;
 const vector<I>& eval(int id)const{
  auto [it,fresh]=vals.try_emplace(id);
  if(fresh)for(auto& r:rays)
   it->second.push_back(inner_product(r.begin(),r.end(),forms[id].begin(),I(0)));
  return it->second;
 }
};
bool dominates(const vector<I>& a,const vector<I>& b,bool strict){
 for(size_t i=0;i<a.size();i++)if(strict?a[i]<=b[i]:a[i]<b[i])return false;
 return true;
}
Cone cut(const Cone& c,int f){
 const auto& v=c.eval(f);
 vector<pair<int,Row>> cand;
 int supports=0;
 auto add=[&](Row r){
  int mask=0;
  for(int i=0;i<dim;i++)if(r[i])mask|=1<<i;
  supports|=mask;cand.emplace_back(mask,r);
 };
 for(size_t i=0;i<v.size();i++){
  if(v[i]==0)add(c.rays[i]);
  if(v[i]<=0)continue;
  for(size_t j=0;j<v.size();j++)if(v[j]<0){
   Row r{};
   for(int k=0;k<dim;k++){
    __int128 z=(__int128)v[i]*c.rays[j][k]-(__int128)v[j]*c.rays[i][k];
    if(z>INT64_MAX)throw overflow_error("ray product");
    r[k]=I(z);
   }
   I g=0;for(I t:r)g=gcd(g,t);
   for(I& t:r){t/=g;if(t>1000000000)throw overflow_error("ray magnitude");}
   add(r);
  }
 }
 Cone out;
 int required=required_support<0?(1<<dim)-1:required_support;
 if((supports&required)!=required)return out;
 sort(cand.begin(),cand.end()); // strict subsets have smaller integer masks
 vector<int> keep;
 for(auto& [m,r]:cand){
  if(any_of(keep.begin(),keep.end(),[&](int k){return (k&m)==k;}))continue;
  keep.push_back(m);out.rays.push_back(r);
 }
 return out;
}
template<class T> void remove_one(vector<T>& a,T v){
 auto it=find(a.begin(),a.end(),v);assert(it!=a.end());a.erase(it);
}
