// Ordered pairs of hierarchies on the SAME named set. Quotient by diagonal adjacent transpositions.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Clades=vector<int>;
vector<Clades> tree[128];
int main(){
    for(int m=1;m<128;++m){
        if(has_single_bit((unsigned)m)){tree[m]={{}};continue;}
        for(int a=(m-1)&m;a;a=(a-1)&m){
            int b=m^a;if(a>b)continue;
            for(auto &u:tree[a])for(auto &v:tree[b]){
                auto cl=u;cl.insert(cl.end(),v.begin(),v.end());sort(cl.begin(),cl.end());
                cl.push_back(m);tree[m].push_back(cl);
            }
        }
    }
    vector<int> previous; map<Clades,int> oldNames; int oldSize=0;
    for(int n=1;n<=7;++n){
        auto &ts=tree[(1<<n)-1];int size=ts.size();map<Clades,int> names;
        for(int i=0;i<size;++i)names[ts[i]]=i;
        assert((int)names.size()==size);
        vector<array<int,7>> move(size),del(size);
        vector<bool> cat(size,true);
        for(int i=0;i<size;++i){
            set<int> sizes;
            for(int c:ts[i])if(!sizes.insert(popcount((unsigned)c)).second)cat[i]=false;
            for(int j=0;j<n;++j){
                Clades perm,card;
                for(int c:ts[i]){
                    if(j+1<n){
                        bool flip=(c>>j^c>>(j+1))&1;
                        perm.push_back(flip?c^(3<<j):c);
                    }
                    int shrunk=(c&((1<<j)-1))|((c>>(j+1))<<j);
                    if(popcount((unsigned)shrunk)>1)card.push_back(shrunk);
                }
                if(j+1<n){sort(perm.begin(),perm.end());move[i][j]=names.at(perm);}
                if(n>1){sort(card.begin(),card.end());card.erase(unique(card.begin(),card.end()),card.end());del[i][j]=oldNames.at(card);}
            }
        }
        vector<int> ids(size*size,-1),todo;map<vector<int>,int> multi,support;
        int reps=0,bothNonCat=0;map<pair<bool,bool>,int> blocks;
        vector<vector<int>> signatures; vector<int> representatives;
        for(int start=0;start<size*size;++start)if(ids[start]<0){
            ids[start]=reps++;todo={start}; representatives.push_back(start);
            for(size_t p=0;p<todo.size();++p){
                int a=todo[p]/size,b=todo[p]%size;
                for(int j=0;j+1<n;++j){
                    int v=move[a][j]*size+move[b][j];
                    if(ids[v]<0){ids[v]=ids[start];todo.push_back(v);}
                }
            }
            int a=start/size,b=start%size;bothNonCat+=!cat[a]&&!cat[b];++blocks[{cat[a],cat[b]}];
            vector<int> cards;
            if(n>1)for(int j=0;j<n;++j)cards.push_back(previous[del[a][j]*oldSize+del[b][j]]);
            sort(cards.begin(),cards.end());++multi[cards];signatures.push_back(cards);
            cards.erase(unique(cards.begin(),cards.end()),cards.end());++support[cards];
        }
        auto pairs=[](auto &deck){int s=0;for(auto &entry:deck)s+=entry.second*(entry.second-1)/2;return s;};
        cout<<n<<" named-per-side "<<size<<" classes "<<reps<<" multidecks "<<multi.size()<<" pairs "<<pairs(multi)
            <<" supports "<<support.size()<<" pairs "<<pairs(support)<<" neither-cat "<<bothNonCat<<endl;
        if(n==6)for(int t=0;t<reps;++t)if(multi.at(signatures[t])>1){
            int parent=representatives[t];
            for(int side:{parent/size,parent%size}){
                vector<int> lengths;for(int c:ts[side])lengths.push_back(popcount((unsigned)c));
                sort(lengths.begin(),lengths.end());for(int l:lengths)cout<<l;cout<<" ";
            }cout<<"ambiguous parent"<<endl;
        }
        if(n==4)for(auto [block,v]:blocks)cout<<"block "<<block.first<<block.second<<" "<<v<<endl;
        if(n==5||n==6){
            // Display order per source figures. Specify internal clades directly in leaf labels 1..n.
            auto shape=[&](initializer_list<const char*> cl){
                Clades result;
                for(auto s:cl){int mask=0;for(;*s;++s)mask|=1<<(*s-'1');result.push_back(mask);}
                sort(result.begin(),result.end());return names.at(result);
            };
            int l,r,u,bad;
            if(n==5){
                l=shape({"45","345","2345","12345"});r=shape({"12","125","1235","12345"});
                u=shape({"13","123","1235","12345"});bad=l;
            }else{
                l=shape({"23","56","123","456","123456"});
                r=shape({"14","36","1346","13456","123456"});u=shape({"34","16","1346","13456","123456"});
                bad=l;
            }
            int a=ids[l*size+r],b=ids[l*size+u],c=ids[l*size+bad];
            assert(a!=b&&signatures[a]==signatures[b]&&signatures[c]!=signatures[a]);
        }
        previous.swap(ids);oldNames.swap(names);oldSize=size;
    }
}
