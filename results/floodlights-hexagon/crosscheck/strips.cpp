// Exact graph relaxation for the two sides of the anchor line.
// A state records labels required of each cover, not a placement of its strips.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifndef STRIP_BITS
#define STRIP_BITS 128
#endif
#include <bitset>
constexpr int capacity = STRIP_BITS;
using Set = std::bitset<capacity>;
using Board = std::array<Set,capacity>;
int labels, cut, width, rowBudget, colBudget;
Set bit(int i){return Set(1)<<i;}
Set prefix(int i){return ~(~Set() << i);}
int first(const Set& m){return m._Find_first();}
int cost(Set m){
    if(width==1)return int(m.count());
    int n=0;
    // The selected indices are an optimal packing at spacing at least width.
    for(int i=first(m);i<capacity;i=m._Find_next(i+width-1))++n;
    return n;
}
struct Node { Board hit{}; int left=-1, right=-1, size=1; };
std::vector<Node> trees[3];
using Edge=std::pair<int,int>;
int build(std::vector<Node>& tree,const std::vector<Edge>& edges,
          const std::vector<Edge>& starts,int l,int r){
    Node node;
    node.size=r-l;
    if(r-l>1){
        int mid=(l+r)/2;
        node.left=build(tree,edges,starts,l,mid);
        node.right=build(tree,edges,starts,mid,r);
        for(int i=0;i<labels;i++)
            node.hit[i]=tree[node.left].hit[i]|tree[node.right].hit[i];
    }else{
        for(int k=starts[l].first;k<starts[l].second;k++){
            auto [i,j]=edges[k];
            node.hit[i]|=bit(j);
        }
    }
    tree.push_back(node);
    return int(tree.size())-1;
}
struct Side {
    const Board& adj;
    const Board& transpose;
    Set rows,cols;
    // Propagate compulsory labels in both directions. Branch on an unresolved
    // row: either require that row, or require every one of its neighbors.
    bool solve(Set paidR,Set paidC,int a,int b,int& fuel) const{
        // Internal observer nodes may return a conservative possible answer.
        if(fuel==0)return true;
        if(fuel>0)--fuel;
        Set pending;
        int pivot=-1;
        for(;;){
            if(cost(paidR)>a || cost(paidC)>b)return false;
            Set oldR=paidR,oldC=paidC;
            pending=0;
            int best=-1;
            for(Set m=rows&~paidR;m.any();m.reset(first(m))){
                int i=first(m);
                if((adj[i]&cols&~paidC).none())continue;
                int k=cost((adj[i]&cols)|paidC);
                if(k>b)paidR|=bit(i);
                else{
                    pending|=bit(i);
                    if(k>best){best=k;pivot=i;}
                }
            }
            if(cost(paidR)>a)return false;
            if(cost(pending|paidR)<=a)return true;
            for(Set m=cols&~paidC;m.any();m.reset(first(m))){
                int j=first(m);
                if(cost((transpose[j]&rows)|paidR)>a)paidC|=bit(j);
            }
            if(oldR==paidR && oldC==paidC)break;
        }
        return solve(paidR|bit(pivot),paidC,a,b,fuel)
            || solve(paidR,paidC|(adj[pivot]&cols),a,b,fuel);
    }
};
Set crossing(int choice){
    if(!choice)return 0;
    return prefix(width)<<(cut-choice);
}
long long visits=0;
bool possible(const Board& edges,bool precise,int fuel=-1){
    Board trans{};
    for(int i=0;i<labels;i++)for(Set m=edges[i];m.any();m.reset(first(m)))trans[first(m)]|=bit(i);
    Set left=prefix(cut), right=prefix(labels)^left;
    for(int rc=0;rc<width;rc++)for(int cc=0;cc<width;cc++){
        int a=rowBudget-(rc!=0), b=colBudget-(cc!=0);
        if(a<0||b<0)continue;
        Side side[2]={{edges,trans},{edges,trans}};
        int lb[2][capacity]{};
        for(int s=0;s<2;s++){
            Set area=s?right:left;
            auto& g=side[s];
            g.rows=area&~crossing(rc);g.cols=area&~crossing(cc);
            Set rowClasses[capacity]{},colClasses[capacity]{};
            for(Set m=g.rows;m.any();m.reset(first(m))){
                int i=first(m);
                rowClasses[std::min(b+1,cost(edges[i]&g.cols))]|=bit(i);
            }
            for(Set m=g.cols;m.any();m.reset(first(m))){
                int j=first(m);
                colClasses[std::min(a+1,cost(trans[j]&g.rows))]|=bit(j);
            }
            Set forced=0;
            int dual[capacity]{};
            for(int k=a+1;k>0;k--){
                forced|=colClasses[k];dual[k-1]=cost(forced);
            }
            forced=0;
            for(int k=b+1;k>0;k--){
                forced|=rowClasses[k];
                int v=cost(forced);
                while(v<=a && dual[v]>k-1)++v;
                lb[s][k-1]=v;
            }
        }
        for(int k=0;k<=b;k++)
            for(int h=lb[0][k];h<=a-lb[1][b-k];h++)
                if(!precise || (side[0].solve(0,0,h,k,fuel)&&side[1].solve(0,0,a-h,b-k,fuel)))return true;
    }
    return false;
}
Board full{};
bool visit(std::array<int,3> ids){
    ++visits;
    Board rem=full;
    int split=0;
    for(int t=0;t<3;t++){
        const Node& n=trees[t][ids[t]];
        if(n.size>trees[split][ids[split]].size)split=t;
        for(int i=0;i<labels;i++)rem[i]&=~n.hit[i];
    }
    const Node& n=trees[split][ids[split]];
    // First use only necessary budget bounds. At modest node sizes invoke the
    // complete side solver; any successful internal-node relaxation is split.
    if(!possible(rem,n.size<=256,n.size==1?-1:250))return false;
    if(n.size==1)return true;
    ids[split]=n.left;
    if(visit(ids))return true;
    ids[split]=n.right;
    return visit(ids);
}
// All 256 subgraphs on two 2-by-2 diagonal blocks. Enumerate the
// actual starts of every paid interval, including starts crossing the cut.
void controls(){
    labels=4;cut=2;
    for(width=1;width<=2;width++)for(int graph=0;graph<256;graph++){
        Board edges{};
        int index=0;
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i/2==j/2){
            if(graph&(1<<index))edges[i]|=bit(j);
            index++;
        }
        for(rowBudget=0;rowBudget<=3;rowBudget++)for(colBudget=0;colBudget<=3;colBudget++){
            bool direct=false;
            for(unsigned r=0;r<16;r++)for(unsigned c=0;c<16;c++){
                if(__builtin_popcount(r)>rowBudget || __builtin_popcount(c)>colBudget)continue;
                unsigned rows=width==1?r:r|(r<<1);
                unsigned cols=width==1?c:c|(c<<1);
                bool ok=true;
                for(int i=0;i<4;i++)if(!(rows&(1u<<i)) && (edges[i]&~Set(cols)).any())ok=false;
                direct|=ok;
            }
            assert(possible(edges,true)==direct);
            if(direct)assert(possible(edges,false));
        }
    }
    std::cout<<"8192 strip decision controls passed\n";
}
int main(int argc,char** argv){
    if(argc==2 && std::string(argv[1])=="--test"){controls();return 0;}
    bool lists=argc==2 && std::string(argv[1])=="--lists";
    assert(argc==1 || lists);
    int count;
    std::cin>>labels>>cut>>width>>rowBudget>>colBudget>>count;
    assert(0<width && width<=cut && width<=labels-cut && labels<capacity);
    assert(rowBudget>=0 && rowBudget<labels && colBudget>=0 && colBudget<labels);
    std::vector<Edge> edges(count);
    for(auto &[i,j]:edges){
        std::cin>>i>>j;
        assert(i>=0 && j>=0 && i<labels && j<labels && (i<cut)==(j<cut));
        full[i]|=bit(j);
    }
    std::array<int,3> roots{};
    for(int t=0;t<3;t++){
        int length=count;
        if(lists)std::cin>>length;
        std::vector<Edge> sorted(length);
        for(auto& e:sorted){int i;std::cin>>i;e=edges.at(i);}
        int n;std::cin>>n;assert(n>0);
        std::vector<Edge> ranges(n);
        for(auto &[l,r]:ranges){std::cin>>l>>r;assert(0<=l && l<r && r<=length);}
        roots[t]=build(trees[t],sorted,ranges,0,n);
    }
    assert(std::cin);
    bool found=visit(roots);
    std::cout<<(found?"feasible":"excluded")<<" nodes "<<visits<<"\n";
}
