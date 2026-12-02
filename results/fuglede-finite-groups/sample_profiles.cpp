// Independent catalogue: prescribe D+1 samples and extend by vanishing
// (D+1)-st forward differences, then recover monomial coefficients.
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int prime, degree, height;
vector<int> values, step, inverse_factorial;
int residue(int x) { x %= prime; return x<0 ? x+prime : x; }
void extend(int i, int mass) {
    if (mass>2*prime) return;
    if (i<=degree) {
        for (int v=0; v<=height; ++v) {
            values[i]=v;
            extend(i+1,mass+v);
        }
        return;
    }
    for (int k=i; k<prime; ++k) {
        int sum=0;
        for (int j=0; j<=degree; ++j) sum+=step[j]*values[k-degree-1+j];
        values[k]=residue(sum);
        mass+=values[k];
        if (values[k]>height || mass>2*prime) return;
    }
    if (mass!=2*prime) return;
    vector<int> c(degree+1), differences=values, basis={1};
    for (int j=0; j<=degree; ++j) {
        int a=residue(differences[0]*inverse_factorial[j]);
        for (int k=0; k<=j; ++k) c[k]=residue(c[k]+a*basis[k]);
        for (int k=0; k<degree-j; ++k) differences[k]=differences[k+1]-differences[k];
        basis.push_back(0);
        for (int k=j+1;k>=0;--k) basis[k]=residue((k?basis[k-1]:0)-j*basis[k]);
    }
    int top=degree;
    while(top && !c[top]) --top;
    if (top==0) return;
    for (int a:c) cout<<a<<' ';
    cout<<'\n';
}
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    prime=atoi(argv[1]);degree=atoi(argv[2]);height=atoi(argv[3]);
    if(prime>31 || degree>12 || degree<1 || degree>=prime || height>=prime || height<0) return 2;
    values.resize(prime);
    int choose=1, fact=1;
    for(int j=0;j<=degree;++j) {
        step.push_back(residue(((degree-j)%2 ? -1:1)*choose));
        choose=choose*(degree+1-j)/(j+1);
        if(j) fact=residue(fact*j);
        int inv=1;
        while(inv<prime && residue(inv*fact)!=1) ++inv;
        inverse_factorial.push_back(inv);
    }
    extend(0,0);
}
