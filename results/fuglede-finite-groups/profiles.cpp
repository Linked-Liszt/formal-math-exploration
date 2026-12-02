// Enumerate centered nonconstant plane profiles by their coefficients.
// Arguments p, maximum degree (<p); output coefficients in ascending order.
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
void generate(int p, int degree, int next, vector<int>& c) {
    if (next >= 0) {
        int limit = next == degree-1 ? 1 : p;
        for (int a = (next == degree); a < limit; ++a) {
            c[next] = a;
            generate(p,degree,next-1,c);
        }
        return;
    }
    int total = 0;
    for (int x=0; x<p; ++x) {
        int value=0;
        for (int j=degree; j>=0; --j) value=(value*x+c[j])%p;
        total+=value;
        if (total>2*p) return;
    }
    if (total==2*p) {
        for (int a:c) cout<<a<<' ';
        cout<<'\n';
    }
}
int main(int argc,char** argv) {
    if (argc!=3) return 2;
    int p=stoi(argv[1]), maxd=stoi(argv[2]);
    if (p<3 || p>1000 || maxd<1 || maxd>=p) return 2;
    for (int d=1; d<=maxd; ++d) {
        vector<int> c(d+1);
        generate(p,d,d,c);
    }
}
