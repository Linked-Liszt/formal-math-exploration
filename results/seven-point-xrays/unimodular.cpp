// Pappus hexagons for the three barycentric coordinate sources. No heap table.
// In one chamber write lattice coordinates as (x/c,y/c) with x,y>0,
// d=x+y-c>0, c=+1 or -1. A site corresponds to the pair (x/d,y/d).
#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
using I = long long;
struct Fraction {
    I a,b;
    Fraction(I x,I y) { I g=std::gcd(x,y); a=x/g; b=y/g; }
    bool operator==(Fraction f) const { return a==f.a && b==f.b; }
};
struct Pt { I x,y; };
bool lattice(Fraction u,Fraction v,I c,I limit,Pt &out) {
    I z=u.a*v.b+v.a*u.b-u.b*v.b;
    if(!z) return false;
    I numerator=c*u.b*v.b;
    if(numerator%z) return false;
    I d=numerator/z;
    if(d<=0 || d>limit || d%u.b || d%v.b) return false;
    out={d/u.b*u.a,d/v.b*v.a};
    return true;
}
I turn(Pt a,Pt b,Pt q) {
    return (b.x-a.x)*(q.y-a.y)-(b.y-a.y)*(q.x-a.x);
}
bool extreme(const std::array<Pt,6> &v) {
    for(int i=0;i<6;i++) {
        bool support=false;
        for(int j=0;j<6;j++) if(i!=j) {
            bool left=true;
            for(int k=0;k<6;k++) if(k!=i && k!=j && turn(v[i],v[j],v[k])<=0) left=false;
            support |= left;
        }
        if(!support) return false;
    }
    return true;
}
bool search(int limit,I c) {
    for(I s=2;s<=(limit+c)/2;s++) for(I p=1;p<s;p++) {
        I q=s-p;
        if(std::gcd(p,q)!=1) continue;
        for(I k=2;k*s-c<=limit;k++) for(I h=1;h<k;h++) {
            Fraction u1(p*h,s*h-c),v1(q*k,s*k-c);
            Fraction u2(p*k,s*k-c),v2(q*h,s*h-c);
            // Anchor the search on u1 with largest denominator. Node exchange
            // and coordinate exchange preserve the sought six-site pattern.
            if(std::max(u2.b,v2.b)>std::max(u1.b,v1.b)){
                std::swap(u1,u2); std::swap(v1,v2);
            }
            if(v1.b>u1.b){std::swap(u1,v1);std::swap(u2,v2);}
            for(I t=1;t*u1.b<=limit;t++) {
                I x=t*u1.a, y=t*(u1.b-u1.a)+c;
                if(y<=0) continue;
                Fraction v3(y,t*u1.b);
                if(v3==v1 || v3==v2) continue;
                // The common product u_i*v_i determines u3. Derive it
                // from the other site on the ray (x,y), avoiding triple products.
                I den=v1.a*(x+y)-y*v1.b, num=c*v1.a;
                if(!den || (num*x)%den || (num*y)%den) continue;
                Pt mate{num*x/den,num*y/den};
                I d=mate.x+mate.y-c;
                if(mate.x<=0 || mate.y<=0 || d<=0 || d>limit) continue;
                Fraction u3(mate.x,d);
                std::array<Pt,6> v;
                if(lattice(u1,v2,c,limit,v[0]) && lattice(u2,v3,c,limit,v[1])
                  && lattice(u3,v1,c,limit,v[2]) && lattice(u2,v1,c,limit,v[3])
                  && lattice(u3,v2,c,limit,v[4]) && lattice(u1,v3,c,limit,v[5])
                  && extreme(v)) {
                    for(Pt z:v) std::cout<<z.x*c<<' '<<z.y*c<<'\n';
                    return true;
                }
            }
        }
    }
    return false;
}
int main(int argc,char**argv) {
    int n=argc==2?std::atoi(argv[1]):0;
    if(n<2 || n>20000) return 1;
    for(I c:{1,-1}) if(search(n,c)) return 0;
    std::cout<<"no such convex-position hexagon, denominator <= "<<n<<"\n";
}
