"""Exact directional moment polynomials on a unisolvent grid, and CEHV control."""
from itertools import product
from fractions import Fraction

def directional(pair, t):
    totals=[0,0,0]
    for x,w in zip(pair,(8,1)):
        for shift in (x,x[1:]+x[:1],x[2:]+x[:2]):
            u=sum(a*b for a,b in zip(t,shift))
            for k in (1,2,3):
                totals[k-1]+=w*u**k
    return totals  # multiplied by 27
x,y=(0,1,3),(1,7,3)
r,s=(0,3,1),(1,3,7)
grid=list(product(range(4), repeat=3))
assert all(directional((x,y),t)==directional((r,s),t) for t in grid)
assert any(directional((x,y),t)!=directional((r,y),t) for t in grid)
assert r not in [x,x[1:]+x[:1],x[2:]+x[:2]] and sum(x)!=sum(y)
# Use the exact real coordinates z=(a+i sqrt(3)b)/2. The imaginary
# part of (2z)^3 is 3 sqrt(3)(a^2 b-b^3).
def cubic(x):
    a,b=2*x[0]-x[1]-x[2],x[1]-x[2]
    return a**3-9*a*b*b,3*(a*a*b-b**3)
A,B=cubic(x),cubic(y)
assert A[0]*B[1]!=A[1]*B[0]
print('directional moments agree; cubic vectors:',A,B)

# Test the four intensities directly on Gaussian integer vectors.
def readout(x,y,imaginary):
    a,b=x
    c,d=y
    # phi*vector for the fourth frame vector is x-iy or x-y.
    e,f=(a+d,b-c) if imaginary else (a-c,b-d)
    return [a*a+b*b,c*c+d*d,(a+c)**2+(b+d)**2,e*e+f*f]
for a,b,c,d in product(range(-2,3),repeat=4):
    m,n,t,u=readout((a,b),(c,d),True)
    assert Fraction(t-m-n,2)==a*c+b*d
    assert Fraction(m+n-u,2)==b*c-a*d
positive=readout((1,0),(0,1),True)
negative=readout((1,0),(0,-1),True)
assert positive!=negative
assert readout((1,0),(0,1),False)==readout((1,0),(0,-1),False)==[1,1,2,2]
print('frame separates conjugates:',positive,negative)
