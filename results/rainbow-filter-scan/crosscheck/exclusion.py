"""Interval exclusion with integer rectangular projection hulls (expanded line list)."""
from itertools import product
from math import isqrt
from fractions import Fraction

C = Fraction(619921, 356680)
S = 10**7
L, H = int(S*C/12)+1, int(S*C/5)
assert 12/C < 7
rows = []
for f in product(range(-6, 7), repeat=3):
    q = sum(v*v for v in f)
    if f <= (0,0,0) or C*C*q > 144 or len({v%2 for v in f}) != 1:
        continue
    if f[0]%2 or sum(f)%4 == 0 or all(f):
        rows.append((*f, q, isqrt(q*S*S)+1))


def abs_bounds(a,b):
    return max(0,a,-b), max(abs(a),abs(b))


def norm_bounds(coords):
    low, high = zip(*(abs_bounds(a,b) for a,b in coords))
    return isqrt(sum(t*t for t in low)*S*S), 1+isqrt(sum(t*t for t in high)*S*S)


def numerator(coeffs, boxes):
    lo = hi = 0
    for f, (a,b) in zip(coeffs,boxes):
        x,y = f*a,f*b
        lo += min(x,y)
        hi += max(x,y)
    return abs_bounds(lo,hi)


def ceildiv(x,y):
    return -(-x//y)


def midpoint_rows(n,i,j):
    box = [(n,n),(i-1,i+1),(j-1,j+1)]
    nl,nh = norm_bounds(box)
    for x,y,z,q,rootq in rows:
        f = (x,y,z)
        al,ah = numerator(f,box)
        # All intervals are in S*(C/E). Account for midpoint acceleration.
        acc = ceildiv(46**2*rootq,2*1000**2*q)
        lo,hi = al*S*S//(nh*q)-acc, ceildiv(ah*S*S,nl*q)+acc
        free = ceildiv(46*rootq,1000*q)
        if hi+free >= L and lo-free <= H:
            yield f,q,lo,hi,free


def misses(n,i,j,N,k,swap,base):
    # Rectangular hull of (-y-z*t,1,t) or (-y*t-z,t,1), scaled by n*N.
    a,b = (j,i) if swap else (i,j)
    cross = [(b+db)*(k+dk) for db,dk in product((-1,1),repeat=2)]
    box = [(-(a+1)*N-max(cross),-(a-1)*N-min(cross)),
           (n*N,n*N), (n*(k-1),n*(k+1))]
    if swap:
        box[1],box[2] = box[2],box[1]
    nl,_ = norm_bounds(box)
    bands = []
    for f,q,lo,hi,free in base:
        _,ah = numerator(f,box)
        drift = min(free,ceildiv(46*ah*S*S,1000*nl*q))
        bands.append((lo-drift,hi+drift))
    edge = L
    for a,b in sorted(bands):
        if a > edge:
            break
        edge = max(edge,b)
    return edge < H


def main():
    stack = [(2,1,1,1,0,s,None) for s in (False,True)]
    visited = leaves = max_n = max_N = 0
    while stack:
        n,i,j,N,k,s,base = stack.pop()
        if j-1 > i+1:
            continue
        visited += 1
        max_n, max_N = max(max_n,n), max(max_N,N)
        if base is None:
            base = list(midpoint_rows(n,i,j))
        if misses(n,i,j,N,k,s,base):
            leaves += 1
        elif n > 24*N:
            stack.extend((n,i,j,2*N,2*k+d,s,base) for d in (-1,1))
        else:
            assert n < 2**18
            stack.extend((2*n,2*i+d,2*j+e,N,k,s,None)
                         for d,e in product((-1,1),repeat=2))
    print(len(rows), "reflection pairs;", visited, "boxes;", leaves,
          "excluded leaves; max denominators", max_n, max_N)


if __name__ == "__main__":
    main()
