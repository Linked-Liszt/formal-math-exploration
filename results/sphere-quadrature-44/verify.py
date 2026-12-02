"""Exact algebraic certificate, typically a few seconds, under 150 MiB.
Use --digits 30 to print the full 48-row rule at any requested precision.
"""
import argparse
from itertools import permutations, product
from math import prod
import sympy as S

Q = S.Rational
z, t = S.symbols('z t')
p, q, r = S.symbols('p q r')  # squared coordinates
X, Y = p*q + q*r + r*p, p*q*r
basis = (S.Integer(1), X, Y, X**2, X*Y)


def integrate(f):
    return sum(c * prod(S.factorial2(2*n-1) for n in exponents)
               / S.factorial2(2*sum(exponents)+1)
               for exponents, c in S.Poly(f, p, q, r).terms())


mass, mean, mean_y, second, mixed = map(integrate, basis)
assert (mass, mean, mean_y, second, mixed) == (1, Q(1,5), Q(1,105), Q(1,21), Q(1,385))
variance = second - mean**2
slope = (mixed-mean*mean_y)/variance
line = mean_y + slope*(t-mean)
assert S.expand(line) == t/11-Q(2,231)

# Delsarte-Yudin certificate for the unrestricted lower bound.
coeff = [10003,25490,42946,47863,57292,53803,54875,47572,40611,
         31268,18739,11948,0,0,-5564,-1687,-2640]
kernel = S.Poly(sum(c*S.legendre(l,z) for l,c in enumerate(coeff)),z)
assert kernel.eval(1) == sum(coeff) > 43*coeff[0]
assert max(coeff[12:])<=0 and kernel.count_roots(-1,1)==0

# A single orbit cannot reproduce this variance. The following are all
# possible sizes between 44 and 49 under rotations, or with inversion.
assert variance > 0
def orbit_counts(generic):
    return {6*a+8*b+12*c+24*j+48*k for a,b,c in product(range(2),repeat=3)
            for j in range(3) for k in range(generic+1)} & set(range(44,50))
assert orbit_counts(0) == orbit_counts(1) == {44,48}
u, v = Q(1,3), Q(1,4)
A = second-(u+v)*mean+u*v
B = mixed-u*mean_y
C = mean_y-Q(4,9)*(mean-v)
x44 = u+(B-Q(4,9)*A)/C
y44 = (x44-v)*B/A

def discriminant(x,y):
    return x*x-4*x**3-4*y-27*y*y+18*x*y
assert discriminant(x44,y44) == -Q(22784,5490375)

# Two 24-point rotation orbits: use t for the smaller X.
other = mean+variance/(mean-t)
H = line*discriminant(t,line)  # square of the odd invariant
balance = S.factor((other-mean)**2*H - (mean-t)**2*H.subs(t,other))
poly = 12705*t**2-4970*t+389
assert S.cancel(balance + 32*(105*t**2-42*t+5)*poly/(45299486925*(5*t-1)**2)) == 0
assert S.discriminant(105*t**2-42*t+5,t) < 0
low, high = S.solve(poly,t)
assert low < mean < high
assert S.simplify(other.subs(t,low)-high) == 0
weights = [(high-mean)/(high-low)/24, (mean-low)/(high-low)/24]
published = [(44035 + sign*4*S.sqrt(308245))/2113680 for sign in (-1,1)]
assert all(S.simplify(a-b)==0 for a,b in zip(weights,published))
assert all(w > 0 for w in weights)
assert all(H.subs(t,a).expand() > 0 for a in (low,high))

# Exact ordered algebraic squared coordinates. Eliminate the quadratic
# invariant t, then isolate its six roots over Q. Classify each root by
# the sign change of the appropriate cubic at its rational interval ends.
cubic = z**3-z**2+t*z-line
sextic = S.Poly(S.resultant(poly,cubic,t), z).clear_denoms()[1]
intervals = sextic.intervals(eps=Q(1,10000))
assert len(intervals)==6 and all(0 < l < h < 1 and m==1 for (l,h),m in intervals)
generators=[]
for a,orientation in ((low,1),(high,-1)):
    f=cubic.subs(t,a)
    roots=[S.CRootOf(sextic.as_expr(),j) for j,((l,h),_) in enumerate(intervals)
           if S.sign(f.subs(z,l))*S.sign(f.subs(z,h)) == -1]
    assert len(roots)==3
    x,y,zcoord=map(S.sqrt,roots)
    generators.append((orientation*x,y,zcoord))


def rule():
    """Yield exact Cartesian coordinates and normalized per-node weights."""
    for point,w in zip(generators,weights):
        for perm in permutations(range(3)):
            parity=(-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
            for signs in product((-1,1),repeat=3):
                if prod(signs)*parity == 1:
                    yield tuple(signs[i]*point[perm[i]] for i in range(3)), w


# Independent 50-node upper bound under the full group.
fixed=[(1,0,0),(Q(1,3),)*3,(Q(1,2),Q(1,2),0),(Q(1,11),Q(1,11),Q(9,11))]
matrix=S.Matrix([[f.subs(dict(zip((p,q,r),node))) for node in fixed] for f in basis])
full_masses=S.linsolve((matrix,S.Matrix(list(map(integrate,basis))))).args[0]
assert all(w>0 for w in full_masses)

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--digits',type=int)
    digits=parser.parse_args().digits
    assert len(list(rule()))==48
    print('Exact 44 exclusion and 48 rotation rule checked. Full 50 orbit masses:',full_masses)
    if digits:
        for point,w in rule():
            print(*(v.evalf(digits) for v in (*point,w)))
