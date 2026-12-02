"""All ordered time-domain entries at degrees 1,2,3, in exact arithmetic."""
from fractions import Fraction
from itertools import product, permutations
from math import prod

def moments(signals,weights):
    p = len(signals[0])
    return [sum(w*prod(x[(a+j)%p] for j in index) for x,w in zip(signals,weights)
                for a in range(p))/p for r in (1,2,3) for index in product(range(p),repeat=r)]

def same_orbit(xs,ys,ws):
    def shifts(x):
        return [x[s:]+x[:s] for s in range(len(x))]
    return any(all(ws[i]==ws[j] and ys[j] in shifts(xs[i]) for i,j in enumerate(order))
               for order in permutations(range(len(xs))))

def run():
    xs = [(0,1,3),(1,7,3)]
    ys = [(0,3,1),(1,3,7)]
    ws = [Fraction(8,9),Fraction(1,9)]
    data = moments(xs,ws)
    assert len(data) == 39 and data == moments(ys,ws)
    assert not same_orbit(xs,ys,ws)
    assert data != moments([ys[0],xs[1]],ws)
    # z = x0+x1*w+x2*w² = a+b*w, w²=-1-w.
    def cube(x):
        a,b = x[0]-x[2],x[1]-x[2]
        return a**3-3*a*b*b+b**3, 3*a*b*(a-b)
    (a,b),(c,d) = map(cube,xs)
    assert a*d-b*c != 0 and sum(xs[0]) != sum(xs[1])
    print('39 entries agree, distinct orbits; Fourier cubes:',(a,b),(c,d))
if __name__ == '__main__':
    run()
