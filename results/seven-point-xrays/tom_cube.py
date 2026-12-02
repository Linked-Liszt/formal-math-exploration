"""All binary switches admissible by the direction polynomials in a span-six cube."""
from collections import Counter
from itertools import permutations,product
from tom3 import systems


def canonical(vs):
    def sign(v):
        return max(v,tuple(-x for x in v))
    return min(tuple(sorted(sign(tuple(s[i]*v[j] for i,j in enumerate(axes))) for v in vs))
               for axes in permutations(range(3)) for s in product((1,-1),repeat=3))


def add(v,w):
    return tuple(a+b for a,b in zip(v,w))


def polynomial(vs):
    h={(0,0,0):1}
    for v in vs:
        g=Counter(h)
        for t,b in h.items(): g[add(t,v)]-=b
        h={t:b for t,b in g.items() if b}
    return h


def switches(vs,d):
    h=polynomial(vs)
    first=min(h)
    # Translate the quotient into the nonnegative box using coordinate minima.
    slack=[d-sum(abs(v[i]) for v in vs) for i in range(3)]
    shifts=list(product(*(range(s+1) for s in slack)))
    def extend(i,f):
        if i==len(shifts):
            if any(f.values()) and all(abs(b)<=1 for b in f.values()): yield f
            return
        t=shifts[i]
        lead=add(first,t)
        for value in (-1,0,1):
            a=(value-f[lead])*h[first] # leading coefficient is a unit
            g=f.copy()
            for v,b in h.items(): g[add(v,t)]+=a*b
            yield from extend(i+1,g)
    assert abs(h[first])==1
    yield from extend(0,Counter())


def main():
    allsets=list(systems(6))
    cases={canonical(s) for s in allsets}
    binary=sum(1 for vs in cases for _ in switches(vs,6))
    print(len(allsets),'width-feasible direction sets,',len(cases),'cube symmetry classes,',
          binary,'nonzero binary differences')
    assert binary==0


if __name__=='__main__': main()
