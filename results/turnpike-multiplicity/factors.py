"""Binary multiples shared by a prescribed family of reciprocal switches."""

def mul(a,b):
    p = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            p[i+j] += x*y
    return tuple(p)

def orientations(factors):
    polys = {(1,)}
    for f in factors:
        polys = {mul(p,q) for p in polys for q in (f,f[::-1])}
    return sorted(polys)

def tri(scale, negative=1,degree=3):
    f=[0]*(scale*degree+1)
    f[0]=f[-1]=1
    f[negative*scale]=-1
    return tuple(f)

def atoms(factors, limit, degree):
    polys=orientations(factors)
    d=len(polys[0])-1
    count=len(polys)
    zero=(0,)*(count*d)
    def visit(state,spent,cofactor):
        now=state[::d]
        for q in range(-min(now),2-max(now)):
            if not cofactor and q==0: continue
            cost=spent+sum(now)+q*count
            if cost>limit*count: continue
            tail=tuple((state[i*d+j+1] if j+1<d else 0)+q*p[j+1]
                       for i,p in enumerate(polys) for j in range(d))
            path=cofactor+(q,)
            if tail==zero:
                yield tuple(path[:len(path)-d])
            elif len(path)<=degree:
                yield from visit(tail,cost,path)
    yield from visit(zero,0,())

if __name__ == '__main__':
    from itertools import combinations
    filters=[tri(1,i,d) for d in range(3,14) for i in range(1,(d+1)//2)]
    minimum=14
    for f in combinations(filters,2):
        for c in atoms(f,minimum-1,100):
            if c==c[::-1]:continue
            polynomials=orientations(f+(c,))
            if len(polynomials)==8:minimum=min(minimum,sum(polynomials[0]))
    assert minimum==13
    print('Least eight-orientation atomic output weight in this filter search:',minimum)
