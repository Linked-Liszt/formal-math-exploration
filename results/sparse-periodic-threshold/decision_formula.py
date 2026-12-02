"""An exact real-closed-field sentence for a single ordered support pair.

Emit SMT-LIB. SAT means ambiguity is genericity-destroying in the specified
topology. A complete RCF quantifier eliminator decides the sentence. Backends
may be impractical or return unknown. The finite table uses cheaper tests.
"""
from itertools import product
import argparse
import z3 as z
from reference.recovery import checked


def variables(prefix,n):
    return [z.Real(f'{prefix}{i}') for i in range(n)]


def exists(v,body):
    return z.Exists(v,body) if v else body


def forall(v,body):
    return z.ForAll(v,body) if v else body


def norm(v):
    return sum(t*t for t in v)


def formula(n,s,t,field):
    s,t=checked(n,s),checked(n,t)
    if field not in ('real','complex','holomorphic'):
        raise ValueError('Invalid field.')
    if not s or not t:
        return z.BoolVal(False)
    width=1 if field=='real' else 2
    d=width*len(s)
    x=variables('x',d)
    y=variables('y',width*len(t))
    def dense(sites,weights):
        v=[(0,0)]*n
        for j,i in enumerate(sites):
            v[i]=(weights[width*j],0 if width==1 else weights[width*j+1])
        return v
    X,Y=dense(s,x),dense(t,y)

    def inner(a,b):
        return (sum(u*w+v*l for (u,v),(w,l) in zip(a,b)),
                sum(v*w-u*l for (u,v),(w,l) in zip(a,b)))
    def cor(v):
        return [entry for h in range(n) for entry in inner(v,v[h:]+v[:h])]
    eq=[a==b for a,b in zip(cor(X),cor(Y))]
    nonzero=[norm(X[i])>0 for i in s]
    far=[]
    for a,e in product(range(n),(1,-1)):
        g=[(X[(a+e*j)%n][0],e*X[(a+e*j)%n][1]) for j in range(n)]
        far.append(norm(inner(g,Y)) < norm(x)**2)
    collision=z.And(*eq,*nonzero,*far)
    center=variables('b',d)
    radius=z.Real('rad')
    if field!='holomorphic':
        inside=norm([a-b for a,b in zip(x,center)])<radius**2
        return exists(center+[radius],z.And(radius>0,forall(x,z.Implies(inside,exists(y,collision)))))

    k=len(s)
    basis=[variables(f'v{j}_',d) for j in range(k)]
    a,b=variables('ar',k),variables('ai',k)
    lin=[]
    for i in range(k):
        lin.extend([sum(a[j]*basis[j][2*i]-b[j]*basis[j][2*i+1] for j in range(k)),
                    sum(b[j]*basis[j][2*i]+a[j]*basis[j][2*i+1] for j in range(k))])
    independent=forall(a+b,z.Implies(norm(lin)==0,norm(a+b)==0))
    coeff=variables('c',k)
    direction=[sum(c*v[i] for c,v in zip(coeff,basis)) for i in range(d)]
    eps,scale=z.Reals('eps scale')
    deviation=[xi-bi-scale*vi for xi,bi,vi in zip(x,center,direction)]
    near=exists([scale]+x+y,z.And(scale>0,scale<radius,
                                   norm(deviation)<(eps*scale)**2,collision))
    tangent=forall(coeff+[eps,radius],z.Implies(z.And(eps>0,radius>0),near))
    return exists(center+[v for row in basis for v in row],z.And(independent,tangent))


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('period',type=int)
    ap.add_argument('source',help='comma-separated sites')
    ap.add_argument('target',help='comma-separated sites')
    ap.add_argument('--field',choices=['real','complex','holomorphic'],default='real')
    args=ap.parse_args()
    parse=lambda v: tuple(map(int,v.split(','))) if v else ()
    solver=z.Solver()
    solver.add(formula(args.period,parse(args.source),parse(args.target),args.field))
    print(solver.to_smt2())
