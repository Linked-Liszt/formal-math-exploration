"""Appendix A, read in drawing order TL,TR,ML,MR,BL,BR,centre,ul,ur,ll,lr."""
from fractions import Fraction
from math import prod

def move(x, fix):
    a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q = x
    variables = dict(zip("abcdefghijklmnopq", x))
    def terms(words):
        return sum(prod(variables[t] for t in word) for word in words.split())
    alpha = terms("gmn gmq gnq mnq")
    beta = terms("abq agq ahq anq bgq blq bmq ghq glq hlq hmq lnq")
    gamma = terms("deghlq dghjlq dghklq eghilq eghjlq ghijlq ghiklq")
    gamma += terms("ghjklq" if fix else "ghijklq")
    delta = terms("dghlpq ghilpq eghloq ghkloq ghjloq ghjlpq ghlopq")
    s = alpha + beta
    u,v = alpha + terms("bmq hmq"), alpha + terms("anq lnq")
    y,z = gamma + terms("dghlpq ghilpq"), gamma + terms("eghloq ghkloq")
    t = i*j*k*s
    den = t + gamma + delta
    cc = h*j*k*terms("abq agq bgq blq bmq") - terms("deghlq dghjlq dghklq dghlpq eghjlq")
    ff = i*j*l*terms("abq agq ahq anq bgq") - terms("deghlq dghjlq eghilq eghjlq eghloq")
    return [a*u/s,b*v/s,c+cc/(j*k*s),d+d*y/t,e+e*z/t,f+ff/(i*j*s),
            u*v/(m*n*s),h*v/s,i+y/(j*k*s),(t+y)*(t+z)/(i*k*s*den),
            k+k*z/t,l*u/s,u/(g*n),v/(g*m),o*(t+y)/den,p*(t+z)/den,
            h*g*j*l*o*p*q/den]

def response(x, upper):
    edges = [(6,10),(6,9),(6,2),(6,7),(6,8),(6,3),(9,10),(2,9),
             (2,7),(7,8),(8,3),(3,10),(10,5),(9,4),(0,7),(1,8),
             (0,1) if upper else (4,5)]
    # Eliminate a single vertex at a time: each pair of neighbours
    # gains the product of its two incident weights divided by their sum.
    w = [[0]*11 for _ in range(11)]
    for (a,b),c in zip(edges,x):
        w[a][b] = w[b][a] = c
    for r in (10,9,8,7):
        total = sum(w[r][:r])
        for a in range(r):
            for b in range(a):
                w[a][b] += w[a][r]*w[b][r]/total
                w[b][a] = w[a][b]
    return [[-w[a][b] if a!=b else sum(w[a][:7]) for b in range(7)] for a in range(7)]

if __name__ == '__main__':
    x = [Fraction(1)]*17
    x[8] = 2*x[8]
    left = response(x,False)
    wrong = response(move(x,False),True)
    assert min(move(x,False))>0
    print([(a,b,left[a][b],wrong[a][b]) for a in range(7) for b in range(a)
           if left[a][b]==Fraction(-1,19)])
    assert left!=wrong and left==response(move(x,True),True)
    from random import Random
    random = Random(181201517)
    totals = [[0,0],[0,0]]
    for x in [[Fraction(random.randrange(1,4)) for _ in range(17)] for _ in range(100)]:
        before = response(x, False)
        for fix in (False,True):
            converted = move(x,fix)
            if min(converted)>0:
                totals[fix][0] += 1
                totals[fix][1] += before==response(converted,True)
    assert totals==[[92,27],[92,92]]
    print('positive and equal:',totals)
