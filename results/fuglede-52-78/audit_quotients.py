"""Independent quotient reconstruction from two parallel sample rows.

Use only the degree bound and elementary line counts. No nullspace weights
or simultaneous-centering formula enters the enumeration.
"""
from collections import defaultdict
from itertools import combinations, product
from projections import BAD_MASKS, grids

P=13

def audit(mask,height,boolean):
    L=len(mask)
    base=6*(L-1)
    forms=defaultdict(list)
    anchored=[]
    for a,b,c in product(range(P) if L==4 else (0,),range(P),range(P)):
        if not (a or b):
            continue
        residue=tuple((a*x*x+b*x+c)%P for x in range(P))
        gap=78-sum(residue)
        if gap<0 or max(residue)>height or gap%P:
            continue
        if gap and height<P:
            continue
        zeros=[i for i,v in enumerate(residue) if v==0]
        for lift in combinations(zeros,gap//P):
            forms[residue].append(tuple(P if i in lift else v for i,v in enumerate(residue)))
        if residue in forms and ((a and not b) or (not a and not c)):
            anchored.append(residue)
    arguments=[tuple((y-s*x)%P for s in mask) for x,y in product(range(P),repeat=2)]
    def finish(coefficients):
        if not all(v in forms for v in coefficients):
            return
        for actual in product(*(forms[v] for v in coefficients)):
            grid=[]
            for indices in arguments:
                n=sum(r[i] for r,i in zip(actual,indices))-base
                if n%P or not 0<=n<=P*(1 if boolean else 6):
                    break
                grid.append(n//P)
            else:
                yield tuple(grid)
    for g,h in product(anchored,repeat=2):
        total=tuple((base-x-y)%P for x,y in zip(g,h))
        if L==3:
            yield from finish((g,h,total))
            continue
        # y and the intercept on the fourth slope coincide at x=0.
        # At x=1 substitute y=t+s4. Subtracting gives a cyclic recurrence
        # for the third profile, leaving exactly one unknown additive constant.
        d=(mask[3]-mask[2])%P
        third=[0]*P
        t=0
        for _ in range(P-1):
            u=(t+d)%P
            third[u]=(third[t]+g[t]+h[t]-g[(t+mask[3]-mask[0])%P]
                      -h[(t+mask[3]-mask[1])%P])%P
            t=u
        for shift in range(P):
            r=tuple((v+shift)%P for v in third)
            if r in forms:
                yield from finish((g,h,r,tuple((v-w)%P for v,w in zip(total,r))))

if __name__=='__main__':
    for mask in BAD_MASKS:
        observed=set(audit(mask,13,True))
        assert observed==set(grids(mask))
        assert not list(audit(mask,10,False))
        print(mask,len(observed),'identical grids; no height-ten multiset')
