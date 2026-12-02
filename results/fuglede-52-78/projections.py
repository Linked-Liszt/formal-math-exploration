"""Enumerate Boolean mass-78 quotients with exactly 3 or 4 special slopes."""
from functools import cache
from itertools import combinations, product
from math import prod

P=13
BAD_MASKS=((10,11,12),(7,10,11,12),(8,10,11,12),(9,10,11,12))

@cache
def profiles(a,b,c):
    values=tuple((a*x*x+b*x+c)%P for x in range(P))
    deficit=78-sum(values)
    if deficit<0 or deficit%P:
        return ()
    zeros=[i for i,v in enumerate(values) if not v]
    return tuple(tuple(P if i in lifts else v for i,v in enumerate(values))
                 for lifts in combinations(zeros,deficit//P))

def profile_tuples(slopes):
    L=len(slopes)
    weights=[pow(prod(s-t for t in slopes if s!=t),-1,P) for s in slopes]
    for lead in range(P) if L==4 else (0,):
        quadratic=[lead*w%P for w in weights]
        # If quadratics occur, translating the origin kills all linear terms.
        # Otherwise solve the linear coefficient moment equations directly.
        params=[(0,0)] if lead else product(range(P),range(P) if L==4 else (0,))
        for h,k in params:
            linear=[w*(h+k*s)%P for w,s in zip(weights,slopes)]
            if not lead and not all(linear):
                continue
            domains=[range(P) if lead or i>=2 else (0,) for i in range(L-1)]
            for prefix in product(*domains):
                constants=prefix+((6*(L-1)-sum(prefix))%P,)
                yield from product(*(profiles(*cs) for cs in zip(quadratic,linear,constants)))

def grids(slopes):
    arguments=[tuple((y-s*x)%P for s in slopes) for x,y in product(range(P),repeat=2)]
    offset=6*(len(slopes)-1)
    for rows in profile_tuples(slopes):
        grid=[]
        for indices in arguments:
            n=sum(row[i] for row,i in zip(rows,indices))-offset
            if n not in (0,P):
                break
            grid.append(n//P)
        else:
            assert sum(grid)==78
            yield tuple(grid)

def section(grid,s,t):
    return tuple(i for i in range(P)
                 if grid[P*t+i if s==P else P*i+(s*i+t)%P])

def audit(grid,bad,eligible):
    good=set(range(P+1))-set(bad)
    for s in good:
        sections=[section(grid,s,t) for t in range(P)]
        assert all(len(row)==6 for row in sections)
        assert any(row not in eligible for row in sections)
    profiles_=tuple(tuple(len(section(grid,s,t)) for t in range(P)) for s in bad)
    heights=sorted(max(row) for row in profiles_)
    assert heights==([12]*3 if len(bad)==3 else [10,10,10,12])
    for row in profiles_:
        if max(row)>=11:
            if len(bad)==3:
                assert sorted(row)==list(range(P))
            else:
                assert sorted(row)==[0,1,1,3,3,4,4,9,9,10,10,12,12]
