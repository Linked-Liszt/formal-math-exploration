"""Two independent stresses on the incidence and relative-chart arguments."""
from collections import Counter
from itertools import combinations
from random import Random
from geometry import dot, field, grid, normals, profiles, row_data, explicit_grid

def incidence():
    rng=Random(104117)
    # Check the factor-line bound for actual degree-ten curves with repeated
    # factors, ten distinct concurrent factors, and arbitrary rational factors.
    lines=[{d for d in normals if dot(d,n)%13==0} for n in normals]
    for choices in [[0]*10,list(range(10))]+[rng.sample(range(183),10) for _ in range(30)]:
        zeros=set.union(*(lines[j] for j in choices))
        for keep in (zeros,set(rng.sample(sorted(zeros),len(zeros)//2))):
            ns=[len(line & keep) for line in lines]
            assert all(n<=10 or j in choices for j,n in enumerate(ns))
            lo,hi=min(ns),max(ns)
            if lo<=10<=hi:
                assert sum((n-lo)*(n-10) for n in ns)<=len(set(choices))*(hi-lo)*(hi-10)
    rows,R=row_data()
    # An actual 8-point, 8-slope, line-height-three slice (from row shapes).
    s,xs=rows[0]
    def extend(pts):
        if len(pts)==8: return pts
        x=xs[len(pts)]
        for z in field if pts else [0]:
            cand=pts+[(x,z)]
            cs=profiles(cand,13)
            if any(max(c.values())>3 or i not in R and max(c.values())>1 for i,c in enumerate(cs)):
                continue
            found=extend(cand)
            if found: return found
    boundary=extend([])
    for pts in [boundary]+[rng.sample(grid,8) for _ in range(256)]:
        cs=profiles(pts,13)
        height=max(max(c.values()) for c in cs)
        count=sum(len(c)<8 for c in cs)
        assert height>5 or count>=6
        assert height>3 or count>=8
        if pts==boundary: assert count==8 and height==3

def relative_chart():
    # The primal chart is (x,s,h). A general dual chart with both heavy
    # directions prescribed has columns (C,e,0), (D,f,W), (0,V,0).
    rng=Random(22)
    q=explicit_grid()
    Q={((x-10)*7%13,((y-10)-10*(x-10))*7%13) for x,y in q}
    R=row_data()[1]
    for _ in range(1200):
        C,W,V=[rng.randrange(1,13) for i in range(3)]
        e,D,f=[rng.randrange(13) for i in range(3)]
        dx=rng.randrange(1,13)
        dh=rng.randrange(13)
        coords=[]
        for u,t in Q:
            k=rng.randrange(13)
            beta=(C*u+D*t,e*u+f*t+V*k,W*t)
            coords.append(dot((dx,0,dh),beta)%13)
        r=(D*dx+W*dh)*pow(C*dx,-1,13)%13
        assert (max(Counter(coords).values())==3)==(r in R)
    print('1200 chart/row comparisons passed')

if __name__=='__main__':
    incidence()
    relative_chart()
