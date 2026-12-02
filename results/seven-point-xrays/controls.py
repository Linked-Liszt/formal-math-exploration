"""Published two-source coordinates and projective collinear controls."""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from verify import hull,scan,det,verify
from classify import fill


def projective_six():
    # Order-six rotation and reflection in oblique triangular-lattice coordinates.
    rot=lambda x,y:(-y,x+y)
    a=(2,1)
    b=(1,2)
    red,blue,dirs=[],[],[]
    for k in range(6):
        red.append(a);blue.append(b)
        a,b=rot(*a),rot(*b)
    # R^k S swaps the two orbits. Its displacements span its -1 eigenspace.
    for k,b in enumerate(blue):
        a=red[0]
        dirs.append((b[0]-a[0],b[1]-a[1]))
    def image(p,w):
        x,y=p
        den=x+4*y+32*w
        return Q(x,den),Q(y,den)
    groups=[[image(p,1) for p in red],[image(p,1) for p in blue],
            [image(p,0) for p in dirs]]
    scale=lcm(*(t.denominator for g in groups for p in g for t in p))
    return [[(int(x*scale),int(y*scale)) for x,y in g] for g in groups]


def actual(a,b,ps):
    assert set(a)!=set(b) and fill(a)==set(a) and fill(b)==set(b)
    assert all(scan(a,p)==scan(b,p) for p in ps)


def main():
    # Chapter Thm 1, both planar triangles and shifted intervals.
    actual([(2,0),(3,0),(3,1)],[(3,0),(4,0),(3,1)],[(0,0),(1,0)])
    actual([(2,3),(-1,-2)],[(3,6),(-2,-3)],[(0,0),(1,0)])
    for k in [2,3,4]:
        actual([(k,k),(-k*(k-1),1-k*k)],[(k,k+1),(-k*(k*k-1),-k*(k*k-1))],
               [(0,0),(k,0)])
    # Chapter Thm 4 projectively paired opposite colors.
    corners=hull([(2,2),(3,3),(3,4),(9,12)])
    common=fill(corners)-set(corners)
    actual(common|set(corners[::2]),common|set(corners[1::2]),[(0,0),(1,0)])
    r,b,s=projective_six()
    assert len(set(s))==6 and all(det(*tri)==0 for tri in combinations(s,3))
    assert len(hull(r+b))==12 and all(scan(r,p,True)==scan(b,p,True) for p in s)
    assert all(det(*s[:2],v)>0 for v in r+b) or all(det(*s[:2],v)<0 for v in r+b)
    print('two-source controls and projective six-collinear control passed')


if __name__=='__main__': main()

def theorem_two():
    """Full enumeration at two fixed sources, separated into the two hull conditions."""
    from itertools import product
    pts=list(product(range(-1,3),range(4)))
    # Baseline y=x. Segment and exterior regimes can both occur in this box.
    src=[(0,0),(1,1)]
    allowed=[p for p in pts if p[0]!=p[1]]
    signatures=[{},{}]
    for mask in range(1<<len(allowed)):
        f={p for i,p in enumerate(allowed) if mask>>i&1}
        if not f or fill(f)!=f: continue
        h=hull(f)
        cuts=[]
        for a,b in zip(h,h[1:]+h[:1]):
            u,v=a[1]-a[0],b[1]-b[0]
            if u*v<0: cuts.append(a[0]+Q(u,u-v)*(b[0]-a[0]))
        if not cuts: continue
        key=tuple(frozenset(scan(f,p).items()) for p in src)
        for enabled,table in zip((any(0<=x<=1 for x in cuts),any(x<0 or x>1 for x in cuts)),signatures):
            if enabled:
                assert key not in table
                table[key]=f
    assert all(signatures)
    print('Theorem 2 control, convex specimens per hull regime:',list(map(len,signatures)))


if __name__=='__main__': theorem_two()

def figure_one():
    v=hull([(2*x,2*y) for x,y in [(42,84),(70,70),(30,60),(35,35),(60,30),(84,42)]])
    ps=[(0,0),(420,0),(0,420),(105,105)]
    common=fill(v)-set(v)
    actual(common|set(v[::2]),common|set(v[1::2]),ps)
    print('chapter Figure 2.1, including the fourth interior source, passed')


if __name__=='__main__': figure_one()
