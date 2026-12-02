"""Exact certificates at given integer sources. Boxes require ordered inclusive integer bounds."""
import argparse
import json
import sys
from decimal import Decimal
from fractions import Fraction as Q
from itertools import combinations, permutations
import tempfile
from math import lcm
from pathlib import Path
from sympy import Matrix

HERE = Path(__file__).resolve().parents[1]
OLD = HERE.parent/'seven-point-xrays'
sys.path.insert(0,str(HERE))
from verify import area, verify
sys.path.append(str(OLD/'reference'))
from solver import solve
from switch import prescribed_triple, site
from baseline import prescribed as baseline, projective_frame


def validate(sources):
    s = list(map(site, sources))
    if not s:
        raise ValueError('a nonempty sequence of distinct lattice sources is required')
    if len(set(s)) != len(s):
        raise ValueError('repeated source')
    return s


def _obstruction(s):
    for p,q in combinations(s,2):
        line = [z for z in s if area(p,q,z)==0]
        if len(line)>=7:
            return dict(subset=line[:7],reason='seven collinear')
        axis = int(p[0]==q[0])
        for quad in combinations(line,4):
            a,b,c,d = [v[axis] for v in quad]
            r = Q((c-a)*(d-b),(d-a)*(c-b))
            orbit = {r,1/r,1-r,1/(1-r),r/(r-1),(r-1)/r}
            if not orbit.intersection({2,3,4}):
                return dict(subset=quad,reason='collinear cross ratio',ratio=f'{Decimal(r.numerator):f}/{Decimal(r.denominator):f}'
                            if r.denominator != 1 else format(Decimal(r.numerator),'f'))
    return None


def _frame(s):
    a,b,c,d = [Matrix([x,y,1]) for x,y in s]
    M = Matrix.hstack(a,b,c)
    return M*Matrix.diag(*(M.inv()*d))


def transport(sources):
    """Return (scale, verified switch) on scale*sources for a projective frame."""
    s = validate(sources)
    if len(s)!=4 or not all(area(*t) for t in combinations(s,3)):
        raise ValueError('four sources with no three collinear required')
    seed = json.loads((HERE/'witness-square84.json').read_text())
    inv = _frame(seed['sources']).inv()
    pts = [Matrix([x,y,1]) for x,y in seed['red']+seed['blue']]
    best = None
    for order in permutations(s):
        T = _frame(order)*inv
        raw = [T*p for p in pts]
        if not (all(p[2]>0 for p in raw) or all(p[2]<0 for p in raw)):
            continue
        coords = [(Q(x,z),Q(y,z)) for x,y,z in raw]
        scale = lcm(*(t.denominator for p in coords for t in p))
        if best and best[0]<=scale:
            continue
        scaled = [(int(x*scale),int(y*scale)) for x,y in coords]
        w = dict(sources=[(scale*x,scale*y) for x,y in s],red=scaled[:4],blue=scaled[4:])
        verify(w)
        best = scale,w
    if best is None:
        raise ArithmeticError('no admissible frame permutation')
    return best


def _mixed_transport(s):
    """Three collinear sources and a fourth off their line."""
    from importlib.util import spec_from_file_location, module_from_spec
    spec = spec_from_file_location('earlier_elliptic',OLD/'elliptic.py')
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    original = module.triple_on_line()
    def coordinates(pts):
        for tri in combinations(pts,3):
            if area(*tri)==0:
                p = next(q for q in pts if area(tri[0],tri[1],q)!=0)
                cols = [Matrix([*q,1]) for q in (*tri,p)]
                basis = Matrix.hstack(cols[0],cols[1],cols[3])
                return basis,projective_frame([list(basis.inv()*v)[:2] for v in cols[:3]])
        raise ValueError('collinear triple and an off-line point required')
    source,fs = coordinates(original['sources'])
    target,ft = coordinates(s)
    U = ft*fs.inv()
    raw = [source.inv()*Matrix([*q,1]) for q in original['red']+original['blue']]
    # Baseline misses the entire polygon. Shrink its image toward the target
    # off-line source until the inverse chart has the same sign everywhere.
    factors = [sum(U*Matrix([a/c,b/c])) for a,b,c in raw]
    shrink = 1+max(abs(t) for t in factors)
    coords = []
    for a,b,c in raw:
        x,y = U*Matrix([a/c,b/c])
        X,Y,Z = target*Matrix([x,y,shrink])
        coords.append((Q(X,Z),Q(Y,Z)))
    scale = lcm(*(v.denominator for p in coords for v in p))
    pts = [(int(scale*x),int(scale*y)) for x,y in coords]
    n = len(original['red'])
    w = dict(sources=[(scale*x,scale*y) for x,y in s],red=pts[:n],blue=pts[n:])
    verify(w)
    return scale,w


def _bounded(s,box,output):
    result = solve(s,box,output,'avoid' if len(s)>1 else 'all')
    if isinstance(result,Path):
        return dict(status='excluded in box',box=box,certificate=str(result))
    # Check actual occupancy, hull-completeness and all line counts of the SAT model.
    from math import gcd
    from collections import Counter
    from itertools import product
    from sympy.geometry import Point, convex_hull
    sites = list(product(range(box[0],box[1]+1),range(box[2],box[3]+1)))
    A,B = map(set,result)
    if A==B or not A or not B:
        raise ArithmeticError('invalid model')
    for group in (A,B):
        hull = convex_hull(*(Point(*q) for q in group))
        def inside(q):
            p = Point(*q)
            return p==hull or (not isinstance(hull,Point) and
                  (p in hull or (hasattr(hull,'encloses_point') and hull.encloses_point(p))))
        if {z for z in sites if inside(z)}!=group or any(
                area(p,q,z)==0 for p,q in combinations(s,2) for z in group):
            raise ArithmeticError('invalid convex specimen or avoidance')
    for p in s:
        def scan(group):
            lines=Counter()
            for x,y in group:
                dx,dy=x-p[0],y-p[1]
                g=gcd(dx,dy)
                if not g:
                    lines[None]+=1
                else:
                    u,v=dx//g,dy//g
                    lines[min((u,v),(-u,-v))]+=1
            return lines
        if scan(A)!=scan(B):
            raise ArithmeticError('invalid line counts')
    return dict(status='collision',sources=s,A=sorted(A),B=sorted(B))


def decide(sources,box=None,output=None):
    s = validate(sources)
    if box is not None:
        try:
            bounds = tuple(box)
            if len(bounds) == 2:
                (xmin,ymin),(xmax,ymax) = map(site,bounds)
                bounds = xmin,xmax,ymin,ymax
            if len(bounds) != 4:
                raise ValueError
            box = (*site(bounds[:2]), *site(bounds[2:]))
            if box[0]>box[1] or box[2]>box[3]:
                raise ValueError
        except (TypeError, ValueError) as err:
            raise ValueError('box requires ordered inclusive integer x and y bounds') from err
    cert = _obstruction(s)
    if cert:
        return dict(status='determines under joining-line avoidance',**cert)
    if box is not None:
        if output is None:
            raise ValueError('a fresh output directory is required for a box')
        return _bounded(s,box,output)
    w = None
    if len(s)<3:
        tri = list(s)
        if len(tri)==1:
            tri.append((s[0][0]+1,s[0][1]))
        a,b = tri
        tri.append((a[0]+a[1]-b[1],a[1]+b[0]-a[0]))
        w = dict(prescribed_triple(tri),sources=s)
    if len(s)==3 and area(*s):
        w = prescribed_triple(s)
    if len(s)>=3 and all(area(*s[:2],p)==0 for p in s):
        w = baseline(s)
    if w is None:
        for name in ('seven','twelve'):
            known = json.loads((OLD/(name+'.json')).read_text())
            if set(s)<=set(map(tuple,known['sources'])):
                w = dict(known,sources=s)
                break
    if w is None and len(s)==4 and any(area(*t) for t in combinations(s,3)):
        general = all(area(*t) for t in combinations(s,3))
        scale,w = transport(s) if general else _mixed_transport(s)
        if scale!=1:
            return dict(status='unresolved at supplied scale',dilation=scale,dilated_witness=w)
    if w is not None:
        verify(w)
        return dict(status='collision',witness=w)
    result=dict(status='unresolved at supplied scale')
    if any(sum(area(p,q,t)==0 for t in s)>=4 for p,q in combinations(s,2)):
        result['vertex_certificate']='no lattice vertex switch with whole-hull joining-line avoidance'
    return result


if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sources',help='JSON array of [x,y] pairs')
    ap.add_argument('--box',nargs=4,type=int)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--expand',action='store_true',help='search successive centered boxes; may run forever')
    args=ap.parse_args()
    sources = json.loads(args.sources)
    if args.expand:
        if args.box or args.output is None:
            ap.error('--expand requires --output and chooses the boxes itself')
        from itertools import count
        result = decide(sources)
        if result['status']=='unresolved at supplied scale':
            args.output.mkdir(parents=True,exist_ok=False)
            for n in count(1):
                result = _bounded(validate(sources),(-n,n,-n,n),args.output/str(n))
                if result['status']=='collision':
                    break
                print(json.dumps(result),file=sys.stderr,flush=True)
    else:
        result = decide(sources,args.box,args.output)
        if args.box is None and result['status']=='unresolved at supplied scale':
            directory = args.output
            if directory is None:
                scratch = HERE.parents[1]/'.scratch'/'point-xrays-general'
                scratch.mkdir(exist_ok=True,parents=True)
                directory = Path(tempfile.mkdtemp(dir=scratch,prefix='decision-'))/'bounded'
            evidence = _bounded(validate(sources),(-2,2,-2,2),directory)
            if 'vertex_certificate' in result:
                evidence['vertex_certificate']=result['vertex_certificate']
            if 'dilated_witness' in result:
                evidence.update(dilation=result['dilation'],dilated_witness=result['dilated_witness'])
            result = evidence
    print(json.dumps(result,indent=1))
