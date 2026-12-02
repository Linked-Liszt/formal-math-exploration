"""Positive controls at adjusted mass and independent character-Gram arithmetic."""
from itertools import combinations,product
from pathlib import Path
from random import Random
from collections import Counter
import subprocess,sys,os
from runlift import payload,masks
D=Path(__file__).resolve().parents[1]
W=Path(os.environ['TMPDIR'])
sys.path.insert(0,str(D/'reference'))
from spectral import analyze
def failures(p,E,B):
    cols=[[sum(i*j for i,j in zip(x,b)) for x in E] for b in B]
    return [(i,j) for i,j in combinations(range(len(B)),2)
            if len(set(Counter((x-y)%p for x,y in zip(cols[i],cols[j])).get(t,0) for t in range(p)))!=1]

def checkpair(p,d,E,B):
    from math import isqrt
    if type(p)!=int or p<2 or any(p%q==0 for q in range(2,isqrt(p)+1)) or type(d)!=int or d<1:
        raise ValueError("invalid field or dimension")
    normalized=[]
    for points in (E,B):
        if not points or any(len(x)!=d or any(type(v)!=int for v in x) for x in points):
            raise ValueError("invalid domain")
        pts=[tuple(v%p for v in x) for x in points]
        if len(set(pts))!=len(pts):raise ValueError("repeated site")
        normalized.append(pts)
    E,B=normalized
    return len(B)==len(E) and not failures(p,E,B)

def chart(p):
    # Stratum of Boolean graphs over x with horizontal masses k,k,1 at 0,1,2.
    # Enumerate unpinned abscissas, quotient by the remaining affine x action.
    k=p//2; F=set(range(p)); unseen=set()
    for z in F:
        for a in combinations(sorted(F-{z}),k):
            unseen.add((a,tuple(sorted(F-{z}-set(a))),z))
    classes=[]
    while unseen:
        a,b,z=min(unseen); orbit={ (tuple(sorted((u*x+v)%p for x in a)),tuple(sorted((u*x+v)%p for x in b)),(u*z+v)%p)
                                   for u in range(1,p) for v in F }
        assert orbit<=unseen
        unseen-=orbit;classes.append((a,b,z))
    a,b,z=classes[0]; rows=[a,b,(z,)]+[()]*(p-3)
    pts=[(x,t) for t,r in enumerate(rows) for x in r]
    # Reconstruct using the exact nonuniform mask and all line profiles.
    profiles={s:Counter((t-s*x)%p for x,t in pts) for s in F}
    bad={s:r for s,r in profiles.items() if max(r.values())>1}
    for x,t in product(F,repeat=2):
        assert sum(r[(t-s*x)%p] for s,r in bad.items())-(len(bad)-1)==p*((x,t) in pts)
    print('adjusted census',p,len(classes),len(bad),'bad directions',rows,flush=True)
    return rows
def positive13(rows):
    # No handpicked mask. Visit the orbit representatives until both solvers
    # return a lift; the row and pencil bounds are exactly the production ones.
    from itertools import groupby
    for m in masks():
        data=payload(m,rows)
        counts=subprocess.check_output([W/'clauses',W/'control.cnf'],input=data,text=True)
        sol=subprocess.run(['cadical','-q',W/'control.cnf'],capture_output=True,text=True)
        if sol.returncode==20:continue
        assert sol.returncode==10 and subprocess.run(['kissat','-q',W/'control.cnf'],capture_output=True).returncode==10
        direct=subprocess.check_output([W/'authorlift','--first'],input=data,text=True).split()
        assert direct[2]=='1'
        # Decode same row IDs by brute constrained height lists, evaluating
        # line counts directly. Anchor the first x in each selected row.
        chosen={int(j) for l in sol.stdout.splitlines() if l.startswith('v ') for j in l.split()[1:] if int(j)>0}
        def pool(xs):
            def visit(h):
                if len(h)==len(xs):yield h;return
                i=len(h)
                for s in range(13):
                    v=s*(xs[i]-xs[0])%13
                    ns=Counter((v-y)*pow(xs[i]-x,-1,13)%13 for x,y in zip(xs,h))
                    if max(ns.values())<4 and all(m>>n&1 for n in ns):yield from visit(h+[v])
            return list(visit([0]))
        groups=sorted([(len(h),t,h) for t,xs in enumerate(rows[:2]) for h in [pool(xs)]])
        E=[];offset=1
        for n,t,h in groups:
            word=next(h[j] for j in range(n) if offset+j in chosen)
            E.extend(zip(rows[t],word,[t]*n));offset+=n
        E.append((rows[2][0],next(h for h in range(13) if offset+h in chosen),2))
        B=[(i,0,0) for i in range(13)]
        assert not failures(13,E,B) and analyze(13,3,E,B)['spectral']
        ds=set()
        for a in E:
            mult=Counter()
            for b in E:
                if a==b:continue
                v=tuple((i-j)%13 for i,j in zip(a,b));k=pow(next(n for n in v if n),-1,13)
                mult[tuple(k*n%13 for n in v)]+=1
            assert max(mult.values())<=3
            ds.update(mult)
        assert all(sum(sum(i*j for i,j in zip(v,n))%13==0 for v in ds)<=9 for n in product(range(13),repeat=3) if any(n))
        print('decoded 13-point tile',m,counts.strip(),flush=True)
        scrambled_control(E,m);return
    raise AssertionError('lost the tile')
def scrambled_control(E,mask):
    # Move the planted pair away from all three normal forms. Recover the
    # changes from the scrambled inputs, without using the planting constants.
    P=13
    original=[(3*x+4,2*h+7*x+3*t+8,t) for x,h,t in E]
    Q=[tuple(v%P for v in point) for point in original]
    B=[(i,0,0) for i in range(P)]
    assert not failures(P,Q,B)
    full=[k for k in range(P) if mask>>k&1]
    original_mask={(2*k+7)*pow(3,-1,P)%P for k in full}
    def rowkey(a,b):
        return tuple(tuple(sorted((a*x+b)%P for x,h,t in Q if t==r)) for r in range(3))
    rows,a,b=min((rowkey(a,b),a,b) for a,b in product(range(1,P),range(P)))
    chart=[((a*x+b)%P,h,t) for x,h,t in Q]
    slopes={k*pow(a,-1,P)%P for k in original_mask}
    canon,c,d=min((tuple(sorted((c*k+d)%P for k in slopes)),c,d)
                  for c,d in product(range(1,P),range(P)))
    lifted=[(x,(c*h+d*x)%P,t) for x,h,t in chart]
    base={t:h for x,h,t in lifted if t<2 and x==rows[t][0]}
    assert len(base)==2 and any(base.values())
    points={(x,t):(h-base[0]+(base[0]-base[1])*t)%P for x,h,t in lifted}
    assert not failures(P,[(x,h,t) for (x,t),h in points.items()],B)
    bits=sum(1<<k for k in canon)
    assert bits in masks()
    # Identify the selectors for this exact normalization, and evaluate its
    # assignment against every clause. No solver can satisfy this by picking
    # a different completion. The singleton remains a genuine free variable.
    raw=payload(bits,list(rows)+[()]*(P-3))
    subprocess.run([W/'clauses',W/'scrambled.cnf'],input=raw,text=True,check=True,stdout=subprocess.DEVNULL)
    domains=[]
    for t,xs in enumerate(rows[:2]):
        def enumerate_words(h):
            i=len(h)
            if i==len(xs):
                yield h
            else:
                for k in canon:
                    v=k*(xs[i]-xs[0])%P
                    chord=Counter((v-y)*pow(xs[i]-x,-1,P)%P for x,y in zip(xs,h))
                    if set(chord)<=set(canon) and max(chord.values())<=3:
                        yield from enumerate_words(h+(v,))
        words=list(enumerate_words((0,)))
        domains.append((len(words),t,words.index(tuple(points[x,t] for x in xs))))
    pos=set();start=1
    for size,t,idx in sorted(domains):
        pos.add(start+idx);start+=size
    pos.add(start+points[rows[2][0],2])
    with (W/'scrambled.cnf').open() as f:
        header=f.readline().split();tested=0
        for line in f:
            assert any((lit in pos if lit>0 else -lit not in pos) for lit in map(int,line.split()[:-1]))
            tested+=1
        assert tested==int(header[3])
    print('scrambled planted assignment passed',tested,'clauses',flush=True)

def small(rows):
    from pysat.formula import CNF
    from pysat.solvers import Solver
    p=5;k=3
    # All 3-masks, reduced under AGL1. Both nontrivial rows have their
    # first height zero. Encode forbidden assignments directly, then check
    # every possible assignment on the free sites under assumptions.
    cand={min(tuple(sorted((a*x+b)%p for x in m)) for a in range(1,p) for b in range(p))
          for m in combinations(range(p),k)}
    pts=[(x,t) for t,r in enumerate(rows) for x in r]
    free=[1,3,4];found=False
    for mask in cand:
        cnf=CNF();cnf.extend([[1+p*j+h for h in range(p)] for j in range(3)])
        valid={}
        for word in product(range(p),repeat=3):
            heights=dict(zip(free,word))
            E=[(x,heights.get(i,0),t) for i,(x,t) in enumerate(pts)]
            normals=set()
            ok=True
            for q in E:
                ds=Counter()
                for b in E:
                    if q==b:continue
                    v=tuple((x-y)%p for x,y in zip(q,b))
                    s=pow(next(x for x in v if x),-1,p)
                    ds[tuple(s*x%p for x in v)]+=1
                    if v[2]==0 and v[1]*pow(v[0],-1,p)%p not in mask:ok=False
                normals.update(ds)
                if max(ds.values())>2:ok=False
            ok &= all(sum(sum(i*j for i,j in zip(a,b))%p==0 for a in normals)<=4
                      for b in product(range(p),repeat=3) if any(b))
            lits=tuple(1+j*p+h for j,h in enumerate(word));valid[lits]=ok
            if not ok:cnf.append([-v for v in lits])
            else:assert not failures(p,E,[(i,0,0) for i in range(p)])
        with Solver(bootstrap_with=cnf) as solver:
            for lits,ok in valid.items():assert solver.solve(assumptions=lits)==ok
            found|=solver.solve()
    assert found
    # m=4, p=5: the derived line bound is one. Every two sites share
    # a line, so pair clauses alone plus a 20-site lower bound refute it.
    from pysat.card import CardEnc
    cnf=CardEnc.atleast(list(range(1,126)),20)
    cnf.extend([[-a,-b] for a,b in combinations(range(1,126),2)])
    with Solver(bootstrap_with=cnf) as solver:assert not solver.solve()
def gram():
    rng=Random(641);n=0
    for p in (3,5,7,13):
        points=list(product(range(p),repeat=3))
        for i in range(16):
            E=rng.sample(points,p);B=rng.sample(points,p)
            assert analyze(p,3,E,B)['spectral']==checkpair(p,3,E,B);n+=1
        E=[(x,x*x%p,0) for x in range(p)];B=[(i,0,0) for i in range(p)]
        assert not failures(p,E,B)
        for freqs in (B,B[:-1],[tuple(v-p for v in b) for b in B]):
            assert analyze(p,3,E,freqs)['spectral']==checkpair(p,3,E,freqs)
        for fn in (checkpair,analyze):
            try: fn(p,3,E,B+[(p,0,0)])
            except ValueError: pass
            else: raise AssertionError('modular duplicate accepted')
        B[-1]=(0,0,1)
        assert failures(p,E,B)==[(0,p-1)]
        rec=analyze(p,3,E,B)
        assert not rec['spectral'] and 'frequency difference has unequal occupancies on E' in rec['failures']
    print('random pairs',n,'one-bad-Gram-entry controls',4)
if __name__=='__main__':
    positive13(chart(13));small(chart(5));gram()
