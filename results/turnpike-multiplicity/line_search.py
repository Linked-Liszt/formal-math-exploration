"""Symbolic turnpike search over positive real gaps. Python integers throughout."""
from functools import lru_cache, reduce
from itertools import accumulate
from math import gcd
from collections import Counter
import sys

def numeric(points):
    deck=Counter(b-a for j,b in enumerate(points) for a in points[:j])
    width=points[-1]
    deck[width]-=1
    solutions=set()
    def rec(placed, rem):
        if not rem:
            xs=tuple(sorted(placed))
            solutions.add(min(xs,tuple(width-x for x in xs[::-1])))
            return
        d=max(rem)
        for x in {d,width-d}:
            sub=Counter(abs(x-y) for y in placed)
            if sub<=rem:
                rec(placed+(x,),rem-sub)
    rec((0,width),+deck)
    return solutions

class Cover:
    def __init__(self,n):
        self.n=n
        # Linear forms are represented by integer IDs. Cache the small universe.
        self.forms=[]
        self.ids={}
        self.form((0,)*(n-1))
        self.x=tuple(self.form(tuple(int(i<j) for i in range(n-1))) for j in range(n))
        self.deck=tuple(self.minus(b,a) for j,b in enumerate(self.x) for a in self.x[:j])
        self.visits=0
        self.numeric_tests=set()
        self.full=0

    def form(self,a):
        if a not in self.ids:
            self.ids[a]=len(self.forms)
            self.forms.append(a)
        return self.ids[a]

    @lru_cache(None)
    def minus(self,b,a):
        return self.form(tuple(i-j for i,j in zip(self.forms[b],self.forms[a])))

    @lru_cache(16384)
    def vals(self,cone,f):
        return tuple(sum(a*b for a,b in zip(row,self.forms[f])) for row in cone)

    @lru_cache(32768)
    def cut(self,cone,f):
        vals=self.vals(cone,f)
        if not any(vals): return cone
        rays={r for r,v in zip(cone,vals) if v==0}
        for a,v in zip(cone,vals):
            if v<=0:continue
            for b,w in zip(cone,vals):
                if w>=0:continue
                x=tuple(v*j-w*i for i,j in zip(a,b))
                g=reduce(gcd,x)
                rays.add(tuple(t//g for t in x))
        if not rays or not all(map(any,zip(*rays))):return ()
        mask=lambda r:sum(1<<i for i,a in enumerate(r) if a)
        pairs=sorted(((mask(r),r) for r in rays),key=lambda z:z[0].bit_count())
        keep=[]
        for m,r in pairs:
            if not any(k&m==k for k,_ in keep):keep.append((m,r))
        return tuple(sorted(r for m,r in keep))

    def test_ray(self,ray):
        if ray in self.numeric_tests:return
        self.numeric_tests.add(ray)
        sol=numeric(tuple(accumulate(ray,initial=0)))
        if len(sol)>2:raise RuntimeError(('witness',sol))

    def start(self,cone,exclude=()):
        w=self.x[-1]; a=self.x[1]
        deck=list(self.deck)
        for f in [w,a,self.minus(w,a)]: deck.remove(f)
        self.place(cone,tuple(deck),(0,a),(w,),exclude)

    def place(self,cone,deck,left,right,exclude):
        self.visits+=1
        if len(cone)==1:
            self.test_ray(cone[0]);return
        w=self.x[-1]
        if not deck:
            y=left+right[::-1]
            def same(a,b):
                return all(self.vals(cone,i)==self.vals(cone,j) for i,j in zip(a,b))
            for other in (self.x,)+exclude:
                if same(y,other) or same(y,tuple(self.minus(w,i) for i in other[::-1])):return
            self.full+=1
            if exclude:
                # Overapproximated order restrictions are resolved by testing a
                # generic point, or by a subsequent exact feasibility check.
                raise RuntimeError(('unresolved symbolic triple',cone,y,exclude))
            self.start(cone,(y,))
            return
        values={f:self.vals(cone,f) for f in set(deck)}
        chosen=set()
        for d,vd in values.items():
            if vd in chosen:continue
            chosen.add(vd)
            # With strictly positive gaps a dominated pivot can tie on a proper
            # face. Taking the dominating occurrence there gives the same value.
            if any(v!=vd and all(i>=j for i,j in zip(v,vd)) for v in values.values()):continue
            for at_left,p in ((True,self.minus(w,d)),(False,d)):
                if not any(v>0 for v in self.vals(cone,self.minus(p,left[-1]))):continue
                if not any(v>0 for v in self.vals(cone,self.minus(right[-1],p))):continue
                diffs=[self.minus(p,f) for f in left]+[self.minus(f,p) for f in right]
                # Interning identifies these linear identities before specialization.
                diffs.remove(d)
                rest=list(deck);rest.remove(d)
                self.match(cone,tuple(diffs),tuple(rest),
                           left+(p,) if at_left else left,
                           right if at_left else right+(p,),exclude)

    def match(self,cone,diffs,deck,left,right,exclude):
        if len(cone)==1:
            self.test_ray(cone[0]);return
        rest=list(deck); missing=[]
        vals={f:self.vals(cone,f) for f in set(deck+diffs)}
        for d in diffs:
            hit=next((f for f in rest if vals[f]==vals[d]),None)
            if hit is None:missing.append(d)
            else:rest.remove(hit)
        if not missing:
            self.place(cone,tuple(rest),left,right,exclude);return
        def possible(d):
            choices={}
            for f in rest:
                if vals[f] in choices:continue
                # Weak inequalities may collapse to equality on a face retaining
                # positive gaps; only a strict sign on every ray rules out a tie.
                if all(i>j for i,j in zip(vals[d],vals[f])) or all(i<j for i,j in zip(vals[d],vals[f])):continue
                choices[vals[f]]=f
            return list(choices.values())
        candidates=[(d,possible(d)) for d in missing]
        d,fs=min(candidates,key=lambda x:len(x[1]))
        missing.remove(d)
        for f in fs:
            c=self.cut(cone,self.minus(d,f))
            if c:
                rs=rest.copy();rs.remove(f)
                self.match(c,tuple(missing),tuple(rs),left,right,exclude)

    def run(self):
        cone=tuple(tuple(int(i==j) for i in range(self.n-1)) for j in range(self.n-1))
        self.start(cone)
        print('n',self.n,'placement nodes',self.visits,'pair leaves',self.full,
              'concrete rays',len(self.numeric_tests),flush=True)

if __name__=='__main__':
    Cover(int(sys.argv[1])).run()
