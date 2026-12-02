"""Prepare multiplier-fixed word cycles and hole orbits for prime lengths."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from subprocess import run
import sys

def norm(word,v):
    return min(tuple(sorted((x-y)%v for x in word)) for y in word)

def specifications(v):
    size=v//8
    colors=v//2
    full=(1<<colors)-1
    words={}
    for abc in combinations(range(1,v),3):
        w=(0,*abc)
        if norm(w,v)!=w:continue
        dif=Counter((i-j)%v for i in w for j in w if i!=j)
        if max(dif.values())<=2:
            words[w]=sum(1<<(d-1) for d in dif if d<=colors)
    assert min(s.bit_count() for s in words.values())==4
    def mul(w,u):return norm(tuple(x*u%v for x in w),v)
    def orbit_holes(h):
        return {tuple(sorted(min(t*u%v,-t*u%v) for t in h)) for u in range(1,v)}
    holes=[]
    for r in range(colors-4*size+1):
        done=set()
        for h in combinations(range(1,colors+1),r):
            if h in done:continue
            images=orbit_holes(h);done.update(images)
            holes.append((h,len(images)))
    # Equal cyclic subgroups fix exactly the same codes.
    groups={}
    for u in range(1,v):
        g={1};t=u
        while t not in g:g.add(t);t=t*u%v
        groups.setdefault(tuple(sorted(g)),[]).append(u)
    for units,gens in sorted(groups.items(),key=lambda p:(-len(p[0]),p[0])):
        u=gens[0];seen=set();blocks=Counter()
        for w in words:
            if w in seen:continue
            cur=w;mask=0;good=True;length=0
            while cur not in seen:
                seen.add(cur);m=words[cur]
                good &= not (mask&m)
                mask |= m;length+=1
                cur=mul(cur,u)
            if good and length<=size and mask.bit_count()-4*length<=colors-4*size:
                blocks[mask,length]+=1
        tasks=[]
        for h,orbit in holes:
            if {min(t*u%v,-t*u%v) for t in h}==set(h):
                tasks.append((full^sum(1<<(t-1) for t in h),orbit))
        yield gens,blocks,tasks

def main():
    v=int(sys.argv[1]); work=Path(sys.argv[2]).resolve(); solver=work/'ooc'
    assert v in (47,67,71,73)
    for gens,blocks,tasks in specifications(v):
        path=work/f'ooc{v}.{gens[0]}'
        inp=path.with_suffix(path.suffix+'.in')
        with inp.open('w') as f:
            print(len(blocks),len(tasks),file=f)
            for (m,k),w in blocks.items():print(m,k,w,file=f)
            for m,o in tasks:print(m,o,file=f)
        completed=path.read_text().splitlines() if path.exists() else []
        with inp.open() as f,path.open('a') as out:
            run([str(solver),str(len(completed))],stdin=f,stdout=out,check=True)
        rows=[list(map(int,s.split())) for s in path.read_text().splitlines()]
        assert [(m,o) for m,o,count in rows]==tasks
        yield gens,sum(o*c for m,o,c in rows),rows[0][2]
if __name__=='__main__':
    v=int(sys.argv[1]);total=perfect=0
    for gens,t,p in main():
        print(v,gens,t,p,flush=True)
        total+=len(gens)*t;perfect+=len(gens)*p
    assert total%(v-1)==perfect%(v-1)==0
    print('classes',total//(v-1),perfect//(v-1))
