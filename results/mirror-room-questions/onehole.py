"""One-hole, three-source exclusion at 37 sides. Search all possible unique cycles."""
from itertools import product,combinations
from collections import defaultdict
from assemblies import DIR,add,canonical

def cycles():
    found=set()
    def walk(path):
        for d in DIR:
            q=add(path[-1],d)
            if q==path[0] and len(path)>=4:
                # Canonicalize the walk, preserving chords that are absent.
                images=[]
                for i in range(len(path)):
                    chain=path[i:]+path[:i]
                    for seq in (chain,chain[:1]+chain[:0:-1]):
                        for swap,s,t in product(range(2),(-1,1),(-1,1)):
                            images.append(tuple((s*(p[swap]-seq[0][swap]),
                                                 t*(p[1-swap]-seq[0][1-swap])) for p in seq))
                found.add(min(images))
            elif len(path)<8 and q not in path and sum(map(abs,q))<=9-len(path):
                walk(path+[q])
    walk([(0,0)])
    return sorted(found)

def fans():
    result=defaultdict(list)
    for start,k in product(range(8),range(1,9)):
        if k==8 and start: continue
        mask={(start+i)%8 for i in range(k)}
        counts=[int((2*i-1)%8 in mask)+int(2*i in mask) for i in range(4)]
        for profile in product(*[([0,1] if v==1 else [v]) for v in counts]):
            result[profile].append((mask,sum(v==1 for v in counts)-profile.count(1)))
    return result

FANS=fans()
def tile_options(arrows,sources,sidecap=37):
    k=len(arrows)-4*len(sources)
    base=10*len(sources)+3*k
    max_q=sidecap-base+k
    verts={p for e in arrows for p in e}
    local=[]
    for p in sorted(verts):
        profile=tuple(2 if (p,add(p,d)) in arrows else 1 if (add(p,d),p) in arrows else 0
                      for d in DIR)
        choices=[(m,q) for m,q in FANS[profile] if (len(m)==8)==(p in sources) and q<=max_q]
        if not choices:return
        local.append((p,choices))
    # f>=2+Q is necessary at M=K=3 and N<=37.
    def visit(i,tiles,f,q):
        if i==len(local):
            if base-f+q<=sidecap: yield tiles
            return
        p,choices=local[i]
        a=(2*p[0],2*p[1])
        for mask,extra in choices:
            if q+extra>max_q:continue
            new=set()
            for sector in mask:
                d=DIR[((sector+1)//2)%4]
                c=add(a,d)
                b=add(c,DIR[((sector+1)//2+(1 if sector%2==0 else -1))%4])
                new.add(tuple(sorted((a,c,b))))
            yield from visit(i+1,tiles|new,f+(len(mask)==4),q+extra)
    yield from visit(0,set(),0,0)

def shapes(source_count=3,budget=3,only_cycle=None):
    """Root at the unique oriented cycle and grow outwards by adjacent stars or single arrows."""
    seen=set()
    def grow(arrows,sources):
        state=frozenset(arrows),frozenset(sources)
        if state in seen:return
        seen.add(state)
        extra=len(arrows)-4*len(sources)
        if extra>budget or len(sources)>source_count:return
        sites={p for e in arrows for p in e}
        # A new vertex or star may touch the connected subgraph only once.
        if len(sites)!=len(arrows) or any((q,p) in arrows for p,q in arrows): return
        if extra==budget and len(sources)==source_count:
            yield arrows,sources
            return
        for p in sites:
            for d in DIR:
                q=add(p,d)
                if q in sites:continue
                if len(sources)<source_count:
                    # A new source reaches the current graph by its arrow q -> p.
                    star={(q,add(q,v)) for v in DIR}
                    yield from grow(arrows|star,sources|{q})
                if extra<budget:
                    for e in ((p,q),(q,p)):
                        yield from grow(arrows|{e},sources)
    for cycle in (cycles() if only_cycle is None else [only_cycle]):
        m=len(cycle)
        for bits in product((0,1),repeat=m):
            arrows={(p,q) if bits[i] else (q,p) for i,p in enumerate(cycle)
                    for q in [cycle[(i+1)%m]]}
            eligible=[p for p in cycle if not any(q==p for _,q in arrows)]
            for k in range(min(source_count,len(eligible))+1):
                for chosen in combinations(eligible,k):
                    if m-2*k>budget:continue
                    src=set(chosen)
                    stars={(p,add(p,d)) for p in src for d in DIR}
                    yield from grow(arrows|stars,src)
        seen.clear()

def three_source_cycle(cycle):
    from verify import audit_tiles
    states=candidates=0
    for arrows,src in shapes(only_cycle=cycle):
        states+=1
        for ts in tile_options(arrows,src):
            candidates+=1
            try:
                n,s,f,h=audit_tiles(ts)
            except AssertionError:continue
            assert (n,h)!=(3,1) or s>37, sorted(ts)
    return states,candidates

if __name__=='__main__':
    import argparse,hashlib,json
    from pathlib import Path
    parser=argparse.ArgumentParser()
    parser.add_argument('--checkpoint',type=Path)
    args=parser.parse_args()
    totals=[0,0]
    folder=Path(__file__).resolve().parent
    tag=hashlib.sha256(b''.join((folder/name).read_bytes() for name in
                               ('onehole.py','assemblies.py','verify.py'))).hexdigest()[:12]
    for i,cycle in enumerate(cycles()):
        file=None
        if args.checkpoint:
            args.checkpoint.mkdir(parents=True,exist_ok=True)
            file=args.checkpoint/f'cycle-{tag}-{i}.json'
        if file and file.exists():
            counts=json.loads(file.read_text())
        else:
            counts=three_source_cycle(cycle)
            if file:
                temp=file.with_suffix('.part')
                temp.write_text(json.dumps(counts))
                temp.replace(file)
        print('cycle',i,'length',len(cycle),'graph states, fan completions',counts,flush=True)
        totals=[a+b for a,b in zip(totals,counts)]
    assert totals==[427776,276480]
    print('Total:',totals,'no three-source one-hole room through 37 sides')
