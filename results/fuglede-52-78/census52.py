"""Count projected 52-site models by exact pencil mask, height and fiber bound.

Inputs have already been reduced to degree <=4. The two first argument shifts
are fixed by centering; residual affine equivalences are deliberately retained.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
import argparse
import json

P=13
GOOD_MASKS=((0,1,2,3,4,5,7,13),(0,1,2,3,4,5,8,13),(0,1,2,3,4,5,6,13),
            (0,1,2,3,4,6,11,13),(0,1,2,3,5,6,9,13),(0,1,2,3,4,5,6,8,13),
            (0,1,2,3,4,5,6,7,13),(0,1,2,3,4,5,6,9,13))

@cache
def catalog(d):
    rows=[]
    for c in product(range(P),repeat=d+1):
        j=max((i for i,a in enumerate(c) if a),default=0)
        if j==0:
            continue
        vals=tuple(sum(a*t**i for i,a in enumerate(c))%P for t in range(P))
        if max(vals)<=10 and sum(vals)==52:
            rows.append((c,vals,c[j-1]==0))
    return rows

def census(mask,collect=False):
    bad=[s for s in range(P) if s not in mask]
    L=len(bad)
    w=[pow(prod(s-t for t in bad if t!=s),-1,P) for s in bad]
    args=[tuple((y-s*x)%P for s in bad) for x,y in product(range(P),repeat=2)]
    counts=Counter()
    accepted=[]
    # Catalog by coefficient suffixes. Many branches have the same domains
    # of next coefficient values, even when their higher coefficients differ.
    rows=catalog(L-2)
    centered=[r for r in rows if r[2]]
    @cache
    def matrices(indices):
        return tuple(tuple(w[i]*pow(w[k],-1,P)*prod((s-bad[b])*pow(bad[k]-bad[b],-1,P)
                         for b in indices if b!=k)%P for k in indices) for i,s in enumerate(bad))
    @cache
    def extensions(j,domains):
        keys=tuple(sorted(range(L),key=lambda i:len(domains[i]))[:L-j-1])
        matrix=matrices(keys)
        choices=[]
        for free in product(*(domains[i] for i in keys)):
            v=tuple(sum(x*y for x,y in zip(row,free))%P for row in matrix)
            if all(v[i] in domains[i] for i in range(L)):
                choices.append(v)
        return choices
    def visit(j,options):
        if j==0:
            for row in product(*options):
                if (sum(c[0] for c,_,_ in row)-4*(L-1))%P:
                    continue
                values=[v for _,v,_ in row]
                fiber=0
                for point in args:
                    n=sum(v[i] for v,i in zip(values,point))-4*(L-1)
                    if n not in (0,13,26,39,52):
                        break
                    fiber=max(fiber,n//13)
                else:
                    counts[max(map(max,values)),fiber]+=1
                    if collect:
                        accepted.append(bytes((sum(v[i] for v,i in zip(values,point))-4*(L-1))//P
                                              for point in args))
            return
        groups=[]
        for pool in options:
            by=defaultdict(list)
            for row in pool:by[row[0][j]].append(row)
            groups.append(by)
        for v in extensions(j,tuple(tuple(sorted(by)) for by in groups)):
            visit(j-1,[by[value] for by,value in zip(groups,v)])
    visit(L-2,[centered,centered]+[rows]*(L-2))
    summary=[[h,a,n] for (h,a),n in sorted(counts.items())]
    return (summary,accepted) if collect else summary

def translation_key(grid):
    rows=[grid[i:i+P] for i in range(0,P*P,P)]
    return min(b''.join(shifted[i:]+shifted[:i]) for j in range(P)
               for shifted in [[r[j:]+r[:j] for r in rows]] for i in range(P))

def linear_maps(mask):
    points=list(product(range(P),repeat=2))
    for a,b,c,d in product(range(P),repeat=4):
        if not (a*d-b*c)%P:continue
        slopes=set()
        for s in mask:
            x,y=(b,d) if s==P else (a+b*s,c+d*s)
            slopes.add(y*pow(x,-1,P)%P if x%P else P)
        if slopes==set(mask):
            yield [((a*x+b*y)%P)*P+(c*x+d*y)%P for x,y in points]

def affine_classes(mask,records):
    pending={translation_key(g) for g in records}
    assert len(pending)==len(records)
    maps=list(linear_maps(mask))
    reps=[]
    while pending:
        g=min(pending)
        images={translation_key(bytes(g[i] for i in perm)) for perm in maps}
        assert images<=pending
        pending-=images
        h=max(sum(g[13*t+x if s==P else 13*x+(s*x+t)%P] for x in range(P))
              for s in range(14) for t in range(P))
        reps.append(dict(grid=g.hex(),translation_classes=len(images),height=h,fiber=max(g)))
    return reps

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path,help='checkpoint directory, one JSON per mask')
    args=parser.parse_args()
    args.directory.mkdir(exist_ok=True,parents=True)
    for mask in GOOD_MASKS:
        dest=args.directory/('model-'+str(sum(1<<s for s in mask))+'.json')
        if dest.exists():continue
        totals,records=census(mask,collect=True)
        reps=affine_classes(mask,records)
        dest.write_text(json.dumps(dict(mask=mask,height_fiber_counts=totals,affine_classes=reps))+'\n')
        print(mask,totals,flush=True)
