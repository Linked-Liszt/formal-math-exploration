"""Exclude a noncollinear triple with two required occupied sources on side ten."""
from itertools import combinations
from pathlib import Path
import sys
from residual import read,images,side
from witness import fill


def signings(v,ps):
    rows=[]
    for p in ps:
        todo=set(v)
        while todo:
            q=min(todo)
            row={t for t in todo if not side(p,q,t)}
            rows.append(row)
            todo-=row

    def extend(a,b):
        while True:
            previous=len(a)+len(b)
            for row in rows:
                x,y=len(row&a),len(row&b)
                limit=len(row)//2
                if max(x,y)>limit:return
                if x==limit:b.update(row-a)
                if y==limit:a.update(row-b)
            if len(a)+len(b)==previous:break
        free=set(v)-a-b
        if not free:
            yield a,b
            return
        q=min(free)
        yield from extend(a|{q},b.copy())
        yield from extend(a.copy(),b|{q})
    yield from extend({v[0]},set())


def consistent(a,b,common):
    while True:
        f,g=fill(a|common),fill(b|common)
        if f&b or g&a:return False
        extra=(f|g)-a-b-common
        if not extra:return True
        common=common|extra


def main(folder):
    records=read(10,folder/'supports10')
    seen=set()
    triples=tests=0
    for v,cs in records.items():
        if v in seen:continue
        seen.update(u for u,_ in images(v,cs))
        for ps in combinations(cs,3):
            if not side(*ps):continue
            seeds=[set(pair) for pair in combinations(ps,2)
                   if all(max(coords)-min(coords)<10 for coords in zip(*(v+pair)))]
            if not seeds:continue
            triples+=1
            for a,b in signings(v,ps):
                for seed in seeds:
                    tests+=1
                    assert not consistent(a,b,seed)
    print('two occupied in a noncollinear triple: triples, seeded signed closures, feasible',triples,tests,0)


if __name__=='__main__':main(Path(sys.argv[1]))
