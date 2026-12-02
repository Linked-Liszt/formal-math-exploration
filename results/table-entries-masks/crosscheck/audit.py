"""Audit the exact Lean lists, figure coverage, and archive without the submission's checker.
Usage: python3 audit.py path/to/v3.html path/to/oc47.txt path/to/Machina-api-data.json
"""
import ast
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re
import sys
root=Path(__file__).resolve().parents[1]

def overlaps(v,sites):
    a=set(sites)
    return [len(a & {(x+j)%v for x in a}) for j in range(1,v)]

def valid(v,k,sites):
    if len(set(sites))!=k or len(sites)!=k or not set(sites)<=set(range(v)):return False
    lo,r=divmod(k*(k-1),v-1)
    return sorted(overlaps(v,sites))==[lo]*(v-1-r)+[lo+1]*r

def masks(html,data):
    doc=(root/'Check.lean').read_text()
    yes=set()
    for v,k,raw in re.findall(r': maskOK (\d+) (\d+) (\[[0-9,]+\])',doc):
        v,k=int(v),int(k); d=ast.literal_eval(raw)
        assert valid(v,k,d)
        yes.add((v,k))
        if (v,k)==(56,21):
            assert not valid(v,k,list(range(k))) and not valid(v,k,d[:-1]+d[:1])
            assert max(overlaps(v,d[:-1]))==8
    assert len(yes)==30
    cells=set()
    for text in re.split(r'<pattern id="pgfupat\d+"',html)[1:]:
        coords=re.search(r'</pattern>.*?<path d="M ([\d.]+) ([\d.]+)',text,re.S)
        x,y=map(float,coords.groups())
        cells.add((63-round(y/11.811),round(x/23.622)))
    assert len(cells)==94
    old={(54,21),(54,27),(55,24),(55,25),(55,26)}
    family=next(f for f in data['families'] if f['slug']=='ads61')
    for claim in family['statements']:
        if claim['id'] in ('A1','A4','A6','A7'):
            for v,k,l,t in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',claim['label']):
                v,k,l,t=map(int,(v,k,l,t))
                assert k*(k-1)==(v-1)*l+v-1-t
                old.add((v,k))
    assert len(old)==23 and old<=cells
    rows=re.findall(r'^\| (5[6-9]|6[0-3]) \| ([\d, ]+) \| ([\d, ]+) \|', (root/'README.md').read_text(),re.M)
    advertised=lambda col:{(int(row[0]),int(k)) for row in rows for k in row[col].split(',')}
    assert advertised(1)==yes and len(advertised(2))==41
    assert len(cells-old)==71 and cells-old-yes==advertised(2)
    print('Figure',len(cells),'old',len(old),'yes',len(yes),'no',len(advertised(2)))
    for row in rows:
        v=int(row[0]);print(v,[(k,*divmod(k*(k-1),v-1)) for p,k in sorted(cells-old) if p==v])

def archive(raw,p=47):
    n=p//8
    # Canonicalize each word by its circular gap sequence (rotations only).
    def gaps(word):
        x=sorted(word)
        ds=tuple((x[(i+1)%4]-x[i])%p for i in range(4))
        return min(ds[i:]+ds[:i] for i in range(4))
    from functools import lru_cache
    @lru_cache(None)
    def images(w):
        return [gaps([u*x%p for x in w]) for u in range(1,p)]
    def representative(words):
        return min(tuple(sorted(col)) for col in zip(*(images(tuple(w)) for w in words)))
    def check(words):
        assert len(words)==n
        taken=set()
        for w in words:
            assert len(set(w))==4 and set(w)<=set(range(p))
            dif=Counter((x-y)%p for x in w for y in w if x!=y)
            assert max(dif.values())<=2 and not taken.intersection(dif)
            taken.update(dif)
        return len(taken)==p-1
    records=re.findall(r'^C(\d+)\s*\n([ \d]+)$',raw,re.M)
    if p==61:
        starts=[i for i,(num,line) in enumerate(records) if num=='1']
        assert starts==[0,1580] and records[:1580]==records[1580:3160]
        records=records[1580:]
    orbits=set();perfect=0
    for i,(num,line) in enumerate(records,1):
        assert i==int(num)
        vals=list(map(int,line.split()))
        assert len(vals)==3*n
        words=[(0,*vals[j:j+3]) for j in range(0,3*n,3)]
        perfect+=check(words);orbits.add(representative(words))
    assert len(records)==len(orbits)
    assert raw.rstrip().endswith(f'All optimal orthogonal codes: {len(records)}')
    if p==61:
        print('archive 61',len(orbits),perfect)
        return
    assert len(orbits)==12214 and perfect==1277
    witness=[(1,2,15,29),(1,11,36,46),(2,8,40,44),(4,22,25,43),(8,15,32,39)]
    assert check(witness) and representative(witness) not in orbits
    shifted=[tuple((3*x+i)%p for x in w) for i,w in enumerate(reversed(witness))]
    assert check(shifted) and representative(shifted)==representative(witness)
    try:
        check(witness[:-1]+[witness[0]])
    except AssertionError:
        pass
    else:
        raise AssertionError('repeated word accepted')
    print('archive',len(orbits),perfect,'extra perfect')
if __name__=='__main__':
    masks(Path(sys.argv[1]).read_text(),json.loads(Path(sys.argv[3]).read_text()))
    archive(Path(sys.argv[2]).read_text())
    if len(sys.argv)>4:
        archive(Path(sys.argv[4]).read_text(),61)
