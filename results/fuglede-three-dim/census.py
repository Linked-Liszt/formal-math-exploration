"""Write the surviving 39-point quotient models, up to affine equivalence."""
from itertools import product
import argparse
from pathlib import Path
import json
from profiles import masks, compatible_rows, values

P=13
GRID=list(product(range(P),repeat=2))

def multiplicities(mask, rows):
    bad=[s for s in range(P) if s not in mask]
    numerators=[sum(values(c)[(y-s*x)%P] for c,s in zip(rows,bad))-3*(len(bad)-1)
                for x,y in GRID]
    assert all(v in (0,13,26,39) for v in numerators)
    grid=bytes(v//P for v in numerators)
    assert sum(grid)==39
    return grid

def stabilizer(mask):
    for a,b,c,d in product(range(P),repeat=4):
        if (a*d-b*c)%P==0: continue
        directions=set()
        for s in mask:
            x,y=(b,d) if s==P else (a+b*s,c+d*s)
            directions.add(y*pow(x,-1,P)%P if x%P else P)
        if directions==set(mask): yield a,b,c,d

def translate_key(grid):
    rows=[grid[i:i+P] for i in range(0,P*P,P)]
    return min(b''.join(shifted[i:]+shifted[:i])
               for j in range(P) for shifted in [[r[j:]+r[:j] for r in rows]]
               for i in range(P))

def classify(mask,h):
    remaining={translate_key(multiplicities(mask,cs)) for cs in compatible_rows(mask,h)}
    total=len(remaining)
    records=[]
    matrices=list(stabilizer(mask))
    while remaining:
        base=min(remaining)
        images=set()
        for a,b,c,d in matrices:
            image=bytes(base[((a*x+b*y)%P)*P+(c*x+d*y)%P] for x,y in GRID)
            images.add(translate_key(image))
        if not images<=remaining:
            raise ValueError('incomplete or overlapping affine orbit')
        remaining-=images
        records.append({'grid':base.hex(),'translation_classes':len(images),'max_fiber':max(base)})
    return {'slopes':mask,'count':total,'affine_classes':records}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    for k in (8,7):
        for mask in masks(P,k):
            record=classify(mask,9)
            bits=sum(1<<s for s in mask)
            (args.output/f'grid-{bits}.json').write_text(json.dumps(record,indent=1)+'\n')
            print(mask,record['count'],len(record['affine_classes']),flush=True)
