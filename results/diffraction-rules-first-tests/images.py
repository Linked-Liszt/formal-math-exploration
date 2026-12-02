"""Integer enumeration. Counts inputs, with rivals anywhere in the same box."""
from collections import Counter, defaultdict
from math import comb
import csv
from pathlib import Path

def positions(mask,h,w):
    return [divmod(i,w) for i in range(h*w) if mask>>i&1]

def orbit(pts,h,w,cyclic):
    if not pts: return {0}
    H=max(i for i,j in pts)-min(i for i,j in pts)+1
    W=max(j for i,j in pts)-min(j for i,j in pts)+1
    out=set()
    for sign in (1,-1):
        a=min(sign*i for i,j in pts)
        b=min(sign*j for i,j in pts)
        rows=[0]*h
        for i,j in pts: rows[sign*i-a] |= 1<<(sign*j-b)
        mask=sum(v<<(w*r) for r,v in enumerate(rows))
        if not cyclic:
            out.update(mask<<(r*w+c) for r in range(h-H+1) for c in range(w-W+1))
        else:
            for c in range(w):
                t=sum((((v<<c)|(v>>(w-c)))&((1<<w)-1))<<(r*w) for r,v in enumerate(rows))
                for r in range(h): out.add(((t<<(r*w))|(t>>((h-r)*w)))&((1<<(h*w))-1))
    return out

def key(pts,h,w,cyclic):
    # Base 32 isolates every coefficient (at most 21).
    stride=2*w-1
    degree=(h-1)*stride+w-1
    indices=[i*stride+j for i,j in pts]
    value=sum(1<<(5*k) for k in indices)*sum(1<<(5*(degree-k)) for k in indices)
    if not cyclic: return value
    bins=[0]*(h*w)
    for i in range(1-h,h):
        for j in range(1-w,w):
            bins[i%h*w+j%w]+=(value>>(5*(degree+i*stride+j)))&31
    return bytes(bins)

def flags(pts,h,w):
    tight=bool(pts) and min(i for i,j in pts)==min(j for i,j in pts)==0 and max(i for i,j in pts)==h-1 and max(j for i,j in pts)==w-1
    plane=False
    if len(pts)>2:
        (x,y),(u,v)=pts[:2]
        plane=any((u-x)*(b-y)!=(v-y)*(a-x) for a,b in pts[2:])
    return tight,plane

def census(h,w,cyclic):
    fibres=defaultdict(list)
    seen=bytearray(1<<(h*w))
    for m in range(len(seen)):
        if seen[m]: continue
        pts=positions(m,h,w)
        orb=orbit(pts,h,w,cyclic)
        for v in orb: seen[v]=1
        if cyclic:
            counts=Counter(flags(positions(v,h,w),h,w) for v in orb)
        else:
            counts={flags(pts,h,w):len(orb)}
        fibres[key(pts,h,w,cyclic)].append((m,counts))
    tally=Counter()
    witness=None
    for group in fibres.values():
        if len(group)>1:
            pair=(group[0][0].bit_count(),group[0][0],group[1][0])
            if witness is None or pair<witness: witness=pair
        for m,counts in group:
            for (tight,plane),count in counts.items():
                tally[m.bit_count(),int(tight),int(plane),len(group)]+=count
    for k in range(h*w+1):
        assert sum(v for (i,*_),v in tally.items() if i==k)==comb(h*w,k)
    return tally,witness

def run(folder):
    for h in range(2,5):
        for w in range(h,{2:11,3:8,4:6}[h]):
            for mode in ('padded','periodic'):
                path=folder/f'image-{h}x{w}-{mode}.csv'
                data,witness=census(h,w,mode=='periodic')
                with path.open('w') as f:
                    writer=csv.writer(f)
                    writer.writerow(['occupancy','tight','plane','orbits_in_fibre','labelled'])
                    writer.writerows([*k,v] for k,v in sorted(data.items()))
                print(h,w,mode,sum(v for (*_,s),v in data.items() if s>1),witness,flush=True)
if __name__=='__main__':
    import sys
    run(Path(sys.argv[1]))
