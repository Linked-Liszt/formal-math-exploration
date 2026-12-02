"""Classify normalized height rows for fixed abscissas over F_13."""
from itertools import combinations

P = 13

def affine_images(sites):
    return {tuple(sorted((a*x+b)%P for x in sites))
            for a in range(1,P) for b in range(P)}

def normalized_rows(sites):
    # Remove the affine interpolant at the first two nodes. Scale the first
    # remaining nonzero value to one. Both transformations preserve slope count.
    inverses = {(i,j):pow(sites[i]-sites[j],-1,P)
                for i,j in combinations(range(len(sites)),2)}
    def extend(heights, slopes):
        i=len(heights)
        if i==len(sites):
            yield heights
            return
        for z in (range(P) if any(heights) else (0,1)):
            new = slopes | {(v-z)*inverses[j,i]%P for j,v in enumerate(heights)}
            if len(new)<len(sites):
                yield from extend(heights+(z,),new)
    yield from extend((0,0),{0})

def classify(m):
    remaining=set(combinations(range(P),m))
    eligible=set()
    records=[]
    while remaining:
        sites=min(remaining)
        orbit=affine_images(sites)
        assert orbit<=remaining
        remaining-=orbit
        rows=list(normalized_rows(sites))
        # A triple common to every low-slope graph on these abscissas.
        triple=next((i,j,k) for i,j,k in combinations(range(m),3)
                    if all(((z[i]-z[j])*(sites[k]-sites[j])-
                            (z[k]-z[j])*(sites[i]-sites[j]))%P==0 for z in rows))
        if any(any(z) for z in rows):
            eligible.update(orbit)
        records.append((sites,len(orbit),len(rows),triple))
    return eligible,records
