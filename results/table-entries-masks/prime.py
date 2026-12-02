"""Exact affine-multiplier invariant subsearch; positive results only."""
from math import gcd

def symmetric(v, weights):
    for k in weights:
        lo=k*(k-1)//(v-1)
        found=False
        for u in range(2,v):
            if gcd(u,v)!=1:continue
            orbits=[]
            seen=set()
            for x in range(v):
                if x in seen:continue
                orbit=[]
                while x not in seen:
                    seen.add(x); orbit.append(x); x=x*u%v
                orbits.append(orbit)
            if len(orbits)>24:continue
            def search(i,need,mask):
                if need==0:
                    if all(lo<=(mask&((mask>>d)|(mask<<(v-d)))).bit_count()<=lo+1 for d in range(1,v//2+1)):
                        return mask
                    return
                if i==len(orbits) or need>sum(map(len,orbits[i:])):return
                o=orbits[i]
                if len(o)<=need:
                    res=search(i+1,need-len(o),mask|sum(1<<j for j in o))
                    if res:return res
                return search(i+1,need,mask)
            res=search(0,k,0)
            if res:
                print(v,k,"FOUND",*(j for j in range(v) if res>>j&1),flush=True)
                found=True;break
        if not found: print(v,k,"no witness in multiplier trial",flush=True)

if __name__=='__main__':
    symmetric(59,range(18,29))
    symmetric(61,[18,19,20,23,24,26,27,29])
    symmetric(63,[18,20,22,23,28,29,30])
