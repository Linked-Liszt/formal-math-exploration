"""Read completed checkpoint rows from either census."""
from pathlib import Path
from fractions import Fraction

def read(root,n):
    results=[]
    for lo in range(0,1<<n,32):
        p=Path(root)/str(n)/f'{lo}.ok'
        results.extend(tuple(map(int,l.split())) for l in p.read_text().splitlines())
    score=min(v for x,y,v in results)
    return Fraction(score,2**(n+1)),sorted((x,y) for x,y,v in results if v==score)

def orbit(n,x,y):
    rev=lambda a:int(format(a,f'0{n}b')[::-1],2)
    return {tuple(sorted((u^c,v^c))) for u,v in [(x,y),(rev(x),rev(y))] for c in (0,2**n-1)}

if __name__=='__main__':
    import sys
    for n in range(1,int(sys.argv[2])+1):
        tv,pairs=read(sys.argv[1],n)
        print(n,tv,len(pairs),[tuple(format(a,f'0{n}b') for a in p) for p in pairs if p==min(orbit(n,*p))])
