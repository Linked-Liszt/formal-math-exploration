"""All simple T boundaries through ten turns. Anchor the least primitive vertex.
Meet two self-avoiding half-walks at the opposite corner. No source-pair assumptions.
"""
from collections import defaultdict, Counter
from itertools import product
from math import gcd

def inside(p, path):
    w=0
    x,y=p
    for (a,b),(c,d) in zip(path,path[1:]+path[:1]):
        if (b<=y<d or d<=y<b) and (a-x)*(d-b)+(y-b)*(c-a):
            det=(a-x)*(d-b)+(y-b)*(c-a)
            if (det>0)==(d>b): w+=1
    return w%2

def canon(path):
    forms=[]
    for i,s,t in product(range(2),(-1,1),(-1,1)):
        image=[(s*p[i],t*p[1-i]) for p in path]
        a,b=min(image)
        image=[(x-a+a%2,y-b+b%2) for x,y in image]
        k=image.index(min(image))
        loop=image[k:]+image[:k]
        forms.extend((tuple(loop),tuple(loop[:1]+loop[:0:-1])))
    return min(forms)

def census():
    found=set()
    for o in product(range(2),repeat=2):
        layers=[defaultdict(list) for _ in range(6)]
        def extend(path,used,heading):
            x,y=path[-1]
            k=len(path)-1
            if k:layers[k][path[-1]].append((path,used,heading))
            if k==5:return
            for dx,dy in product((-1,0,1),repeat=2):
                if (dx,dy)==(0,0) or (dx and dy and (x+y)%2):continue
                if heading and heading[0]*dy==heading[1]*dx:continue
                trail=used
                for n in (1,2):
                    p=(x+n*dx,y+n*dy)
                    if p<=o or p in trail:break
                    trail=trail|{p}
                    extend(path+[p],trail,(dx,dy))
                    if p[0]%2 or p[1]%2:break
        extend([o],{o},None)
        for n in range(3,11):
            a,b=n//2,n-n//2
            for tip,paths in layers[a].items():
                for u,U,d in paths:
                    for v,V,e in layers[b].get(tip,()):
                        if a==b and u[1]>=v[1]:continue
                        if d[0]*e[1]==d[1]*e[0]:continue
                        if (u[1][0]-o[0])*(v[1][1]-o[1])==(u[1][1]-o[1])*(v[1][0]-o[0]):continue
                        if len(U&V)!=2:continue
                        cycle=u+v[-2:0:-1]
                        xs,ys=zip(*cycle)
                        sites=[(x,y) for x in range(min(xs)+1,max(xs)) for y in range(min(ys)+1,max(ys))
                               if (x,y) not in U|V and inside((x,y),cycle)]
                        m=sum(not(x%2 or y%2) for x,y in sites)
                        if m>=2:found.add((n,m,len(sites)-m,canon(cycle)))
    return found

if __name__=='__main__':
    out=census()
    print(Counter(row[:3] for row in out),flush=True)
    assert [r[:3] for r in out]==[(10,2,11)]
