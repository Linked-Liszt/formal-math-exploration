"""Certificate that selected coordinates plus all lower decks determine the full next deck."""
from itertools import combinations
from sympy import Matrix
for k in range(3,7):
    masks=range(1<<k)
    rows=[]
    for i in range(1,k):
        for glued in masks:
            a,b=glued>> (k-i),glued% (1<<(k-i))
            row=[0]*(1<<k)
            for places in combinations(range(k),i):
                l=r=t=0
                for j in range(k):
                    if j in places: v=a>>(i-1-l)&1;l+=1
                    else:v=b>>(k-i-1-r)&1;r+=1
                    t=t*2+v
                row[t]+=1
            rows.append(row)
    # Choose coordinates on nonpivot columns; put cheap patterns last.
    order=sorted(masks,key=lambda x: (x not in (1,(1<<k)-2),bin(x).count('1') in (1,k-1),x),reverse=True)
    piv=Matrix(rows)[:,order].rref()[1]
    extra=[order[j] for j in masks if j not in piv]
    print(k,*extra)
