"""Linear height constraints for a Boolean 52-site projection over F_13.

basis(points) returns a plane-normalized basis of the heights with all mixed
moments involving one height and total degree <= 7 zero. The three anchor
heights are zero. The returned heights use the same point order as the input.
Input consists of canonical residue pairs modulo 13 and integral heights.
"""
from itertools import combinations
if __package__:
    from .lattice import integer
else:
    from lattice import integer

P=13

def basis(points):
    points=[tuple(integer(v) for v in pt) for pt in points]
    if len(points)!=52 or len(set(points))!=52 or any(len(v)!=2 or
            any(type(a) is not int or not 0<=a<P for a in v) for v in points):
        raise ValueError("expected 52 distinct canonical points in the prime plane")
    anchors=next((i,j,k) for i,j,k in combinations(range(52),3)
                 if ((points[j][0]-points[i][0])*(points[k][1]-points[i][1])
                     -(points[k][0]-points[i][0])*(points[j][1]-points[i][1]))%P)
    rows=[[pow(x,i,P)*pow(y,j,P)%P for x,y in points]
          for i in range(7) for j in range(7-i)]
    rows.extend([int(k==a) for k in range(52)] for a in anchors)
    pivots=[]
    for k in range(52):
        lead=next((i for i in range(len(pivots),len(rows)) if rows[i][k]),None)
        if lead is None:continue
        n=len(pivots)
        rows[n],rows[lead]=rows[lead],rows[n]
        r=[a*pow(rows[n][k],-1,P)%P for a in rows[n]]
        rows[n]=r
        for i,row in enumerate(rows):
            if i!=n and row[k]:
                rows[i]=[(a-row[k]*b)%P for a,b in zip(row,r)]
        pivots.append(k)
    vectors=[]
    for k in range(52):
        if k not in pivots:
            v=[int(i==k) for i in range(52)]
            for i,pos in enumerate(pivots):
                v[pos]=-rows[i][k]%P
            vectors.append(tuple(v))
    return anchors,vectors

def first_failed_moment(points,heights):
    points=[tuple(integer(v) for v in pt) for pt in points]
    heights=[integer(h,"height") for h in heights]
    if len(points)!=len(heights):
        raise ValueError("need one height per point")
    for k in range(8):
        for i in range(8-k):
            for j in range(8-k-i):
                if sum(pow(x,i,P)*pow(y,j,P)*pow(h,k,P)
                       for (x,y),h in zip(points,heights))%P:
                    return i,j,k
    return None
