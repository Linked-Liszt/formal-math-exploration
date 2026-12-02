"""Exact decision tree for the nine requested small-prime orders.
Its analytic cuts and the normalized 14-point branch are proved in CROSSCHECK.md."""
from itertools import combinations, product
from math import comb
from seven import main as complete14

def graph_possible(p,n,h,k):
    # Missing direction vertical. Shear first two values to zero.
    for xs in combinations(range(p),n):
        for tail in product(range(p),repeat=n-2):
            ys=(0,0)+tail
            slopes=set()
            for i in range(1,n):
                row=[(ys[i]-ys[j])*pow((xs[i]-xs[j])%p,-1,p)%p for j in range(i)]
                if any(row.count(r)>=h for r in row):
                    break
                slopes.update(row)
                if len(slopes)>k:
                    break
            else:
                return True
    return False

def result(p,m):
    line=min(m,p-m)
    if line==1:
        return 'line bound 1'
    if m%2 and any(pow(m,t,p)==p-1 for t in range(1,p)):
        assert m in (3,5) # prime to the first power
        return 'determinant'
    if m==4:
        # Every four points with no four collinear determine at least four slopes.
        assert not graph_possible(p,4,3,3)
        assert p*(m+3)>4*m+(p+1-4)*p
        line=2
    assert line==2
    # A secant requires a plane this large (ceil).
    need=(p*(m+2)+p)//(p+1)
    if m==4:
        assert need>=5 and not graph_possible(p,5,2,p-2)
        return 'layered cap forces a pencil of at most 3; four-point test rules this out'
    assert m==2
    # A layered cap is impossible by the two-block determinant argument.
    threshold=4 if p==5 else 5
    assert not graph_possible(p,threshold,2,p-2)
    height=threshold-1
    if height<need:
        return 'secant needs larger cap slice'
    assert p==7 and p*(m+2)>3*m+(p+1-3)*height
    complete14()
    return 'actual pair extensions exhausted'
if __name__=='__main__':
    for p in (3,5,7):
        for m in range(2,p):
            print(p,m,result(p,m))
