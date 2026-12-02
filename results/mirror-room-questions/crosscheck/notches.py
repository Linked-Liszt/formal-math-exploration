"""Appendix B.1, varying only the lower boundary at non-root sources."""
from itertools import product
from geometry import certify,from_walls
def boundary(m,choices):
    d=4*(m-1)
    path=[(-2,0),(-1,1),(0,1),(0,2),(1,1),(2,1),(2,2),(3,1),(4,2)]
    for k in range(2,2*m-2):path.extend(((2*k,1),(2*k+1,1),(2*k+2,2)))
    path.extend(((d,1),(d+1,1),(d+2,0)))
    for j in range(m-1,0,-1):
        c=4*j
        if j<m-1:path.extend(((c+3,-1),(c+3,0)))
        path.extend(((c+1,0),(c+1,-1)))
        path.extend([[(c,-1),(c,0)],[(c,0),(c,-1)],[(c,0)],[(c,-2),(c,-1)]][choices[j-1]])
    return path+[(3,-1),(3,0),(1,0),(1,-1),(0,-1),(0,-2),(-1,-1),(-1,0)]
def main():
    assert certify(from_walls([boundary(2,[3])]))[:4]==({(0,0),(4,0)},24,24,0)
    for m in range(2,6):
        for choices in product(range(3),repeat=m-1):
            s,n,l,h,p,f=certify(from_walls([boundary(m,choices)]))
            assert (s,n,h)==({(0,0)},12*m-choices.count(2),0)
    print('Castro 24; 120 notch words')
if __name__=='__main__':main()
