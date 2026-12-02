"""Exact point groups in primitive coordinates and half-lattice blocker classes."""
from itertools import product
from fractions import Fraction as F

def main():
    for g in (0,F(1,2)): # unit-length basis, square or triangular Gram matrix
        def dot(a,b):
            x,y=a;u,v=b
            return x*u+y*v+g*(x*v+y*u)
        # norm >= (1-g)*(x*x+y*y), so every unit vector occurs here.
        short=[v for v in product(range(-1,2),repeat=2) if dot(v,v)==1]
        syms=[(a,b) for a,b in product(short,repeat=2) if dot(a,b)==g]
        reflections=[(a,b) for a,b in syms if a[0]*b[1]-b[0]*a[1]==-1]
        assert (len(short),len(reflections))==((4,4) if not g else (6,6))
        residues={(x%2,y%2) for x,y in short}
        if not g:residues.add((1,1)) # the cell centre, in doubled coordinates
        assert residues=={(0,1),(1,0),(1,1)}
        print(len(syms),'linear symmetries;',len(reflections),'reflections;',sorted(residues))
if __name__=='__main__':main()
