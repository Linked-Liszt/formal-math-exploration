"""CEHV Theorem 1.1 at M=2,N=4. Integer Hermitian measurement matrix."""
from itertools import permutations
from math import prod

def row(frame_vector):
    (a,b),(c,d) = frame_vector  # Gaussian integers as pairs
    # H12 = u+i*v. 2 Re(conj(phi1)*phi2*(u+i*v)).
    return [a*a+b*b,c*c+d*d,2*(a*c+b*d),2*(b*c-a*d)]

def det(matrix):
    return sum((-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])
               * prod(matrix[i][j] for i,j in enumerate(p)) for p in permutations(range(4)))

def run():
    one,zero,im = (1,0),(0,0),(0,1)
    frame = [(one,zero),(zero,one),(one,one),(one,im)]
    rows = list(map(row,frame))
    assert det(rows) == -4
    assert det(rows[:3]+[row((one,(-1,0)))]) == 0
    print('four complex two-dimensional measurements: determinant',det(rows))
if __name__ == '__main__':
    run()
