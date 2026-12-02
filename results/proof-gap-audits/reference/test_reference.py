"""Run with the tools-env Python from any directory."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from itertools import product
from reference.branches import axial_full_exception, lift_branch
from sympy import Matrix, I
from verify import signs, shells, twins, interior_signs
from reference.axis_scan import axis_scan, leading_blocks
from reference.exact_ct import rank, optimal_count
from detector import designs, detector_rank


def test():
    assert optimal_count(1)==1 and optimal_count(2)==2
    assert rank(2,2,[(0,0),(1,0)])==8
    assert rank(2,2,[(1,1),(1,1)])<8
    assert [optimal_count(n) for n in (3,6,7,10,11,14,15,18,19,22,23,26)]==[2,2,3,3,4,4,5,5,6,6,7,7]
    assert rank(3,1,[(0,0)])==9
    assert rank(3,*designs(3))==27
    for n in range(2,8):
        assert detector_rank(n,*designs(n))[1]==n**3
    A=dict.fromkeys(product((-1,0,1),repeat=2),2)
    for z in (0,1):
        B=A.copy()
        B[-1,z]-=1
        B[1,z]+=1
        assert axial_full_exception(A,B)==(z==0)
    assert not axial_full_exception(A,A)
    P=Matrix([[1],[1]])
    assert lift_branch(P,Matrix([1]),Matrix([I]))==Matrix([1])
    assert lift_branch(P,Matrix([1]),Matrix([2])) is None
    for n in range(2,17):
        d,slopes=axis_scan(n)
        assert len(slopes)==(n+2)//2 and max(map(abs,slopes))<d
        if n<=3:
            assert detector_rank(n,d,[(a,0) for a in slopes])[1]==n**3
        blocks=leading_blocks(n)
        assert len(blocks)==n and all(len(set(row))==n for row in blocks)
    signs()
    interior_signs()
    twins()
    shells()


if __name__=='__main__':
    test()
    print('Reference tests passed.')
