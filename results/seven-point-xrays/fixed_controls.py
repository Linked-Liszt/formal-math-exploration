"""Two published uniqueness controls, with separate checked SAT certificates."""
from pathlib import Path
import sys
from reference.solver import solve


def run(directory):
    for name,src in [('quartet',[(i,0) for i in (0,1,2,5)]),
                     ('collinear7',[(i,0) for i in (0,1,4,6,9,17,23)])]:
        out=solve(src,(-3,5,-3,4),directory/name,'avoid')
        assert isinstance(out,Path)
        print((out.parent/'verdict.json').read_text())


if __name__=='__main__': run(Path(sys.argv[1]))
