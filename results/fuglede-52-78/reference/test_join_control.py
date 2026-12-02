from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[1]


class PositiveJoin(unittest.TestCase):
    def test_unrestricted_partial_join(self):
        with tempfile.TemporaryDirectory() as tmp:
            n=subprocess.check_output([sys.executable,__file__,tmp,'partial'],text=True)
            self.assertEqual(int(n),2)

    def test_six_axes(self):
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([sys.executable,__file__,tmp],check=True)


def check(work):
    sys.path.insert(0,str(ROOT))
    import certify_join as join
    cnf=work/'join.cnf'
    with patch.object(join,'formula',wraps=join.formula) as encode:
        join.controls(cnf)
        assert all(call.args[2]==6 for call in encode.call_args_list)
    import coupling
    from math import comb
    original = coupling.grids
    def grids(slopes):
        seen = set()
        for grid in original(slopes):
            seen.add(tuple(grid))
            yield grid
        assert len(seen)==comb(13,6), "adapted cylinder catalogue is incomplete"
    with patch.object(coupling,"grids",grids):
        join.planted_join(cnf,join.SIX_MASKS[2],((0,0),(1,0),(0,11),(1,1),(2,2),(8,1)))


def full_catalogue(work):
    """Maximum feasible partial-join threshold over the production words and masks."""
    sys.path.insert(0,str(ROOT))
    from certify_join import SIX_MASKS, sequences, signatures, formula
    from coupling import join
    words=sequences()
    domains=[signatures(mask) for mask in SIX_MASKS]
    for required in range(5,0,-1):
        for rows in domains:
            if join(rows,words,required):
                path=work/'partial.cnf'
                formula(rows,words,required).to_file(path)
                for solver in ('kissat','cadical'):
                    assert subprocess.run([solver,'-q',path],capture_output=True).returncode==10
                return required
    raise AssertionError('no partial join')


if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[2]=='partial':
        print(full_catalogue(Path(sys.argv[1])))
    elif len(sys.argv)==2:
        check(Path(sys.argv[1]))
    else:
        unittest.main()
