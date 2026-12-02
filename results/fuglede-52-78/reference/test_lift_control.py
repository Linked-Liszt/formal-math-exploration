import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[1]


class PositiveLift(unittest.TestCase):
    def test_census_to_lift(self):
        # Run in its own interpreter: the three Fuglede results have unrelated
        # modules called projections.py.
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([sys.executable,__file__,tmp],check=True)


def check(work):
    sys.path.insert(0,str(ROOT))
    import certify_final52 as final
    import census52
    import height8
    binaries=[]
    for name in ('lift52','clauses52'):
        binary=work/name
        subprocess.run(['c++','-std=c++20','-O3',ROOT/(name+'.cpp'),'-o',binary],check=True)
        binaries.append(binary)
    direct,encoder=binaries
    with patch.object(final,'CNF',work/'lift.cnf'), patch.object(
            census52,'census',wraps=census52.census) as terminal_census, patch.object(
            height8,'compatible_rows',wraps=height8.compatible_rows) as census:
        final.positive(encoder)
        terminal_census.assert_called_once_with((13,),collect=True)
        census.assert_called_once()
    from lift_control import planted_rows, candidates
    for shift in (0,5):
        rows=planted_rows(shift)
        for _,data in candidates(rows):
            result=subprocess.run([direct,'--first'],input=data,text=True,capture_output=True,check=True)
            if result.stdout.split()[2]=='1':
                break
        else:
            raise AssertionError('no full geometric lift')


if __name__=='__main__':
    if len(sys.argv)==2:
        check(Path(sys.argv[1]))
    else:
        unittest.main()
