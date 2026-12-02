"""Compare the submitted inversion-slice program to a literal enumeration."""
import hashlib
from math import factorial
from pathlib import Path
import os
from subprocess import check_call, check_output

here = Path(__file__).resolve().parent
scratch = here.parents[2] / ".scratch/table-entries-reconstruction/crosscheck"
scratch.mkdir(parents=True, exist_ok=True)
os.environ["TMPDIR"] = str(scratch)

def compile_source(src, name):
    exe = scratch / name
    check_call(["g++", "-std=c++17", "-march=native", "-O3", src, "-o", exe])
    digest = hashlib.sha256(exe.read_bytes()).hexdigest()[:20]
    rows = scratch / digest
    rows.mkdir(exist_ok=True)
    def run(*args):
        dest = rows / ("-".join(map(str, args)) + ".txt")
        if not dest.exists():
            result = check_output([exe, *map(str, args)], text=True)
            temporary = dest.with_suffix(".part")
            temporary.write_text(result)
            temporary.replace(dest)
        return list(map(int, dest.read_text().split()))
    return run

if __name__ == "__main__":
    small = compile_source(here / "small_decks.cpp", "literal")
    submit = compile_source(here.parent / "permutations.cpp", "submitted-decks")
    thresholds = [1,2,3,4,4,4,4,5,5,5]
    for n,threshold in enumerate(thresholds,1):
        orders = set([threshold, max(1,threshold-1)])
        if n in (7,8,9):
            orders.update((3,4,5))
        for k in sorted(orders):
            _,_,distinct,classes,pairs,*slices = small(n,k)
            assert (classes == 0) == (k >= threshold)
            print(n,k,distinct,classes,pairs,flush=True)
            if k == 1:
                rows,ties,actual,*_ = submit(n,k,0)
                assert (rows,actual) == (factorial(n),pairs)
                continue
            m = len(slices)//2
            for inv,(visited,count) in enumerate(zip(slices[:m], slices[m:])):
                rows,ties,actual,*_ = submit(n,k,inv)
                assert (rows,actual) == (visited,count)
    for n in (11,12):
        visited = 0
        for inv in range(n*(n-1)//2+1):
            rows,ties,pairs,*_ = submit(n,5,inv)
            assert ties == pairs == 0
            visited += rows
        assert visited == factorial(n)
        print(n,5,visited,0,0,flush=True)
