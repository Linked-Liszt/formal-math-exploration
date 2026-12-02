"""Run via lean/capped.sh -m 6G python3 -B .../controls.py SCRATCH."""
from collections import Counter
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import os
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
work = Path(sys.argv[1]).resolve()
work.mkdir(exist_ok=True, parents=True)
os.environ["TMPDIR"] = str(work)

def build(source, dest):
    exe = work / dest
    subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", source, "-o", exe], check=True)
    return exe

def run(exe, *args):
    line = subprocess.check_output([exe, *map(str, args)], text=True).strip()
    print(line, flush=True)
    return line.split()

def positive(tokens, n, k, offset):
    assert tokens[0] == "FOUND"
    points = list(map(int,tokens[offset:]))
    assert len(set(points)) == len(points) == k and all(0 <= i < n for i in points)
    counts = Counter((i-j) % n for i in points for j in points)
    lo, hi_count = divmod(k*(k-1), n-1)
    assert Counter(counts[h] for h in range(1,n)) == {lo:n-1-hi_count,lo+1:hi_count}

a = build(root/"ads54.cpp", "a54")
positive(run(a,25,15,-1),54,25,1)
for k, majority in ((8,5),(11,7)):
    assert run(a,k,majority,-1)[0] == "EXHAUST"

# Change only the list of supported CLI weights, preserving the actual search.
source = (root/"ads55.cpp").read_text()
needle = "(k!=2 && k!=3 && (k<24 || k>26))"
assert source.count(needle) == 1
expanded = work/"allow_controls.cpp"
expanded.write_text(source.replace(needle,f"({needle} && k!=4 && k!=8 && k!=11 && k!=21)"))
b = build(expanded, "a55")
for k in (2,3,4,21):
    positive(run(b,k,0,1),55,k,2)
for k in (8,11):
    assert run(b,k,0,1)[0] == "EXHAUST"

def moments(seq):
    # Expand the orbit measure on exponent vectors (commutative monomials).
    orbit = [seq[i:] + seq[:i] for i in range(6)]
    return [sum(prod(rotation[j] for j in monomial) for rotation in orbit)
            for d in range(6) for monomial in combinations_with_replacement(range(6),d)]

for x,y in [
    ((4,6,5,2,0,1),(4,1,0,2,5,6)),
    ((5,10,12,9,4,2),(4,9,12,10,5,2)),
]:
    assert sorted(x)==sorted(y) and all(x[i:]+x[:i]!=y for i in range(6))
    assert moments(x) == moments(y)
    assert moments(x) != moments((y[1],y[0],*y[2:]))
    print("462 commutative monomials agree, swapped-entry control fails")
# Deliberately break the supplied witness at runtime and require its checker to object.
sys.path.insert(0,str(root))
import verify
verify.Y = (1,4,0,2,5,6)
try:
    verify.trace()
except AssertionError as ex:
    print("submitted checker rejected bad permutation at", ex)
else:
    raise AssertionError("bad permutation accepted")

# Inject the zero target and replace the final ADS predicate with an
# independent observer. The production enumeration loops are unchanged.
start = source.index("bool test(")
end = source.index("// Check the inverse-transform", start)
observer = r"""
std::vector<U> emitted;
bool test(U mask, int, U) {
    for (int h=0; h<55; ++h) {
        int count=std::popcount(mask & ((mask >> h) | (mask << (55-h))));
        if (count % 2) throw std::logic_error("wrong zero-norm preimage");
    }
    emitted.push_back(mask);
    return false;
}
"""
source = source[:start] + observer + source[end:]
start = source.index("U parity=h")
source = source[:start] + "U parity=0" + source[source.index(";",start):]
at = source.index('std::cout<<"EXHAUST')
source = source[:at] + r"""
    std::sort(emitted.begin(),emitted.end());
    if (emitted.size()!=2097151 ||
        std::adjacent_find(emitted.begin(),emitted.end()) != emitted.end())
        throw std::logic_error("zero-norm count or duplicate");
    std::cout << emitted.size() << " distinct zero-norm masks; ";
""" + source[at:]
zero = work/"zero_norm.cpp"
zero.write_text(source)
assert run(build(zero,"zero55"),2,0,3)[0] == "2097151"
