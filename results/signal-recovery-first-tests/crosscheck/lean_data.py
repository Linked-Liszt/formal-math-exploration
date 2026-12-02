"""Check the data and multiaffinity assumptions used to interpret Check.lean."""
import ast
import json
from pathlib import Path
import re

folder = Path(__file__).resolve().parents[1]
source = (folder/'Check.lean').read_text()
record = json.loads((folder/'diagonal-fibre.json').read_text())

def literal(name):
    block = re.search(rf'^def {name} : [^\n]*? := (#?\[.*?\])\n(?=\n|theorem)',
                      source, re.M | re.S)
    return ast.literal_eval(block[1].replace('#',''))

assert literal('offDiag') == record['matrix']
for i, center in enumerate(record['centers']):
    assert literal(f'z{i}') == list(map(tuple, center))
polynomials = literal('schurPolys')
assert len(polynomials) == 10
for i, polynomial in enumerate(polynomials):
    common = {3,4,5}
    if i:
        common |= {6+(i-1)//3,(i-1)%3}
    for _, monomial in polynomial:
        assert len(monomial) == len(set(monomial)) <= 5
        assert set(monomial) <= common
print('Off-diagonal array, 22 representatives and 10 multiaffine supports match.')
