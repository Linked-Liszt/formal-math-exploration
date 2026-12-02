"""Seeded exact-spelling comparisons and small independent decision checks."""
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
rng = Random(13007)

from collections import Counter
from itertools import combinations, product
from tempfile import TemporaryDirectory
import subprocess


def counts(word):
    return Counter((word[i],word[j]) for i,j in combinations(range(len(word)),2))


def expected(row):
    free = [i for i,v in enumerate(row) if v=='.']
    answers = set()
    for assignment in product("01", repeat=len(free)):
        bits = dict(zip(free,assignment))
        if any(bits[i]!=bits.get(len(row)-1-i,bits[i]) for i in free):
            continue
        a = ''.join(bits.get(i,str(int(c=='+'))) for i,c in enumerate(row))
        b = ''.join(bits.get(i,str(int(c=='-'))) for i,c in enumerate(row))
        if counts(a)==counts(b):
            answers.add((a,b))
    return answers


with TemporaryDirectory() as work:
    exe = Path(work)/'families'
    subprocess.run(['c++','-std=c++20','-O2',ROOT/'families.cpp','-o',exe],check=True)
    rows = ['..+','+..','..-']
    while len(rows)<203:
        row=''.join(rng.choices('.+-',k=rng.randint(3,8)))
        if row.strip('.'):
            rows.append(row)
    for row in rows:
        outputs=[]
        for n in [str(len(row)),f'{len(row):03d}']:
            out=subprocess.check_output([exe,n,'2','mirror'],input=row+'\n',text=True)
            outputs.append(out)
            pairs=[tuple(line.split()[1:]) for line in out.splitlines() if line.startswith('PAIR')]
            assert len(set(pairs))==len(pairs) and set(pairs)==expected(row), (row,pairs)
        assert outputs[0]==outputs[1]
