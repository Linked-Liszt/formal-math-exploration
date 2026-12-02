"""Run one capped job from the repository root, per README. Fresh scratch = full replay."""
from functools import lru_cache
import json
import math
import os
import hashlib
import pathlib
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCRATCH = ROOT / ".scratch" / HERE.name

# A session tag allows an independent replay without deleting another run.
RUN = SCRATCH / os.environ.get("A18_REPLAY", "original")
RUN.mkdir(parents=True, exist_ok=True)

@lru_cache(maxsize=None)
def checkpoint_dir(executable):
    digest = hashlib.sha256((SCRATCH/executable).read_bytes()).hexdigest()[:20]
    target = RUN / digest
    target.mkdir(exist_ok=True)
    return target

def row(executable, args):
    dest = checkpoint_dir(executable) / (executable + "-" + "-".join(map(str, args)) + ".json")
    if not dest.exists():
        raw = subprocess.check_output([SCRATCH / executable, *map(str, args)], text=True)
        data = list(map(int, raw.split()))
        tmp = dest.with_suffix(".new")
        tmp.write_text(json.dumps(data))
        tmp.replace(dest)
    return json.loads(dest.read_text())

def perms(n, k):
    total = candidates = count = 0
    witness = None
    mahonian = [1]
    for length in range(2,n+1):
        prev = mahonian
        mahonian = [sum(prev[max(0,i-length+1):i+1]) for i in range(len(prev)+length-1)]
    for inv in range(1 if k == 1 else n*(n-1)//2 + 1):
        visited, ties, pairs, left, right = row("permutations", (n,k,inv))
        assert visited == (math.factorial(n) if k==1 else mahonian[inv])
        total += visited
        candidates += ties
        count += pairs
        if pairs and witness is None:
            witness = [format(x, f"0{n}x") for x in (left,right)]
    assert total == math.factorial(n)
    print(n,k,total,candidates,count,witness, flush=True)
    return count

if __name__ == "__main__":
    for n,k in enumerate([1,2,3,4,4,4,4,5,5,5,5,5],1):
        collisions = perms(n,k)
        assert collisions == 0
        # At each jump in threshold check that the previous order fails.
        if n in (2,3,4,8):
            collisions = perms(n,k-1)
            assert collisions > 0
