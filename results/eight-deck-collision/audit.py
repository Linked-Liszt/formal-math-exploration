"""Compare a checkpointed replay with the public census and literal witness lists."""
import csv
import itertools
from math import comb
import subprocess
from collections import defaultdict
import sys
from pathlib import Path

from verify import PAIRS, deck, difference


def rows(path):
    return [line.split() for line in path.read_text().splitlines()]


def done(lines):
    assert lines[-1][0] == "DONE"
    return list(map(int, lines[-1][1:]))


def pairs(lines):
    return {tuple(r[1:]) for r in lines if r[0] == "PAIR"}


def check(root, row):
    n, k = int(row["n"]), int(row["k"])
    mode = row["domain"]
    expected_d = int(row["one_mark_candidates"])
    expected_pairs = int(row["pairs"])
    if mode == "general" and n <= 63:
        log = rows(root/f"general-{n}")
        nn, kk, even, odd, d, _ = done(log)
        assert (nn,kk) == (n,k)
        actual = pairs(log)
    elif mode in ("general", "padded"):
        folder = root/(f"unrestricted-{n}" if mode == "general" else f"padded-{n}")
        d = 0
        for b in range(128):
            part = rows(folder/f"{b}.log")
            assert part[-1] == ["MATCH",str(n),str(b),str(len(part)-1)]
            d += len(part)-1
        even = int(rows(folder/"even.log")[0][-1])
        odd = int(rows(folder/"odd.log")[0][-1])
        log = rows(folder/"completions")
        nn, kk, _, systems, _, count = done(log)
        actual = pairs(log)
        assert (nn,kk,systems,count) == (n,k,d,len(actual))
    elif mode == "reversal":
        files = ([root/f"rev-{n}"] if n<=100 else
                 [root/f"parallel-{n}"/f"{i}.log" for i in range(243)])
        d, count, actual = 0, 0, set()
        for f in files:
            log = rows(f)
            nn, kk, _, diffs, _, found = done(log)
            assert (nn,kk) == (n,k)
            d += diffs
            count += found
            actual.update(pairs(log))
        assert count == len(actual)
    else:
        raise ValueError(mode)
    if mode != "reversal":
        assert (even,odd) == (int(row["even_halves"]),int(row["odd_halves"]))
    assert (d,len(actual)) == (expected_d,expected_pairs), (mode,n,k,d,actual)
    if n in (67,109) and expected_pairs:
        assert actual == set(PAIRS[k]), (mode,n,k,actual)


def check_padding(root):
    def signs(folder):
        return {line[0] for b in range(128)
                for line in rows(folder/f"{b}.log")[:-1]}
    padded = {s.rstrip(".") for s in signs(root/"padded-72")}
    for n in range(64,68):
        source = signs(root/f"unrestricted-{n}")
        expected = {s for s in source if
                    sum((int(c=="+")-int(c=="-"))*comb(i,8)
                        for i,c in enumerate(s)) == 0}
        assert expected == {s for s in padded if len(s)==n}


def check_completion_solver(exe):
    def run(n, k, ds):
        payload = "".join("".join("+.-"[1-v] for v in d)+"\n" for d in ds)
        out = subprocess.run([str(exe),str(n),str(k),"all"],input=payload,
                             text=True,capture_output=True,check=True)
        return pairs([line.split() for line in out.stdout.splitlines()])

    words = ["".join(t) for t in itertools.product("01", repeat=8)]
    for k in (2,3,4):
        groups = defaultdict(list)
        for w in words:
            groups[tuple(deck(w,k))].append(w)
        expected = {(x,y) for group in groups.values() for x in group for y in group
                    if x[0]=="1" and y[0]=="0" and x[-1]!=y[-1]}
        ds = ((1,)+middle+(last,) for middle in itertools.product((-1,0,1),repeat=6)
              for last in (-1,1))
        assert run(8,k,ds) == expected
    for k in (6,7,8):
        expected = set(PAIRS[k])
        ds = {tuple(difference(x,y)) for x,y in expected}
        assert run(len(PAIRS[k][0][0]),k,ds) == expected


if __name__ == "__main__":
    with Path(__file__).with_name("coverage.tsv").open() as f:
        data = list(csv.DictReader(f, delimiter="\t"))
    root = Path(sys.argv[1])
    exe = Path(sys.argv[2]) if len(sys.argv)>2 else root/"families"
    check_completion_solver(exe.resolve())
    check_padding(root)
    for row in data:
        check(root, row)
    print(f"{len(data)} census rows agree")
