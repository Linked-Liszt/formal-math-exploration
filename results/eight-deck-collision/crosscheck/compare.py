"""Compare independent, finished outputs with the submitted data."""
import csv
import sys
from collections import Counter
from pathlib import Path
from literals import ROOT, rows

s=Path(sys.argv[1])
by_mode={}
with (ROOT/"coverage.tsv").open() as f:
    for record in csv.DictReader(f,delimiter="\t"):
        by_mode[record["domain"],int(record["n"])]=tuple(int(record[key]) for key in ("one_mark_candidates","pairs"))

def load_pairs(files):
    return [tuple(line.split()) for f in files for line in f.read_text().splitlines()]

def ladder_rows(n,k):
    # The COMPLETE marker comes only after all scan-code intervals are saved.
    log=(s/"ladder.log").read_text().splitlines()
    line,=[x for x in log if x.startswith(f"COMPLETE {n} {k} ")]
    size,stride=map(int,line.split()[-2:])
    paths=[s/f"d-{n}-{k}"/f"{i}.ok" for i in range(0,size,stride)]
    vs=[v for p in paths for v in p.read_text().splitlines()]
    assert all(len(v)==n and v[0]=="+" for v in vs) and len(vs)==len(set(vs))
    return vs

for n,k in ((48,7),(55,8),(67,8),(72,9)):
    vs=ladder_rows(n,k)
    pairs=load_pairs([s/f"pairs-{n}-{k}"])
    expected=rows[k] if n in (48,67) else []
    assert sorted(pairs)==sorted(expected)
    by_len=Counter(len(v.rstrip(".")) for v in vs)
    if k==8:
        for m in range(k,n+1):assert by_len[m]==by_mode["general",m][0]
    if k==9:assert (len(vs),len(pairs))==by_mode["padded",n]
    print("unrestricted",n,k,len(vs),len(pairs))

if "--reverse" in sys.argv:
    for n in [48,*range(64,110)]:
        d=s/f"r-{n}"
        pairs=load_pairs([d/f"{i}.pairs" for i in range(81)])
        k=7 if n==48 else 9
        total=0
        for i in range(81):
            nn,kk,count=map(int,(d/f"{i}.count").read_text().split())
            assert (n,k)==(nn,kk)
            prefix="+"+"".join(".+-"[i//3**j%3] for j in range(4))
            with (d/f"{i}.ok").open("rb") as f:
                assert count==sum(1 for line in f if line.startswith(prefix.encode()) and len(line)==n+1)
            total+=count
        if n==48 or n<=72:
            # Independently regenerate these same signs in the unrestricted lattice search.
            general=ladder_rows(48,7) if n==48 else ladder_rows(72,9)
            signs={v.rstrip(".") for v in general}
            expected={v for v in signs if len(v)==n and v==v[::-1].translate(str.maketrans("+-","-+"))}
            observed={v for i in range(81) for v in (d/f"{i}.ok").read_text().splitlines()}
            assert expected==observed and total==len(observed)
        if n!=48:assert (total,len(pairs))==by_mode["reversal",n]
        assert sorted(pairs)==sorted(rows[k] if n in (48,109) else [])
        print("reversal",n,k,total,len(pairs))

if "--submitted-signs" in sys.argv:
    # Optional comparison only, after the independent run has terminated.
    for n,k in [(64,8),(65,8),(66,8),(67,8),(72,9)]:
        if k==8:
            independent={v.rstrip(".") for v in ladder_rows(67,8) if len(v.rstrip("."))==n}
            folder=s.parent/f"unrestricted-{n}"
        else:
            independent=set(ladder_rows(n,k));folder=s.parent/f"padded-{n}"
        observed=[v for i in range(128) for v in (folder/f"{i}.log").read_text().splitlines()[:-1]]
        assert len(observed)==len(independent) and set(observed)==independent
        print("identical submitted difference list",n,k,len(observed))
