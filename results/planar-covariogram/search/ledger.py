"""Write all distinct verified collision certificates from both searches."""

import json, sys
from pathlib import Path

from audit import collision_groups, factors
from structured_audit import pairkey, vertices
from verify import fill, profile, norm, neg


def ledger(limit, newton_file):
    reps = {}
    for n in range(3, limit + 1):
        for key, rows in collision_groups(Path(f"hit{n}")):
            if len(rows) == 1:
                continue
            assert len(rows) == 2
            a, b = rows[0][1], rows[1][1]
            k = pairkey(a, b)
            assert k not in reps
            reps[k] = [a, b, ["cardinality"]]
    with Path(newton_file).open() as f:
        for line in f:
            a, b = vertices(line), vertices(next(f))
            next(f)
            next(f)
            record = reps.setdefault(pairkey(a, b), [a, b, []])
            if "newton" not in record[2]:
                record[2].append("newton")
    for a, b, searches in reps.values():
        A, B = fill(a), fill(b)
        assert profile(A) == profile(B) and norm(B) not in (norm(A), norm(neg(A)))
        s, t = factors(A, B)
        rec = dict(searches=searches, n=len(A), A_hull=a, B_hull=b, S=s, T=t)
        print(json.dumps(rec, separators=(",", ":")))


if __name__ == "__main__":
    ledger(int(sys.argv[1]), sys.argv[2])
