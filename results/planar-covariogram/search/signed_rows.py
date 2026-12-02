"""Exact interval recurrence for the signed factor in the six-point lift.

Depth-first search uses O(height^3) working space; records completions on disk.
The row gauge is fixed by common bottom row [0,1].
"""

from collections import Counter
import sys


def delta(prev, older):
    # Coefficients of (x²−x)B_prev +(1−x^-1)A_prev + x(B_older−A_older).
    c = Counter()
    (a, b), (l, r) = prev
    for p, k in ((r + 2, 1), (l + 1, -1), (b, 1), (a - 1, -1)):
        c[p] += k
    if older:
        (a, b), (l, r) = older
        for x in range(a + 1, b + 2):
            c[x] -= 1
        for x in range(l + 1, r + 2):
            c[x] += 1
    return {x: k for x, k in c.items() if k}


def unequal(d):
    if any(abs(v) != 1 for v in d.values()):
        return
    pos = sorted(x for x, v in d.items() if v == 1)
    neg = sorted(x for x, v in d.items() if v == -1)
    if not pos or len(pos) != len(neg):
        return
    if pos[-1] - pos[0] + 1 != len(pos) or neg[-1] - neg[0] + 1 != len(neg):
        return
    a, b = pos[0], pos[-1]
    l, r = neg[0], neg[-1]
    yield (a, b), (l, r)
    if b + 1 < l:
        yield (a, l - 1), (b + 1, r)
    if r + 1 < a:
        yield (r + 1, b), (l, a - 1)


def bounds(rows, side):
    j = len(rows)
    # With two or more previous rows the (i,k)=(0,1) inequality is finite.
    lows = []
    highs = []
    for k in range(1, j):
        lo, hi = rows[k][side]
        for i in range(k):
            a, b = rows[i][side]
            lows.append(((j - i) * (lo - 1) - (j - k) * a) // (k - i) + 1)
            highs.append(-(((j - k) * b - (j - i) * (hi + 1)) // (k - i)) - 1)
    return max(lows), min(highs)


def search(H):
    states = Counter()
    complete = Counter()

    def visit(rows):
        j = len(rows)
        states[j] += 1
        prev = rows[-1]
        d = delta(prev, rows[-2] if j >= 2 else None)
        if not d and prev[0] == prev[1]:
            complete[j] += 1
            print(rows, flush=True)
        if j == H + 1:
            return
        if j >= 2:
            loA, hiA = bounds(rows, 0)
            loB, hiB = bounds(rows, 1)
        if d:
            cand = unequal(d)
        else:
            assert j >= 2
            cand = (
                ((l, r), (l, r))
                for l in range(max(loA, loB), min(hiA, hiB) + 1)
                for r in range(l, min(hiA, hiB) + 1)
            )
        for a, b in cand:
            if j >= 2 and (a[0] < loA or a[1] > hiA or b[0] < loB or b[1] > hiB):
                continue
            visit(rows + [(a, b)])

    visit([((0, 1), (0, 1))])
    print("states by row count", sorted(states.items()), file=sys.stderr)
    print("complete by row count", sorted(complete.items()), file=sys.stderr)


if __name__ == "__main__":
    search(int(sys.argv[1]))
