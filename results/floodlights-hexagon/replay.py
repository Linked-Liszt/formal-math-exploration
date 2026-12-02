"""Replay the exact certificates. FLOOD_GRAPH may point to the optional C++ accelerator."""

import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import boxes
import equi
import tail
import verify
import graph

HERE = Path(__file__).resolve().parent


def controls():
    # Independently enumerate every permitted block selection on tiny grids.
    for q in (1, 2):
        for n in (2, 3):
            rows = (1 << n) - 1
            for a, b in product(range(n + 1), repeat=2):

                def paid(k):
                    return [
                        sum(
                            1 << i
                            for i in range(n)
                            if any(j <= i < j + q for j in starts)
                        )
                        for starts in combinations(range(n), k)
                    ]

                covers = {
                    sum(
                        1 << (i * n + j)
                        for i, j in product(range(n), repeat=2)
                        if ((r >> i) | (c >> j)) & 1
                    )
                    for r, c in product(paid(a), paid(b))
                }
                for full in range(1 << (n * n)):
                    if q == 1:
                        graph_rows = [(full >> (i * n)) & rows for i in range(n)]
                        assert graph.possible(graph_rows, a, b) == any(
                            not full & ~t for t in covers
                        )
                    # Exercise the complete decision path, including any external backend,
                    # on the extreme and asymmetric masks. Arbitrary unused lamps are allowed.
                    if full in (1, (1 << (n * n)) - 1, (1 << (n * n)) - 4):
                        assert graph.exclude([[0]] * 3, full, n, n, a, b, q) == all(
                            full & ~t for t in covers
                        )
    # Direct literal enumeration on sparse graphs whose labels cross limb
    # boundaries. Each chosen block can begin at its first target index.
    from random import Random

    rng = Random(55832)
    for shift in (0, 61, 125, 246):
        n = shift + 9
        for q in (2, 3, 4):
            for _ in range(6):
                edges = [
                    (shift + i, shift + j)
                    for i, j in product(range(9), repeat=2)
                    if (i < 4) == (j < 4) and rng.random() < 0.40
                ]
                if not edges:
                    continue
                a, b = rng.randrange(4), rng.randrange(4)

                def selections(cap):
                    starts = range(shift, shift + 9)
                    return [
                        sum(
                            1 << i
                            for i in starts
                            if any(j <= i < j + q for j in chosen)
                        )
                        for chosen in combinations(starts, cap)
                    ]

                full = sum(1 << (i * n + j) for i, j in edges)
                direct = any(
                    all((r >> i | c >> j) & 1 for i, j in edges)
                    for r, c in product(selections(a), selections(b))
                )
                assert graph.exclude([[0]] * 3, full, n, n, a, b, q) == (not direct)
    print("small and high-index graph controls passed", flush=True)


def run(what):
    if what in ("all", "positive"):
        equi.replay(HERE / "equi.json")
        boxes.replay()
        import aperture

        aperture.replay()
    if what in ("all", "negative"):
        controls()
        lines = (HERE / "ranges.txt").read_text().splitlines()
        covered = set()
        for line in lines:
            n, m, r, l, y, phase, q, pb, tilt = line.split()
            n, m, q = int(n), int(m), int(q)
            assert not covered.intersection(range(n, m + 1))
            assert verify.check(
                n,
                Fraction(r),
                Fraction(l),
                Fraction(y),
                float(phase),
                1.002,
                q,
                phase_b=float(pb),
                vertical=Fraction(tilt),
                last=m,
            )
            covered.update(range(n, m + 1))
        assert tail.certify(110, 2, 3, 2, 3.61, 3.609, 0.513, 3)
        first = 110
        while first - 1 in covered:
            first -= 1
        print(
            "excluded below the tail:",
            sorted(i for i in covered if i < first),
            "and all sizes from",
            first,
            flush=True,
        )
        from witness import check_witness

        check_witness()


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    assert mode in ("positive", "negative", "all")
    run(mode)
