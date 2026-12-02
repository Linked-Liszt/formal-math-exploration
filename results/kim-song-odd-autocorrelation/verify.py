"""Integer census, streaming words. Memory O(n^2), except small orbit at n=10.
Optional --scan executable accelerates generation only. t and n-t have
opposite correlations and the central lag is zero.
"""
import argparse
import math
import subprocess


def correlations(word, n):
    mask = (1 << n) - 1
    doubled = word | ((mask ^ word) << n)
    return [n - 2 * (((doubled >> t) ^ word) & mask).bit_count()
            for t in range(1, n)]


def support(word, n):
    return {(i if word >> i & 1 else i + n) for i in range(n)}


def deletions(points, n):
    for z in points:
        remaining = points - {z}
        counts = [0] * (2*n)
        for a in remaining:
            for b in remaining:
                counts[(a-b) % (2*n)] += 1
        if all(c == (n-1 if t == 0 else 0 if t == n else n//2-1)
               for t, c in enumerate(counts)):
            yield z


def scan_words(n, executable):
    if executable:
        with subprocess.Popen([executable, str(n)], stdout=subprocess.PIPE) as proc:
            yield from map(int, proc.stdout)
            if proc.wait():
                raise RuntimeError("generator failed")
    else:
        for w in range(1 << (n-1)):
            if max(map(abs, correlations(w, n))) <= 2:
                yield w


def census(n, executable):
    # Complement is translation by n in the doubled word.
    found = [0, 0]
    least = [0, 0]
    for w in scan_words(n, executable):
        assert max(map(abs, correlations(w, n))) <= 2
        inside = any(True for _ in deletions(support(w, n), n))
        found[inside] += 2
        if all(any((w >> i ^ w >> ((i+t) % n)) & 1 for i in range(n))
               for t in range(1, n) if n % t == 0):
            least[inside] += 2
    print(n, "all (inside,outside)", found[::-1], "least period", least[::-1], flush=True)
    return found


def construct_ten():
    """Forward check of Theorem 1, filling the missing opposite pair."""
    outputs = set()
    for missing in range(10):
        residues = [i for i in range(10) if i != missing]
        for choices in range(1 << 9):
            d = {r + 10*((choices >> j) & 1) for j,r in enumerate(residues)}
            if any(sum((x+t)%20 in d for x in d) != 4 for t in range(1,10)):
                continue
            # t=10 is excluded by the representatives, -t has the same count.
            for z in (missing, missing+10):
                zeros = d | {z}
                outputs.add(sum(1 << i for i in range(10) if i not in zeros))
    return outputs


def witness():
    n = 10
    w = int("1001010000"[::-1], 2)  # index 0 is the first printed character
    assert correlations(w, n) == [0, 2, 0, -2, 0, 2, 0, -2, 0]
    points = support(w, n)
    orbit = {frozenset((u*i+k) % 20 for i in points)
             for u in range(20) if math.gcd(u, 20) == 1 for k in range(20)}
    assert all(not list(deletions(h, n)) for h in orbit)
    print("affine orbit size", len(orbit))
    rotations = [w >> t | ((w % (1 << t)) << (n-t)) for t in range(n)]
    print("ordinary right-index offsets giving construction",
          [t for t,v in enumerate(rotations) if list(deletions(support(v,n), n))])
    assert list(deletions(support(rotations[3], n), n)) == [18]
    assert len(set(rotations)) == n
    periodic_decimation = sum(((w >> ((7*i) % n)) & 1) << i for i in range(n))
    assert list(deletions(support(periodic_decimation, n), n)) == [16]

    # Armario--Flannery, Table 1, k=5. +1 is bit 0.
    old_orbits = []
    for runs in [(2,1,1,1,5), (3,1,2,1,3)]:
        bits = "".join(str(k % 2)*r for k,r in enumerate(runs))
        h = support(int(bits[::-1],2), n)
        old_orbits.append({frozenset((u*i+k)%20 for i in h)
                           for u in range(20) if math.gcd(u,20) == 1
                           for k in range(20)})
    assert orbit == old_orbits[0]
    assert {(i+1)%20 for i in support(int("0010100000"[::-1],2), n)} == points
    assert len(old_orbits[1]) == 20 and old_orbits[0].isdisjoint(old_orbits[1])
    outside = {frozenset(support(v,n)) for v in range(1<<n)
               if max(map(abs, correlations(v,n))) <= 2
               and not list(deletions(support(v,n),n))}
    assert outside == old_orbits[0] | old_orbits[1]
    generated = construct_ten()
    assert len(generated) == 80
    assert generated == {v for v in range(1<<n) if list(deletions(support(v,n),n))}
    print("Forward construction: 80 indexed words; 60 omissions in two published orbits.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("lengths", type=int, nargs="*", default=[10, 12, 14])
    parser.add_argument("--scan")
    args = parser.parse_args()
    witness()
    for n in args.lengths:
        census(n, args.scan)
