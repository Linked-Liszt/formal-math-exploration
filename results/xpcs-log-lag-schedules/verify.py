#!/usr/bin/env python3
"""EXP-03 / run W4-C exact checks (integer and rational arithmetic only; no floats in any decision).

1. Theorem 1 (PROOF.md) tested: every set of N integers in [0, T] has lags in at most 2N - 3 octave bins
   (exhaustive: N <= 5 with T = 80, N = 6 with T = 40).  Also re-checks the 'one endpoint removal loses <= 2 bins'
   observation (not used in the proof) on the same ranges.
2. Theorem 2: {0} U {4^j : j < N-1} hits octave bins 0..2N-4 (so f_1(N,2) = 2N-3 with tau0 = 1), N = 2..30.
3. Below r = 2 the bound fails: explicit rational witnesses with more than 2N - 3 bins [r^k, r^(k+1)),
   r = 8/5 (N = 4) and r = 3/2 (N = 4..7), checked exactly.
4. Multiplicity m (r = 2, integer times, tau0 = 1): largest K such that bins 0..K-1 each hold >= m frame pairs,
   by exhaustive search over schedules inside [0, 2^K] (WINDOW-RESTRICTED: not proved without loss of generality
   for m = 2), N <= 6, m = 2; m = 3 over all schedules (gaps <= 2^K, proved WLOG), N <= 7; and the Fibonacci schedule's octave multiplicities for comparison.
Run: lean/capped.sh -m 6G python3 results/xpcs-log-lag-schedules/verify.py   (about 2-3 minutes)
"""
import itertools
import time
from fractions import Fraction as F

t0 = time.time()


def octave(d):  # floor(log2 d), d >= 1 integer
    return d.bit_length() - 1


def obins(P):
    return {octave(b - a) for a, b in itertools.combinations(P, 2)}


# 1. Theorem 1 on integer sets
for N, T in ((3, 80), (4, 80), (5, 80), (6, 40)):
    worst = 0
    endfail = 0
    for rest in itertools.combinations(range(1, T + 1), N - 1):
        P = (0,) + rest
        S = obins(P)
        worst = max(worst, len(S))
        assert len(S) <= 2 * N - 3, P
        if min(len(S - obins(P[1:])), len(S - obins(P[:-1]))) > 2:
            endfail += 1
    print("1. N=%d, all integer sets in [0,%d]: max octave bins %d <= 2N-3=%d; endpoint-removal failures %d"
          % (N, T, worst, 2 * N - 3, endfail), flush=True)

# 2. construction
for N in range(2, 31):
    P = [0] + [4 ** j for j in range(N - 1)]
    S = obins(P)
    assert set(range(2 * N - 3)) <= S and len(S) == 2 * N - 3, N
print("2. {0} U {4^j}: bins exactly 0..2N-4 for N = 2..30", flush=True)


# 3. exact witnesses below r = 2
def rbin(d, r):
    k = 0
    while d >= r ** (k + 1):
        k += 1
    while d < r ** k:
        k -= 1
    return k


def rbins(P, r):
    return {rbin(b - a, r) for a, b in itertools.combinations(P, 2)}


WIT = {  # found by a float hill-climb (scratch), then rounded; every claim below is re-checked exactly here
    (F(8, 5), 4): [F(0), F(7351907966801037, 70368744177664), F(4924258073268415, 17592186044416),
                   F(1588189252484169, 2199023255552)],
    (F(31, 20), 4): [0, 7930, 22962, 57599],
    (F(31, 20), 5): [0, 263, 367, 420, 1131],
    (F(31, 20), 6): [0, 55938, 81789, 218837, 833712, 2036316],
    (F(31, 20), 7): [0, 6264, 6286, 6294, 6298, 7377, 10042],
    (F(3, 2), 4): [0, 15700, 21963, 56955],
    (F(3, 2), 5): [0, 2086, 2866, 3466, 19347],
    (F(3, 2), 6): [0, 54, 126, 320, 943, 2413],
    (F(3, 2), 7): [0, 24967, 25089, 25127, 25141, 25150, 25432],
}
for (r, N), P in WIT.items():
    S = sorted(rbins(P, r))
    assert len(S) > 2 * N - 3
    print("3. r=%s N=%d: %d bins > 2N-3=%d: %s" % (r, N, len(S), 2 * N - 3, S), flush=True)


# 4. multiplicity (window-restricted)
def covers(P, K, m):
    cnt = [0] * K
    for a, b in itertools.combinations(P, 2):
        k = octave(b - a)
        if k < K:
            cnt[k] += 1
    return all(c >= m for c in cnt)


def feasible(N, K, m, proved_window):
    # proved_window=False: times inside [0, 2^K] (restriction, not proved WLOG for m >= 2).
    # proved_window=True: consecutive gaps <= 2^K, which IS without loss of generality: shrinking a gap >= 2^K to
    # 2^K keeps every pair with lag < 2^K and creates no new lag below 2^K.
    T = 2 ** K

    def dfs(times, cnt):
        if all(c >= m for c in cnt):
            return list(times)
        n = len(times)
        if n == N:
            return None
        deficit = sum(max(0, m - c) for c in cnt)
        if deficit > sum(range(n, N)):
            return None
        hi = times[-1] + T if proved_window else T
        for t in range(times[-1] + 1, hi + 1):
            c2 = list(cnt)
            for a in times:
                k = octave(t - a)
                if k < K:
                    c2[k] += 1
            res = dfs(times + [t], c2)
            if res:
                return res
        return None

    return dfs([0], [0] * K)


fib = [0, 1, 2]
while len(fib) < 20:
    fib.append(fib[-1] + fib[-2])
for m in (2, 3):
    for N in range(3, 7 if m == 2 else 8):
        K, sol = 0, None
        while True:
            s = feasible(N, K + 1, m, m == 3)
            if s is None:
                break
            K, sol = K + 1, s
        fK = 0
        while covers(fib[:N], fK + 1, m):
            fK += 1
        print("4. m=%d N=%d: max K (%s) = %d, e.g. %s | Fibonacci first N: %d octaves"
              % (m, N, "gaps <= 2^K, exact" if m == 3 else "window [0,2^K] only", K, sol, fK), flush=True)
# 5. the m = 2 family {0, 1} U {4^j + 1 : 0 <= j <= N-3} (PROOF.md, Theorem 5): >= 2 pairs in octaves 0..2N-6
for N in range(4, 21):
    P = [0, 1] + [4 ** j + 1 for j in range(N - 2)]
    assert len(set(P)) == N and covers(P, 2 * N - 5, 2), N
print("5. {0,1} U {4^j+1}: >= 2 pairs in each of octaves 0..2N-6 for N = 4..20", flush=True)
print("runtime %.1f s" % (time.time() - t0))
