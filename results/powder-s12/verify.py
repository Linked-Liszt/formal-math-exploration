#!/usr/bin/env python3
"""Standalone exact checks for results/powder-s12 (S12 of the powder ladder, lead LAT-02).

Standard library only, exact integer arithmetic throughout.  Default run: about 1 minute, < 1 GB.
From the repository root:
    lean/capped.sh -m 4G python3 results/powder-s12/verify.py
Options:
    --big N     also compile (gcc) and run the embedded C sieve for the two binary tests up to N
                (N = 3e9: about 1.5 GB, a few minutes); binary written to .scratch/powder-s12/
    --hecke     also print the p-neighbour matrices of both genera for p = 2, 5, 11, 13 (exploratory)

Sections:
 1. Ternary value sets of s12a, s12b up to T (theta enumeration with exact square-completion bounds):
    equal; on n = 1 mod 3 both miss only n = 1; none represents n = 2 mod 3.
 2. The two binary tests of S12Binary.lean (via norm sieves) agree with the ternary forms on
    n = 1 mod 3 up to T, and both succeed for every n = 1 mod 3 with 1 < n <= B.
 3. The polynomial identities used in XrayMath/PowderS12 (scaling, squaring, halving, reflection),
    checked exactly on random integers, and the square-closure construction run end to end.
 4. The two cores of Statement.lean checked directly: S12SquarefreeCore up to B,
    S12PrimeSquareCore for all primes p = 2 mod 3, 5 < p < P.  Also the remark that "B(2p) with U
    even" fails at p = 29 (why the prime-square hypothesis is stated for B(p^2) itself).
"""
import random
import sys
import time
from math import isqrt

T = 30000        # ternary enumeration bound
BND = 3000000    # binary-test bound in pure Python
P = 5000         # prime-square core bound (direct search; --big covers p^2 <= N)

S12A = (4, 6, 7, 3, 2, 3)
S12B = (4, 4, 6, 0, -3, -2)
COMP = {"A1": (1, 6, 24, -3, 0, 0), "A2": (1, 7, 22, -5, -1, 1), "B1": (1, 4, 22, -2, -1, 1)}
SUPA = (1, 3, 6, -3, 0, 0)
SUPB = (1, 3, 4, -3, -1, 0)


def tern(f, x, y, z):
    a, b, c, r, s, t = f
    return a*x*x + b*y*y + c*z*z + r*y*z + s*x*z + t*x*y


def theta(f, N):
    """r[n] for 0 <= n <= N, by exact square completion (x innermost)."""
    a, b, c, r, s, t = f
    M = [[2*a, t, s], [t, 2*b, r], [s, r, 2*c]]
    D = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]**2) - M[0][1]*(M[0][1]*M[2][2]-M[1][2]*M[0][2])
         + M[0][2]*(M[0][1]*M[1][2]-M[1][1]*M[0][2]))
    cz = M[0][0]*M[1][1]-M[0][1]**2
    zmax = isqrt(2*N*cz//D) + 1
    out = [0]*(N+1)
    A2, B2c, C2 = 4*a*b-t*t, 4*a*r-2*t*s, 4*a*c-s*s
    for z in range(-zmax, zmax+1):
        disc = B2c*B2c*z*z - 4*A2*(C2*z*z-4*a*N)
        if disc < 0:
            continue
        sq = isqrt(disc)
        for y in range((-B2c*z-sq)//(2*A2)-1, (-B2c*z+sq)//(2*A2)+2):
            L = t*y+s*z
            C0 = b*y*y+r*y*z+c*z*z
            d2 = L*L-4*a*(C0-N)
            if d2 < 0:
                continue
            s2 = isqrt(d2)
            for x in range((-L-s2)//(2*a)-1, (-L+s2)//(2*a)+2):
                v = a*x*x+L*x+C0
                if 0 <= v <= N:
                    out[v] += 1
    return out


def norm_flags(M):
    """n7[m]: m = v^2 - v w + 2 w^2 for some integers (all q = 3,5,6 mod 7 to even power);
    s2[m]: m is a sum of two squares (all q = 3 mod 4 to even power).  m = 0 included."""
    rem = list(range(M+1))
    n7 = bytearray([1])*(M+1)
    s2 = bytearray([1])*(M+1)
    for q in range(2, M+1):
        if rem[q] != q or q < 2:
            continue
        # q is prime (rem[q] untouched only for primes)
        i7 = q % 7 in (3, 5, 6)
        i4 = q % 4 == 3
        for m in range(q, M+1, q):
            e = 0
            while rem[m] % q == 0:
                rem[m] //= q
                e += 1
            if e & 1:
                if i7:
                    n7[m] = 0
                if i4:
                    s2[m] = 0
    return n7, s2


def tests(n7, s2):
    def A(n):
        """smallest u >= 0 with n - u^2 = 3m, 3 !| m, m a norm from O_{-7}; else None"""
        u = 0
        while u*u < n:
            r = n-u*u
            if r % 3 == 0 and (r//3) % 3 and n7[r//3]:
                return u
            u += 1
        return None

    def B(n):
        """smallest U >= 0 with 4n - U^2 = 3G, 3 !| G, G = V^2+4w^2 with U = V = w mod 2"""
        U = 0
        while U*U < 4*n:
            r = 4*n-U*U
            if r % 3 == 0:
                G = r//3
                if G % 3:
                    if U % 2 and G % 8 == 5 and s2[G]:
                        return U
                    if U % 2 == 0 and G % 4 == 0 and s2[G//4]:
                        return U
            U += 1
        return None
    return A, B


def N7(v, w):
    return v*v - v*w + 2*w*w


def G4(V, w):
    return V*V + 4*w*w


def section3():
    rnd = random.Random(20261129)
    for _ in range(20000):
        a, b, c, k = (rnd.randint(-60, 60) for _ in range(4))
        U, V, w = (rnd.randint(-60, 60) for _ in range(3))
        s = a*a + 3*N7(b, c)
        # scaling
        assert k*k*s == (k*a)**2 + 3*N7(k*b, k*c)
        assert k*k*(U*U+3*G4(V, w)) == (k*U)**2 + 3*G4(k*V, k*w)
        # squaring, first test
        assert s*s == (a*a-3*N7(b, c))**2 + 3*N7(2*a*b, 2*a*c)
        assert N7(2*a*b, 2*a*c) == 4*a*a*N7(b, c)
        # halving: 2S = a^2 + 3N  =>  S^2 = (S - 3N)^2 + 3 N(ab, ac)
        if s % 2 == 0:
            S = s//2
            assert S*S == (S-3*N7(b, c))**2 + 3*N7(a*b, a*c)
        # squaring, second test: 4S = U^2 + 3G => 4S^2 = (2S - 3G)^2 + 3 G(UV, Uw), parity kept
        if (U - w) % 2 == 0 and (V - w) % 2 == 0:
            G = G4(V, w)
            S4 = U*U + 3*G
            assert S4 % 4 == 0
            S = S4//4
            U2, V2, w2 = 2*S-3*G, U*V, U*w
            assert 4*S*S == U2*U2 + 3*G4(V2, w2)
            assert (U2-w2) % 2 == 0 and (V2-w2) % 2 == 0
    # reflection identity q(Bx - s y) = s^2 q(y), B the polar form, for both superlattices
    for f in (SUPA, SUPB):
        for _ in range(5000):
            x = [rnd.randint(-40, 40) for _ in range(3)]
            y = [rnd.randint(-40, 40) for _ in range(3)]
            q = lambda v: tern(f, *v)
            Bxy = q([x[i]+y[i] for i in range(3)]) - q(x) - q(y)
            z = [Bxy*x[i]-q(x)*y[i] for i in range(3)]
            assert q(z) == q(x)**2*q(y)
    # square closure end to end in SuperA / SuperB coordinates (off-line = not (3|v and 3|w))
    def offline_reps(f, n, R):
        return [(u, v, w) for u in range(-R, R+1) for v in range(-R, R+1) for w in range(-R, R+1)
                if tern(f, u, v, w) == n and not (v % 3 == 0 and w % 3 == 0)]

    def all_reps(f, n, R):
        return [(u, v, w) for u in range(-R, R+1) for v in range(-R, R+1) for w in range(-R, R+1)
                if tern(f, u, v, w) == n]
    count = 0
    for f in (SUPA, SUPB):
        for s in (4, 7, 10, 13, 19, 31):
            xs = offline_reps(f, s, 8)
            assert xs, (f, s)
            x = xs[0]
            for m in range(1, 200, 3):
                for y in all_reps(f, m, 16):
                    if not (y[1] % 3 == 0 and y[2] % 3 == 0):
                        z = [s*c for c in y]
                    else:
                        q = lambda v: tern(f, *v)
                        Bxy = q([x[i]+y[i] for i in range(3)]) - q(x) - q(y)
                        z = [Bxy*x[i]-s*y[i] for i in range(3)]
                    assert tern(f, *z) == s*s*m and not (z[1] % 3 == 0 and z[2] % 3 == 0)
                    count += 1
    return count


def main():
    t0 = time.time()
    big = None
    if "--big" in sys.argv:
        big = int(float(sys.argv[sys.argv.index("--big")+1]))
    print("1. ternary value sets up to", T)
    ra, rb = theta(S12A, T), theta(S12B, T)
    assert all((ra[n] > 0) == (rb[n] > 0) for n in range(T+1))
    missA = [n for n in range(1, T+1) if n % 3 == 1 and ra[n] == 0]
    assert missA == [1] and all(ra[n] == 0 for n in range(T+1) if n % 3 == 2)
    comp = {k: theta(f, T) for k, f in COMP.items()}
    for k, r in comp.items():
        print("   companion", k, "misses (n = 1 mod 3, n <= %d):" % T,
              [n for n in range(1, T+1) if n % 3 == 1 and r[n] == 0])
    print("   equal value sets; on n = 1 mod 3 both miss exactly [1]  (%.1fs)" % (time.time()-t0))

    print("2. binary tests up to", BND)
    n7, s2 = norm_flags(4*BND//3+4)
    A, B = tests(n7, s2)
    for n in range(1, T+1):
        if n % 3 == 1:
            assert (A(n) is not None) == (ra[n] > 0) and (B(n) is not None) == (rb[n] > 0)
    fails = [n for n in range(1, BND+1) if n % 3 == 1 and (A(n) is None or B(n) is None)]
    assert fails == [1], fails[:10]
    print("   agree with the ternary forms up to %d; both succeed for 1 < n <= %d  (%.1fs)"
          % (T, BND, time.time()-t0))

    print("3. identities and square closure")
    c = section3()
    print("   all identities hold; square closure checked on %d (s, m, y) triples  (%.1fs)"
          % (c, time.time()-t0))

    print("4. the two cores")
    # squarefree core up to BND: implied by section 2 (both tests succeed for every n there)
    primes = [p for p in range(2, P) if all(p % q for q in range(2, isqrt(p)+1))]
    # S12PrimeSquareCore directly with a direct search (no sieve needed beyond small factors)
    def is_sos(m):
        # sum of two squares test by trial factorisation
        if m == 0:
            return True
        k = m
        q = 2
        while q*q <= k:
            if k % q == 0:
                e = 0
                while k % q == 0:
                    k //= q
                    e += 1
                if q % 4 == 3 and e % 2:
                    return False
            q += 1
        return not (k > 1 and k % 4 == 3)

    def B_direct(n, need_even=False):
        U = 0
        while U*U < 4*n:
            r = 4*n-U*U
            if r % 3 == 0:
                G = r//3
                if G % 3:
                    if U % 2 and not need_even and G % 8 == 5 and is_sos(G):
                        return U
                    if U % 2 == 0 and G % 4 == 0 and is_sos(G//4):
                        return U
            U += 1
        return None
    bad_sq = [p for p in primes if p % 3 == 2 and p > 5 and B_direct(p*p) is None]
    assert bad_sq == []
    bad_even = [p for p in primes if p % 3 == 2 and p > 5 and p < 2000 and B_direct(2*p, True) is None]
    print("   S12PrimeSquareCore holds for all primes 5 < p < %d, p = 2 mod 3" % P)
    print("   primes p < 2000 (p = 2 mod 3, p > 5) where B(2p) has no rep with U even:", bad_even)
    print("   S12SquarefreeCore holds up to %d (section 2)  (%.1fs)" % (BND, time.time()-t0))

    if "--hecke" in sys.argv:
        hecke()
    if big:
        run_big(big)
    print("all checks passed  (%.1fs)" % (time.time()-t0))


# ---------------------------------------------------------------------------------------------
# exploratory: neighbour matrices (classes identified by theta series up to 400 among the listed
# genus members; the genus lists themselves come from checks/POW_genus.py of the third run)
def hecke():
    import itertools
    from fractions import Fraction

    def gram(f):
        a, b, c, r, s, t = f
        return [[2*a, t, s], [t, 2*b, r], [s, r, 2*c]]

    def basis(gens):
        A = [list(r) for r in gens]
        r0 = 0
        for col in range(3):
            while True:
                nz = [i for i in range(r0, len(A)) if A[i][col] != 0]
                if not nz:
                    break
                i = min(nz, key=lambda i: abs(A[i][col]))
                A[r0], A[i] = A[i], A[r0]
                done = True
                for j in range(r0+1, len(A)):
                    if A[j][col]:
                        q = A[j][col]//A[r0][col]
                        A[j] = [x-q*y for x, y in zip(A[j], A[r0])]
                        if A[j][col]:
                            done = False
                if done:
                    break
            if any(A[i][col] for i in range(r0, len(A))):
                r0 += 1
        return A[:r0]

    def nbrs(f, p):
        G = gram(f)
        out = []
        for y in itertools.product(range(p), repeat=3):
            if y == (0, 0, 0) or [c for c in y if c][0] != 1 or tern(f, *y) % p:
                continue
            y = list(y)
            Gy = [sum(G[i][j]*y[j] for j in range(3)) for i in range(3)]
            ks = [k for k in range(3) if Gy[k] % p]
            if not ks:
                continue
            i = ks[0]
            if tern(f, *y) % (p*p):
                need = (-(tern(f, *y)//p)) % p if p > 2 else 1
                y[i] += p*(need*pow(Gy[i], -1, p) % p) if p > 2 else 2
            assert tern(f, *y) % (p*p) == 0
            Gy = [sum(G[a][j]*y[j] for j in range(3)) for a in range(3)]
            i = [k for k in range(3) if Gy[k] % p][0]
            inv = pow(Gy[i], -1, p)
            Ly = []
            for k in range(3):
                v = [0, 0, 0]
                if k == i:
                    v[i] = p
                else:
                    v[k] = 1
                    v[i] = (-Gy[k]*inv) % p
                Ly.append(v)
            bas = basis([y]+[[p*c for c in v] for v in Ly])
            Mm = [[sum(bas[a][k]*G[k][l]*bas[b][l] for k in range(3) for l in range(3))
                   for b in range(3)] for a in range(3)]
            Mm = [[Fraction(Mm[a][b], p*p) for b in range(3)] for a in range(3)]
            out.append((int(Mm[0][0])//2, int(Mm[1][1])//2, int(Mm[2][2])//2,
                        int(Mm[1][2]), int(Mm[0][2]), int(Mm[0][1])))
        return out
    genera = {"A": [S12A, COMP["A1"], COMP["A2"]], "B": [S12B, COMP["B1"]]}
    for g, forms in genera.items():
        ths = [theta(f, 400) for f in forms]
        for p in (2, 5, 11, 13):
            mat = []
            for f in forms:
                row = [0]*len(forms)
                for h in nbrs(f, p):
                    th = theta(h, 400)
                    idx = [k for k in range(len(forms)) if th == ths[k]]
                    assert len(idx) == 1
                    row[idx[0]] += 1
                mat.append(row)
            print("   genus", g, "p =", p, "neighbour matrix", mat)


C_SOURCE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint8_t *n7, *s2;
#define GETB(a,i) ((a[(i)>>3]>>((i)&7))&1)
#define SETB(a,i) (a[(i)>>3]|=(uint8_t)(1u<<((i)&7)))
int main(int argc, char **argv) {
  uint64_t N = strtoull(argv[1], 0, 10), M = 4*N/3 + 8;
  if (M >= 4294967295ull) { printf("N too large for 32-bit sieve\n"); return 1; }
  n7 = calloc(M/8+2, 1); s2 = calloc(M/8+2, 1);
  uint64_t R = (uint64_t)sqrt((double)M) + 2;
  uint8_t *comp = calloc(R+1, 1); uint32_t *pr = malloc(sizeof(uint32_t)*(R+1)); size_t np = 0;
  for (uint64_t i = 2; i <= R; i++) if (!comp[i]) { pr[np++] = (uint32_t)i; for (uint64_t j = i*i; j <= R; j += i) comp[j] = 1; }
  const uint64_t S = 1u<<22; uint32_t *rem = malloc(4*S); uint8_t *bad = malloc(S);
  for (uint64_t lo = 0; lo <= M; lo += S) {
    uint64_t hi = lo + S; if (hi > M+1) hi = M+1;
    for (uint64_t m = lo; m < hi; m++) { rem[m-lo] = (uint32_t)m; bad[m-lo] = 0; }
    for (size_t k = 0; k < np; k++) {
      uint32_t q = pr[k]; uint64_t st = ((lo + q - 1)/q)*q; if (st == 0) st = q;
      int i7 = (q%7==3||q%7==5||q%7==6), i4 = (q%4==3);
      for (uint64_t m = st; m < hi; m += q) {
        uint32_t r = rem[m-lo]; int e = 0; while (r % q == 0) { r /= q; e++; } rem[m-lo] = r;
        if (e & 1) { if (i7) bad[m-lo] |= 1; if (i4) bad[m-lo] |= 2; } } }
    for (uint64_t m = lo; m < hi; m++) {
      uint32_t r = rem[m-lo]; uint8_t b = bad[m-lo];
      if (m == 0) { SETB(n7,0); SETB(s2,0); continue; }
      if (r > 1) { if (r%7==3||r%7==5||r%7==6) b |= 1; if (r%4==3) b |= 2; }
      if (!(b&1)) SETB(n7,m); if (!(b&2)) SETB(s2,m); } }
  uint64_t fA = 0, fB = 0, maxu = 0, argu = 0, maxU = 0, argU = 0;
  for (uint64_t n = 4; n <= N; n += 3) {
    int ok = 0; uint64_t u;
    for (u = 1; u*u < n; u++) { if (u % 3 == 0) continue; uint64_t m = (n - u*u)/3;
      if (m % 3 && GETB(n7, m)) { ok = 1; break; } }
    if (!ok) { fA++; printf("A fails at %llu\n", (unsigned long long)n); } else if (u > maxu) { maxu = u; argu = n; }
    ok = 0; uint64_t U;
    for (U = 1; U*U < 4*n; U++) { if (U % 3 == 0) continue; uint64_t G = (4*n - U*U)/3; if (G % 3 == 0) continue;
      if (U & 1) { if (G % 8 == 5 && GETB(s2, G)) { ok = 1; break; } }
      else { if (G % 4 == 0 && GETB(s2, G/4)) { ok = 1; break; } } }
    if (!ok) { fB++; printf("B fails at %llu\n", (unsigned long long)n); } else if (U > maxU) { maxU = U; argU = n; } }
  printf("N=%llu A failures=%llu B failures=%llu (4 <= n <= N, n = 1 mod 3)\n", (unsigned long long)N,
         (unsigned long long)fA, (unsigned long long)fB);
  printf("largest minimal u (A): %llu at n=%llu; largest minimal U (B): %llu at n=%llu\n",
         (unsigned long long)maxu, (unsigned long long)argu, (unsigned long long)maxU, (unsigned long long)argU);
  return (fA || fB) ? 2 : 0;
}
"""


def run_big(N):
    import os
    import subprocess
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    d = os.path.join(root, ".scratch", "powder-s12")
    os.makedirs(d, exist_ok=True)
    src, exe = os.path.join(d, "s12check_verify.c"), os.path.join(d, "s12check_verify")
    with open(src, "w") as fh:
        fh.write(C_SOURCE)
    subprocess.run(["gcc", "-O2", "-o", exe, src, "-lm"], check=True)
    t = time.time()
    r = subprocess.run([exe, str(N)], capture_output=True, text=True)
    print(r.stdout.strip())
    print("   C sieve run: %.1fs, exit code %d" % (time.time()-t, r.returncode))
    assert r.returncode == 0


if __name__ == "__main__":
    main()
