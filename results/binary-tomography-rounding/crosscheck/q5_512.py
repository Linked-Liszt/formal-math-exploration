"""Section 5.3 direction set S = {(80,77),(81,91),(80,83),(241,251)} on the 512x512 grid:
Theorem 2 hypotheses, overlap structure of the translates g_u, exact range of alpha*_u over binary images
(component-wise exact Gram inversion; alpha*_u depends only on x restricted to the union of supports of
the translates in u's overlap component).  Run: python3 q5_512.py"""
import sys
from fractions import Fraction
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from bra_lib import F_S, lambda0, lambda_delta, hk, region_E, ghost, dot, solve_fraction
from thm2 import theorem2

M = N = 512
S = [(80, 77), (81, 91), (80, 83), (241, 251)]
print("Theorem 2:", theorem2(M, N, S))
F = F_S(S)
h, k = hk(S)
E = region_E(M, N, S)
l0, ld = lambda0(S), lambda_delta(F)
print("|F_S| =", len(F), " h,k =", h, k, " |E| =", len(E), " lambda0 =", l0, F[l0], " lambda_delta =", ld, F[ld])
G = {u: ghost(F, u) for u in E}
cov = {}
for u, g in G.items():
    for p in g:
        cov.setdefault(p, []).append(u)
print("lambda0+E isolated:", all(len(cov[(l0[0] + u[0], l0[1] + u[1])]) == 1 for u in E),
      " lambda_delta+E isolated:", all(len(cov[(ld[0] + u[0], ld[1] + u[1])]) == 1 for u in E))
nbr = {u: set() for u in E}
for p, us in cov.items():
    for a in us:
        for b in us:
            if a != b:
                nbr[a].add(b)
print("#pixels of H covered by >1 translate:", sum(1 for us in cov.values() if len(us) > 1), "of |H| =", len(cov))
# components
seen, comps = set(), []
for u in E:
    if u in seen:
        continue
    stack, comp = [u], []
    seen.add(u)
    while stack:
        v = stack.pop(); comp.append(v)
        for w in nbr[v]:
            if w not in seen:
                seen.add(w); stack.append(w)
    comps.append(sorted(comp))
print("#components:", len(comps), " sizes:", sorted(len(c) for c in comps)[-10:], "... (largest 10)")
gmax, arg = Fraction(0), None
cnt_over_half = 0
for comp in comps:
    if len(comp) == 1:
        continue  # isolated translate: separable case, |alpha| <= 4/9
    pix = sorted(set().union(*[set(G[u]) for u in comp]))
    gram = [[dot(G[a], G[b]) for b in comp] for a in comp]
    KT = [[G[u].get(p, 0) for p in pix] for u in comp]
    C = solve_fraction(gram, KT)
    for ui, u in enumerate(comp):
        amax = -sum(c for c in C[ui] if c < 0)
        amin = -sum(c for c in C[ui] if c > 0)
        m = max(amax, -amin)
        if m > Fraction(1, 2):
            cnt_over_half += 1
        if m > gmax:
            gmax, arg = m, (u, comp)
print("max over u and binary x of |alpha*_u| =", gmax, "~", float(gmax), " at u =", arg[0],
      " (component", arg[1], ")")
print("#u with max|alpha*_u| > 1/2:", cnt_over_half, "of", len(E))

# explicit witness for u = (0,0): x = 1 exactly where the coefficient of x in alpha*_(0,0) is positive
comp = arg[1]
pix = sorted(set().union(*[set(G[u]) for u in comp]))
gram = [[dot(G[a], G[b]) for b in comp] for a in comp]
C = solve_fraction(gram, [[G[u].get(p, 0) for p in pix] for u in comp])
ui = comp.index((0, 0))
W = {p: 1 for p, c in zip(pix, C[ui]) if c < 0}
al = {u: -sum(C[i][j] for j, p in enumerate(pix) if p in W) for i, u in enumerate(comp)}
print("512 witness (", len(W), "pixels):", sorted(W))
print("  alpha* on its component:", {u: str(a) for u, a in al.items()})
# check K^T x* = 0 for all 300 ghosts (x* = x + sum alpha g, alpha = 0 off the component)
xs = {p: Fraction(W.get(p, 0)) for p in set(W) | set(pix)}
for u, a in al.items():
    for p, c in G[u].items():
        xs[p] = xs.get(p, 0) + a * c
print("  x* orthogonal to all 300 g_u:", all(dot(xs, G[u]) == 0 for u in E))
print("  x(0,0) =", W.get((0, 0), 0), " x*(0,0) =", xs[(0, 0)], "~", float(xs[(0, 0)]),
      " -> round =", 1 if xs[(0, 0)] > Fraction(1, 2) else 0)
