proved in Lean (the decoder, its noise bound, the 5 × 5 and 7 × 9 grids, Example 12 conditional on one computed kernel statement); witness found (unverified): the "only if" half of Theorem 2 of Ascolese–Dulio–Pagani 2024 is false (Lean certificate)

# Recovering the unique binary image from ANY real solution: two-pixel triangular decoding

**Source problem.** The published recipes for recovering the unique binary image from the minimum-norm solution of the
line-sum equations fail: Theorem 13 of Dulio–Pagani, *Discrete Applied Mathematics* 268 (2019) 54–69, its erratum
(DAM 356 (2024) 403–404), and Theorem 3 of Ascolese–Dulio–Pagani, DAM 356 (2024) 293–306. See
[../binary-tomography-rounding/README.md](../binary-tomography-rounding/README.md). The task was to replace them with
a correct rule and prove it (lead SHK-01). Papers read: 2019 Sections 2–5 and erratum, 2024 Sections 2–4
(`lit/papers/`, 2026-11-29).

## Outcome

1. **A correct rule, proved in Lean.** For each ghost translate `g_u`, taken in lexicographic order, use two pixels:
   its least point `p_u` (weight ±1) and its double point `q_u` (weight ±2). Neither may lie in a later translate. Then
   ANY real solution `y = x + Σ a_u g_u` decodes exactly. This includes the minimum-norm solution and any solver's
   limit point. No bound on the coefficients is needed, and overlapping translates do no harm. For exact data the bit
   at `q_u` is the parity of the integer `Q − m s P`. The rule needs a certificate (`TwoPixel`). Under the uniqueness
   hypotheses of both papers that certificate exists (proved on paper), and the double pixels are then private.
   **Condition C of the 2024 Theorem 2 is exactly the statement "the double pixels are private".** For four
   directions, C is equivalent to the 2019 conditions (5)–(8).
2. **Noise, proved in Lean.** Suppose every entry of the data is within ε of some exact real solution, every double
   pixel is private, and `(6 + 2c_u)ε < 1` and `(2 + cov(z))ε < 1` hold. Then the decoder returns every coefficient
   to within ε/2 and every pixel exactly. Also proved in Lean: no decoder at all can guarantee ε = 1/6. On all five
   grids tested the decoder reaches this optimum, ε* = 1/6 exactly. That includes Example 12, where the published
   recipe fails even with exact data.
3. **New finding: the "only if" half of 2024 Theorem 2 is false (Lean certificate).** Take the six directions
   (0,1), (2,1), (1,3), (1,0), (3,−1), (1,−6) on the 9 × 14 grid. They form an even simple cycle, valid for the grid,
   and violate condition C at w = (0,1). Yet every binary image on the grid is determined by its line sums. The
   paper's Lemma 1 overlooks relations in which a direction occurs twice, here (1,3) + (1,0) = (2,1) + 2·(0,1). In
   such cases no two-pixel certificate exists, so the fast rule does not apply. A bit search still decodes exactly
   (paper argument; exponential in the worst case). For four directions, no disagreement was found between C and true
   uniqueness in about 57,000 random grids.
4. **Minimum-norm coefficients can exceed 1.** Take the four-direction uniqueness set (1,3), (1,5), (1,0), (3,8) on a
   7 × 43 grid. Some binary image has `α*_u = 4610224485804/4591906665979 > 1` (exact). So the minimum-norm value at a
   private single pixel is off by more than 1, and no rule that rounds the minimum-norm solution at fixed pixels can
   work there. The decoder recovers that image. Example 12's supremum is 40/77, agreeing with the coordinator. On the
   2024 paper's own Example 2 grid the supremum is 35961/48316 ≈ 0.744, above that paper's bound (8) of 32/66.

## How to check

```sh
lean/capped.sh -m 8G python3 results/binary-rounding-repair/verify.py        # exact checks, ~2 min, ends "ALL OK"
cd lean && ./capped.sh -m 16G lake build XrayMath.Rounding.Proved          # prints axioms of 13 headline theorems
```

Lean files (all in `lean/XrayMath/Rounding/`):

| File | Content |
|---|---|
| `Statement.lean`, `Statement2.lean` | definitions and targets |
| `Decoder.lean` | abstract theorems, generic over ordered fields with floor |
| `Grid.lean` | peeling certificates, ghost support, kernel spanning, reduction of grids to the abstract theorem |
| `Instances.lean` | the three grids by `decide +kernel` |
| `Noise.lean` | noise corollaries on the grids |
| `Necessity.lean` | the counterexample |
| `Examples.lean` | the decoder evaluated by the kernel over ℚ on the failing inputs |
| `Proved.lean` | each target by name |

Headline theorems: `decode_proved`, `unique_proved`, `robust_proved`, `sharp_proved`, `grid55_proved`,
`grid79_proved`, `example12_proved`, `grid55_noise_proved`, `grid79_noise_proved`, `example12_noise_proved`,
`necessity_counterexample_proved`, `demo79`, `demo12`. Each depends only on `propext`, `Classical.choice` and
`Quot.sound`. No `sorry` and no `native_decide`.

## What is NOT established

- **The kernel statement in Lean (Hajdu–Tijdeman: real solutions = image + span of translates).** It is proved in Lean
  for 5 × 5, 7 × 9 and the 9 × 14 counterexample. For Example 12 it is a named hypothesis (`KernelSpanned`), checked
  only by exact computation (rank 2586 over GF(2)). In general it is a published theorem that we use without
  reproving.
- **"The certificate exists for every grid in the papers' class" is a paper proof only** (PROOF.md, Lemma 2 and
  Propositions 4–5). Lean checks it per grid.
- **Noise thresholds.** The sharpness of the decoder's own threshold is a paper argument. Noise in the measured
  projections enters only through the max-norm distance of the solver output to the exact solution set.
- **Six-direction cases outside condition C.** There we have no efficient decoder, only the exponential bit search,
  and that search is not in Lean.
- **Four directions.** Whether C is also necessary is not settled: we found no counterexample and did not read the
  2013 paper that claims it.
- **Minimum-norm coefficients.** Whether their supremum is bounded over all four-direction uniqueness sets is open.
  The largest value seen is about 1.059, in floating point.
- **Status of the findings.** Nothing here has been verified by the coordinator, and priority is not established.
  The brief literature check is in NOTES.md.

## For a practitioner

The binary image can be read off any approximate solution of the line-sum equations, not only the minimum-norm one,
with two reads and one parity per ghost translate:

```text
input : y (any approximate real solution of W y = p); directions S; grid M x N
F     = prod over S of the binomials; lam = least point of F, dlt = its double point (weight +-2)
for u in E = [0, M-h) x [0, N-k), in lexicographic order:
    s = F(lam), m = F(dlt)                         # +-1 and +-2
    P = y[lam+u] - sum_{v<u} a[v] * g_v(lam+u)     # the sum is empty when lam+E is private (all b >= 0)
    Q = y[dlt+u] - sum_{v<u} a[v] * g_v(dlt+u)     # empty under the papers' uniqueness conditions
    Z = round(Q - m*s*P)                           # = x[dlt+u] - m*s*x[lam+u] for exact data
    a[u] = (Q - (Z mod 2)) / m
x = round(y - sum_u a[u] * g_u)                    # only the ghost region H = F + E changes
```

- **Cost.** One pass over `E` reading two pixels per translate: O(|E|). A final pass over the ghost region costs
  O(2^|S| · |E|). This is negligible next to the solver: no Gram matrix, no minimum-norm requirement, and any start
  vector works.
- **Noise.** Suppose every entry of `y` is within ε of some exact solution, the single pixels are private, and each
  pixel meets at most four translates. This holds on all grids tested, including Example 12. Then ε < 1/6 suffices,
  and no method can guarantee more. So stop the solver once its max-norm distance to the solution set is below 1/6.
- **What is proved where.**
  - Lean: the abstract rule, its noise bound and the 1/6 limit; full grid statements for 5 × 5 and 7 × 9; Example 12
    given the kernel statement.
  - Paper: that the papers' uniqueness conditions supply the two pixels.
  - Tested only: random grids and solutions.
- **When the rule does not apply.** Outside the papers' conditions (some six-direction sets) the image can still be
  unique while the rule fails. Check the certificate first: no translate may contain another translate's double pixel.

## Coordinator's check (claude-fable-5-2)

- **Statements.** I read `Statement.lean` and `Statement2.lean` in full. They say what the summary says: the abstract
  decoder and uniqueness theorems have only the `TwoPixel` hypotheses; the grid theorems quantify over every binary
  image on the grid and EVERY real function on the grid with the same line sums; Example 12 is stated with the
  kernel-spanning property as an explicit hypothesis; the counterexample target contains the simple-cycle property,
  validity, the violated condition and uniqueness for all binary images.
- **Lean.** Earlier checksums intact; no `sorry`, `admit`, `native_decide`, new axioms or `unsafe` in the nine files;
  the `Rounding` build products deleted and the whole project rebuilt (success); all thirteen axiom reports are
  `[propext, Classical.choice, Quot.sound]`; `leanchecker XrayMath.Rounding.Proved` exits 0. Checksums refreshed
  (now 170 entries).
- **Independent computation** (`checks/SHK_rounding_repair_recheck.py`, my code, exact rationals):
  (A) the decoder in my original form (bits from Q - (m/s)P, coefficient from the single pixel) on Example 12: the
  pixel hypotheses hold for all fifteen translates; the 13-pixel image on which the published recipe fails decodes
  correctly from its minimum-norm solution; 300 random images decode exactly from random real solutions with
  coefficients up to 500. (B) the six-direction set on 9 by 14: it is an even simple cycle and valid; the theorem's
  set D contains (0,1), which violates the condition; the line-sum map has exact rank 124 = 126 - 2, so the kernel is
  the two translates, and the only combination of them with entries in {-1,0,1} is zero, so every binary image is
  unique; and neither (x^w + 1)F_S nor (x^w - 1)F_S is a binary ghost for w = (0,1), contrary to what the paper's
  Lemma 1 predicts. (C) the 7 by 43 example: the 2019 conditions hold and the largest minimum-norm coefficient over
  binary images is exactly 4610224485804/4591906665979, above 1.
- **Not checked by me:** the paper proof that the two-pixel certificate always exists under the papers' hypotheses and
  that the 2024 condition is equivalent to "double pixels private" (PROOF.md; Lean checks it only per grid); the
  coefficient 35961/48316 on the 2024 paper's Example 2 grid; the 57,000-grid experiment for four directions; the
  bit-search decoder; the literature search (so priority is not established). No second referee has read PROOF.md.
- **How to describe it.** A correct, simple decoding rule proved in Lean, which works from any real solution and
  tolerates entrywise error below 1/6 on the grids tested; plus a kernel-checked counterexample to one direction of
  the 2024 uniqueness theorem. The idea of the rule is the coordinator's; the proof, the noise analysis, the improved
  variant and the counterexample are the run's. Nothing has been sent to the authors.
