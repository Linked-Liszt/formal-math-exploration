# Referee report on run F1 (five floodlights, pentagon case): correct as far as checked

Referee: claude-opus-5-5, 2026-11-29, started 19:07 CST, hard stop 19:50 CST (wave-4 brief).

Status: **finished at 19:19 CST**. Verdict at the end: **correct as far as checked**; no error found; one
statement-scope remark (degenerate pentagons), closed on paper.

## Plan
1. Independent leaf checker (own tree parser, own exact-integer box bound derived independently of Lemma 5.1,
   certificate conditions written from Statement.lean), run over all leaves through `lean/capped.sh -m 6G`.
2. Lean statement audit: `PentagonTheorem`, `ConvexPentagon`, `floodlight`, `Illuminable`; hypotheses of
   `MainReduction_proved` (Proved.lean, Normalise.lean).
3. Paper parts outside Lean: Lemma 1.3, Lemma 5.1, Proposition 6.1.

## Findings

### 1. Independent leaf checker (19:10 CST): all 565,051 leaves confirmed
Script `.scratch/referee-f1/ref_check.py` (scratch, not in the repo; ~200 lines, standard library). Written from
`Statement.lean`, sharing no code with `verify_f1.py` or `cert_f1.c` (only the byte layout of the tree file was read
off the writer in `cert_f1.c`). Own parser; junction weights transcribed from the Lean `junction`; certificate
conditions transcribed from `SliderCertificate`, `PointA`, `PointB`, `SmallAngleCertificate`, `ThinCertificate`,
`Normalised`, `ConvexPentagon`. Own bound: exact expansion of the quadratic F(u(z),w(z)) about the box centre with
the (m,n) and (n,m) cross terms combined before taking absolute values (so at least as tight as Lemma 5.1, derived
independently). Result on `tree36.bin` (SHA-256 af3f02a7...db29e4, decompressed from `tree36.bin.xz`):
- traversal consumed all 8,822,135 bytes, 565,051 leaves; total leaf volume equals root-box volume exactly;
- every leaf confirmed: nonconvex 52,617; long edge 52,630; symmetry 33,320; small angle 5,613; thin 61;
  chain 420,810 (counts agree with PROOF-f1.md section 6.4); 0 leaves unconfirmed; 13.4 s.

Tests of the referee checker itself (so that "all confirmed" is not a checker that accepts everything):
- mutations, each run over the whole tree: aperture constant lowered to 7100/10000 -> 381,219 chain and 185
  small-angle leaves rejected; thin constant lowered to 3000/10000 -> 35 of 61 thin leaves rejected; junction
  weights shifted by 1/64 on one edge branch -> 187,285 chain leaves rejected; rule-O side flipped -> 218,479 chain
  leaves rejected (scripts `.scratch/referee-f1/ref_check_mut.py`);
- the bound itself: 4,000 random boxes and random integer forms (weights up to 64, constants, coefficient pairs
  including the ones used), exact value at 30 random points and all 64 corners of each box: 376,000 points,
  0 outside [lower, upper] (`.scratch/referee-f1/bound_test.py`).
- the parser asserts that the header constants are exactly the Lean ones (U = 16384, slider denominator 64,
  T = 7265/10000, H = 3249/10000), that no split is applied to a box of width < 2 base units, and that the byte
  stream is consumed exactly.

Derivation of the bound (independent of Lemma 5.1). With z = c + delta, u = sum_m a_m V_m + k_u,
w = sum_m b_m V_m + k_w (scalar weights per vertex: every junction is a fixed affine combination of two vertices),
F(u,w) = al dot(u,w) + be cross(u,w) = u^T M w with M = al I + be J, J = [[0,1],[-1,0]]. Then exactly
F = F(c) + sum_m delta_m . (a_m M w_c + b_m M^T u_c) + sum_m a_m b_m al |delta_m|^2
  + sum_{m<n} delta_m^T ((a_m b_n + a_n b_m) al I + (a_m b_n - a_n b_m) be J) delta_n,
and each term is bounded by its extreme over the box. This is Lemma 5.1 with the (m,n),(n,m) terms merged, so
never looser; I also re-derived Lemma 5.1 itself and find it correct (the m = n term has no `be` part because
cross(delta,delta) = 0).

### 2. Lean statement audit (19:13 CST)
- `PentagonTheorem` (Statement.lean) = for every V : Fin 5 -> R x R with `ConvexPentagon V` there are aims
  theta : Fin 5 -> R with convexHull (range V) inside the union of `floodlight (V i) (theta i) (pi/5)`.
  `floodlight` is the closed cone {A + r(cos phi, sin phi) : r >= 0, theta <= phi <= theta + alpha}: closed,
  apex included, aperture exactly pi/5 (Real.pi), aim free, one light at each of the five vertices. This is Q4
  of O'Rourke-Shermer-Streinu for n = 5 as recorded in NOTES-f1.md section 1 (closed cones, n lights of angle
  pi/n, one per vertex). I did not re-read the 1995 scan myself.
- Machine check (`.scratch/referee-f1/RefCheck.lean`, checked with `lake env lean` against the already built
  library, no build): my own cone definition `refLight` (written with `Icc` and `r • (cos, sin)`) is proved equal
  to `floodlight`, and `RefPentagonTheorem ↔ PentagonTheorem`; `ConvexPentagon` holds for the concrete pentagon
  (0,0),(2,0),(3,1),(1,2),(-1,1) (so the theorem is not vacuous) and fails for a mislabelled version of it;
  `ComputationalLemma → RefPentagonTheorem` typechecks from `MainReduction_proved`. Axioms: propext,
  Classical.choice, Quot.sound for all.
- `ConvexPentagon V`: every triple taken in cyclic order from any start is strictly positively oriented. For five
  points this is exactly "distinct vertices of a strictly convex pentagon, labelled counterclockwise" (necessity:
  three extreme points of a convex polygon in boundary order are strictly positively oriented; sufficiency: the
  condition makes each V_i strictly left of every chord and edge). Clockwise labellings are not quantified over,
  but reversing the labels turns one into the other and `Illuminable` only permutes the aims, so nothing is lost
  (paper remark, not in Lean).
- Source re-read (19:19 CST): I looked at pages 5 and 6 of the 1995 scan that the run saved in its scratch
  (`.scratch/floodlights-f1/dl/cccg95_paper26.pdf`, from https://www.cccg.ca/proceedings/1995/Paper26.pdf, the
  run's download; I did not fetch anything). Q4 (section 4, p. 155): a convex polygon of n vertices, n vertex
  floodlights each of angle pi/n, one per vertex; can they always be oriented to illuminate the polygon fully?
  Section 5 (p. 156), last sentence: the authors do not know whether five pi/5 lights suffice for all convex
  pentagons. `PentagonTheorem` is that question for n = 5. Page 151 (section 1) says a point is illuminated if
  it lies in or on the boundary of a floodlight cone, i.e. cones are closed, as in `floodlight`. Urrutia's result
  is phrased there as illuminating the interior of P; the Lean statement covers the closed hull, which is
  equivalent for closed cones (a finite union of closed cones is closed, and the hull is the closure of the
  interior).
- Degenerate pentagons. The Lean statement requires strict convexity. The question as worded ("a convex polygon
  of n vertices") normally means strictly convex. But the paper's own construction for Theorem 4.1 (p. 156) lays
  replacement vertices out collinear along an edge, so the authors apparently allow vertices with an angle of pi.
  Such pentagons (distinct vertices, weakly convex, hull with interior) are NOT covered by the Lean theorem. They
  follow by a limit argument (mine, on paper, not in Lean, checked in my head only):
  (a) the set {(A, theta, x) : x in floodlight A theta alpha} is closed (r = |x - A| is continuous and phi ranges
  over a compact interval), and aims can be taken in [0, 2 pi];
  (b) a weakly convex pentagon with distinct vertices is a limit of strictly convex ones: push every vertex that
  lies inside an edge [A, B] of the hull outward by eps t(1 - t), t its parameter on [A, B]; points on one edge
  then lie on a strictly concave arc, and the angles at the hull vertices stay below pi for small eps;
  (c) take aims for the approximants, a convergent subsequence of the aims, and for x = sum lambda_m V_m use the
  points sum lambda_m V_m^(n) of the approximants; a further subsequence uses one light index, and (a) puts x in
  the limit light. So the degenerate case is a short corollary, but a reader comparing the Lean statement with the
  paper should be told this in the README.
- Hypotheses of `MainReduction_proved`: it is `main_reduction` (Normalise.lean, last lines), which is
  `fun hC => normalisation_reduction (fun V hV => certificate_sound V hV.1 (hC V hV))`. No `variable`,
  `axiom`, `opaque`, `implemented_by`, `extern`, `sorry`, `native_decide` in the seven files (grep). So the only
  hypothesis is `ComputationalLemma`. The coordinator's rebuild and leanchecker run were not repeated
  (no Lean slot in wave 4); the `.olean` used by my check is dated 18:44, after the sources (17:44).

### 3. The 35-degree tree (19:15 CST)
`.scratch/floodlights-f1/tree35.bin` (the run's scratch; SHA-256 7aa556d9...3be8847; not in the repository) checked
with the same referee checker, constants taken as T = 7002/10000, H = 3152/10000 and asserted against the header:
1,151,675 leaves, bytes consumed exactly, leaf volume = root volume, every leaf confirmed (nonconvex 76,521; long
edge 82,239; symmetry 64,029; small angle 6,227; thin 76; chain 922,583), 29.7 s. The constants against 35 degrees
(floating point, margins about 1e-5, not exact): tan 35 deg = 0.7002075 > 0.7002; 2H/(1-H^2) = 0.699940 <= tan 35 deg;
H = 0.3152 < tan 17.5 deg = 0.3153. So the 35-degree claim holds as far as the computation goes, but it is NOT a
Lean statement: `Certified` and `certificate_sound` are specific to pi/5 and 7265/10000, 3249/10000 (the Lean
lemmas `illuminable_of_small_angle`, `illuminable_of_thin`, `illuminable_of_slider` are stated for general T, H,
alpha, so the 35-degree version would need only the two numerical inequalities proved in Lean and a second
certificate statement; not done).

### 4. Exact end-to-end test (19:17 CST)
`.scratch/referee-f1/e2e.py` (Fractions throughout, own tree builder and point location): 5,989 strictly convex
rational pentagons: 229 special ones (near-regular, perturbed regular, random-radius, and near-degenerate:
a triangle with points pushed out from two sides by 1e-2 to 1e-6) and 5,760 random pentagons inscribed in random
ellipses (axis ratio 0.05 to 1). Each is normalised by my own exact similarity (complex division, then the
reflection of Lemma 1.2), checked to be `Normalised`, located in the tree (box containment asserted at every level),
and its leaf's certificate evaluated exactly at that pentagon; for chain leaves, 60 rational sample points of the
pentagon (interior and boundary) are tested for exact membership in one of the five wedges W_i. Result: 0 failures;
no pentagon landed in an exclusion leaf; leaves reached: chain 4,901, small angle 1,070, thin 18. This tests
the Lean-proved covering lemmas and the whole pipeline on concrete inputs; it is not part of the proof.

### 5. Paper parts outside Lean
- **Lemma 1.3** (normalised pentagons lie in R = [0,2]x[0,1]x[-1,2]x[0,2]x[-1,1]x[0,1]): re-derived from the Lean
  `Normalised` itself, not from the paper's wording. y_m > 0 for m = 2,3,4 from `ConvexPentagon` with
  (i,j,k) = (0,1,m), since cross((1,0), V_m) = y_m. Edge 1 (V1V2) gives 0 <= x2 <= 2, y2 <= 1; edge 4 (V4V0, the
  m = 4 case of the Lean `∀ m : Fin 5`) gives -1 <= x4 <= 1, y4 <= 1; edge 2 gives x3 >= x2 - 1 >= -1 and
  y3 <= y2 + 1 <= 2; edge 3 gives x3 <= x4 + 1 <= 2. Correct. The root box hard-coded in my checker (from this
  derivation) is the one the tree was built on (otherwise the leaf volume would not match).
- **Lemma 5.1**: correct (re-derived; see section 1). It is not even needed for the 36-degree theorem now: my
  checker uses a different, independently derived bound and confirms every leaf.
- **Proposition 6.1**: no gap. Each split replaces a closed box by its two closed halves, so every point of R lies
  in a leaf; the bounds hold on the closed leaf box, so pentagons on leaf faces are covered; every inequality is
  strict or weak exactly as in `Statement.lean` (exclusions: hi <= 0 against > 0, lo > 1 against <= 1, sup y2 < inf y4
  against y4 <= y2; chain: dot lower bound > 0, rule-O signs strict, O-tests weak). Together with Lemma 1.3 this
  gives exactly `ComputationalLemma`.
- Junction semantics at the branch points (sigma = -1, 0, 1) and the slider ranges were transcribed from the Lean
  `junction` with its strict `<` tests, so ties are resolved as in Lean.
- Minor, confirmed: PROOF-f1.md section 5 says coordinates are in units of 1/32768; the tree stores box ends in
  units of 1/16384 and evaluates in doubled units 1/32768 (rule-O points O are in 1/32768). Harmless.

### 6. Provenance of what I ran against
- Lean sources in `lean/XrayMath/Floodlights/` match `lean/CHECKSUMS.sha256` (all seven files re-hashed); the
  `.olean` files (18:43 to 18:44) are newer than every source (17:31 to 17:44), so `RefCheck.lean` ran against
  a build of the recorded sources.
- `tree36.bin.xz` in the results folder decompresses to the tree with the SHA-256 recorded in NOTES-f1.md.

## Verdict

**Correct as far as checked.** No error and no gap in the chain
`ComputationalLemma` (exact computation) + `MainReduction_proved` (Lean) => `PentagonTheorem` (Lean statement)
= Q4 of O'Rourke-Shermer-Streinu (1995) for n = 5, strictly convex pentagons.

What I established, and how:
1. A second leaf checker, independent of `verify_f1.py`, `cert_f1.c` and of Lemma 5.1, written from
   `Statement.lean`, accepts **all 565,051 leaves** of `tree36.bin` (coverage 100%, 0 unconfirmed), with the leaf
   volumes summing exactly to the root box. The checker rejects the tree under four deliberate mutations, and its
   bound passed 376,000 exact random-point tests. It also accepts all 1,151,675 leaves of the 35-degree tree.
2. Lemma 1.3 holds, re-derived from the Lean definition `Normalised`; Lemma 5.1 is correct; Proposition 6.1 has no
   gap (closed boxes, strictness of every test matches Lean).
3. `PentagonTheorem` says what Q4 for n = 5 says: closed cones, as on p. 151 of the 1995 paper; aperture pi/5; free
   aim; one light at each of five distinct vertices; the whole closed pentagon covered. My own restatement is proved
   equivalent in Lean, and `ConvexPentagon` is shown non-vacuous. `MainReduction_proved` has `ComputationalLemma` as
   its only hypothesis (the proof term is one line; no axioms or other assumptions in the seven files).
4. Exact end-to-end test on 5,989 rational pentagons, including near-degenerate ones: 0 failures.

Remarks for the README (none changes the verdict):
- **Degenerate pentagons.** These have an interior angle of pi, i.e. a vertex lying on the segment joining its two
  neighbours. The Lean theorem excludes them, and the 1995 paper's own counterexample construction uses collinear
  vertices. They follow by the compactness argument in section 2 above, which is on paper only.
- The **35-degree** strengthening holds by computation: the tree is confirmed by two checkers, and the constants
  were checked in floating point with margin about 1e-5. It is not a Lean statement.
- The units slip in PROOF-f1.md section 5 (1/32768 vs 1/16384) is harmless.
- `.scratch/referee-f1/` may be cleaned. If the coordinator wants this second checker kept, copy
  `ref_check.py` into `checks/`. It is about 200 lines, standard library only, and takes 13 s.

What I did NOT check:
- I did not rebuild the Lean library or rerun leanchecker (no Lean slot in wave 4). I relied on the coordinator's
  rebuild for that. I did not read the Lean proofs line by line, only the statements and the final reduction. The
  kernel is trusted for the rest.
- `ComputationalLemma` itself is not in Lean. Its proof rests on two independent Python checkers, run on this
  machine.
- `cert_f1.c` was read only for the tree byte format. It is not needed for soundness.
- I did not referee PROOF-f1.md section 7 (Propositions 7.1 to 7.4). It is not needed for the theorem.
- On literature and priority, I read only pp. 151, 155 and 156 of the 1995 scan. I made no searches.
- The degenerate-case limit argument was checked only by me, on paper.
