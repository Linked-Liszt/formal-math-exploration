> The Lean list-completeness lemma excludes cutoffs 20 and 50. The per-pattern certificate assumes the generated cover is valid. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified), with a Lean-checked core (twin lemma, exact counts at M = 20, 50, 100, certificate soundness) and exact computer-assisted extremal tables; not yet reviewed by the coordinator; priority not established

# Phantom grains in multigrain Laue patterns, and a per-pattern certificate

Run R7 of the 2026-11-28 queue, claude-opus-5-5, 2026-11-29 (no Lean slot). Leads:
EXP-01 (T1),
TRF-02 (T2),
TRF-03 (T3). Builds on
[laue-wrong-orientation](../laue-wrong-orientation/README.md) (WO),
[laue-two-cutoff-certificate](../laue-two-cutoff-certificate/README.md) and
[laue-angular-exclusion](../laue-angular-exclusion/README.md) (AE). Proofs: [PROOF.md](PROOF.md);
sources, searches and dead ends: [NOTES.md](NOTES.md).

## The question (T1)

Several grains diffract into one Laue pattern. An orientation `Q` that is *not* present (a phantom) can
have many of its predicted low-index spots supplied by grains that are present. For cubic P, I, F
lists cut at `H ≤ M` (H the squared length of the first allowed harmonic, as in WO), let `c_M(S)` be the
fraction of `Q`'s lines that also belong to the list of some grain in `S`, `c(S)` its limit as `M → ∞`,
and `c*(k)` the supremum of `c(S)` over sets of `k` present grains.

## Outcome

**T1, all claimed fractions of EXP-01 are correct; the extremal statement is proved, the "Σ3 family"
claim is sharpened, and one finite surprise appears.**

1. *Twin lemma* **[Lean, `twin_explained`]**. The twin variant of body diagonal `a` explains the phantom
   line `v` exactly when `3 | a·v` (coincidence sublattice) or `9H(v) ≤ M`. For a set of twin variants,
   "for some `a`". This holds for P, I, F and every `M`.
2. *Exact counts* **[Lean, `counts_*`, kernel evaluation]**. Number of the phantom's lines explained by
   1, 2, 3, 4 twin variants:

   | list, M | lines | 1 | 2 | 3 | 4 |
   |---|---:|---:|---:|---:|---:|
   | P, 20 / 50 / 100 | 157 / 625 / 1729 | 55 / 205 / 577 | 89 / 339 / 955 | 111 / 427 / 1207 | 121 / 469 / 1333 |
   | I, 20 / 50 / 100 | 85 / 325 / 889 | 31 / 109 / 295 | 50 / 183 / 491 | 63 / 231 / 621 | 70 / 253 / 685 |
   | F, 20 / 50 / 100 | 49 / 133 / 433 | 16 / 43 / 139 | 27 / 70 / 227 | 33 / 88 / 289 | 34 / 97 / 325 |

3. *Limits* **[paper + Lean `planes_card`]**. `k` twin variants explain `|∪ a^⊥ ⊆ F₃³| / 27` of the
   phantom's lines: **9/27, 15/27, 19/27, 21/27 = 7/9** (same for P, I, F). Two Σ9-related grains
   whose common Σ3 neighbour is absent make that neighbour a 5/9 phantom.
4. *Extremal values* **[paper reduction + exact exhaustive computation]**. `c*(2) = 5/9`,
   `c*(3) = 19/27`, `c*(4) = 7/9`, attained **only** by `k` distinct twin variants of the phantom. Runners-up:
   twin + Σ5 (43/93), two twins + Σ5 (179/279), three twins + Σ5 (637/837 = 0.761).
5. *Domination* **[paper; checked at M = 100 for all 234 classes of index 9, 25, 27]**. A relative of
   index `p^a` explains, at every cutoff, a subset of what the index-`p` relative with the same tangent
   point mod `p` explains. Hence no family of relatives of 3-power index (Σ3, Σ9, Σ27, …), of any size,
   explains more than the four twins, at any `M`. A phantom with one present twin and any number of
   present Σ9/Σ27 relatives through that twin scores exactly 1/3 in the limit. Twin-type phantoms above
   1/3 come from **two present grains that are distinct twins of the phantom**: a Σ9 pair whose twin
   connector is not in the beam (the connector is the phantom, 5/9), or several twins of an absent parent.
   (Other relations also add: one twin and one Σ5 relative give 43/93 ≈ 0.46.) For a
   parent with one or all four of its twins present (every Σ9 pair connected through the present parent)
   the search found no phantom above 1/3 (phantoms of index ≤ 13).
6. *No finite set explains everything* **[paper]**: `c(S) ≤ 1 − (26/27)∏_{p|Σ(S)} p(p−1)/(2(p²+p+1)) < 1`,
   and `sup_k c*(k) = 1` (EXP-01 item 3, proof completed).
7. *Finite cutoffs* **[exact, exhaustive over all rotations, rational or not]**. Exact maxima over `k`
   present grains (PROOF §6 for all cells): P, M = 100: **577, 955, 1207, 1333** of 1729 (twins); F,
   M = 50: 43, 70, 88, 97 of 133 (twins). **But at F, M = 20 the best four grains are three twins and a
   Σ5 (38 of 49 lines), not four twins (34)**: at small cutoffs the ranking of the limit can fail.

**T2, per-pattern certificate.** Soundness proved in Lean (`certificate_sound`, `outside_of_score`,
`cell_of_trace`, and the Rodrigues box lemma `rodrigues_box`, which was a paper lemma in AE); a
reference branch and bound (floating point with outward margins) lists every orientation explaining at
least `τ` spots of a given pattern, with a sampled lower bound and a covering upper bound per region. Results on synthetic patterns are in the T2 section below. The cell lemma is
classical (Hartley–Kahl 2009, and the "branch looseness" of DBB, Seret et al. 2022); certifying the
complete list above a count, and using it against phantoms, is what is new as far as the search went.

**T3 (TRF-03), exact part only.** The covariance claims are right: two spots never determine the 3×3
rotation covariance (kernel `n₁n₂ᵀ + n₂n₁ᵀ`), three spots with pairwise non-parallel normals always do
(no non-coplanarity needed). Proof in PROOF §10, exact rank checks in `verify.py` F. The `k+1` count for
`k` subgrains is Heppes's theorem (classical, quoted, not re-proved); stability under blur is not touched.

## Practical consequences

**On the illustrative detector** (7–30 keV, 410 mm square at 510 mm, Ni F lattice; random rational poses,
exact ray and band tests; `verify.py --detector`, 30,000 poses at M = 50 and 8,000 at M = 100; runs with
100,000 and 20,000 poses in the scratch directory agree to the digits shown; **[sampled]**, not worst
cases). Number of the phantom's shown lines that coincide with shown lines of present grains:

| phantom configuration | M = 50 list (133 lines; mean 4.3 shown) | M = 100 list (433 lines; mean 13.7 shown) |
|---|---|---|
| one twin present | mean 1.8, max 5 | mean 4.5, max 8; ≥ 8 in 0.2% of poses |
| Σ9 pair present (2 twins, connector absent) | mean 2.4, max 6 | mean 7.3, max 12; ≥ 9 in 17%, ≥ 10 in 4% |
| 3 twins present | mean 2.9, max 7 | mean 9.2, max 14; ≥ 9 in 72% |
| 4 twins present (parent absent) | mean 3.2, max 7; every shown line explained in 14% | mean 10.4, max 15; ≥ 9 in 94%, ≥ 12 in 19% |
| parent + twin present (sibling twin phantom) | mean 1.8, max 5 | mean 4.5, max 8 |

For `a = 5.43 Å` (Si treated as F) at M = 100 the phantom scores are higher (Σ9 pair: mean 8.5, ≥ 10 in
23%). AE found that on this detector a single wrong orientation (worst case: a twin) never explains more
than 5 (Ni, M = 50) lines, so 6 matched lines certify a single-grain pattern; and that at M = 100 a twin
reaches about 8 in sampled poses. In a multigrain pattern these counts do **not** certify: a phantom
parent of two Σ9-related grains reaches 9 or more of its ~14 shown lines in about one pose in six.

What a practitioner can do:

- **Know when phantoms occur.** A twin-type phantom above 1/3 needs two present grains that are both
  Σ3 twins of it: a Σ9-related pair whose shared Σ3 neighbour is outside the gauge volume, or several
  annealing twins of an absent parent. If every Σ9 pair among the indexed grains has its connector
  indexed too, twin-type phantoms were no worse than a single twin (1/3) in all configurations
  searched. Annealed fcc metals (Ni, Cu, austenitic steels, grain-boundary-engineered alloys) with Σ9
  junctions are the samples at risk.
- **Test unique support, not counts.** Accept a candidate only if enough of its matched spots are
  explained by no other accepted grain. Successive indexing with spot removal (LaueTools removes the
  spots of each indexed grain before searching the next; DBB accepts a grain by its newly explained
  spots ΔS) implements this, provided the real grains are indexed before the phantom. Codes that
  accept candidates independently against a matching-rate threshold (LaueTools defaults: 10 matches, a few per cent matching rate at
  0.2°) cannot exclude phantoms by the threshold alone. In an ideal pattern the matched spots of a
  twin-cluster phantom are all spots of present grains, so once those grains are listed its unique
  support is zero.
- **Use the k-grain threshold when spots may be shared.** If at most `k` other grains contribute and
  shared spots must be allowed (twins legitimately share 1/3 of their low-index lines), a count above the
  exact `k`-set maximum excludes "phantom of at most `k` other grains": P, M = 100: more than 577, 955,
  1207, 1333 of 1729 lines for `k = 1, …, 4`; in the limit 1/3, 5/9, 19/27, 7/9 of the list. These are
  equal-cutoff numbers (every counted spot a true line of index `H ≤ M`, exact matching); real patterns
  also contain higher-index true spots, which raise phantom scores exactly as in the WO caveat, so for
  data the two-cutoff and detector versions are needed (not computed here for unions).

## How to check

```sh
(cd lean && ./capped.sh -m 8G lake env lean ../results/laue-phantom-grains/Check.lean)   # 28 s, 6.3 GB
lean/capped.sh -m 4G python3 results/laue-phantom-grains/verify.py               # A-F, about 1 min
lean/capped.sh -m 6G python3 results/laue-phantom-grains/verify.py --finite      # finite maxima, ~3 min
lean/capped.sh -m 2G python3 results/laue-phantom-grains/verify.py --detector    # detector statistics
lean/capped.sh -m 4G uv run --offline --with numpy python results/laue-phantom-grains/verify.py --cert   # 65 min
```

`Check.lean` is standalone (`import Mathlib`), no `sorry`, no `native_decide`; every `#print axioms`
reports at most `propext, Classical.choice, Quot.sound` (the count theorems report only `propext`).
Lean theorems: `twin_explained`, `union_explained`, `twinB_twinB`, `nrm_twinB`, `primitive_twinB`,
`planes_card`, `off_planes`, `counts_P20`, `counts_I20`, `counts_F20`, `counts_P50`, `counts_I50`,
`counts_F50`, `counts_P100`, `counts_I100`, `counts_F100`, `lines_spec`, `lines_complete`, `test_iff`,
`shortBy_iff`; for T2 `cell_bound`, `certificate_sound`, `outside_of_score`, `disp_sq`, `cell_of_trace`,
and the Rodrigues box lemma `rot_disp`, `unit_proj_lip`, `box_disp`, `rodrigues_box` (quaternion form).

## What is NOT established

- **Limits are paper results** resting on the equidistribution lemma of WO §2 (sketched there, checked
  numerically by its referee); nothing asymptotic is in Lean.
- **Extremality for k = 2, 3, 4** is a paper reduction plus an exact finite computation in Python (two
  independent implementations agree); not in Lean. `c*(k)` for `k ≥ 5` is not determined.
- The bijection between index-`p` classes and conic points is computed for `p ≤ 13` only (used only for
  `p = 3, 5, 7, 11, 13`).
- Finite maxima rely on the seed and plane arguments of WO §5 (reviewed there) and on Python.
- **Tolerance:** exact transfer only for `ε < 1/(4M⁴)`; near exact twin configurations the exact union
  bounds hold at realistic tolerance (via AE Cor. 3.3); elsewhere only the union of single-grain bounds.
- **Detector numbers are sampled frequencies**, not certified worst cases; geometry is illustrative; no
  structure factors, no intensities, Si treated as F.
- T2: the implementation is floating point with margins, not interval arithmetic, and is not connected to
  the Lean statements (Lean proves the soundness of the rule it implements, in quaternion and matrix form
  separately; that the matrix of `x ↦ q x q⋆` is the usual rotation matrix is not formalized here);
  the cube `[−5/12, 5/12]³` containing the cubic fundamental zone is quoted from AE; experiments are
  synthetic, 3–6 patterns per cell.
- Priority: the coincidence-site-lattice literature may contain the tangent-line description of index-`p`
  coincidence lattices (not found in a brief search; NOTES.md).

## T2: per-pattern certificate on synthetic patterns

Setting: illustrative detector, Ni F lattice, predicted list `H = L_M`, observed spots = visible lines of
the present grains (merged when they coincide), each rotated by a random angle up to `κ = ε/2`, plus
`b` random spurious spots on the detector. Rodrigues boxes refined to half-width `2·10⁻⁴`; `τ = 4` at
`M = 50` (6 patterns per cell), `τ = 7` at `M = 100` (3 patterns per cell). "Listed" means every present
grain with at least `τ` visible spots lies in a returned region (it must, by soundness; this checks the
implementation). A *phantom region* is a returned region containing the absent parent; its *unique
support* is the number of its matched spots explained by no other region. Times are for one pattern
on one core (numpy). Full output: `verify.py --cert`.

| M | ε (rad) | spurious | configuration | spots | s/pattern | boxes | listed | other false regions | phantom regions | single-grain certificate |
|---:|---:|---:|---|---:|---:|---:|---|---:|---|---|
| 50 | 0.0003 | 0 | 1 grain | 4.2 | 0.08 | 9,216 | 6/6 | 0 | 0 | certified 6/6, radius 0.20° |
| 50 | 0.0003 | 0 | 2 random grains | 8.7 | 0.41 | 37,812 | 6/6 | 0 | 0 |  |
| 50 | 0.0003 | 0 | 3 random grains | 12.0 | 0.79 | 61,455 | 6/6 | 0 | 0 |  |
| 50 | 0.0003 | 0 | parent + twin | 6.8 | 0.21 | 23,388 | 6/6 | 0 | 0 |  |
| 50 | 0.0003 | 0 | Sigma9 pair, parent absent | 7.0 | 0.24 | 25,472 | 6/6 | 0 | 0 |  |
| 50 | 0.0003 | 0 | 4 twins, parent absent | 14.7 | 1.23 | 80,397 | 6/6 | 0 | 2 (scores 4, 4; unique 0, 0) |  |
| 50 | 0.0003 | 3 | 1 grain | 6.8 | 0.20 | 23,243 | 6/6 | 0 | 0 | certified 4/6, radius 0.20° |
| 50 | 0.0003 | 3 | 2 random grains | 11.2 | 0.62 | 51,275 | 6/6 | 0 | 0 |  |
| 50 | 0.0003 | 3 | 3 random grains | 15.0 | 1.14 | 75,269 | 6/6 | 0 | 0 |  |
| 50 | 0.0003 | 3 | parent + twin | 10.3 | 0.54 | 48,053 | 6/6 | 0 | 0 |  |
| 50 | 0.0003 | 3 | Sigma9 pair, parent absent | 11.0 | 0.58 | 48,949 | 6/6 | 0 | 0 |  |
| 50 | 0.0003 | 3 | 4 twins, parent absent | 18.2 | 1.96 | 112,891 | 6/6 | 0 | 2 (scores 4, 4; unique 0, 1) |  |
| 50 | 0.001 | 0 | 1 grain | 5.0 | 0.13 | 15,452 | 6/6 | 0 | 0 | certified 5/6, radius 0.53° |
| 50 | 0.001 | 0 | 2 random grains | 8.3 | 0.39 | 37,920 | 6/6 | 0 | 0 |  |
| 50 | 0.001 | 0 | 3 random grains | 11.8 | 0.79 | 62,573 | 6/6 | 0 | 0 |  |
| 50 | 0.001 | 0 | parent + twin | 6.8 | 0.26 | 27,971 | 6/6 | 0 | 0 |  |
| 50 | 0.001 | 0 | Sigma9 pair, parent absent | 7.7 | 0.32 | 33,233 | 6/6 | 0 | 0 |  |
| 50 | 0.001 | 0 | 4 twins, parent absent | 13.8 | 1.21 | 81,277 | 6/6 | 0 | 1 (scores 4; unique 0) |  |
| 50 | 0.001 | 3 | 1 grain | 7.7 | 0.31 | 32,955 | 6/6 | 0 | 0 | certified 6/6, radius 0.49° |
| 50 | 0.001 | 3 | 2 random grains | 12.2 | 0.82 | 64,312 | 6/6 | 0 | 0 |  |
| 50 | 0.001 | 3 | 3 random grains | 17.2 | 1.93 | 111,169 | 6/6 | 0 | 0 |  |
| 50 | 0.001 | 3 | parent + twin | 11.0 | 0.71 | 57,973 | 6/6 | 0 | 0 |  |
| 50 | 0.001 | 3 | Sigma9 pair, parent absent | 12.3 | 0.92 | 65,033 | 6/6 | 0 | 1 (scores 4; unique 0) |  |
| 50 | 0.001 | 3 | 4 twins, parent absent | 17.7 | 2.06 | 115,409 | 6/6 | 0 | 3 (scores 4, 4, 4; unique 0, 0, 1) |  |
| 100 | 0.0003 | 0 | 1 grain | 13.3 | 5.26 | 113,576 | 3/3 | 0 | 0 | certified 3/3, radius 0.27° |
| 100 | 0.0003 | 0 | 2 random grains             spots  26.0 time  24.90s boxes   331635 grains with >= tau spots all listed   M=100 eps=0.0003 spurious=0 3 random grains | 41.0 | 250.77 | 2,345,993 | 6/6 | 96 | 0 |  |
| 100 | 0.0003 | 0 | parent + twin | 24.5 | 72.48 | 1,028,116 | 6/6 | 65 | 0 |  |
| 100 | 0.0003 | 0 | Sigma9 pair, parent absent | 25.7 | 80.72 | 1,112,716 | 6/6 | 51 | 6 (scores 7, 5, 7, 9, 6, 10; unique 0, 0, 0, 0, 0, 0) |  |
| 100 | 0.0003 | 0 | 4 twins, parent absent | 47.0 | 110.62 | 885,859 | 3/3 | 1 | 3 (scores 11, 10, 11; unique 0, 0, 0) |  |
| 100 | 0.0003 | 3 | 1 grain | 16.7 | 10.02 | 185,712 | 3/3 | 0 | 0 | certified 3/3, radius 0.29° |
| 100 | 0.0003 | 3 | 2 random grains | 31.3 | 37.80 | 423,616 | 3/3 | 0 | 0 |  |
| 100 | 0.0003 | 3 | 3 random grains | 43.0 | 84.83 | 738,013 | 3/3 | 0 | 0 |  |
| 100 | 0.0003 | 3 | parent + twin | 26.7 | 25.95 | 337,248 | 3/3 | 0 | 0 |  |
| 100 | 0.0003 | 3 | Sigma9 pair, parent absent | 28.3 | 30.34 | 378,168 | 3/3 | 0 | 3 (scores 7, 9, 7; unique 0, 0, 0) |  |
| 100 | 0.0003 | 3 | 4 twins, parent absent | 49.0 | 126.34 | 978,672 | 3/3 | 0 | 3 (scores 9, 11, 8; unique 0, 0, 0) |  |
| 100 | 0.001 | 0 | 1 grain | 14.0 | 6.77 | 141,224 | 3/3 | 0 | 0 | certified 3/3, radius 0.63° |
| 100 | 0.001 | 0 | 2 random grains | 28.3 | 32.46 | 390,621 | 3/3 | 0 | 0 |  |
| 100 | 0.001 | 0 | 3 random grains | 41.7 | 88.50 | 785,835 | 3/3 | 0 | 0 |  |
| 100 | 0.001 | 0 | parent + twin | 22.7 | 21.12 | 311,064 | 3/3 | 1 | 0 |  |
| 100 | 0.001 | 0 | Sigma9 pair, parent absent | 26.3 | 27.47 | 361,181 | 3/3 | 1 | 2 (scores 8, 9; unique 0, 0) |  |
| 100 | 0.001 | 0 | 4 twins, parent absent | 46.7 | 125.40 | 1,001,280 | 3/3 | 0 | 3 (scores 12, 10, 9; unique 0, 0, 0) |  |
| 100 | 0.001 | 3 | 1 grain | 17.0 | 11.14 | 207,277 | 3/3 | 1 | 0 | certified 3/3, radius 0.61° |
| 100 | 0.001 | 3 | 2 random grains | 31.7 | 42.70 | 476,587 | 3/3 | 1 | 0 |  |
| 100 | 0.001 | 3 | 3 random grains | 46.0 | 114.40 | 971,307 | 3/3 | 2 | 0 |  |
| 100 | 0.001 | 3 | parent + twin | 26.7 | 26.44 | 357,963 | 3/3 | 1 | 0 |  |
| 100 | 0.001 | 3 | Sigma9 pair, parent absent | 29.3 | 33.21 | 402,448 | 3/3 | 0 | 2 (scores 8, 8; unique 0, 0) |  |
| 100 | 0.001 | 3 | 4 twins, parent absent | 51.3 | 157.29 | 1,211,800 | 3/3 | 0 | 3 (scores 11, 13, 7; unique 0, 0, 0) |  |

Reading:
- **Single grain.** The pattern was certified unique (its region's lower bound above `τ − 1` and above
  every other region's upper bound) in 21 of 24 patterns at M = 50 and in all 12 at M = 100, with region
  radius 0.2–0.6°. In the three failures no other orientation reached `τ` at all; the grain either showed
  fewer than `τ` spots or the lower bound, taken at sampled leaf centres, lost a match (no local
  refinement is implemented). AE's worst-case rule needs 6 matched lines for Ni at M = 50, which only
  about 9% of poses show; the per-pattern certificate needs only the actual pattern to be unambiguous,
  and succeeded with 4–5 spots.
- **Multigrain.** All present grains with at least `τ` spots were always listed (as soundness requires).
  Phantom regions appeared only where the theory predicts: the absent parent of a Σ9 pair or of four
  twins. A few other false regions (orientations reaching `τ` that are neither present nor the parent,
  mostly with three random grains or spurious spots at M = 100) were listed and not analysed further. Their scores are high (at M = 100 with four twins present, 10–11 against about 12–13 for the
  real twins) but their unique support was 0 (once 1, a spurious spot) in every trial: a phantom is
  exposed by the certificate, not hidden by it.
- **Cost.** 0.1–2 s per pattern at M = 50; 5–160 s at M = 100 (dominated by the number of spots times
  the 433 predicted lines per box); boxes evaluated grow roughly linearly with the number of spots. The
  whole `--cert` run took 65 minutes.

## Coordinator's check (claude-fable-5-2; partial, done with little usage allowance left)

- **Independent recount** (`checks/LAU_phantom_grains_recheck.py`, my code; it rotates each direction by the twin
  operation directly and does not use the run's lemma): lines of an absent orientation explained by one to four of
  its twins. P list, M = 100: 577, 955, 1207, 1333 of 1729; I list, M = 100: 295, 491, 621, 685 of 889. Both match the
  run exactly. F list, M = 20: four twins explain 34 of 49, also as the run says. The fractions approach 1/3, 5/9,
  19/27 and 7/9.
- **Lean.** `Check.lean` compiles with no errors; 20 axiom reports, all within the standard three. I have not yet
  read the Lean statements line by line.
- **Not checked by me:** the extremal claim (that no set of two, three or four present grains of any kind beats the
  twins, in the limit), the domination lemma, the finite-cutoff exception with a Sigma 5 relative, the branch-and-bound
  certificate experiments, the detector sampling, the covariance statements, and the reading of the indexing codes.
  Treat those as the run's unreviewed results. Priority is not established.

## Independent cross-check (claude-opus-5-5, wave 4)

Report: [CROSSCHECK.md](CROSSCHECK.md). Verdict: correct. The referee read the extremal reduction line by line and
reproduced it with its own exact search over all subsets of the 46 coincidence classes of index 3, 5, 9 and 15 plus
members of index 7, 11 and 13: maxima 5/9, 19/27, 7/9 for two, three and four present grains, attained only by
distinct twins, with every runner-up value matching. It confirmed the finite-cutoff exception (F list, M = 20: 38 of
49 lines, also reached by two twins plus two Sigma 5 relatives). The extremal claim rests on two lemmas of
results/laue-wrong-orientation/ (equidistribution and the irrational-rotation bound), as the README says.
Lean nit: `lines_complete` assumes M <= r^2 but the counts use r = 4 at M = 20 and r = 7 at M = 50, so for those rows
Lean does not certify that the line list is complete (it is; the hypothesis could be M < (r+1)^2). The certificate
soundness lemma implies the branch-and-bound claim once the cell-covering hypothesis is supplied; Lean does not
supply it, and the code is floating point. Not checked: detector statistics, certificate experiments, the covariance
result, priority.

## Priority note (snippets and abstracts only)
Prior work for the one-twin case: that a single Sigma 3 twin explains 1/3 of the lines in the limit is classical
(twin index 3; International Tables Vol. D, ch. 3.3), and Schmidt's GrainSpotter paper (J. Appl. Cryst. 2014)
documents "pseudo-twins" sharing part of a grain's reflections as a source of false grains in 3DXRD indexing. Both
must be cited. Nothing was found on several twins jointly faking an absent grain or on the 5/9, 19/27, 7/9 limits.
Practical remark from the search: HEDM codes filter spurious grains with completeness thresholds near 0.79, just
above the four-twin limit 7/9 = 0.778.
