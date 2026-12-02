# Notes: claude-opus-5-5 attempt (xhigh)

This attempt was made by **claude-opus-5-5 at xhigh reasoning effort**. It adds files with the suffix
`-opus` (`PROOF-opus.md`, `NOTES-opus.md`, `verify_opus.py`, `CheckOpus.lean`, `hexsearch_opus.c`,
`hexagon-opus.tsv`) and a dated section in `README.md`; the earlier files were read but not changed.

## 1. Sources and the exact question

Fetched once each with a plain HTTP client into `.scratch/planar-covariogram-opus/` and searched locally.

* **Averkov–Langfeld 2012**, arXiv:1011.5530v3, <https://arxiv.org/html/1011.5530v3>.
  * Class `K(ℤ²)`: finite lattice-convex sets (intersection of `ℤ²` with a convex set) whose affine hull is
    the plane. Homometric: equal covariograms; nontrivially homometric: additionally not equal up to
    translations and point reflections.
  * Direct sum of lattice sets `S, T` (unique representation); `K = S ⊕ T`, `L = S ⊕ (−T)` are homometric,
    nontrivially iff neither `S` nor `T` is centrally symmetric. Such pairs are called **geometrically
    constructible**. Rosenblatt–Seymour (1982) is quoted: homometric elements of `𝔽[ℤ^d]` are `Z^u h₁h₂` and
    `cZ^v h₁h₂*`.
  * **Theorem 2.1**: `m'(K), m''(K), m(K), U(K) ∪ U(−K), δ(K)` are determined by `g_K`; if
    `m(K) ≥ δ(K)² + δ(K) + 1` then `K` is determined up to translation and reflection. (`m'`: smallest edge
    cardinality; `m''`: smallest `|F(K,u)| − |F(K,−u)| + 1` over unequal parallel edges; `δ`: ratio of
    largest to smallest nonzero `|det|` of primitive edge normals.)
  * **Question 2.4** (verbatim in substance): do there exist nontrivially homometric pairs `(K,L)` of sets in
    `K(ℤ²)` which are not geometrically constructible? An exhaustive computer search found all homometric
    pairs in `{1..6}×{1..5}` constructible.
  * **Theorem 2.5 / Corollary 2.6**: classification of lattice-convex direct sums `S ⊕ T` with `T` of
    lattice width one (two adjacent lines): nontrivial pairs need `k = ℓ+1`, `S` lattice-convex in
    `𝕃 = ℤ(−k−1,1) + ℤ(ℓ+1,1)` with edges parallel to `w₁, w₂, w₁+w₂`.
  * **Question 2.7** (also open): are there constructible nontrivial pairs not covered by Corollary 2.6?
* **Averkov–Langfeld 2016**, arXiv:1412.7676v2, <https://arxiv.org/html/1412.7676v2>.
  * Proposition 1.1 (direct sums and homometry; proved in their §3 "as a service"). Example 1.2: the family
    `T = {0..k}×{0} ∪ {0..k−1}×{1}`, `𝕃 = ℤ(k+1,−1) + ℤ(k,1)`, `S` `𝕃`-convex with edges parallel to
    `b₁, b₂, b₂ − b₁`. The DGN 2005 and GGZ 2005 pairs are members up to coordinates.
  * Theorem 2.1 (convexity of `S ⊕ T` for tilings `𝕄 = 𝕃 ⊕ T`), 2.3 (finiteness of `W(T,𝕃)`), **Theorem 2.4**
    (complete classification in the plane *under the tiling hypothesis* `𝕄 = 𝕃 ⊕ T`, `S ⊂ 𝕃`: exactly
    Example 1.2).
  * **Problem 2.5**: pairs representable (not representable) as `K = S ⊕ T`, `L = S ⊕ (−T)` are called
    geometrically constructible (inconstructible); do there exist geometrically inconstructible homometric
    pairs of lattice-convex sets? Raised in AL2012 Question 2.4 for `d = 2`; lattice-convexity is crucial
    since inconstructible pairs exist without it (RS82). Problems 2.6, 2.7 concern Theorem 2.1 and `W`.
* **Bianchi, "The covariogram problem"** (survey, 2023), author's PDF
  <https://people.dimai.unifi.it/bianchi/lavori/covariogram_survey14.pdf>, §6 read; the PDF was read in
  `.scratch` and deleted. It restates AL's Theorem 2.1 (as Theorem 6.4, with the `4l⁴+2l²+1` form),
  Example 6.5 and the 2016 classification, and says that whether there are nontrivially homometric planar
  pairs not arising from `A + B`, `A + (−B)` is asked, reporting only the 6×5 search. No resolution.
* Colloquium abstract (Langfeld, TU Berlin, 8 June 2015,
  <https://www3.math.tu-berlin.de/combi/MDS/Vorlesungen-SS15/vl-06-08.html>): same summary, nothing new.

**Difference from the lead.** None of substance. The lead's integral offset `b` matches the 2016 real-factor
definition (shown in the earlier README). The question is Problem 2.5 restricted to `d = 2`
(= AL2012 Question 2.4).

## 2. Literature check for a resolution

* arXiv API, `search_query=all:covariogram`, sorted by submission date: 34 results, newest 2026-11-25; the
  only lattice-convex papers are the two AL papers; nothing after 2016 on the discrete planar question.
* arXiv API, `all:homometric`: 18 results; post-2015 items concern cyclic groups (ℤ_n five-point sets,
  2024 and 2026), the affine line group, dihedral groups, music; none on lattice-convex sets.
* Web search (standard and extended mode): "geometrically inconstructible" homometric lattice-convex;
  "discrete covariogram lattice-convex homometric direct sum Averkov Langfeld". Only the AL papers, the
  survey, the 2015 colloquium abstract and catalogue pages.
* The earlier attempt's OpenAlex forward-citation check (two citing works each) is consistent with this.

Conclusion: open as far as these searches show; no completeness guarantee (Google Scholar not queried).

## 3. What this attempt established

See `PROOF-opus.md`. In short:

1. **Review of the earlier drafts.** `WIDTH-ONE.md` (two-line factor ⇒ constructible): correct as written.
   `WIDTH-FOUR.md` (lattice width ≤ 4 ⇒ constructible): correct, after adding one step (the top row of the
   flipped factor equals `+x^s f`, not `−x^s f`; evaluation at `(1,1)` excludes the minus sign). The 288-case
   table was recomputed with independent code; it agrees with the draft. I added a linear finish using
   the convexity bound `|d_j| ≤ n_j`, and this finish is kernel-checked in Lean.
2. **Theorem 1** (new as far as found): a nontrivial pair needs at least six unbalanced edge classes,
   splitting into two zero-sum parts of size ≥ 3 (the unbalanced classes of the two Newton polygons).
   Hence lattice triangles, quadrilaterals and pentagons are determined, and hexagonal pairs reduce to
   two triangles (Proposition 2.1). The earlier census used the same boundary fact as a pruning filter
   (its NOTES, "Large-layer pruning"), without stating the corollary.
3. **Theorem 4** (new): if the flipped factor has height two with equal end rows in some direction and the
   common factor has no empty row, the partner is the image of `A` under a lattice reflection fixing that
   direction's rows. This generalizes the key step of the width-four draft to every partner height.

## 4. Computations (exact coverage)

| computation | coverage | result | where |
|---|---|---|---|
| 288-case table (2+2 split) | all 2·3!·4! systems | 250 one-dim, 38 two-dim (none strictly positive), 6 positive rays (4 distinct), all with nonzero lag-1 moment and all violating `p ≤ a` | `verify_opus.py` [1]; Lean `five_row_core` |
| Theorem 1 on data | all 121 certified pairs of `pairs.jsonl` plus the hexagon hits | holds; minimum number of unbalanced classes is 6 | `verify_opus.py` [2] |
| Theorem 4 on data | every ledger pair, both factors, all primitive directions with coordinates ≤ 6 | 13 instances meet the hypotheses, all mirrors; 0 of 32 controls are mirrors | `verify_opus.py` [3] |
| Six-row mirror class | all lattice-convex sets with six nonempty rows of length ≤ 28 and a row-mirror partner (axis through the end-row centres) | 48 nontrivial classes (9–165 points), all constructible | `mirror6_opus.c`, `mirror6_check_opus.py` |
| **Hexagon class** | **all** pairs of lattice triangles `(P,Q)` with no parallel edges and `|(P+Q)∩ℤ²| ≤ 200`, up to `GL₂(ℤ)` (P in Hermite normal form, Q in all orientations, area P ≤ area Q) | homometric pairs found only for `P` unimodular, `Q` = `t`·(triangle of normalized area 3), `t = 1..10` (sizes 9, 18, …, 198): Example 1.2 with `k = 1`. No other hexagonal pair. | `hexsearch_opus.c`, `hexagon-opus.tsv`, `verify_opus.py` [4] |

Hexagon search details. By Theorem 1 and Proposition 2.1, every nontrivial pair with a hexagonal hull is
`((P+Q)∩ℤ², (Q−P)∩ℤ²)` for lattice triangles `P, Q` with no parallel edges. The search bounds:
`|det(e,f)| ≤ area(P+Q) < |A| ≤ N` for every edge `e` of `P` and `f` of `Q`, which confines the edge
vectors of `Q` to a bounded region once `P` is fixed; `area(P) ≤ area(Q)` is no loss (swapping `P, Q` maps
the pair to `(A, −B)`). Filters, all necessary conditions: equal cardinality (mixed-area identity, exact),
equal centred second moments (exact), then the full sorted multiset of differences. Pick's count is
cross-checked against the filled count for every filled candidate (no mismatch). Positive control: the
published family appears at every size `3·(t+1)(t+2)/2 ≤ 200`, in both orientations.
Run statistics (N = 200, about 31 CPU minutes, under 10 MB): 3,169,258,492 candidate triangle pairs in the
bounded region; 683,381,336 with equal cardinality; 160 with equal second moments; 20 with equal
covariograms (10 sizes × 2 orientations), all `P` unimodular. `verify_opus.py` [4] re-verifies each hit
independently (lattice-convexity, covariogram, nontriviality, explicit decomposition `S ⊕ P`), and [5]
replays the search for N = 40.

**Six-row mirror class** (`mirror6_opus.c`, `mirror6_check_opus.py`). By Theorem 4, the open width-five
sub-case (I, no empty row) consists of six-row sets with `B = φ(A)`, `φ(i,j) = (κ + sj − i, j)`, whose mirror
axis passes through the centres of rows 0 and 5. The search covers **all** lattice-convex sets with six
nonempty rows, every row length at most `R = 28` (so up to 168 points), and a mirror axis of that kind,
with `s ∈ {0,1}` after shearing. It looks for `g_A = g_{φ(A)}`. Exact filters: the lag-4 sine-multiset
identity and `|d_j| ≤ n_j`. Then the lag-3 identity, tested by evaluation modulo `2^61 − 1` at three
points (a necessary condition), then the exact covariogram. The post-check re-verifies every hit
exactly, discards trivial ones (`φ(A)` a translate of `A` or `−A`), and tests constructibility by
grouping the irreducible factors (sympy) into 0/1 factors. Result at `R = 28` (51 s of C, 3 min of
Python): 80,268 raw hits, 80,072 trivial, **48 nontrivial classes (9 to 165 points), all
constructible**. This set is a superset of case (I, mirror): it does not require the flipped factor to
have height two. It is not a proof of that case.

## 5. What was tried and where it stops

* **Width five.** Cases from `PROOF-opus.md` §5: (I) balanced height-two factor, partner of height 3. With
  no empty row this is a six-row mirror pair `B = φ(A)`. The lag-4 identity gives a three-term multiset,
  but lag 3 has three sine-product terms and does not factor. I set up the stronger factorization
  constraints in trigonometric form: with `S_j = sin(d_jθ)sin(n_jθ)` and `C_j = cos(d_jθ)sin(n_jθ)`,
  `S_{j+1} + λS_j + S_{j−1} = μC_j` for `j = 0..K+2`, with `λ, μ` functions of `θ` only. This is a uniform
  three-term recurrence that the plain covariogram identities do not give. I did not solve it for `K = 3`.
  With one empty interior row, the two blocks of `G` can have different mirror axes, so the pair need not
  be a global mirror pair. Not settled. The six-row mirror search (§4) found no non-constructible example
  with rows of length ≤ 28. (II) Unbalanced height-two factor: the height-three factor is
  flipped, and the row differences are differences of intervals of *unequal* length. Not attempted
  beyond the normal form. Treat these three sub-cases as open.
* **Hexagons, interior coefficients.** Proposition 2.1 fixes the boundary coefficients of both triangle
  factors. A proof that the interior coefficients are 0 or 1 would settle all hexagonal hulls. Not found.
* **Counterexample search beyond the hexagon class.** Triangle + quadrilateral (all heptagonal hulls, by
  the same argument as Proposition 2.1) would need about `N⁵` candidates in the naive enumeration. Not run.
  The earlier census already covers every shape up to 73 points.

## 6. Rejected ideas (so nobody repeats them)

* *Proving determination from the boundary alone for six or more unbalanced classes.* Example 1.2 shows the
  boundary data (edge lengths and directions) can be shared by a nontrivial pair. Any further argument
  must use interior information.
* *Using `m(K)` from AL2012 Theorem 2.1.* Its hypothesis is a size condition; it says nothing about small
  edges, which is where all known pairs live (edges of length 1).
* *Expecting `G` to be 0/1 once `F` is 0/1.* Already false in one dimension: `[12] = (1+x²+x³+x⁵)·(1+x−x³+x⁵+x⁶)`.
  Constructibility is a property of a regrouping, not of the Rosenblatt–Seymour factors.
