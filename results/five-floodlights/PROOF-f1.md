# Five 36° vertex floodlights illuminate every convex pentagon: proof (run F1)

Run F1 was made by claude-fable-5-2 on 2026-11-29. Everything here is unverified until the coordinator has re-checked it.

**Status.** The pentagon case is proved here by a computer-assisted proof.

* **In Lean:** the implication `ComputationalLemma → PentagonTheorem` (theorem `MainReduction_proved`, standard axioms only). This covers §1–§4 below.
* **By exact computation, not in Lean:** `ComputationalLemma`, which says that every normalised pentagon has one of three explicit certificates. This is §5–§6. A C program builds a subdivision of a box in ℝ⁶ with a certificate on every piece, and an independent Python program re-checks every piece with unbounded integers.
* **On paper only:** Lemma 1.3 (the normalised pentagons lie in the root box) and Lemma 5.1 (the bound that both programs evaluate).

Each statement is marked **[paper]** (proved here), **[Lean]** (proved in `lean/XrayMath/Floodlights/`), or **[computer]** (exact integer computation, described in §5–§6).

## 0. Statement and conventions

Points are in ℝ². For vectors a, b write cross(a,b) = a₁b₂ − a₂b₁ and a·b for the dot product.

A *convex pentagon* has vertices V₀,…,V₄, labelled counterclockwise, with every triple V_i, V_j, V_k in cyclic order positively oriented: cross(V_j − V_i, V_k − V_i) > 0. Indices are taken mod 5. P is the convex hull.

A *floodlight* of aperture α at V is a closed wedge {V + r(cos φ, sin φ) : r ≥ 0, θ ≤ φ ≤ θ + α}; the aim θ is free.

> **Theorem 1.** For every convex pentagon there are five floodlights of aperture π/5, one at each vertex, whose union contains the pentagon.

The proof gives slightly more: aperture arctan(0.7265) ≈ 35.998° suffices.

The proof is computer-assisted. §1–§4 are elementary lemmas. §5 states the exact inequalities that the program checks. §6 is the computation.

## 1. Normalisation [paper; Lemmas 1.1 and 1.2 in Lean as `normalisation_reduction`]

**Lemma 1.1.** If Theorem 1 holds for a pentagon P, it holds for its image under any similarity of the plane, orientation-preserving or not, and it does not depend on which vertex is called V₀.

*Proof.* A similarity maps a floodlight of aperture α at V onto a floodlight of aperture α at the image of V, and maps unions to unions. After a reflection the vertices are in clockwise order; relabel them in reverse. ∎

**Lemma 1.2.** Every convex pentagon is the image, under a similarity (possibly orientation-reversing), of a pentagon in

Ω = { V₀ = (0,0), V₁ = (1,0), V₂, V₃, V₄ : convex and counterclockwise, |V_{m+1} − V_m| ≤ 1 for m = 1,…,4, and y₂ ≥ y₄ }.

*Proof.* Label the pentagon counterclockwise so that V₀V₁ is a longest edge, and apply the orientation-preserving similarity that takes V₀ to (0,0) and V₁ to (1,0). All edges now have length at most 1. If y₂ < y₄, apply the reflection ρ(x,y) = (1−x, y) and relabel V₀' = ρ(V₁), V₁' = ρ(V₀), V₂' = ρ(V₄), V₃' = ρ(V₃), V₄' = ρ(V₂). This is again counterclockwise with the same edge lengths, V₀' = (0,0), V₁' = (1,0), and y₂' = y₄ > y₂ = y₄'. ∎

**Lemma 1.3.** In the coordinates (x₂, y₂, x₃, y₃, x₄, y₄), Ω lies in the box R = [0,2]×[0,1]×[−1,2]×[0,2]×[−1,1]×[0,1].

*Proof.* V₀V₁ is an edge of a counterclockwise convex pentagon, so the other vertices have y > 0. |V₂ − V₁| ≤ 1 gives 0 ≤ x₂ ≤ 2 and y₂ ≤ 1. |V₄ − V₀| ≤ 1 gives −1 ≤ x₄ ≤ 1 and y₄ ≤ 1. |V₃ − V₂| ≤ 1 gives x₃ ≥ −1 and y₃ ≤ 2. |V₃ − V₄| ≤ 1 gives x₃ ≤ 2. ∎

So it suffices to prove Theorem 1 for the pentagons of Ω.

## 2. Wedges inside floodlights [paper; Lean `wedge_subset_light`]

For points V, a, b put wedge(V; a, b) = { x : cross(a − V, x − V) ≥ 0 and cross(x − V, b − V) ≥ 0 }.

**Lemma 2.1.** Let u = a − V and w = b − V satisfy cross(u,w) > 0, u·w > 0 and cross(u,w) ≤ T·(u·w) with 0 < T ≤ tan α, α < π/2. Then wedge(V; a, b) is contained in a floodlight of aperture α at V.

*Proof.* Write u = |u|(cos θ, sin θ). Because cross(u,w) > 0 and u·w > 0, w = |w|(cos(θ+φ), sin(θ+φ)) with 0 < φ < π/2 and tan φ = cross(u,w)/(u·w) ≤ T ≤ tan α, so φ ≤ α. Let x be in the wedge and z = x − V. Since cross(u,w) > 0, z = λu + μw with λ = cross(z,w)/cross(u,w) ≥ 0 and μ = cross(u,z)/cross(u,w) ≥ 0. A non-negative combination of two vectors with polar angles θ and θ+φ, φ < π, is 0 or has polar angle in [θ, θ+φ] ⊂ [θ, θ+α]. ∎

The numbers used are T = 7265/10000 and α = π/5: tan(π/5) = √(5 − 2√5) = 0.72654… > 0.7265.

## 3. Chains of five wedges [paper; Lean]

Let P be a convex pentagon. The boundary is parametrised by π ∈ ℝ/5ℤ: the point with parameter m + s (m an integer, 0 ≤ s ≤ 1) is (1−s)V_m + sV_{m+1}.

A *chain* is a choice of five boundary points p₀,…,p₄, the *junctions*, where p_j has parameter π_j with j − 2 < π_j < j + 2. So p_j lies on one of the four edges V_{j−2}V_{j−1}, V_{j−1}V_j, V_jV_{j+1}, V_{j+1}V_{j+2}, that is, anywhere on the boundary except on the closed edge V_{j+2}V_{j+3} opposite to V_j. We write σ_j = π_j − j ∈ (−2, 2) and require the *order condition*

σ_j − σ_{j+1} < 1 for every j.   (O)

The chain defines the wedges W_i = wedge(V_i; p_{i+2}, p_{i+3}). Put u_i = p_{i+2} − V_i and w_i = p_{i+3} − V_i.

**Lemma 3.1 (the wedges are proper) [Lean `proper_wedge`].** For a chain satisfying (O), cross(u_i, w_i) > 0 for every i.

*Proof.* Seen from V_i, the boundary point with parameter π ∈ (i, i+5) has a direction angle θ(π) measured counterclockwise from the edge V_iV_{i+1}. It is 0 on (i, i+1], strictly increasing on [i+1, i+4] from 0 to the interior angle β_i < π, and equal to β_i on [i+4, i+5). The junction p_{i+2} has parameter in (i, i+4) and p_{i+3} has parameter in (i+1, i+5), and by (O) the first parameter is smaller than the second. If the first is at most i+1, then θ(p_{i+2}) = 0 < θ(p_{i+3}). If the second is at least i+4, then θ(p_{i+3}) = β_i > θ(p_{i+2}). Otherwise both lie in (i+1, i+4), where θ is strictly increasing. So 0 ≤ θ(p_{i+2}) < θ(p_{i+3}) ≤ β_i < π and cross(u_i, w_i) = |u_i||w_i| sin(θ(p_{i+3}) − θ(p_{i+2})) > 0. ∎

For x in the plane define the strict conditions

A_i(x): cross(u_i, x − V_i) < 0,   B_i(x): cross(x − V_i, w_i) < 0.

A point x is outside W_i exactly when A_i(x) or B_i(x) holds.

**Lemma 3.2 (adjacent wedges leave no gap) [Lean `no_gap`].** For x ∈ P and every i, B_i(x) and A_{i+1}(x) do not both hold.

*Proof.* The two conditions involve the same junction q = p_{i+3}, which lies on one of the edges V_{i+1}V_{i+2}, V_{i+2}V_{i+3}, V_{i+3}V_{i+4}, V_{i+4}V_i.

* q on V_{i+1}V_{i+2}: q − V_{i+1} = s(V_{i+2} − V_{i+1}) with s ≥ 0, so cross(q − V_{i+1}, x − V_{i+1}) = s·cross(V_{i+2} − V_{i+1}, x − V_{i+1}) ≥ 0 because x is weakly left of every edge. So A_{i+1}(x) fails.
* q on V_{i+4}V_i: q − V_i = s(V_{i+4} − V_i) with s ≥ 0, and cross(x − V_i, V_{i+4} − V_i) = cross(V_i − V_{i+4}, x − V_{i+4}) ≥ 0 for the same reason. So B_i(x) fails.
* q on V_{i+2}V_{i+3} or V_{i+3}V_{i+4}: this is Fact 1 of the earlier run ([PROOF.md](PROOF.md) §2; Lean `fact1`). In short, V_i and V_{i+1} are strictly left of the edge through q, and the triple q, V_i, V_{i+1} is positively oriented, so the set of points left of V_i→q and right of V_{i+1}→q is the sector at q opposite to the triangle qV_iV_{i+1}; a point of P in that open sector would put q in the interior of P. ∎

**Proposition 3.3 (dichotomy) [Lean `uncovered_cases`].** If x ∈ P lies in none of the wedges W_i, then either A_i(x) holds for all five i, or B_i(x) holds for all five i.

*Proof.* For each i, A_i(x) or B_i(x). If B_i(x) holds for some i, then A_{i+1}(x) fails by Lemma 3.2, so B_{i+1}(x) holds; going round, all B hold. Otherwise no B holds, so all A hold. ∎

So a chain covers P as soon as the "all-A" set and the "all-B" set are empty. Each can be excluded in two ways.

**Lemma 3.4 (rule A) [Lean `no_allA_of_rule`].** Suppose σ_j ≤ 0 and σ_{j+2} ≤ 1 for some j. Then no x ∈ P satisfies both A_{j−2}(x) and A_j(x).

*Proof.* A_{j−2} involves the chord from V_{j−2} to p_j, and A_j the chord from V_j to p_{j+2}.

* If p_j is on V_{j−2}V_{j−1}, then p_j − V_{j−2} = s(V_{j−1} − V_{j−2}), s ≥ 0, and A_{j−2}(x) fails for x ∈ P as in Lemma 3.2.
* If p_j is on V_{j−1}V_j and p_{j+2} = V_j, then u_j = 0 and A_j(x) fails.
* If p_j is on V_{j−1}V_j and p_{j+2} ≠ V_j: because σ_{j+2} ≤ 1, p_{j+2} lies on the path V_jV_{j+1}V_{j+2}V_{j+3}, so V_{j−2} = V_{j+3} is weakly left and V_{j−1} strictly left of the chord V_j → p_{j+2}. This is the hypothesis of Fact 2 of the earlier run (Lean `fact2`): the points of P strictly right of V_{j−2} → p_j lie in the triangle V_{j−2}V_{j−1}p_j, all of whose vertices are weakly left of V_j → p_{j+2}. ∎

**Lemma 3.5 (rule B) [Lean `no_allB_of_rule`].** Suppose σ_k ≥ 0 and σ_{k+3} ≥ −1 for some k. Then no x ∈ P satisfies both B_k(x) and B_{k+2}(x).

*Proof.* Mirror image of Lemma 3.4: B_{k+2} involves the chord from V_{k+2} to p_k and B_k the chord from V_k to p_{k+3}. If p_k is on V_{k+1}V_{k+2}, B_{k+2}(x) fails for x ∈ P. If p_{k+3} = V_k, B_k(x) fails. Otherwise p_k is on V_kV_{k+1} and p_{k+3} is on the path V_{k+2}V_{k+3}V_{k+4}V_k, and Fact 3 of the earlier run (Lean `fact3`) applies. ∎

**Lemma 3.6 (rule O) [Lean `no_three_left`, `no_three_right`].** Let d₁, d₂, d₃ be vectors with cross(d₂,d₃), cross(d₃,d₁), cross(d₁,d₂) all positive or all negative, let Q₁, Q₂, Q₃ be points, and let O be a point with cross(d_m, O − Q_m) ≥ 0 for m = 1, 2, 3. Then no point x satisfies cross(d_m, x − Q_m) < 0 for m = 1, 2, 3. The same holds with both inequalities reversed.

*Proof.* Put λ₁ = cross(d₂,d₃), λ₂ = cross(d₃,d₁), λ₃ = cross(d₁,d₂). Then λ₁d₁ + λ₂d₂ + λ₃d₃ = 0 identically. If x existed, cross(d_m, x − O) = cross(d_m, x − Q_m) − cross(d_m, O − Q_m) < 0 for each m, so Σ λ_m cross(d_m, x − O) is non-zero with the sign opposite to that of the λ's. But it equals cross(Σ λ_m d_m, x − O) = 0. ∎

Rule O is applied with Q_m = V_m and d_m = u_m (three of the chords V_m → p_{m+2}) to exclude the all-A set, and with d_m = w_m and the reversed inequalities to exclude the all-B set.

**Theorem 3.7 (chain cover) [Lean `chain_cover`, `illuminable_of_slider`].** Let P be a convex pentagon and p₀,…,p₄ a chain satisfying (O). Suppose rule A or rule O excludes the all-A set, and rule B or rule O excludes the all-B set. Suppose also u_i·w_i > 0 and cross(u_i, w_i) ≤ T·(u_i·w_i) for every i, with T ≤ tan(π/5). Then P is illuminated by five floodlights of aperture π/5 at its vertices.

*Proof.* By Proposition 3.3 and the exclusions, P ⊂ W₀ ∪ … ∪ W₄. By Lemma 3.1 and Lemma 2.1 each W_i lies in a floodlight of aperture π/5 at V_i. ∎

The narrower family of the earlier run is the case |σ_j| ≤ 1; its "mixed" hypothesis is rules A and B together.

## 4. Two trivial certificates [paper; Lean `illuminable_of_small_angle`, `illuminable_of_thin`]

**Lemma 4.1 (small angle).** If a = V_{i+1} − V_i and b = V_{i−1} − V_i satisfy cross(a,b) ≤ T·(a·b) with T ≤ tan(π/5), then one floodlight at V_i of aperture π/5 contains P.

*Proof.* cross(a,b) > 0 by convexity, so a·b > 0. Every vertex V_k satisfies cross(a, V_k − V_i) ≥ 0 and cross(V_k − V_i, b) ≥ 0, and the wedge is convex, so P ⊂ wedge(V_i; V_{i+1}, V_{i−1}). Apply Lemma 2.1. ∎

**Lemma 4.2 (thin).** Let V_a ≠ V_b be two vertices, d = V_b − V_a, and suppose every vertex V_m satisfies |cross(d, V_m − V_a)| ≤ (H/2)|d|² with H ≤ tan(π/10). Then the two floodlights of aperture π/5 at V_a and V_b whose axes point at each other contain P.

*Proof.* Use coordinates (ξ, η) with V_a at the origin and V_b = (D, 0), D = |d|. The hypothesis says |η| ≤ HD/2 at every vertex, hence on P. Let (ξ, η) ∈ P. If ξ ≥ D/2 then |η| ≤ Hξ, so the point lies in the wedge at V_a with axis towards V_b and half-angle arctan H ≤ π/10. If ξ ≤ D/2 then D − ξ ≥ D/2 and |η| ≤ H(D − ξ), so it lies in the corresponding wedge at V_b. ∎

The number used is H = 3249/10000 < tan(π/10) = 0.32491….

## 5. Exact bounds on a box [paper]

All quantities checked by the program are values of a form

F(u, w) = α (u·w) + β cross(u, w),   α, β integers,

where u and w are affine in the vertex coordinates: u = Σ_m c_m V_m + k, w = Σ_m c'_m V_m + k', with integer coefficients c_m, c'_m and constant integer vectors k, k'.

A *box* B prescribes intervals for the six coordinates of V₂, V₃, V₄. Let V_m^c be the centre and r_m^x, r_m^y the half-widths (zero for V₀, V₁). Put u_c, w_c for the values at the centre.

**Lemma 5.1.** For every point of the box,

F(u,w) ≥ F(u_c,w_c) − Σ_m ( r_m^x |g_m^x| + r_m^y |g_m^y| ) − Σ_{m≠n} |c_m c'_n| ( |α|(r_m^x r_n^x + r_m^y r_n^y) + |β|(r_m^x r_n^y + r_m^y r_n^x) ) + Σ_m min(0, c_m c'_m α ((r_m^x)² + (r_m^y)²)),

where g_m^x = c_m F(e_x, w_c) + c'_m F(u_c, e_x) and g_m^y = c_m F(e_y, w_c) + c'_m F(u_c, e_y). The matching upper bound holds with the signs of the three correction terms reversed and min replaced by max.

*Proof.* Write V_m = V_m^c + δ_m with |δ_m^x| ≤ r_m^x, |δ_m^y| ≤ r_m^y. Then u = u_c + Σ c_m δ_m and w = w_c + Σ c'_m δ_m, and by bilinearity

F(u,w) = F(u_c,w_c) + Σ_m [ c_m F(δ_m, w_c) + c'_m F(u_c, δ_m) ] + Σ_{m,n} c_m c'_n F(δ_m, δ_n).

The first sum is linear in the δ's with coefficients g_m^x, g_m^y. For m ≠ n, |F(δ_m, δ_n)| ≤ |α|(r_m^x r_n^x + r_m^y r_n^y) + |β|(r_m^x r_n^y + r_m^y r_n^x). For m = n, F(δ_m, δ_m) = α|δ_m|², which lies between 0 and α((r_m^x)² + (r_m^y)²). ∎

The bounds are computed in integers. Coordinates are stored in units of 1/32768, sliders in units of 1/64, so every term is an integer below 2⁹⁰ in absolute value; 128-bit signed integers are used, and the independent checker uses unbounded integers.

## 6. The computation [computer]

### 6.1 What is proved for each box

The root box R of Lemma 1.3 is split repeatedly, each time by halving one coordinate interval. Every final box (a *leaf*) carries one of the following labels, and the stated inequalities are verified with Lemma 5.1 for all points of the box.

| Label | Exact test on the box | Consequence for pentagons of Ω in the box |
|---|---|---|
| symmetry | sup y₂ < inf y₄ | there are none |
| nonconvex (i,j,k) | upper bound of cross(V_j − V_i, V_k − V_i) is ≤ 0, for a triple i < j < k | there are none |
| long edge m | lower bound of |V_{m+1} − V_m|² is > 1, m ∈ {1,2,3,4} | there are none |
| small angle i | lower bound of T(a·b) − cross(a,b) is ≥ 0, a = V_{i+1} − V_i, b = V_{i−1} − V_i | Lemma 4.1 |
| thin (a,b) | lower bounds of H|d|² ∓ 2 cross(d, V_m − V_a) are ≥ 0 for the three other vertices | Lemma 4.2 |
| chain σ | the conditions listed below | Theorem 3.7 |

For a chain leaf the certificate consists of five sliders σ_j, multiples of 1/64 with |σ_j| ≤ 127/64, and, when rule O is used, a triple of indices and an integer point O for the all-A set and likewise for the all-B set. The program checks:

1. the order condition (O);
2. for each i, the lower bound of u_i·w_i is > 0 and the lower bound of T(u_i·w_i) − cross(u_i,w_i) is ≥ 0;
3. for the all-A set: rule A (a condition on σ only), or rule O, namely for the triple (m₁,m₂,m₃) the three numbers cross(u_{m₂},u_{m₃}), cross(u_{m₃},u_{m₁}), cross(u_{m₁},u_{m₂}) have lower bounds > 0, or all have upper bounds < 0, and cross(u_m, O − V_m) has lower bound ≥ 0 for the three m;
4. for the all-B set: rule B, or rule O with w in place of u and upper bound ≤ 0 for cross(w_m, O − V_m).

Here u_i and w_i are affine in the vertex coordinates, because p_j is an affine combination of two vertices with fixed weights. The tests therefore hold for every point of the box, in particular for every pentagon of Ω in it.

**Proposition 6.1.** If every leaf carries one of the labels above, Theorem 1 holds.

*Proof.* Let P be a convex pentagon. By Lemmas 1.1 and 1.2 we may assume P ∈ Ω. By Lemma 1.3 its coordinate vector lies in R, hence in some leaf. The leaf is not labelled symmetry, nonconvex or long edge, since P ∈ Ω contradicts each of those tests. For the three remaining labels the lemma or theorem in the last column gives the five floodlights. ∎

### 6.2 The program

`cert_f1.c` performs the subdivision. For each box it tries the exclusion and trivial tests, then looks for a chain certificate by a local search over σ that starts from the certificate of the parent box, with occasional restarts from fixed and pseudo-random starting points. The search uses floating point, but a certificate is accepted only if the exact tests of §6.1 pass. If no certificate is found, the widest coordinate interval is halved.

The program writes the whole tree to a file: for every internal node the coordinate that was split, for every leaf its label and certificate.

### 6.3 The independent check

`verify_f1.py` reads that file, rebuilds every box from the root by the recorded splits, and re-evaluates the tests of §6.1 with Python's unbounded integers. It shares no code with `cert_f1.c`. Because the boxes are rebuilt from the root, the leaves cover R by construction.

### 6.4 Outcome

The run of 2026-11-29 with T = 7265/10000 and H = 3249/10000 ended with every box labelled.

| | |
|---|---|
| splits | 565,050 |
| leaves | 565,051 |
| nonconvex / long edge / symmetry | 52,617 / 52,630 / 33,320 |
| small angle / thin | 5,613 / 61 |
| chain | 420,810 |
| deepest leaf | 32 splits below the root |
| tree file | 8,822,135 bytes, SHA-256 `af3f02a7…db29e4` (full value in [NOTES-f1.md](NOTES-f1.md) §4) |
| `cert_f1.c` | 239 s with 12 threads |
| `verify_f1.py` | every leaf accepted, 18 s |

By Proposition 6.1 this proves Theorem 1, given Lemmas 1.3 and 5.1 and the Lean reduction.

In Lean terms: the labels "small angle", "thin" and "chain" are the three disjuncts of `Certified V`, with the same constants, and the three exclusion labels contradict `Normalised V`. So the computation establishes `ComputationalLemma` of `lean/XrayMath/Floodlights/Statement.lean`, and `MainReduction_proved` turns it into `PentagonTheorem`.

### 6.5 What the Lean development covers

| Paper | Lean (`lean/XrayMath/Floodlights/`) |
|---|---|
| Lemmas 1.1, 1.2 | `normalisation_reduction` (`Normalise.lean`) |
| Lemma 2.1 | `wedge_subset_light` (`Light.lean`) |
| Lemma 3.1 | `proper_wedge` (`Slider.lean`) |
| Lemma 3.2, Proposition 3.3 | `no_gap`, `uncovered_cases` (`Cover.lean`) |
| Lemmas 3.4, 3.5, 3.6 | `no_allA_of_rule`, `no_allB_of_rule`, `no_three_left`, `no_three_right` (`Cover.lean`) |
| Theorem 3.7 | `chain_cover` (`Cover.lean`), `illuminable_of_slider` (`Slider.lean`) |
| Lemmas 4.1, 4.2 | `illuminable_of_small_angle`, `illuminable_of_thin` (`Light.lean`) |
| tan(π/5) > 0.7265, 2H/(1−H²) ≤ tan(π/5) | `tan_pi_div_five_gt`, `thin_constant` (`Light.lean`) |
| the three certificates are sound | `CertificateSound_proved` (`Proved.lean`) |
| Proposition 6.1, given the computation | `MainReduction_proved` (`Proved.lean`) |
| Lemma 1.3, Lemma 5.1, §6 | not in Lean |

## 7. Further results from this run

These are not needed for Theorem 1.

### 7.1 An identity for the apertures of a chain [paper]

For a chain let α_i be the angle of W_i at V_i and c_j the angle ∠V_{j+2} p_j V_{j+3} under which the junction p_j sees the edge opposite to V_j (defined for junctions on the two edges at V_j).

**Proposition 7.1.** α₀ + … + α₄ + c₀ + … + c₄ = 2π.

*Proof.* In the triangle V_iV_{i+1}p_{i+3} let A_i and B_i be the angles at V_i and V_{i+1}; the angle at p_{i+3} is c_{i+3}. Measured from the edge V_iV_{i+1}, the ray from V_i to p_{i+3} has direction A_i, and the ray to p_{i+2} has direction β_i − B_{i−1}. So α_i = A_i + B_{i−1} − β_i. Summing, Σα_i = Σ(A_i + B_i) − Σβ_i = Σ(π − c_{i+3}) − 3π. ∎

With p_j = V_j this is the pentagram identity t₀ + … + t₄ = π of the earlier run.

### 7.2 The pentagram cover is never optimal [paper]

Let a_j = ∠V_{j+1}V_jV_{j+2}, t_j = ∠V_{j+2}V_jV_{j+3}, b_j = ∠V_{j+3}V_jV_{j+4}.

**Lemma 7.2.** Π sin a_j = Π sin b_j and Π sin(a_j + t_j) = Π sin(b_j + t_j). With A the first product and B the second, B > A.

*Proof.* The sine rule in the triangles V_jV_{j+1}V_{j+2} gives sin a_j / sin b_{j+2} = |V_{j+1}V_{j+2}| / |V_jV_{j+1}|, and the product over j of the right-hand sides is 1. The sine rule in the triangles V_jV_{j+2}V_{j+3} gives sin(a_{j+2} + t_{j+2}) / sin(t_{j+3} + b_{j+3}) = |V_jV_{j+3}| / |V_jV_{j+2}|, and each diagonal occurs once above and once below. Finally sin(a+t) sin(b+t) − sin a sin b = sin t · sin(a+b+t), which is positive for a + b + t = β_j < π, so B² > A². ∎

**Proposition 7.3.** For every convex pentagon there is a chain, with all junctions on the edges V_jV_{j+1} and arbitrarily close to the vertices V_j, that covers P and has α_i < t_i for all five i.

*Proof.* Let p_j be the point of V_jV_{j+1} at distance s_j from V_j, and let x_j, y_j be the angles ∠V_jV_{j+3}p_j and ∠V_jV_{j+2}p_j. Then α_i = t_i − x_{i+2} + y_{i+3}, and to first order x_j = s_j sin(a_j + t_j)/|V_jV_{j+3}| and y_j = r_j x_j, where the product of the five ratios r_j equals A/B < 1 by Lemma 7.2. Choose x_{j+1} = θ x_j / r_{j+1} with θ = (A/B)^{1/5} < 1; this is consistent round the cycle, and y_{j+1} = θ x_j < x_j for every j. Scaling all s_j by a small factor makes the first-order terms dominate, so α_i < t_i. For the cover: rule B applies because all junctions are ahead. For the all-A set use rule O with the chords from V₀, V₂, V₄: at s = 0 they are the diagonals V₀V₂, V₂V₄, V₄V₁, the three cross products are positive by convexity, and O = V₂ is strictly left of V₄ → V₁ and on the other two; a point O slightly inside P near V₂ is strictly left of all three, and this persists for small s. ∎

So the cover by the five triangles V_iV_{i+2}V_{i+3} can always be improved in all five apertures at once. In particular a pentagon whose five tip angles are all 36° needs strictly less than 36°.

### 7.3 A sufficient condition for the narrow family [paper]

Let τ_i = t_i − π/5 and S_j = τ₃ + τ₄ + … + τ_{j+2} (S₀ = 0). Let Γ_j be the circle through V_j, V_{j+2}, V_{j+3} and D_j its closed disk. Let m_j⁺ be the largest value of ∠V_jV_{j+3}p over points p of the edge V_jV_{j+1} such that the segment V_jp lies in D_j (zero if the edge leaves D_j at once), and m_j⁻ the largest value of ∠V_jV_{j+2}p over points p of the edge V_jV_{j−1} with V_jp ⊂ D_j.

**Proposition 7.4.** If max_j (S_j − m_j⁻) ≤ min_j (S_j + m_j⁺), then P is illuminated by five vertex floodlights of aperture π/5, by a chain with |σ_j| ≤ 1 to which rules A and B apply.

*Proof.* The interval [max_j(S_j − m_j⁻), min_j(S_j + m_j⁺)] meets [min S, max S], because m_j^± ≥ 0. Take c in both and put z_j = c − S_j, so −m_j⁻ ≤ z_j ≤ m_j⁺. If z_j ≥ 0 choose p_j on V_jV_{j+1} inside D_j with x_j = z_j; if z_j < 0 choose p_j on V_jV_{j−1} inside D_j with y_j = z_j (signed angles, negative behind). A point p inside D_j sees V_{j+2}V_{j+3} under an angle at least t_j, and x_j − y_j equals that angle minus t_j, so y_j ≤ z_j ≤ x_j in both cases. Then α_i = t_i − x_{i+2} + y_{i+3} ≤ t_i − z_{i+2} + z_{i+3} = t_i − τ_i = π/5. Since c lies between min S and max S, some z_j ≤ 0 and some z_k ≥ 0, so rules A and B apply. ∎

At each vertex at least one of m_j⁺, m_j⁻ is positive: the edge towards V_{j+1} leaves D_j at once exactly when a_j > ∠V_jV_{j+3}V_{j+2}, the edge towards V_{j−1} exactly when b_j > ∠V_jV_{j+2}V_{j+3}, and both together would give β_j > π.

### 7.4 What remains conjectural

Conjecture S of the earlier run (the narrow family with rules A and B always reaches 36°) is neither proved nor refuted here. It is not needed for Theorem 1. Evidence and partial analysis are in [NOTES-f1.md](NOTES-f1.md) §4.
