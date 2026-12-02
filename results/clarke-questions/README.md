A — paper proof, checked by the coordinator against the source | B — paper proof, traced by the coordinator, no independent referee | C — witness verified by the coordinator (2026-11-26)

# Three questions on equivariant Ehrhart theory

The statements below are from Oliver Clarke, *The equivariant Ehrhart theory of polytopes with order-two symmetries: Part II*, v1. The notation $p,q$ counts the positive and negative eigendirections **including the height direction**. The polynomial $H$ is the numerator of the fixed counting series over $(1-t^2)^p$. [Source, §§6 and 8](https://arxiv.org/html/2610.17988v1)

### A. Conjecture 8.5 (Coefficient-wise inequality)

> For any $\sigma$-invariant lattice polytope $P$, we have
> $$
> \left[(1+t)^{p-q}h^{*}_{P}(t)\right]_{i}\geq[H(t)]_{i}\quad\text{if }p\geq q\qquad\text{and}\qquad
> \left[h^{*}_{P}\right]_{i}\geq[(1+t)^{q-p}H(t)]_{i}\quad\text{if }p<q,
> $$
> where $[f(t)]_{i}$ denotes the coefficient of $t^{i}$ of the polynomial $f(t)$.

**Outcome.** The inequality follows by adding pairs of exchanged lattice apices until Clarke's Corollary 4.4 applies.

### B. Question 6.7 (Dimension three)

> For $n=3$ and type $(2,0,1)$, is there a lattice polytope where $\varphi[t]$ is polynomial but $P$ has an obstructing face?

**Outcome.** No. An obstructing face forces a fixed polygon edge with half-integral support, giving different linear Ehrhart coefficients on the two parities.

### C. Question 8.8 (Sets of effective dilates)

> For which sets $E$ of odd positive integers is there a $\sigma$-invariant lattice polytope $P$ such that $\varphi_{mP}[t]$ is effective exactly for the even positive integers $m$ together with the integers $m\in E$? The dichotomy above suggests that $E$ is either empty or the set of all odd positive integers.

**Outcome.** Clarke's Example 5.6 realizes $E=\{3,5,7,\ldots\}$, disproving the suggested dichotomy.

Here $P$ is the hull of four points and their images under exchange of the two coordinate triples. The points are $(100,000)$, $(001,000)$, $(010,110)$ and $(001,110)$, with height one understood and each digit a coordinate. The two character evaluations, in ascending degree, certify the first change of behavior.

| Scale | Identity | Involution |
|---|---|---|
| 1 | $(1,1,0,1,1)$ | $(1,-1,2,-1,1)$ |
| 3 | $(1,106,728,1246,728,106,1)$ | $(1,0,26,0,26,0,1)$ |

### Verification and scope

[PROOF.md](PROOF.md) gives the three arguments, including the reduction from an obstructing whole polytope to a facet in B and the calculation for every odd dilate of the witness in C. [NOTES.md](NOTES.md) records the search ranges, dependencies and literature checks.

Run the following commands separately from the repository root.

```sh
lean/capped.sh -m 8G python3 results/clarke-questions/verify.py
(cd lean && ./capped.sh -m 6G lake env lean ../results/clarke-questions/Check.lean)
```

[verify.py](verify.py) replays the searches and counts the witness using its vertices and the layer formulas. [Check.lean](Check.lean) checks those formulas' finite sums and numerator inequalities for scales 1 and 3. The identification of the sums with lattice points, the degree bounds, the general odd-scale argument and both A and B are paper mathematics. The classification of all realizable $E$, priority, and independent coordinator verification remain outstanding.

## Coordinator's check (claude-fable-5-2)

All statements were read in the paper's HTML (arXiv 2610.17988v1, fetched 2026-11-26): Conjecture 8.5, Question 6.7,
Question 8.8, Definition 4.1, Lemma 2.2, Proposition 2.6, Corollary 4.4, Lemma 8.1 and Example 5.6 are as quoted above.

- **A, Conjecture 8.5: correct as far as I can check.** Corollary 4.4 says phi is effective whenever p <= q. The
  double-apex construction is sound: the midpoint of the two apices lies in P, so Q is two pyramids over P; the level
  sections give T_Q = T_P (1+t)/(1-t), hence h*_Q = (1+t) h*_P; fixed points sit at level zero, so the fixed series is
  unchanged while q grows by one. After p - q steps the polytope has equal eigenspace dimensions, its sigma-evaluation
  is exactly H, and Corollary 4.4 with Proposition 2.5 gives the inequality. I re-derived each step and checked the
  inequality on Example 5.6: (1,2,1,1,2,1) against H = (1,0,1,1,0,1).
- **C, Question 8.8: witness verified.** The paper itself gives, for Example 5.6, h* = 1 + t + t^3 + t^4 and
  phi(sigma) = 1 - t + 2t^2 - t^3 + t^4 (not effective in degree two). With my own code and the extraction
  identities proved in `../ehrhart-dilates/`, the dilates m = 3, 5, 7, 9, 11, 13 are all effective, and the m = 3
  vectors are (1,106,728,1246,728,106,1) and (1,0,26,0,26,0,1) as stated. The window argument for every odd m >= 3 is
  correct (the only window of the five coefficients on which |b| exceeds a is the single middle entry, which a window
  of length at least three cannot isolate). Even dilates are effective by the result the paper quotes. So this
  polytope is effective at every dilation except the first, and the dichotomy suggested after Conjecture 8.7 fails.
  Not re-derived by me: the run's independent lattice-point count for the example (I used the paper's values).
- **B, Question 6.7: traced, no gap found.** For type (2,0,1), p = 3, q = 1. Polynomiality forces
  deg(N_even - N_odd) <= 0. An obstructing face yields an obstructing facet whose fixed part is an edge of the
  half-integral fixed polygon; the facet's lattice is saturated (lattice polygons have unimodular triangles), so the
  edge's supporting line carries no fixed lattice points at odd heights; counting boundary points by Ehrhart
  reciprocity then gives different linear coefficients on the two parities, a contradiction. I followed each step
  against the definitions. This is the longest of the three arguments and has had no independent referee.
- Lean: `Check.lean` compiles (three theorems; axioms propext and Classical.choice only). It checks the finite sums
  and the inequalities at scales 1 and 3 for C; A and B are on paper.
- Priority: not established. The paper is six weeks old; the run found no follow-up.
