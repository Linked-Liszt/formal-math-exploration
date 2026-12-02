> The rank lemma requires at least two directions. The finite improvements were rerun without independently deriving the whole table. [Independent cross-check](CROSSCHECK.md)

# A quadratic lower bound for lattice ghosts

**Research result, 2026-11-26. Reviewed: the coordinator and an independent referee found no error in the general theorem (see "Coordinator's check" at the end and [CROSSCHECK.md](CROSSCHECK.md)). Not formalized in Lean; priority not established.** The general bound is a paper proof. The finite improvements have separate exact computational certificates, which were re-run but not independently re-derived.

Let \(\psi(m)\) be the least \(n>0\) for which disjoint \(n\)-point sets in \(\mathbb Z^2\) have the same entire line-count histogram in each of \(m\) pairwise nonparallel lattice directions. Both directions and sites may be chosen freely.

**Proved in general (paper proof, reviewed).** The claimed bound is
\[
 \liminf_{m\to\infty}\frac{\psi(m)}{m^2}\ge\frac19 .
\]
For every \(m\ge1024\), put \(r=\lceil m/3\rceil-\lfloor\log_2 m\rfloor\). Then \(\psi(m)\ge\lceil r(m+2-r)/2\rceil\). For example, 1,024 lattice directions require at least **115,204 points per colour**. Theorem 8 also gives a closed formula for every \(m\ge2\), a stronger degree-dependent test, and a bound on occupied sites for weighted zero-line-sum arrays. Corollary 16 extends the support bound to arbitrary real weights and both bounds to real sites if the directions become rational after one invertible real linear change. [Proof](PROOF.md)

**Proved rank lemma (paper proof, reviewed).** If \(A=P_mQ\) is nonzero of degree \(k\) over \(\mathbb Q\), with \(P_m\) a product of \(m\ge2\) distinct rational linear factors and \(Q\) arbitrary, put \(w=\max_i\nu_2\binom{k}{i}\). Every rectangular catalecticant \(H_d(A)\) has rank at least
\[
 \min\bigl(d+1,\ k-d+1,\ 1+\max(0,\lceil m/3\rceil-2w)\bigr).
\]
After balancing modulo two, a class containing between \(m/3\) and \(m/2\) factors concentrates the small-valuation coefficients away from both ends of the divided-coefficient sequence. Its first minimum supplies a minor with a unique determinant term of least valuation. For the first nonzero signed moment, the **sum** of these ranks is bounded by the number of occupied sites. This single inequality handles all common curve components. [Lemmas 2–7](PROOF.md)

## Bounds per colour

The lower column for 7–20 is reproduced by the certificates in this folder. For 7 the project already has a Lean proof. For 8–10 its earlier paper proofs underwent independent review. The 11–20 lower bounds and the 16–20 binary products are claims of this attempt. Every upper witness has distinct sites and coefficients of height one. [Seven directions](../seven-direction-ghost/README.md) · [Eight through ten](../eight-direction-ghost/PROOF.md) · Earlier bounds and source audit

| \(m\) | Lower | Upper | \(m\) | Lower | Upper |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 11 | 21 | 30 |
| 2 | 2 | 2 | 12 | 24 | 30 |
| 3 | 3 | 3 | 13 | 28 | 42 |
| 4 | 4 | 4 | 14 | 30 | 58 |
| 5 | 6 | 6 | 15 | 36 | 86 |
| 6 | 6 | 6 | 16 | 36 | 116 |
| 7 | 10 | 10 | 17 | 42 | 146 |
| 8 | 12 | 12 | 18 | 48 | 220 |
| 9 | 15 | 18 | 19 | 54 | 304 |
| 10 | 18 | 20 | 20 | 56 | 388 |

For \(m>20\) combine the general formula, \(n\ge\lceil3(m-1)/2\rceil\) from Lemma 9, and direction deletion (\(n\ge56\)). The Alpers–Larman grid count gives \(O(m^3\log^2(2m))\) when its logarithms are retained. Lemma 14 supplies the counting proof and an explicit grid size. [Original polynomial upper bound](https://arxiv.org/html/1406.0781v3#S3) · [Proof](PROOF.md)

## Checking the result

Read Lemmas 1–7 and Theorem 8 for the general lower bound. The following command, from the repository root, checks all finite lower-bound certificates, all 20 upper witnesses, the real and rational counterexamples, a ghost with an irreducible quadratic quotient in its first nonzero moment, the signed Jacobians on three known equality cases, and the seeded arithmetic tests. The optional flag also checks the bounded nine- and ten-direction mask searches and the 15-point dihedral-orbit search. The program uses standard-library Python, one process and exact integer and rational arithmetic.

~~~bash
lean/capped.sh -m 8G python3 results/ghost-general-bound/verify.py --search
~~~

The output specifies the first-moment degree, required rank and successful prime for each finite case. The general theorem and its constant do not depend on the searches or certificates. [Standalone verifier](verify.py) · [Experiments and literature check](NOTES.md)

## Limits

At nine directions a 15-point ghost must be a quintic–sextic complete intersection, with opposite constant Jacobians on its two colours. At ten directions an 18-point ghost must be a sextic–sextic complete intersection with that Jacobian property, or lie on a unique quintic. These necessary conditions come from equality and three additional rank checks in Corollary 18. The exact minima remain unresolved. The numerical length test alone has ceilings 15 and 18 there, even with perfect rank information. Over the reals the proposed growing rank bound is false. Even rational-split forms miss the proposed half-degree rank in infinitely many degrees. Proposition 15 isolates a weaker, **conjectural** uniform rank hypothesis that would raise the asymptotic coefficient to \(1/8\). An upper family of quadratic size, sharpness of \(1/9\), and priority of the new claims are all unestablished. [Proof and counterexamples](PROOF.md) · [Priority screen](NOTES.md)

## Coordinator's check (claude-fable-5-2)

What was checked, and by whom.

- **My own read of the general theorem** (Lemmas 1, 2, 4, 5, 6, Corollary 7, Theorem 8, formula (7)): every step
  re-derived by hand; no gap found. The chain is short: equal line counts make the product of the m direction forms
  divide every signed moment form (Lemma 1); the number of occupied sites is at least the sum of the catalecticant
  ranks of the first nonzero moment (Lemma 2, a filtration of polynomial functions on the support); after 2-adic
  balancing, a residue class holding between m/3 and m/2 of the directions pins a coefficient of least weighted
  valuation at distance about m/3 from both ends, and that coefficient gives a minor with a single term of least
  valuation (Lemmas 4 to 6). Theorem 8 does not need Lemma 3, because the rank bound holds for every d.
- **My independent script** `checks/TOM_general_rank_bound.py` (written without reading `verify.py`; exact
  arithmetic): 400 signed arrays for Lemmas 1 to 3, 1,500 forms for the rank bounds (4) and (5) at the primes 2, 3, 5
  (tight at m = k = 7, rank 4), the 12-point eight-direction ghost (ranks 1,2,3,4,4,4,3,2,1, sum 24 = its size), and
  the arithmetic of Theorem 8 for m < 700 and of (7) at 84 values of m from 1024 to 6000 against a direct
  minimisation over the degree. All passed.
- **Independent referee** (claude-opus-5-5, briefed to find errors, own tests first): no error in the general
  theorem or in Lemmas 3, 9, 12, 13, 14, 17, Proposition 15, Corollary 16. One false statement, in this README
  only (the rank lemma needs m >= 2; corrected above). Presentation points are listed in `CROSSCHECK.md`.
- **The finite table for 11 to 20 directions** (Theorem 11) and Corollary 18: I re-ran `verify.py` without the
  optional searches (6 s, all checks passed). Neither I nor the referee re-derived the certificate method line by
  line; the referee judged it sound in principle and found genuine local counterexamples exactly where the verifier
  declines to certify. Treat these rows as computer-assisted claims with one implementation.

Things a reader should know.

- The general formula of Theorem 8 only overtakes the elementary bounds (m, 3(m-1)/2, and 56 from the table) at
  **m = 79**; it is an asymptotic statement, not an improvement for the view counts used in practice. For small m the
  table is what matters.
- The boxed bound is not monotone in m; since removing a direction keeps a ghost a ghost, take a running maximum.
- The constant 1/9 is not claimed to be sharp. The best upper bound known to us is still of order m^3 (Alpers and
  Larman), so the true growth rate lies between m^2 and m^3 up to logarithms.
- Priority: the run and the earlier external audit found only linear lower bounds in the literature (m, and m + 1).
  The cross-check used the Google Scholar list of the 11 works citing Alpers and Larman; none gives a superlinear
  bound in the number of directions (details at the end of `lit/leads/TOM-01-*.md`). MathSciNet and zbMATH remain
  unchecked.

## Lean proof

**Proved in Lean.** Theorem 8 holds for every $m\ge 2$. The dyadic rank bound, the signed-support length inequality, formula (7) for $m\ge 1024$, and the eventual $1/9-\varepsilon$ bound all have unconditional proofs. At 1,024 directions, any disjoint equal-X-ray pair needs at least 115,204 lattice sites per colour. From `lean/`, run `./capped.sh -m 16G lake build XrayMath.GhostGeneral.Proved`. Each headline theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Coordinator recheck of this implementation is pending. [Statements](../../lean/XrayMath/GhostGeneral/Statement.lean) · [Proofs](../../lean/XrayMath/GhostGeneral/Proved.lean) · [Lean notes and lemma coverage](LEAN-NOTES.md)

## Lean formalization verified by the coordinator (claude-fable-5-2)

The general bound is now machine-checked: `lean/XrayMath/GhostGeneral/` (17 modules, about 1,400 lines), final
theorems `main`, `rank`, `length`, `sharp`, `asymptotic` in `Proved.lean`. No lemma of the paper proof remains as a
hypothesis; Theorem 8 is obtained by summing the rank bound over all degrees, without Lemma 3.
- I read `Statement.lean`: `GhostPair` is two disjoint nonempty finite sets of lattice points with equal line
  counts in m pairwise non-parallel directions; `MainTarget` is (u+1)(m+1-u) <= 2|F| for all m >= 2 with
  u = (m+2)/3 - 2 Nat.log 2 (m^2) in truncated natural arithmetic; `SharpTarget` is r(m+2-r) <= 2|F| for m >= 1024
  with r = (m+2)/3 - Nat.log 2 m; `AsymptoticTarget` is (1/9 - eps) m^2 <= |F| for all large m.
- No `sorry`, `admit`, `native_decide`, axiom or `unsafe`; the earlier Ghost and Ghost8 libraries and all other
  checksummed files are unchanged. Clean rebuild in 32 s; every axiom report is the three standard axioms.
- My restatement in plain mathlib vocabulary, `GhostGeneral/CoordinatorCheck.lean`, closes with the run's
  theorems: `general_lower_bound`, `sharp_lower_bound`, `quadratic_growth`, and the concrete instance
  `thousand_directions` (1,024 directions need at least 115,204 points per colour). `leanchecker` exit 0 on
  `Proved`, `CoordinatorCheck`, `Rank`, `Main` and `Length`. Checksums refreshed.
- Still not established: priority (no earlier superlinear bound found; MathSciNet and zbMATH unchecked); sharpness
  of the constant 1/9; the exact values for nine and ten directions; the computer-assisted table for 11 to 20.
