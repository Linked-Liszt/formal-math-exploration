# Notes for the degree-five run and the general analysis

Attempt by **claude-opus-5-5 at xhigh effort**, 2026-11-29 (run-queue 2026-11-28, "Opus trial 3",
no Lean slot). These notes do not replace [NOTES.md](NOTES.md) from the quartic run.

## Sources and statement

- **BGJ = Bonami, Garrigós, Jaming, "Discrete radar ambiguity problems", arXiv math/0509031.**
  I read a local text copy of the arXiv HTML rendering fetched by the quartic run on 2026-11-28
  (`.scratch/bueckner-hermite/bgj.txt`). No new fetch was made.
  - §2.2, Lemma 2.2 and eq. (14): the algebraic ambiguity problem
    $A_PA_{\check P}=A_QA_{\check Q}$, with $A_P=\sum_m P^{(m)}(z)P^{*(m)}(w)/m!$.
  - Remark 2.3: reduction to monic polynomials.
  - §2.3, Theorem 2.4 (generic $P$: simple roots, none shared with $\check P$) and Proposition 2.5
    ($p_1=0$).
  - The degree count "A and B have the same degree. We conclude directly that there is a
    contradiction when n is odd" is in the proof of Theorem 2.4, under genericity.
  - Eqs. (17), (19), (20), (21), (23) are the identities generalised in
    [PROOF-general.md](PROOF-general.md).
  - The second step of their proof (eqs. (24)–(25)) factors $A_P$ as a bivariate polynomial and
    uses uniqueness of the factorisation $P=AB$, which needs simple roots.
- **Normalisation used here.** $\check P(z)=(-1)^nP(-z)$. For a monic quintic the trivial
  partners are $P$ and $-P(-X)$. Because $A_{-F}=A_F$, the Lean definition
  `magnitude5 P = ambiguity5 P * ambiguity5 (P.comp (-X))` equals $A_PA_{\check P}$ exactly.

## Novelty search

Web searches:
- "Bueckner conjecture Hermite function radar ambiguity uniqueness non-generic polynomial"
- "algebraic ambiguity problem Hermite polynomials partners repeated roots"
- "trivial partners ambiguity function Hermite functions conjecture proof 2025 OR 2026"

These returned only BGJ (arXiv and the ACHA version), the Grohs–Koppensteiner–Rathmair phase
retrieval survey (arXiv 1901.07911), and unrelated radar waveform papers. No result on degree
five, on repeated roots, or on the non-generic case was found. The searches of the quartic run
(NOTES.md, 2026-11-28) found no unconditional result beyond BGJ. A local search of the mathlib
cache and of `lit/labs/` for "Bueckner" or "radar ambiguity" was done by the quartic run and was
not repeated. English-language search engines can miss older or differently phrased work.
Priority is **not** established.

## What was tried, in order

1. **Reduction of the second coefficient to net data (all degrees).** Dividing BGJ (20) by
   $A\check AB\check B$ gives $nf g+2\bar a g+2\bar b f=0$, with
   $f=U/(A\check A)=\sum_i 2\alpha_i/(z^2-\alpha_i^2)$. Opposite pairs and zero roots of a factor
   cancel from $f$ and from $a$. This led to the moment form and to the "number of square
   classes" invariant $k$ (PROOF-general.md §1–2). It also showed why BGJ's odd-degree argument
   does not survive degeneracy: degenerate factors can have equal $k$ but different degrees.
2. **Degree five, classification.** The nontrivial net patterns in degree five are $k=1$ (any
   multiplicities) and $k=2$ with weights $(1,1;1,1)$ plus a zero root, and $(1,1;2,1)$. The first
   two fall to known arguments: the single-orbit lemma, and an algebraic contradiction $p=q$,
   $np=0$. The double-root pattern $(1,1;2,1)$ needed a new argument.
3. **Double root.** The holomorphic part of the relations has solutions, so any proof must use
   $n>0$ (see the remark in [PROOF-degree5.md](PROOF-degree5.md)). I first reduced the problem to
   one complex variable $\xi$ and two sign conditions. The obvious elimination of the top
   coefficient gave a cubic with **one** real root, which is useless. Eliminating instead at the
   point $\xi=2$, where the second numerator vanishes, gave a cubic that has **three** real roots
   for every positive value of the free parameter (sign changes at $-1$, $0$, $1/2$, $2$). That
   forces $\xi$ to be real, and the real case is a short sign check. This is the
   Hermite–Biehler-type trick that also proves the $(1,1;d_1,d_2)$ family in every degree.
4. **Lean.** The proof is organised by the root pattern of the cubic factor (not of $A$), because
   the reduced identity (3) holds for an arbitrary quadratic $A$. Five pattern lemmas and one
   dispatcher cover everything. Coefficient facts are checked by `norm_num`/`ring`. Evaluations
   at $0,\dots,4$ with Lagrange weights for the nodes $t=0,1,4,9,16$ extract the top coefficient,
   as in the quartic run. The intermediate value theorem supplies the three real roots of the
   cubic. The whole file checks in about 10 s.

## Computations (all exact unless marked numerical)

Exact (in [verify5.py](verify5.py)):
- the six-column form of `ambiguity5`;
- the second-coefficient identity for all degree-five splits, and for 36 random degenerate
  splits of degrees 6–8;
- invariance of the identity under padding by reflection-invariant factors;
- every polynomial identity used in the double-root argument and in the $(1,1;d_1,d_2)$ family;
- an exhaustive labelled search in degree 5 (full data);
- labelled sweeps in degrees 6–8 with roots from $\{0,\pm1,i,1+i,2\}$: 7,007, 16,445 and 35,750
  distinct candidates, all trivial ones equal. **No nontrivial candidate passes even the
  $w^{2n-2}$ column**, and that column was computed from the ambiguity polynomials themselves,
  without the reduction.

Numerical (floating point; scripts in `.scratch/bueckner-hermite/opus3/`, not part of the
deliverable; evidence only):
- `reduced2.py`: least squares on the reduced moment identity, scale fixed by $a=1$, $n$ free.
- `reduced3.py`: Newton's method on the two-orbit system in shape variables.

Two-orbit sweep: all 756 weight patterns with weights $\le 6$, 80 random starts each. 720
patterns have real solutions, and **every solution has $n<0$**; the other 36 patterns have none.
Three-orbit runs: the outcome is recorded in [PROOF-general.md](PROOF-general.md) §6.

## Strange partners

None found. Every exact search and every numerical solution is consistent with the
**second-coefficient conjecture** (PROOF-general.md §5): for every nontrivial net configuration,
the second coefficient forces $n\le 0$. That conjecture would imply Bueckner's conjecture. The
degenerate families that solve the holomorphic relations exist only for negative $n$, so they
cannot be realised by a polynomial of positive degree.

## Not done

- No coordinator review.
- No check of Bueckner's original report.
- No Lean link between `ambiguity5` and a general finite-sum definition. Their agreement is
  computed in verify5.py part 1, not proved.
- The general-degree results G2 and G5–G6 are on paper only. CheckGeneral.lean formalizes the
  column formulas, the reduction to the second-coefficient identity (given elementary coefficient
  facts), and the single-orbit exclusion.
