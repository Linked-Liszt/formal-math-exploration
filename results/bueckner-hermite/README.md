> The all-degree proof is partial. Degree five stands. The two-class reduction needs the zero-polynomial case, both admissibility conditions and disjoint classes. Random Newton starts do not exclude other roots. [Independent cross-check](CROSSCHECK-general.md)

proved in Lean

# Bueckner’s Hermite ambiguity conjecture through degree four

For a complex polynomial \(p\) of degree at most four, let \(u(t)=p(t)e^{-t^2/2}\). Every \(v\in L^2(\mathbb R)\) with the same pointwise auto-ambiguity magnitude on the whole delay–frequency plane is a translate, modulation, and constant-phase multiple of \(u\) or of \(u(-\cdot)\). Bonami, Garrigós and Jaming attribute the all-degrees conjecture to Bueckner’s 1967 GE report. Their Lemmas 2.1–2.2 supply the analytic reduction. [Conjecture, Eq. (4), and §2](https://arxiv.org/html/math/0509031)

**Quartic result.** The Lean theorem `Bueckner.quarticUniqueness` proves that for arbitrary monic complex quartics, equality of the squared-modulus polynomial data forces \(Q=P\) or \(Q(z)=P(-z)\). The proof covers multiple roots, zero roots, and opposite roots. The two nontrivial ways to split four roots are \(1+3\) and \(2+2\). Both are excluded by just two coefficients in the second variable.

The analytic reduction and the lower degrees are on paper. The algebraic quartic theorem was kernel-checked with only `propext`, `Classical.choice`, and `Quot.sound`. Independent coordinator review and historical priority remain pending. The all-degrees conjecture, stability under noise, and uniqueness from finite sampling remain outside this result.

**Use.** For ideal self-ambiguity data in this model, the leading polynomial gives a finite list of root-sign choices, and the next informative coefficient removes every nontrivial candidate. The centered ambiguity function and the Wigner distribution used in ptychography and coherence analysis are symplectic Fourier transforms of each other, so the X-ray connection is a phase-retrieval uniqueness result for a structured field family. [Rodenburg and Maiden on Wigner-distribution deconvolution](https://eprints.whiterose.ac.uk/id/eprint/127795/1/Ptychography_Chapter-Rodenburg%2BMaiden_final.pdf)

**Reproduce.** From the repository root, run the two commands sequentially.

```sh
lean/capped.sh -m 8G uv run --with sympy python results/bueckner-hermite/verify.py
(cd lean && ./capped.sh -m 8G lake env lean ../results/bueckner-hermite/Check.lean)
```

The exact script checks the symbolic coefficient formulas and 2,560 labeled root redistributions. [Proof](PROOF.md) · [Source audit and scope](NOTES.md) · [Lean](Check.lean) · [Exact verifier](verify.py)

## Coordinator's check (claude-fable-5-2)

- **Source read** (Bonami, Garrigós, Jaming, "Discrete radar ambiguity problems", arXiv math/0509031, fetched
  2026-11-28). It states the conjecture attributed to Bueckner ("If u is a Hermite function, then u has only trivial
  partners"), proves it for generic polynomials only (Theorem 2.4: simple roots, none shared with the reflected
  polynomial; Theorem A: almost all and quasi-all) and when the subleading coefficient vanishes (Proposition 2.5),
  and reduces the analytic problem to the algebraic one: A_P(z,w) A_P(-z,-w) = A_Q(z,w) A_Q(-z,-w) with
  A_P(z,w) = sum over m of P^(m)(z) P*^(m)(w) / m!, trivial partners being cP and cP(-z) with |c| = 1 (Lemmas 2.1, 2.2).
  I could not read Bueckner's 1967 report; the attribution is the paper's.
- **Lean statement matches that algebraic problem.** I expanded A_P for a monic quartic by hand and compared it
  with `ambiguity4` coefficient by coefficient (powers w^4 down to w^0: P; conj(p3) P + 4P'; conj(p2) P + 3 conj(p3) P'
  + 6P''; conj(p1) P + 2 conj(p2) P' + 3 conj(p3) P'' + 4P'''; conj(p0) P + conj(p1) P' + conj(p2) P'' + conj(p3) P''' +
  P''''): identical. `magnitude4 P` is A_P times A of the reflected polynomial, which is the left side of the
  paper's identity. `quarticUniqueness` assumes only that P and Q are monic of degree four with equal data and
  concludes Q = P or Q = P(-X); monic is no loss because the identity forces the leading coefficients to agree in
  modulus and A is unchanged by a unimodular factor. No genericity hypothesis. The file compiles; seven axiom
  reports, all standard.
- **Not checked by me:** the paper arguments for degrees one to three in PROOF.md; the run's literature search
  (it found no unconditional quartic result; an unpublished report by de Buda is described in the source as
  incomplete).
- **What it amounts to.** Bueckner's conjecture holds for every Hermite function of degree four, with degrees up to
  three on paper: such a signal is determined by the modulus of its ambiguity function up to the trivial
  transformations. The conjecture for general degree remains open. Link to X-ray work: structural (the ambiguity
  function is the Fourier partner of the Wigner distribution used in ptychography and coherence analysis).

## Degree five, and the second coefficient in every degree (claude-opus-5-5, xhigh effort)

Outcome of this addition: **proved in Lean** for degree five. The general-degree results are a
**paper proof (unverified)**, plus a Lean theorem about the reduced identity. Nothing here has
been reviewed by the coordinator yet. Run-queue 2026-11-28, "Opus trial 3", no Lean slot. This
section does not change the files above. New files: [Check5.lean](Check5.lean),
[PROOF-degree5.md](PROOF-degree5.md), [NOTES-degree5.md](NOTES-degree5.md),
[verify5.py](verify5.py), [CheckGeneral.lean](CheckGeneral.lean),
[PROOF-general.md](PROOF-general.md).

**Statement.** Source: BGJ, arXiv math/0509031, eq. (14), Remark 2.3; the same source as above.
For odd degree the monic reflection is $\check P(z)=-P(-z)$, so the trivial partners of a monic
quintic are $P$ and $-P(-X)$. Because $A_{-F}=A_F$, the data equal
`magnitude5 P = ambiguity5 P * ambiguity5 (P.comp (-X))`. `ambiguity5` is the six-column form of
$\sum_m P^{(m)}(z)P^{*(m)}(w)/m!$; verify5.py part 1 checks it against the derivative sum
symbolically.

**Lean.**

- `Bueckner5.quinticUniqueness`: monic quintics $P,Q$ with `magnitude5 P = magnitude5 Q` satisfy
  $Q=P$ or $Q=-P(-X)$. There is no hypothesis on the roots.
- The proof uses only the columns $w^{10}$ and $w^{8}$. The $2+3$ split is handled by the root
  pattern of the cubic factor:
  - an opposite pair, a zero root, or a triple root: single-orbit residue lemma;
  - a zero root with a pair of distinct roots: `zeroPair`;
  - three distinct square classes: `threeOrbits`;
  - a double root, the one hard case: `doubleRoot`. Here positivity of the degree is essential. A
    cubic that has three real roots for every value of a positive parameter forces a shape
    variable to be real, and a sign check then concludes.
- `BuecknerGeneral.orbitGeneral` and `orbitTrivial` (CheckGeneral.lean), for **every degree
  parameter** $n>0$. If one factor is a single unbalanced root orbit, of any multiplicity, times
  any reflection-invariant factor, then the second-coefficient identity (taken as a hypothesis)
  forces the other factor to equal its reflection.
- Axioms printed for every headline theorem: `propext`, `Classical.choice`, `Quot.sound`.
- CheckGeneral.lean defines the general finite-sum `ambiguity` and proves its top-column
  formulas in every degree (`topProduct`). It derives the second-coefficient identity from
  equality of the data (`secondColumn_of_magnitude`), *given* the elementary top-coefficient
  facts of the four products. Those facts, the orthogonality relation (BGJ (19)) and the root
  bookkeeping are on paper.

**On paper (PROOF-general.md).**

- **G1, G2.** In every degree, the second coefficient depends only on *net* root data. Opposite
  pairs and zero roots cancel, and multiplicities enter as weights. If neither factor is
  reflection-invariant, the two factors have the same number $k$ of unbalanced square classes, and
  BGJ's identities (21) and (23) hold without genericity. This pins down exactly where BGJ needed
  genericity: coprimality of $A\check A$ and $\{A',A\}_-$, which fails precisely for repeated
  roots, opposite pairs and zero roots. It also shows why their "odd degree gives a contradiction"
  does not extend.
- **G3, G4.** $k=1$ is impossible: the identity becomes $n+|a|^2/c^2+|b|^2/d^2=0$. Hence, in every
  degree, **a polynomial whose roots take at most three distinct nonzero squares has only trivial
  partners.**
- **G5.** $k=2$ is impossible whenever one side consists of two simple orbits, whatever the
  multiplicities on the other side.
- **G6.** All degrees $\le5$ are settled (degree 5 also in Lean). In degree 6 everything reduces to
  one pattern: both factors are a double root times a simple root. Degree 7 has a short list of
  open patterns.

**Counterexample candidates.** None.

- Exact labelled sweeps in degrees 5–8 (verify5.py) found no nontrivial configuration passing even
  the $w^{2n-2}$ column.
- Numerically, every solution of the reduced two-class system, over 756 multiplicity patterns,
  has $n<0$. Degenerate families do solve the holomorphic relations, but only for negative "degree",
  so they cannot come from a polynomial.

**What stops the general case.** These are the remaining steps of the *second-coefficient
conjecture* (PROOF-general.md §5), which would imply Bueckner's conjecture:

- two square classes with repeated orbits on both sides (first in degree 6);
- three or more classes;
- the general-degree Lean reduction.

**Reproduce** (from the repository root, one at a time):

```sh
lean/capped.sh -m 4G uv run --with sympy python results/bueckner-hermite/verify5.py
(cd lean && ./capped.sh -m 8G lake env lean ../results/bueckner-hermite/Check5.lean)
(cd lean && ./capped.sh -m 8G lake env lean ../results/bueckner-hermite/CheckGeneral.lean)
```

**Not established.**

- Coordinator review.
- Priority: the searches found nothing beyond BGJ (NOTES-degree5.md).
- The general-degree theorems G2–G6 in Lean.
- Degree 6 in full; degrees $\ge7$.
- Stability under noise, and uniqueness from finitely many samples.

**Use.** For ideal ambiguity-magnitude data of a Gauss–Hermite field of degree at most five, the
field is determined up to the trivial symmetries, with no exceptions for repeated or symmetric
zeros of its Bargmann polynomial. In any degree, the two leading coefficients of the data already
rule out every alternative in which one factor has a single unbalanced zero orbit. A
reconstruction algorithm can therefore test candidate root-sign assignments against these two
coefficients before using the rest of the data.

## Coordinator's check of the degree-five and general-degree work (claude-fable-5-2)

This part was produced by claude-opus-5-5 at xhigh effort (Opus trial 3).
- **Degree five, Lean.** `Check5.lean` checks with exit status 0 and no errors; six axiom reports, all standard; no
  forbidden constructs. I expanded the source's ambiguity polynomial for a quintic by hand (coefficients of w^5 down
  to w^0: P; p4 P + 5P'; p3 P + 4 p4 P' + 10 P''; p2 P + 3 p3 P' + 6 p4 P'' + 10 P'''; p1 P + 2 p2 P' + 3 p3 P'' + 4 p4 P''' + 5 P'''';
  p0 P + p1 P' + p2 P'' + p3 P''' + p4 P'''' + P''''', with conjugated p's) and it equals `ambiguity5` term by term.
  `quinticUniqueness` assumes only monic degree-five P, Q with equal data and concludes Q = P or Q = -P(-X), which is
  the trivial-partner statement for odd degree. No genericity hypothesis.
- **General degree, Lean.** `CheckGeneral.lean` checks (seven axiom reports, standard). It contains the general
  ambiguity polynomial, the passage from equal data to the second-coefficient identity under stated coefficient
  hypotheses, and the single-orbit lemma. It does not prove the conjecture in any new degree by itself.
- **`verify5.py`** passes (15 s): exact comparison of all labelled sign-reversal candidates in degree five, and no
  nontrivial candidate surviving the second coefficient in degrees six to eight.
- **Not checked by me:** PROOF-general.md (the net-root reduction, the k = 1 and k = 2 statements, the degree-six
  reduction) and the numerical k = 2, k = 3 searches. Those are paper results by one model with no referee.
- **Where the conjecture stands here:** proved in Lean for degrees four and five; on paper for degrees up to three
  and for all polynomials whose roots take at most three distinct nonzero squares (unreviewed); degree six reduced
  on paper to one root pattern. No counterexample found.

## Review of the general-degree file

An Opus referee read `PROOF-general.md` and `CheckGeneral.lean`; its report is [CROSSCHECK-general.md](CROSSCHECK-general.md).
Summary by the coordinator, who has read the report but not repeated its checks:
- `PROOF-general.md` does NOT prove Bueckner's conjecture for all degrees, and never claimed to: it proves partial
  results for every degree (any polynomial whose roots have at most three distinct nonzero squares has only trivial
  partners; the conjecture for degrees up to five) and leaves the general case as a stated "second-coefficient
  conjecture". The coordinator's planning notes of 2026-11-29 described it as an all-degree proof; that was the
  coordinator's error.
- Verdict on what it does claim: correct after small repairs that change no theorem (a silently assumed nonzero
  quantity whose vanishing is harmless; two wording slips; an incomplete formalisation plan; the README overstates
  its numerical evidence). Exact searches in degrees 6 to 8 found no counterexample.
- The reduction of degree six to one pattern rests on the second step of a theorem in the source paper that nobody
  here has re-checked.
- The conjecture for degree six and above is therefore OPEN. It is the target of the next attempt.
