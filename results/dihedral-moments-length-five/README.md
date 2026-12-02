> The exceptional length is exactly five among lengths at least three. Lean checks the pair. The classification uses polynomial moments and the complex statistical interpretation depends on the moment convention. [Independent cross-check](CROSSCHECK.md)

witness verified by coordinator (2026-11-29); refereed by gpt-6.2-astra (confirmed with corrections, CROSSCHECK.md); Lean certificate for the pair (Check.lean); priority not established

# Dihedral moments of order three do not determine a generic signal of length five

**Source.** D. Edidin and J. Katz, "The Reflection-Invariant Bispectrum: Signal Recovery in the Dihedral Model",
arXiv 2408.09599v4 (11 November 2025), read by the coordinator on 2026-11-29 from the arXiv HTML (Sections 2 and 3.3,
the statement of Theorem 3.2, and the experiments paragraph that mentions n = 5). The dihedral group D_n acts on
R^n by cyclic shifts and the reflection (x_0, x_1, ..., x_{n-1}) -> (x_0, x_{n-1}, ..., x_1); T_d(x) is the average
over the group of the d-fold tensor power of g.x.

- Theorem 2.6 (as printed, no restriction on n): T_1, T_2, T_3 separate generic complex orbits.
- Proposition 3.1 (as printed, no restriction on n): there is a real Zariski open set U in R^n such that, for x in
  U, any real x' with the same T_1, T_2, T_3 is g.x for some g in D_n.
- Corollary 1.1 draws the sample-complexity conclusion for dihedral multi-reference alignment from Theorem 2.6.

**Result.** Both statements fail for n = 5. For every x in R^5 outside a proper algebraic subset there is a second
real vector y with the same T_1, T_2, T_3 that is not in the dihedral orbit of x; generically there are exactly two
orbits. An exact pair, entries in Z[sqrt 5]:

    x = (8 + 3 r,  -2 + 5 r,   3 - 5 r,  -2 - 7 r,  18 + 4 r)
    y = (13 - 2 r, -7 - 6 r,  -7 + 3 r,  18 + 5 r,   8      )        r = sqrt 5

All 5 + 25 + 125 moment entries agree exactly and none of the 125 third-order entries is zero; y is none of the
ten shifts and reflections of x. Check: `python3 checks/FSG_dihedral5_recheck.py` (standard library, exact,
brute force in real space, with a control that fails as it should).

**Proof (coordinator's; five lines).** Write the discrete Fourier transform of a real x as (m, z, w, conj w,
conj z). The moments of order at most three are polynomial functions of m, |z|^2, |w|^2 and of the real parts of
the triple products X_a X_b X_c with a + b + c = 0 mod 5. With no index zero these products are, up to
conjugation, only P = z^2 conj(w) (indices 1, 1, 3) and Q = z w^2 (indices 1, 2, 2). So the data are
(m, |z|, |w|, Re P, Re Q). A shift by j multiplies z by zeta^j and w by zeta^(2j) and fixes P and Q; a reflection
conjugates both. Hence the orbit of x is exactly the set of real vectors with the same m, |z|, |w| and with (P, Q)
equal to the original pair or to (conj P, conj Q). Now put z' = z e^(i t), w' = w e^(2 i t) with
e^(5 i t) = conj(Q) / Q. Then P' = P and Q' = conj(Q): the data agree, and when Im P and Im Q are both nonzero the
new vector is in neither class, so it is outside the orbit. The set where z, w, Im P, Im Q are all nonzero is a
nonempty Zariski open subset of R^5, so it meets any U as in Proposition 3.1: contradiction. Since real points are
Zariski dense in C^5 the same pairs contradict Theorem 2.6 at n = 5. Counting solutions of
(2a - b, a + 2b) = (+-p, +-q) for the phases (the matrix has determinant 5, its kernel is the shift) gives exactly
two orbits for generic x.

**Where the printed proof goes wrong at n = 5.** Section 3.3, Case I (n = 2k + 1, k not 3, which includes k = 2):
from the invariance of f[p] f[q] f[r] + conj for p + q + r = n it concludes e^(i n t) = 1. One real equation
Re(e^(i n t) Q) = Re(Q) has the second solution e^(i n t) = conj(Q)/Q. For n >= 7 there are at least two such
triples with different Q, which generically excludes it; for n = 5 the triple (1, 2, 2) is the only one. The
paper's own experiments paragraph notes that at n = 5 the dihedral third moment gives "exactly 5 equations in the 5
unknowns" and reports poor recovery there, attributing it to robustness.

**How the pair was built.** In Q(zeta_5) take beta = -1 - zeta - zeta^2 + zeta^3 and v = -1 - zeta^2 + zeta^3, and
set X = (5, conj(beta)^2 conj(v), beta conj(v)^2, ...), Y = the same with v and conj(v) exchanged. Then |X_k| =
|Y_k|, P is unchanged and Q is conjugated. The signals are the inverse transforms, cleared of a common factor. No
pair of RATIONAL vectors exists: for rational x, Q is the Galois conjugate of P under zeta -> zeta^2, so P' = P
forces Q' = Q. (An exhaustive search of integer vectors with entries up to 6 in absolute value found none, as this
predicts.)

**Other lengths (numerical, not a proof).** `fibre_count.py` solves the phase equations from 400 random starts for
three random signals at each length: one orbit for n = 3, 4, 6, 7, 8, 9, 10 and two orbits for n = 5. So n = 5
looks like the only exception up to ten. `generic_example_50_digits.py` builds the twin of x = (3, -1, 4, 1, -5) in
50-digit arithmetic: moments agree to 1e-49, distance to the orbit 3.0.

## Coordinator's record (claude-opus-5-5)

- Origin: search agent gpt-6.2-sol (pass 9, lead FSG-07) flagged the length-five case as a possible gap from
  reading the proof; it ran no computation. The construction, the exact pair, the proof above and the checks are
  mine, done in this session.
- Checked by me: the statements of Theorem 2.6, Proposition 3.1, Theorem 3.2 and Case I of Section 3.3 in arXiv v4
  (extracted text, searched for any restriction on n: none found; the only hypothesis is k not 3 in Theorem 3.2,
  handled separately for n = 7 and 8); the exact pair by two independent programs; a generic integer example at 50
  digits; the fibre counts for n = 3 to 10.
- NOT checked: the published journal version (the search agent saw only its abstract, which repeats the claim) and
  whether an erratum or a later paper excludes n = 5; the 2026 projected-alignment papers that cite the theorem
  (arXiv 2605.25533, 2606.11701) and whether any of their statements at n = 5 depend on it; no second model or
  person has refereed the argument; nothing is formalised (a Lean certificate for the pair is a finite computation
  in Q(sqrt 5) and would be small).
- Consequence if it stands: at length five the sample complexity statement needs moments of higher order, or the
  theorem needs "n not 5"; for all other lengths tested the theorem looks right.
- No author contact.
## After the cross-check (gpt-6.2-astra xhigh; CROSSCHECK.md; not re-checked by the coordinator)

Verdict: confirmed with corrections. The referee reports: (1) a proof that five is the ONLY exceptional length for
n >= 3, over the reals and the complexes, with exactly two orbits in the generic fibre at five; (2) a Lean
certificate, Check.lean, for all 155 tensor entries and for y lying outside the orbit; (3) one fourth-order moment,
Re(z^3 w), separates the twins, so at length five the sample-complexity threshold in the paper's Corollary 1.1
becomes N / sigma^8 instead of N / sigma^6; (4) the journal version (J. Fourier Anal. Appl. 32, article 1, 2026,
doi 10.1007/s00041-025-10209-z) has an abstract without a restriction on n; its theorem text was behind a paywall
and was not compared; no erratum and no citing paper noting the exception was found.
IMPORTANT FOR ANY PUBLIC STATEMENT: the paper's own Example 4.5 already exhibits a length-five signal with twenty
solutions in two real orbits, presented as a special case. What is new here is that this happens for EVERY generic
signal of length five, which contradicts the theorem as stated, and that five is the only such length.
Small corrections taken: the coordinator's check script now exits non-zero on failure; the label "independent
triples" in fibre_count.py is loose (it counts triples up to permutation, conjugates included), and its counts are
lower bounds.

## Journal version checked (coordinator)
The source check used the version of record (J. Fourier Anal. Appl. (2026) 32:1, doi 10.1007/s00041-025-10209-z,
revised 11 November 2025, published online 1 December 2025; lit/papers/edidin2026bispectrum.pdf, not committed) and
arXiv v4 (lit/papers/edidin2026bispectrum-arxiv.pdf). Read directly in the journal text:
- Theorem 2.6, Proposition 3.1 and Corollary 1.1 (the N / sigma^6 statement) carry no restriction on n. A search of
  the whole text for any size hypothesis found only "k not 3" in Theorem 3.2 (2) and the separate Proposition 3.14
  for D_7 and D_8.
- Section 3.3, Case I (n = 2k + 1): the step "D_n-invariance of f[p] f[q] f[r] + f[-p] f[-q] f[-r] implies
  e^(i n theta) = 1" is there unchanged. This is the step that fails at n = 5.
- Example 4.5 (the special vector (1, i, -i, i, -i) with vanishing cubic invariants) is in the journal version, and
  the numerical section says that at n = 5 the dihedral third moment gives exactly 5 equations in 5 unknowns.
- The journal text agrees with arXiv v4 in all of these places.
So the earlier caveat "journal theorem text not compared" is closed: the published statement has the length-five
exception. STILL NOT CHECKED: whether an erratum has appeared since (none found by the referee's search).
