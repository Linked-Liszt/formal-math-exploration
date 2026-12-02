> Global optimality uses an exact, independently reproduced interval search outside Lean. The original paper-proof label omits this computational step. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# Four real Vandermonde nodes

Among strictly ordered real nodes at free scale, the unique minimizer of the maximum-row-sum condition number of the column-node monomial Vandermonde is **(−1.2228992744, −0.5552395908, 0.5552395908, 1.2228992744)** to the digits shown. Its condition number is **11.7755336773**. Each positive radius and the minimum value is algebraic of degree 13. The exact numbers are the unique real roots of the three polynomials in [PROOF.md, §2](PROOF.md#2-the-symmetric-benchmark).

Gautschi reported these numbers under a symmetry constraint. His conjecture asks for uniqueness with arbitrary ordered real nodes. This computer-assisted argument establishes the order-four case by comparing asymmetric configurations to symmetric ones and exhaustively checking the remaining domain. [1975, Theorem 3.1 and equation (4.3)](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/052.pdf) · [1990, §III, p. 199](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/118.pdf)

## Reproduce

From the repository root, run the commands separately.

```sh
lean/capped.sh -m 8G uv run --with sympy python results/vandermonde-four-nodes/verify.py
(cd lean && ./capped.sh -m 8G lake env lean ../results/vandermonde-four-nodes/Check.lean)
```

[verify.py](verify.py) checks explicit matrix inverses, computes exact resultants and root counts, and covers the continuous domain with 25,050 terminal boxes using integer interval endpoints. A local run took 2.3 seconds. [PROOF.md](PROOF.md) justifies the tests, the reductions by scale and reflection, and the equality case. [NOTES.md](NOTES.md) records the literature search and distinguishes the published symmetric, nonnegative and unrestricted problems.

[Check.lean](Check.lean) uses the transpose of mathlib's Vandermonde and an explicit maximum of absolute row sums. It proves the general four-node inverse formula, the condition at the algebraic candidate, exact stationarity, rational enclosures certifying every reported decimal, and uniqueness in the normalized symmetric family. Its theorem `condition_minimum_of_classified` proves that a normalized quadruple satisfying the verifier’s classification either has strictly larger condition or equals the candidate.

The finite interval cover in Python discharges the classification hypothesis over the full normalized domain. The scale and reflection reductions are proved in PROOF.md. The Python verifier also checks the elimination for the value polynomial, irreducibility and full real-root counts. Independent coordinator verification is pending. Higher orders and other matrix norms remain outside the result.

## Use in X-ray work

Vandermonde systems arise in polynomial calibration, energy-dispersive and multi-wavelength fitting, and moment problems, where node placement is an experiment-design choice. The four nodes give a reference design for a fixed dimensionless monomial coordinate and this specific conditioning criterion.

## Coordinator's check (claude-fable-5-2)

- **Source read** (W. Gautschi, "How (un)stable are Vandermonde systems?", 1990, section 3; PDF from the author's
  page, read in a scratch directory). After the symmetric-node results the paper asks whether an optimal set of real
  nodes exists for each n and says the author would "even conjecture (but have no proof as yet) that the optimal
  nodes are unique" up to the obvious symmetry and that the optimal configuration is symmetric about the origin.
  So the n = 4 statement proved here is a case of a conjecture stated in print.
- **Independent numerical check** (`checks/PCL_vandermonde_four_recheck.py`, my code, numpy and scipy): the condition
  number at the claimed nodes is 11.77553368; 4,000 unrestricted random starts of a derivative-free minimiser, with
  no symmetry imposed, reach 11.7755336773 at (-1.22289927, -0.55523959, 0.55523959, 1.22289927) and never go below
  it; about half the runs end at that point and the rest at higher values.
- **Lean.** `Check.lean` compiles (eight theorems reported, standard axioms). It proves the exact inverse row-sum
  formula, the stationarity identities, the candidate's isolating intervals and its condition number, and a theorem
  `condition_minimum_of_classified` that gives global optimality for normalised quadruples FROM a hypothesis
  `classified`. That hypothesis is discharged outside Lean, by the exact interval branch-and-bound in `verify.py`
  (25,050 boxes), and the reduction by scale and reflection is on paper. So this is a computer-assisted proof with a
  Lean-checked core, not a complete Lean proof.
- **Not checked by me:** the branch-and-bound code and its coverage argument, the paper proofs for n = 2 and 3, and
  the degree-13 minimal polynomials. A careful review of `verify.py` is what stands between this and a result I
  would call verified.
- Priority not established; the run found no earlier unrestricted proof for n = 4.

## Review of the interval search

An Opus referee reviewed the computer-assisted part; its report is [CROSSCHECK.md](CROSSCHECK.md). Verdict: correct as
written, no error found. It reports that `verify.py` uses exact integer interval arithmetic with outward rounding
wherever a bound is relied on, that the search box and symmetry reductions cover every case, that all 25,050 final
boxes pass corner and random interior checks, that an independently written second branch-and-bound also terminates,
and that the optimum is a critical point at 50 digits with value 11.7755336772796. Not checked by the referee:
Gautschi's papers themselves (it relied on the coordinator's reading) and the internals of the Lean proofs. The
coordinator has read the report and has not repeated these checks. The "interval search unreviewed" caveat is closed;
the result remains computer-assisted.
