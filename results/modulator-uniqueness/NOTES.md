Starting with two-site kernels, phase-only restrictions, Fourier shift covariance and exact finite design certificates.

The square four-bin phase-only determinant vanished even for rational points of the phase torus. Opposite sites on the same grid can succeed. Testing kernels modulo a splitting prime exposed this before we tried to deduce genericity from unrestricted frames. A modular null result alone proves no exclusion. A projective split-zero fiber led to a general threshold via the irreducibility of a contiguous-row Plücker polynomial. The borderline reciprocal minors must be compared using the complement of BOTH row and column sets.

2026-11-30. Exact checks at (s,n)=(3,6),(4,8) and split-fiber specializations through s=10 agree with the general proof. At n=11 a trial using a two-level quadratic-residue biunimodular kernel and a difference of spikes produced tangent rank nine, too small to prove an open obstruction. Generic numerical roots for the fixed four-phase word instead suggested the transverse pair; the shipped proof starts from rational boxes and verifies them by contraction, independent of the floating-point search. Symbolic Laurent and cyclotomic calculations, not the exploratory modular failures, give the four-bin and small binary exclusions. At n=12 the effective chirp is decisive: direct tests of a handful of cyclic binary plates failed, whereas a physical binary plate times its propagation chirp certified immediately. No exclusion of all binary Fourier plates at n=12 is claimed. The sharp global gain of this twelve-bin design was not calculated; an independent interval Macaulay certificate gives a positive lower bound.

The two comparator result folders address multiple shifted object-plane windows. Their projection/lag lifts and Macaulay approach motivated the rank tests here. No comparison equating one downstream shot with their collection of exposures was used.

Numerical and exact evidence have separate entry points. The largest split-fiber case in the default verifier enumerates 48,620 assignments before the determinant comparisons at s=10. The simulations fix the phase of the first object pixel for the local solve and start near the answer. They also check the genuinely oversampled polynomial twin at all 25 labelled bins, both reflection-orbit outcomes, the shift ramp and the shear polarization signs. The lower bound for the physical 12-bin design is derived from norm inequalities and interval inverses, not estimated from the successful reconstructions.

A first 16-bin four-phase word for five sites had a positive-dimensional complex kernel intersection in the exploratory modular calculation. A rational phase design gave affine dimension 0, length 175. Attempting to export all Singular lifts was memory-intensive and was stopped by its cap. Replaced that route with a small independent graded quotient calculation using only commutation relations and exact modular row operations. It also certifies the explicit binary Fresnel design, all n=16,…,25 at five sites and n=23,24 at six sites. five.py generates the cross-check instance, and five-singular.log is Singular's direct output (dimension and quotient length).

The full Python replay before the final shift-helper test took about 24 seconds and 243 MiB peak on the shared host. Lean checked the three named statements with the permitted axiom set. The separate Singular regeneration for the five-site binary Fresnel design gave dimension 0, length 175.

- Tool cross-check. The real solver now identifies the specified conjugate among the minimal polynomial’s isolated real roots before passing its rational bounds to Z3.

- Plate, propagation, object, pinhole and frame entries use canonical algebraic real and imaginary parts.

### Round-three reference intake

The Hermitian lift uses the normalized real and imaginary parts of its entries. A one-entry frame at a nonreal indexed cubic root now gives a positive certificate. Grid dimensions, shifts and lane counts accept exact integer expressions.

Public module functions and public methods declared in the reference library follow. Counts exclude constructors, imports, nested functions and test drivers.

| Module | Before → after | Public API | Helpers made private (previous names) |
|---|---:|---|---|
| `certificates` | 5 → 5 | `field_matrix`, `factors`, `certify`, `roots`, `rational` | — |
| `designs` | 2 → 2 | `lanes`, `pinhole` | — |
| `generic` | 3 → 2 | `split_fiber`, `word` | `det` |
| `pencil` | 4 → 1 | `three_site` | `hermitian`, `nonzero`, `split` |
| `quotient` | 3 → 1 | `hilbert` | `combinations`, `compress` |
| `real_solver` | 1 → 1 | `verdict` | — |
| `recovery` | 5 → 5 | `fourier`, `analyze`, `analyze_frame`, `partner`, `shifted_fourier_partner` | — |
| `scalars` | 2 → 2 | `scalar`, `integer` | — |
| `transverse` | 1 → 1 | `check` | — |

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
