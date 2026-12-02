witness verified by coordinator (2026-11-27); not formalized in Lean; priority not established

# The conjectured bound 1 + sqrt(2)/2 for dyadic Walsh partial sums is false; the supremum is 2

**Statement at the source.** J. D. Lakey, "Towards direct L^2-bounds for maximal partial sums of Walsh–Fourier
series: the case of dyadic partial sums", arXiv 2602.17627v1 (19 Feb 2026), Conjecture 1: for truncation maps Phi
on [0,1] that are dyadic step functions with values in the powers of two (Phi <= 2^M), the linearised partial-sum
operator (S_Phi f)(t) = sum_{n < Phi(t)} <f, W_n> W_n(t) (Walsh functions in the Paley ordering) satisfies
sup_Phi ||S_Phi||_{L^2 -> L^2} <= 1 + sqrt(2)/2 = 1.7071... The paper supports the bound numerically for one family
(the "standard truncation") and argues that other choices give smaller norms.

**Outcome.** False. An explicit truncation map and step function give norm ratio 1.7128 > 1.7071, and the true
supremum is 2.

**Why.** The first 2^j Walsh–Paley functions span the step functions on dyadic intervals of length 2^-j, so the
partial sum of length 2^j at t is the average of f over the dyadic interval of that length containing t. Choosing
the length at each point is therefore choosing which dyadic average to take, and for nonnegative f the best choice
is the dyadic maximal function. Its L^2 norm is at most 2 (Doob's inequality), and 2 is sharp for the dyadic
filtration (Melas, 2005), so the supremum in the conjecture equals 2. The value 1 + sqrt(2)/2 is exactly what one
gets from stopping rules with two branches per step; rules with four branches already exceed it.

**Explicit witness** (found by the BLF search agent, gpt-6.2-sol, 2026-11-27). Read the first 90 binary digits of t
as 45 base-4 digits. If the first zero digit is at index j (0 <= j <= 44), set f(t) = (7/6)^j and Phi(t) = 4^j; if
none is zero, set f(t) = 2 (7/6)^45 and Phi(t) = 4^45. Then S_Phi f = 2 (7/6)^j on the first kind of cell and equals
f on the second, and ||S_Phi f||^2 / ||f||^2 = 2.93383... > 3/2 + sqrt(2) = 2.91421...

**How to check.** `lean/capped.sh -m 2G python3 checks/BLF_lakey_walsh_recheck.py` (coordinator's script, standard
library, exact rationals): (1) confirms with explicit Walsh–Paley functions at depth 6 that the partial sum of length
2^j equals the depth-j dyadic average; (2) recomputes the squared norm ratio of the witness exactly and compares it
with 3/2 + sqrt(2).

**What the coordinator checked.** Conjecture 1, the operator (1) and the Paley ordering were read in the paper's
HTML; the identification with dyadic averages was re-derived and tested; the witness's arithmetic was recomputed
independently. Not checked at the source: the reference for sharpness of the constant 2 on the dyadic filtration
(the explicit witness does not depend on it; the statement "the supremum is 2" does).

**Framing.** This is classical martingale theory contradicting a conjecture posed in February 2026, not a new
theorem. The paper's programme (direct L^2 bounds without interpolation) is unaffected in spirit, but its target
constant and its claim that branching lowers the norm need revising. Link to X-ray work: structural (Walsh and
Hadamard transforms in coded and multiplexed measurements; the result bounds the noise gain of spatially varying
truncation).
