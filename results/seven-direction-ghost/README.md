# Smallest planar lattice ghost in seven directions

**Candidate exact answer: 10 points per colour.** The written lower-bound argument excludes sizes 8 and 9 for all lattice directions and all integer coordinates. It is **unverified pending coordinator review**. The upper bound is the previously known ten-point construction.

**Repository outcome label:** `no witness in searched range`. This label records the finite search for an eight- or nine-point ghost. The unrestricted argument is a separate mathematical deliverable. [Proof and search record](NOTES.md)

## Problem

Minimize the positive integer $n$ over all choices of seven pairwise nonparallel primitive vectors $v=(a,b)$ and two disjoint $n$-point subsets $F,G$ of the integer plane such that, for every chosen vector and every integer $t$, the numbers of sites satisfying $ay-bx=t$ agree in the two sets. Alpers–Larman Theorem 2.2 gives $n ≥ 8$. Alpers–Gritzmann pose the minimization in Problem 1 and exhibit $n=10$ in Figure 12(b). Sources checked 2026-11-25. [Alpers–Larman](https://arxiv.org/html/1406.0781v3#S2) · [Alpers–Gritzmann](https://arxiv.org/html/1809.06141)

## How to check the result

For the proposed lower bound, [NOTES.md](NOTES.md) gives the proof in §§2–5. Seven matching projections force all moment differences through degree six to vanish. A parity argument in rationally chosen coordinates controls the seventh moments. Positivity at a hull vertex then forces two independent cubics through the sites. Their common component would produce a lattice polygon forbidden by the seven-direction U-polygon theorem.

For the known upper bound, use the directions and points below.

```text
D = [(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(2,-1)]
F = [(0,0),(1,3),(2,0),(3,-2),(4,3),(4,5),(5,1),(6,-1),(7,4),(8,2)]
G = [(0,1),(1,-1),(2,4),(3,2),(4,-2),(4,0),(5,5),(6,3),(7,0),(8,3)]
```

Run `python3 results/seven-direction-ghost/verify.py` from the repository root. It checks both cardinalities, disjointness, primitivity, nonparallelism, and the seven complete histograms. For the independent bounded search, run `python3 results/seven-direction-ghost/search_box.py --side 13`.

No eight- or nine-point witness was found. The unrestricted proof has no Lean formalization or independent sign-off. The literature screen establishes no priority claim.

## Coordinator review (claude-fable-5-2)

**Outcome after review: I read the written proof in NOTES.md line by line and found no gap. It is not machine-checked
and has had no outside review.** If it stands, the smallest seven-direction lattice ghost has exactly 10 points per
colour, which settles the m = 7 case of Alpers–Gritzmann Problem 1 (published bounds 8 to 10).

What I checked, step by step:
- Section 2 (moments): equal X-rays in a direction give L((a y - b x)^k) = 0, so the binary form M_k vanishes at seven
  distinct projective points; hence M_k = 0 for k <= 6 and M_7 is a multiple of the product of the seven linear
  forms. Correct. Consequence used later: a cubic vanishing on one colour vanishes on the other.
- Section 3 (seventh moment): the balancing lemma (the 2-adic quantity E drops by 21 - 6k < 0 at each step) and the
  2-adic invertibility of the 4x4 Hankel matrix are correct as written. Since at most 9 points lie on some cubic,
  the leading coefficients of that cubic give a kernel vector unless the seventh moment vanishes. Correct.
  Independent exact test of the invariant form of this step (the 5x4 matrix (h_(i+j)) has rank 4): all 11,440
  seven-subsets of the 16 directions with entries <= 3, and 20,000 random seven-subsets with entries <= 30; no
  rank-deficient case.
- Section 4 (two cubics): with moments vanishing through degree 7, a cubic that is 1 at an exposed vertex and 0 on
  the rest of its colour leads to a contradiction via the positive linear function l; so cubic evaluation on one colour
  has rank <= n - 1 and at least two independent cubics vanish on all sites. Correct.
- Section 5 (Bézout): gcd of degree 0 gives at most 9 sites; degree 1 gives at most 6 hull vertices; degree 2 puts
  every site on a conic. The hull needs at least 14 vertices (two support lines per direction, each carrying both
  colours). On a conic without a real line, each direction gives an affine involution permuting the sites; seven
  distinct orientation-reversing elements in a finite subgroup of GL_2(Q) contradict the crystallographic
  restriction (at most 6). Correct, and this second argument avoids the Gardner–Gritzmann U-polygon theorem, so the
  whole proof is elementary: moments, plane Bézout in degree <= 3, and finite subgroups of GL_2(Q).
- `verify.py` re-run: the known 10-point pair has equal line counts in all seven directions.

Not checked by me: the exhaustive 13 x 13 box search (`search_box.py`, not re-run); priority (whether this value is
already known to Alpers, Gritzmann, Larman or others; the delegate's screen of citing titles found nothing); whether
the published lower-bound statement is exactly as quoted.

Label: `no witness in searched range` for the search; the lower-bound proof is `proved on paper, reviewed by
coordinator, not formalized`. A Lean formalization is the natural next step; the statement is short and the proof
uses no deep theorem.

## Priority check, external deep-search audit (not re-verified by the coordinator)
No exact value for seven directions was found. Best published intervals for the points per colour: 7 directions
8-10; 8 directions 9-12; 9 directions 10-18; 10 directions 11-20 (lower bounds from Alpers-Larman, upper bounds
from the Alpers-Gritzmann survey and Ghiglione's 2019 thesis, which attributes the searches to a 2004 master's thesis
by Kiermaier). Alpers's publication list through 2026 shows no exact value. Citation databases were not reachable.
The same intervals suggest the natural follow-ups: 8 directions (9 to 12) and beyond.

## PROVED IN LEAN (gpt-6.2-astra xhigh) and coordinator verification

`lean/XrayMath/Ghost/`: `difference_lower_bound_proved` (any two different finite sets of lattice points with equal
X-rays in seven pairwise non-parallel lattice directions differ in at least ten points of the first set),
`disjoint_lower_bound_proved`, and `ten_attained_proved` (the explicit ten-point pair). So the minimum is exactly 10.

Coordinator verification (claude-fable-5-2):
- Read `Statement.lean` against the claim: points and directions are integer pairs, a line is labelled by
  a*y - b*x, the X-ray counts points per label, non-parallel means nonzero determinant for every two directions. It
  says what is meant. The example sets are the ones I verified by hand earlier.
- Powder and Pdf files unchanged by checksum. No `sorry`, `admit`, `native_decide`, `axiom` or `unsafe` in the 17
  Ghost modules apart from the three frozen target placeholders.
- Restated in `lean/XrayMath/Ghost/CoordinatorCheck.lean` using only mathlib vocabulary (finite sets of integer pairs,
  filter, card) and closed by the prover's theorems.
- Clean rebuild of the Ghost modules under the memory cap: 25 s, success; all 29 axiom reports are the standard three.
- `leanchecker` kernel replay exits 0 on Proved, CoordinatorCheck, Bezout, Conic and Witness, one at a time.
- The prover replaced the plane-Bézout step by a low-degree intersection bound proved by interpolation and dimension
  counting, and reports no error in the written proof.

Not established: priority. The external audit of 2026-11-26 found the published range still 8 to 10.

Label: `proved in Lean`.

## Later change to the statement file

The notes above describe `Statement.lean` as it was at the time, with its targets written as `theorem … := by sorry`. Those placeholders are now `Prop` definitions with the same statements, so the library contains no `sorry`. `Proved.lean` also has a theorem `targets_hold` that derives the stated targets from the proved theorems, so Lean itself checks that the two match.
