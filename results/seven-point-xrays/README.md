> The triple statement is universal in placement, while the seven-source example is existential. After dilation, refilling the two individual hulls can fail. Refill their common polygon. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Discrete point X-rays of convex lattice sets

**Both uniqueness questions in Dulio, Gardner and Peri §2.6 have negative answers for lattice sources.** Every prescribed noncollinear lattice triple admits a collision. There are also seven sources with no three collinear that fail to distinguish two convex lattice sets. A second construction gives twelve such sources. In all three constructions every source joining line misses the entire specimen polygon, and even oriented-ray counts agree. These are explicit mathematical counterexamples with kernel-checked integer certificates, pending independent referee review. [Source chapter, pp. 19–30](https://doi.org/10.1007/978-0-8176-4543-4_2) · [Proof](PROOF.md) · [Standalone verifier](verify.py)

## Two constructions with different quantifiers

**Any prescribed triple.** At the sources (0,0), (1,0), (0,1), use the six vertices below. Fill their common convex hull with all lattice points. Delete the blue vertices for one specimen and the red vertices for the other.

| Red | Blue |
|---|---|
| (15,18) | (10,12) |
| (40,45) | (8,9) |
| (7,8) | (105,120) |

The hull contains 90 lattice sites, so each specimen contains 87. Each source pairs the three red sites with the three blue sites on the same three rays. For any prescribed noncollinear lattice triple, the unique affine map taking the displayed sources to that triple has integer coefficients and nonzero determinant. Map the vertices and fill the new polygon in the ambient lattice. This gives a collision at the prescribed coordinates, even for a triangle of determinant one. The reference function `prescribed_triple(sources)` implements the theorem. [Three-source witness](three.json) · [Reference implementation](reference/switch.py)

**Some seven, and some twelve.** Take three rational elliptic-curve cosets through $a,3a,-4a$ of a cyclic subgroup of the required order. The chord law matches the first two cosets along lines through every point of the third. The chosen first two cosets form the vertices of a convex polygon. Scale the coordinates to integers and fill as above. Only fourteen sites change in the seven-source pair, and twenty-four in the twelve-source pair. These counts attain the lower bound of two changed sites per source under joining-line avoidance. The same bound is attained for every source count from 2 through 10. The construction draws on Yuzvinsky's dual 3-nets. [Seven-source witness](seven.json) · [Twelve-source witness](twelve.json) · [Rational generator](elliptic.py) · [Yuzvinsky](https://arxiv.org/abs/math/0305242)

An analyst can use the three-source constructor to make a phantom for a given lattice-source triangle. The larger witnesses certify exact ambiguity for particular acquisition geometries. Their large integer coordinates matter if using them to assess an instrument with a finite field of view. The compact forward model computes actual counts along any integer direction without enumerating the common interior.

## Source statement and controls

The chapter uses the number of sites on each **whole unoriented line** through the source, for all lines, in equation (2.3). A source in a specimen contributes one on every line. A convex lattice set is finite and contains every integer point in its real convex hull, including on its boundary. Lower-dimensional specimens are allowed. Section 2.6 asks (i) whether there is some noncollinear triple determining every such set, and (ii) whether every set of at least seven noncollinear lattice points does. “Noncollinear” allows a collinear triple within a larger configuration. The first clause says “points”; §2.1 specifies the lattice-source setting of interest. If arbitrary real sources were permitted, one source off the countable union of lattice secants would already separate all finite lattice specimens. [Chapter](https://doi.org/10.1007/978-0-8176-4543-4_2)

Section 2.1 adopts joining-line avoidance for the remainder of its introduction. Section 2.6 does not repeat that condition or exclude sources in the hull. Our counterexamples satisfy either reading. The lead's no-three-collinear requirement strengthens the source statement. The parallel result distinguishes sets in any seven distinct planar lattice directions or four suitably chosen directions. Gardner's continuous point-source theorem concerns chord lengths of real bodies. [Gardner and Gritzmann](https://doi.org/10.1090/S0002-9947-97-01741-8) · [Gardner, chapter 5](https://doi.org/10.1017/CBO9781107341029.008)

Controls reproduced on 2026-11-30:

- The chapter's two-source examples in Theorems 1, 3 and 4 and the doubled Figure 2.1 hexagon, including its occupied fourth source, pass independent hull-completeness and exact count tests. Theorem 2 assumes both lattice specimens avoid the joining line and both hulls meet the segment between the sources, or both meet its complement in that line. Enumerating all eligible convex sets in a four-by-four grid gave 40 in each regime and no duplicate signature within either.
- Corollary 2 concerns collinear sources on a line missed by both lattice specimens. Seven arbitrary such sources, or four having no ordering of cross ratio 2, 3 or 4, determine the set. Some six fail even with both hulls disjoint from the line. We reproduced six by the chapter's projective construction on a lattice dodecagon and checked all twelve vertices. The chapter's explicit good quartet and a separate seven-source control both gave checked SAT exclusions in the box $[-3,5]\times[-3,4]$.
- Theorems 8 and 9 assert exterior four- and six-source collisions with no three and no four collinear, respectively. Using subgroups of order four and six we reproduced the incidence sizes, lattice octagon and lattice dodecagon, with every joining line missing the hull. The original SIAM §7.5–7.6 coordinate lists could not be recovered for a literal replay. [Control script](controls.py) · [Fixed-source SAT controls](fixed_controls.py) · [SIAM article](https://doi.org/10.1137/040621375)

## Exhaustive 10 × 10 specimen census, sources anywhere in the lattice

Each **yes** means existence for some configuration of the indicated class. Each **no** excludes all such configurations, including arbitrarily distant sources, for both specimens contained in a common translate of $\{0,\ldots,9\}^2$. Exterior means every source lies outside both specimen hulls. Avoidance means neither specimen contains a site on any joining line. The displayed positive avoidance witnesses in fact miss those lines with their whole hulls.

| Sources | Collinear, baseline allowed, all sources exterior | Collinear, baseline avoided | Noncollinear, placement unrestricted | Noncollinear, exterior | Noncollinear, joining lines avoided |
|---:|---|---|---|---|---|
| 2 | yes | yes | — | — | — |
| 3 | yes | yes | yes | yes | yes |
| 4 | yes | no | yes | no | no |
| 5 | yes | no | no | no | no |
| 6 | yes | no | no | no | no |
| 7 | yes | no | no | no | no |

The four-source example has sources (4,16), (16,4), (−8,−8), (4,4). Both 37-site specimens contain (4,4). All bounded noncollinear collisions have no collinear triple; every mixed noncollinear configuration with a collinear triple is excluded here. The feasible numbers of occupied sources for noncollinear triples are 0 and 1, and for noncollinear quadruples exactly 1. The latter refinement uses forced common-site closure. For collinear sources with the baseline allowed the singleton-switch construction works at any source count. [Bounded witnesses](box10.json) · [Occupied-source witnesses](occupied10.json)

The first square sizes admitting a collision are 4×4 for three noncollinear sources, 7×7 for four noncollinear sources with unrestricted placement, and 9×9 for three collinear sources with baseline avoidance. In each case the preceding side length was exhaustively excluded. [4×4 witness](box4.json) · [7×7 witness](box7.json) · [9×9 witness](box9.json)

For noncollinear sources the first universal exclusion in this box is five, or four if every source is exterior. The collinear baseline-avoiding threshold is four in this box. In the unbounded lattice that last threshold is seven, with the minimum specially chosen collinear design equal to four. In the unbounded **noncollinear** case every count from three through twelve can fail even with no three collinear and full avoidance. Thus any universal threshold for such configurations is at least thirteen. Every triple fails, so any specially chosen determining noncollinear design needs at least four sources. Under joining-line avoidance five suffice for *some* noncollinear design by adding an off-line point to the published good collinear quartet. Whether four noncollinear sources can guarantee determination in that model, and the eventual universal threshold, remain undecided here. The search also supplies a seven-source example with largest collinear subset exactly three. The unrestricted classification by exact collinear multiplicity four or greater is incomplete.

## Evidence and reproduction

Three exact checks for the main examples use primitive directions, a red–blue matching by raw determinants, and independent clipping of full lattice line counts against supporting half-planes. The Lean kernel also checks the finite counts, strict hull support, avoidance and source general position for three, seven and twelve. The bridge from these finite predicates to lattice convexity is proved on paper. The affine determinant transfer is kernel-checked for arbitrary integer coordinates. No result depends on floating-point arithmetic. [Lean certificate](Check.lean) · [Proof](PROOF.md)

The census enumerated 43,836 relevant candidate sources before symmetry reduction. Noncollinear difference support forces every source to be an integral intersection of two box secants. It enumerates supports by pencil parity, colors them, and performs exact convex completion. The combined SAT refutation of the remaining negative table cells after this reduction had 484 support cases, 14,878 variables and 713,779 clauses. Kissat 4.0.4 produced the proof and drat-trim returned `s VERIFIED`. Completeness of the source/support reduction has a separate proof. The occupied-source refinement has an exact enumeration. [CNF and proof hashes](certificates/box10.json) · [Compressed DRAT](certificates/box10.drat.gz) · [Search proof](PROOF.md#finite-search-with-sources-anywhere)

From the repository root, run the following with an empty checkpoint directory on first use. The census, classification and SAT replay take several minutes. The witness verifier and reference tests each take about a second on this machine.

```bash
: # Set up the solver tools on PATH before running.
R=results/seven-point-xrays
D=.scratch/seven-point-xrays/replay
mkdir -p "$D"
lean/capped.sh -m 6G python "$R/verify.py"
lean/capped.sh -m 6G python "$R/reference/test_solver.py"
lean/capped.sh -m 6G python "$R/census.py" 10 "$D/c10"
lean/capped.sh -m 6G python "$R/classify.py" "$D/c10" "$D/box10.json"
lean/capped.sh -m 6G python "$R/residual.py" 10 "$D/c10" "$D/box10.json" "$D/proof" --cnf-only
gzip -dc "$R/certificates/box10.drat.gz" > "$D/proof/residual.drat"
sha256sum "$D/proof/residual.cnf" "$D/proof/residual.drat"
lean/capped.sh -m 6G drat-trim "$D/proof/residual.cnf" "$D/proof/residual.drat"
lean/capped.sh -m 6G python "$R/occupied.py" 10 "$D/c10"
lean/capped.sh -m 6G python "$R/fixed_controls.py" "$D/fixed"
lean/capped.sh -m 6G python "$R/tom_cube.py"
(cd lean && ./capped.sh -m 12G lake env lean ../results/seven-point-xrays/Check.lean)
```

For fixed-source decisions call `reference.solver.solve(sources, (xmin,xmax,ymin,ymax), new_directory, mode)`. It returns two explicit point lists on a collision or a checked DRAT path beside its CNF on exclusion. Modes are `all`, `exterior`, and `avoid`. Occupancy CNFs enumerate the box and are intended for small instances. Use `reference.switch.pair(witness)` for the large compact examples; each returned specimen supports point membership and an exact line or ray count. [Reference solver](reference/solver.py) · [Tests](reference/test_solver.py)

## Three-dimensional parallel analogue

Every seven general-position lattice directions distinguish even arbitrary binary specimens in a common seven-site-per-axis cube. “General position” here means every three direction vectors are linearly independent. A product of direction binomials must divide any signed difference polynomial. Coordinate widths leave 1,524 direction sets, 67 up to cube symmetry. Exact enumeration yields no nonzero product multiple in the cube with coefficients confined to 0 and ±1. Unbounded TOM-10 remains undecided. [Proof](PROOF.md#three-dimensional-parallel-control) · [Enumeration](tom_cube.py) · [Alpers and Gritzmann, Problem 2](https://arxiv.org/abs/1809.06141)

## Reading and priority

On 2026-11-30 I read the 2007 chapter's definitions, stated results, proofs printed for the two-point case and collinear reduction, Figure 2.1, and concluding questions in the indexed page text. Its proofs of the CRT hexagon and of the exterior octagon and dodecagon refer to the full SIAM paper. I could read only the journal landing pages for that paper and the 2005 extended abstract. The SIAM author manuscript is marked restricted. I skimmed Gardner's continuous chapter summary, the 3D survey and thesis around the relevant open questions and Gezer's parameter table. I read the proof of Yuzvinsky's Theorem 4.4 in full and checked the scope of the later Q-convex point-source work. I read the earlier repository's item 4, its proof and independent review. Searches of the article's citations, arXiv-indexed and general scholarly results, formalization repositories and AI-math listings found the classical dual-net mechanism but no earlier resolution of these two lattice-source questions. Publication priority remains unverified. [SIAM](https://doi.org/10.1137/040621375) · [Manuscript record](https://re.public.polimi.it/handle/11311/274193) · [2005 article](https://doi.org/10.1016/j.endm.2005.04.001) · [Search notes](NOTES.md)

## For the cross-check

1. Check the chapter's two quantifiers, lattice-source convention and joining-line qualification against §2.1, §2.2 and §2.6.
2. Check the three small slope multisets and transfer to determinant greater than one, including filling the target hull.
3. Regenerate the seven and twelve integer lists from the rational points. Test collinearity, extreme vertices, ray counts and the exclusion of all source joining lines independently.
4. Read the Lean predicates, then reproduce the kernel checks. Check the paper argument for every common site and for lines through none of the colored vertices.
5. Independently regenerate box secants and audit the least-orbit prefix, source background, parity span, signed convex completion and collinear-support exception. Replay the residual DRAT against the regenerated CNF.
6. Check the three-dimensional Laurent divisibility, coordinate widths, sign representatives and quotient search. Seek prior work on rational dual 3-nets used as lattice P-polygons.

## Tool fixes after the cross-check

Membership treated fractional sites as polygon points and the constructor silently collapsed repeated vertices.
Specimens now validate planar integer coordinates for vertices, deletions and queries, and reject duplicate vertices before computing facets.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

Construction, membership and counting convert lattice coordinates with the integer index protocol or an exact integrality check. This includes IntEnum, NumPy integer scalars and SymPy integers. Booleans and fractional coordinates raise ValueError.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

Specimen construction, membership and forward counts accept an integral FLINT rational such as fmpq(2,1). Nonintegral coordinates raise ValueError. [Regression tests](reference/test_round3.py).
