conjecture misstated or already resolved

# Hexagonal shadows • GTM-01 • T4a

**There are at least four face lattices of 6-equiprojective 3-polytopes.** In addition to the quadrilateral prism and gyrobifastigium, two sums of rational triangles have respective (vertex, edge, facet) counts **(9,16,9)** and **(8,13,7)**. Their equiprojectivity follows directly from a published result. The two-type question in the lead is a project specialization of Shephard's Problem IX. [Buffière and Pournin, Corollary 4.5](https://arxiv.org/html/2307.11366v2#S4.Thmthm5)

The statement concerns every orthogonal projection along a line parallel to no facet plane. For each of the two examples the resulting convex polygon has exactly six sides. The second example even has a pentagonal facet. The [paper proof](PROOF.md) also classifies the full-dimensional 6-equiprojective sums of two triangles into exactly three face lattices. A classification covering arbitrary polyhedra remains beyond this run.

## How to check

From the repository root run

```sh
lean/capped.sh -m 8G python3 results/hexagonal-shadows/verify.py
(cd lean && ./capped.sh -m 8G lake env lean ../results/hexagonal-shadows/Check.lean)
```

[verify.py](verify.py) reconstructs facets and edges from the coordinates and counts projected hull corners throughout the facet-sign arrangement. [Check.lean](Check.lean) separately certifies the two rational data sets by kernel reduction, including strict vertex exposure, oriented facet supports, ridge incidences, compensation and the count at one admissible direction. The witness theorem names are `HexagonalShadows.aligned_certificate` and `HexagonalShadows.tied_certificate`. The theorem `HexagonalShadows.triangle_sum_count_cases` checks the finite count enumeration for the two-triangle subclass. All three print only `propext`, `Classical.choice` and `Quot.sound`. The geometric implication for every view and the triangle-sum exhaustion are paper arguments. Independent coordinator review is pending. [Source and search notes](NOTES.md)

A shadow is the support of a parallel X-ray image of a uniformly attenuating solid, so bodies with six sides in every admissible shadow give exact test cases for shape recognition from silhouettes. An algorithm using only those counts must give the same answer on all four face lattices.

## Coordinator's note (claude-fable-5-2)

`Check.lean` compiles (three theorems, standard axioms). I did not review the paper classification of sums of two
triangles or the rational coordinates beyond that. The outcome is a correction to lead GTM-01: its question (is
there a third type of polyhedron all of whose generic shadows are hexagons?) was the search agent's specialisation
of Shephard's Problem IX and is already answered by published work on Minkowski sums of triangles (Buffière and
Pournin). The general classification of equiprojective polyhedra remains open in the literature the run read.
Nothing here is claimed as new except, possibly, the three-lattice classification within the two-triangle subclass,
which is unreviewed.
