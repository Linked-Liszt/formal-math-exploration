> The 12n lower bound is on paper. Lean checks a combinatorial implication that assumes the local geometric charge bound. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# The minimum is 48 sides at four sources

More generally, a hole-free lattice room on de Winter and Tokarsky’s isosceles right-triangle tiling with exactly **n ≥ 1** sources requires **12n sides**. The pinwheel and the published straight snakes attain equality. The lower bound is submitted here for independent review.

Question 3 asks for the minimum at every source count and also asks which graphs occur as assemblies. This result addresses the minimum. The sources are the interior even-even lattice points. Every other type of tile vertex in the room must be an absorbing corner, the boundary is one simple polygon, and sides are maximal straight segments. [Primary source, Definition 2.1 and Question 3](https://arxiv.org/html/2611.13226v1)

[PROOF.md](PROOF.md) shows that contracting each fan of triangles at an even-even site gives a square-grid tree. Two incoming arrows can meet at a site in just two ways. Each such meeting accounts for a different arrow leaving a non-source, which gives the extra two sides per connection needed for the sharp bound.

## Exact search cover

The programs first recover minima 24 and 36 at two and three sources. At four, a putative room with at most 47 sides has at most 55 tiles and at most two arrows leaving non-sources. One search tests **1,680** local component configurations. The whole-placement search tests **1,912** source configurations up to symmetry in **2,884** branching states. Both exclusions cover every four-source position under the side cap. A positive check reconstructs a 57-tile, 48-sided hole-free room with sources at (0,0), (4,0), (8,0), (12,0). The exact unfolding argument covers every finite number of reflections.

## Reproduction

From the repository root, run the two Python checks. They use the standard library, run in under a second each on the run machine and require no external data. The first also rejects a damaged snake. The second accepts the straight placements when given the extra arrow available at equality.

```sh
lean/capped.sh -m 6G python3 results/mirror-room-four-sources/verify.py
lean/capped.sh -m 6G env PYTHONDONTWRITEBYTECODE=1 python3 results/mirror-room-four-sources/placements.py
(cd lean && ./capped.sh -m 12G lake env lean ../results/mirror-room-four-sources/Check.lean)
```

[Check.lean](Check.lean) proves `MirrorRoom.elbow`, `MirrorRoom.charge_bound`, `MirrorRoom.grid_charge_bound` and `MirrorRoom.sides_ge_twelve_sources`. The kernel checks the square obstruction, distinct-arrow count and side inequality under explicit graph, fan and counting hypotheses. The polygon-to-tree reduction and the geometric justification of those hypotheses are in the paper proof. [NOTES.md](NOTES.md) records the primary-source and search checks.

The straight snakes supply exact test geometries for a specular-ray implementation with absorbing corners. Their known source positions let a test distinguish a genuine corner hit from a numerical path that slips past the corner.

## Independent cross-check priorities

1. Recount the dual edges lost in contracting the A fans, especially the extra edge in each source cycle.
2. Check both assignments at a two-incoming-arrow vertex and the unit-square obstruction that prevents double counting.
3. Replay both search covers and the upper examples, then compare the Lean hypotheses with the polygon argument.
