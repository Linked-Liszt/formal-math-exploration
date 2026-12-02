> The earlier authors knew the qualitative large-size failure and the quadrilateral case. The independent certificate improves the threshold from 720 to 226. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# A11 · Vertex floodlights on convex polygons

Four prescribed lights totaling 180° suffice on every convex quadrilateral. For the equal-light question, an explicit strictly convex integer polygon fails at every size from 720 onward. A separate integer pentagon requires more than 31.803° even with unrestricted aiming. These are results of this run awaiting independent review.

| Target | Outcome |
|---|---|
| (a) Computer-free pentagon theorem | Three 36° lights suffice on every **equiangular** pentagon by a three-triangle construction. Five suffice throughout an explicit neighborhood of the regular pentagon. For general pentagons the box-certificate proof still stands. An exact counterexample rules out forcing a boundary ray of every light through any other vertex. |
| (b) Equal lights, one per vertex | Yes for n = 3, 4 analytically and n = 5 by the preceding repository result. No for **every n ≥ 720** by an exact angular-area computation on a rational family, and for every n ≥ 70,000 by a shorter paper argument. Sizes 6 through 719, including 45, remain undecided here. |
| (c) Critical pentagon aperture | **arctan(6201/10000) < α₅ ≤ 35°**, with lower endpoint about 31.803051°. The regular pentagon admits a strictly narrower construction, excluding it as a maximizer. The exact value and extremal shape are unknown here. |
| (d) Prescribed widths | **The three widest lights from any four totaling 180° suffice on every quadrilateral**, with the assignment chosen by the construction. Two prescribed lights alone have sharp universal total 135° on quadrilaterals. For four lights the sharp total lies between 135° and 180°. For pentagons 260° suffices for arbitrary splits and the universal total exceeds 5 arctan(6201/10000). Total 180° for unrestricted pentagons remains undecided here. |

**Source statement.** O'Rourke, Shermer and Streinu, §4 Q4, ask whether any convex n-gon can be illuminated by n closed wedges of width π/n, one per vertex. Theorem 4.1 gives an existential counterexample using two clusters. Their figure for 45 lights shows a failed placement, and the final paragraph calls the 45-vertex assertion a suspicion. In §1 Q0 the widths are prescribed with sum π and the vertices may be chosen; Q1 requires k equal widths π/k on distinct vertices. [1995 proceedings, pp. 151–156](https://www.cccg.ca/proceedings/1995/Paper26.pdf)

The starting results were the repository’s 35° pentagon certificate and its sine-product argument for three prescribed triangle lights. [Pentagon certificate and review](../five-floodlights/README.md) · [Triangle proof and review](../three-floodlights-triangle/CROSSCHECK.md)

**Reproduction.** From the repository root run the following serially. Python uses only the standard library and took about 17 seconds (346 MiB peak). Its exact checks cover the two pentagon witnesses, convexity at the endpoints of both counterexample families, the paper constants, and the angular mesh for the infinite tail. For five lights on a hexagon, §3 of the proof also gives a positive neighborhood of every pentagon with a point inserted in an edge, with the new vertex designated dark.

```sh
lean/capped.sh -m 6G python3 results/floodlights-ngon/verify.py
cd lean
./capped.sh -m 12G lake env lean ../results/floodlights-ngon/Check.lean
```

To generate the 720-vertex counterexample as exact integer coordinate pairs, run `python3 results/floodlights-ngon/large.py 720` from the repository root. The same command accepts any larger n.

**Formal scope.** Lean checks the cyclic height-product covering criterion for closed wedges and its acute-aperture polar floodlight corollary (`edge_product_cover`, `edge_product_lights`), the quadrilateral proof's two key inequalities (`diagonal_alternative`, `spread_log_bound`), the equiangular edge choice (`five_edge_valley`), the planar Helly reduction to three lights (`three_of_convex_dark`), and the 32,768 vertex-ray masks (`all_vertex_ray_masks_miss`). All seven print only the standard axioms. The complete quadrilateral and equiangular theorems are paper proofs. The unrestricted pentagon exclusion and the n ≥ 720 area computation use external exact arithmetic. [Proofs](PROOF.md) · [Lean](Check.lean) · [Verifier](verify.py) · [Search and source log](NOTES.md)

For a quadrilateral field of view, the construction assigns the four given apertures and produces a covering either by whole triangles or by testing edge-aligned sine products, and at most three of the four supplied lights are needed. For pentagonal layouts, limiting every lamp to a reference line through another mounting site can preclude coverage at a width that unrestricted aims achieve.

**Independent referee priorities**

1. Check the quadrilateral's failed-diagonal implication and the four assignments averaged in its low-mean case.
2. Check angular-cell projection from the three isolated vertices, endpoint ties in the sweep, and uniformity in n of the translated cluster budgets.
3. Reimplement the pentagon finite-window exclusion and compare the regular construction to the strict lower bound. Check the distinct, more restrictive quantifiers of the 23-point vertex-ray certificate.
