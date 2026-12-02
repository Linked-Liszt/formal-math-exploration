> Fraiji used Ceva and Jensen for equal apertures. The formal upper bound covers prescribed unequal positive apertures. The sharpness argument uses a paper proof. [Independent cross-check](CROSSCHECK.md)

proved in Lean

# Three prescribed floodlights cover every triangle

Contreras, Czyzowicz, Fraiji and Urrutia conjectured in §2 that three vertex lights with prescribed apertures totaling at least 120° suffice to illuminate any triangle. For positive apertures and every nondegenerate triangle, the proof assigns one light to each distinct vertex and covers the **closed convex hull**. The formal statement uses the same polar-coordinate floodlight as the project's pentagon result. [CCCG 1998, §2, checked 2026-11-29](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf)

**Aiming rule.** Scale larger totals down to 120° for the calculation. Align each light with its outgoing edge, opening toward the triangle. Try the three cyclic assignments of the scaled apertures. An aperture spanning a corner succeeds immediately. Otherwise choose the assignment minimizing the product of the sines of the three remaining corner angles. The chosen wedges may then be enlarged to their prescribed widths. This gives a construction for ideal planar fan-beam footprints.

**Evidence.** The sine rule turns coverage into a product inequality. Jensen's inequality over the three assignments proves that one succeeds. The entire sufficiency proof kernel-checks, including the finite certificate. [Paper proof](PROOF.md) · [Lean proof](Check.lean) · [Search and audit log](NOTES.md)

## Reproduce

From the repository root, run the following with the cached Lean workspace. Each external table check takes under a second here.

```sh
d=results/three-floodlights-triangle
s=.scratch/three-floodlights-triangle
mkdir -p "$s"
lean/capped.sh -m 6G python3 "$d/generate.py" > "$s/table.txt"
cmp "$s/table.txt" "$d/certificate.txt"
lean/capped.sh -m 6G python3 "$d/verify.py" "$s/table.txt"
lean/capped.sh -m 6G awk -f "$d/verify.awk" "$s/table.txt"
lean/capped.sh -m 6G python3 "$d/stress.py"
(cd lean && ./capped.sh -m 12G lake env lean ../results/three-floodlights-triangle/Check.lean)
```

The final command prints the axioms of `TriangleLights.certificate`, `mainReduction`, `three_lights_triangle` and `prescribed_floodlights`. The last theorem covers totals at least 120° and depends only on `propext`, `Classical.choice` and `Quot.sound`. The lower bound for the worst-case total has a separate paper argument in §4. Independent coordinator review is pending.

## Independent cross-check priorities

1. Compare the quantifiers in §2 of the source with `prescribed_floodlights`, including the order of assignment, aiming and point selection.
2. Check the sine-rule cancellation and the direction of (1), then the regrouping of all nine residual angles.
3. Replay Lean, inspect the clockwise conversion to the Cartesian floodlight, and test each table checker with a duplicated row.
