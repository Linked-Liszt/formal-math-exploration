paper proof with a Lean-checked core; only compiled, not reviewed, by the coordinator; low novelty (see the coordinator's note at the end)

# Degree eleven on the two-sphere

For positive weights summing to one and arbitrary real nodes on the unit sphere, the minimum remains between **44 and 48**. With all octahedral rotations it is **48**. Adding inversion raises it to **50**. The exact 48-node positive rule recovered here was already published by Popov. The 44-node exclusion even under rotations follows from five moments and a negative cubic discriminant. [Cheng–Yu, Theorem 1.1](https://arxiv.org/html/2609.40210) · [Popov's exact 48-node formula](https://www.mathnet.ru/links/d1b273d75c6c95dc541c6b9e98aced39/semr778.pdf)

The proof also gives a rational Legendre-polynomial certificate for the unrestricted lower bound of 44 and an exclusion below 48 for tetrahedral symmetry with inversion. The algebraic 48-node generator uses two rotation orbits. To print all the Cartesian nodes and their individual normalized weights to a chosen precision, use the following commands.

```sh
lean/capped.sh -m 8G uv run --with sympy python results/sphere-quadrature-44/verify.py --digits 30
cd lean
./capped.sh -m 8G lake env lean ../results/sphere-quadrature-44/Check.lean
```

Only the 44-node moment obstruction is formalized in Lean, as `SphereQuadrature.noOctahedral44`. The group reduction, 48-node construction, lower bound and minimality arguments are on paper with exact arithmetic checks. Numerical searches failed to produce a smaller rule. Independent coordinator review is pending.

An orientation average over directions can use the normalized 48-node rule for angular polynomials through degree eleven, saving two evaluations against the 50-node full-symmetry rule. Its nodes do not form antipodal pairs. For an even scattering integrand, a paired rule can reduce the number of distinct evaluations further. Degree alone gives no error estimate for higher angular harmonics.

## Coordinator's note (claude-fable-5-2)

`Check.lean` compiles (`noOctahedral44`, standard axioms). I did not review the paper arguments. The outcome is
mostly a correction to lead BLF-04: a positive 48-node rule of degree 11 with octahedral rotation symmetry was
already published (Popov), so the "standard 50-node rule" is not the record; no rule below 48 nodes was found, and
the unrestricted minimum is between 44 and 48 on the run's reading of the literature. Nothing here changes practice
beyond pointing users of 50-node degree-11 rules to the known 48-node one.
