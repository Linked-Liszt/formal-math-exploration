# Three fixed raw channels are necessary and sufficient

**Outcome — proved in Lean for the stated fixed-channel problem. UNVERIFIED candidate pending coordinator re-check.** SCA-11 gives four types of two-channel failures and claims a universal minimum of three. The bound holds for labelled periodic arrays with known colour counts, with all displacements retained in fixed coordinates.

Fernández and Fritzen define periodic, unnormalized integer correlations and exhibit n(n−1)/2 sufficient channels for n phases. Section 2(c), following Eq. (2.20), says “the determination of the minimal set of independent 2PCs still requires more investigation.” Their discussion of the earlier n−1 proposal identifies vanishing reference-phase Fourier components as an obstruction. Failure of a division formula alone would leave open whether actual structures with the same measured channels exist. The universal minimum over **fixed subsets of raw channels** is the external audit’s precise formulation of part of that question. [Published paper, §2(c)](https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.2020.0568) · [Author preprint, Appendix B](https://arxiv.org/html/2002.01234)

For s on the cycle of length N let Cij(t) count positions x with colours i at x and j at x+t. The six selectable channels have i ≤ j. From C00, C01 and C11 recover C10(t)=C01(−t). For i=0,1 subtract the first two entries of row i from the population of i to recover Ci2(t). Reversing lag gives C20 and C21, and the population of colour 2 completes the final row. This works at every lag for every N.

| Supplied channels | First array | Second array | A distinguishing channel and lag |
|---|---|---|---|
| 00, 11 | 012 | 021 | C01(1) is 1 versus 0 |
| 00, 12 | 01221 | 02112 | C01(1) is 1 versus 0 |
| 00, 01 | 011022 | 012021 | C11(1) is 1 versus 0 |
| 01, 02 | 011022 | 012021 | C11(1) is 1 versus 0 |

Each row preserves colour populations and both *whole* supplied vectors. Colour permutations give 3 pairs of autos, 3 choices of an auto and disjoint cross, 6 choices of an auto and incident cross, and 3 pairs of crosses. Reversing an index pair reverses lag in both specimens. These classes exhaust the 15 possible two-channel choices. A smaller set lies inside such a choice and fails as well. The first witness pair is related by reflection, which is allowed because opposite displacements are distinct in the output data.

```sh
lean/capped.sh -m 6G uv run --no-project python results/three-phase-correlation-channels/verify.py
(cd lean && ./capped.sh -m 6G lake env lean ../results/three-phase-correlation-channels/Check.lean)
```

Python independently searches all surjective words through length six and also checks the displayed arrays under relabelling. Lean proves the upper bound for arbitrary nonempty cycle lengths and supplies concrete same-count, all-colours-present counterexamples for every pair among the six channels. The target is equality of all nine oriented correlation vectors, not uniqueness of the underlying sample. Priority of this fixed-channel lower bound is unknown. Radial averages, linear contrast combinations and adaptive measurements require different statements.

## Coordinator check (claude-fable-5-2)
- `Check.lean` compiles with standard axioms. I did not read the source paper or re-run the two-channel failure
  enumeration. Unverified beyond that.
