> Failure begins no later than 27. Sizes 6–26 remain open. The 1,200 search proposals need not be distinct, and a surviving relaxation can return a successful process exit. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Six vertex floodlights on a convex hexagon

**The general hexagon question remains unresolved.** Six 30° lights suffice on every equiangular hexagon, including all unequal side lengths. There is also an explicit aiming rule for small perturbations of three doubled triangle corners. The smallest certified counterexample to the π/n rule in this run has **27 vertices**. For every integer **n ≥ 27**, the package gives a strictly convex polygon whose n lights fail under every aiming. The first failing size among all polygons remains unknown.

O’Rourke, Shermer and Streinu, CCCG 1995, §4 Q4 (p. 155), ask whether the filled convex n-gon can always be covered by n freely aimed closed wedges of aperture π/n, one at each vertex. Their Theorem 4.1 gives a large negative example. Their Figure 5 illustrates a failed aiming. This package certifies exclusion of every aiming at the negative sizes it lists. [Proceedings scan, checked 2026-11-30](https://www.cccg.ca/proceedings/1995/Paper26.pdf)

## Hexagon results

| Scope | Result | Evidence |
|---|---|---|
| Six 120° interior angles | Always coverable with 30° per corner | Exact subdivision, 636 tetrahedral leaves using 127 aiming templates |
| Two vertices within s/144 of each corner of a triangle of shortest side s | Always coverable, with explicit directions | Analytic proof using three outgoing-edge reference lights |
| One difficult integer hexagon | Minimum aperture in (arctan 0.5355, arctan 0.53602], about (28.1690°, 28.1922°] | Exact all-aiming obstruction below and a continuous cover above |
| 1,200 adversarial proposals | All rounded inputs coverable at 30° | 885 certified eight-dimensional boxes and 315 full-corner tests |
| Unrestricted normalized shape subdivision | 1,284,582 finest-grid cells remain unresolved across three diameter cases | Exact interval tests and enumeration of triangle assignments |
| Lean | HexagonLights.certificate_cover, HexagonLights.hexagon_lights and HexagonLights.oblique_aperture | Conditional reduction from 64 affine sign certificates to coverage by actual polar lights |

**The 27-gon explicitly.** Take (2,0), (−3,−2), (−3,2) and the 24 points
`(−3t, ±(1+t+t(1−t)/4))` with `t=j/(10¹²·27³)`, j=0,…,11. Its 27 lamps of 180°/27 cannot cover the 4,787 rational target points specified by the witness grid. The range 6 through 26 still contains the unresolved first cases.

The smallest negative witness has integer coordinates under a common scaling. Its direct checker tests every clustered vertex at its actual location and considers every orientation of the three isolated lights. The range checker handles unbounded n by an angular-measure argument. The equiangular and negative results rely on external exact arithmetic and await independent review. [Proofs](PROOF.md) · [Experiment and source log](NOTES.md) · [Smallest polygon and witness grid](witness.json)

For an equiangular layout, represent the polygon by the three corner cuts of an equilateral triangle as in the proof. The certificate leaf gives six start directions in that triangle’s oblique coordinate basis. For three pairs near triangle corners, the analytic proof gives the two directions directly from each outgoing edge.

## Reproduction

From the repository root, run these jobs serially. Python 3 with the standard library suffices. The optional GNU C++17 backend uses two unsigned 128-bit limbs and speeds up graph traversal on the same integer masks. The replay runs controls, checks the finite ranges, checks the uniform tail starting at 110, and rechecks the smallest polygon from its literal grid. Use assertion-enabled Python.

    d=results/floodlights-hexagon
    s=.scratch/floodlights-hexagon
    mkdir -p "$s"
    lean/capped.sh -m 6G g++ -std=c++17 -O3 "$d/graph.cpp" -o "$s/graph"
    FLOOD_GRAPH="$s/graph" lean/capped.sh -m 6G python3 -B "$d/replay.py"
    (cd lean && ./capped.sh -m 6G lake env lean -j 2 ../results/floodlights-hexagon/Check.lean)

The columns of ranges.txt are first size, last size, R, L, Y, row phase, block length q, column phase and vertical shift. Both phases coincide and the shift is zero in every delivered range.

The full accelerated replay took 558 seconds on this machine and peaked at 698.4 MiB of resident memory. For the smallest polygon alone run verify.py without arguments, using the same environment. Omitting FLOOD_GRAPH selects the pure-Python traversal. The positive path can be replayed separately with replay.py positive. All three Lean theorems report only propext, Classical.choice and Quot.sound.

The partial global subdivision is separate. Each argument pair checks one part of a normalized domain. The four output counts are impossible, diameter cover, triangulation cover and unresolved.

    lean/capped.sh -m 6G g++ -std=c++17 -O3 "$d/shape.cpp" -o "$s/shape"
    lean/capped.sh -m 6G bash -c 'for i in 0 1 2; do for j in {0..63}; do "$1" "$i" "$j"; done; done' _ "$s/shape"

**Independent referee priorities**

1. Replay the smallest polygon from the literal integer rays. Check inclusive angular endpoints, the extreme-label test at every apex, and the contiguous-block search.
2. Audit the two parity budgets, phase averaging on the infinite tail, and blocks crossing the base in the accelerated finite checker.
3. Reconstruct the two equilateral parent triangles. Check the signed rotation, tetrahedral splits and strict inequality in every dark-side contradiction.
4. Recheck the aperture bracket on the fixed six vertices and the perturbation estimate in the doubled-triangle construction.

## Tool fixes after the cross-check

The parameterized polygon and uniform-tail commands returned success when the relaxation survived.
Both commands now preserve the printed outcome and return status 1 on survival and 0 on exclusion.
Regression coverage is in [test_cross_check.py](test_cross_check.py).

The cover decision uses integer masks and row and column budgets. The fuzz check compares it with exhaustive column choices on four-by-four graphs. The mesh generator uses trigonometry to propose integer rays, which the verifier then checks.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

The reference directory contains the seeded mask control. It compares the integer cover decision with exhaustive column choices.
