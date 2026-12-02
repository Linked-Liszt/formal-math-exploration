2026-11-30. Read the queue, lead, existing results and reviews. The previous hexagon triangulation test is incomplete even in a neighborhood of the regular hexagon. The large-n referee graph test bounds the two cluster budgets using n/2 lamps, leaving room to use the exact cluster sizes.

The 1995 scan, p. 155, §4 gives Q4 explicitly. Its preceding paragraph discusses k=45 and Figure 5 before the restriction to one lamp per vertex. I checked the scan and searched “O'Rourke Shermer Streinu Q4 convex hexagon six vertex floodlights 30 degrees counterexample 45 Ismailescu arXiv”, and checked the local mathlib and AI-lab catalogues. No external resolution of H6 appeared in this check. The earlier referees' broader citation checks are recorded in their reviews. [1995 original](https://www.cccg.ca/proceedings/1995/Paper26.pdf) · [2008 four-light result](https://doi.org/10.1007/s10998-008-8177-3)

The first 1,200-proposal run used the existing continuous-aiming branch-and-bound with a 150,000-node cutoff. The first cyclic-pentagon generator accidentally passed integer hundredths of radians directly to sine and cosine. It produced 183 rejected inputs in that family. I corrected the generator and repeated all six families with an independent aiming search and exact positive checks. The early run supplied no negative conclusion.

For equiangular shapes, aiming only at successive multiples of 30° from the outgoing edge left 22 of 401 numerical tests unresolved, including regular as a positive control. I introduced intermediate rational directions in the equilateral basis. A weighted half-plane test then gave certificates on a longest-edge subdivision of the parameter tetrahedron. The exact checker replays 1,520 leaves, independent of the numerical search. The general Lean reduction checked with only propext, Classical.choice and Quot.sound.

### Adversarial hexagon inputs

The corrected experiment used seed 181991 and 200 proposals per family. The first family truncated a corner of the exact 31.803° pentagon (cycling over all five corners) at a relative distance log-uniform from 10⁻⁴ to 10⁻⁰·³⁵. The second used the same truncation on a pentagon with sorted random circle angles. The third independently cut both sides at all three corners of a triangle with varying altitude and skew. The fourth used the five-point large-polygon shape and split its lower anchor on the quadratic arc, with t between 10⁻⁵ and 10⁻⁰·⁸. The fifth compressed three prior numerical hard hexagons vertically. The sixth perturbed both coordinates of all six vertices of those hard hexagons by up to 0.024. The exact stored inputs are the similarity-normalized vertices rounded to integers with the first edge of length 10⁸; extremely small edges are retained. Counts are proposals and need not represent distinct shapes.

The second aiming search used trial apertures 27°, 28.5°, 29.5° and 29.94°, 57 candidate start offsets at a vertex, and a finite sample cover followed by clipping and insertion of missed points. It hit its search limit on three shapes; cyclic relabeling or reflection gave exact positive boxes for all three. All 1,200 rounded inputs now have exact positive checks. The samples that reached the corners of the parameter domain were not used to extrapolate coverage between boxes.

| Family | Full-dimensional boxes | Full corner at center |
|---|---:|---:|
| Extremal pentagon truncated | 200 | 0 |
| Cyclic pentagon truncated | 186 | 14 |
| Triangle with three doubled corners | 99 | 101 |
| Scaled-down large-n family | 200 | 0 |
| Compressed prior hard hexagons | 0 | 200 |
| Perturbed prior hard hexagons | 200 | 0 |

For the 885 boxes, the independent-coordinate radii in first-edge units are 0.001 (808 cases), 0.0001 (71) and 0.00001 (6). The remaining 315 inputs pass the exact full-corner test. The doubled-corner theorem in PROOF.md applies throughout a separate continuous family and does not depend on these trials.

The general eight-parameter subdivision used only analytic aiming rules that can be tested across broad boxes; the narrower numerical neighborhoods are a separate computation. In the order impossible / two diameter lamps / triangulation / unresolved, the counts in 8⁸ grid-index units were:

| Lower-chain vertices | Impossible | Diameter | Triangulation | Open cells |
|---:|---:|---:|---:|---:|
| 0 | 16,568,013 | 65,536 | 61 | 143,606 |
| 1 | 16,306,138 | 3,022 | 873 | 467,183 |
| 2 | 16,096,863 | 3,060 | 3,500 | 673,793 |

Each root includes out-of-order, nonconvex and over-diameter assignments. Cells sharing a face overlap there. These counts are not fractions of the population of valid shapes. The first test is the diameter cover and can certify boxes that also contain no valid shape. There are 1,284,582 unresolved cell indices. The shape computation checkpointed after each of 64 prefixes per root.

### Large polygons and the limits of the search

I first tested a single ray per angular step on the five-point family. Exact site checks excluded all placements at 45 using 907 targets. Moving the grid and the three singleton sites improved this. I then used q consecutive target directions per cluster light and divided the graph at the base line. The latter preserves the possibility of one paid block crossing the line on each axis. Observer-window subproblems were checkpointed during the finer searches. All claimed sizes are replayed from scratch; a cached success is never required by the public checker.

Exploratory comparisons included 3,120 four-site trials at n=6 through 31, with variable cluster allocations and a symmetric pair of singleton lamps. None of the q=1,2 grids refuted a cover. Another 15,000 q=1 trials varied the three singleton sites, grid offsets and budgets at n=22 through 31. No negative certificate surfaced there. A feasible grid relaxation is compatible with failure of the continuous illumination problem. Limited-conflict SAT trials on denser grids produced both feasible sampled models and timeout/unknown results. Neither outcome entered a proof.

The uniform tail uses three phase classes, six unordered phase pairs, anchor cap 24 and singleton aperture at most π/110. The finite intervals below 110 use the smaller interval endpoint to upper-bound angles and the larger endpoint to upper-bound lamp counts. This is why a single entry in ranges.txt can certify several consecutive sizes. The smallest stored example also has a direct finite-point replay that checks the separation at every actual cluster vertex without translating lamps.

The previous 28.1749° numerical input (seed 1 in the three inherited hard hexagons) also gave an exact unrestricted lower bound. At a trial 28.17° a floating-point orientation subdivision produced 14,708 dark points in 265,633 boxes. After rounding onto the integer polygon scale, the complete set excluded tangent 0.5355 in 1,332,775 exact aiming-tree nodes. A second pass retained a missed point wherever no previously selected point already ruled out that branch, and rechecked the reduced subset. The stored upper aiming was proposed at 28.19°, widened slightly on both sides and checked by exact clipping. The printed optimizer estimate is independent of the certified bracket.

A follow-up search on 2026-11-30 for “equiangular hexagon” with vertex floodlights, and a separate arXiv query for six equal lights, returned the earlier problem and related illumination models. I found no matching theorem for the equiangular six-light case. Fraiji's Chapter 6 uses the inscribed-angle identity on cocircular polygons; an equiangular hexagon can have unequal lengths and need not be cocircular. The rotating-rays literature studies edge-based directions. I make no priority claim. [Fraiji thesis](https://hdl.handle.net/10393/8455) · [Rotating-rays paper](https://arxiv.org/abs/2304.11429)

The initial 1,520-leaf equiangular tree was simplified by trying existing aiming templates at other leaves and ancestors. The delivered, independently replayable tree has 636 leaves and 127 distinct six-light templates. Each leaf is rechecked over its entire parameter tetrahedron.

Four additional independent runs of the inherited adaptive hexagon hill-climber used seeds 7811 through 7814, 400 mutations per seed, alternating initialization modes and a 55,000-box aiming budget. The returned floating scores ranged from 26.2330° to 26.4891°. Budget exhaustion is handled heuristically by that driver. These scores serve only as search diagnostics.

The O’Rourke-style singleton/cluster coordinate choices used in the finite exclusions have rational entries. Search-time trigonometry proposes grid directions but cannot accept a false witness: separation, interiority, mask membership, and graph exclusion are checked again in integers or rationals. In the literal witness replay even the proposed grid and polygon are read as integers. No claim that the smallest example found is the first failing size follows from any of these searches.

The final finite frontier search tested nine grids per size at n=22,23,24,25,26 with four through eight consecutive direction indices per cluster lamp. All 45 relaxations survived. Among successful cases, n=28 used an eight-index grid: an early seven-index test on the same geometry survived. The finer test checkpointed independent blocks of isolated-lamp windows and excluded them all. The 27-gon needs only four-index blocks and 4,787 targets. The bounds at 27 and 28 are separate computations; failure at one size was never extrapolated to the other.

The final from-scratch accelerated replay passed in 557.97 seconds with peak RSS of 715,120 KiB. It checked the reduced six-light obstruction with 2,847 points and 918,555 search nodes, as well as the full positive and negative certificate sets. The standard-library graph traversal also reproduced the 39-gon exclusion on 623 targets.

- Tool cross-check. Both commands now preserve the printed outcome and return status 1 on survival and 0 on exclusion.

- The cover decision uses integer masks and row and column budgets.

### Round-three reference intake

The reference directory contains the seeded mask control. It compares the integer cover decision with exhaustive column choices.

Reference library function count 0 → 0. The fuzz script is a standalone test driver.
