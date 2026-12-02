# P6 research notes

## Statement and literature screen

The exact target belongs to the project. XDF-01 asks for distinct unsigned reciprocal lines, two cutoffs and centring applied at the first allowed harmonic. LAU-02 originally asked whether the equal-cutoff answer was 1/Σ. Its coordinator review and the prior proof §§1–6 establish the prime-power exception, the fixed-rotation law at equal cutoffs, the finite search and the small-tolerance proximity result. The prior referee explicitly computed 601 twin hits for P at (100,150), demonstrating failure of the 578-hit equal-cutoff acceptance rule. Read on 2026-11-28. XDF-01, LAU-02, [earlier proof](../laue-wrong-orientation/PROOF.md), [coordinator caveat](../laue-wrong-orientation/README.md), [referee report](../laue-wrong-orientation/CROSSCHECK.md).

Primary experimental comparison, consulted 2026-11-28. LaueMatching §3 describes the multiple-occurrence filter over orientation space and refinement of a correlation score. Section 4 reports a 7–30 keV beam, a 2048² array of 200 µm pixels, and a detector roughly 500 mm above the sample. Table 1 includes offsets and tilts. Section 4 also describes shared indices in a nickel twin pattern and a simulation with dropped peaks. The present square is centered, horizontal and ideal. Its 510 mm distance, decimal lattice parameters and two indexing cutoffs are illustrative inputs. The experimental correlation score and the score studied here use different information. [Sharma et al., §§3–4 and Table 1](https://journals.iucr.org/j/issues/2026/02/00/yr5159/index.html).

Background consulted 2026-11-28. Morawiec's review concerns orientation indexing from diffraction geometry, including matching methods. Its DOI page could not be opened in this session; the author-hosted version surfaced in search. Baake treats the coincidence problem for lattices, including cubic examples, and Glied and Baake compare similarity and coincidence rotation groups. Morgan et al.'s abstract tests solutions against the indexing expected from a random orientation. The corresponding statements concern orientation algorithms, lattice intersections or random baselines. None of the material inspected established the two-cutoff sharp maximum here. [Morawiec, review](https://doi.org/10.1107/S2053273320012802), [Baake, abstract](https://arxiv.org/abs/math/0605222), [Glied and Baake, abstract](https://arxiv.org/abs/0808.0109), [Morgan et al., abstract](https://arxiv.org/abs/2610.35572).

Brief screen on 2026-11-28 using topic-only queries for Laue indexing, wrong orientations, cubic coincidences, two cutoffs, uniqueness, citing work and Lean formalization. The search returned LaueMatching and earlier dictionary branch-and-bound indexing, including a simulation-chosen threshold. A full citation graph was not available. A local text search of the AI-lab catalogue and mathlib for Laue orientation/indexing returned no corresponding theorem. The prior local Laue formalizations concern different questions. This screen does not establish priority. [Dictionary branch-and-bound study](https://pmc.ncbi.nlm.nih.gov/articles/PMC9533744/), catalogue.

## Checks and limitations

- The shell search retains 2,988 sorted quaternion keys on the joint source and target envelopes. Both inverse choices are scored. A fresh all-frame fallback started from zero also checks the twin-excluded maxima for M=3,6,8 at M′=2M in all three series. The code tests the limiting law against the twin envelope on odd indices below 150 and at the half-overlap and saturation breakpoints. The inequality for arbitrary indices is proved in PROOF.md.
- The two energies enter the exact physical witness test. For upper bounds an enlarged detector and the necessary cap on first-allowed energy allow pruning without solving a polynomial root problem. Four twin relatives suffice only after permitting cubic reparametrization of the candidate frame. Nine genuine visible lines at the explicitly specified correct pose show that the exact thresholds can be reached. No estimate of how often this pose quality occurs is supplied.
- Early scans of rational poses found lower bounds only. With M=11 a Σ5 competitor, sending both (3,1,±1) to (1,3,±1), saturates the count even for nickel. With M=50 the higher Al witness first appeared during box refinement. The checker retains every unresolved box's count as an upper bound. An angular grid sampled at its centers would not justify the maxima.
- Angular errors here are on reciprocal **lines**, not on detector pixels or outgoing scattering angles. Detector distortion, mosaic spread, strain, multiple grains, structure-factor weights, efficiencies and calibration errors would need an expanded forward model. Silicon uses F centring throughout. The extra diamond absences could change attainable witness counts in real silicon.
- Standalone Lean ran under the 8 GiB cap with no build. The four headline theorems report only propext, Classical.choice and Quot.sound. The explicit F(3,4) line lists are audited against the height convention in the paper proof. All other numerical table values, including all twin-excluded maxima and the physical cases, rest on Python and the paper exhaustion argument.

## Complete two-cutoff tables

Each cell is B/U, respectively the largest score outside cubic symmetry and the largest score outside cubic symmetry and all twins. The column multiplier is applied to M and rounded down for M′. At M=1 the first two columns therefore use the same cutoff. A passing score requires adding b+1 to the relevant numerator. Dividing that passing score by the list size gives the guaranteed genuine detection fraction at each tabulated ratio. Empty lists have no passing fraction. The last row of each series is the additional (100,150) calculation.

### P spherical list

| M | List size | 1× | 1.5× | 2× | 3× | 4× |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 1/1 | 1/1 | 3/3 | 3/3 | 3/3 |
| 2 | 9 | 5/5 | 5/5 | 5/5 | 5/5 | 5/5 |
| 3 | 13 | 5/5 | 5/5 | 5/5 | 7/5 | 7/5 |
| 4 | 13 | 5/5 | 5/5 | 5/5 | 7/5 | 7/5 |
| 5 | 25 | 10/5 | 10/5 | 13/9 | 13/9 | 16/9 |
| 6 | 37 | 13/7 | 16/7 | 16/9 | 19/9 | 19/9 |
| 7 | 37 | 13/7 | 16/9 | 16/9 | 19/9 | 22/9 |
| 8 | 37 | 13/7 | 16/9 | 16/9 | 19/9 | 22/9 |
| 9 | 49 | 19/11 | 19/11 | 22/11 | 25/13 | 25/13 |
| 10 | 61 | 19/13 | 19/13 | 22/13 | 25/15 | 25/15 |
| 11 | 73 | 25/17 | 25/17 | 28/17 | 31/19 | 31/19 |
| 12 | 73 | 25/17 | 28/17 | 28/17 | 31/19 | 37/19 |
| 13 | 85 | 25/17 | 28/17 | 28/19 | 31/19 | 37/25 |
| 14 | 109 | 37/25 | 40/25 | 43/27 | 43/27 | 58/33 |
| 15 | 109 | 37/25 | 40/25 | 43/27 | 49/27 | 58/33 |
| 16 | 109 | 37/25 | 40/25 | 43/27 | 49/27 | 58/33 |
| 17 | 133 | 49/25 | 52/27 | 55/27 | 61/33 | 70/33 |
| 18 | 145 | 55/25 | 58/27 | 58/27 | 73/33 | 73/33 |
| 19 | 157 | 55/29 | 58/31 | 58/31 | 73/37 | 73/41 |
| 20 | 157 | 55/29 | 58/31 | 58/31 | 73/37 | 73/41 |
| 21 | 181 | 61/37 | 64/39 | 64/39 | 79/45 | 88/49 |
| 22 | 193 | 61/37 | 64/39 | 64/39 | 79/45 | 88/49 |
| 23 | 193 | 61/37 | 64/39 | 70/39 | 79/45 | 100/49 |
| 24 | 193 | 61/37 | 64/39 | 70/39 | 79/45 | 100/49 |
| 25 | 205 | 61/41 | 64/41 | 70/47 | 79/51 | 106/51 |
| 26 | 241 | 79/53 | 82/53 | 88/59 | 97/63 | 124/63 |
| 27 | 253 | 85/53 | 85/53 | 100/59 | 109/63 | 127/63 |
| 28 | 253 | 85/53 | 85/53 | 100/59 | 109/63 | 127/63 |
| 29 | 289 | 103/65 | 103/65 | 118/71 | 127/75 | 145/75 |
| 30 | 313 | 109/69 | 115/69 | 124/75 | 145/79 | 163/79 |
| 31 | 313 | 109/69 | 115/69 | 124/75 | 145/79 | 163/79 |
| 32 | 313 | 109/69 | 115/69 | 124/75 | 145/79 | 175/89 |
| 33 | 337 | 115/69 | 121/69 | 130/75 | 157/79 | 181/89 |
| 34 | 361 | 115/77 | 121/83 | 130/83 | 157/87 | 181/97 |
| 35 | 385 | 127/81 | 133/87 | 142/87 | 169/91 | 193/101 |
| 36 | 385 | 127/81 | 142/87 | 142/87 | 169/91 | 193/101 |
| 37 | 397 | 127/81 | 142/87 | 142/87 | 169/91 | 193/101 |
| 38 | 433 | 145/81 | 160/87 | 160/91 | 187/91 | 211/109 |
| 39 | 433 | 145/81 | 160/87 | 160/91 | 199/91 | 223/109 |
| 40 | 433 | 145/81 | 160/87 | 160/91 | 199/91 | 223/109 |
| 41 | 481 | 169/97 | 184/103 | 193/107 | 223/107 | 256/125 |
| 42 | 505 | 175/97 | 190/103 | 199/107 | 241/117 | 262/125 |
| 43 | 517 | 175/97 | 190/103 | 199/107 | 241/117 | 274/125 |
| 44 | 517 | 175/97 | 190/103 | 199/107 | 241/117 | 274/125 |
| 45 | 541 | 187/101 | 196/107 | 217/111 | 247/121 | 280/129 |
| 46 | 565 | 187/109 | 196/115 | 217/119 | 247/129 | 280/137 |
| 47 | 565 | 187/109 | 196/115 | 217/119 | 247/129 | 280/137 |
| 48 | 565 | 187/109 | 196/115 | 217/119 | 247/129 | 298/137 |
| 49 | 589 | 187/117 | 196/123 | 217/127 | 247/137 | 298/145 |
| 50 | 625 | 205/129 | 214/133 | 241/133 | 265/151 | 328/151 |
| 100 | 1729 | — | 601/363 | — | — | — |

### I spherical list

| M | List size | 1× | 1.5× | 2× | 3× | 4× |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 |
| 2 | 6 | 3/1 | 3/1 | 3/2 | 3/3 | 3/3 |
| 3 | 6 | 3/1 | 3/2 | 3/3 | 3/3 | 3/3 |
| 4 | 9 | 5/5 | 5/5 | 5/5 | 5/5 | 5/5 |
| 5 | 9 | 5/5 | 5/5 | 5/5 | 5/5 | 6/5 |
| 6 | 21 | 6/6 | 6/6 | 6/6 | 9/6 | 9/6 |
| 7 | 21 | 6/6 | 6/6 | 6/6 | 9/6 | 9/6 |
| 8 | 21 | 6/6 | 6/6 | 6/6 | 9/6 | 9/6 |
| 9 | 21 | 6/6 | 6/6 | 9/6 | 9/6 | 12/6 |
| 10 | 33 | 7/7 | 7/7 | 9/9 | 9/9 | 12/9 |
| 11 | 33 | 7/7 | 7/7 | 9/9 | 9/9 | 12/9 |
| 12 | 37 | 7/7 | 10/7 | 10/9 | 13/9 | 13/9 |
| 13 | 37 | 7/7 | 10/7 | 10/9 | 13/9 | 13/13 |
| 14 | 61 | 19/15 | 22/15 | 22/15 | 25/15 | 34/21 |
| 15 | 61 | 19/15 | 22/15 | 22/15 | 25/15 | 34/21 |
| 16 | 61 | 19/15 | 22/15 | 22/15 | 25/15 | 34/21 |
| 17 | 61 | 19/15 | 22/15 | 22/15 | 25/21 | 34/21 |
| 18 | 73 | 25/15 | 25/15 | 28/15 | 37/21 | 37/21 |
| 19 | 73 | 25/15 | 25/15 | 28/15 | 37/21 | 37/21 |
| 20 | 85 | 31/17 | 31/17 | 34/17 | 43/23 | 43/23 |
| 21 | 85 | 31/17 | 31/17 | 34/17 | 43/23 | 43/23 |
| 22 | 97 | 31/17 | 31/17 | 34/17 | 43/23 | 43/23 |
| 23 | 97 | 31/17 | 31/17 | 34/17 | 43/23 | 55/23 |
| 24 | 97 | 31/17 | 34/17 | 34/17 | 43/23 | 55/23 |
| 25 | 97 | 31/17 | 34/17 | 34/23 | 43/23 | 55/25 |
| 26 | 133 | 49/29 | 52/29 | 52/35 | 61/35 | 73/37 |
| 27 | 133 | 49/29 | 52/29 | 61/35 | 61/35 | 76/37 |
| 28 | 133 | 49/29 | 52/29 | 61/35 | 61/35 | 76/37 |
| 29 | 133 | 49/29 | 52/29 | 61/35 | 61/35 | 76/37 |
| 30 | 157 | 55/33 | 58/33 | 67/39 | 79/39 | 82/41 |
| 31 | 157 | 55/33 | 58/33 | 67/39 | 79/39 | 82/41 |
| 32 | 157 | 55/33 | 58/33 | 67/39 | 79/39 | 94/41 |
| 33 | 157 | 55/33 | 58/33 | 67/39 | 79/39 | 94/41 |
| 34 | 181 | 55/41 | 58/47 | 67/47 | 79/49 | 94/49 |
| 35 | 181 | 55/41 | 58/47 | 67/47 | 79/49 | 94/49 |
| 36 | 193 | 61/45 | 70/51 | 70/51 | 85/53 | 97/53 |
| 37 | 193 | 61/45 | 70/51 | 70/51 | 85/53 | 97/53 |
| 38 | 229 | 79/45 | 88/51 | 88/51 | 103/53 | 115/61 |
| 39 | 229 | 79/45 | 88/51 | 88/51 | 103/53 | 115/61 |
| 40 | 229 | 79/45 | 88/51 | 88/51 | 103/53 | 115/61 |
| 41 | 229 | 79/45 | 88/51 | 88/51 | 103/53 | 124/61 |
| 42 | 253 | 85/45 | 94/51 | 94/51 | 121/53 | 130/61 |
| 43 | 253 | 85/45 | 94/51 | 94/51 | 121/53 | 130/61 |
| 44 | 265 | 91/49 | 100/55 | 100/55 | 127/57 | 136/65 |
| 45 | 265 | 91/49 | 100/55 | 112/55 | 127/57 | 142/65 |
| 46 | 289 | 91/57 | 100/63 | 112/63 | 127/65 | 142/73 |
| 47 | 289 | 91/57 | 100/63 | 112/63 | 127/65 | 142/73 |
| 48 | 289 | 91/57 | 100/63 | 112/63 | 127/65 | 142/73 |
| 49 | 289 | 91/57 | 100/63 | 112/63 | 127/65 | 142/73 |
| 50 | 325 | 109/69 | 118/69 | 130/71 | 145/79 | 172/79 |
| 100 | 889 | — | 310/189 | — | — | — |

### F spherical list

| M | List size | 1× | 1.5× | 2× | 3× | 4× |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 |
| 2 | 0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 |
| 3 | 4 | 1/1 | 1/1 | 1/1 | 1/1 | 1/1 |
| 4 | 7 | 2/2 | 2/2 | 3/3 | 3/3 | 3/3 |
| 5 | 7 | 2/2 | 2/2 | 3/3 | 3/3 | 3/3 |
| 6 | 7 | 2/2 | 3/3 | 3/3 | 3/3 | 3/3 |
| 7 | 7 | 2/2 | 3/3 | 3/3 | 3/3 | 4/3 |
| 8 | 13 | 5/5 | 5/5 | 5/5 | 5/5 | 7/5 |
| 9 | 13 | 5/5 | 5/5 | 5/5 | 7/5 | 10/5 |
| 10 | 13 | 5/5 | 5/5 | 5/5 | 7/5 | 10/5 |
| 11 | 25 | 10/5 | 10/5 | 10/5 | 13/5 | 16/5 |
| 12 | 25 | 10/5 | 10/5 | 10/5 | 16/5 | 16/5 |
| 13 | 25 | 10/5 | 10/5 | 10/5 | 16/5 | 16/5 |
| 14 | 25 | 10/5 | 10/5 | 13/5 | 16/5 | 16/5 |
| 15 | 25 | 10/5 | 10/5 | 13/5 | 16/5 | 16/5 |
| 16 | 25 | 10/5 | 10/5 | 13/5 | 16/5 | 16/5 |
| 17 | 25 | 10/5 | 10/5 | 13/5 | 16/5 | 16/5 |
| 18 | 25 | 10/5 | 13/5 | 16/5 | 16/5 | 19/6 |
| 19 | 37 | 10/9 | 13/9 | 16/9 | 16/9 | 19/13 |
| 20 | 49 | 16/11 | 19/11 | 22/11 | 22/11 | 25/15 |
| 21 | 49 | 16/11 | 19/11 | 22/11 | 22/11 | 25/15 |
| 22 | 49 | 16/11 | 19/11 | 22/11 | 22/11 | 25/15 |
| 23 | 49 | 16/11 | 19/11 | 22/11 | 22/11 | 25/15 |
| 24 | 61 | 19/15 | 25/15 | 25/15 | 28/15 | 28/19 |
| 25 | 61 | 19/15 | 25/15 | 25/15 | 28/19 | 34/21 |
| 26 | 61 | 19/15 | 25/15 | 25/15 | 28/19 | 34/21 |
| 27 | 73 | 25/15 | 28/15 | 28/15 | 31/19 | 37/21 |
| 28 | 73 | 25/15 | 28/15 | 28/15 | 31/19 | 37/21 |
| 29 | 73 | 25/15 | 28/15 | 28/15 | 31/19 | 37/21 |
| 30 | 73 | 25/15 | 28/15 | 28/15 | 31/19 | 37/21 |
| 31 | 73 | 25/15 | 28/15 | 28/15 | 31/19 | 37/21 |
| 32 | 73 | 25/15 | 28/15 | 28/15 | 31/19 | 37/21 |
| 33 | 73 | 25/15 | 28/15 | 28/15 | 37/19 | 37/21 |
| 34 | 73 | 25/15 | 28/15 | 28/15 | 37/21 | 37/21 |
| 35 | 97 | 37/19 | 40/19 | 40/19 | 49/25 | 49/25 |
| 36 | 109 | 43/23 | 43/23 | 46/23 | 52/29 | 52/29 |
| 37 | 109 | 43/23 | 43/23 | 46/23 | 52/29 | 52/29 |
| 38 | 109 | 43/23 | 43/23 | 46/27 | 52/29 | 52/29 |
| 39 | 109 | 43/23 | 43/23 | 46/27 | 52/29 | 52/29 |
| 40 | 121 | 43/25 | 43/25 | 46/29 | 52/31 | 52/31 |
| 41 | 121 | 43/25 | 43/25 | 46/29 | 52/31 | 52/31 |
| 42 | 121 | 43/25 | 43/25 | 46/29 | 52/31 | 52/31 |
| 43 | 133 | 43/25 | 43/25 | 46/29 | 52/31 | 64/31 |
| 44 | 133 | 43/25 | 43/25 | 46/29 | 52/31 | 64/31 |
| 45 | 133 | 43/25 | 43/25 | 46/29 | 52/31 | 70/31 |
| 46 | 133 | 43/25 | 43/25 | 46/29 | 52/31 | 70/31 |
| 47 | 133 | 43/25 | 43/25 | 46/29 | 52/31 | 70/31 |
| 48 | 133 | 43/25 | 46/25 | 46/29 | 52/31 | 70/31 |
| 49 | 133 | 43/25 | 46/25 | 46/29 | 52/31 | 70/31 |
| 50 | 133 | 43/25 | 46/29 | 52/31 | 52/31 | 70/37 |
| 100 | 433 | — | 139/89 | — | — | — |
