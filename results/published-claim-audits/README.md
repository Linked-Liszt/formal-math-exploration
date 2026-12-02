> The sign of the hexagon witness changes under the authors’ response convention. The corrected Radon count of 937,440 concerns minimum-size designs and was already in the note added in proof. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Three finite-claim audits and one passing control

The hexagon formula has a one-factor error. Correcting it gives a conditional electrical equivalence on all seven terminals. For two cyclic signals of length three, the first three moments generically determine exactly two real mixture classes. The eight-point binary Radon count is 937,440, as Grinberg already recorded in a note added in proof. The arguments await independent review.

## 1. Binary X-ray designs on labelled points

Count the minimum sets of affine lines that determine every rational-valued function on N=2ᵈ points from its line sums. The structure criterion is Grinberg's. Every component consists of an odd cycle with trees attached. Dusad §7 asks for a closed count. Writing T=z exp(T), our answer is

    N! [zᴺ] exp(−T/2) ((1+T)/(1−T))^(1/4).

[PROOF.md](PROOF.md) gives an explicit finite factorial sum as well. The table counts actual subsets of the lines, with labels fixed. [Grinberg](https://arxiv.org/abs/1907.04200) · [Dusad, Tables 2–4 and §7](https://arxiv.org/html/2512.12215v1)

| Dimension d | Points | Minimal injective sets |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 2 | 0 |
| 2 | 4 | 12 |
| 3 | 8 | 937440 |
| 4 | 16 | 984014621487058560 |
| 5 | 32 | 68171780328628907889579091738202447457246658560 |
| 6 | 64 | 1535334373801719337810719531290958520448604383290698489658669311868353748956901691951765414802533862951074138161152 |

**Which number was wrong?** Grinberg's 2012 chapter p. 119 gives 937,438 admissible and 2,170,667 inadmissible. Its own p. 120 corrects the admissible count to 937,440. The corrected complement is 2,170,665 out of 3,108,105. Grinberg–Orhon reproduce the correction by hand. Dusad's Table 4 agrees at eight points, and its sixteen-point total and rounded thirty-two-point total both pass. The audit supplies an independent closed enumeration and exact integers through dimension six. [Chapter](https://doi.org/10.1007/978-88-470-1947-8_8) · [Grinberg–Orhon, §1 and final count](https://arxiv.org/pdf/1907.00280)

**A separate error at sixteen points.** Dusad §4.6 and Table 3 give 66,036,668,364,226,560 for cycle type {3,3}. This counts each pair of triangles twice. The correct subtotal is **33,018,334,182,113,280**: choose the two disjoint unordered triples in binom(16,3)binom(13,3)/2 ways and attach a forest rooted at the six vertices in 6·16⁹ ways. The verifier also sums over the size of the component containing label 1. The published grand total is correct. [Dusad, worked example and Table 3](https://arxiv.org/html/2512.12215v1#S4)

[Radon verifier](radon/verify.py) checks four and eight points by exhaustive edge-subset search with rank pruning. For sixteen it counts every rank-increasing sequence of edges with multiplicity by grouping identical kernel types. A direct pass through all sixteen-edge subsets would require over 31 quintillion iterations. The decomposition gives a simple design test for this finite measurement model.

## 2. The punctured-disk hexagon move

Alexandr, Burks, Chepuri and Commins conjecture a conditional move in §5.2, Conjecture 3. Their candidate is the rational map on printed pp. 24–25, Appendix A. A terminal on the puncture participates in the full response. The test compares both weighted Laplacian Schur complements in the order hub, mid-left, mid-right, top-left, top-right, bottom-left, bottom-right. [Four-author typeset preprint](https://arxiv.org/pdf/1812.01517#page=24)

**Minimal positive rational witness.** Set i=2 and every other lower-case conductance to 1. All 17 printed outputs are positive, with minimum 1/52. The top-left/top-right response entry changes from −1/19 to −27461/528580. This witness minimizes the maximum height of the input rationals, taking the height of a reduced positive fraction as the larger of numerator and denominator. At height one the all-ones input passes. One changed edge is also minimal relative to that input.

**Correction.** The last term of γ should be **ghjkℓq** in place of **ghijkℓq**. With that deletion, all 49 entries agree whenever the transformed conductances are positive. Two 2×2 hidden blocks prove the identity symbolically. The corrected map lets one transfer the boundary edge across the network while preserving every terminal measurement. [Proof](PROOF.md#2-hexagon-identity)

The rim in clockwise order from upper left has weights j,k,ℓ,g,h,i. Its spokes to the hub are d,e,f,a,b,c in that order. The leads from top left, top right, bottom right and bottom left have weights o,p,m,n. The lower-case drawing joins the bottom ports by q. The upper-case drawing capitalizes all common edges and joins the top ports by Q. [Hexagon verifier](hexagon/verify.py) transcribes all formulas, evaluates the printed and repaired maps, and eliminates the four hidden vertices by exact fractions. Across 100 seeded integer inputs from {1,2,3}, 92 had all-positive outputs under each map; 27 passed as printed and all 92 passed after correction. Two additional deterministic fixtures cover all ones and the witness. The draft and the four-author typeset copy both have the extra i. [Earlier draft, pp. 26–27](https://www-users.cse.umn.edu/~reiner/REU/AlexandrBurksCommins2018.pdf)

## 3. Two cyclic signals of length three

Bandeira et al., §4.4.2, Conjecture 4.9, predict generic finite-list recovery at equality and generic uniqueness under strict inequality. The following sentence separately predicts uniqueness at equality. At K=2, p=3 the available seven real coordinates equal the seven parameters. For unknown positive mixture weights and real signals, moments of degrees one through three have **exactly two generic real orbits** under component exchange and independent cyclic shifts. The numbered conjecture passes this case. The subsequent expectation fails. For p=1,2 the corresponding generic counts are both one. [Conjecture and following paragraph](https://arxiv.org/html/1712.10163#S4.SS4.SSS2)

| Weight | Signal in mixture 1 | Signal in mixture 2 |
|---:|---|---|
| 8/9 | (0,1,3) | (0,3,1) |
| 1/9 | (1,7,3) | (1,3,7) |

[Alignment verifier](alignment/verify.py) compares all 39 ordered entries and checks inequivalence. This fixture lies in the nondegenerate set used in the proof. After recovering component means, weights and Fourier magnitudes, the last complex constraint intersects two circles. Their two intersections explain why exact data can leave a second mixture even with unlimited observations. The proof covers the moment map through degree three; individual exceptional fibres can have other sizes.

## 4. Passing control from FPR

Conca, Edidin, Hering and Vinzant, Theorem 1.1, predict that 4M−4 generic complex intensity measurements suffice in dimension M. At (M,N)=(2,4), the frame e₁,e₂,e₁+e₂,e₁+i e₂ gives determinant −4 on Hermitian matrices. This proves injectivity for every signal at this frame and on a nonempty Zariski-open set of frames. An all-real spanning frame used as a negative control gives determinant zero and an explicit collision. This is a known passing case. [Primary source, Theorem 1.1](https://webhomes.maths.ed.ac.uk/~mhering/Frames.pdf) · [Phase verifier](phase/verify.py)

## Reproduce

From the repository root, the four exact checks together take about two seconds on the audit machine. Each item also runs by itself.

```sh
lean/capped.sh -m 6G python3 results/published-claim-audits/verify.py
(cd lean && ./capped.sh -m 12G lake env lean ../results/published-claim-audits/Check.lean)
```

[Check.lean](Check.lean) kernel-checks the four-point determinant count, the recurrence evaluations at eight and sixteen points, and six identities connecting the hexagon polynomials to the hidden blocks. The Lean theorems are `fourPointBases`, `countsAtEightAndSixteen`, `upperBlockPolynomials`, and `lowerBlockPolynomials` in namespace `PublishedClaimAudits`. The printed axioms are subsets of propext, Classical.choice and Quot.sound. The general proofs are on paper. [Research notes and scope](NOTES.md)

**Independent referee priorities**

1. Compare both graphs and the last γ term against printed pp. 24–25, then recompute the positive witness and both block scalings.
2. Check the alignment paper's equality wording and the nonempty genericity condition for the two-circle proof.
3. Check the 2012 note added in proof, the forest multiplicity, and the coverage of the sixteen-point edge search.
