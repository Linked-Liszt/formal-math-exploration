> Gordon already tabulated 13 rare shifts and Grünbaum–Moore printed a qualifying pair in 1995. The trace bound concerns a length progression and uses squared Hellinger distance. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# 1. Five cyclic almost difference sets excluded by exact search

**A 54-slot mask with 21 open slots cannot have overlap 7 at four nonzero shifts and 8 at the other 49.** The next four dashed cells in Gordon’s table also have no solution. These are exhaustive computational exclusions pending independent review. The tables and searches use ordered differences modulo v. [Gordon, §IV, Figure 1](https://arxiv.org/html/2408.16721v3#S4.F1)

| Period v | Open slots k | Low overlap | Shifts at low | High overlap | Shifts at high |
|---:|---:|---:|---:|---:|---:|
| 54 | 21 | 7 | 4 | 8 | 49 |
| 54 | 27 | 13 | 40 | 14 | 13 |
| 55 | 24 | 10 | 42 | 11 | 12 |
| 55 | 25 | 11 | 48 | 12 | 6 |
| 55 | 26 | 12 | 52 | 13 | 2 |

At period 54, the alternating character fixes the possible even/odd populations. Matching the two half-profiles leaves 14,829 candidate row pairs for k=21 before their relative rotations are tested. An independent binary linear-system search covers 314,834,944 candidate vectors at k=21 and agrees on nonexistence. At k=27 the corresponding counts are 408, 30,229 and 335,189 for larger-row weights 14, 15 and 16. At period 55, the binary Fourier norm equation allows exhaustive generation of candidate masks in each exceptional-shift orbit. There are 14,880, 153 and 3 such orbits, respectively. The (54,27) exclusion has 13 shifts at the rarer level, exceeding the previous largest value of 12 reported among exclusions in Gordon’s §IV. The full covers and arithmetic are in [PROOF.md](PROOF.md), with one completion record per chunk in [ads.log](ads.log).

The (54,21) cell is the first *dashed cell in Gordon’s figure*, ordered by v and then k up to complement. I found no earlier resolution of these five cases in the sources checked on 2026-11-29. ELEDIA’s small 1D construction table has no entry at 54 or 55. Machina Mathematica’s subsequent list begins at period 57. For a coded chopper these exclusions rule out the specified two sidelobe levels at the given duty cycles, including the complementary duty cycles. [ELEDIA small-period table](https://www.eledia.org/eledia-unitn/1d-almost-difference-sets-with-n/) · [Machina Mathematica](https://lean.up.railway.app/)

# 2. Six gaps attain the circular trace lower-bound exponent

Take **x=(4,6,5,2,0,1)** and **y=(4,1,0,2,5,6)**. They are permutations and belong to distinct rotation orbits. For every ordered list of at most five offsets, summing the product of the shifted entries over all six origins gives the same integer. The first five offsets all zero followed by a one distinguish them at degree six, with sums 51,278 and 51,038. [Check.lean](Check.lean) proves the matching, the reflection identity and the distinct rotation orbits.

Adding m zeros to each gap gives two six-one strings of length N=6m+24. At fixed deletion probability strictly between zero and one, distinguishing this family with success 2/3 takes **Ω(N⁶/log⁶ N)** circular traces by the published Lemma 33. This matches the constant-sparse upper exponent up to logarithms. The ITCS paper prints an order-four permutation pair. **A qualifying pair already appears in polynomial form in Deng–Moody §5.** Their intermediate factors Q₁,Q₂ have coefficient vectors (5,10,12,9,4,2) and (4,9,12,10,5,2). Both pass the exact verifier. Their headline weight vectors in (5.1) have different multisets. I found no earlier application of the qualifying factors to the circular trace lower bound. The Lean proof covers the finite witness. The statistical implication uses the paper. [ITCS 2026, §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.30/LIPIcs.ITCS.2026.30.html) · [Deng–Moody, §5](https://doi.org/10.4153/CMB-2011-106-5)

# 3. Complete period-32 homometry census

The largest fiber contains **24 bracelets**. Exactly two profiles attain it at weight 12, and their complements give exactly two at weight 20. Among all 67,159,050 bracelets at all weights, there are 9,056,996 profiles shared by two or more bracelets. Here a bracelet identifies translations and reflections, and each profile includes the weight. For periodic diffraction, any of the 24 listed motifs has the same ideal intensities as every other one in its fiber.

[census.txt](census.txt) gives one line per nonempty (weight k, fiber size r, number of profiles) bin, followed at each weight by one maximum fiber of decimal masks. Bit j denotes an occupied site at j. Read the row for 32−k when k>16. Lean certifies the weight, directed profiles and dihedral inequivalence of the 24 listed motifs at weight 12. The upper bound comes from the computation. The checker tests every row total by Burnside, verifies each listed example by all 32 directed overlaps and checks the six-point row by independent enumeration. Priority for the full census remains uncertain. [Jedrzejewski–Johnson](https://arxiv.org/abs/1304.6608) · [Jedrzejewski 2024](https://link.springer.com/chapter/10.1007/978-3-031-60638-0_6)

## Reproduction

From the repository root, run these sequentially. The first command checks witnesses, totals and search-log coverage in a few seconds. The second rebuilds the four C++20 verification programs, runs positive controls and replays the exclusions and census in several minutes on this machine. Completed chunks are reusable in the specified scratch directory. Use a fresh directory for a fresh replay.

```sh
r=results/cyclic-masks-and-correlations
lean/capped.sh -m 6G python3 "$r/verify.py"
PYTHONDONTWRITEBYTECODE=1 lean/capped.sh -m 6G python3 "$r/replay.py" --scratch ".scratch/cyclic-masks-and-correlations/replay"
(cd lean && ./capped.sh -m 12G lake env lean "../$r/Check.lean")
```

## Independent cross-check checks

1. Re-derive the parity populations at 54 and the small-character rotation normalization at 55. Test the zero-norm branch and reproduce the chunk counts.
2. Check the directed offset convention, freedom to distinguish reflections, and hypotheses of Lemma 33. Run the standalone Lean file.
3. Independently group the period-32 bracelets by directed profiles and check the two size-24 fibers at weight 12. Check Wild’s underlying data and the 2024 multiplet tables before making a priority claim.
