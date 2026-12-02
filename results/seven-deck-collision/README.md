> The fixed-length qualification starts at seven. Shorter words have empty seven-decks. All six pairs at length 48 are reversals. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# The shortest binary seven-deck collision has length 48

**Computer-assisted result, pending independent referee review.** All binary words of each length from 7 through 47 have different seven-decks. At length 48 there are exactly six unordered colliding pairs, on twelve distinct words. One pair consists of the following word and its reversal.

```text
100011001100010011010010001100110001011000100110
011001000110100011001100010010110010001100110001
```

For a binary word of length n ≥ k, its k-deck records, for every length-k pattern, how many strictly increasing k-tuples of positions spell that pattern. S(k) is the least n admitting a collision between distinct words. Reversal can produce a different word. The tabulated values for k through six are 2, 4, 7, 12, 16 and 30. The published upper bound for k = 7 is 50. [OEIS A335892](https://oeis.org/A335892) · [Dudík and Schulman, §4](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf)

The census reproduced all six previous thresholds. At length 30 it found four two-element six-deck classes and no larger class, giving 1,073,741,820 distinct six-decks. A single seven-bit pattern, `0000001`, separates both members of each class. [Chrisnata et al., Table 1](https://doi.org/10.3934/amc.2021032)

## Reproduce

Run from the repository root. The default witness check takes under a second. The full single-process Python replay took 5.21 seconds and 420 MiB peak RSS here. Give it a fresh checkpoint directory for an independent run. An interrupted run resumes at the first unfinished length.

```sh
r=results/seven-deck-collision
lean/capped.sh -m 6G python3 "$r/verify.py"
lean/capped.sh -m 6G python3 "$r/verify.py" --self-test
lean/capped.sh -m 6G python3 "$r/verify.py" --all .scratch/seven-deck-collision/referee
lean/capped.sh -m 6G python3 "$r/verify.py" --census 48 7
lean/capped.sh -m 6G python3 "$r/verify.py" --reversals 48 7
(cd lean && ./capped.sh -m 12G lake env lean ../results/seven-deck-collision/Check.lean)
```

[PROOF.md](PROOF.md) gives the coverage argument for the lower bound. [NOTES.md](NOTES.md) records per-length counts, all four six-deck classes and the later-literature search. [SevenDeck.witness48](Check.lean) proves in the Lean kernel that the displayed word has length 48, differs from its reversal and has the same occurrence count as its reversal for every length-seven pattern. Minimality and the class counts depend on the exhaustive Python computation.

For data consisting of counts of ordered seven-symbol records with their positions discarded, length 47 is the last universally identifiable length. Appending a common symbol to the exhibited words supplies ambiguous data at every greater length. This applies to that abstract binary measurement model.

## First checks for a cross-check

1. Check the two fractional-binomial integrality tests, including the half-integer at position zero, and the proof of common-end cancellation.
2. Replay all lengths in a new directory and compare the intermediate counts for 30, 47 and 48. Audit the common-bit linear equations and the absence of carries in fractional residue extraction.
3. Check the witness against the recursive embedding count in Lean and the four length-30 separations against the Python verifier.
