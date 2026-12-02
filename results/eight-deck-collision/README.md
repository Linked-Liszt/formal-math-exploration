> Minimality concerns fixed lengths at least eight. The 64-bit bucket count is a projection and the DONE count is not a pair count. The zero-difference input exposes a standalone consumer defect. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# The shortest binary eight-deck collision has length 67

**S(8) = 67 by exhaustive computation.** Exactly two unordered pairs collide at 67. One is displayed below. Complementing both words gives the other. All four words are palindromes.

```text
1000101011000100101100100011010100010101100010011010010001101010001
0110001001101000101100010101100010100011010100011010001011001000110
```

The k-deck counts the increasing index sets spelling each length-k binary pattern. S(k) is the least common length n ≥ k at which distinct words have the same deck. Equivalently one can require agreement through k, as in Dudík–Schulman, Definition 2. Their §4 gives upper bounds 81 and 131 at orders eight and nine. [Journal paper](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf)

**The shortest word distinct from its reversal with the same eight-deck has length 109. The nine-deck reversal minimum is also 109.** A word and its reversal can first differ only in an even degree, so these two searches coincide. Exactly two unordered reversal pairs occur there, related by complementation. One representative is

```text
1000110101010110001110001101010101100011010101010101010101100011100011010101010110001101010101011000111000110
```

The exhaustive searches establish the lower bounds by computation. The Lean kernel checks the displayed witnesses. Independent review of this run's exclusions is pending.

For an abstract binary deletion channel retaining eight symbols, an ideal observer with exact subsequence multiplicities can distinguish every input through length 66. At length 67 there are two ambiguous outputs and 2⁶⁷−2 distinct decks. Appending a common bit extends an ambiguity to every larger length.

## Reconstruction threshold

For positive n, let K(n) be the least k whose deck determines every word of length n. Padding and the lower-deck identity give K(n)=min{k : S(k)>n}. With the optional empty-word and zero-deck convention, K(0)=0. Both 67-bit pairs are separated by the nine-symbol pattern `000000001`.

| n inclusive | K(n) |
|---|---:|
| 1 | 1 |
| 2–3 | 2 |
| 4–6 | 3 |
| 7–11 | 4 |
| 12–15 | 5 |
| 16–29 | 6 |
| 30–47 | 7 |
| 48–66 | 8 |
| 67–72 | 9 |

## Checks and evidence

Run the commands from the repository root. The Python verifier took 0.34 s here. It checks every pair tabulated through order eight, both order-nine witnesses, the single-position moment counterexample and the recursive constructions. The Lean file checks explicit words by the recursive definition of a subsequence embedding.

```bash
r=results/eight-deck-collision
lean/capped.sh -m 6G python3 -B "$r/verify.py"
(cd lean && ./capped.sh -m 12G lake env lean ../results/eight-deck-collision/Check.lean)
bash "$r/replay.sh" .scratch/eight-deck-replay
```

[PROOF.md](PROOF.md) gives the cover and the reversal parity argument. [NOTES.md](NOTES.md) tabulates every minimal pair through order eight, the factorizations that found the witnesses, and the measured time, RAM and disk costs. [coverage.tsv](coverage.tsv) records each completed census row. The full replay uses one capped scope at a time, up to four workers and resumable disk checkpoints. Use a fresh directory for an independent replay.

**Unrestricted order nine.** The searches give 73 ≤ S(9) ≤ 109. The length-72 padded census admitted 537 signed differences and zero completions. I conjecture S(9)=109. At every earlier odd order through seven, every shortest pair is a reversal pair. The general ninth-order problem still allows pairs outside the reversal family.

## First checks for a cross-check

1. Reproduce the unrestricted signs at 64–67 from scratch, especially the 5,166 exact differences at 67. Check carry isolation, base-three recovery, endpoint orientation and bucket multiplicity.
2. Independently fill the common bits. Look for a lost sign in the homogeneous two-mark equations or a lost solution in the pivot elimination. Confirm that the four exceptional words give two distinct decks.
3. Check the reversal parity identity, the polynomial bounds on unassigned radii, symmetric middle-bit handling and all 243 endpoint-sign shards at the last negative lengths. Recount the explicit decks with the standalone Lean file.

## Tool fixes after the cross-check

The standalone difference reader accepted an all-dot row and emitted identical words as pairs.
Both stream modes now require a nonzero difference and return status 3 for an all-dot row.
Regression coverage is in [test_cross_check.py](test_cross_check.py).

Mirror completion ties two common sites only when both differences are zero. An unpaired common site has its own sign, on either side of the midpoint. Both elimination and reconstruction use these same sites. A final equality guard exits with status 3 before printing an identical pair. Arithmetic in the consumer is integral or modular.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

The executable reads signed difference rows and integer deck parameters. The reference directory contains its spelling and independent completion control.
