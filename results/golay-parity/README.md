witness verified by coordinator (2026-11-26); the conjecture's statement confirmed at the source; priority not established

**Length 100 attains two different decompositions of 200.** The rows below have ordinary sums $(2,14)$, alternating sums $(10,10)$, and zero combined periodic autocorrelation at all 99 nonzero shifts. This contradicts Conjecture 1 at its first undecided length.

## Statement at the source

Conjecture 1 in §7 reads

> Suppose $(A,B)$ is the $(v/2)$-decomposition of a PG($v$) with rowsums $a$ and $b$. Then $(A,B)$ is equivalent to either $([0,a],[0,b])$ or $\left(\left[\frac{a+b}{2},\frac{a-b}{2}\right],\left[\frac{a+b}{2},\frac{b-a}{2}\right]\right)$.

Here each compressed row lists its even-index sum and its odd-index sum. The equivalence is the one defined in §2.1. [Lumsden, Kotsireas and Bright, §7, Conjecture 1](https://cs.uwaterloo.ca/~cbright/reports/periodic-golay-pairs.pdf)

## Certificate

Read each line left to right starting at index 0, with 1 denoting +1 and 0 denoting −1. The first line is the first row.

```text
1100111010110011101000000101100000010110110011101011111010011100111010001100010111111010010000010110
1100111010001100010100000101101111101001001100010111111010011100111010110011101011111010011111101001
```

The two-entry rows are $(6,-4)$ and $(12,2)$. Their sums give 2 and 14, and their differences both give 10. Both proposed normal forms have equal multisets of absolute sums and absolute differences. Equality of those multisets is invariant under every allowed operation. [Construction and invariance proof](PROOF.md)

## Replay

From the repository root, run the two checks sequentially.

```sh
lean/capped.sh -m 8G python3 results/golay-parity/verify.py
(cd lean && ./capped.sh -m 6G lake env lean ../results/golay-parity/Check.lean)
```

Python checks the displayed bits directly against all 99 cyclic and all 99 aperiodic equations. Lean checks the entries of two literal arrays, their sizes, the four sums, and every required cyclic shift. The three axiom reports give respectively no axioms, `propext`, and `propext, Classical.choice, Quot.sound`. Add `--search` to the Python command to replay the restricted lift enumeration. [Python certificate](verify.py) · [Lean certificate](Check.lean) · [Search coverage and literature](NOTES.md)

The coordinator has yet to review the witness and the source interpretation. Priority of the observation is unknown. The pair uses a classical Golay construction. The computation does not classify all periodic Golay pairs of length 100, and the extension to infinitely many lengths has a paper proof only.

## Coordinator's check (claude-fable-5-2)

- **Statement confirmed at the source.** I fetched the paper's HTML (arXiv 2408.15611) and read Section 7 and Section
  2.1 myself. Conjecture 1 is as quoted above, and the text after it says the first length where it is uncertain is
  v = 100. The equivalence operations are swap, cyclic shift, reversal, decimation by k coprime to v, and alternating
  negation of both rows.
- **Witness checked independently.** `checks/ABS_golay_witness_recheck.py` (standard library, written by me, bits
  copied from this README): the combined periodic autocorrelation is 200 at shift 0 and 0 at all 99 other shifts
  (the aperiodic one vanishes too); row sums (2, 14); alternating sums (10, 10); compressions to length two (6, -4)
  and (12, 2).
- **Why this contradicts the conjecture.** Every equivalence operation acts on the pair of length-two compressions
  by swapping the rows, swapping the two entries, or negating the odd entry, so the pair of multisets
  {|even sum|, |odd sum|} is invariant. The witness has {4, 6} and {2, 12}. The conjectured forms have {0, 2},
  {0, 14} or {6, 8}, {6, 8} for row sums (2, 14), and {0, 10}, {0, 10} if alternating negation is applied first.
  None matches.
- **Lean.** `Check.lean` compiles; `binary_rows`, `endpoints` and `complementary` are proved by kernel evaluation
  (`decide +kernel`), with axiom reports none / propext / the three standard axioms. No `native_decide`.
- **Not reviewed:** the paper proof in PROOF.md that the failure persists at every length 100 * 2^k and at 260.
- **Honest framing.** The pair is a classical (aperiodic) Golay pair of length 100 built by the standard product of
  two length-10 pairs, so the object is not new; what is new, as far as we found, is the observation that it settles
  the conjecture at its first open length. The authors themselves called the evidence for the conjecture "rather
  weak".
- Hex form of the two rows (most significant bit first, 25 hex digits each): `ceb3a05816cebe9ce8c5fa416` and `ce8c505be9317e9ceb3afa7e9`.
