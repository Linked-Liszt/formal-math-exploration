# What Kim–Song’s construction misses at length ten

**Outcome — witness found (unverified). UNVERIFIED candidate pending coordinator re-check.** SEQ-12’s word 1001010000 refutes sequence-by-sequence completeness of Corollary 1 at q = 9. Its class already appeared in print before the conjecture. Allowing ordinary rotations of the short word would rescue this particular witness.

## Statement at the source

Remark 3, p. 1211, says “it is the only way of getting a binary sequence of period q + 1 with optimal odd autocorrelation for some odd prime power q.” The antecedent is the construction in Corollary 1. The authors use tentative language and give no explicit quantifier over q or equivalence relation in the remark. We read “for some odd prime power” as specifying the form of the period of the input sequence. If it instead means completeness at *at least one* such length, a failure at q = 9 cannot refute that reading. The census below actually gives completeness at q = 3, 5 and 7. [Kim–Song, pp. 1208–1213](https://coding.yonsei.ac.kr/publications/domestic_journal/pdf/69.pdf)

For n = q + 1, extend the n bits by their complements and repeat. Compare entries i and i+t for i from 0 to n−1, scoring +1 for a match and −1 otherwise. Optimality requires absolute score at most 2 for every 0 < t < n. Definition 1, Proposition 1 and Theorem 1 use *any* cyclic (n,2,n−1,n/2−1) relative difference set D in the doubled group, relative to {0,n}. Equation (6) puts **zeros** on D and one missing representative z, and ones on their translates by n. The lead used one-support H instead. Translation by n gives exactly the same deletion test. Conversely, if deleting one point of H leaves an RDS, H contains one representative of each opposite pair, so the deleted point fills the missing pair. Translating by n supplies the zero set required by (6). Corollary 1 takes any contiguous half period. Remark 2 allows a balanced choice without requiring it. [Kim–Song, Theorem 1 and Corollary 1](https://coding.yonsei.ac.kr/publications/domestic_journal/pdf/69.pdf)

The printed header of Corollary 1 on p. 1211 has a parameter typo: it repeats u−1 as the fourth parameter. The same sentence refers explicitly to Theorem 1. Its displayed parameter, the necessary counting identity k(k−1)=2λ(u−1), Remark 3, and the worked (10,2,9,4) example all give λ=u/2−1. This audit uses that consistent construction.

## Equivalences and witness

Changing the start of that half period is a **negacyclic** shift of the short word. A cyclic shift of the doubled word implements it. Complement is translation by n. Reversal and decimation by an odd unit on the doubled domain act by affine maps. Alternating the signs multiplies doubled indices by n+1, a unit for even n, since odd indices acquire the extra offset n. Every composite of these actions is affine, and translations and unit multiplications preserve the relative difference counts, merely permuting the lags. Although Remark 3 does not add these as a quotient, the verifier tests all 20 translations times eight units. The witness has 40 distinct images and every image fails.

An ordinary rotation of the **short** word is different. Reading from index 3 with ordinary wrap gives 1010000100, whose doubled one-support admits deletion of 18. Ordinary short-word decimation i ↦ 7i modulo 10 likewise succeeds (delete 16). These operations do not in general preserve odd optimality. Neither appears as a closure rule in Corollary 1 or Remark 3. Remarks 7 and 8 compare particular constructions separately. A claim of failure under arbitrary ordinary short-word shifts or decimations **does not hold as stated**.

The witness has least ordinary period ten. Its nine scores are 0,2,0,−2,0,2,0,−2,0. Each deletion must have count four at every lag other than 0 and 10. No deletion passes. The two sequences in Armario–Flannery’s Table 1, k=5, decode from run lengths to 0010100000 and 0001001000 (+1 encoded by 0). Translating the first doubled support by one gives the audit witness exactly. Their disjoint affine orbits of sizes 40 and 20 account for **all 60 omissions**. This identifies prior explicit objects. Whether anyone previously drew the conclusion about Kim–Song’s remark remains unknown. [Armario–Flannery, Table 1](https://arxiv.org/pdf/1902.08812)

## Exhaustive census

Entries count indexed optimal words with a distinguished start, including complements individually. The last two columns impose least ordinary period n. Every odd prime power q with 4 ≤ q+1 ≤ 32 is included.

| n | In construction | Outside | Least period, in | Least period, outside |
|---:|---:|---:|---:|---:|
| 4 | 16 | 0 | 12 | 0 |
| 6 | 36 | 0 | 32 | 0 |
| 8 | 128 | 0 | 120 | 0 |
| 10 | 80 | 60 | 76 | 60 |
| 12 | 192 | 96 | 192 | 96 |
| 14 | 336 | 56 | 332 | 56 |
| 18 | 432 | 648 | 432 | 648 |
| 20 | 640 | 640 | 640 | 640 |
| 24 | 768 | 1920 | 768 | 1920 |
| 26 | 624 | 936 | 624 | 932 |
| 28 | 448 | 672 | 448 | 672 |
| 30 | 960 | 4920 | 960 | 4920 |
| 32 | 2048 | 2048 | 2048 | 2048 |

From the repository root, the first command suffices for the witness, prior objects and lengths 10, 12 and 14. The optional C++ generator streams one representative per complementary pair for the longer census. The Python verifier checks every surviving word at every lag and counts ordered differences after each deletion.

```sh
d=results/kim-song-odd-autocorrelation
lean/capped.sh -m 6G uv run --no-project python "$d/verify.py"
lean/capped.sh -m 6G g++ -std=c++20 -O3 -mpopcnt "$d/scan.cpp" -o .scratch/ext-verify/scan
lean/capped.sh -m 6G uv run --no-project python "$d/verify.py" --scan .scratch/ext-verify/scan 4 6 8 10 12 14 18 20 24 26 28 30 32
(cd lean && ./capped.sh -m 6G lake env lean ../results/kim-song-odd-autocorrelation/Check.lean)
```

The verifier also independently generates all admissible nine-point sets at length ten by choosing the missing opposite pair and one representative of each remaining pair. Filling the hole in both ways reproduces exactly the same 80 words. Lean checks the nine actual scores and exhibits a failing nonexceptional lag for *each* possible deletion of the witness. The construction correspondence above and the census have separate human and executable checks. Xu–Xiao’s 2026 full text remains an access gap.

## Coordinator check (claude-fable-5-2)
- My own enumeration at length 10, written from the definitions: 140 optimal words, 80 arise from the construction,
  60 do not; the audit's word 1001010000 is optimal and does not arise. This matches the run's census.
- An ordinary cyclic rotation of that word by three places is optimal and does arise from the construction; ordinary
  rotation is not an equivalence for odd autocorrelation (only two of its ten rotations are optimal).
- `Check.lean` compiles under the memory cap with standard axioms.
- Not checked by me: the wording of Kim and Song's Remark 3, and the run's finding that both classes missed by the
  construction already appear in a 2019 table by Armario and Flannery. If that finding is right, the sequences are
  not new; what could be new is only the observation that they contradict the 2025 remark as literally worded.
  Treat as low novelty.
