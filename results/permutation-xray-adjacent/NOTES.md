# T2a

Read §3 of Bebeacua, Mansour, Postnikov and Severini, including the degeneracy table, Proposition 3.1 and the conjecture immediately following the table. Their coordinates are numbered from 1 and our bin indices from 0. The authors count permutations with multiplicity, including an inverse as a separate realization when it is distinct. [Author's paper](https://math.mit.edu/~apost/papers/xray.pdf) · [arXiv](https://arxiv.org/abs/math/0506334)

## Exact census

Each entry counts singleton fibers according to the length of their **longest** run. Each such fiber corresponds to one permutation.

| Order | Length 1 | Length 2 | Length 3 | Length 4 |
|---:|---:|---:|---:|---:|
| 5 | 18 | 2 | 0 | 0 |
| 6 | 42 | 7 | 0 | 0 |
| 7 | 90 | 24 | 0 | 0 |
| 8 | 206 | 71 | 0 | 0 |
| 9 | 465 | 198 | 2 | 0 |
| 10 | 1063 | 536 | 9 | 0 |
| 11 | 2409 | 1432 | 34 | 0 |
| 12 | 5514 | 3728 | 111 | 0 |
| 13 | 12544 | 9645 | 334 | 2 |
| 14 | 28624 | 24662 | 951 | 11 |

Orders 1–4 have maximum 1. Thus through order 14 the exact maximum jumps at 5, 9 and 13. The first length-four example suggested the construction in PROOF.md. Independent constrained searches also found one realization of its prescribed histogram for each m from 1 through 7. The proof applies without an order cutoff. The full order-14 histogram took about 90 seconds on this machine.

## Other §3 claims

- Direct enumeration confirms the three displayed order-7 permutations have the reported X-ray and fiber size three. The simple permutation 531642 has the reported X-ray and fiber size six. The pair at order 8 has the stated common X-ray with longest run two.
- Proposition 3.1 prints the conclusion about the outer permutation π although the proof concerns its inflation σ. Literally π=21 has a singleton X-ray even if one inflates it with the non-involution 231. For the intended conclusion δ(x(σ))>1, transposing **one** non-involutive square block suffices regardless of the outer permutation. This keeps its local antidiagonals, hence also its translated global antidiagonals. In particular a second non-involutive block is unnecessary for ordinary uniqueness. The proof also asserts that σ is not an involution in case (1). The inflation 21[231,312] is an involution: its two off-diagonal blocks are transposes. These wording issues leave the intended sufficient condition valid.
- The stated order-eight converse example is valid, and the converse already fails at order four: 2341 and 4123 share 0102010. Even if a pair related by inversion is excluded, 23541 and 24513 at order five share the sorted bins (1,3,4,6,6) and are not inverses. The paper gives an order range where the converse fails, without proving that eight is a minimum.
- No new claim about the binary-X-ray realizability conjecture was investigated. Search terms included the original title, “Proposition 3.1”, “adjacent nonzero coordinates”, unique/involution, counterexample, arXiv and Lean. Returned follow-ups concerned binary X-rays or different projections. Local mathlib and the AI-lab catalogue gave no corresponding proof. This is a targeted search, not a certification of priority. [Binary follow-up](https://arxiv.org/abs/2608.01442) · [Related question on two X-rays](https://mathoverflow.net/questions/312982/x-rays-of-permutations)

Run `lean/capped.sh -m 8G python3 results/permutation-xray-adjacent/verify.py` from the repository root for the census through 12, direct checks of the cited finite examples, and tests of the construction. Add `--extended` for the full table through 14.
