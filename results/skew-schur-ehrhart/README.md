no witness in searched range

# Real roots of skew Schur Ehrhart numerators

**Outcome.** All 1,080,392 feasible triples with \(|\lambda|\le18\) and \(1\le k\le8\) passed an exact root count. A separate symbolic proof establishes the conjecture for the following families, with arbitrary row lengths.

| Alphabet size \(k\) | Maximum number of nonempty rows per connected component |
|---|---:|
| 1–2 | Unrestricted |
| 3 | 5 |
| 4 | 4 |
| 5 | 3 |
| 6–12 | 2 |

For any fixed \(k\ge2\), there is also a product proof when every nonempty column has height \(k-1\) or \(k\). This includes connected shapes with arbitrarily many rows. Disjoint unions of straight shapes satisfy the conjecture for every feasible \(k\).

## Conjecture at the source

> For skew shapes \(\lambda/\mu\) and \(k\geq1,\) the \(h^*\)-polynomial of \(n\mapsto|\mathrm{SSYT}(n\lambda/n\mu,k)|\) is real-rooted.

The alphabet is \(\{1,\ldots,k\}\). For a feasible shape, let \(d=\deg f\) for this count \(f\). The numerator is \(H(t)=(1-t)^{d+1}\sum_{n\ge0}f(n)t^n\). The source cites Brenti for straight shapes and reports evidence for \(|\lambda|\le8,k\le4\). Its wording omits feasibility. A column taller than \(k\) gives the exceptional count sequence \(1,0,0,\ldots\), for which there is no such \(d\). [SymCat conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjSkewSchurHStar) · [Numerator convention](https://www.symmetricfunctions.com/polytopes.htm#hStarPolynomial)

## Verification

From the repository root, run these sequentially.

```sh
mkdir -p .scratch/skew-schur
lean/capped.sh -m 8G env TMPDIR="$PWD/.scratch/skew-schur" uv run --with python-flint python -B results/skew-schur-ehrhart/verify.py
(cd lean && ./capped.sh -m 6G lake env lean ../results/skew-schur-ehrhart/Check.lean)
```

[verify.py](verify.py) accepts `--only search` or `--only proof`. The search checks individual diagrams. The proof enumerates the relative orders of row endpoints and certifies alternating signs at rational points for entire unbounded sets of endpoint gaps. [PROOF.md](PROOF.md) gives the argument and a short four-point certificate for two rows and three letters. [NOTES.md](NOTES.md) gives coverage, runtimes and the literature check.

[Check.lean](Check.lean) proves that the explicitly defined numerator, scaled by four, splits over \(\mathbb R\) for the connected two-row, three-letter case with positive overhangs. The tableau-to-determinant identity, the other endpoint cases, the larger symbolic families, and product closure are justified in the written proof. The general conjecture and priority of the family results remain unestablished.
