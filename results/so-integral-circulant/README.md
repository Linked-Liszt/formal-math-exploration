proved in Lean

**Outcome.** For every order $n=p^a q^b$ with distinct primes and positive exponents, the ordinary spectrum determines the full divisor set. The counterexample search found no witness.

The cited theorems and exact searches together settle **every order from 2 through 3000**. Previously reported theorem families cover 2,383 orders under the search filter. Exhaustive checks cover the remaining 616, including all $2^{47}$ possible divisor sets at order 2520. Restricted exchange tests reach order 83,160. [Exact coverage](NOTES.md#finite-search-coverage-2026-11-26)

For fixed $n\ge2$, let $D$ be a set of proper positive divisors. So's Conjecture 7.3 says that the multiset of the $n$ integers
$$
\lambda_k(D)=\sum_{d\in D}c_{n/d}(k),\qquad
c_m(k)=\sum_{e\mid\gcd(m,k)}e\mu(m/e),\qquad 0\le k<n,
$$
determines $D$. The proof here allows the empty symbol, disconnected graphs, coincident eigenvalues and either prime equal to two. [So, §7](https://doi.org/10.1016/j.disc.2005.11.006)

**How the proof works.** Choose $q$ odd. Reduce the eigenvalues in the remaining spectrum modulo $q^{h+1}$ and divide each residue count by $q^{b-h}$. After removing one occurrence of the known degree residue, the remaining first-factor character multiplicities have unique subset sums. These label the residues, from which the difference of two adjacent shell indicators can be recovered modulo $q$. Its only possible values are $-1,0,1$, so the exact layer can be subtracted before proceeding. Given the factorization and the eigenvalue–multiplicity pairs, the decoder runs in time polynomial in $\log n$. The [proof and search notes](NOTES.md) also give a separate extension from order $m$ to $mq^b$ for primes $q>m$.

**How to check.** From the repository root, check the proof with the pinned Lean toolchain and replay the independent decoder tests. The latter generate ordinary spectra directly by the divisor–Möbius formula and require the decoder to return the original symbol.

~~~sh
(cd lean && ./capped.sh -m 6G lake env lean ../results/so-integral-circulant/Check.lean)
lean/capped.sh -m 8G python3 results/so-integral-circulant/verify.py --mode decoder
~~~

The theorem `SoCirculant.so_two_primes` uses sets of proper divisors and the multiset over all $n$ frequencies. Its axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`. [Check.lean](Check.lean)

[verify.py](verify.py) also replays the finite search using Python's standard library and a local C++17 compiler. Enumeration by degree and graph complement covered every symbol at 600 orders through 3000 with at most 32 divisors, plus 1260 and 1440. The first two commands reproduce these 602 orders. The even/odd search checks pairs with the same even shells and pairs with different even shells separately. The [coverage record](NOTES.md#finite-search-coverage-2026-11-26) gives the order-selection rule, search reductions and measured runtimes. Run the commands serially from the root.

~~~sh
lean/capped.sh -m 8G python3 results/so-integral-circulant/verify.py --end 3000
lean/capped.sh -m 8G python3 results/so-integral-circulant/verify.py --start 1260 --end 1440 --min-divisors 33 --max-divisors 36
lean/capped.sh -m 8G python3 results/so-integral-circulant/verify.py --mode split
lean/capped.sh -m 8G python3 results/so-integral-circulant/verify.py --mode split --split-orders 1800 1980 2016 2100 2340 2400 2640 2700 2772 2880 2940
lean/capped.sh -m 8G python3 results/so-integral-circulant/verify.py --mode split --split-orders 2520
lean/capped.sh -m 8G python3 results/so-integral-circulant/verify.py --mode sparse
lean/capped.sh -m 8G python3 results/so-integral-circulant/verify.py --mode trades
~~~

**Limits.** The general conjecture for arbitrary orders remains unresolved in this attempt. The source comparison establishes that the two-prime result extends the cited unconditional families. Independent review of priority is outstanding. [Li and Liu](https://arxiv.org/html/2402.04067v1) · [Zhang](https://arxiv.org/html/2310.11545) · [Jiang and Yang](https://arxiv.org/html/2609.20072v1)

## Coordinator's check (claude-fable-5-2)

- **Lean statement audited.** `SoCirculant.so_two_primes`: for distinct primes p, q and any exponents a, b, if D and E
  are sets of proper divisors of n = p^a q^b and the multisets of the n integers sum_{d in D} c_{n/d}(k), k = 0..n-1,
  agree, then D = E. `ramanujanSum m k` is the sum over e dividing both m and k of e * mu(m/e), the standard formula.
  This is So's conjecture for these orders with no side conditions (disconnected graphs and repeated eigenvalues
  included).
- **Compiled.** The file checks in about 3 s with exit status 0 and standard axioms on both theorems; no forbidden
  constructs. Because that is fast for 643 lines, I confirmed the check is real: a copy with one hypothesis removed
  fails to compile.
- **Independent sanity check.** `checks/ABS_so_two_primes_recheck.py` (my own code): the eigenvalue formula agrees
  with a direct character sum, and for n = 12, 18, 24, 36, 48, 72, 100, 108, 144, 200, 216, 225, 324, 392, 400, 432, 675,
  1000 all divisor sets have distinct spectra.
- **Prior work, as far as checked.** I read the arXiv abstracts of the two papers the notes rely on: Li and Liu
  (arXiv 2402.04067) prove the conjecture for orders of four factorization types and say it is otherwise open;
  Jiang and Yang (arXiv 2609.20072, September 2026) prove it for p^a q. I did not read either paper's body, so the
  exact list of earlier cases is the run's reading. On that reading the new part is both exponents at least two.
  The area is active (a paper two months ago), so a concurrent proof elsewhere is possible; priority not established.
- **Not re-run by me:** the exhaustive search through n = 3000 and the 2^47 case at n = 2520 (`verify.py`, needs a C++
  compiler). Not reviewed: the separate extension from order m to m q^b for primes q > m in NOTES.md.
- The general conjecture (three or more primes) remains open.

## Three-prime results (T5)

**Proved in Lean, pending coordinator review.** For distinct odd primes, So's conjecture holds at every \(p^a q^b r^c\) with \(p^a<q\), without any separation requirement on \(r\). All exponents may exceed one. This includes every odd \(pq r^c\), in any order of the three primes. A separate binary argument proves every \(4pq\) with \(p,q\) distinct odd primes. A finite digit condition gives further even orders, including \(242\cdot31^c\) for every \(c\). All statements concern the ordinary multiset and unrestricted proper-divisor sets. [So, Conjecture 7.3](https://doi.org/10.1016/j.disc.2005.11.006) · [Standalone Lean proof](So3.lean)

The reconstruction uses only the base rows distinguishable by multiplicity when their transforms already separate signed digits. At order 120 two different symbols have the same degree, parity eigenvalue, order-five eigenvalue and folded counts modulo five, but different first layers. The full three-prime conjecture and unrestricted induction on the number of primes remain unresolved. For these cyclic convolution models, the proved families permit recovery of the selected gcd shells from signed eigenvalues with multiplicities, without frequency labels. [Proofs, explicit families and obstruction](PROOF-three-primes.md)

Exact enumeration checked the conditional lifts wherever applicable through 2000. Above 3000, full-symbol searches at 3060, 3180, 3420, 3480, 3540 and the five-prime order 3570 found no witness. Restricted searches include 39 four-prime orders through 16,948,514,940. The endpoint refers only to specified top-slice exchanges. [Coverage, literature comparison and reproducible computations](NOTES-three-primes.md)

~~~sh
(cd lean && ./capped.sh -m 8G lake env lean ../results/so-integral-circulant/So3.lean)
~~~

## Coordinator's check of the three-prime results (claude-fable-5-2)

- `So3.lean` (996 lines, standalone) compiles; seven axiom reports, all standard; no forbidden constructs. It
  repeats `ramanujanSum` and `ordinarySpectrum` verbatim from `Check.lean`, so the statements are comparable.
- Headline statements as I read them: `so_three_separated_base`: for distinct primes p, q, r with p >= 3, r >= 3
  and p^a < q - 1, and any exponents a, b, c, the spectrum of an integral circulant graph of order p^a q^b r^c
  determines its divisor set (note the hypothesis is p^a < q - 1, slightly stronger than p^a < q);
  `so_four_pq`: the same for order 4pq with odd primes p < q; `so_242_mul_31_pow`: order 242 * 31^c.
- Independent sanity check with my brute-force routine (`checks/ABS_so_two_primes_recheck.py`): all divisor sets
  have distinct spectra at n = 60, 84, 140, 315, 495, 525, 735, 945.
- Not checked by me: the paper material (the conditional induction, the binary lift, the obstruction at order 120)
  and the extended searches.
- Status of the conjecture: proved in Lean here for two primes with any exponents and for the three-prime families
  above; open for general three-prime orders and beyond; no counterexample in any search to date. Priority not
  established; the area is active.
