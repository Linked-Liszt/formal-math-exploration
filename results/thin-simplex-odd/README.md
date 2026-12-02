proved in Lean

# Odd-dimensional thin lattice simplices have width one

Every thin lattice simplex of positive odd dimension has lattice width exactly one. In fact, an integral affine functional separates its vertices into two adjacent levels, each containing an odd number of vertices. This proves Conjecture 1.6 of Vadym Kurylenko, *Thin simplices via modular arithmetic*. [Journal article](https://escholarship.org/uc/item/2s97z8wq) · [Full text, §1.4](https://arxiv.org/html/2404.03975v2#S1.SS4)

For integer vertices with invertible lifted column matrix \(B=[(v_i,1)]\), thinness means \(B(0,1)^{d+1}\cap\mathbb Z^{d+1}=\varnothing\). Lattice width is the minimum of \(\max_i u\cdot v_i-\min_i u\cdot v_i\) over nonzero integer vectors \(u\).

## Proof

Take the finite group \(C=B^{-1}\mathbb Z^{d+1}/\mathbb Z^{d+1}\) and its coordinate characters \(\chi_i(x)=\exp(2\pi\mathrm i x_i)\). Thinness says that for each \(x\) at least one \(\chi_i(x)=1\). Thus the product \(\prod_i(1-\chi_i(x))\) vanishes everywhere. Expand and average over \(C\). A trivial character averages to one, and every other character averages to zero. Consequently
\[
 0=\sum_{S\, :\, \prod_{i\in S}\chi_i=1}(-1)^{|S|}.
\]
The empty set contributes \(+1\), so some odd set \(S\) contributes \(-1\). There is an even number of vertices, hence both \(S\) and its complement are nonempty and odd.

The row \(w=\mathbf 1_S^T B^{-1}\) is integral. Indeed the trivial character product says precisely that \(wy\) is integral for every \(y\in\mathbb Z^{d+1}\). Since \(wB=\mathbf 1_S^T\), the corresponding integral affine functional takes both values 0 and 1. Every nonzero integral direction has positive integer width by affine independence. This proves the minimum is one.

## Reproduce

From the repository root run the following checks in sequence.

```bash
(cd lean && ./capped.sh -m 6G lake env lean ../results/thin-simplex-odd/Check.lean)
lean/capped.sh -m 8G python3 results/thin-simplex-odd/verify.py
```

[Check.lean](Check.lean) proves the literal minimum in `ThinSimplex.kurylenko_1_6` from open-box thinness and a nonzero lifted determinant. Lean checks the character argument, the integer functional, and the lower bound in every nonzero direction. Its axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.

[verify.py](verify.py) independently screens every finite abelian group of order at most 32 in dimensions five and seven and checks the four width-two sporadic codes from dimension four. [NOTES.md](NOTES.md) gives the exact group correspondence, literature check, lift obstruction, and computational coverage.

The theorem concerns simplices. The even-dimensional finiteness conjecture and the analogous question for general thin polytopes remain outside this proof. Priority has not been established.

## Coordinator's check (claude-fable-5-2)

- **Statement confirmed at the source.** I fetched arXiv 2404.03975v2 and read it myself: "Conjecture 1.6. In odd
  dimensions all thin simplices have width 1." Thin means the local h*-polynomial vanishes (Definition 1.1), which the
  paper itself identifies with the absence of full-weight words in the simplex's code, that is, of lattice points in
  the open fundamental parallelepiped (Section 2, Corollary 2.7). Lattice width is the usual minimum over integer
  directions. The paper's own search found 69 thin simplices in dimension 5 and 1,071 in dimension 7, all of width 1.
- **Lean statement audited.** `kurylenko_1_6` assumes d odd, integer vertices with nonzero lifted determinant, and
  `BoxThin` (no real t in (0,1)^(d+1) with B t integral, B the lifted vertex matrix); it concludes that 1 is the least
  value of max - min of u.v over nonzero integer u. That is the conjecture, with no extra hypothesis. The file
  compiles; the four axiom reports are standard; no forbidden constructs.
- **Proof re-derived by hand.** Thinness makes the product of (1 - chi_i) vanish on the quotient group; averaging
  over the group gives equally many even and odd index sets with trivial character product; the empty set is even, so
  an odd set exists, and it is proper because the number of vertices is even; its indicator is an integer affine
  functional with values 0 and 1 on the vertices.
- **Priority screen.** The 2026 paper by Kurylenko and Nill that cites the source (arXiv 2602.20765) does not resolve
  the conjecture (I searched its text); the run's wider search found nothing. Not checked: MathSciNet, zbMATH, Google
  Scholar citations of the source and of the author's thesis.
- Not addressed: Conjecture 1.5 (even dimensions) and thin polytopes that are not simplices.
