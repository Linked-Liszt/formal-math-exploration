> Arkhipov announced the upper bound in 2008. Lean proves the sharp real multiset bound. The characterization of a rival by reflection about the real mean uses a paper argument. [Independent cross-check](CROSSCHECK.md)

proved in Lean

# Sixteen entries have at most one other realization

**The maximum is two, over both the integers and the reals.** Given one realization with mean μ, its only possible distinct partner is obtained by replacing every entry x with 2μ − x. An analyst with one solution can therefore test a single candidate for ambiguity.

The data consist of the 120 sums of two distinct **positions**, with all multiplicities retained. Gordon, Fraenkel and Straus left the maximum at sixteen between two and three in §5, pp. 193–194. Fomin's Question 2.5(a) asks whether any power of two greater than eight admits three solutions. Sixteen is the first such case. [1962 paper](https://msp.org/pjm/1962/12-1/pjm-v12-n1-p17-p.pdf) · [Fomin, §2](https://arxiv.org/html/1709.06046#S2)

**Prior result.** Aleksandr Arkhipov's 2008 MIT SPUR abstract explicitly announces the two-preimage upper bound whenever the cardinality has the form 2ᵏ with k even. This work supplies a standalone proof and Lean certificate for sixteen. The eight-entry classification is reproduced on paper. The case of larger odd exponents lies outside the certificate. [MIT abstract, p. 1](https://math.mit.edu/documents/spur/SPURAbstracts2008.pdf) · [MIT prize record](https://math.mit.edu/research/undergraduate/spur/rogers-prize.html)

**Sharpness.** One multiset contains one 0, ten 2s and five 4s. The other contains five 1s, ten 3s and one 5. Both give ten 2s, fifty 4s, fifty 6s and ten 8s as their pair sums.

## Reproduce

From the repository root:

```sh
lean/capped.sh -m 6G python3 results/pair-sums-sixteen/verify.py
(cd lean && ./capped.sh -m 12G lake env lean ../results/pair-sums-sixteen/Check.lean)
```

The Lean theorems `PairSumsSixteen.no_third_real` and `PairSumsSixteen.two_real` give the upper and lower bounds on actual multisets. Both checked with only `propext`, `Classical.choice` and `Quot.sound`. The exact Python checks independently reconstruct every preimage of the tested decks, including multiplicities. [Check.lean](Check.lean) · [verify.py](verify.py) · [Proof and eight-entry classification](PROOF.md) · [Literature and search coverage](NOTES.md)

## cross-check checks

- Read the definition of `pairSums` and the statements of `no_third_real` and `two_real`. Rerun the axiom checks.
- Check the reversal sign from the five roots at 1, and the finite integer encoding used to transport real triples.
- Compare the 2008 abstract against the historical attribution in Fomin. For the separate eight-entry calculation, check the leading cubic coefficient and its specialization at coincident fourth moments.
