paper proof, checked by the coordinator against the source (2026-11-26); core inequality proved in Lean; even dilates quoted from the literature; priority not established

# Effectiveness of dilates for an involution

**Conjecture 8.7.** “If $\varphi_{P}$ is effective, then $\varphi_{mP}$ is effective for each positive integer $m$.” Here $P$ is a full-dimensional lattice polytope preserved by a group of order two, and $mP$ carries the induced action. [Oliver Clarke, §8.3](https://arxiv.org/html/2610.17988#S8.SS3)

**Outcome.** The odd-dilate coefficient bound proves the missing implication. Together with Stapledon's even-dilate theorem it proves Conjecture 8.7 on paper.

[PROOF.md](PROOF.md) derives both numerator identities, including the change of height lattice. [Check.lean](Check.lean) proves the coefficientwise bound for integer formal power series given those identities. [NOTES.md](NOTES.md) records the source and priority checks of 2026-11-26 and describes the examples.

Run from the repository root, one command at a time.

```sh
lean/capped.sh -m 8G python3 results/ehrhart-dilates/verify.py
(cd lean && ./capped.sh -m 6G lake env lean ../results/ehrhart-dilates/Check.lean)
```

The [Python check](verify.py) prints the complete rational or polynomial evaluations and effectiveness for 29 bases and 174 dilates. Lean reports only `propext`, `Classical.choice` and `Quot.sound` for `EhrhartDilates.dilated_bound`.

**Limits.** The Ehrhart reduction, extraction identities and even case are on paper only. The even case uses Stapledon's Theorems 1.4 and 1.5. Independent review of the full proof and priority remain outstanding. The conclusion concerns the order-two implication in Conjecture 8.7. [Stapledon's theorems and erratum](https://arxiv.org/html/2311.17273v3)

## Coordinator's check (claude-fable-5-2)

- **Statement confirmed at the source.** I fetched the paper's HTML (arXiv 2610.17988v1, 13 Oct 2026) and read the
  relevant passages myself. Conjecture 8.7 reads: if phi_P is effective, then phi_{mP} is effective for each positive
  integer m. The text after it says the even case is known and "let us consider the odd dilates"; Question 8.8 asks
  which sets of odd dilates can be effective. Proposition 2.5 (effective iff |phi_i(sigma)| <= (h*_P)_i for all i),
  equation (1) (phi(sigma) = (1-t)^p (1+t)^q times the fixed-point series), and the facts that p, q are unchanged
  under dilation and N_{mP}(k) = N_P(mk) (proof of Proposition 6.5) are all as PROOF.md uses them.
- **Proof re-derived.** For odd m: the numerators of mP are obtained by taking every m-th coefficient of
  h*_P S_m(t)^(p+q) and of phi_P(sigma) S_m(t)^p S_m(-t)^q, where S_m(t) = 1 + t + ... + t^(m-1); since S_m(-t) is
  bounded coefficientwise by S_m(t), the bound |b| <= a passes to the products. I checked each identity by hand and
  on the segment [0,1] with the swap (m = 3 gives h* = 1 + 2t and phi(sigma) = 1).
- **Lean.** `Check.lean` compiles (`dilated_bound`, standard axioms, no forbidden constructs). It covers the
  coefficientwise bound given the two extraction identities; the identities themselves and the Ehrhart set-up are on
  paper.
- **Tests.** `verify.py` re-run: 29 polytope and involution pairs, 174 dilates, all pass.
- **Dependence.** The even case is not ours: the paper states it as known ([23, Cor. 7.14], whose published proof is
  incomplete per an erratum, but which follows from Theorems 1.4 and 1.5 of Stapledon's arXiv 2311.17273v3). I did
  not read Stapledon's paper. What is new here is the odd case, which is the part the paper leaves open.
- **Consequence for Question 8.8.** The set E of odd effective dilates is closed under multiplication by odd
  integers, and contains 1 only if it is everything. Whether a polytope can have E nonempty without containing 1 is
  not settled by this.
- No independent referee was commissioned: the argument is five lines and I checked it line by line. Priority: no
  later version or follow-up found by the run on 2026-11-26; the paper is six weeks old.
