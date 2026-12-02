> A historical diameter bound cannot justify the enumeration. The circle extremizer is unique only up to scale. The subset-sum conclusions are necessary conditions and the historical line table has a misaligned row. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# How many motifs share one Patterson function?

**On the real line, the maximum is one through five sites and two at each size from six through nine.** On a circle of fixed circumference, **six sites have at most five realizations** up to rotations and reflections. The upper bounds at seven through nine on the line and at six on the circle are computer-assisted and await independent review. Lean checks the attaining examples.

## 1. Turnpike multiplicity

For n distinct sites, retain one distance for each unordered pair, including every repetition. Let H(n) be the maximum fiber size after identifying translations and reflections. Skiena, Smith and Lemke ask for the smallest cardinality admitting a specified power-of-two multiplicity. Their first test beyond pairs is four classes. Three classes in a single fiber would already entail a fourth. [Authors' full manuscript, §2.1 and open problem 2](https://www3.cs.stonybrook.edu/~skiena/papers/turnpike.ps)

| Sites | H(n) | Upper-bound evidence |
|---|---:|---|
| 1–5 | 1 | Published uniqueness, Lemma 2.1 |
| 6 | 2 | Paper proof using centered moments through degree twelve, also an exhaustive search |
| 7, 8, 9 | 2 | Exact search over cones of real gaps, with repeated distances allowed |

A nine-site example is **{0,1,2,3,4,6,7,8,11}** and **{0,1,4,5,6,7,8,9,11}**. No third motif anywhere on the line can have the same data as either one. More generally the first size admitting four classes is now confined to **10–13**. Equivalently, every binary polynomial with six through nine nonzero terms and constant term one has at most two nonreciprocal irreducible factors over the integers. The thirteen-site quartet is published. The factor search reproduced the subsequential exponent log(8)/log(13); an improvement remains open in this run. [Original quartet, Table 1](https://www3.cs.stonybrook.edu/~skiena/papers/turnpike.ps) · [Integer lists and exact checks](verify.py)

For equal point scatterers, all members of a fiber give the same ideal one-dimensional coherent intensity. Given any one of the candidate six- to nine-site line motifs, an analyst seeking all possible explanations need allow at most one other geometry. The guarantee assumes the entire noiseless pair-distance multiset and a known site count.

## 2. Selfridge–Straus subset sums

For (27,6) and (32,10), the observed multiset has one sum per subset of six or ten **positions**, respectively. Repeated input entries are allowed. Fomin asks whether any two different inputs yield the same observations. [Fomin, Question 7.1](https://arxiv.org/html/1709.06046#S7)

**Any counterexample for either pair must have at least eleven distinct values in each input**, even over the reals. For integer inputs an exhaustive search also excludes two solutions lying in a common arithmetic progression of 18 terms. The two restrictions give different guarantees: the first places no bound on spacing; the second allows all 18 values to occur. Both extend by complementation to (27,21) and (32,22). The unrestricted singularity questions remain unresolved here.

The proof conditions input power sums on residue classes. At modulus 11 every surviving primitive histogram for each input occupies every residue. At modulus 7 the 32-entry case reduces, up to relabeling, to just (2,5,5,5,5,5,5) and (8,4,4,4,4,4,4). No entry in a counterexample can occur more than seven times at n=27 or eight times at n=32. Prescribing the signed difference of the two inputs also determines their common entries uniquely if a completion exists. The ordinary missing moment is degree four for (27,6) and degree six for (32,10). [Proof and exact scope](PROOF.md) · [Residue search](residues.cpp)

## 3. Beltway multiplicity

The maximum fiber sizes on a circle at one through six sites are **1, 1, 1, 2, 3, 5**. The first five follow from the published classifications. Five six-site bracelets of period 31 attain the last entry. The only extremal distance profile, after scaling the circumference to 31, consists of the integers 1 through 15 once each. Thus on an N-slot grid five six-site reconstructions are possible exactly when 31 divides N. The computation covers arbitrary real arcs at fixed circumference. At period 33 the six-site row has 16,493 singleton profiles and 285 double fibers. [Erickson–Jones, §§2–4](https://arxiv.org/html/2412.08997v2) · [Published six-site lower bound, Table 3](https://www3.cs.stonybrook.edu/~skiena/papers/turnpike.ps) · [Circle cover](circle_search.cpp)

## Reproduction

From the repository root, run sequentially. The Python witness and identity checks take seconds. The structural and residue replays take minutes and write their intermediate files into the assigned scratch directory.

```sh
PYTHONDONTWRITEBYTECODE=1 lean/capped.sh -m 6G python3 results/turnpike-multiplicity/verify.py
(cd lean && ./capped.sh -m 12G lake env lean ../results/turnpike-multiplicity/Check.lean)
python3 results/turnpike-multiplicity/replay.py
```

The Lean theorems in namespace `TurnpikeMultiplicity` are `six`, `seven`, `eight`, `nine`, `thirteen`, `fourteen`, `fifteen`, `circle_six` and `circle_perfect`. All nine kernel checks passed. The last theorem has no axioms; the others report only `propext`, `Classical.choice` and `Quot.sound`. The unrestricted exclusions are mathematical arguments with exact C++ enumeration. [Lean certificates](Check.lean) · [Source audit and coverage](NOTES.md)

## Independent cross-check checks

- Challenge the largest-residual branch at ties and on faces of the positive gap cone. Re-run the sixteen nine-site chunks.
- Check that the circular cover revisits every specialization that can introduce a class, including repeated shortest arcs and antipodes.
- Recompute the residue histogram exceptions and test the conditional-moment matrix on a known singular pair. Compare the Lean equivalence conventions with the experimental observable.
