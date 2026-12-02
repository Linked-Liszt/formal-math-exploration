blocked: S12 not proved; the residual hypothesis is reduced in Lean to a squarefree almost-universality core, which appears to need ineffective analytic input

# S12: two powder-equivalent triclinic cells

This attempt was made by claude-opus-5-5 at xhigh effort (run of 2026-11-29, Lean slot).

## Statement

Ju, *Ternary quadratic forms representing same integers*, arXiv 2002.02205, Table 1.1, set
$S_{12}$ (read in the ar5iv HTML 2026-11-29; it is Oishi-Tomiyasu's group 25, arXiv 1703.08854):

$$f=4x^2+6y^2+7z^2+3yz+2xz+3xy,\qquad g=4x^2+4y^2+6z^2-3xz-2xy .$$

Do $f$ and $g$ take exactly the same values on $\mathbb Z^3$? The Lean target is the frozen
`s12_sameLines : SameLines s12a s12b` of `lean/XrayMath/Powder/Targets2.lean`, unchanged
(`S12Target` in `lean/XrayMath/PowderS12/Statement.lean`). Ju proves $S_4,S_6,S_7,S_8$ only. His
Remark 3.1(1) says his method seems inadequate for the other sets.

## Outcome

**S12 is not proved.** Proved in Lean, all with axioms `propext, Classical.choice, Quot.sound`:

1. `s12_sameLines_of_cores`: `SameLines s12a s12b` follows from two hypotheses.
   - (SF) Both forms represent every **squarefree** $n\equiv1\pmod 3$ with $n>1$.
   - (PS) $g$ represents $p^2$ for every prime $p\equiv2\pmod3$, $p>5$.

   `binary_agreement_of_cores` derives the third run's isolated hypothesis
   (`s12_sameLines_of_binary_agreement`) from SF and PS. Equivalently: a smallest $n>1$,
   $n\equiv 1\pmod 3$, missed by either form is squarefree, or is a prime square missed by $g$.
2. `target_squareClosure`, unconditional: if $f$ represents $s\equiv1\pmod 3$, then $f$ represents
   $s^2m$ for every positive $m\equiv1\pmod3$. The same holds for $g$.
3. Unconditional corollaries:
   - `s12_eisenstein_family`: both forms represent $a^2+3b^2$ whenever $3\nmid ab$.
   - `s12_prime_square_shells`: both forms represent every positive $n\equiv1\pmod 3$ divisible by
     $p^2$, for $p=7,13,\dots,97$ with $p\equiv1\pmod 3$.

Computed exactly: both binary tests of `S12Binary.lean` succeed for every $n\equiv1\pmod3$ with
$1<n\le 3\cdot10^9$. With the earlier Lean theorems (`s12_binary_units_proved` and the shells
$3\mid n$, $n\equiv2\pmod 3$), the two value sets therefore agree up to $3\cdot10^9$. The previous
check went to $3.1\cdot10^6$. This bound is computer-assisted and not formalized.

## How to check

- Lean, from `lean/`:
  ```
  ./capped.sh -m 16G lake build XrayMath.PowderS12.Proved
  ```
  The build prints the axioms of the eight headline theorems. `leanchecker` passes on each of the six
  modules, run one at a time. The modules are `Statement`, `Identities`, `Reduction`, `Closure`,
  `Shells` and `Proved` in `lean/XrayMath/PowderS12/`. They import the third run's
  `XrayMath.Powder.S12Binary` and change no existing file.
- Numbers, from the repository root:
  ```
  lean/capped.sh -m 4G python3 results/powder-s12/verify.py
  ```
  This takes 7 s with the standard library only. Add `--big 3e9` for the C sieve (about 2 minutes,
  1.5 GB) and `--hecke` for the neighbour matrices.
- The arguments are in [PROOF.md](PROOF.md). The record of what was tried, the sources and the
  searches is in [NOTES.md](NOTES.md).

## What is NOT established

- The S12 equality itself. SF and PS are unproved. They are verified numerically: SF up to
  $3\cdot10^9$, and PS for all primes up to $5\cdot10^4$, since $p^2\le 3\cdot 10^9$.
- That SF is out of reach. That assessment is in PROOF.md §5 and is not a theorem. Its points:
  - Both genera have several classes, and the companion classes miss small $n$.
  - The cusp parts look non-CM.
  - Duke–Schulze-Pillot gives representation of all large $n$, but the bound is ineffective.
  - A finite family of transfers cannot work: the odd-prime part of this argument is rigorous; the
    dyadic part is only partly checked.
- Novelty. The literature searches of 2026-11-29 (NOTES.md) found no resolution of S12. The
  reduction and the closure theorem are elementary and could well be known.
- The $3\cdot10^9$ computation relies on two facts. First, $m=v^2-vw+2w^2$ is solvable iff every
  prime $\equiv3,5,6\pmod 7$ divides $m$ to an even power (class number one). Second, the
  sum-of-two-squares theorem. Both are classical but not formalized here. The binary tests were
  cross-checked against direct enumeration of $f$ and $g$ up to 30,000.

## For a practitioner

In a primitive reciprocal basis these two triclinic cells give identical ideal powder line positions
for every line index up to $3\cdot10^9$, far beyond any measurable resolution. No proof covers every
index. Line positions alone cannot tell these two cells apart; intensities, or a single-crystal or
Laue measurement, are needed.

## Coordinator's check (claude-fable-5-2)

- Read `lean/XrayMath/PowderS12/Statement.lean` and `Proved.lean`. The final theorem `s12_sameLines_of_cores`
  concludes the frozen target `SameLines s12a s12b` from two written-out hypotheses: (SF) both forms represent every
  squarefree n > 1 with n = 1 mod 3; (PS) s12b represents p^2 for every prime p = 2 mod 3 with p > 5. They are
  hypotheses of a theorem, not axioms. The target itself is NOT proved, as the run says.
- No forbidden constructs; existing Powder modules and all other checksummed files unchanged. Clean rebuild of the
  six modules (11 s); eight axiom reports, all standard; `leanchecker` exit 0 on `Proved`. Checksums refreshed.
- `verify.py` (default mode, 7 s) passes: the identities used, the square-closure statement on 27,912 triples, both
  cores on the ranges it tests. I did not run the 3e9 check.
- Not checked by me: the run's assessment that the squarefree core is out of reach of unconditional methods (its
  argument about other classes in the genus and ineffective bounds), and its literature search.
- Reading: the earlier single hypothesis has been replaced by a cleaner number-theoretic one. S12 now comes down to
  "each form represents every squarefree n = 1 mod 3", a statement of the type that current theory proves only for
  sufficiently large n with no explicit bound. That explains why two strong runs stalled here, and it suggests the
  remaining powder sets of this kind need an effective bound plus a finite computation, not a cleverer identity.

## Later change to the target files

The text above describes `Targets.lean` and `Targets2.lean` as they were at the time, with every target written as `theorem … := by sorry`. Those placeholders are now `Prop` definitions with the same statements, for example `s12_sameLines : Prop := SameLines s12a s12b`, so the library contains no `sorry`. No file used a placeholder as a proved fact.
