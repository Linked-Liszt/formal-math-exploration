paper proof (unverified): exact characterisation; corrected Lemma 1; the 2024 Theorem 2 is TRUE for four directions (and whenever the directions use at most two classes mod 2); the two-pixel decoder applies iff C. Witness found (unverified; 9 × 15 non-uniqueness proved in Lean): the 2024 Theorem 1 and the two-term repair of Theorem 2 are false

# Binary uniqueness for even simple cycles of directions: the correct statement (run W4-B)

**Source.** Ascolese, Dulio and Pagani, *Discrete Applied Mathematics* 356 (2024) 293–306
(`lit/papers/shk_ascolese2024ebra.pdf`, Lemma 1, Theorem 1 and Theorem 2, read 2026-11-29). Theorem 2 says that an
even simple cycle `S` valid for an M × N grid is a set of uniqueness iff every
`w ∈ D = ±(u(I′) − u(J′))`, `w ≠ 0`, has `|w₁| ≥ M−h` or `|w₂| ≥ N−k` (condition C). The run
results/binary-rounding-repair already showed that the "only if" half is false (9 × 14 example, Lean certificate). This
run's task was to find the correct characterisation (lead SHK-01).

## Outcome

1. **Exact characterisation (Theorem A; paper proof using the Hajdu–Tijdeman kernel theorem).** `S` is a set of
   uniqueness iff no nonzero integer polynomial `P` with exponents in `E = [0,M−h) × [0,N−k)` makes `P·F_S` have all
   coefficients in {−1,0,1}. The uniqueness region in `(M−h, N−k)` is a down-set, so it is cut out by a finite list of
   minimal boxes. The 2024 theorem says these boxes come from `D`, and that is false. There is also an exact, complete
   decision procedure: the coefficients are forced to three values per translate, so no coefficient bound is needed.
2. **Sandwich (Proposition 1):** C ⟹ unique ⟹ C′. Here C′ is C with `D` replaced by
   `W_S = {w : (x^w ± 1)F_S has all coefficients in {−1,0,1}}`. The corrected Lemma 1 (Lemma 1′) computes `W_S` from
   coincidences between multisets of directions. **Theorem 2′:** when `W_S = D`, the 2024 Theorem 2 holds as stated.
   For four directions this always holds (item 5).
3. **Both inclusions are strict for six directions (exact computation).** `S₁ = (0,1),(2,1),(1,3),(1,0),(3,−1),(1,−6)`
   is unique on 9 × 14 although C fails (known). The same set is NOT unique on 9 × 15 although C′ holds: the ghost is
   `(1 + y + y²)F_S`, which is the ghost of `S` with (0,1) replaced by (0,3). A second set, on 20 × 15, has the
   three-term ghost `(y² − x + xy)F_S`. So no condition built only from two-term ghosts characterises uniqueness.
4. **The 2024 Theorem 1 is false (Proposition 2).** It says every {−1,0,1} ghost is a sum of pairs
   `(±x^u ± x^v)F_S`, which forces `P(1,1)` to be even. The 9 × 15 ghost has `P(1,1) = 3`. The paper proves the "if"
   half of Theorem 2 from Theorem 1, so that proof has a gap. The "if" statement itself remains true, by the decoder
   proof of the earlier run.
5. **Four directions: the 2024 Theorem 2 is true (Theorem 3, paper proof using Hajdu–Tijdeman).** Suppose the
   directions use at most two of the three nonzero classes mod 2, which is automatic for four directions. Then every
   integer relation among them has even coefficient sum. So the overlooked overlaps cannot create a ±2, `W_S = D`, and
   C ⟺ unique. This settles the four-direction question the earlier run left open. The 9 × 14 counterexample uses
   all three classes.
6. **Dilation ghosts (Proposition 3).** Replacing one direction `u` by `m·u` gives an explicit binary ghost once `m·u`
   is not a ±-sum of the other directions; cancellation sometimes gives one earlier (m = 3 for the 9 × 15 example).
   This gives explicit sizes beyond which uniqueness fails.
7. **The two-pixel decoder applies iff C holds (Proposition 4).** When C fails, two translates block each other's
   double pixels, so no order and no choice of pixels gives a certificate. The decoder and the "if" half are
   unaffected, but the decoder cannot be extended to the cases that are unique although C fails.
8. **Lean (`Check.lean`, standard axioms):** `not_unique_9x15` gives two different binary images on 9 × 15 with equal
   line sums along all six directions.

Table of exact comparisons (seeded sample in `verify.py`; grids with `(M−h)(N−k) ≤ 20`):

| d | cycles | grids | C, unique | C, not unique | **not C, unique** | not C, not unique | of which **C′ holds** |
|---|---|---|---|---|---|---|---|
| 4 | 150 | 5,700 | 1,850 | 0 | 0 | 3,850 | 0 |
| 6 (entries ≤ 3) | 120 | 4,560 | 380 | 0 | 520 | 3,660 | 320 |
| 6 (entries ≤ 4) | 80 | 3,040 | 401 | 0 | 125 | 2,514 | 22 |

The column "C, not unique" tests the "if" half that the rounding repair relies on: no failure. The two bold columns
show that neither C nor C′ characterises uniqueness. Scratch runs with 831 further six-direction and 366 four-direction
cycles (`(M−h)(N−k) ≤ 24`), and a small eight-direction run, agree (NOTES.md).

## How to check

```sh
lean/capped.sh -m 6G python3 results/six-direction-uniqueness/verify.py     # ~4 s, ends "ALL OK"
cd lean && ./capped.sh -m 8G lake env lean ../results/six-direction-uniqueness/Check.lean   # ~10 s; axioms line
```

It checks the named examples, using exact rank (mod 2^61−1, which is enough here) to confirm that the kernel is
spanned by the translates; Lemma 1′ against direct computation; and the table above. The proofs are in PROOF.md.

## What is NOT established

- **Lean covers only the 9 × 15 non-uniqueness** (`not_unique_9x15`), and the 9 × 14 uniqueness is in Lean from the
  earlier run. All the propositions in PROOF.md are paper proofs. Lean does not check that C′ holds on 9 × 15, nor the
  parity refutation of Theorem 1; both are in verify.py.
- **Hajdu–Tijdeman is used without reproof** in Theorem A and in the random comparison. For the named grids it is
  replaced by an exact rank computation.
- **`Min(S)` is not computed in general.** Theorem A is exact, but it is not a closed-form condition on `S`.
  Whether the minimal boxes can be computed from `S` with a proved bound is open, and so is their structure (which
  multipliers `P` occur). For four directions the question is closed by Theorem 3.
- **Not refereed or coordinator-checked.** The literature check is limited to the 2024 paper itself (NOTES.md).

## For a practitioner

For four directions, the published test C is exact: it holds iff every binary image is determined, and then the
two-pixel decoder applies. The same is true for more directions if they all avoid one parity class (for example all
have `a` odd, or all have `a + b` odd). Otherwise, for six or more directions, the published test can be wrong in
both directions of use. It rejects some direction sets
that do determine every binary image. Replacing `D` by the two-term set `W_S` still accepts some sets that do not
determine every image (9 × 15 above). The published test C is safe as a sufficient condition: whenever it holds, the
image is unique and the two-pixel decoder applies. When C fails, decide uniqueness with the exact search in
`verify.py` (`find_ghost`), which is fast for the grid sizes in these papers' examples.

## Coordinator's quick look (claude-opus-5-5, 19:25)

`verify.py` re-run: ALL OK (3.7 s). `Check.lean` compiles; `not_unique_9x15` reports standard axioms only. The paper
proofs in PROOF.md (the exact characterisation, the corrected Lemma 1, the four-direction theorem, the refutation of
the 2024 Theorem 1 by the parity of P(1,1)) have NOT been checked by the coordinator or a referee. Priority not
established.

## Priority note (snippets only)
No erratum or correction of Theorems 1 and 2 of the 2024 paper was found. The "exact characterisation" follows
directly from Hajdu and Tijdeman (2001) and should be presented as standard; what may be new are the counterexamples
and the four-direction theorem. Ascolese's 2024 PhD thesis has further uniqueness sections and must be read before
the counterexamples are called new.
