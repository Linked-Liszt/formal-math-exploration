# S12 run notes (claude-opus-5-5)

## Sources and statement

- Ju, arXiv 2002.02205 (ar5iv HTML fetched once with curl into `.scratch/powder-s12/web/`,
  2026-11-29). Table 1.1, $S_{12}$: $4x^2+6y^2+7z^2+3yz+2xz+3xy$ and $4x^2+4y^2+6z^2-3xz-2xy$. This
  matches `s12a = tern 4 6 7 3 2 3` and `s12b = tern 4 4 6 0 (-3) (-2)` in `Targets2.lean`. The
  introduction says Ju proves $S_4,S_6,S_7,S_8$. Remark 3.1(1) says that for the other pairs "it
  seems to be inadequate to apply our method". The tables report numerical agreement to
  3,000,000.
- Oishi-Tomiyasu, arXiv 1703.08854 (Table 1, group 25): not re-read in this run. The lead file
  records the pass-2 audit against the PDF.
- Third proving run: `lean/XrayMath/Powder/NOTES.md`, sections "Small discriminants and the S12
  shells divisible by three", "Which shells now reach the original rows", the S12 paragraphs of
  "A common regular spectrum" and "Exact residual hypotheses". It also includes the modules
  `S12.lean`, `S12Super.lean`, `S12Frontier.lean`, `S12Binary.lean` and `Shells12.lean`. The facts
  F1–F4 of PROOF.md come from there unchanged.

## Novelty and literature check

- Web search, extended mode: "ternary quadratic forms representing same integers Kaplansky
  conjecture Oishi-Tomiyasu proof new pairs 2023 2024 2025". It returned only Ju 2020, Oishi-Tomiyasu
  2017/2020, and older work on regular forms and unique representations. No later resolution of any
  open set appeared.
- Web search, standard mode, for "almost universal"/"almost regular" together with the two forms'
  coefficients: no source mentions either form. One general source surfaced: Chan–Earnest, *Positive
  ternary quadratic forms with finitely many exceptions*, Proc. AMS 132 (2004)
  (https://www.ams.org/proc/2004-132-06/S0002-9939-04-07433-7/). It characterizes almost regular
  ternaries but gives no explicit exceptional sets. Not read in full.
- `lit/labs/` catalogue: no entry on ternary forms or S12.
- Not done: Google Scholar "cited by", MathSciNet, or contact with the authors. These were
  unavailable to earlier runs too.

## What was tried

1. **Reproduction.**
   - Theta enumeration of both forms and all genus companions up to 20,000–30,000.
   - Binary tests via norm sieves in Python up to $3\cdot10^6$, cross-checked against the theta
     series.
   - A C segmented sieve up to $3\cdot10^9$ (117 s, 1 GB). The minimal successful $u$ for $A$
     reaches 239 (at $n=1{,}967{,}634{,}829$); the minimal successful $U$ for $B$ reaches 622 (at
     $n=1{,}593{,}430{,}525$). So no bounded set of $u$ suffices.
2. **Genus and Hecke data.**
   - Automorphism counts: $f$: 2, $A_1$: 4, $A_2$: 4, $g$: 2, $B_1$: 4.
   - $p$-neighbour matrices for $p=2,5,\dots,43$, with classes identified by theta series inside
     the genus lists of the third run's exhaustive enumeration.
   - Diagonal entries $T_p(f,f)>0$ and $T_p(g,g)>0$ for every $p$ tested. This is consistent with
     one spinor genus per genus.
   - The eigenvalues are listed in PROOF.md §5. They are not CM-looking.
   - Every off-diagonal entry towards $f$ and $g$ is positive for $5\le p\le43$. This is the numerical
     shadow of the third run's spectral argument for $p^2$-shells.
3. **Plane structure of the superlattice SA (the first row).** Of the 13 index-3 sublattices of SA,
   the four with $u+v\equiv0$, $u-v\equiv0$, $u+v-w\equiv 0$, $u-v+w\equiv 0$ are $\cong f$. The two planes
   through the $u$-axis with $v\equiv0$ or $v\equiv w$ are $\cong A_1=x^2+3(2y^2-yz+8z^2)$. The
   others lie in other genera.
   - Off-line SA vectors correspond to $\alpha=v+w\omega\in\mathcal O_{\mathbb Q(\sqrt{-7})}$ prime
     to 3. They carry a class in $\mathrm{Pic}(\mathbb Z+3\mathcal O)\cong\mathbb Z/4$; the axis plane
     containing such a vector has the class of its $\alpha$.
   - This gives $4r_f(n)=2(N_0+N_2)+(N_1+N_3)$, where $N_\xi$ counts off-line representations of
     class $\xi$.
   - Useful bookkeeping, but it gives no positivity.
4. **Quaternion picture.**
   - SA is the reduced norm on $\mathbb Z+j\mathcal O_K$ inside $(-7,-3)_{\mathbb Q}$, which is
     ramified at $\{3,\infty\}$.
   - 7·SA and SB are both rationally similar to the trace-zero part of that algebra.
   - In this picture "off-line" means that $\mathbb Z[\gamma]$ is 3-maximal for the corresponding
     element $\gamma$ of norm $n$, orthogonal to the fixed pure element.
   - The off-line condition depends on the global norm-1 vector of each lattice, not on 3-adic data
     alone. So class-number-one arguments (Eichler, Gross) do not apply. This explains why the
     "unit shells" resisted.
5. **Searching for a correspondence between the rows.** None is linear (determinant ratio $7/4$). A
   conjugation-based map would need, for each $\gamma$, a norm-7 pure element orthogonal to it,
   with integrality conditions that vary with $\gamma$. We found no workable form and dropped it.
6. **Dyadic descent.**
   - 2 is a good prime for the genus of $f$, with $T_2=[[2,0,1],[0,2,1],[2,1,0]]$.
   - A halving $f(4N)\to f(N)$ is possible exactly through the two $f$-type 2-neighbours.
   - For odd $N$ outside $\mathbb Q_2^{\times2}$ the lattices containing a vector form a finite
     tube, so finitely many residues decide which classes are reachable. This is the same obstruction
     the third run's dyadic covers met. Abandoned.
   - Side observation: for odd $n$ the 2-adic complement is isotropic for $f$ only when
     $n\in\mathbb Q_2^{\times 2}$, and for $g$ only when $-n\in\mathbb Q_2^{\times2}$. These
     conditions never hold together.
7. **What worked: multiplicative identities in the binary tests.**
   - Scaling, squaring and halving, with the 3-adic bookkeeping, give the reduction to squarefree
     $n$ (PROOF.md §2).
   - The reflection product $z=B(x,y)x-s\,y$ in the superlattices gives the unconditional square
     closure (PROOF.md §3).
   - The $B$-analogue of halving fails exactly when $B(2p)$ has no witness with $U$ even. Among
     primes $5<p<20{,}000$, $p\equiv2\pmod 3$, this happens only at $p=29$. Hence the separate
     prime-square hypothesis PS.
   - Tested and rejected as uniform replacements for PS: norm-$3p$ witnesses with a mod-9 condition.
     These fail for the first form at $p=29,113$ and for the second at $p=5,47,59$.

## Dead ends (do not repeat)

- Finite transfer covers between classes, with any fixed finite set of denominator primes. The
  odd-prime CRT obstruction holds rigorously for the residual squarefree $n$ (PROOF.md §5.3). The
  dyadic part leaves stuck residues.
- Hoping the cusp forms are CM. The neighbour eigenvalues are nonzero at 11 of 12 primes tested
  for the second genus.
- Linear or piecewise-linear maps between the rows: excluded by the determinant ratio.
- Proving PS from SF by halving: fails at $p=29$, as above.

## Lean development

- **Modules.** `lean/XrayMath/PowderS12/` contains six new files, and their imports were appended to
  `lean/XrayMath.lean`. No existing file under `lean/XrayMath/` was edited.
- **`Statement.lean`.** It holds only definitions and `def … : Prop` targets.
- **Builds.** Each module was built with `./capped.sh -m 16G lake build`, one at a time; each module
  builds in seconds. `#print axioms` shows `propext, Classical.choice, Quot.sound` for all eight
  headline theorems. `lake env leanchecker XrayMath.PowderS12.<M>` exits 0 for every module.
- **Source scan.** No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, or
  raised heartbeat or recursion limits. The residue checks use plain `decide` over `ZMod 3`, with 81
  cases per form.

## Coverage of searches

- Binary tests: every $n\equiv1\pmod3$ with $1<n\le3\cdot10^9$.
- Ternary enumeration: all $n\le30{,}000$, for $f$, $g$, $A_1$, $A_2$ and $B_1$.
- Neighbour matrices: $p\in\{2,5,7,\dots,43\}$ for both genera ($p=7$ skipped for the first genus,
  a bad prime).
