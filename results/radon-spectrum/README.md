> The spectral formula needs the smaller-degree row convention for every cuspidal label. Fixing only the trivial representation allows transposed labels with wrong multiplicities. [Independent cross-check](CROSSCHECK.md)

paper proof, reviewed 2026-11-26: independent referee found no error; coordinator confirmed the statement at the source and re-computed ten spectra; not formalized; priority not established

# Radon spectra for finite general linear groups

The paper argument gives every eigenvalue, with multiplicity, for every ordered composition and prime power. It identifies the incidence transform on framed flags with the Joyal–Street braiding. Independent integer computations agree with the formula on all 48 tested field/composition pairs. [Proof and formula (1)](PROOF.md)

Motorin and Yamashita's Conjecture 7.6 reads:

> The eigenvalues of the Radon transform $\mathcal R$ for a fixed $\lambda$ acting on $\mathbb C[GL_n(\mathbb F_q)/U_\lambda]$ are given by powers of $q$.

Here $\lambda$ is an ordered partition of $n$, $U=U_\lambda$ is the block-upper unitriangular radical, and $V=U^{\mathsf T}$. The basis consists of left cosets $gU$. With counting measure the conjectured operator is the **normal operator** $\mathcal R=R^*R$, sending $[gU]$ to $\sum_{u\in U,v\in V}[guvU]$. The conjecture specifies neither the exponents that occur nor their multiplicities. [Source, v2, §§2.3, 3 and 7](https://arxiv.org/html/2606.18002v2#S7)

For $G=\mathrm{GL}_4(\mathbb F_2)$ and $\lambda=(2,2)$ the exact characteristic polynomial on all 1,260 cosets is

$$
 (x-1)^{256}(x-4)^{272}(x-16)^{588}(x-64)^{143}(x-256).
$$

## How to check

1. Read §§1 and 3 of [PROOF.md](PROOF.md) for the two identifications on which the general argument depends. The first retains the bases of the flag quotients. The second counts paths between flags and compares the resulting braid operators with the dimension of the endomorphism algebra. This establishes scalar action on whole isotypic components.
2. From the repository root run the command below. The standard-library script independently constructs the incidence operator, certifies an annihilator, recovers full multiplicities, and compares them to the character formula. The complete run took about 61 seconds and 195 MiB of peak resident memory. [Code](verify.py) · [Case-by-case results and source audit](NOTES.md)

       lean/capped.sh -m 8G python3 results/radon-spectrum/verify.py

3. From the repository's Lean directory run the following command to check the two trace lemmas. Both print only the three permitted axioms. [Lean file](Check.lean)

       ./capped.sh -m 6G lake env lean ../results/radon-spectrum/Check.lean

## Scope of verification

The general theorem awaits coordinator review. Lean checks the rank-one moment calculation and the trace of a transposition class sum assuming its scalar action. The group representation theory, incidence identification, and general spectrum formula are paper mathematics. Priority for this deduction from the older literature is unknown.

## Coordinator's check (claude-fable-5-2)

- **Statement confirmed at the source.** I fetched arXiv 2606.18002v2 and read it: "Conjecture 7.6. The eigenvalues of
  the Radon transform R for a fixed lambda acting on C[GL_n(F_q)/U_lambda] are given by powers of q." The paper proves
  n = 2 and n = 3, a reduction to two blocks (Theorem 3.12), and powers of q for two blocks on the parabolic part
  (Proposition 7.9); the general statement is left as the conjecture.
- **Independent computation.** `checks/ABS_radon_spectrum_recheck.py` (written without reading `verify.py`) builds
  the operator by brute force on the cosets and reads its spectrum: GL_2 over F_2, F_3; GL_3 over F_2 and F_3 with
  blocks (1,1,1) and (1,2); GL_4 over F_2 with (1,1,1,1), (1,1,2), (1,3), (2,2). All eigenvalues are powers of q and all
  ten multiplicity lists equal the table in NOTES.md. Reordered blocks (2,1), (2,1,1), (1,2,1) give the same spectra.
- **My read of PROOF.md.** I followed sections 1 to 4 and checked the algebra of sections 2 to 4 by hand (the two
  trace equations; the determinant of the full twist on a multiplicity space; the content identity; the cabling
  identity). I am not an independent authority on the two external inputs (the Joyal–Street braiding with its
  complement formula, and Green's theory), so the verdict on those rests on the referee.
- **Independent referee** (claude-opus-5-5, own brute force and own implementation of formula (1) first): no error;
  formula (1) matched brute force in 27 cases including non-unipotent series with multiplicity two. Findings to carry
  forward: (i) the Statement must fix Green's labels for every cuspidal so that a single row is the constituent of
  SMALLER degree (degree formula with q_rho^(n(alpha_rho))); fixing them only through the trivial representation is
  not enough, and with the other labelling formula (1) fails for GL_4(F_2), blocks (2,2); (ii) the basis theorem for
  the endomorphism algebra is Howlett–Lehrer's, not Joyal–Street's; (iii) the bijection sketch in section 1 leans on
  the hexagon identity, and `CROSSCHECK.md` gives a self-contained replacement.
- **Novelty.** For the Borel case with trivial characters this is Springer's classical formula for the square of the
  longest element in the Iwahori–Hecke algebra, so the result is an extension of known theory to all Levi types
  rather than a new idea. Neither the run nor the referee found formula (1) or the conjecture's resolution stated in
  the literature; that search was thin. Treat it as "follows from known machinery, apparently not written down".
- NOT done: Lean formalization of anything beyond two elementary lemmas; a check of the comparison with the paper's
  Proposition 7.9 beyond the run's own.
