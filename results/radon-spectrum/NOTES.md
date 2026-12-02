# Source and computation audit

## Source statement and coverage

The source is Ivan Motorin and Kai Yamashita, *Radon transform for* $\mathrm{GL}_n(\mathbb F_q)$, submitted June 16, 2026. The arXiv submission history lists v2 of September 6 as the latest version. The statement and numbering below refer to v2. [Submission history](https://arxiv.org/abs/2606.18002) · [Full text](https://arxiv.org/html/2606.18002v2)

* The paper's ordered partition is a composition. Definition 2.27 uses pushforward sums. In the introduction the one-way function map sums $f(xv)$ over $V$ and the reverse map sums over $U$. These functions are right invariant and live on **left** cosets. Right multiplication by $|U|^2 e_U e_V e_U$ on $\mathbb C[G]e_U$, with $e_H=|H|^{-1}\sum_{h\in H}h$, is the group's algebra realization in (3.1). In the basis $ge_U$ this is exactly (7.2). The lead uses the letter $R$ for the composite that the paper calls $\mathcal R$. Its $(2,2)$ specialization and normalization agree. [§§2.3 and 3](https://arxiv.org/html/2606.18002v2#S3)
* Section 3 proves invertibility with $q$ inverted, divisibility of multiplicities by $q-1$, and the product containment reducing the general spectral question to two blocks (Theorem 3.12). Section 4 treats rank two, including multiplicities. Section 6 treats rank three, using the Yokonuma-Hecke part (Theorem 6.8), nontrivial unipotent-character parts (Theorem 6.11), and the block reduction for the complete flag. In §6.4 Proposition 6.19 treats $(n-1,1)$ on a Yokonuma-Hecke restriction. One printed bound needs care: Corollary 6.20 writes $2n-2$ as the upper exponent for the all-ones type. On that type the constant function has eigenvalue $q^{n(n-1)}$ even in the trivial representation. The claimed power property and the numerical ceiling are distinct assertions. [§4](https://arxiv.org/html/2606.18002v2#S4) · [§6](https://arxiv.org/html/2606.18002v2#S6)
* Section 7 parametrizes the $U$-double cosets by four linear-map data (Proposition 7.1). It counts repeated summands of (7.2) by lower-left rank (7.4 in the proposition numbering), then gives the first two traces in Proposition 7.5. Conjecture 7.6 concerns every ordered partition over every finite field. The Grassmannian result in Proposition 7.9 is on the parabolic algebra for $P=MU$, or equivalently on the corresponding Grassmann permutation module as far as the set of eigenvalues is concerned. Framing both graded pieces of a two-block flag gives the larger $G/U$ space. The paper's word “parabolic” in its summary of that proposition is important. [§7](https://arxiv.org/html/2606.18002v2#S7)
* The reported computer calculation is a symbolic reduction of a degree-five annihilator for the rank-three $(2,1)$ Yokonuma-Hecke restriction with Mathematica/NCAlgebra. Theorem 6.8 also reports occurrence of all five roots at $q=3$. Remark 6.17 mentions numerical evaluation at $q=2$ and treats characteristic two separately. The appendix prints the symbolic code. I found no reported sweep over $n=4,5$ on the full radical quotient in the paper. I read the argument and code description without rerunning Mathematica. [Theorem 6.8 and Remark 6.17](https://arxiv.org/html/2606.18002v2#S6) · [Appendix A](https://arxiv.org/html/2606.18002v2#A1)

## Literature and priority

On 2026-11-26 I searched for the title and both authors with “spectrum”, the arXiv ID with “Conjecture 7.6”, “proof”, “Joyal” and “Lean”, and the older braiding with “full twist”, “eigenvalues”, “content” and “parabolic induction”. I found the posing paper, an earlier PRIMES presentation, and catalogue entries. OpenAlex returned zero indexed citations; MathDB displayed zero solutions. I found no paper explicitly resolving Conjecture 7.6 and no formalization of it. Indexing lag and unindexed solutions leave priority unsettled. [arXiv record](https://arxiv.org/abs/2606.18002) · [OpenAlex record](https://openalex.org/W7164999066) · [MathDB entry](https://mathdb.com/p/375394/the-eigenvalue-conjecture-for-radon-transforms-on-flag-quoti)

The useful prior theorem was under parabolic induction and braidings. Joyal and Street identified complementary-subspace transport with an invertible braiding and gave its presentation on cuspidal generators. Street's own §§2.8–2.9 specify the coefficient-one incidence and the completion theorem. Green's characteristic map and degree formula supply the branching multiplicities and the rank-one degree ratio. The deduction to this particular Radon spectrum is written out in PROOF.md. Sources checked 2026-11-26. [Joyal–Street](https://doi.org/10.1006/jabr.1995.1278) · [Street's exposition](https://arxiv.org/abs/1201.2991) · [Green](https://doi.org/10.1090/S0002-9947-1955-0072878-2)

## Exact incidence check

A coset is a flag with an ordered basis of every successive quotient. In a matrix of columns, each column is specified modulo the span of the **strictly earlier blocks**. The opposite radical uses the reverse block order. The script consistently reverses the column order within each block too, which is a fixed relabeling of the opposite frames.

For the independent binary $(2,2)$ check, enumerate all ordered bases and record the pair of decorated flags each basis determines. Two such cosets have at most one common representative because $U\cap V=1$. The sparse incidence matrix has degree 16 and 20,160 edges. Alternating its transpose and itself applies the integer normal operator. This procedure uses neither the lead's coset transitions nor the character formula.

For larger cases compress before building the incidence matrices. The stabilizer used acts on the original matrix by $g\mapsto t u g t^{-1}$, with $u\in U$ and $t$ diagonal. This preserves both incidence and the base coset; quotienting by left $U$ first amounts to working in $U\backslash G/U$ and $U\backslash G/V$. Scalars in $t$ act trivially and its first diagonal entry can be fixed at one. On column $j$ the action is the vector map $v\mapsto t_j^{-1}tu v$. Canonicalize one quotient column at a time, keeping the subgroup fixing the previously chosen prefix. Taking the minimum available reduced next column and transporting the remaining suffix gives an orbit representative. The next stabilizer fixes that column modulo its preceding block span. This yields the lexicographically least decorated flag in the orbit by induction on the prefix length.

From each orbit representative enumerate all lifts of the quotient bases. Reversing each lift gives an opposite neighbor. Store counts of neighbors in each opposite orbit, and build the reverse counts separately. This is the exact operator on functions constant on the stabilizer orbits; its two weighted incidence matrices need not be literal transposes in this basis. The search builds the component of the base, where every polynomial in the normal operator applied to its delta function is supported. The base orbit is a singleton. These facts allow a check of the **full** spectrum from the reduced matrices.

Specifically write $N=|G/U|$, $s=\log_q|U|$ and $p_j(x)=\prod_{i=0}^{j-1}(x-q^i)$. Starting from a single delta function, the script checks $p_{2s+1}(\mathcal R)\delta=0$ in every visited coordinate. Transitivity and equivariance give zero on every basis vector. The full operator is real symmetric, so its minimal polynomial is the product over just the roots of positive multiplicity. Transitivity also gives $\mathrm{tr}\,p_j(\mathcal R)=N(p_j(\mathcal R)\delta)_{\rm base}$. Starting with $j=2s$ and descending, these trace equations determine the multiplicities exactly because $p_j(q^i)=0$ for $i<j$ and $p_j(q^j)\ne0$. All matrix arithmetic uses integers, and divisions in the back substitution use exact fractions. This calculation independently checks the dimension, the first trace, and for two blocks the second trace against Proposition 7.5. Arithmetic for $\mathbb F_4$ uses $\mathbb F_2[t]/(t^2+t+1)$.

A separate routine evaluates (1) from partition data, without invoking either incidence calculation. It obtains cuspidal counts by Frobenius orbit length, uses Green's hook formula for dimensions, and counts lattice-word semistandard skew tableaux for the Littlewood–Richardson coefficients. It compares the complete multiplicity dictionaries. For the large $q=4$, $(1,3)$ case there are 46,267,200 cosets and 29,622 visited input-orbit states.

## Cases covered

Every ordered composition with at least two parts was run for ranks 2, 3, 4 at $q=2,3,4$ and rank 5 at $q=2$. This gives 48 distinct tests, plus a second construction for binary $(2,2)$. The one-block operator is the identity directly. The counts below are full-space multiplicities in exponent order starting at zero: entry $m_e$ is the multiplicity of $q^e$. Each row includes all permutations of the displayed shape. Equalities between those permutations were checked by separate incidence runs.

| Rank | Field order | Block sizes | Cosets | Multiplicities in exponent order |
|---:|---:|---|---:|---|
| 2 | 2 | 1,1 | 3 | 2, 0, 1 |
| 2 | 3 | 1,1 | 16 | 6, 8, 2 |
| 2 | 4 | 1,1 | 45 | 12, 30, 3 |
| 3 | 2 | 1,1,1 | 21 | 8, 0, 0, 12, 0, 0, 1 |
| 3 | 2 | 1,2 | 42 | 16, 6, 7, 12, 1 |
| 3 | 3 | 1,1,1 | 416 | 54, 0, 234, 48, 78, 0, 2 |
| 3 | 3 | 1,2 | 1,248 | 162, 336, 572, 176, 2 |
| 3 | 4 | 1,1,1 | 2,835 | 192, 0, 1512, 750, 378, 0, 3 |
| 3 | 4 | 1,2 | 11,340 | 768, 2580, 7119, 870, 3 |
| 4 | 2 | 1,1,1,1 | 315 | 64, 0, 0, 0, 168, 0, 40, 0, 42, 0, 0, 0, 1 |
| 4 | 2 | 1,1,2 | 630 | 128, 0, 56, 0, 314, 0, 103, 0, 28, 0, 1 |
| 4 | 2 | 1,3 | 2,520 | 512, 336, 504, 390, 693, 84, 1 |
| 4 | 2 | 2,2 | 1,260 | 256, 0, 272, 0, 588, 0, 143, 0, 1 |
| 4 | 3 | 1,1,1,1 | 33,280 | 1458, 0, 0, 8640, 9126, 0, 12720, 0, 1014, 320, 0, 0, 2 |
| 4 | 3 | 1,1,2 | 99,840 | 4374, 0, 9342, 22320, 23472, 26400, 12176, 1200, 554, 0, 2 |
| 4 | 3 | 1,3 | 898,560 | 39366, 92664, 235638, 398160, 130754, 1976, 2 |
| 4 | 3 | 2,2 | 299,520 | 13122, 0, 80568, 7680, 169676, 23040, 5432, 0, 2 |
| 4 | 4 | 1,1,1,1 | 722,925 | 12288, 0, 0, 130560, 114912, 257040, 134640, 64260, 7182, 2040, 0, 0, 3 |
| 4 | 4 | 1,1,2 | 2,891,700 | 49152, 0, 167232, 432480, 965964, 948090, 313491, 11730, 3558, 0, 3 |
| 4 | 4 | 1,3 | 46,267,200 | 786432, 2822400, 10380384, 28605900, 3656331, 15750, 3 |
| 4 | 4 | 2,2 | 11,566,800 | 196608, 0, 1930368, 1173000, 7533918, 675750, 57153, 0, 3 |
| 5 | 2 | 1,1,1,1,1 | 9,765 | 1024, 0, 0, 0, 0, 3840, 0, 0, 2480, 0, 1680, 0, 620, 0, 0, 120, 0, 0, 0, 0, 1 |
| 5 | 2 | 1,1,1,2 | 19,530 | 2048, 0, 0, 960, 0, 5760, 2232, 0, 3816, 1860, 2052, 0, 651, 90, 0, 60, 0, 0, 1 |
| 5 | 2 | 1,1,3 | 78,120 | 8192, 0, 5760, 0, 8960, 21312, 5704, 16380, 6758, 1548, 3325, 0, 180, 0, 1 |
| 5 | 2 | 1,2,2 | 39,060 | 4096, 0, 0, 3840, 496, 7680, 8092, 1860, 6456, 3720, 2143, 60, 496, 120, 0, 0, 1 |
| 5 | 2 | 1,4 | 624,960 | 65536, 53760, 100640, 116280, 96348, 168390, 23585, 420, 1 |
| 5 | 2 | 2,3 | 156,240 | 16384, 0, 11520, 10656, 24120, 29502, 32395, 17154, 12780, 1548, 180, 0, 1 |

The full run took 61.08 seconds by the script's clock and 198,688 KiB of peak resident memory under the 8 GiB cap. Each tested spectrum matched every predicted multiplicity. Both Lean lemmas checked under the 6 GiB cap and each printed exactly propext, Classical.choice and Quot.sound.

## Limits and rejected reductions

Lower-left rank labels the Grassmannian double cosets for the full parabolic $P$. It loses the frame data on $G/U$. For binary $(2,2)$ Proposition 7.9 gives only the exponents $2,4,8$ in the Grassmannian, while the full module also has $0,6$. The direct calculation kept the frames throughout. Dense diagonalization ceased to be practical already at rank four, so all larger searches used the weighted incidence calculation.

No non-power eigenvalue occurred. Numerical coverage ends at the ranks and fields above. The paper argument extends beyond them through the explicitly cited representation-theoretic theorems. For independent review, §3 gives both a published reference and a direct flag-orbit count showing that braid operators span the endomorphisms of a cuspidal word. This is what makes extraction of a scalar from the determinant valid even at multiplicity greater than one.
