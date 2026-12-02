# Referee review

**Verdict: confirmed with corrections to presentation.** Three complete exposures are necessary and sufficient on four sites, even when the masks must be translates of one probe. Four are necessary and sufficient on five sites. Four suffice on six sites, where excluding three still depends here on an external manuscript. The four-site Lean statement matches the experiment. The README's unqualified novelty wording should be narrowed to the precise question in Bartusel. I also found a numerical slip in a cited proof, discussed below.

## 1. The statement Lean actually proves

I read the standalone file and replayed it from the pinned Lean workspace. Both `FourSite.lag_kernel` and `FourSite.phase_retrieval` reported exactly `propext`, `Classical.choice`, and `Quot.sound`.

| Lines in Check.lean | Interpretation |
|---|---|
| 12–16 | The probe is exactly `![1, 1, I, 1+I]`. The lag pairs row $j+l$ with column $j$. The conjugate is on the second probe factor. `Fin 3.castSucc` includes 0, 1, 2 into `Fin 4` with the same values. Subtraction in `Fin 4` wraps. |
| 20–153 | The rank hypothesis forces every three-row, three-column determinant to vanish. The twelve lag equations express all sixteen entries through four complex coordinates. Each equation uses the stated probe and one of the actual shifts. |
| 154–316 | M00–M33 use the sixteen choices of row and column triples. Z0–Z3 give identities for four individual fourth powers. A zero fourth power in ℂ forces its base to vanish. Matrix extensionality finishes the rank theorem for arbitrary complex matrices. |
| 319–329 | The character table is $(1,-i,-1,i)$, evaluated at $kj$ modulo four. The amplitude is a sum with no normalization. The illuminated object is $p[j-s]x[j]$. Each datum is the **squared** complex norm, a real number. |
| 330–376 | The four inverse Fourier combinations recover equality at each autocorrelation lag. The difference $xx^*-yy^*$ factors through two columns. Its rank bound requires no hypothesis on the two objects. |
| 378–410 | Both objects range over every function from four sites to ℂ. Equality for every shift and bin is the sole premise. The conclusion literally reads $x_j=c y_j$ for every $j$, with $|c|=1$. Taking the conjugate scalar gives the requested $y_j=\bar c x_j$. Zero is handled separately. |

Thus the convention is a **shifted probe times a fixed object**. In probe coordinates the substitution $t=j-s$ gives $p[t]x[t+s]$ and a unit Fourier prefactor. The corresponding inner-product Gabor window is $\bar p$. Reversing the Fourier sign permutes the four labelled bins by $k\mapsto-k$. The theorem needs a calibrated periodic scan and all four bins at each stated position. It permits zeros anywhere in the object. The premise holds for every pair $x,cx$ with $|c|=1$, including the zero pair.

**Negative test.** With zero-based indices take $x=e_1=(0,1,0,0)$ and $y=e_2=(0,0,1,0)$. Their supports differ. Each returns eight ones at shifts 0 and 1. At shift 2 their respective patterns are $(2,2,2,2)$ and $(1,1,1,1)$. Every phase-only probe also gives identical all-one data on these spikes at every shift. The exact assertions are in `crosscheck/four.py`. I additionally passed the two-position scan and a three-position phase-only scan to the submitted checker. It rejected the first at lag weight zero and the second at lag row rank. The explicit collisions establish failure independently of those rejection messages.

## 2. Independent four-site proof and stability

**Exact proof.** I used the detector rows directly. For each of the twelve complex rows $r$, `crosscheck/four.py` expands $rHr^*$ in the four real diagonal and twelve real off-diagonal coordinates of a Hermitian $H$. Rational elimination gives rank 12. The free entries, in the script's order, are $H_{33},\Im H_{12},\Im H_{13},\Im H_{23}$. Writing the resulting kernel matrix as $K(z)$, I differentiated its determinant with respect to these four parameters. At rank at most two the adjugate is zero, so **all four derivatives must vanish**. On each chart set the first nonzero coordinate to one and the earlier ones to zero. The derivative ideal has Gröbner basis $[1]$ on each of the first three charts. On the last chart one derivative is a nonzero constant. This exhausts all nonzero real parameter vectors and even their complexification. In particular it excludes every collision inertia, including rank one. This calculation uses neither the lag basis nor the submitted polynomial identities.

**Numerical attack.** Write $I(x)$ for the twelve intensities. The lower stability constant in this review is
$$
\alpha=\inf_{xx^*\ne yy^*}\frac{\|I(x)-I(y)\|_2}{\|xx^*-yy^*\|_F}.
$$
This choice measures intensity error per unit change in the lifted object and removes the arbitrary phase and common scale. With the unnormalized DFT, **the best numerical estimate was 0.12507908217**. I minimized the squared ratio over both unrestricted complex objects with analytic gradients and BFGS, using 512 Gaussian starts and seed 18937. Of these, 394 reached the best ratio within $10^{-7}$. For one minimizing pair, taking the positive and negative spectral factors of the difference gives the following objects to eight decimals, with lifted distance one before rounding.

```text
x = (-.47882321,  .15979080+.44636087i, -.15737895+.28350890i, -.32868137+.06788618i)
y = (-.41987087, -.39859409-.01178165i,  .63061097-.07654128i,  .03813346+.02040771i)
```

**Certified bounds.** For the rounded pair exact rational arithmetic gives $\alpha<0.125079083$. The sharp global value remains unproved. A conservative rigorous bound from below is
$$
\alpha\ \ge\ (1+(64\cdot12416)^2)^{-1/2}\ >\ 1.25\times10^{-6}.
$$
A unitary four-point DFT divides all these ratios by four. To reproduce the lower bound, `crosscheck/bound.py` scales the four kernel basis matrices to Frobenius norm at most one. At $\max_i|z_i|=1$, it expresses each $z_i^5$ as a rational linear combination of real or imaginary parts of three-by-three minors multiplied by quadratic monomials. The largest column sum of absolute coefficients is at most 12416. Some minor therefore has modulus at least $1/12416$, and $\|K(z)\|_F\le4$. By homogeneity, a unit kernel matrix has a minor of modulus at least $1/(64\cdot12416)$. Each such minor is bounded by the product of the first three singular values, hence by the third singular value on the unit sphere. This gives the same lower bound on distance from a unit kernel matrix to rank at most two. Project any unit lifted difference onto the kernel with residual of norm $e$. The projected norm is $\sqrt{1-e^2}$, so $e\ge\sqrt{1-e^2}/(64\cdot12416)$. Finally the row Gram matrix in Frobenius-orthonormal coordinates exceeds the identity, checked over the rationals. The data norm is therefore at least $e$. The large gap between the two certified bounds matters if quoting a noise guarantee.

## 3. Exposure counts and prior art

All source and status checks below were made on 2026-11-29. Each native bin is one rank-one quadratic measurement, since it is the squared modulus of a linear functional. This makes unrestricted scalar *lower* bounds applicable to any choice of masks and hence to any translated probe.

- **Four sites.** Two exposures supply eight measurements. The older bound $4d-3-2\operatorname{popcount}(d-1)=9$ already excludes eight at $d=4$. Huang and Jihun Kim v3, Theorem 1.2 and Corollary 1.3, give the stronger unrestricted minimum of eleven, using Vinzant for attainability. I checked the statements and version history. The four-site optimality conclusion survives independently of that recent preprint. Their Corollary 1.4 concerns orthonormal bases. Each mask here has nonconstant transmission magnitude, so its Fourier rows need not be orthogonal. Twelve is the count for this complete-exposure design. [Bartusel, §4.2](https://publications.rwth-aachen.de/record/983400/files/983400.pdf) · [Huang–Kim v3](https://arxiv.org/html/2607.27719v3)
- **Five sites.** Three exposures supply fifteen measurements. The sharp scalar lower bound is sixteen at $d=2^2+1$. Bartusel's Theorem 4.2.7 already applies this argument to three masks. The part certified here is attainment by four consecutive positions of the specified probe. [Bartusel, Theorem 4.2.7](https://publications.rwth-aachen.de/record/983400/files/983400.pdf) · [Conca et al., Theorem 5.2](https://doi.org/10.1016/j.acha.2014.06.005)
- **Six sites.** Wang–Xu, Theorems 5.2–5.3, state 18 for general Hermitian measurements. The rank-one lower bound of 18 still allows three complete exposures. There is a slip in the final padding argument of the linked v3 proof of Theorem 5.2. Its strict inequality $4d-2\alpha(d-1)-3+\epsilon_\alpha>3d-1$ reads $17>17$ at $d=6$. For the rank-one application one can bypass that step. Parseval-normalize a putative retrieving frame by its invertible frame operator to get a smooth pure-state data map into the affine hyperplane where outcomes sum to one. It embeds $\mathbb{CP}^5$: it is injective, and a horizontal tangent $z\perp x$ in the differential kernel would give the collision matrix $xz^*+zx^*$, indefinite of rank two for $z\ne0$. Compactness finishes the embedding argument. With 17 outcomes the target is $\mathbb R^{16}$, excluded by the smooth nonembedding bound quoted immediately above the slip. Smaller frames can be padded. Even the five-site lower bound, by restriction to a coordinate subspace, excludes two six-site exposures. [Wang–Xu, pp. 27–29](https://arxiv.org/pdf/1605.08034)
- **The extra step for six.** Minwook Kim's 19-vector arXiv note leaves 18 or 19 possible. The separate manuscript's §7 applies because $d-2=4=2^2$ and $4d-6=18$. I checked the arithmetic endpoint $256(1+u)^3/(2+u)^6=4-3u^2+3u^3-3u^4/2\pmod{u^5}$. Forcing this to be an integral half-spinor class uses the external normal-bundle and K-theory argument. I have not independently verified those topological inputs. Keep the public six-site minimum conditional. [19-vector note](https://arxiv.org/abs/2608.06822) · [Classification manuscript, §7](https://raw.githubusercontent.com/rkka02/phase-retrieval-4d-5/main/paper/main.tex)

**What appears new.** Bartusel's Definition 4.1.1 is the native masked Fourier model. The paragraph after Examples 4.2.8 expressly leaves three masks undecided in dimension four. The explicit translated triple answers that particular question and adds the one-window restriction. It would overstate the source to attribute the specific three-position question to Bartusel. Searches for finite Gabor subsampling, three translates or convolution generators, small cyclic tables, masked Fourier and ptychographic uniqueness, subsequent papers, errata, GitHub/Lean formalizations and the local lab catalogue turned up no earlier result implying this precise scan. I found no superseding journal version or correction that changes the four-site conclusion. Priority remains a bounded search. [Bartusel, pp. 57–58](https://publications.rwth-aachen.de/record/983400/files/983400.pdf)

Three close comparisons explain the scope of that judgment.

- Bojarovska–Flinth's published full-orbit theorem uses every time-frequency point. Theorem 2.4 weakens the window condition while retaining all positions and restricting objects to nonvanishing entries. A generic twelve-vector theorem in the ambient frame space cannot by itself prove anything about a prescribed lower-dimensional family of translates. [Bojarovska–Flinth, §2](https://doi.org/10.1007/s00041-015-9431-0) · [Conca et al.](https://doi.org/10.1016/j.acha.2014.06.005)
- Jaming–Rathmair construct three masks on the real line. The finite multi-window Gabor construction uses additional windows. Neither source gives this single-probe three-position design on the four-point native grid. [Jaming–Rathmair](https://arxiv.org/abs/2205.08753) · [Injectivity of Multi-window Gabor Phase Retrieval](https://arxiv.org/abs/2307.00834)
- The dimension-four Wigner distribution deconvolution atlas and Lean development concern erasures of transformed coefficients. A missing scan position instead removes a physical intensity pattern, leaving linear mixtures of lifted coefficients. Bartusel's examples with zeros of the window ambiguity function likewise address the full measured orbit. [WDD atlas](https://github.com/holdonyb/wdd-arbitrary-mask-identifiability) · [Bartusel's finite-window examples](https://ps-mathematik.univie.ac.at/e/talks/ICCHA2022_Bartusel_2022-07_Bartusel_Abstract_ICCHA2022.pdf)

## 4. Independent five- and six-site certificates

I entered the stated probes independently in `crosscheck/larger.py`, using the first five or all six entries of $(1,1+i,2-i,i,-1+2i,1-2i)$ and shifts $0,1,2,3$. I formed the full Fourier measurement matrix on unrestricted complex matrix entries, then reduced it over $\mathbb F_{61}$. The primitive generator 2 supplies both a fourth root for $i$ and a primitive $N$th root. The backward factor uses the **opposite signs for both** the imaginary probe part and the Fourier exponent before specialization.

| Sites | Measurement rank | Kernel dimension | Cubic coefficient table | Exact rank mod 61 |
|---|---:|---:|---:|---:|
| 5 | 20 | 5 | 100 × 35 | 35 |
| 6 | 24 | 12 | 400 × 364 | 364 |

For each three-by-three minor $f$, I computed its symmetric trilinear coefficients by inclusion–exclusion on sums of three kernel basis vectors, allowing repetitions. This recovers the cubic coefficient columns up to invertible factors 1, 2 or 6. The modular ranks certify characteristic zero: work over the cyclotomic integer ring containing $i$ and the native Fourier root, with the compatible specialization to $\mathbb F_{61}$. The full measurement pivot minor is a unit locally at this specialization. Using those pivot columns upstairs gives a basis whose reduction is exactly the computed free-coordinate basis. A maximal coefficient minor nonzero modulo 61 therefore lifts to a nonzero characteristic-zero minor. All cubics, including each pure cube of a free coordinate, lie in the span of the minors. Rank at most two forces all these cubes to vanish over ℂ. This argument covers all objects and uses no enumeration of field-valued solutions.

I also replayed the original standard-library verifier at all three sizes. Its reported block orders match PROOF.md. Its modular step chooses rows, its exact Gaussian determinants certify the choices, and its block weight is invariant under permutations in each minor. I found no false certificate. The separate real-quintic hyperplane argument in PROOF.md is consistent as a paper argument for the specified positive product metrics. In the sign-changing case the two real linear factors leave four quadratic factors after the remaining real factors are paired, allowing the stated quintic split. This side result plays no role in any scan minimum.

## Replay and public wording

From the repository root, the following replay all independent tests and the Lean audit.

```sh
r=results/three-masks-four-sites/referee
lean/capped.sh -m 6G env PYTHONDONTWRITEBYTECODE=1 uv run --with sympy python "$r/bound.py"
lean/capped.sh -m 6G env OPENBLAS_NUM_THREADS=1 uv run --with numpy --with scipy python "$r/stability.py"
lean/capped.sh -m 6G uv run --with numpy python "$r/larger.py"
(cd lean && ./capped.sh -m 12G env LEAN_NUM_THREADS=4 lake env lean ../results/three-masks-four-sites/Check.lean)
```

The first command also runs the independent determinant-gradient proof and the spike controls. Public wording may claim exact four-site injectivity and minimality in complete exposures, five-site minimality, and the unconditional six-site upper bound. The headline Lean proofs cover four-site sufficiency. The count lower bounds enter on paper. Reserve the numerical stability estimate for a statement specifying the norms and normalization.

> On four cyclic sites, the probe (1, 1, i, 1+i) at shifts 0, 1 and 2 determines every complex object up to global phase from 12 Fourier intensities. Three complete exposures are optimal even with freely chosen masks. The four-site injectivity proof checks in Lean.
