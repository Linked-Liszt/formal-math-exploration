# What an isolated-edge scan measures

## Measurement convention

Fix a common momentum transfer Q. Use Faber–Ziman partials Hᵢⱼ=Sᵢⱼ−1, a symmetric real matrix, concentrations cᵢ>0 summing to one, and zᵢ=cᵢ[f₀ᵢ(Q)+f′ᵢ(E)+i f″ᵢ(E)]. Subtract the atomic self term Σcᵢ|fᵢ|² from the corrected coherent intensity per atom. In these units the interference signal is

    y(z) = uᵀHu + vᵀHv,       u = Re z,  v = Im z.

Thus a row W has entries (2−δᵢⱼ)Re(zᵢ conj zⱼ) for i≤j. A conventional normalized S−1 divides by |Σzᵢ|². Undo this known nonzero row scaling **before differencing**, and transform the covariance with it. Species concentrations enter exactly once per factor. A different partial convention requires its coordinate transformation. For an ASAXS contrast model the same mathematics applies to the stipulated effective amplitudes and independent partials. Solvent contrast, sample evolution, tensor resonances, polarization channels and complex cross-partials can require different forward models.

All ranks refer to independent H entries with no structural prior. For any actual schedule, including simultaneous changes at several edges, the exact answer is row(W) in upper-triangle coordinates. A target h·H is estimable iff adjoining h as a row leaves the rank unchanged. Every indistinguishable perturbation is in ker W. Row reduction gives both bases and tests each individual pair by taking h to be its unit vector. This criterion applies separately at every common Q. Transform recovered partials over that band to get band-limited PDFs. A Q-dependent mixture generally transforms into a filtered mixture, not a fixed linear combination of PDFs.

## T1. One active species

Use the **absolute** complex amplitude z=x+iy of the active species a. Let u,v denote the real and imaginary inactive vectors, let T be the inactive index set, h=Hₐₐ and g=HₐT. Then

    yₑ = C + 2 xₑ g·u + 2 yₑᶦ g·v + |zₑ|² h,
    C = uᵀH_TT u + vᵀH_TT v.

Here yₑᶦ denotes Im zₑ to distinguish it from the measured signal. This follows by splitting each quadratic form into its three blocks. Let L be the real span in ℝ² of the inactive factor pairs (uⱼ,vⱼ), and choose a basis w₁,…,w_d. If d>0, the exact rank for **any** energies is the rank of the k by (d+2) matrix with columns

    1,   (Re zₑ, Im zₑ)·w₁, …, (Re zₑ, Im zₑ)·w_d,   |zₑ|².

Indeed the inactive diagonal of any nonzero factor supplies the constant column up to a nonzero multiple, the cross columns supply precisely the d projected functions, and the active diagonal supplies the last column. If d=0 only the last column survives. Equivalently, with F having rows (1,xₑ,yₑᶦ,|zₑ|²), the kernel consists exactly of K for which (C(K),2KₐT·u,2KₐT·v,Kₐₐ) belongs to ker F. For full sampled feature rank on the d+2 columns these four entries vanish, with 2−d redundant cross equations. These coefficients span the estimable functionals. The rank is then d+2. For d=2 four selected offsets must have nonzero determinant on (1,x,y,x²+y²), equivalently the four planar points lie on neither a common line nor a common circle. For d=1 use the three-column determinant above. A straight real scan with real backgrounds gives an ordinary quadratic Vandermonde, of rank min(3,number of distinct settings) when some inactive factor is nonzero.

For example, in a ternary mixture with two noncollinear inactive factors, recovering the two cross coefficients gives an invertible two by two system for Hₐᵦ and Hₐ𝒸. The four recoverable quantities are those two individual partials, Hₐₐ, and a single known combination of Hᵦᵦ,Hᵦ𝒸,H𝒸𝒸. With a common-phase inactive background the cross coefficients instead give only one weighted sum. In a binary sample that sum can give the individual cross partial, since only one other species is present.

Differencing rows removes C. The remaining functional for a given pair of energies is the cross term at their complex displacement plus Δ|z|² times Kₐₐ. For a fully sampled scan with nonzero inactive factors the span of all reference differences has dimension one less than the absolute rank (the constant column is available); it can reach three. For example two fixed amplitudes 1 and i, and active settings 0,1,−1,i give four independent absolute rows. Fixed factors all of the same phase allow at most three absolute channels even with a varying imaginary part. Several distinct energies on the same circle can still lose one channel. Merely switching on f″ variation does not settle rank.

## T2. Several edges at a common baseline

Assume a **single** concentration-weighted baseline b=u+iv. In a window at i∈S every available z has the form b+(x+iy)eᵢ. Write n≥1, s=|S|, m=n−s and N=n(n+1)/2. Include absolute levels. A real scan below means b and all offsets are real. A complex scan permits both quadratures. The baseline can be inferred by interpolation. No reference exposure is required by the theorem. With S empty take a baseline observation alone.

Expanding gives the structural rows, viewed as functionals of K,

    C = uᵀKu + vᵀKv,
    Lᵢ = 2(Ku)ᵢ,   Mᵢ = 2(Kv)ᵢ,   Dᵢ = Kᵢᵢ,
    yᵢ(x,y) = C + x Lᵢ + y Mᵢ + (x²+y²)Dᵢ.

Use C,Lᵢ,Dᵢ in the real case. Set B to the stack of structural rows and F to the sampling matrix whose row is 1 followed by a single nonzero edge block (x,y,x²+y²), or (x,x²). Then W=FB. For incomplete sampling the exact ambiguity list is all K with BK∈ker F. Full interpolation on **each** edge suffices to make ker W=ker B, since each local polynomial's coefficients then follow from the data. Three distinct real offsets or four complex offsets passing T1's determinant test suffice per window. With a common sampled zero, two or three additional suitably chosen offsets per window suffice. This schedule is convenient but may be redundant.

**Generic rank with enough energies.**

| Active set | Real baseline and offsets | Complex baseline and offsets |
|---|---:|---:|
| s<n | min(N,1+2s) | min(N,1+3s) |
| s=n | min(N,2n) | min(N,3n−1) |

The empty scan case presumes nonzero b. The table gives maxima over factor values under the model. An exact necessary and sufficient genericity test for a particular finite plan to attain its tabulated R is
Σ det(W[I,J])²>0, summed over all R-row and R-column index sets. It is enough to exhibit one such minor. This statement allows fewer than a full interpolation schedule. The following proof shows these are genuine generic values by showing that the polynomial test succeeds somewhere, and gives smaller sufficient checks on the baseline. The nullity is N−R. For a saturated plan the **complete list of ambiguities**, even at nongeneric baseline, is C(K)=0, Dᵢ(K)=0, Lᵢ(K)=0 and, in the complex model, Mᵢ(K)=0 for i∈S. Equivalently, any estimable combination is a sum of the corresponding rows. A concrete basis in pair coordinates is obtained by setting each free column of the reduced echelon form to one in turn, all other free columns to zero, then solving for the pivot columns with a minus sign.

**Count.** Let U be the n by d matrix of baseline columns with d=1 or 2 in the two models. First suppose m≥d and U restricted to the m inactive coordinates has full column rank. Inspect a linear dependence among the structural rows. The inactive-inactive block gives the coefficient of C as zero (its diagonal contains a nonzero squared norm). For each active i the active-inactive entries of its d linear rows force all d coefficients zero by the assumed inactive rank. The active diagonals then give independence of the remaining Dᵢ. Thus R=1+(d+1)s. The rank test on the inactive rows is the nonvanishing of a d-row minor, possible generically. This also proves the result at s=0 for any nonzero baseline.

For m=0, or m=1<d, assume U has rank d (use d=1 separately for n=1, where any nonzero row suffices). Write E_T for the inactive coordinate embedding. The linear-row equations imply KU has support only on its inactive rows. For m=0 this says KU=0. For m=1 write KU=eₜwᵀ. The d by d matrix UᵀKU is then Uₜᵀwᵀ, a symmetric outer product, so w is proportional to the nonzero baseline row at t, regarded as a column. Its trace is C(K)=0; hence w=0. The remaining conditions are precisely

    KU=0,     Kᵢᵢ=0 for i∈S.

Put q=n−d and choose a full-row-rank q by n matrix P with ker P=col U. Then K=PᵀAP uniquely for symmetric q by q matrices A: the symmetric bilinear form descends to the quotient by col U. With pᵢ the columns of P, the diagonal equations are pᵢᵀApᵢ=0. Their generic rank is min(s,q(q+1)/2). To see attainability, choose as many of the standard vectors of ℝ^q as needed, followed by their distinct two-vector sums. Their outer products are independent up to q(q+1)/2 by examining off-diagonal entries first. Here s≥q, so all standard vectors can be used. Extra columns can be chosen freely. For q=0 the quotient contributes zero unknowns. This construction gives full row rank P and a nonzero minor of the symmetric-square evaluation matrix. Other required generic conditions (including Uₜ≠0 when m=1) can be imposed simultaneously: in that case the active columns already span ℝ^q, so eₜ is outside the row space of P. Choose any basis of ker P for U. Equivalently require the indicated minor in the rows ((2−δⱼₗ)pⱼᵢpₗᵢ)ⱼ≤ₗ explicitly nonzero, in addition to the stated rank conditions. The nullity is max(0,q(q+1)/2−s), which simplifies to the table.

The computed maxima are universal upper bounds: the construction and counts hold on a nonempty open dense set (choose quotient coordinates on a nonzero pivot chart; there the entries of P are rational functions of U). A larger minor vanishing on this open set is the zero polynomial. In the real all-edge case with every bᵢ nonzero the result holds without further baseline genericity: scale off-diagonal unknowns to bᵢbⱼKᵢⱼ. The equations Kb=0 become zero incident sums at every vertex of the complete graph. The transpose incidence kernel consists of vᵢ+vⱼ=0 along every edge; a triangle and connectedness force all vᵢ=0 for n≥3. This gives n(n−3)/2 free directions. For n=4 and unit baselines, order off-diagonals 12,13,14,23,24,34. All null vectors have the form (p,q,−p−q,−p−q,q,p) with zero diagonals.

**Minimum settings for complete separation.** When the ideal family spans all N columns, N energies are necessary and sufficient: choose a basis of the spanning rows, e.g. by exact elimination of a larger interpolating plan. Fewer than N scalar observations cannot have rank N. The following are minimal edge counts, any subset of that size for generic baselines and suitably chosen settings.

| n | Real | Complex |
|---|---|---|
| 1 | baseline alone, one energy | same |
| 2 | one edge, three energies | one edge, three energies |
| 3 | three edges, six energies | two edges, six energies |
| 4 | impossible | three edges, ten energies |
| ≥5 | impossible | impossible |

Independent-row selection specifies which settings to keep on a given discrete candidate list; a universal list of photon energies in eV cannot be inferred from composition alone. The fit should subsequently use all exposures allowed by the noise design.

**Worked complex quaternary.** Take concentration-weighted baseline b=(1+i,2+4i,3+2i,4+3i). Use the baseline once and offsets 1,−1,i on each of the first three species. In that row order and lexicographic upper-triangle order this ten by ten integer matrix has determinant −256000 by elimination. The verifier checks rank ten and Lean proves it directly by linear independence. Positive concentrations can be taken as 1/4 each with atomic factors four times these amplitudes.

**Intermediate and nonideal models.** Freezing v but retaining it in a real-offset scan adds vᵀKv to the constant. With some inactive species and nonzero inactive real baseline the rank is still 1+2s by the same block argument. With all species active, L,D span the real-model rows and uᵀKu is redundant. The frozen imaginary term adds one precisely if some K with diag K=0 and Ku=0 has vᵀKv≠0. For generic u,v the rank is min(N,2n+1): whenever a nonzero K survives the real model its quadratic form is nonzero for generic v. Conversely using complex offsets against an entirely real common baseline leaves M=0 on every edge, even if |t|² varies strongly. If the inactive factors are constant *within* each window but have different baselines across windows, stack the local four-row expansions with their own b. Neither the shared C nor the tabulated caps follow. For example, assign local real baselines (1,2,3,4), (2,1,3,5), (3,1,4,2), (4,3,2,1) to the four respective windows, with −1,0,1 added to the active coordinate. Exact elimination in the verifier gives rank ten despite every local change being real. For actual smooth cross-edge variation use W itself.

## T3. Noise for each estimable target

Fix upper-triangle Euclidean parameter coordinates (an unweighted unit change in a cross partial is one unit). Use calibrated positive-definite covariance Σ for the chosen data units. Let A=Σ^(−1/2)W. For a thin SVD A=U diag(σⱼ)Vᵀ retaining the r positive values, the optimal linear unbiased estimate of hᵀH for h∈row(A) has noise SD

    g(h) = sqrt[ Σⱼ (vⱼᵀh)² / σⱼ² ].

Indeed a whitened estimator α must satisfy Aᵀα=h. The minimum-norm solution is U diag(1/σⱼ)Vᵀh; other solutions add an orthogonal noise term. The same number is its worst error per unit deterministic whitened noise norm. On a singular direction vⱼ it is 1/σⱼ, and the worst unit-target gain on the observable subspace is 1/σᵣ. Shared-reference differences have covariance DΣDᵀ. Keeping both originals and redundant differences requires accounting for singular covariance or using an independent coordinate system. Changing the units of H changes singular values.

**Binary at one edge.** For three settings let the rows in the order aa,ab,bb be w₁,w₂,w₃ (complex weights allowed). Define d=w₁·(w₂×w₃). The data-space coefficients for h are αᵢ=h·(wⱼ×wₖ)/d for cyclic i,j,k, so g²=αᵀΣα if d≠0, by the adjugate identity. In a real scan, for total active amplitudes zᵢ and fixed inactive amplitude β, y(z)=Hₐₐz²+2βHₐᵦz+β²Hᵦᵦ. The three coefficients for datum i in the three partial estimates respectively are

    (1, −(zⱼ+zₖ)/(2β), zⱼzₖ/β²) / ((zᵢ−zⱼ)(zᵢ−zₖ)).

These are the coefficients of the Lagrange cardinal polynomials. The shrinking spacings explain why a formally invertible design can give large errors.

**Ternary at two edges.** A minimal symmetric real schedule consists of the baseline and offsets ±tᵢ on each of two edges. The five estimable coordinates are C,L₁,D₁,L₂,D₂ with Lᵢ and Dᵢ as in T2. For a target h=aC+Σ(bᵢLᵢ+dᵢDᵢ), its unique data coefficients are

    α₀ = a − Σ dᵢ/tᵢ²,       αᵢ± = dᵢ/(2tᵢ²) ± bᵢ/(2tᵢ).

They follow by central first and second differences. Thus g²=αᵀΣα, including the covariance from reusing the baseline. In particular independent equal unit noise gives g(Lᵢ)=1/(√2 |tᵢ|), g(Dᵢ)=√(3/2)/tᵢ². For generic nonzero real baselines, one missing mode has K₁₂ free, K₁₃=−u₂K₁₂/u₃, K₂₃=−u₁K₁₂/u₃, K₃₃=2u₁u₂K₁₂/u₃² and zero active diagonals. In the full-rank complex case take six independent rows. For any number ≥6 of observations the closed form is g²=hᵀadj(G)h/det G, G=WᵀΣ⁻¹W (6 by 6). In particular g² for pair j is the complementary 5-row principal minor divided by det G. This follows from the normal equations. A rank-deficient general schedule uses the thin-SVD formula above.

For an explicit minimal complex schedule, rotate the common phase to make the third baseline (β,0), β≠0. Use baseline and real offsets ±p, ±q on edges 1 and 2 respectively, plus a pure imaginary offset ir on edge 1, all nonzero. Compute C,L₁,L₂,D₁,D₂ by the preceding central formulas. Let M₁=(y₁(ir)−C−r²D₁)/r. Provided v₂≠0, solve in this order:

    H₁₁=D₁,   H₂₂=D₂,
    H₁₂=(M₁/2−v₁D₁)/v₂,
    H₁₃=(L₁/2−u₁D₁−u₂H₁₂)/β,
    H₂₃=(L₂/2−u₁H₁₂−u₂D₂)/β,
    H₃₃=(C−|b₁|²D₁−|b₂|²D₂−2 Re(b₁ conj b₂)H₁₂−2β(u₁H₁₃+u₂H₂₃))/β².

For any h, substitute these expressions into h·H to obtain the six coefficients α and g²=αᵀΣα without an eigensolve. In particular the denominator v₂ exhibits directly why an independent imaginary-background direction can be poorly conditioned. The offsets illustrate the algebra; actual fixed energy tables may not admit quadrature-aligned offsets.

**Certified lower bound on signal gain.** For any nonzero r by r minor Δ of A, and r>1,

    σᵣ(A) ≥ |Δ| [(r−1)/‖A‖_F²]^((r−1)/2).

An r-row/column restriction is a composition with contractions, so each of its r singular values is at most the corresponding σⱼ(A) by the min-max principle. Their product is |Δ|. Apply arithmetic-geometric mean to the first r−1 squared singular values. For r=1 use |Δ| itself. This certifies an upper bound on the worst noise gain if r is the rank; otherwise it certifies the leading r-dimensional subspace. Directed interval bounds on the determinant and norm suffice. A sharper rational test for full column rank checks G−s²I positive definite by its leading principal minors. For rank r<N one may instead use a basis of the observable subspace and its metric, or use the minor bound directly. A verified spectral error bound ‖δA‖₂≤ε gives σᵣ(A+δA)≥σᵣ(A)−ε by the same min-max principle. It does not fix the singular vectors.

**Illustrative forward-scattering examples.** Entries below are data-to-partial SDs for independent unit-variance absolute interference intensities per atom and atomic concentrations from the formula unit. Both Fe and O use their energy-dependent tabulated forward factors (small-Q limit), including f₂. Each row uses three equal-precision measurements below the Fe K edge. The values describe contrast only; physical photon counts, Q dependence, absorption corrections and compound near-edge structure would change a beamtime calculation. Energies A,B,C,D are 6746.54, 6855.65, 6966.54, 7079.22 eV. The verifier embeds the four table entries per species, treats their printed decimals as rational numbers, and certifies the worst gain by bisection. [CXRO Fe](https://henke.lbl.gov/optical_constants/sf/fe.nff) · [CXRO O](https://henke.lbl.gov/optical_constants/sf/o.nff)

| Composition | Energies | Fe–Fe SD | Fe–O SD | O–O SD | Worst unit-combination SD |
|---|---|---:|---:|---:|---:|
| FeO | B,C,D | 6.062 | 16.473 | 44.678 | 48.002 |
| FeO | A,C,D | 3.690 | 10.109 | 27.632 | 29.653 |
| Fe₂O₃ | A,C,D | 5.766 | 10.530 | 19.189 | 22.634 |

## T4. Which energies and how much time?

A design needs a specified functional and noise law. Assume independent corrected intensities of variance sₑ²/tₑ at dwell tₑ, fixed total time T, known sₑ>0, and zero time permitted. This covers an ideal Poisson counting model locally after plugging in predicted rates and correction factors. A uniform photon budget is the same calculation with t measured in incident photons and s expressed per photon. Sample-dependent rates or systematic errors can change the answer.

**Finite energy menu, arbitrary complex factors and specified k.** For target h minimize Σ sₑ|αₑ| subject to Σ αₑwₑ=h and at most k nonzero αₑ. For a minimizer assign tₑ=T sₑ|αₑ|/Σsⱼ|αⱼ|. The optimum SD is the minimum objective divided by √T. Cauchy–Schwarz on Σαₑ²sₑ²/tₑ proves both statements. On any candidate support the objective is linear after splitting signs. An optimal solution can be chosen with linearly independent support: for dependent selected rows a null perturbation preserves unbiasedness, and the objective is affine until a coefficient hits zero. Move in a nonincreasing direction to such a breakpoint (a direction decreasing all the way to infinity is impossible). Thus enumerate independent subsets of size ≤min(k,rank W), solve for α, retain the least objective. This is a small exact optimization on a single edge of rank at most four. If no feasible subset exists the target is unidentified. A dual certificate is a vector p with |wₑ·p|≤sₑ and h·p=Σsₑ|αₑ|. For exactly k distinct settings each required positive, an optimum using fewer points may only be an infimum, unless extra settings also achieve the dual equality.

**Continuous real scan, common per-time noise s.** Let the attainable active real contrast t fill [l,r], m=(r+l)/2, H=(r−l)/2>0. The ordinary differential divided by its contrast span measures the derivative at the midpoint *exactly* for a quadratic response. Thus the species-a combination defined by the full-window differential is Lₐ+2mDₐ in offset coordinates. For that target use t=l,r and split the time equally: SD=s/(H√T). Indeed any unbiased slope estimator in the rescaled coordinate x=(t−m)/H must have Σαᵢxᵢ=1 and hence Σ|αᵢ|≥1. The endpoint secant attains equality and cancels the unknown quadratic nuisance for the centered slope. Energy positions are chosen by extrema of the scattering **contrast** on the allowed energy interval. Endpoints in photon energy suffice when contrast is monotone. Under unequal per-time noise the secant on these same two points has dwell ratio s_l:s_r; globally optimize over the allowed points as above.

If the requested combination instead is the derivative at a fixed t₀ (e.g. Lₐ at reference offset zero, or the cross-only term at zero **absolute** active amplitude), the center generally changes. Set z=(t₀−m)/H. Below are exact optimal weights for the derivative with respect to x, then divide all weights and the SD by H for t. Time fractions are proportional to |α|.

* For |z|≤1/2 let b=sign(z), taking b=1 at zero, and v=2z−b. Sample v,b and use the secant, αᵥ=−1/(b−v), α_b=1/(b−v). The midpoint is z. Its absolute weight sum is 1/(1−|z|). The quadratic p(x)=b[2((x−v)/(b−v))²−1] stays in [−1,1] on the interval: the farthest endpoint from v is b. At both sample points p agrees with the signs of the weights. Thus any unbiased rule has Σ|α|≥p′(z), attaining equality here.
* For |z|≥1/2 sample −1,0,1. The weights z−1/2, −2z, z+1/2 are the derivatives of the cardinal quadratics there. Their absolute sum is 4|z|. The feasible polynomial sign(z)(2x²−1) certifies optimality by the same argument. These settings are optimal when k≥3. If k=2 and |z|<1, a quadratic-exact two-point rule must be a secant with midpoint z, so choose the longest such chord (the first formula for the nodes). For |z|≥1 two distinct allowed points cannot have that midpoint. A single energy cannot estimate a derivative with unknown intercept and curvature.

Thus a distant reference has two distinct uses: it can widen the available contrast span, and its absolute level can supply C when difference data omit it. A baseline exposure adds no new exact rank if its row is already interpolable; it can still reduce noise. In an all-edge real scan its structural row is already a linear combination of the linear rows. A far energy with materially different inactive amplitudes must enter as its own physical weight row.

For the illustrative FeO menu in T3, optimizing the Fe–O partial itself with at most three settings and unit per-time SD selects A,C,D. The exact enumeration gives time fractions approximately 0.31029, 0.50010 and 0.18962, and an SD of 16.34836/√T. The T3 table used unit variance at *each* exposure; matching that total time means T=3 here.
