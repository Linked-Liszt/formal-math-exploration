# Error bars from observed Laue directions

## T1. A deterministic projective bound

Write $a=A/\|A\|_F$, $b=\hat A$, $\|b\|_F=1$. The inner product $X:Y=\sum_{r,j}X_{rj}Y_{rj}$ makes matrices a nine-dimensional Euclidean space. Let $q_i$ be any nonzero representative of the measured unsigned line and $P_i=I-q_iq_i^T/(q_i^Tq_i)$. The data operator has blocks $T_i X=\sqrt{w_i}P_iXh_i$. All norms of stacked residuals are Euclidean. The Lean definition of `gram d X Y` is $\langle TX,TY\rangle$. This avoids square roots of rational weights.

Let $\alpha_i$ be the acute angle between $Ah_i$ and $q_i$, with $0\le\alpha_i\le\theta_i\le\pi/2$. Expansion gives $\|P_i v\|^2=\|v\|^2-(q_i^Tv)^2/\|q_i\|^2$. Thus $\|P_i a h_i\|^2\le\|a h_i\|^2\sin^2\theta_i$. The theorem `angular_of_cosine` proves this step from the squared cosine inequality, including the normalization of $q_i$. Rowwise Cauchy–Schwarz gives $\|a h_i\|^2\le\|a\|_F^2\|h_i\|^2=\|h_i\|^2$. Hence
$$\|Ta\|\le\epsilon_*:=\sqrt{\sum_i w_i\|a h_i\|^2\sin^2\theta_i}
\le E:=\sqrt{\sum_i w_i\|h_i\|^2\sin^2\theta_i}.$$
$E$ uses the supplied angular caps and observed design. The generally tighter $\epsilon_*$ uses unknown true lengths.

Write $c=a:b$ and $y=a-cb$. Then $y:b=0$ and $\|y\|_F^2=1-c^2$. This is the squared sine of the angle between the two matrix lines, irrespective of either sign. Assume $s>0$ and $\|TX\|\ge s\|X\|_F$ on $b^\perp$. The triangle inequality gives
$$s\sqrt{1-c^2}\le\|Ty\|\le\epsilon_*+|c|\|Tb\|\le E+\|Tb\|.$$
This holds for any fit, including a rounded fit. Both $\|Tb\|$ and the lower bound $s$ refer to the *same observed* operator and fitted line. Lean proves the observable conclusion in `perturbation`.

If $b$ minimizes $\|TX\|$ over the unit sphere, homogeneity gives $\|TX\|^2\ge\|Tb\|^2\|X\|_F^2$ for all $X$. Apply this to $b+t y$. The constant term cancels and the coefficient of $t$ is $2\langle Tb,Ty\rangle$. A quadratic polynomial nonnegative for every real $t$ with zero constant has zero linear coefficient. Thus $\|Ta\|^2=c^2\|Tb\|^2+\|Ty\|^2$. This proves $\sqrt{1-c^2}\le E/s$, including tied minimum singular values whenever the stated positive complement bound holds. Lean's `minimum` starts from minimization on the actual unit sphere. The right singular vector for the smallest singular value supplies such a minimizer in exact arithmetic. Numerically small stationarity error alone does not justify dropping the residual.

## T2. Rational certificate

Use any rational nonzero matrix $b_0$ representing the fit. Its normalization may involve a square root. Select a nonzero pivot $p$ in its nine row-major entries. For every other coordinate $j$, take $e_j-(b_{0j}/b_{0p})e_p$ as column $C_j$. Each is orthogonal to $b_0$. Every $X$ in the complement is $Cx$ with $x$ precisely its eight free entries, since the orthogonality equation fixes entry $p$.

Let $v_{ij}=C_jh_i$ (reshape each column as a matrix). Form two rational matrices
$$H_{jl}=\sum_i w_i\left(v_{ij}^T v_{il}-
\frac{(v_{ij}^Tq_i)(q_i^Tv_{il})}{q_i^Tq_i}\right),\qquad
M_{jl}=C_j:C_l.$$
The denominators require only squared rational norms. $C$ usually has nonorthonormal columns, so using $M$ here is essential. For rational $s>0$ check $H-s^2M=L\operatorname{diag}(p)L^T$, with every $p_j\ge0$. For $X=Cx$ the difference $\|TX\|^2-s^2\|X\|_F^2$ equals $\sum_j p_j((L^Tx)_j)^2\ge0$.

In Lean, `ldl_sound` takes spanning complement columns and the finite array of coefficient equalities, expands both forms and proves the lower bound. `certificate_sound` accepts the equivalent restricted sum-of-squares identity. Both theorems work over the reals and therefore accept exact rational constants. The fixtures use the second interface and check the polynomial identity directly against the original blocks. The Python producer eliminates one coordinate, performs exact rational LDLᵀ, and checks every reconstructed entry. It uses strictly positive pivots. This suffices for any $s$ strictly below the gap. For automatic selection it first checks the unshifted form for positive definiteness and then halves a candidate starting at one. If the unshifted form is positive definite, continuity gives a sufficiently small successful candidate. An exactly sharp, singular shifted form can be rejected by this producer.

## T3. Two geometries at fixed weighted input energy

For $n=1,10$, use the four primitive Miller vectors $(\pm n,\pm n,1)$, both signs independent. Use their own lines as the *measured* directions, with unit representatives $h_i/\sqrt{2n^2+1}$ and weights $1/(2n^2+1)$. Thus $b=I/\sqrt3$ has zero residual and $\sum_iw_i\|h_i\|^2=4$ in both cases. The actual map is allowed to differ from this identity fit within the line tolerances. With trace-zero matrices as its complement the witnesses in `Fixtures.lean` certify $s=1/2$ and $1/20$. The only eliminated entry is $X_{22}=-X_{00}-X_{11}$ (zero-based indices). Lean expands the four measured blocks, checks eight positive pivots per frame and both exact identities, and proves the resulting $4\sin\theta$ and $40\sin\theta$ uniform error bars in `fixture_bars` for $0\le\theta\le\pi/2$.

There is a real loss of conditioning along this family. On the unit trace-free test matrix $X=e_1 e_3^T$ in one-based indices, $Xh_i=e_1$. Since each projector is a contraction, $\|TX\|\le2/\sqrt{2n^2+1}$. Thus even the optimal gap vanishes in the large-$n$ limit. The normalized Miller lines approach the zone $z=0$ and coalesce in pairs as unsigned lines. These are ideal reciprocal directions. No incident beam, detector aperture or diffracted intensity is assumed for the fixtures.

## T4. From the scale line to strain components

### Reference-frame small strain (component bound in Lean)

Use a known, oriented reference reciprocal basis $B_0$ in the reporting frame. The sign branch is fixed to agree with the reference orientation, and $a:b\ge0$ is required for the following comparison. Equivalently one may first make the bound for the closest sign. For a well-resolved invertible fit the positive-determinant branch can be certified in a right-handed basis: if $\|a_{\rm closest}-b\|_F<\sigma_{\min}(b)$, the segment between them is nonsingular, so they have the same determinant sign. A known large rigid rotation should be removed before using an infinitesimal-strain convention.

Directions leave overall lattice length free. Choose the reciprocal representative with the same Frobenius norm as $B_0$. With $C=\|B_0\|_F B_0^{-1}$ the relative reciprocal map is $G=aC$, and the estimate is $\hat G=bC$. The nominal undeformed basis gives $G=I$. Our reported linear strain is
$$S(b)=-\operatorname{dev}\operatorname{sym}(b C-I),\quad
\operatorname{sym}H=(H+H^T)/2,\quad\operatorname{dev}H=H-\operatorname{tr}(H)I/3.$$
The minus sign converts a reciprocal distortion to the direct-lattice convention at first order. Matrix entries are tensor shear components, without engineering factors of two.

Write $S_{ij}(X)=X:K^{ij}$ with
$$K^{ij}_{pq}=-(\mathbf1_{p=i} C_{qj}+\mathbf1_{p=j} C_{qi})/2
                  +\mathbf1_{i=j} C_{qp}/3.$$
For any T1 bound $\delta\ge\sqrt{1-c^2}$ one may cap $\delta$ at one. In the chosen sign branch $0\le c\le1$ and $1-c=(1-c^2)/(1+c)\le\delta^2$. Thus $\|a-b\|_F\le\|a-cb\|_F+1-c\le\delta+\delta^2$. Taking the contraction with $K^{ij}$ gives
$$|S_{ij}(a)-S_{ij}(b)|\le\|K^{ij}\|_F(\delta+\delta^2).$$
Lean's `component_error` checks the coefficient formula and this inequality. For a minimizing fit and uniform error $\theta$ in radians take $D=(\sum_i w_i\|h_i\|^2)^{1/2}$, $\delta\le D\theta/s$. The leading component constant is explicitly $D\|K^{ij}\|_F$. The projective-to-linear second-order term is at most $\|K^{ij}\|_F(D\theta/s)^2$.

### Small-strain remainder for direct-lattice reporting (paper)

The direct deformation in this gauge is $F=G^{-T}$. For $G=I+J$ one has
$$F-I=-J^T+(J^T)^2(I+J^T)^{-1}.$$
An observable upper bound on $\|J\|_F$ is $\rho=\|b C-I\|_F+\|C\|_{\rm op}(\delta+\delta^2)$. If $\rho<1$, then $\|(I+J^T)^{-1}\|_{\rm op}\le1/(1-\rho)$. Symmetrization and trace removal are Frobenius-orthogonal projections, so the remainder in each direct small-strain component is at most $\rho^2/(1-\rho)$. In particular the error of the reported $S_{ij}(b)$ relative to $[\operatorname{dev}\operatorname{sym}(F-I)]_{ij}$ is at most
$$\boxed{\|K^{ij}\|_F\,\delta+\|K^{ij}\|_F\,\delta^2+\rho^2/(1-\rho).}$$
Only the last term approximates the strain convention. It can persist even at zero centroid error. The homogeneous scale has been fixed explicitly. If the desired physical direct deformation is $\lambda F$, the trace-free strain scales by $\lambda$. A prior $|\lambda-1|\le\gamma$ adds at most $\gamma\rho/(1-\rho)$, since $\|F-I\|_F\le\rho/(1-\rho)$. A direction-only measurement cannot give a scale-dependent finite-strain guarantee uniformly in $\lambda$.

### Rotation-independent polar alternative (paper)

For a large change of orientation, define the direct right stretch $U=(G^TG)^{-1/2}$ and report its relative principal stretches as $V=3U/\operatorname{tr}U$. The trace-free Biot tensor $V-I$ in this mean-direct-stretch gauge is exactly invariant under changing either sign or scale. Use hats for fit quantities. Assume $bC$ is nonsingular and set $\eta=\|C\|_{\rm op}(\delta+\delta^2)/\sigma_{\min}(bC)<1$. After aligning signs, for every $v$, $\|(G-\hat G)v\|\le\eta\|\hat Gv\|$. Squaring the two triangle inequalities bounds $G^TG$ between $(1\mp\eta)^2\hat G^T\hat G$ in positive-matrix order. Inversion reverses the order and the positive square root preserves it. Consequently $\hat U/(1+\eta)\preceq U\preceq\hat U/(1-\eta)$. Taking traces bounds the scalar normalizations in the same ratios. Therefore
$$\frac{1-\eta}{1+\eta}\hat V\preceq V\preceq\frac{1+\eta}{1-\eta}\hat V.$$
Every component of $V-\hat V$ is bounded in absolute value by its spectral norm, at most $2\|\hat V\|_{\rm op}[\eta+\eta^2/(1-\eta)]$. This version compares two exact scale-invariant strain tensors and needs no small-rotation assumption.

## Statistical extension (paper)

For a fixed design, an exact minimizing fit and a deterministic floor $s\ge s_0>0$ almost surely, T1 applies pathwise using the actual acute line errors $\alpha_i$. Align the fitted unit matrix sign to the fixed true unit matrix. The squared chord is $2(1-|a:b|)\le2\sin^2\angle(a,b)$. In row-major coordinates, for every unit test vector $v$, $\operatorname{Var}(v^Tb)\le\mathbb E[(v^T(b-a))^2]\le\mathbb E\|b-a\|^2$. Hence
$$\operatorname{Cov}(b)\preceq \frac{2}{s_0^2}\sum_i w_i\|h_i\|^2\mathbb E[\alpha_i^2]\ I_9.$$
Independence is unnecessary here. For independent centered signed angular errors use their variances, or trace tangent covariances for centered exponential-map angular errors inside the acute chart. Bias contributes its squared norm. Variance of a nonnegative angle alone omits the squared mean. If the gap is random without a deterministic floor, keep $1/s^2$ *inside* the expectation. Postselection on a measured gap can change the error distribution.

There is also a directional first-order covariance. At noiseless data with one-dimensional kernel, let $T_0$ be the operator, $J=T_0|_{a^\perp}$ and $a h_i=\ell_i u_i$ for signed unit representatives. For tangent perturbations $u_i'(0)=\xi_i$, $T'_i(0)a=-\sqrt{w_i}\ell_i\xi_i$. The unit minimum eigenvector is differentiable locally at a simple eigenvalue (fix its sign). Its derivative is tangent to the sphere. Differentiating $T^TT b=\lambda b$ there and projecting onto $a^\perp$ gives $J^TJ b'=-J^T T'a$, since $T_0a=0$. Thus for independent tangent errors with covariance $\Sigma_i$, the tangent linear response has covariance
$$J^\dagger\operatorname{blockdiag}(w_i\ell_i^2\Sigma_i)(J^\dagger)^T.$$
This last formula describes the derivative estimator and permits anisotropic spot uncertainties. The first inequality above bounds the nonlinear estimator under its gap-floor assumption.
