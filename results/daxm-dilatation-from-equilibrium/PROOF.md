# PROOF — dilatation from deviatoric strain, equilibrium and a free surface

Everything below is unverified until the coordinator has re-checked it. Each item says where it stands:
**[Lean]** proved in `Check.lean` (theorem named); **[paper]** complete argument here; **[classical]** a standard
theorem quoted, not re-proved; **[exact]** checked in rational arithmetic by `verify.py`; **[numerical]** floating
point, by `verify.py --numerics`.

Notation. Ω ⊂ ℝ³ open (the sample, or the mapped part of it); ε = e + (θ/3)I the elastic (lattice) strain, e
traceless and measured, θ = tr ε unknown; C(x) the stiffness of the grain at x, i.e. a fixed single-crystal stiffness
C₀ rotated by the measured orientation R(x); σ = C : ε. A(x) := (C(x) : I)/3, so that σ = C : e + θ A.
Γ_N ⊂ ∂Ω is the part of the boundary known to be traction free (relatively open). Body force b known (b = 0 unless
stated).

**Equilibrium in weak form.** σ ∈ L¹_loc(Ω) and
(W1) ∫_Ω σ : ∇v dx = ∫_Ω b·v dx for all v ∈ C_c^∞(Ω; ℝ³);
(W2) (free surface) the same identity for all v ∈ C^∞(ℝ³; ℝ³) vanishing in a neighbourhood of ∂Ω \ Γ_N, when ∂Ω is
Lipschitz near Γ_N.
(W1) is div σ + b = 0 in the sense of distributions; it contains traction continuity across every grain boundary.
(W2) adds σn = 0 on Γ_N. Nothing else is assumed: no compatibility, no constitutive law for plasticity, no
smoothness of σ across interfaces.

---------------------------------------------------------------------------------------------------------------------

## 1. Cubic and isotropic crystals: the continuum theorem (target T2a, T2d, T2e)

**Lemma 1.1 (tensor algebra) [Lean: `cubicRotated_one`, `trace_cubicRotated`; exact: E1].** For cubic C₀ with
constants C11, C12, C44 and any orthogonal R, the rotated stiffness satisfies C : I = (C11 + 2C12) I = 3K I and
tr(C : e) = 3K tr e. Hence C maps traceless tensors to traceless tensors, and
σ = s + Kθ I, s := C : e (traceless, known pointwise from the data), mean stress p := tr σ/3 = Kθ.

*Proof.* In the crystal frame C₀ : I = (C11 + 2C12)I and tr(C₀ : e) = (C11 + 2C12) tr e by inspection; rotation
gives R (C₀ : (Rᵀ I R)) Rᵀ = (C11 + 2C12) R Rᵀ and the trace is invariant under conjugation. The isotropic case is
C11 − C12 = 2C44. ∎

The same holds for a multi-phase aggregate of cubic phases, with K = K(x) piecewise constant.

**Theorem 1.2 (uniqueness) [paper].** Let Ω be open and connected, C(x) cubic in every grain (any orientations,
any number of grains, any grain shapes), K(x) > 0 measurable. Suppose θ₁, θ₂ ∈ L¹_loc(Ω) both make σᵢ = C : e + θᵢ A
satisfy (W1) with the same data e and b. Then K(θ₁ − θ₂) equals a constant c a.e. on Ω. If in addition both satisfy
(W2) and Γ_N has positive surface measure, then c = 0, i.e. θ₁ = θ₂ a.e.

*Proof.* By Lemma 1.1, σ₁ − σ₂ = q I with q := K(θ₁ − θ₂) ∈ L¹_loc. (W1) gives ∫ q div v = 0 for all
v ∈ C_c^∞(Ω; ℝ³), i.e. ∇q = 0 in 𝒟′(Ω). A distribution with zero gradient on a connected open set is a constant
[classical: e.g. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Thm 3.1.4′]; so q = c a.e.
For the second claim take x₀ ∈ Γ_N and a ball B around x₀ with B ∩ ∂Ω ⊂ Γ_N and ∂Ω ∩ B Lipschitz. For
v = ψ w with ψ ∈ C_c^∞(B) and w ∈ ℝ³ constant, (W2) and the divergence theorem (valid for Lipschitz domains) give
0 = ∫_Ω c div v = c ∫_{∂Ω} ψ (w·n) dS. If c ≠ 0 then ∫ ψ n dS = 0 for every ψ ∈ C_c^∞(B), so the vector measure
n dS vanishes on B ∩ ∂Ω, which is impossible since |n| = 1 and B ∩ ∂Ω has positive surface measure. ∎

**What this covers (T2a).**

1. *Grain boundaries.* Nothing special is needed: the argument is distributional and never splits Ω into grains.
   For a piecewise-smooth field the weak form (W1) is equivalent to the strong equation in each grain plus traction
   continuity [σ]n = 0 on each interface; with σ = s + pI this reads
   [p] = −n·[s]n (the pressure jump is *known* from the data), and [s n]_tangential = 0 (two data checks).
   So p jumps, but θ = p/K is still determined on both sides: the constant does not change across an interface.
2. *Multiply connected bodies, internal voids.* Uniqueness only uses connectedness of Ω, so holes and handles do not
   matter for uniqueness. They matter for existence (Section 2: extra circulation conditions). The surface of a
   void is a free surface too. If the void is empty, it is part of Γ_N and gives extra anchoring and extra checks.
   If it holds gas at pressure P, use σn = −Pn there.
3. *Regions not connected to a free surface; partial maps.* Apply the theorem with Ω replaced by the mapped open set
   M (equilibrium holds on any open subset). θ is determined up to one constant on each connected component of M.
   The constant is fixed on a component whose boundary shares a piece of positive area with Γ_N (and the map
   reaches that surface), or by any single scalar measurement of θ inside it.
4. *One energy-scan voxel; one reflection.* An energy scan at one voxel gives θ there and fixes the constant of the
   whole component. Even one spot energy suffices: the d-spacing of reflection n gives ε_nn = n·e n + θ/3, and
   n·e n is known [exact: E3, "one spot energy"].
5. *No free surface reached and no energy scan:* exactly one undetermined constant per component. A uniform external
   pressure P on the whole boundary is this constant mode (σ ↦ σ − P I leaves e unchanged): it is undetectable.

**What the theorem does not need (T2d, T2e).**
- *Compatibility.* Only the constitutive relation σ = C : ε_el and equilibrium are used. The elastic strain of a
  plastically deformed crystal is incompatible (curl curl ε_el ≠ 0, the dislocation content); this is irrelevant.
- *Plastic strain.* Slip does not change the lattice spacing. The measured lattice strain is the elastic strain
  plus any eigenstrain that changes the stress-free lattice. If that eigenstrain is isotropic, ε* = (θ*/3) I
  (thermal expansion, solute or defect swelling in a cubic crystal), e is unchanged. The theorem then returns the
  *elastic* dilatation θ_el, and an energy scan returns θ_lat = θ_el + θ*. An anisotropic eigenstrain changes e and
  is not covered.
- *The stress-free lattice parameter d₀ (cubic).* White-beam Laue measures the cell shape. For a cubic reference the
  reference shape is a cube whatever d₀ is, so e needs no d₀. θ_el needs only K. A non-cubic reference needs the
  reference c/a (or axial ratios).
- *Body forces.* With b known, ∇p = −div s − b. Gravity is negligible: ρg ≈ 10⁵ N m⁻³ changes p by about 10 Pa over
  100 µm, i.e. θ by about 10⁻¹⁰.
- *Residual versus applied stress.* Any self-equilibrated or externally loaded state is allowed, provided the anchor
  surface is really traction free (or its traction is known: then p = −n·s n − t_n there).
- *Elastic-constant scale.* If all of C is off by a common factor λ, s and p scale by λ and K by λ, so θ = p/K is
  unchanged. Only errors in the anisotropy ratios and in K relative to C11 − C12 and C44 propagate.

---------------------------------------------------------------------------------------------------------------------

## 2. Consistency conditions (target T2b)

Three equations ∇p = −div s − b for one unknown: the data must satisfy compatibility conditions, and their
violation is a built-in check of data quality and of the model.

**Proposition 2.1 (complete condition) [classical].** Let Ω be a bounded connected Lipschitz domain, s ∈ L²,
Γ_D := ∂Ω \ Γ_N, V := {v ∈ H¹(Ω)³ : v = 0 on Γ_D}. There is p ∈ L²(Ω) with σ = s + pI satisfying (W1)–(W2) iff
∫_Ω s : ∇v = ∫ b·v for every v ∈ V with div v = 0.

*Proof sketch.* The map B : L² → V′, p ↦ (v ↦ ∫ p div v), has closed range by the Nečas inequality
‖p‖_{L²/ℝ} ≤ C sup_v ∫ p div v / ‖v‖_{H¹} (the inf-sup or LBB condition of Stokes theory; Girault and Raviart,
*Finite Element Methods for Navier–Stokes Equations*, Ch. I §2). By the closed-range theorem its range is the
annihilator of ker B′ = {v ∈ V : div v = 0}. ∎

**Pointwise necessary conditions [paper]** (for piecewise-smooth data, from Proposition 2.1 by choosing v):
(i) curl(div s + b) = 0 in each grain (three equations, two independent since div curl = 0);
(ii) [s n]_tangential = 0 on each interface;
(iii) (s n)_tangential = 0 on Γ_N;
(iv) on each connected piece of Γ_N the boundary values −n·s n must agree, up to the one constant, with the
interior p obtained by integrating (i). Equivalently, the line integral of −div s − b between two points of Γ_N
equals the difference of −n·s n;
(v) if Ω is not simply connected: ∮ (div s + b)·dl = 0 around each non-contractible loop (first Betti number many
conditions).

**Discrete form [paper; Lean for the uniqueness half].** In the face scheme of Section 4 the equations are
p_w − p_v = g_vw on the edges of the voxel graph, plus anchors p_a = b_a. A solution exists iff the sum of g around
every cycle vanishes and every path between two anchors sums to the difference of anchor values (Kirchhoff's
potential law; classical). With noise the system is inconsistent, and the least-squares residual is the projection
of the data onto the cycle space. Its expected size under the noise model is computable, so
**R² = ‖residual‖² / E‖residual‖²_noise-only** is the check. Under the model plus noise R² ≈ 1. Values ≫ 1 flag
non-equilibrium, wrong constants, a wrong crystal class or a loaded anchor surface. The residual of individual
anchor rows maps where the anchor surface is not traction free. Numbers: Section 6.

---------------------------------------------------------------------------------------------------------------------

## 3. Non-cubic crystals (target T2c)

Now A(x) = (C : I)/3 is not a multiple of I. For a uniaxial class (hexagonal, tetragonal, trigonal) in the crystal
frame with c along x₃, C₀ : I = diag(α, α, γ) with α = C11 + C12 + C13 and γ = 2C13 + C33 (hexagonal and
tetragonal; also trigonal, where C14 drops out of C : I). In the sample frame A = (α I + (γ − α) c cᵀ)/3, with c the
grain's c-axis. Also tr(C : e) = (C : I) : e ≠ 0 in general, so the deviatoric stress is *not* known pointwise
(this is the remark in the Petit et al. 2015 supplement). But σ = S + θA with S := C : e fully known and only the
scalar θ unknown. Assume A(x) is invertible; for the free-surface formula, positive definite. This holds for every
metal considered here; it can fail for exotic stiffnesses with strongly negative C12, C13.

**Proposition 3.1 (inside a grain: a first-order system) [paper].** Where A is C¹, (W1) reads
A∇θ + θ div A = −div S − b, i.e. ∇θ = G θ + F with G := −A⁻¹ div A and F := −A⁻¹(div S + b).
For two solutions the difference q satisfies ∇q = qG. Along any C¹ path γ, q(γ(t)) = q(γ(0)) exp ∫ G·dγ. So on a
connected open set the homogeneous solutions form a space of dimension at most one. It is one-dimensional iff G is
a gradient (curl G = 0, plus zero circulations): then q = c e^φ with ∇φ = G.
In a grain of constant orientation, A is constant, G = 0, and q is constant (for L¹_loc solutions: A∇q = 0 in 𝒟′
gives ∇q = 0). Lattice curvature inside a non-cubic grain generically gives curl G ≠ 0, which pins θ. The pinning
is weak: |G| ~ (relative anisotropy of A) × (lattice curvature).

**Lemma 3.2 (interface pinning) [paper; exact: E2].** Let two grains with constant A₁, A₂ meet along an interface
piece Γ with unit normal n(x) (from 1 to 2), and let q = c₁ on grain 1 and q = c₂ on grain 2 be homogeneous
solutions. Then (c₁A₁ − c₂A₂)n(x) = 0 for a.e. x ∈ Γ. Consequently:
(a) if A₁n and A₂n are linearly independent at a set of points of positive measure, then c₁ = c₂ = 0;
(b) A₁n ∥ A₂n **iff n is an eigenvector of A₂⁻¹A₁**, and then c₂ = λc₁, where λ is the eigenvalue.

*Proof.* Take v ∈ C_c^∞(B; ℝ³) with B a ball meeting only the two grains and Γ. Then
0 = ∫ q A : ∇v = c₁∫_{grain 1} A₁ : ∇v + c₂∫_{grain 2} A₂ : ∇v = ∫_Γ (c₁A₁n − c₂A₂n)·v dS. This holds because, for constant
symmetric A_i, A_i : ∇v = div(A_i v), and the divergence theorem in each grain (outward normals n and −n) gives the
interface integral. Since v|_Γ is arbitrary, (c₁A₁ − c₂A₂)n = 0 a.e. on Γ. For (b):
A₁n = λA₂n ⇔ A₂⁻¹A₁ n = λ n. ∎

The matrix A₂⁻¹A₁ is similar to the symmetric A₂^{-1/2}A₁A₂^{-1/2}, so it has three real eigen-directions. **For a
generic pair of orientations exactly three interface normals fail to pin.** For any curved interface (a continuum
of normals), and for planar interfaces off those three directions, the interface pins θ absolutely: no free
surface, no energy scan. For uniaxial grains one degenerate normal is always n ∥ c₁ × c₂ (both A's act as α/3 on
it, λ = 1). The other two lie in the plane of c₁ and c₂. If c₁ = ±c₂ then A₁ = A₂: every normal is degenerate with
λ = 1, as in the cubic case.

**Theorem 3.3 (polycrystal) [paper].** Let Ω be connected and made of finitely many grains of constant orientation,
with A_g invertible. Suppose the graph whose vertices are grains and whose edges are interfaces of positive area is
connected. Then the homogeneous solutions form a space of dimension 0 or 1. The dimension is 0 (θ determined
absolutely) as soon as any one of these holds:
- some interface has pinning normals on a set of positive measure;
- some grain meets Γ_N in positive area;
- some cycle of grains has a product of eigenvalue ratios λ ≠ 1;
- some grain has intragranular orientation gradients with curl G ≠ 0.
*Proof.* In each grain q is a constant c_g (Prop. 3.1). Across each interface c_h = λ c_g or c_h = 0 (Lemma 3.2).
So c at one grain determines all the others along the connected grain graph, and the space has dimension ≤ 1. Each
listed event forces some c_g = 0. Then every neighbour of that grain has c = 0, since A n ≠ 0, and so on through
the connected graph. ∎

*Free surface, non-cubic.* σn = 0 on Γ_N gives θ = −n·S n / n·A n and two tangential equations
θ (An)_t = −(Sn)_t. These are checks if n is an eigenvector of A and extra pinning otherwise.

**When it fails.** All grains share A up to the eigen-conditions. Examples: a single crystal with no lattice
curvature; a hexagonal polycrystal with a common c-axis (strong basal fibre texture, as in many Zn coatings and Mg
or Ti sheets and films) with interfaces whose normals are eigen-directions; and accidental α = γ.
Practically, the pinning is weak when (α − γ)/α is small. The conditioning factor is sin∠(A₁n, A₂n), at most of
order |α − γ|/α.

**Worked example (Zn) [exact: E2].** Constants: room-temperature averages of Ledbetter, *J. Phys. Chem. Ref. Data*
**6**, 1181 (1977), Table 2: C11 = 163.0, C33 = 60.3, C44 = 39.4, C12 = 30.6, C13 = 48.1 GPa. Its quoted
uncertainties are 2, 6, 3, 17 and 9 %. Then α = 241.7 GPa, γ = 156.5 GPa, α/γ = 1.544.
Bicrystal: grain 1 has c ∥ x₃ (the surface normal); grain 2 has c tilted by arccos(4/5) = 36.87° about x₁; the
boundary is the vertical plane with normal x₂. Then (C : I)n = (0, 241.7, 0) GPa in grain 1 and
(0, 211.03, 40.90) GPa in grain 2; sin∠ = 0.190 (sin² = 104530176/2887831225 exactly). The boundary pins θ through
σ₂₃. In grain 2 an isotropic dilatation produces a shear traction θ·40.9/3 GPa on this plane, which grain 1 cannot
balance, because there the dilatation produces no shear. With Ti-like constants, for which C : I is nearly
isotropic (eigenvalue ratio about 1.015, constants not checked against a source), the same geometry gives
sin∠ ≈ 0.006: about thirty times weaker. That is far below the uncertainty of the elastic constants themselves.

---------------------------------------------------------------------------------------------------------------------

## 4. The discrete theorem (target T3)

**The scheme (finite volume, MAC type).** Voxels v = (i₁, i₂, i₃) of a grid with spacings h₁, h₂, h₃; axis 3 is
depth, and the free top surface is the plane x₃ = 0 above layer i₃ = 0. Data are s_v (cubic: s_v = C_v : e_v). For
each face (v, w = v + e_k) whose stencil voxels v ± e_j, w ± e_j (j ≠ k) are mapped:
(p_w − p_v)/h_k = r_{v,k} := −(s_kk(w) − s_kk(v))/h_k − Σ_{j≠k} [s_kj(v+e_j) + s_kj(w+e_j) − s_kj(v−e_j) − s_kj(w−e_j)]/(4h_j).
This is the k-th component of div σ = 0 integrated over the dual cell around the face, with the off-diagonal stress
averaged to cell edges. At the free top, s_k3 = 0 on x₃ = 0 is imposed by a ghost layer s_k3(−1) = −s_k3(0)
(k = 1, 2). A top-layer voxel gets the half-cell anchor
p_v = −s_33(v) − (h₃/8) Σ_{j=1,2} [s_3j(v+e_j) − s_3j(v−e_j)]/h_j,
which is equilibrium integrated from the surface (σ₃₃ = 0) to the voxel centre. It is the pointwise plane-stress
formula p = −s₃₃ plus its first equilibrium correction. Energy-scan voxels add rows p_a = K θ_a.
For non-cubic data the same rows are written for σ = S + θA (the unknown then also enters the transverse terms).

**Facts about the scheme.**
- *Exactness [exact: E3].* If σ_v is any field satisfying the face equations exactly (a "discrete equilibrium"
  field), the scheme returns p = tr σ/3 exactly. E3 builds such fields with arbitrary rational off-diagonal stress,
  puts them in a three-grain cubic polycrystal with rational orientations and anisotropic voxels (h₃ = 2h₁), and
  recovers θ exactly from e and the orientations.
- *Consistency [numerical].* For a smooth, exactly equilibrated, traction-free field (Maxwell stress functions
  φ_i = x₃² g_i, which give σ = inc Φ with σe₃ = 0 at x₃ = 0) sampled as voxel averages, the error is O(h²):
  rms error 0.222, 0.054, 0.013 for N = 10, 20, 40 voxels across the field (ratio ≈ 4). The pointwise plane-stress
  formula has an O(1) error (1.85, 1.70, 1.61) on the same field.
- *Graph structure.* For cubic data each row involves p at two voxels (or one, for anchors), so the rows are those of
  an oriented incidence matrix of the voxel graph G (vertices = voxels in some row, edges = faces with complete
  stencils), plus anchor rows.

**Theorem 4.1 [Lean: `solvesFaces_iff`, `unique_iff`, `ls_unique_iff`].** For any graph G, face data g, anchor set A
and values b:
(a) given one solution p of the face equations, the solutions are exactly p + (functions constant on each connected
component);
(b) given one anchored solution, it is the only anchored solution iff every vertex is connected to an anchor;
(c) for the least-squares functional J(p) = Σ_{v~w} (p_w − p_v − g_vw)² + Σ_{a∈A} (p_a − b_a)² (unit weights; any
positive weights work the same way), the minimiser is unique iff every vertex is connected to an anchor.
For a finite graph a minimiser always exists (convex quadratic, bounded below; not formalised).
The proofs are walk induction and, for (c), the parallelogram identity
J((p+q)/2) = (J(p) + J(q))/2 − ¼ Q(p − q), with Q(x) = Σ_{v~w}(x_w − x_v)² + Σ_A x_a².
Instance [Lean: `cube_unique`]: the 2×2×2 block anchored on its top four voxels.

So **the discrete problem has a unique solution exactly when every voxel is face-connected, through faces with
complete stencils, to the free top layer or to an energy-scan voxel; otherwise there is one free constant per
unanchored component** [exact: E3, the buried block]. Practical consequences:
- Faces join only adjacent mapped voxels, so any unmapped layer separates the map into components. A single
  unmapped layer does so in E3.
- Voxels in the corner columns of the map are not determined at all; they are stencil support only.
- The rest of the outermost lateral ring and the last mapped layer are determined only through single faces and
  are noisy.

**Null modes of the naive collocated scheme [exact: E4; Lean instance `collocated_null`].** The collocated scheme
uses central differences at voxel centres, (p(v+e_k) − p(v−e_k))/2h_k = (div s)_k(v). It couples only voxels two
steps apart. The grid then splits into 2³ = 8 parity classes, and the kernel contains the functions that are
constant on each class. Anchors in the top layer touch only the 4 classes with even depth index. **4 null modes
remain**: checkerboards on the odd layers. Exact rank on 6×6×6 and 7×6×5 grids: kernel dimension 4, against 0 for
the face scheme. In Fourier terms the collocated symbol sin(ξ_k)/h_k vanishes at ξ_k = π. A code that regularises
these modes away still has near-null modes close to ξ = π and is not uniformly stable. In 1-D (Lean): on a column of
six voxels anchored at the top, (0, 1, 0, 1, 0, 1) is in the kernel of the collocated matrix. The face matrix is
invertible over ℤ (`face_column_inverse`).

**Theorem 4.2 (periodic contraction) [Lean: `symbol_bound`; paper: the symbol and Parseval; exact: E5].** On a
periodic grid with spacings h_k and deviatoric data s, the least-squares pressure satisfies
‖p − p̄‖_{ℓ²} ≤ √(2/3) ‖s − s̄‖_{ℓ²} (Frobenius norm in each voxel). The constant is sharp: it is attained as ξ → 0.
*Symbol.* With f(v) = Σ_ξ f̂(ξ) e^{iξ·v}, the forward difference has symbol D_k = (e^{iξ_k} − 1)/h_k, and the
least-squares solution is p̂ = Σ_k D̄_k r̂_k / Σ_k |D_k|². Using D̄_k(1 + e^{iξ_k}) = −2i sin ξ_k / h_k one gets
p̂(ξ) = −(W(ξ) : ŝ(ξ)) / |u|², with u_k = 2 sin(ξ_k/2)/h_k, w_k = sin(ξ_k)/h_k and W = w wᵀ + diag(u_k² − w_k²).
Since w_k² ≤ u_k², `symbol_bound` gives |W : ŝ|² ≤ (2/3)|u|⁴‖ŝ‖²_F for traceless ŝ. Its proof:
‖W‖_F ≤ |w|² + Σ(u_k² − w_k²) = |u|² = tr W, hence ‖dev W‖²_F ≤ (2/3)|u|⁴, and Cauchy–Schwarz applies to the real
and imaginary parts. Parseval then gives the ℓ² statement. *Stochastic corollary:* for any stationary noise in s,
Var(p_v − p̄) ≤ (2/3) E‖η_s‖²_F per voxel. This holds whatever the noise correlation; there is no growth with grid
size or depth.
Exact check E5: 2000 rational points of the symbol inequality (worst ratio 0.45), and three exact least-squares
solves on a 4×4×4 torus (worst ‖p − p̄‖² / ((2/3)‖s − s̄‖²) = 0.10).

The bounded-domain version (half-space or box with a free top) is not proved here. A uniform discrete inf-sup
constant for MAC-type schemes on boxes is classical in Stokes numerics (Nicolaides 1992, SIAM J. Numer. Anal. 29,
1579) but not re-derived. Section 5 gives the numbers.

---------------------------------------------------------------------------------------------------------------------

## 5. Error propagation (target T4)

Noise model: e_v + η_v with η_v independent between voxels, isotropic Gaussian on traceless tensors, off-diagonal
standard deviation σ_e (diagonal 2σ_e/√3). For an isotropic material s = 2μη, so all numbers below are in units of
**2μσ_e** for p, and **2μσ_e/K** for θ. For cubic anisotropy, 2μ is replaced by an orientation-dependent mix of
C11 − C12 and 2C44 (computed exactly in the synthetic test, Section 6).

**(i) Direct integration down one column [exact: E6].** Summing the z-face equations from the surface anchor down
to depth index n, the s₃₃ terms telescope, but the transverse shear terms accumulate:
p_n = −s₃₃(n) − Σ_{j=1,2} (h₃/4h_j)[ (3/2)s_3j(0,+j) + 2Σ_{m=1}^{n−1} s_3j(m,+j) + s_3j(n,+j) − (same at −j) ].
So, for n ≥ 1, Var(p_n) = Var(s₃₃) + τ² (h₃/h)² (n − 3/16) in 3-D (τ = shear-noise std, h₁ = h₂ = h). For the
anchor voxel itself (n = 0) the shear part is τ²(h₃/h)²/16. The shear part is halved for a plane problem, and
Var(p_n) = Var(s₃₃) for a laterally uniform (1-D) field. In units (2μσ_e)²:
**Var = 4/3 + (h₃/h)²(n − 3/16)**, i.e. a random walk, std ∝ √(depth/h₃). Values: 1.18 (n = 0), 2.04 (3),
3.34 (10), 5.58 (30), 10.07 (100), 14.11 (198). These coincide with the least-squares numbers for a 3×3-column map
(N2), where only the central column has complete stencils, so least squares *is* path integration.
Classically this is the "shear-difference method" of 2-D photoelasticity, whose cumulative error is well known.
(For comparison, i.i.d. noise on face differences gives the grounded path Green function min(i, j) + 1, Lean
`column_green`: also linear growth.)

**(ii) Least squares (Poisson) [numerical, exact variances by adjoint solves].**
- Periodic bulk, 3-D: Var = (2π)⁻³∫ mᵀΣm dξ with m = W/|u|² = **0.4728** (std 0.688), by quadrature (identical to
  4 digits at 32³, 64³ and 96³ points).
- Half-space with free top, wide map (W = 17 to 33 voxels laterally, h₃ = h): std 0.586 (top layer), 0.649 (k = 1),
  0.688 (k ≥ 3), flat to the bottom of the map. The last mapped layer alone is 2.05 (one face only).
- The pointwise plane-stress formula p = −s₃₃ has noise std √(4/3) = 1.155 (and a bias, see Section 6), so the
  equilibrium solve is *less* noisy than the classical surface formula.
- Plane problem (2-D, fields independent of y): periodic bulk variance 0.8333 by quadrature (std 0.913); half-space
  0.83 (top) to 0.93.
- Narrow maps (W × W columns, depth k): Var ≈ 0.47 + 2k/(W − 2)³. Measured: W = 9 gives 0.73 (k = 10), 1.03
  (k = 100), 1.32 (k = 198); W = 5 gives 1.14, 2.82, 3.92; W = 3 fails (3.3, 10.1, 14.1).
- Three adjacent x–z slices (W₂ = 3, W = 33): 1.08 (k = 10), 1.30 (k = 40), 1.89 (k = 150). Five slices: 0.77, 0.84,
  1.07. Nine slices: 0.70, 0.71, 0.77.
- Anisotropic voxels, W = 17: h₃ = 2h gives 0.76 to 0.81; h₃ = h/2 gives 0.74 to 0.80.
- No free surface, m energy-scan voxels with error σ_E (same units), deep voxels:
  m = 1: std ≈ √(0.47 + 0.47 + σ_E²) (1.10, 1.40, 2.24 for σ_E = 0.5, 1, 2);
  m = 4: 0.81, 0.92, 1.27; m = 16: 0.72, 0.75, 0.87.

**Conversion and comparison with energy scans.** For σ_e = 1×10⁻⁴ and an isotropic material with 2μ/K ≈ 1 (W:
2C44/K ≈ 1.03), the least-squares θ has std ≈ 0.7×10⁻⁴ per voxel at any depth for a wide map. Energy-resolved
DAXM reports strain sensitivity about 10⁻⁴ (Das et al. 2018). Robach et al. 2011 report Δa/a to ±0.4×10⁻⁴ (Ge)
and ±1.3×10⁻⁴ (UO₂), i.e. θ = 3Δa/a to ±1.2×10⁻⁴ and ±3.9×10⁻⁴. So per voxel the equilibrium estimate matches or
beats an energy scan at every depth for a laterally wide map; it loses for maps narrower than about 5 voxels or
deeper than about (W − 2)³/4 layers. Vertical direct integration passes 2×10⁻⁴ after about 3 voxels of depth
(√(4/3 + n) × 0.7 > 2 at n ≈ 7 for 2μ/K = 0.7; at n ≈ 3 for 2μ/K = 1), so it loses almost immediately.
Systematic errors (calibration bias b in e) propagate with the same zero-order bound: error in p of order |C : b|.

---------------------------------------------------------------------------------------------------------------------

## 6. Synthetic end-to-end tests (target T5) [numerical, `verify.py --numerics` N3–N4]

**Exact discrete test (E3).** Recovery is exact (rational arithmetic) for discrete-equilibrium fields in a
three-grain cubic polycrystal with anisotropic voxels. A missing layer leaves the buried block exactly one constant
off, and one energy-scan voxel fixes it exactly.

**Analytic smooth field (N3).**
- Field: Maxwell stress functions φ_i = x₃² g_i with Gaussian g_i. Divergence-free and traction-free at x₃ = 0 are
  checked symbolically.
- Data are voxel averages by 3×3×3 Gauss–Legendre quadrature, and the field is cubic-orientation-independent.
- Least-squares rms error 0.222, 0.0543, 0.0133 for N = 10, 20, 40 (rms p about 1.2–1.4): ratios 4.09 and 4.08,
  second order. The pointwise plane-stress formula has an O(1) error (1.85, 1.70, 1.61).

**Finite-element polycrystal (N4).**
- Model: Q1 hexahedra on a voxel mesh refined 2× per voxel. 24×24×16 voxels, 12 Voronoi grains, Cu-like cubic
  constants (Zener ratio 3.2), random orientations. Bottom clamped; top and sides free.
- Eigenstrains: a Gaussian implanted swelling layer (θ* up to 3×10⁻³), a Gaussian shear eigenstrain blob (2×10⁻³)
  and a buried misfit inclusion. The data are voxel-averaged elastic strains.
- Map 18×18×13 voxels from the top surface. Errors are taken over the map minus its outer ring and last layer.

| case | result |
|---|---|
| noise-free | rms error 7.2×10⁻⁶ (rms θ 1.2×10⁻⁴), max 8×10⁻⁵ |
| noise σ_e = 10⁻⁴ | empirical 6.43×10⁻⁵, predicted 6.27×10⁻⁵ (exact variances at 36 voxels, anisotropic noise per orientation); flat in depth (5.9 → 6.8 ×10⁻⁵ for k = 0 … 11) |
| pointwise plane stress, same data | 1.1–1.5×10⁻⁴ (noise plus bias) |
| vertical path integration, same data | 1.15×10⁻⁴ at k = 0 growing to 3.0×10⁻⁴ at k = 11 (√depth) |
| eigenstrain map θ_lat − θ_rec in the swelling layer | mean 1.55×10⁻³ against θ* = 1.56×10⁻³; rms deviation 1.6×10⁻⁵ (noise-free), 5.4×10⁻⁵ (noise) |
| consistency statistic R² | 0.004 (noise-free; the discretisation inconsistency is far below noise), 0.997 (noise) |
| V1: layers 5–6 unmapped | 2 components, the buried one unanchored; its offset is arbitrary (1.8×10⁻⁴ for one gauge). With one energy-scan voxel of error −8.0×10⁻⁵ (or −1.6×10⁻⁴) the buried block's mean offset is −7.7×10⁻⁵ (or −1.57×10⁻⁴): it inherits the anchor's error |
| V2: 0.2 GPa normal load on a 6×6 surface patch, analysed as traction free | error 1.1×10⁻³ under the patch at the surface, 2.4×10⁻⁴ at depth 10, 2.0×10⁻⁴ elsewhere (global constant shifted). Anchor-row residuals: mean −4.8×10⁻² under the patch against 0.8×10⁻² ± 2.1×10⁻² elsewhere, z = −13.6. Global R² only 1.14 |
| V3: Zn grains (Ledbetter constants) analysed with the cubic formula σ = dev(C:e) + Kθ I | rms error 4.0×10⁻⁵ noise-free (25 % of rms θ 1.6×10⁻⁴), R² 0.01: **the residual does not detect it**. The bias is pointwise, ≈ dev(C:I):e/(3K) |
| V3: Zn with the exact model σ = C:e + θ(C:I)/3 | 1.6×10⁻⁵ noise-free, 1.1×10⁻⁴ with noise |
| V3: Zn, exact model, **no free surface and no anchor** | normal matrix nonsingular (smallest eigenvalue 36.5; cubic: 1.3×10⁻¹²). rms error 2.9×10⁻⁵ noise-free; 1.4×10⁻⁴ with noise, mean offset 4.8×10⁻⁵: absolute θ from grain-boundary pinning alone |
| FE refinement, sharp voxel-aligned eigenstrains (20×20×14, 8 grains) | rms error 1.39×10⁻⁴ (r = 1), 0.93×10⁻⁴ (r = 2), 0.82×10⁻⁴ (r = 3, development run) against rms θ 2.5×10⁻⁴. The method's own error at sharp intragranular stress jumps is local and of order the jump |
| same, smooth eigenstrains | 1.28×10⁻⁵ (r = 1), 1.05×10⁻⁵ (r = 2) against rms θ 1.3×10⁻⁴ |

Non-cubic implementation detail: θ enters the transverse terms. At the map edge, a voxel that is only stencil
support is identified with its nearest face-endpoint voxel (zero-order extrapolation). Without this, the edge
voxels carry near-null modes. With it, a single non-cubic grain without anchors has exactly one null mode (the
constant, Prop. 3.1), and a bicrystal has none (Lemma 3.2). Development run recorded in NOTES §3.
