import Mathlib

/-!
# Recovering the unique binary image from ANY real solution: two-pixel triangular decoding

Statements only (definitions and `Prop` targets). Proofs are in `Proved.lean`.

Abstract setting. Pixels form a type `ι`. The vectors `g 0, …, g (n-1) : ι → ℤ` are listed in a fixed order (in
tomography: the translates of the ghost `F_S` inside the grid, in lexicographic order of the translation). A binary
image `x` and real coefficients `a` give the data `y = x + ∑ a i • g i` (`synth`). When the ghosts span the kernel of
the line-sum map (Hajdu–Tijdeman), every real solution of the line-sum equations has this form; in the abstract
statements that form is a hypothesis.

Certificate `TwoPixel g p q`: `g i (p i) = ±1`, `g i (q i) = ±2`, and neither `p i` nor `q i` lies in the support of
a LATER vector `g j`, `j > i`. No bound on the coefficients is assumed.

Decoder (for `i = 0, 1, …`, with the earlier coefficients `c j`, `j < i`, already computed):
* `P = y (p i) - ∑_{j<i} c j * g j (p i)` and `Q = y (q i) - ∑_{j<i} c j * g j (q i)`;
* `Z = round (Q - m * s * P)` with `s = g i (p i)`, `m = g i (q i)`; for exact data `Z = x (q i) - m * s * x (p i)`;
* `b = Z % 2`, the bit at `q i` (because `m * s` is even);
* `c i = (Q - b) / m`.
The image is `x z = round (y z - ∑ i, c i * g i z)`.
-/

namespace XrayMath.Rounding

variable {ι K : Type*} {n : ℕ}

/-- `x` takes only the values `0` and `1`. -/
def IsBinary (x : ι → ℤ) : Prop := ∀ z, x z = 0 ∨ x z = 1

/-- The data produced by the image `x` and the coefficients `a`: `x + ∑ i, a i • g i`. -/
def synth [CommRing K] (g : Fin n → ι → ℤ) (x : ι → ℤ) (a : Fin n → K) (z : ι) : K :=
  (x z : K) + ∑ i, a i * (g i z : K)

/-- The hypotheses of the decoding theorem (`p i`, `q i`: a weight-one and a weight-two pixel of `g i`, outside the
supports of all later vectors). -/
structure TwoPixel (g : Fin n → ι → ℤ) (p q : Fin n → ι) : Prop where
  unit : ∀ i, g i (p i) = 1 ∨ g i (p i) = -1
  double : ∀ i, g i (q i) = 2 ∨ g i (q i) = -2
  p_later : ∀ i j, i < j → g j (p i) = 0
  q_later : ∀ i j, i < j → g j (q i) = 0

/-- Contribution of the vectors before `i`, with coefficients `c`, at the pixel `z`. -/
def earlier [CommRing K] (g : Fin n → ι → ℤ) (c : Fin n → K) (i : Fin n) (z : ι) : K :=
  ∑ j, if j < i then c j * (g j z : K) else 0

/-- One decoding step: the coefficient of `g i` from the two pixels `p i`, `q i`, given earlier coefficients `c`. -/
def stepCoeff [Field K] [LinearOrder K] [FloorRing K] (g : Fin n → ι → ℤ) (p q : Fin n → ι) (y : ι → K)
    (c : Fin n → K) (i : Fin n) : K :=
  let s := g i (p i)
  let m := g i (q i)
  let P := y (p i) - earlier g c i (p i)
  let Q := y (q i) - earlier g c i (q i)
  let b := round (Q - ((m * s : ℤ) : K) * P) % 2
  (Q - (b : K)) / (m : K)

/-- The first `k` decoded coefficients (zero from position `k` on). -/
def coeffsUpTo [Field K] [LinearOrder K] [FloorRing K] (g : Fin n → ι → ℤ) (p q : Fin n → ι) (y : ι → K) :
    ℕ → Fin n → K
  | 0 => fun _ => 0
  | k + 1 => fun j =>
      if j.val < k then coeffsUpTo g p q y k j
      else if j.val = k then stepCoeff g p q y (coeffsUpTo g p q y k) j else 0

/-- The decoded coefficients. -/
def decodeCoeffs [Field K] [LinearOrder K] [FloorRing K] (g : Fin n → ι → ℤ) (p q : Fin n → ι) (y : ι → K) :
    Fin n → K :=
  coeffsUpTo g p q y n

/-- The decoded image. -/
def decodeImage [Field K] [LinearOrder K] [FloorRing K] (g : Fin n → ι → ℤ) (p q : Fin n → ι) (y : ι → K)
    (z : ι) : ℤ :=
  round (y z - ∑ i, decodeCoeffs g p q y i * (g i z : K))

/-! ## Abstract targets -/

/-- (ii) From exact data the decoder returns the coefficients and the image. -/
def DecodeTarget : Prop :=
  ∀ (n : ℕ) (ι : Type) (g : Fin n → ι → ℤ) (p q : Fin n → ι), TwoPixel g p q →
    ∀ (x : ι → ℤ) (a : Fin n → ℝ), IsBinary x →
      decodeCoeffs g p q (synth g x a) = a ∧ decodeImage g p q (synth g x a) = x

/-- (i) Uniqueness: two decompositions of the same data with binary images coincide. -/
def UniqueTarget : Prop :=
  ∀ (n : ℕ) (ι : Type) (g : Fin n → ι → ℤ) (p q : Fin n → ι), TwoPixel g p q →
    ∀ (x x' : ι → ℤ) (a a' : Fin n → ℝ), IsBinary x → IsBinary x' →
      synth g x a = synth g x' a' → a = a' ∧ x = x'

/-- Noise. If every double pixel is private and every entry of the data is off by at most `ε`, with
`(6 + 2 c_i) ε < 1` where `c_i` counts the earlier vectors through `p i`, then every coefficient is recovered to within
`ε / 2`, and the pixel `z` is recovered whenever `(2 + ∑ i, |g i z|) ε < 1`. -/
def RobustTarget : Prop :=
  ∀ (n : ℕ) (ι : Type) (g : Fin n → ι → ℤ) (p q : Fin n → ι), TwoPixel g p q →
    (∀ i j, j ≠ i → g j (q i) = 0) →
    ∀ (x : ι → ℤ) (a : Fin n → ℝ) (e : ι → ℝ) (ε : ℝ), IsBinary x → (∀ z, |e z| ≤ ε) →
      (∀ i, (6 + 2 * ∑ j, if j < i then |(g j (p i) : ℝ)| else 0) * ε < 1) →
      (∀ i, |decodeCoeffs g p q (fun z => synth g x a z + e z) i - a i| ≤ ε / 2) ∧
      (∀ z, (2 + ∑ i, |(g i z : ℝ)|) * ε < 1 → decodeImage g p q (fun z => synth g x a z + e z) z = x z)

/-- No decoder at all tolerates errors of size `1/6`: as soon as one vector has a pixel of weight `±2` and all its
other weights in `{-1, 0, 1}`, two different binary images have data within `1/6` of the same vector. -/
def SharpTarget : Prop :=
  ∀ (n : ℕ) (ι : Type) [DecidableEq ι] (g : Fin n → ι → ℤ) (i : Fin n) (q : ι),
    (g i q = 2 ∨ g i q = -2) → (∀ z, z ≠ q → |g i z| ≤ 1) →
    ∃ (x x' : ι → ℤ) (a a' : Fin n → ℝ) (y : ι → ℝ), IsBinary x ∧ IsBinary x' ∧ x ≠ x' ∧
      (∀ z, |y z - synth g x a z| ≤ 1 / 6) ∧ (∀ z, |y z - synth g x' a' z| ≤ 1 / 6)

/-! ## Grids

Pixels are pairs `(ξ, η)` of naturals; the `M × N` grid is `ξ < M`, `η < N`. A direction `(a, b)` (`a ≥ 0`) has the
lines `a η - b ξ = t`. The ghost is `F_S = ∏ f_(a,b)` with `f = x^a y^b - 1` (`b ≥ 0`) or `f = x^a - y^(-b)` (`b < 0`),
as in Dulio–Pagani 2019 and Ascolese–Dulio–Pagani 2024. The enlarging region `E = [0, M-h) × [0, w)`, `w = N - k`, is
listed in lexicographic order: its `i`-th point is `(i / w, i % w)`. -/

/-- Coefficient of `x^ξ y^η` in `F_S`. -/
def ghostCoeff : List (ℕ × ℤ) → ℕ × ℕ → ℤ
  | [], z => if z = (0, 0) then 1 else 0
  | (a, b) :: S, z =>
      (if a ≤ z.1 ∧ b.toNat ≤ z.2 then ghostCoeff S (z.1 - a, z.2 - b.toNat) else 0) -
      (if (-b).toNat ≤ z.2 then ghostCoeff S (z.1, z.2 - (-b).toNat) else 0)

/-- The `i`-th point of the enlarging region. -/
def cell (w i : ℕ) : ℕ × ℕ := (i / w, i % w)

/-- The `i`-th translate of the ghost. -/
def translate (S : List (ℕ × ℤ)) (w : ℕ) (i : Fin n) (z : ℕ × ℕ) : ℤ :=
  if (cell w i).1 ≤ z.1 ∧ (cell w i).2 ≤ z.2 then ghostCoeff S (z.1 - (cell w i).1, z.2 - (cell w i).2) else 0

/-- `λ + (i-th point of E)`: with `λ` the least point of `F_S` this is `p i`, with `λ` the double point `q i`. -/
def shifted (lam : ℕ × ℕ) (w : ℕ) (i : Fin n) : ℕ × ℕ := (lam.1 + (cell w i).1, lam.2 + (cell w i).2)

/-- The sum of `y` over the pixels of the `M × N` grid on the line `a η - b ξ = t`. -/
def lineSum (M N : ℕ) (d : ℕ × ℤ) (t : ℤ) (y : ℕ × ℕ → ℝ) : ℝ :=
  ∑ z ∈ (Finset.range M ×ˢ Finset.range N).filter (fun z => (d.1 : ℤ) * z.2 - d.2 * z.1 = t), y z

/-- `y` vanishes outside the `M × N` grid. -/
def OnGrid {R : Type*} [Zero R] (M N : ℕ) (y : ℕ × ℕ → R) : Prop := ∀ z, ¬ (z.1 < M ∧ z.2 < N) → y z = 0

/-- Hajdu–Tijdeman for this grid: every real function on the grid with zero line sums is a combination of the
translates. -/
def KernelSpanned (S : List (ℕ × ℤ)) (M N w n : ℕ) : Prop :=
  ∀ d : ℕ × ℕ → ℝ, OnGrid M N d → (∀ v ∈ S, ∀ t, lineSum M N v t d = 0) →
    ∃ c : Fin n → ℝ, ∀ z, d z = ∑ i, c i * (translate S w i z : ℝ)

/-- On the `M × N` grid, ANY real solution `y` of the line-sum equations of a binary image `x` decodes to `x`. -/
def GridTarget (S : List (ℕ × ℤ)) (M N w n : ℕ) (lam δ : ℕ × ℕ) : Prop :=
  ∀ x : ℕ × ℕ → ℤ, IsBinary x → OnGrid M N x → ∀ y : ℕ × ℕ → ℝ, OnGrid M N y →
    (∀ v ∈ S, ∀ t, lineSum M N v t y = lineSum M N v t (fun z => (x z : ℝ))) →
    decodeImage (translate (n := n) S w) (shifted lam w) (shifted δ w) y = x

/-- The 5 × 5 grid of Section 5.2 of Dulio–Pagani 2019 (one translate; double point (2,2)). -/
def Grid55Target : Prop := GridTarget [(1, 0), (1, 2), (0, 1), (2, 1)] 5 5 1 1 (0, 0) (2, 2)

/-- The 7 × 9 grid with directions (1,0), (0,1), (2,3), (3,4) (one translate; double point (3,4)). -/
def Grid79Target : Prop := GridTarget [(1, 0), (0, 1), (2, 3), (3, 4)] 7 9 1 1 (0, 0) (3, 4)

/-- Example 12 of Dulio–Pagani 2019: the 51 × 51 grid, S = {(3,5), (5,3), (16,15), (24,23)}, E = 3 × 5, fifteen
translates (three pairs overlap), double point (24,23). Conditional on the Hajdu–Tijdeman kernel statement for this
grid, which is checked by exact computation outside Lean. -/
def Example12Target : Prop :=
  KernelSpanned [(3, 5), (5, 3), (16, 15), (24, 23)] 51 51 5 15 →
    GridTarget [(3, 5), (5, 3), (16, 15), (24, 23)] 51 51 5 15 (0, 0) (24, 23)

end XrayMath.Rounding
