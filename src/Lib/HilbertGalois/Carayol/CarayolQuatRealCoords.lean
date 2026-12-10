module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.Tactic.TypeStar

/-!
# Weighted real coordinates of a quaternion algebra over a totally real field

For `D = (a, b)_F` and a real place `τ`, the reduced norm at `τ` is the diagonal form
`x₀² - τ(a) x₁² - τ(b) x₂² + τ(a) τ(b) x₃²`. Scaling each coordinate by the square root of the
absolute value of its coefficient gives coordinates `quatRealCoords D : D → ℝ^{4g}` in which
`|τ(nrd x)|` is at most the squared Euclidean norm of the `τ`-block.

* `quatRealEncode`, `quatRealDecode`: weighted coordinates of `∏_τ D_τ`, and their inverse.
* `quatRealCoords`: the composite `D → ∏_τ D_τ → ℝ^{4g}`.
* `quatRealForm`: the signed diagonal form at `τ`; `quatRealForm_coords` identifies it with `τ ∘ nrd`.
* `abs_quatRealForm_le`: `|quatRealForm D τ y| ≤ ∑ i, y (τ, i) ^ 2`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatRealCoords

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The Euclidean coordinate space `ℝ^{4g}`, indexed by (real place, quaternion coordinate). -/
abbrev quatRealSpace (F : Type) [Field F] [NumberField F] : Type :=
  EuclideanSpace ℝ (InfinitePlace F × Fin 4)

/-- The coefficients `(1, -a, -b, ab)` of the reduced norm form of `D` at the real place `τ`. -/
def quatFormCoeff (D : QuatAlg F) (τ : InfinitePlace F) : Fin 4 → ℝ :=
  ![1, -realEmb τ D.a, -realEmb τ D.b, realEmb τ D.a * realEmb τ D.b]

/-- The four coordinates `(re, imI, imJ, imK)` of a quaternion. -/
def quatCoordVec {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) : Fin 4 → R :=
  ![x.re, x.imI, x.imJ, x.imK]

/-- Weighted coordinates of a family of real quaternions `q τ ∈ D_τ`: the `i`-th coordinate at `τ`
is multiplied by `√|quatFormCoeff D τ i|`. -/
def quatRealEncode (D : QuatAlg F) (q : ∀ τ : InfinitePlace F, D.atInfPlace τ) :
    quatRealSpace F :=
  WithLp.toLp 2 fun p ↦ Real.sqrt |quatFormCoeff D p.1 p.2| * quatCoordVec (q p.1) p.2

/-- Inverse of `quatRealEncode` (the weights are nonzero because `a, b ≠ 0`). -/
def quatRealDecode (D : QuatAlg F) (y : quatRealSpace F) (τ : InfinitePlace F) :
    D.atInfPlace τ :=
  ⟨y (τ, 0) / Real.sqrt |quatFormCoeff D τ 0|, y (τ, 1) / Real.sqrt |quatFormCoeff D τ 1|,
    y (τ, 2) / Real.sqrt |quatFormCoeff D τ 2|, y (τ, 3) / Real.sqrt |quatFormCoeff D τ 3|⟩

/-- The real image `∏_τ D_τ` of a global quaternion. -/
def quatToReal (D : QuatAlg F) (x : D.Carrier) (τ : InfinitePlace F) : D.atInfPlace τ :=
  quatMap (realEmb τ) x

/-- Weighted real coordinates `D → ℝ^{4g}`. -/
def quatRealCoords (D : QuatAlg F) (x : D.Carrier) : quatRealSpace F :=
  quatRealEncode D (quatToReal D x)

/-- The signed diagonal norm form at `τ` in weighted coordinates. -/
def quatRealForm (D : QuatAlg F) (τ : InfinitePlace F) (y : quatRealSpace F) : ℝ :=
  ∑ i : Fin 4, (SignType.sign (quatFormCoeff D τ i) : ℝ) * y (τ, i) ^ 2

/-- The weights `quatFormCoeff D τ i` are nonzero. -/
theorem quatFormCoeff_ne_zero (D : QuatAlg F) (τ : InfinitePlace F) (i : Fin 4) :
    quatFormCoeff D τ i ≠ 0 := by
  let _ := ‹NumberField F›
  have ha : realEmb τ D.a ≠ 0 := (map_ne_zero_iff _ (realEmb τ).injective).mpr D.ha
  have hb : realEmb τ D.b ≠ 0 := (map_ne_zero_iff _ (realEmb τ).injective).mpr D.hb
  fin_cases i <;> simp [quatFormCoeff, ha, hb]

/-- `quatRealDecode` inverts `quatRealEncode`. -/
theorem quatRealDecode_encode (D : QuatAlg F) (q : ∀ τ : InfinitePlace F, D.atInfPlace τ) :
    quatRealDecode D (quatRealEncode D q) = q := by
  funext τ
  have hw (i : Fin 4) : Real.sqrt |quatFormCoeff D τ i| ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr (quatFormCoeff_ne_zero D τ i))
  ext <;> simp [quatRealDecode, quatRealEncode, quatCoordVec] <;>
    exact mul_div_cancel_left₀ _ (hw _)

/-- `quatRealEncode` inverts `quatRealDecode`. -/
theorem quatRealEncode_decode (D : QuatAlg F) (y : quatRealSpace F) :
    quatRealEncode D (quatRealDecode D y) = y := by
  ext ⟨τ, i⟩
  have hw : Real.sqrt |quatFormCoeff D τ i| ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr (quatFormCoeff_ne_zero D τ i))
  fin_cases i <;> simp [quatRealEncode, quatRealDecode, quatCoordVec] <;>
    exact mul_div_cancel₀ _ hw

/-- `quatRealEncode` is additive. -/
theorem quatRealEncode_add (D : QuatAlg F) (q q' : ∀ τ : InfinitePlace F, D.atInfPlace τ) :
    quatRealEncode D (q + q') = quatRealEncode D q + quatRealEncode D q' := by
  ext ⟨τ, i⟩
  fin_cases i <;> simp [quatRealEncode, quatCoordVec, mul_add]

/-- `quatRealEncode` is `ℝ`-homogeneous (real scalars act coordinatewise). -/
theorem quatRealEncode_smul (D : QuatAlg F) (c : ℝ) (q : ∀ τ : InfinitePlace F, D.atInfPlace τ) :
    quatRealEncode D (c • q) = c • quatRealEncode D q := by
  ext ⟨τ, i⟩
  fin_cases i <;> simp [quatRealEncode, quatCoordVec] <;> ring

/-- `quatRealCoords` is additive. -/
theorem quatRealCoords_add (D : QuatAlg F) (x y : D.Carrier) :
    quatRealCoords D (x + y) = quatRealCoords D x + quatRealCoords D y := by
  have h : quatToReal D (x + y) = quatToReal D x + quatToReal D y :=
    funext fun τ ↦ map_add (quatMap (realEmb τ)) x y
  simp [quatRealCoords, h, quatRealEncode_add]

/-- `quatRealCoords` sends `0` to `0`. -/
theorem quatRealCoords_zero (D : QuatAlg F) : quatRealCoords D 0 = 0 := by
  ext ⟨τ, i⟩
  fin_cases i <;> simp [quatRealCoords, quatToReal, quatRealEncode, quatCoordVec]

/-- `quatRealCoords` commutes with negation. -/
theorem quatRealCoords_neg (D : QuatAlg F) (x : D.Carrier) :
    quatRealCoords D (-x) = -quatRealCoords D x := by
  ext ⟨τ, i⟩
  fin_cases i <;> simp [quatRealCoords, quatToReal, quatRealEncode, quatCoordVec]

/-- `quatRealCoords` is injective. -/
theorem quatRealCoords_injective (D : QuatAlg F) : Function.Injective (quatRealCoords D) := by
  intro x y h
  have h1 : quatToReal D x = quatToReal D y := by
    simpa [quatRealCoords, quatRealDecode_encode] using congrArg (quatRealDecode D) h
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hτ := congrFun h1 τ
  have hinj := (realEmb τ).injective
  ext
  · exact hinj (congrArg QuaternionAlgebra.re hτ)
  · exact hinj (congrArg QuaternionAlgebra.imI hτ)
  · exact hinj (congrArg QuaternionAlgebra.imJ hτ)
  · exact hinj (congrArg QuaternionAlgebra.imK hτ)

/-- The signed form at `τ` of the weighted coordinates of `q` is the reduced norm of `q τ`. -/
theorem quatRealForm_encode (D : QuatAlg F) (τ : InfinitePlace F)
    (q : ∀ τ : InfinitePlace F, D.atInfPlace τ) :
    quatRealForm D τ (quatRealEncode D q) = quatNrd (q τ) := by
  have hsign (r : ℝ) : (SignType.sign r : ℝ) * (Real.sqrt |r|) ^ 2 = r := by
    rw [Real.sq_sqrt (abs_nonneg r)]
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · simp [sign_neg hr, abs_of_neg hr]
    · simp
    · simp [sign_pos hr, abs_of_pos hr]
  rw [quatRealForm]
  have hterm (i : Fin 4) : (SignType.sign (quatFormCoeff D τ i) : ℝ) *
      quatRealEncode D q (τ, i) ^ 2 = quatFormCoeff D τ i * quatCoordVec (q τ) i ^ 2 := by
    change (SignType.sign (quatFormCoeff D τ i) : ℝ) *
      (Real.sqrt |quatFormCoeff D τ i| * quatCoordVec (q τ) i) ^ 2 = _
    rw [mul_pow, ← mul_assoc, hsign]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Fin.sum_univ_four]
  simp [quatFormCoeff, quatCoordVec, quatNrd]
  ring

/-- The signed form at `τ` of `quatRealCoords D x` is `τ (nrd x)`. -/
theorem quatRealForm_coords (D : QuatAlg F) (τ : InfinitePlace F) (x : D.Carrier) :
    quatRealForm D τ (quatRealCoords D x) = realEmb τ (D.nrd x) := by
  rw [quatRealCoords, quatRealForm_encode]
  simp [quatToReal, quatNrd, quatMap]

/-- The signed form is bounded by the squared Euclidean norm of the `τ`-block. -/
theorem abs_quatRealForm_le (D : QuatAlg F) (τ : InfinitePlace F) (y : quatRealSpace F) :
    |quatRealForm D τ y| ≤ ∑ i : Fin 4, y (τ, i) ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_sq]
  have hs : |(SignType.sign (quatFormCoeff D τ i) : ℝ)| ≤ 1 := by
    cases SignType.sign (quatFormCoeff D τ i) <;> norm_num
  exact mul_le_of_le_one_left (sq_nonneg _) hs

/-- The squared norm of `y` is the sum over the places of the squared norms of the `τ`-blocks. -/
theorem norm_sq_quatRealSpace (y : quatRealSpace F) :
    ‖y‖ ^ 2 = ∑ τ : InfinitePlace F, ∑ i : Fin 4, y (τ, i) ^ 2 := by
  let _ := ‹NumberField.IsTotallyReal F›
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

end QuatRealCoords

end Lib.HilbertGalois.Carayol
