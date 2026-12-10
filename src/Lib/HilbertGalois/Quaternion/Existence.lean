module

public import Lib.ClassField.Places.Ideles
public import Lib.HilbertGalois.Interface.QuaternionDefs
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Basic quaternion algebra invariants, conic splitting criteria, and double-coset space

* Reduced norm `QuatAlg.adelicNrd`, finite-adelic norm `finIdeleNorm` (with multiplicativity and
  product formula), and double-coset space `QuatDoubleCoset D K`.
* Explicit conic splitting isomorphism `quatSplitOfConic` and converse `conic_of_split`.
* Local splitting criteria `QuatAlg.isSplitAtFinPlace_iff`, `QuatAlg.isSplitAtInfPlace_iff`, and
  `QuatAlg.isTotallyPositive_nrd_of_definite`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

/-- The reduced norm homomorphism `Dˣ(𝔸_F^f) →* (𝔸_F^f)ˣ`. -/
def QuatAlg.adelicNrd (D : QuatAlg F) : D.QuatAdelic →* (New.𝔸f F)ˣ :=
  Units.map (quatNrd (R := New.𝔸f F) (a := algebraMap F (New.𝔸f F) D.a)
    (b := algebraMap F (New.𝔸f F) D.b)).toMonoidHom

/-- The finite-adelic norm `|x|_f = (N(toFractionalIdeal x))⁻¹ ∈ ℝ_{>0}`. -/
def finIdeleNorm (x : 𝔸ᶠ[𝓞 F, F]ˣ) : ℝ :=
  ((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ))⁻¹

theorem finIdeleNorm_pos (x : 𝔸ᶠ[𝓞 F, F]ˣ) : 0 < finIdeleNorm x := by
  have hne : FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    intro h0
    have h1 := congrArg FractionalIdeal.absNorm (congrArg Units.val (mul_inv_cancel (toFractionalIdeal x)))
    rw [Units.val_mul, map_mul, h0, zero_mul, Units.val_one, map_one] at h1
    exact one_ne_zero h1.symm
  exact inv_pos.mpr (Rat.cast_pos.mpr ((FractionalIdeal.absNorm_nonneg _).lt_of_ne' hne))

theorem finIdeleNorm_mul (x y : 𝔸ᶠ[𝓞 F, F]ˣ) :
    finIdeleNorm (x * y) = finIdeleNorm x * finIdeleNorm y := by
  simp only [finIdeleNorm, map_mul, Units.val_mul, Rat.cast_mul, mul_inv]

theorem finIdeleNorm_one : finIdeleNorm (1 : 𝔸ᶠ[𝓞 F, F]ˣ) = 1 := by
  simp only [finIdeleNorm, map_one, Units.val_one, Rat.cast_one, inv_one]

theorem finIdeleNorm_principal_mul_norm (a : Fˣ) :
    finIdeleNorm (New.principalIdele a) * |(Algebra.norm ℚ (a : F) : ℝ)| = 1 := by
  have h0 : Algebra.norm ℚ (a : F) ≠ 0 := Algebra.norm_ne_zero_iff.mpr a.ne_zero
  change finIdeleNorm (unitEmbedding (𝓞 F) F a) * _ = 1
  rw [finIdeleNorm, toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal,
    FractionalIdeal.absNorm_span_singleton]
  push_cast
  exact inv_mul_cancel₀ (by positivity)

/-- Setoid for the double-coset quotient `Dˣ(F) \ Dˣ(𝔸_F^f) / K`. -/
def quatDoubleCosetSetoid (D : QuatAlg F) (K : Subgroup D.QuatAdelic) : Setoid D.QuatAdelic where
  r g₁ g₂ := ∃ (γ : D.Carrierˣ) (u : K), g₂ = D.diagEmb γ * g₁ * (u : D.QuatAdelic)
  iseqv :=
    ⟨fun g ↦ ⟨1, 1, by simp⟩,
     fun ⟨γ, u, h⟩ ↦ ⟨γ⁻¹, u⁻¹, by rw [h, map_inv, Subgroup.coe_inv]; group⟩,
     fun ⟨γ₁, u₁, h₁⟩ ⟨γ₂, u₂, h₂⟩ ↦ ⟨γ₂ * γ₁, u₁ * u₂, by rw [h₂, h₁, map_mul, Subgroup.coe_mul]; group⟩⟩

/-- Double-coset space `Dˣ(F) \ Dˣ(𝔸_F^f) / K`. -/
abbrev QuatDoubleCoset (D : QuatAlg F) (K : Subgroup D.QuatAdelic) : Type _ :=
  Quotient (quatDoubleCosetSetoid D K)

/-- Explicit splitting `ℍ[k, a, b] ≃ₐ[k] M₂(k)` from a solution of `a x² + b y² = 1`. -/
def quatSplitOfConic {k : Type*} [Field k] [CharZero k] {a b : k} (ha : a ≠ 0)
    (hb : b ≠ 0) {x y : k} (h : a * x ^ 2 + b * y ^ 2 = 1) :
    ℍ[k, a, b] ≃ₐ[k] Matrix (Fin 2) (Fin 2) k where
  toFun q :=
    !![q.re + a * x * q.imI + b * y * q.imJ, a * b * (-y * q.imI + x * q.imJ + q.imK);
      -y * q.imI + x * q.imJ - q.imK, q.re - a * x * q.imI - b * y * q.imJ]
  invFun M :=
    let u := (M 0 0 - M 1 1) / 2
    let v := (M 0 1 / (a * b) + M 1 0) / 2
    ⟨(M 0 0 + M 1 1) / 2, x * u - b * y * v, y * u + a * x * v,
      (M 0 1 / (a * b) - M 1 0) / 2⟩
  left_inv q := by
    have hx2 : x ^ 2 = (1 - b * y ^ 2) / a := by field_simp [ha]; linear_combination h
    rcases q with ⟨q₀, q₁, q₂, q₃⟩
    ext <;> dsimp <;> field_simp [ha, hb] <;> ring_nf <;>
      (rw [hx2]; field_simp [ha]) <;> ring
  right_inv M := by
    have hx2 : x ^ 2 = (1 - b * y ^ 2) / a := by field_simp [ha]; linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [ha, hb] <;> ring_nf <;>
      (rw [hx2]; field_simp [ha]) <;> ring
  map_mul' p q := by
    have hx2 : x ^ 2 = (1 - b * y ^ 2) / a := by field_simp [ha]; linear_combination h
    rcases p with ⟨p₀, p₁, p₂, p₃⟩; rcases q with ⟨q₀, q₁, q₂, q₃⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring_nf;
       rw [hx2]; field_simp [ha]; ring)
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]

theorem conic_of_split {k : Type*} [Field k] [CharZero k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : ℍ[k, a, b] ≃ₐ[k] Matrix (Fin 2) (Fin 2) k) : ∃ x y : k, a * x ^ 2 + b * y ^ 2 = 1 := by
  let z := e.symm !![1, 0; 0, 0]
  let w := e.symm !![0, 0; 0, 1]
  have hz0 : z ≠ 0 := fun h ↦ by
    have := congrArg e h; simp [z] at this
    exact one_ne_zero (congrFun (congrFun this 0) 0)
  have hw0 : w ≠ 0 := fun h ↦ by
    have := congrArg e h; simp [w] at this
    exact one_ne_zero (congrFun (congrFun this 1) 1)
  have hzw : z * w = 0 := by
    have hmul : !![(1 : k), 0; 0, 0] * !![0, 0; 0, 1] = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp [z, w]; rw [← map_mul, hmul, map_zero]
  have hnrd : quatNrd z = 0 ∨ quatNrd w = 0 :=
    mul_eq_zero.mp (by rw [← map_mul, hzw, map_zero])
  have ⟨q, hq0, hn⟩ : ∃ q : ℍ[k, a, b], q ≠ 0 ∧ quatNrd q = 0 :=
    hnrd.elim (fun h ↦ ⟨z, hz0, h⟩) (fun h ↦ ⟨w, hw0, h⟩)
  rcases q with ⟨q₀, q₁, q₂, q₃⟩
  have hn' : q₀ ^ 2 - a * q₁ ^ 2 = b * (q₂ ^ 2 - a * q₃ ^ 2) := by
    simp [quatNrd] at hn; linear_combination hn
  by_cases hden : q₂ ^ 2 - a * q₃ ^ 2 = 0
  · by_cases h1 : q₁ = 0
    · have h0 : q₀ = 0 := sq_eq_zero_iff.mp (by
        rw [h1, hden, zero_pow two_ne_zero, mul_zero, sub_zero, mul_zero] at hn'; exact hn')
      have h3 : q₃ ≠ 0 := fun h3 ↦ hq0 (by
        have h2 : q₂ = 0 := sq_eq_zero_iff.mp (by rw [h3] at hden; simpa using hden)
        ext <;> assumption)
      exact ⟨q₂ / (a * q₃), 0, by field_simp [ha, h3]; linear_combination hden⟩
    · exact ⟨q₀ / (a * q₁), 0, by field_simp [ha, h1]; linear_combination hn' + b * hden⟩
  · set D := q₂ ^ 2 - a * q₃ ^ 2
    set c := (q₀ * q₂ - a * q₁ * q₃) / D
    set d := (q₁ * q₂ - q₀ * q₃) / D
    have hcd : c ^ 2 - a * d ^ 2 = b := by
      dsimp [c, d]; field_simp [hden]
      linear_combination (q₂ ^ 2 - a * q₃ ^ 2) * hn'
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun hd ↦ hb (by rw [hc, hd] at hcd; simp at hcd; exact hcd.symm)
      exact ⟨(1 + a) / (2 * a), (1 - a) / (2 * a * d), by
        field_simp [ha, hd]; rw [hc] at hcd; linear_combination -(1 - a) ^ 2 * hcd⟩
    · exact ⟨d / c, 1 / c, by field_simp [hc]; linear_combination -hcd⟩

/-- Local splitting at a finite place `v` via solubility of the norm conic `a x² + b y² = 1`. -/
theorem QuatAlg.isSplitAtFinPlace_iff (D : QuatAlg F) (v : New.FinPlace F) :
    D.IsSplitAtFinPlace v ↔
      ∃ x y : New.LocField v,
        algebraMap F (New.LocField v) D.a * x ^ 2 +
          algebraMap F (New.LocField v) D.b * y ^ 2 = 1 :=
  ⟨fun ⟨e⟩ ↦ conic_of_split ((map_ne_zero _).mpr D.ha) ((map_ne_zero _).mpr D.hb) e,
   fun ⟨_, _, h⟩ ↦ ⟨quatSplitOfConic ((map_ne_zero _).mpr D.ha) ((map_ne_zero _).mpr D.hb) h⟩⟩

section TotallyReal
variable [NumberField.IsTotallyReal F]

omit [NumberField F] in
/-- Real splitting criterion: `(a, b)_ℝ ≅ M₂(ℝ)` iff `a > 0 ∨ b > 0`. -/
theorem QuatAlg.isSplitAtInfPlace_iff (D : QuatAlg F) (τ : InfinitePlace F) :
    D.IsSplitAtInfPlace τ ↔ 0 < realEmb τ D.a ∨ 0 < realEmb τ D.b := by
  have ha : realEmb τ D.a ≠ 0 := (map_ne_zero _).mpr D.ha
  have hb : realEmb τ D.b ≠ 0 := (map_ne_zero _).mpr D.hb
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := conic_of_split ha hb e
    by_contra! hle
    have : realEmb τ D.a * x ^ 2 + realEmb τ D.b * y ^ 2 ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonpos_of_nonneg hle.1 (sq_nonneg x))
        (mul_nonpos_of_nonpos_of_nonneg hle.2 (sq_nonneg y))
    linarith
  · rcases h with h | h
    · exact ⟨quatSplitOfConic ha hb (x := (√(realEmb τ D.a))⁻¹) (y := 0)
        (by rw [inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne', zero_pow two_ne_zero,
          mul_zero, add_zero])⟩
    · exact ⟨quatSplitOfConic ha hb (x := 0) (y := (√(realEmb τ D.b))⁻¹)
        (by rw [zero_pow two_ne_zero, mul_zero, zero_add, inv_pow, Real.sq_sqrt h.le,
          mul_inv_cancel₀ h.ne'])⟩

/-- For a totally definite quaternion algebra `D`, every nonzero element has totally positive
reduced norm. -/
theorem QuatAlg.isTotallyPositive_nrd_of_definite (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (x : D.Carrierˣ) : NumberField.IsTotallyPositive (D.nrd x.val) := by
  rw [NumberField.isTotallyPositive_iff]
  intro τ _
  have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by
    simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
  have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
  have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
  have hx0 : (x : D.Carrier) ≠ 0 := x.ne_zero
  have hre : (realEmb τ (D.nrd x.val) : ℝ) =
      (realEmb τ x.val.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ x.val.imI) ^ 2 +
        (-realEmb τ D.b) * (realEmb τ x.val.imJ) ^ 2 +
        (realEmb τ D.a * realEmb τ D.b) * (realEmb τ x.val.imK) ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]; ring
  have hnn : 0 ≤ realEmb τ (D.nrd x.val) := by
    have ha' : 0 < -realEmb τ D.a := neg_pos.mpr ha
    have hb' : 0 < -realEmb τ D.b := neg_pos.mpr hb
    have hab' : 0 < realEmb τ D.a * realEmb τ D.b := mul_pos_of_neg_of_neg ha hb
    rw [hre]; positivity
  change 0 < realEmb τ (D.nrd x.val)
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hx0 ?_)
  rw [hre] at h0
  have h1 : (realEmb τ x.val.re) ^ 2 = 0 := by
    nlinarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg (realEmb τ x.val.imI)),
      mul_nonneg (neg_pos.mpr hb).le (sq_nonneg (realEmb τ x.val.imJ)),
      mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg (realEmb τ x.val.imK)),
      sq_nonneg (realEmb τ x.val.re)]
  have h2 : (-realEmb τ D.a) * (realEmb τ x.val.imI) ^ 2 = 0 := by
    nlinarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg (realEmb τ x.val.imI)),
      mul_nonneg (neg_pos.mpr hb).le (sq_nonneg (realEmb τ x.val.imJ)),
      mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg (realEmb τ x.val.imK))]
  have h3 : (-realEmb τ D.b) * (realEmb τ x.val.imJ) ^ 2 = 0 := by
    nlinarith [mul_nonneg (neg_pos.mpr hb).le (sq_nonneg (realEmb τ x.val.imJ)),
      mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg (realEmb τ x.val.imK))]
  have h4 : (realEmb τ D.a * realEmb τ D.b) * (realEmb τ x.val.imK) ^ 2 = 0 := by linarith
  have hinj := (realEmb τ).injective
  ext <;> apply hinj <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, map_zero]
  · exact sq_eq_zero_iff.mp h1
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (by linarith))
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left (by linarith))
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left (mul_pos_of_neg_of_neg ha hb).ne')

end TotallyReal

end Lib.HilbertGalois
