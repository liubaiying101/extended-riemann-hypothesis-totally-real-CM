module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Scalar Unit Invariance and Dedekind Ideal Factoring (`ThetaIdealFactor`)

1. `scUnit v`: diagonal scalar matrix `diag(v, v)` for `v : (𝓞 F)ˣ`, `scUnit_mem_GL2Plus`,
   `scUnit_smul`, and `slash_even_scUnit` (`Even W → slash W (scUnit v) φ = φ`).
2. `dual_one_mem_of_trace_int`: `t ∈ 𝓞 F` whenever `Tr(t · u) ∈ ℤ` for all `u ∈ 𝔡⁻¹`.
3. `ideal_factor_coprime`: Dedekind-domain factorization `4 𝔟_e 𝔞₀⁻¹ = 𝔫₂ 𝔡₂⁻¹` with
   `𝔫₂ ⊔ 𝔡₂ = ⊤`, `𝔫₂ ⊔ 𝔫 = ⊤`, `𝔡₂ ≤ span {2}`, `𝔡₂ ≤ 𝔫`, and `𝔞₀ ≤ 𝔫`.
-/

@[expose] public section

noncomputable section

open Complex Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ScalarUnits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Central scalar matrix `diag(v, v) ∈ GL₂(F)` for an integer unit `v : (𝓞 F)ˣ`. -/
def scUnit (v : (𝓞 F)ˣ) : GL (Fin 2) F :=
  Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma scUnit_coe (v : (𝓞 F)ˣ) : (scUnit v : Matrix (Fin 2) (Fin 2) F) = !![(v : F), 0; 0, (v : F)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scUnit, Matrix.scalar_apply, Matrix.diagonal]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma scUnit_det (v : (𝓞 F)ˣ) : ((scUnit v).det : F) = (v : F) ^ 2 := by
  change (scUnit v : Matrix (Fin 2) (Fin 2) F).det = (v : F) ^ 2
  rw [scUnit_coe, Matrix.det_fin_two]; simp [sq]

omit [NumberField.IsTotallyReal F] in
lemma scUnit_mem_GL2Plus (v : (𝓞 F)ˣ) : scUnit v ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, scUnit_det, NumberField.isTotallyPositive_iff]
  intro w hw
  rw [map_pow]
  exact sq_pos_iff.mpr <| mt (map_eq_zero (embedding_of_isReal hw)).mp <|
    (map_ne_zero_iff (algebraMap (𝓞 F) F) (FaithfulSMul.algebraMap_injective _ _)).mpr v.ne_zero

lemma scUnit_smul (v : (𝓞 F)ˣ) (τ : HilbertHalfSpace F) : scUnit v • τ = τ := by
  have hpos := scUnit_mem_GL2Plus v
  have hv0 : ((v : 𝓞 F) : F) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F) F) (FaithfulSMul.algebraMap_injective _ _)).mpr v.ne_zero
  ext w
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hpos w)]
  have hvw : (realEmb w (v : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hv0)
  simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply,
    scUnit_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  exact mul_div_cancel_left₀ _ hvw

omit [NumberField.IsTotallyReal F] in
private lemma abs_norm_unit_eq_one' (v : (𝓞 F)ˣ) : |Algebra.norm ℚ ((v : 𝓞 F) : F)| = 1 := by
  have hv : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((v : 𝓞 F) : F) = 1 := by
    ext x; simp only [FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_one_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a * v, by simp [← ha, Algebra.smul_def]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a * v⁻¹, by simp [← ha, Algebra.smul_def]⟩⟩
  have h := congrArg FractionalIdeal.absNorm hv
  simp only [FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_one] at h
  exact_mod_cast h

/-- Scalar matrices `diag(v, v)` act trivially at every even weight `W`. -/
theorem slash_even_scUnit {W : ℤ} (hW : Even W) (v : (𝓞 F)ˣ) (φ : HilbertHalfSpace F → ℂ) :
    slash W (scUnit v) φ = φ := by
  obtain ⟨m, rfl⟩ := hW
  have hm : m + m = 2 * m := by ring
  rw [hm]
  ext τ
  rw [slash, scUnit_smul, automorphyFactor]
  have hdn : detNormFactor (2 * m) (scUnit v) = 1 := by
    have hdq : |Algebra.norm ℚ ((scUnit v).det : F)| = 1 := by
      rw [scUnit_det v, map_pow, abs_pow, abs_norm_unit_eq_one' v, one_pow]
    have hdR : |(Algebra.norm ℚ ((scUnit v).det : F) : ℝ)| = 1 := by
      rw [← Rat.cast_abs, hdq, Rat.cast_one]
    rw [detNormFactor]
    change (|(Algebra.norm ℚ ((scUnit v).det : F) : ℝ)| ^ (((2 * m : ℤ) : ℝ) / 2) : ℝ) = (1 : ℂ)
    rw [hdR, Real.one_rpow, Complex.ofReal_one]
  have hprod : ∏ w : InfinitePlace F,
      (UpperHalfPlane.denom (toGLReal w (scUnit v)) (τ w)) ^ (-(2 * m) : ℤ) = 1 := by
    have hfac (w : InfinitePlace F) :
        UpperHalfPlane.denom (toGLReal w (scUnit v)) (τ w) = (realEmb w (v : F) : ℂ) := by
      simp [toGLReal, UpperHalfPlane.denom, scUnit_coe]
    simp_rw [hfac]
    have hnorm : (∏ w : InfinitePlace F, (realEmb w (v : F) : ℂ)) ^ (-(2 * m) : ℤ) = 1 := by
      have hp : (∏ w : InfinitePlace F, (realEmb w (v : F) : ℂ)) =
          ((Algebra.norm ℚ (v : F) : ℚ) : ℂ) := by
        simp only [realEmb, embedding_of_isReal_apply]
        rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (v : F)), Algebra.norm_eq_prod_embeddings ℚ ℂ (v : F),
          ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (v : F))
            (fun σ : F →ₐ[ℚ] ℂ ↦ σ (v : F)) (fun _ ↦ rfl)]
        exact Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
          ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
          (fun w ↦ InfinitePlace.embedding w (v : F)) (fun φ ↦ φ (v : F)) fun _ ↦ rfl
      rw [hp]
      rcases abs_eq zero_le_one |>.mp (abs_norm_unit_eq_one' v) with h | h
      · rw [h]; simp
      · rw [h, Rat.cast_neg, Rat.cast_one, show -(2 * m) = 2 * (-m) by ring, zpow_mul]
        norm_num
    simpa [Finset.prod_zpow] using hnorm
  have hdn' : detNormFactor (2 * m) (scUnit v) * ∏ w : InfinitePlace F,
      (UpperHalfPlane.denom (toGLReal w (scUnit v)) (τ w)) ^ (-(2 * m) : ℤ) = 1 := by
    rw [hdn, hprod, one_mul]
  rw [hdn', one_mul]

end ScalarUnits

section IdealFactoring

variable {F : Type} [Field F] [NumberField F]

/-- If `Tr_{F/ℚ}(t * u) ∈ ℤ` for all `u ∈ dual ℤ ℚ 1`, then `t ∈ 𝓞 F`. -/
theorem mem_one_of_trace_dual_one_int {t : F}
    (ht : ∀ u ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ k : ℤ, Algebra.trace ℚ F (t * u) = (k : ℚ)) :
    t ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hdd : FractionalIdeal.dual ℤ ℚ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) = 1 := by
    rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)),
      mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
  rw [← hdd]
  exact (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)).mpr fun u hu ↦ by
      obtain ⟨k, hk⟩ := ht u hu
      exact ⟨k, by rw [Algebra.traceForm_apply, hk]; simp⟩

omit [NumberField F] in
/-- Extract an `Ideal (𝓞 F)` from a fractional ideal `I ≤ 1`. -/
def comapIdeal (I : FractionalIdeal (𝓞 F)⁰ F) : Ideal (𝓞 F) :=
  (I : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)

omit [NumberField F] in
lemma coeIdeal_comapIdeal {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≤ 1) :
    (comapIdeal I : FractionalIdeal (𝓞 F)⁰ F) = I := by
  ext x; simp only [FractionalIdeal.mem_coeIdeal, comapIdeal, Submodule.mem_comap,
    Algebra.linearMap_apply, FractionalIdeal.mem_coeToSubmodule]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ by
    obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hI hx)
    exact ⟨y, hy.symm ▸ hx, hy⟩⟩

omit [NumberField F] in
lemma comapIdeal_ne_bot {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≤ 1) (hI0 : I ≠ 0) :
    comapIdeal I ≠ ⊥ := fun h ↦ hI0 <| by
  rw [← coeIdeal_comapIdeal hI, h]; simp

/-- Dedekind-domain factorization lemma for Step B. -/
theorem ideal_factor_coprime {𝔞₀ 𝔟_e 𝔫 : Ideal (𝓞 F)}
    (h𝔞₀ : 𝔞₀ ≠ ⊥) (h𝔟_e : 𝔟_e ≠ ⊥) (_h𝔫 : 𝔫 ≠ ⊥)
    {N8 : ℕ} (_hN8_pos : 0 < N8) (h8n : 8 * Ideal.absNorm 𝔫 ∣ N8)
    (hle : (1 : FractionalIdeal (𝓞 F)⁰ F) ⊓
      ((𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) * (𝔟_e : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ≤
      ((Ideal.span {(N8 : 𝓞 F)} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)) :
    𝔞₀ ≤ 𝔫 ∧
      ∃ (𝔫₂ 𝔡₂ : Ideal (𝓞 F)), 𝔫₂ ≠ ⊥ ∧ 𝔡₂ ≠ ⊥ ∧
        𝔫₂ ⊔ 𝔡₂ = ⊤ ∧ 𝔫₂ ⊔ 𝔫 = ⊤ ∧
        𝔡₂ ≤ Ideal.span {(2 : 𝓞 F)} ∧ 𝔡₂ ≤ 𝔫 ∧
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 : F) *
          (𝔟_e : FractionalIdeal (𝓞 F)⁰ F) * (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
          (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) * (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  let 𝔤 : Ideal (𝓞 F) := 𝔞₀ ⊔ 𝔟_e
  have h𝔤_ne : 𝔤 ≠ ⊥ := fun h ↦ h𝔞₀ (le_bot_iff.mp (le_sup_left.trans h.le))
  have h𝔤_frac : (𝔤 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by simpa using h𝔤_ne
  obtain ⟨𝔮_num, h𝔮_num⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : 𝔞₀ ≤ 𝔤)
  obtain ⟨𝔮_den, h𝔮_den⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : 𝔟_e ≤ 𝔤)
  have h𝔮_num_ne : 𝔮_num ≠ ⊥ := fun h ↦ h𝔞₀ (by rw [h𝔮_num, h, mul_bot])
  have h𝔮_den_ne : 𝔮_den ≠ ⊥ := fun h ↦ h𝔟_e (by rw [h𝔮_den, h, mul_bot])
  have hcoe_le {I J : Ideal (𝓞 F)} :
      (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F) → I ≤ J := fun h x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp
      (h ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨x, hx, rfl⟩))
    exact IsFractionRing.injective (𝓞 F) F hyx ▸ hy
  have hle_coe {I J : Ideal (𝓞 F)} :
      I ≤ J → (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F) := fun h _ hx ↦ by
    obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx
    exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨y, h hy, rfl⟩
  have hcop : 𝔮_num ⊔ 𝔮_den = ⊤ := by
    have h1 : (𝔤 : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔤 : FractionalIdeal (𝓞 F)⁰ F) * ((𝔮_num ⊔ 𝔮_den : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← FractionalIdeal.coeIdeal_mul, Ideal.mul_sup, ← h𝔮_num, ← h𝔮_den, FractionalIdeal.coeIdeal_sup]
    have h2 := congrArg ((𝔤 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ·) h1
    rw [inv_mul_cancel₀ h𝔤_frac, ← mul_assoc, inv_mul_cancel₀ h𝔤_frac, one_mul] at h2
    exact FractionalIdeal.coeIdeal_injective (by simpa using h2.symm)
  have hfrac_eq : (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) * (𝔟_e : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
      (𝔮_num : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have h1 : (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔤 : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_num : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← FractionalIdeal.coeIdeal_mul, ← h𝔮_num]
    have h2 : (𝔟_e : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔤 : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← FractionalIdeal.coeIdeal_mul, ← h𝔮_den]
    rw [h1, h2, mul_inv]
    calc (𝔤 : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_num : FractionalIdeal (𝓞 F)⁰ F) *
          ((𝔤 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
        = ((𝔤 : FractionalIdeal (𝓞 F)⁰ F) * (𝔤 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
            ((𝔮_num : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ring
      _ = (𝔮_num : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
          rw [mul_inv_cancel₀ h𝔤_frac, one_mul]
  have hnum_le_N8 : 𝔮_num ≤ Ideal.span {(N8 : 𝓞 F)} := by
    have h1 : (𝔮_num : FractionalIdeal (𝓞 F)⁰ F) ≤
        (𝔮_num : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have hden_le1 : (𝔮_den : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := FractionalIdeal.coeIdeal_le_one
      have h1_inv : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
        calc (1 : FractionalIdeal (𝓞 F)⁰ F) =
              (𝔮_den : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
                (mul_inv_cancel₀ (by simpa using h𝔮_den_ne)).symm
          _ ≤ 1 * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := mul_le_mul' hden_le1 le_rfl
          _ = (𝔮_den : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := one_mul _
      simpa only [mul_one] using mul_le_mul' le_rfl h1_inv
    have hle' : (𝔮_num : FractionalIdeal (𝓞 F)⁰ F) ≤
        ((Ideal.span {(N8 : 𝓞 F)} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
      (le_inf FractionalIdeal.coeIdeal_le_one (hfrac_eq ▸ h1)).trans hle
    exact hcoe_le hle'
  obtain ⟨K8, hK8⟩ := h8n
  have hN8_sp : Ideal.span {(N8 : 𝓞 F)} =
      Ideal.span {(4 : 𝓞 F)} * Ideal.span {((2 * Ideal.absNorm 𝔫 * K8 : ℕ) : 𝓞 F)} := by
    rw [Ideal.span_singleton_mul_span_singleton, hK8]
    congr 2; push_cast; ring
  have h4_le : 𝔮_num ≤ Ideal.span {(4 : 𝓞 F)} :=
    hnum_le_N8.trans (by rw [hN8_sp]; exact Ideal.mul_le_left)
  obtain ⟨𝔡₂, h𝔡₂⟩ := Ideal.dvd_iff_le.mpr h4_le
  have h𝔡₂_ne : 𝔡₂ ≠ ⊥ := fun h ↦ h𝔮_num_ne (by rw [h𝔡₂, h, mul_bot])
  have h4_ne : Ideal.span {(4 : 𝓞 F)} ≠ ⊥ := by simp
  have h𝔡₂_le : 𝔡₂ ≤ Ideal.span {((2 * Ideal.absNorm 𝔫 * K8 : ℕ) : 𝓞 F)} := by
    have hle4 : (Ideal.span {(4 : 𝓞 F)} : FractionalIdeal (𝓞 F)⁰ F) *
          (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) ≤
        (Ideal.span {(4 : 𝓞 F)} : FractionalIdeal (𝓞 F)⁰ F) *
          (Ideal.span {((2 * Ideal.absNorm 𝔫 * K8 : ℕ) : 𝓞 F)} : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, ← h𝔡₂, ← hN8_sp]
      exact hle_coe hnum_le_N8
    have hinv4 := mul_le_mul' (le_rfl : ((Ideal.span {(4 : 𝓞 F)} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ _) hle4
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul, one_mul] at hinv4
    exact hcoe_le hinv4
  have h𝔡₂_2 : 𝔡₂ ≤ Ideal.span {(2 : 𝓞 F)} := h𝔡₂_le.trans <|
    Ideal.span_singleton_le_span_singleton.mpr ⟨((Ideal.absNorm 𝔫 * K8 : ℕ) : 𝓞 F), by
      push_cast; ring⟩
  have h𝔡₂_𝔫 : 𝔡₂ ≤ 𝔫 := h𝔡₂_le.trans <| by
    rw [Ideal.span_singleton_le_iff_mem]
    have hmem : ((Ideal.absNorm 𝔫 : ℕ) : 𝓞 F) ∈ 𝔫 := Ideal.absNorm_mem 𝔫
    rw [show ((2 * Ideal.absNorm 𝔫 * K8 : ℕ) : 𝓞 F) =
        ((2 * K8 : ℕ) : 𝓞 F) * ((Ideal.absNorm 𝔫 : ℕ) : 𝓞 F) by push_cast; ring]
    exact 𝔫.mul_mem_left _ hmem
  have h𝔞₀_𝔫 : 𝔞₀ ≤ 𝔫 := by
    rw [h𝔮_num, h𝔡₂]
    exact Ideal.mul_le_right.trans (Ideal.mul_le_right.trans h𝔡₂_𝔫)
  have hcop2 : 𝔮_den ⊔ 𝔡₂ = ⊤ := by
    rw [sup_comm]
    exact top_le_iff.mp <| hcop ▸ sup_le_sup (h𝔡₂ ▸ Ideal.mul_le_right) le_rfl
  have hcopn : 𝔮_den ⊔ 𝔫 = ⊤ := top_le_iff.mp <| hcop2 ▸ sup_le_sup le_rfl h𝔡₂_𝔫
  refine ⟨h𝔞₀_𝔫, 𝔮_den, 𝔡₂, h𝔮_den_ne, h𝔡₂_ne, hcop2, hcopn, h𝔡₂_2, h𝔡₂_𝔫, ?_⟩
  have h4_frac : FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 : F) =
      ((Ideal.span {(4 : 𝓞 F)} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coeIdeal_span_singleton]; rfl
  have hba : (𝔟_e : FractionalIdeal (𝓞 F)⁰ F) * (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
      (𝔮_den : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_num : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have h1 : (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔤 : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_num : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← FractionalIdeal.coeIdeal_mul, ← h𝔮_num]
    have h2 : (𝔟_e : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔤 : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← FractionalIdeal.coeIdeal_mul, ← h𝔮_den]
    rw [h1, h2, mul_inv]
    calc (𝔤 : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_den : FractionalIdeal (𝓞 F)⁰ F) *
          ((𝔤 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔮_num : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
        = ((𝔤 : FractionalIdeal (𝓞 F)⁰ F) * (𝔤 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
            ((𝔮_den : FractionalIdeal (𝓞 F)⁰ F) * (𝔮_num : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h𝔤_frac, one_mul]
  rw [h4_frac, mul_assoc, hba, h𝔡₂, FractionalIdeal.coeIdeal_mul, mul_inv,
    mul_left_comm (𝔮_den : FractionalIdeal (𝓞 F)⁰ F), ← mul_assoc,
    mul_inv_cancel₀ (by simp), one_mul]

end IdealFactoring

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
