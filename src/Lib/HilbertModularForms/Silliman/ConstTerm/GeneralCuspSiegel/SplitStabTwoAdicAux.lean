module

public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalSubgroup
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Valuation and Unipotent Conjugation Helpers for 2-Adic Splitting (`SplitStabTwoAdicAux`)

Helper lemmas for `SplitStabTwoAdic` and `SplitStabArithAux`: valuation characterizations of
fractional-ideal membership, odd-polarization cancellation modulo `2`, `E12`/`E21F` membership in
`Gamma P 𝔫 c`, and conjugation identities for upper-triangular `GL₂(F)` elements.
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section TwoAdicAux

variable {F : Type} [Field F] [NumberField F]

/-- Valuation of the finite-adelic image of `x : F` at `𝔮`. -/
lemma valued_finiteAdele_algebraMap_apply (𝔮 : HeightOneSpectrum (𝓞 F)) (x : F) :
    Valued.v (((algebraMap F 𝔸ᶠ[𝓞 F, F]) x) 𝔮) = 𝔮.valuation F x :=
  𝔮.valuedAdicCompletion_eq_valuation' x

/-- Valuation characterization of membership in a nonzero fractional ideal. -/
lemma mem_fracIdeal_iff_forall_valuation_le {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F} :
    x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∀ 𝔮 : HeightOneSpectrum (𝓞 F),
        𝔮.valuation F x ≤ WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 I)) := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  rw [← algebraMap_mem_finiteAdelicIdeal_iff I x, mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  refine forall_congr' fun 𝔮 ↦ ?_
  rw [FiniteAdeleRing.mul_apply, mem_adicCompletionIntegers, map_mul,
    valued_finiteAdele_algebraMap_apply, valued_coe_units_inv_apply]
  have hlog : WithZero.log (Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) 𝔮)) = -(FractionalIdeal.count (K := F) 𝔮 I) := by
    rw [← neg_eq_iff_eq_neg, ← adicOrd_def, ← count_coe_toFractionalIdeal t 𝔮, ht]
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) 𝔮) = WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 I)) := by
    rw [← hlog, WithZero.exp_log (valued_coe_units_apply_ne_zero t 𝔮)]
  rw [htv, ← WithZero.exp_neg, neg_neg]
  constructor
  · intro h
    calc 𝔮.valuation F x
        = WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 I)) *
            (WithZero.exp (FractionalIdeal.count (K := F) 𝔮 I) * 𝔮.valuation F x) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 I)) * 1 :=
          mul_le_mul_of_nonneg_left h zero_le
      _ = _ := mul_one _
  · intro h
    calc WithZero.exp (FractionalIdeal.count (K := F) 𝔮 I) * 𝔮.valuation F x
        ≤ WithZero.exp (FractionalIdeal.count (K := F) 𝔮 I) *
            WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 I)) :=
          mul_le_mul_of_nonneg_left h zero_le
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]

lemma valuation_le_of_mem_fracIdeal {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {x : F}
    (hx : x ∈ I) (𝔮 : HeightOneSpectrum (𝓞 F)) :
    𝔮.valuation F x ≤ WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 I)) :=
  (mem_fracIdeal_iff_forall_valuation_le (I := Units.mk0 I hI)).mp hx 𝔮

lemma valuation_le_of_mem_span_two_mul {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {x : F}
    (hx : x ∈ spanSingleton (𝓞 F)⁰ (2 : F) * I) (𝔮 : HeightOneSpectrum (𝓞 F)) :
    𝔮.valuation F x ≤ 𝔮.valuation F (2 : F) * WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 I)) := by
  obtain ⟨y, hy, rfl⟩ := mem_singleton_mul.mp hx
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (valuation_le_of_mem_fracIdeal hI hy 𝔮) zero_le

lemma exists_mem_valuation_eq_count (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (𝔮 : HeightOneSpectrum (𝓞 F)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F),
      𝔮.valuation F u = WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 I)) := by
  by_contra! hne
  let J : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    FractionalIdeal.mk0 F ⟨𝔮.asIdeal, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using 𝔮.ne_bot)⟩
  have hle : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (J * I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by
    intro u hu
    rw [mem_fracIdeal_iff_forall_valuation_le]
    intro 𝔮'
    have hcnt : FractionalIdeal.count (K := F) 𝔮' (J * I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) =
        FractionalIdeal.count (K := F) 𝔮' (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) +
          FractionalIdeal.count (K := F) 𝔮' I := by
      change FractionalIdeal.count (K := F) 𝔮' ((J : FractionalIdeal (𝓞 F)⁰ F) * I) = _
      rw [FractionalIdeal.count_mul (K := F) (v := 𝔮') J.ne_zero I.ne_zero]; rfl
    rw [hcnt]
    by_cases hqq : 𝔮' = 𝔮
    · subst hqq
      rw [FractionalIdeal.count_self (K := F) (v := 𝔮')]
      have hlt : 𝔮'.valuation F u < WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮' I)) :=
        lt_of_le_of_ne (valuation_le_of_mem_fracIdeal I.ne_zero hu 𝔮') (hne u hu)
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hvu0 : 𝔮'.valuation F u ≠ 0 := (_root_.map_ne_zero _).mpr hu0
        rw [← WithZero.exp_log hvu0] at hlt ⊢
        rw [WithZero.exp_lt_exp] at hlt
        rw [WithZero.exp_le_exp]; omega
    · rw [FractionalIdeal.count_maximal_coprime (K := F) (v := 𝔮') (Ne.symm hqq), zero_add]
      exact valuation_le_of_mem_fracIdeal I.ne_zero hu 𝔮'
  have h1le : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
    calc (1 : FractionalIdeal (𝓞 F)⁰ F)
        = (I : FractionalIdeal (𝓞 F)⁰ F) * (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
          (mul_inv_cancel₀ I.ne_zero).symm
      _ ≤ ((J * I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
            (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by gcongr
      _ = (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [Units.val_mul, mul_inv_cancel_right₀ I.ne_zero]; rfl
  have h1mem : (1 : 𝓞 F) ∈ 𝔮.asIdeal := by
    have h := h1le (one_mem_one _)
    rw [mem_coeIdeal] at h; obtain ⟨a, ha, ha1⟩ := h
    rwa [show (1 : 𝓞 F) = a from IsFractionRing.injective (𝓞 F) F (by simpa using ha1.symm)]
  exact 𝔮.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)

lemma count_coeIdeal_eq_exponent (I : (Ideal (𝓞 F))⁰) (𝔮 : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count (K := F) 𝔮 (I.1 : FractionalIdeal (𝓞 F)⁰ F) =
      ((narrowRayModulus I).exponent 𝔮 : ℤ) := by
  rw [FractionalIdeal.count_coeIdeal (K := F) 𝔮 (nonZeroDivisors.ne_zero I.2),
    Modulus.exponent_def, narrowRayModulus_finitePart]

lemma count_pPartIdeal_of_mem {p : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) {𝔮 : HeightOneSpectrum (𝓞 F)}
    (h𝔮p : (p : 𝓞 F) ∈ 𝔮.asIdeal) :
    (narrowRayModulus (pPartIdeal p 𝔫)).exponent 𝔮 = (narrowRayModulus 𝔫).exponent 𝔮 := by
  classical
  rw [pPartIdeal, narrowRayModulus_exponent_prod_pow (F := F)]
  by_cases hs : 𝔮 ∈ (narrowRayModulus 𝔫).support
  · rw [ite_eq_left (Finset.mem_filter.mpr ⟨hs, h𝔮p⟩)]
  · have h0 : (narrowRayModulus 𝔫).exponent 𝔮 = 0 :=
      not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ 𝔮).not.mp hs)
    rw [h0]; split_ifs <;> rfl

lemma mem_two_mul_dual_of_trace_even {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {x : F}
    (hx : ∀ t ∈ I, ∃ m : ℤ, Algebra.trace ℚ F (x * t) = 2 * m) :
    x ∈ spanSingleton (𝓞 F)⁰ (2 : F) * dual ℤ ℚ I := by
  refine mem_singleton_mul.mpr ⟨(2 : F)⁻¹ * x, (mem_dual (A := ℤ) (K := ℚ) hI).mpr fun t ht ↦ ?_,
    by ring⟩
  obtain ⟨m, hm⟩ := hx t ht
  refine ⟨m, ?_⟩
  rw [Algebra.traceForm_apply, show (2 : F)⁻¹ * x * t = ((2 : ℚ)⁻¹ : ℚ) • (x * t) by
    rw [Algebra.smul_def, map_inv₀, map_ofNat, mul_assoc], map_smul, smul_eq_mul, hm]
  simp

lemma cancel_odd_pol_two [NumberField.IsTotallyReal F]
    (𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p : ℕ} {e : F}
    (he : IsOddPolChoice 𝔠 p e) (he0 : e ≠ 0) {J : FractionalIdeal (𝓞 F)⁰ F} {z : F}
    (hz : z ∈ J) (hez : e * z ∈ spanSingleton (𝓞 F)⁰ (2 : F) * ((𝔠 : FractionalIdeal (𝓞 F)⁰ F) * J)) :
    z ∈ spanSingleton (𝓞 F)⁰ (2 : F) * J := by
  let d := polDegree 𝔠 e
  have hpd : spanSingleton (𝓞 F)⁰ ((d : F) * e⁻¹) * (𝔠 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    polDegree_mul_inv_e_P_le 𝔠 he
  have hdz : (d : F) * z ∈ spanSingleton (𝓞 F)⁰ (2 : F) * J := by
    have hm := FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ ((d : F) * e⁻¹)) hez
    have hle : spanSingleton (𝓞 F)⁰ ((d : F) * e⁻¹) *
        (spanSingleton (𝓞 F)⁰ (2 : F) * ((𝔠 : FractionalIdeal (𝓞 F)⁰ F) * J)) ≤
        spanSingleton (𝓞 F)⁰ (2 : F) * J := by
      calc _ = (spanSingleton (𝓞 F)⁰ ((d : F) * e⁻¹) * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)) *
            (spanSingleton (𝓞 F)⁰ (2 : F) * J) := by ring
        _ ≤ 1 * (spanSingleton (𝓞 F)⁰ (2 : F) * J) := by gcongr
        _ = _ := one_mul _
    have := hle hm
    rwa [show ((d : F) * e⁻¹) * (e * z) = (d : F) * z by field_simp [he0]] at this
  obtain ⟨k, hk⟩ := odd_polDegree_of_isOddPolChoice he
  have h2kz : (2 : F) * ((k : F) * z) ∈ spanSingleton (𝓞 F)⁰ (2 : F) * J :=
    mem_singleton_mul.mpr ⟨(k : F) * z, by
      simpa [Algebra.smul_def] using (J : Submodule (𝓞 F) F).smul_mem (k : 𝓞 F) hz, rfl⟩
  have hsub := ((spanSingleton (𝓞 F)⁰ (2 : F) * J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hdz h2kz
  have hid : (d : F) * z - (2 : F) * ((k : F) * z) = z := by
    dsimp only [d]; rw [hk]; push_cast; ring
  rwa [hid] at hsub

lemma dual_periodIdeal (P : PolarizationData F) (c : NarrowClassGroup F) :
    dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) = (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [dual_eq_mul_inv, coe_periodIdeal, mul_inv, inv_inv, mul_left_comm,
    mul_inv_cancel₀ (dual_ne_zero ℤ ℚ one_ne_zero), mul_one]

lemma dual_inv_period_mul (P : PolarizationData F) (c : NarrowClassGroup F)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    dual ℤ ℚ ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) =
      (P.t c : FractionalIdeal (𝓞 F)⁰ F) *
        ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ^ 2 * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
  have hd : dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t c : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [coe_periodIdeal, mul_inv_cancel_left₀ (P.t c).ne_zero]
  rw [dual_eq_mul_inv, mul_inv, inv_inv, hd, sq]; ring

lemma E12_mem_Gamma [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {t : F}
    (ht : t ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) : E12 t ∈ Gamma P 𝔫 c := by
  have hdet : ((E12 t).det : F) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, E12_coe, Matrix.det_fin_two_of]; ring
  exact (mem_Gamma_iff P 𝔫 c).mpr ⟨det_one_mem_GL2Plus hdet,
    by rw [E12_coe]; exact one_mem_one _, by rw [E12_coe]; exact ht,
    by rw [E12_coe]; exact FractionalIdeal.zero_mem _, by rw [E12_coe]; exact one_mem_one _,
    by simp [E12_coe], ⟨1, Units.ext (by simp [hdet])⟩⟩

def E21F (s : F) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : F), 0; s, 1]
    (by rw [Matrix.det_fin_two_of]; norm_num)

lemma E21F_mem_Gamma [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {s : F}
    (hs : s ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) :
    E21F s ∈ Gamma P 𝔫 c := by
  have hdet : ((E21F s).det : F) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]; change (!![(1 : F), 0; s, 1]).det = 1
    rw [Matrix.det_fin_two_of]; ring
  exact (mem_Gamma_iff P 𝔫 c).mpr ⟨det_one_mem_GL2Plus hdet,
    one_mem_one _, FractionalIdeal.zero_mem _, hs,
    one_mem_one _, by simp [E21F], ⟨1, Units.ext (by simp [hdet])⟩⟩

omit [NumberField F] in
lemma upper_conj_identities (g_q γ₁ : GL (Fin 2) F)
    (hγ10 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    let β' := g_q * γ₁ * g_q⁻¹
    let α := (g_q : Matrix (Fin 2) (Fin 2) F) 0 0
    let g₀ := (g_q : Matrix (Fin 2) (Fin 2) F) 1 0
    let v₁ := (γ₁ : Matrix (Fin 2) (Fin 2) F) 0 0
    let v₂ := (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 1
    (β' : Matrix (Fin 2) (Fin 2) F) 0 0 + (β' : Matrix (Fin 2) (Fin 2) F) 1 1 = v₁ + v₂ ∧
    α ^ 2 * (β' : Matrix (Fin 2) (Fin 2) F) 1 0 + g₀ ^ 2 * (β' : Matrix (Fin 2) (Fin 2) F) 0 1 =
      α * g₀ * (v₁ - v₂) := by
  intro β' α g₀ v₁ v₂
  let β₀ := (g_q : Matrix (Fin 2) (Fin 2) F) 0 1
  let δ₀ := (g_q : Matrix (Fin 2) (Fin 2) F) 1 1
  let b₁ := (γ₁ : Matrix (Fin 2) (Fin 2) F) 0 1
  let Δ := (g_q.det : F)
  have hΔ_ne : Δ ≠ 0 := g_q.det.ne_zero
  have hΔ_eq : α * δ₀ - β₀ * g₀ = Δ := by
    rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply g_q).symm
  have hginv : ((g_q⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Δ⁻¹ • !![δ₀, -β₀; -g₀, α] := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
      Ring.inverse_unit, Units.val_inv_eq_inv_val, Matrix.adjugate_fin_two]
  have hcoe : (β' : Matrix (Fin 2) (Fin 2) F) =
      Δ⁻¹ • ((g_q : Matrix (Fin 2) (Fin 2) F) * (γ₁ : Matrix (Fin 2) (Fin 2) F) *
        !![δ₀, -β₀; -g₀, α]) := by
    dsimp only [β']; rw [Units.val_mul, Units.val_mul, hginv, Matrix.mul_smul]
  constructor
  · rw [hcoe]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hγ10, mul_zero, add_zero]
    change Δ⁻¹ * ((α * v₁) * δ₀ + (α * b₁ + β₀ * v₂) * -g₀) +
      Δ⁻¹ * ((g₀ * v₁) * -β₀ + (g₀ * b₁ + δ₀ * v₂) * α) = v₁ + v₂
    field_simp [hΔ_ne]; linear_combination (v₁ + v₂) * hΔ_eq
  · rw [hcoe]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hγ10, mul_zero, add_zero]
    change α ^ 2 * (Δ⁻¹ * ((g₀ * v₁) * δ₀ + (g₀ * b₁ + δ₀ * v₂) * -g₀)) +
      g₀ ^ 2 * (Δ⁻¹ * ((α * v₁) * -β₀ + (α * b₁ + β₀ * v₂) * α)) = α * g₀ * (v₁ - v₂)
    field_simp [hΔ_ne]; linear_combination α * g₀ * (v₁ - v₂) * hΔ_eq

end TwoAdicAux

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
