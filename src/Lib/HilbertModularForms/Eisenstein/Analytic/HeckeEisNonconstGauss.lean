module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharSums
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Inner `q₂` Gauss-sum evaluation for non-constant Fourier coefficients of `heckeEisRawSNonconst`

Evaluates the finite `fracQuot I₂ J₂` exponential sum against `rayCharGaussSum χ₂` for primitive
`χ₂`, producing `N(𝔫₁) N(𝔫₂) evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹` when `t ∈ P.t cl * 𝔯⁻¹` and `0`
otherwise.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma fracQuot_mul_le' (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔞 : (Ideal (𝓞 F))⁰) :
    ((I * FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, FractionalIdeal.coe_mk0]; simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔞.1)) (FractionalIdeal.zero_le _)

omit [NumberField.IsTotallyReal F] in
private lemma fracQuot_dvd_le (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {𝔞 𝔟 : (Ideal (𝓞 F))⁰} (h : 𝔞.1 ∣ 𝔟.1) :
    ((I * FractionalIdeal.mk0 F 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((I * FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0]
  refine mul_le_mul_of_nonneg_left (fun _ hx ↦ ?_) (FractionalIdeal.zero_le _)
  obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx
  exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨r, Ideal.le_of_dvd h hr, rfl⟩

omit [NumberField.IsTotallyReal F] in
private lemma exp_trace_eq_one_of_mem_dual {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0)
    {a b : F} (ha : a ∈ FractionalIdeal.dual ℤ ℚ I) (hb : b ∈ I) :
    Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (a * b) : ℚ) : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual hI).mp ha b hb
  rw [show Algebra.trace ℚ F (a * b) = (m : ℚ) by simpa [Algebra.traceForm_apply] using hm.symm]; push_cast
  simpa [mul_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m

omit [NumberField.IsTotallyReal F] in
private lemma exp_trace_eq_of_sub_mem {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0)
    {t x y : F} (ht : t ∈ FractionalIdeal.dual ℤ ℚ I) (hxy : x - y ∈ I) :
    Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * x) : ℚ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * y) : ℚ) : ℂ)) := by
  rw [show t * x = t * y + t * (x - y) by ring, map_add, Rat.cast_add, mul_add, Complex.exp_add, exp_trace_eq_one_of_mem_dual hI ht hxy, mul_one]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma fracQuotRep_mk_sub_mem' {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (x : F) (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    fracQuotRep (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) - x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
  have h : Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J)) =
      (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) := Quotient.out_eq _
  rw [Submodule.Quotient.eq] at h; exact h

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma fracQuotRep_eq_iff' {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (q₁ q₂ : fracQuot I J) :
    q₁ = q₂ ↔ fracQuotRep q₁ - fracQuotRep q₂ ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
  have h1 : (Submodule.Quotient.mk (Quotient.out q₁) : fracQuot I J) = q₁ := Quotient.out_eq q₁
  have h2 : (Submodule.Quotient.mk (Quotient.out q₂) : fracQuot I J) = q₂ := Quotient.out_eq q₂
  have h : q₁ = q₂ ↔ (Submodule.Quotient.mk (Quotient.out q₁) : fracQuot I J) = Submodule.Quotient.mk (Quotient.out q₂) := by rw [h1, h2]
  rw [h, Submodule.Quotient.eq]; rfl

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma finsum_fracQuot_congr {I₁ I₂ J₁ J₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hI : I₁ = I₂) (hJ : J₁ = J₂) (f : F → ℂ) :
    (∑ᶠ q : fracQuot I₁ J₁, f (fracQuotRep q)) = ∑ᶠ q : fracQuot I₂ J₂, f (fracQuotRep q) := by cases hI; cases hJ; rfl

omit [NumberField.IsTotallyReal F] in
private lemma finsum_fracQuot_neg_eq {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F)) (f : F → ℂ)
    (hf : ∀ x y : F, x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) → y ∈ (J : FractionalIdeal (𝓞 F)⁰ F) → f (x + y) = f x) :
    (∑ᶠ q : fracQuot I J, f (-fracQuotRep q)) = ∑ᶠ q : fracQuot I J, f (fracQuotRep q) := by
  have : Finite (fracQuot I J) := finite_fracQuot hJI; let : Fintype (fracQuot I J) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]; refine Fintype.sum_equiv (Equiv.neg (fracQuot I J)) _ _ fun q ↦ ?_
  have hq1 : (Submodule.Quotient.mk (Quotient.out (-q)) : fracQuot I J) = -q := Quotient.out_eq (-q)
  have hq2 : (Submodule.Quotient.mk (Quotient.out q) : fracQuot I J) = q := Quotient.out_eq q
  have h0 : (Submodule.Quotient.mk ⟨fracQuotRep (-q) + fracQuotRep q, Submodule.add_mem _ (Quotient.out (-q)).2 (Quotient.out q).2⟩ : fracQuot I J) = 0 := by
    change (Submodule.Quotient.mk (Quotient.out (-q)) : fracQuot I J) + Submodule.Quotient.mk (Quotient.out q) = 0; rw [hq1, hq2, neg_add_cancel]
  have hmem : fracQuotRep (-q) - (-fracQuotRep q) ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [sub_neg_eq_add]; exact (Submodule.Quotient.mk_eq_zero (((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap _)).mp h0
  change f (-fracQuotRep q) = f (fracQuotRep (-q)); rw [← add_sub_cancel (-fracQuotRep q) (fracQuotRep (-q))]
  exact (hf _ _ (Submodule.neg_mem _ (Quotient.out q).2) hmem).symm

omit [NumberField.IsTotallyReal F] in
private lemma dual_mul_eq (A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    FractionalIdeal.dual ℤ ℚ ((A * B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.dual ℤ ℚ (A : FractionalIdeal (𝓞 F)⁰ F) * ((B⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, FractionalIdeal.dual_eq_mul_inv, mul_inv, ← mul_assoc, ← FractionalIdeal.dual_eq_mul_inv, Units.val_inv_eq_inv_val]

omit [NumberField.IsTotallyReal F] in
private lemma finsum_exp_trace_inner (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔫₁ : (Ideal (𝓞 F))⁰)
    {t : F} (ht : t ∈ FractionalIdeal.dual ℤ ℚ ((M * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) :
    (∑ᶠ q : fracQuot M (M * FractionalIdeal.mk0 F 𝔫₁),
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * fracQuotRep q) : ℚ) : ℂ))) =
      open Classical in if t ∈ FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F) then (Ideal.absNorm 𝔫₁.1 : ℂ) else 0 := by
  classical
  have : Finite (fracQuot M (M * FractionalIdeal.mk0 F 𝔫₁)) := finite_fracQuot (fracQuot_mul_le' M 𝔫₁)
  let : Fintype (fracQuot M (M * FractionalIdeal.mk0 F 𝔫₁)) := Fintype.ofFinite _
  let e : F → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * y) : ℚ) : ℂ))
  by_cases htm : t ∈ FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F)
  · rw [ite_eq_left htm, finsum_eq_sum_of_fintype]
    have h1 : ∀ q : fracQuot M (M * FractionalIdeal.mk0 F 𝔫₁), e (fracQuotRep q) = 1 :=
      fun q ↦ exp_trace_eq_one_of_mem_dual (Units.ne_zero M) htm (Quotient.out q).2
    simp only [e] at h1; simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, card_fracQuot_mul]
  · rw [ite_eq_right htm]
    have hex : ∃ y₀ ∈ (M : FractionalIdeal (𝓞 F)⁰ F), e y₀ ≠ 1 := by
      by_contra! h; apply htm; refine (FractionalIdeal.mem_dual (Units.ne_zero M)).mpr fun y hy ↦ ?_
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h y hy)
      have hq : Algebra.trace ℚ F (t * y) = (n : ℚ) := by
        exact_mod_cast (mul_left_cancel₀ (a := 2 * Real.pi * Complex.I) (by simp [Real.pi_ne_zero]) (by rw [hn]; ring) : (Algebra.trace ℚ F (t * y) : ℂ) = (n : ℂ))
      exact ⟨n, by rw [Algebra.traceForm_apply, hq]; rfl⟩
    obtain ⟨y₀, hy₀, hy₀_ne⟩ := hex
    let q₀ : fracQuot M (M * FractionalIdeal.mk0 F 𝔫₁) := Submodule.Quotient.mk ⟨y₀, hy₀⟩
    have hshift : ∀ q : fracQuot M (M * FractionalIdeal.mk0 F 𝔫₁), e (fracQuotRep (q₀ + q)) = e y₀ * e (fracQuotRep q) := fun q ↦ by
      have hq_mem : fracQuotRep q ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q).2
      have hsum : q₀ + q = Submodule.Quotient.mk ⟨y₀ + fracQuotRep q, Submodule.add_mem _ hy₀ hq_mem⟩ := by
        conv_lhs => rhs; rw [← Quotient.out_eq q]
        rfl
      dsimp only [e]; rw [hsum, exp_trace_eq_of_sub_mem (Units.ne_zero _) ht (fracQuotRep_mk_sub_mem' _ (Submodule.add_mem _ hy₀ hq_mem)),
        mul_add, map_add, Rat.cast_add, mul_add, Complex.exp_add]
    set S := ∑ᶠ q : fracQuot M (M * FractionalIdeal.mk0 F 𝔫₁), e (fracQuotRep q)
    have hS : e y₀ * S = S := by
      simp only [S, finsum_eq_sum_of_fintype, Finset.mul_sum]
      calc (∑ q, e y₀ * e (fracQuotRep q)) = ∑ q, e (fracQuotRep (q₀ + q)) := Finset.sum_congr rfl fun q _ ↦ (hshift q).symm
        _ = ∑ q, e (fracQuotRep q) := Fintype.sum_equiv (Equiv.addLeft q₀) _ _ fun _ ↦ rfl
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hS, sub_self] : (1 - e y₀) * S = 0)).resolve_left (sub_ne_zero.mpr hy₀_ne.symm)

private lemma evalSignedChar_inv_neg_one' {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    open Classical in evalSignedChar χ⁻¹ (-1 : F) 1⁻¹ = ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ w).val := by
  classical
  have hneg1 : (-1 : F) ≠ 0 := by norm_num
  have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 (-1 : F) hneg1) = 1 := Units.ext <| by simp [coe_toPrincipalIdeal, spanSingleton_neg_eq]
  have hc1 : charOnFracIdeal χ⁻¹ 1 = 1 := by simp only [charOnFracIdeal, one_mem, ↓reduceDIte]; change (χ⁻¹ (rayClassMk (narrowRayModulus 𝔫) 1) : ℂ) = 1; simp
  have hlt : ∀ w : {w : InfinitePlace F // w.IsReal}, ¬ (0 : ℝ) < realEmb w.1 (-1) := fun _ ↦ by rw [map_neg, map_one]; norm_num
  simp only [evalSignedChar, hneg1, ↓reduceDIte, inv_one, mul_one, htp, hc1, hlt, ↓reduceIte]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [charSign_inv]

private lemma rayCharGaussSum_inv_eq_of_isFinitePrimitive {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hprim : IsFinitePrimitive χ) :
    let 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    let I := (FractionalIdeal.mk0 F 𝔫)⁻¹ * 𝔡Inv
    rayCharGaussSum χ⁻¹ = ∑ᶠ q : fracQuot I 𝔡Inv, evalSignedChar χ⁻¹ (fracQuotRep q) I⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (fracQuotRep q) : ℚ) : ℂ)) := by
  have aux : ∀ {c : (Ideal (𝓞 F))⁰}, c = 𝔫 → ∀ p : NarrowRayClassGroup c →* ℂˣ, rayCharToMathlibHecke p = rayCharToMathlibHecke χ⁻¹ →
      (∑ᶠ q : fracQuot ((FractionalIdeal.mk0 F c)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal 1) (TauCeti.HilbertModular.polarizationCoordinateIdeal 1),
        evalSignedChar p (fracQuotRep q) (FractionalIdeal.mk0 F c * (TauCeti.HilbertModular.polarizationCoordinateIdeal 1)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (fracQuotRep q) : ℚ) : ℂ))) =
      (∑ᶠ q : fracQuot ((FractionalIdeal.mk0 F 𝔫)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal 1) (TauCeti.HilbertModular.polarizationCoordinateIdeal 1),
        evalSignedChar χ⁻¹ (fracQuotRep q) (((FractionalIdeal.mk0 F 𝔫)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal 1)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (fracQuotRep q) : ℚ) : ℂ))) := by
    intro c hc' p hp; subst hc'
    have hpeq : p = χ⁻¹ := HeckeCharacter.ofRayClassCharacter_injective (narrowRayModulus c)
      (by ext y; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y) hp)
    rw [hpeq, show ((FractionalIdeal.mk0 F c)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹ =
      FractionalIdeal.mk0 F c * (TauCeti.HilbertModular.polarizationCoordinateIdeal 1)⁻¹ by rw [mul_inv, inv_inv, mul_comm]]
  exact aux ((finCond_inv χ).trans (Subtype.ext hprim)) (rayCharPrimFin χ⁻¹) (hecke_primFin χ⁻¹)

private lemma outer_q1_gauss_eval (P : PolarizationData F) {𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hprim : IsFinitePrimitive χ₂) (cl : NarrowClassGroup F)
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {t : F} (ht0 : t ≠ 0)
    (htM : t ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) :
    let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
    rayCharGaussSum χ₂ * ∑ᶠ q : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂), evalSignedChar χ₂⁻¹ (-fracQuotRep q) I₂⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * fracQuotRep q) : ℚ) : ℂ)) =
      (Ideal.absNorm 𝔫₂.1 : ℂ) * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ := by
  classical
  intro I₂
  let M : (FractionalIdeal (𝓞 F)⁰ F)ˣ := periodIdeal P cl * 𝔯
  have hM_eq : I₂ * FractionalIdeal.mk0 F 𝔫₂ = M := by
    dsimp only [I₂, M]; calc _ = periodIdeal P cl * 𝔯 * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel, mul_one]
  have hdual_M : FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F) = ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [M]; rw [dual_mul_eq, dual_periodIdeal, Units.val_mul, Units.val_inv_eq_inv_val]
  let T : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 t ht0) * (P.t cl * 𝔯⁻¹)⁻¹
  have hT_le : (T : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    dsimp only [T]; rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val]
    exact (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr htM) (FractionalIdeal.zero_le _)).trans_eq (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  obtain ⟨𝔗₀, h𝔗₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hT_le
  have h𝔗₀_ne : 𝔗₀ ≠ ⊥ := fun hbot ↦ Units.ne_zero T (by rw [← h𝔗₀, hbot, FractionalIdeal.coeIdeal_bot])
  let 𝔗 : (Ideal (𝓞 F))⁰ := ⟨𝔗₀, mem_nonZeroDivisors_of_ne_zero h𝔗₀_ne⟩
  by_cases hT_mem : T ∈ idealsPrimeTo (narrowRayModulus 𝔫₂)
  · have hcop : IsCoprime 𝔗.1 𝔫₂.1 := Ideal.isCoprime_iff_sup_eq.mpr <| by
      by_contra hnt; obtain ⟨M₀, hM₀, hle⟩ := Ideal.exists_le_maximal _ hnt
      let v : HeightOneSpectrum (𝓞 F) := ⟨M₀, hM₀.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔫₂.2 (bot_unique (hb ▸ le_sup_right.trans hle))⟩
      have hcnt0 := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hT_mem v ((Modulus.mem_support_iff (narrowRayModulus 𝔫₂) v).mpr (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)))
      rw [← h𝔗₀] at hcnt0; exact ((FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔗₀_ne).mp hcnt0) (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))
    let 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    let I_gauss := (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔡Inv
    have hp : periodIdeal P cl = (P.t cl)⁻¹ * 𝔡Inv := Units.ext <| by
      rw [periodIdeal, Units.val_mul, Units.val_inv_eq_inv_val, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul]
    have hI_gauss : (P.t cl * 𝔯⁻¹) * I₂ = I_gauss := by
      dsimp only [I₂, I_gauss]; rw [hp]; calc (P.t cl * 𝔯⁻¹) * ((P.t cl)⁻¹ * 𝔡Inv * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯)
          = (P.t cl * (P.t cl)⁻¹) * (𝔯⁻¹ * 𝔯) * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔡Inv) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel, inv_mul_cancel, one_mul, one_mul]
    have hJ_gauss : I_gauss * FractionalIdeal.mk0 F 𝔫₂ = 𝔡Inv := by dsimp only [I_gauss]; rw [mul_comm (FractionalIdeal.mk0 F 𝔫₂)⁻¹ _, mul_assoc, inv_mul_cancel, mul_one]
    have ht_gauss : ∀ y ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F), t * y ∈ (I_gauss : FractionalIdeal (𝓞 F)⁰ F) := fun y hy ↦ by rw [← hI_gauss, Units.val_mul]; exact FractionalIdeal.mul_mem_mul htM hy
    obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
    have hta : (t⁻¹ : F) * (a : F) ∈ ((P.t cl * 𝔯⁻¹)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ).1 := by
      have haT : (a : F) ∈ (T : FractionalIdeal (𝓞 F)⁰ F) := by rw [← h𝔗₀, FractionalIdeal.mem_coeIdeal]; exact ⟨a, ha, rfl⟩
      have h1 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ t⁻¹) haT
      rw [show FractionalIdeal.spanSingleton (𝓞 F)⁰ t⁻¹ = ((toPrincipalIdeal (𝓞 F) F (Units.mk0 t ht0))⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) from by
          rw [Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, Units.val_mk0, ← map_inv₀], ← Units.val_mul,
        show (toPrincipalIdeal (𝓞 F) F (Units.mk0 t ht0))⁻¹ * T = (P.t cl * 𝔯⁻¹)⁻¹ by dsimp only [T]; rw [← mul_assoc, inv_mul_cancel, one_mul]] at h1; exact h1
    let φ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂) → fracQuot I_gauss 𝔡Inv := fun q ↦ Submodule.Quotient.mk ⟨t * fracQuotRep q, ht_gauss _ (Quotient.out q).2⟩
    have hφ_bij : Function.Bijective φ := ⟨fun q₁ q₂ hq ↦ by
      rw [Submodule.Quotient.eq] at hq
      have h1 := FractionalIdeal.mul_mem_mul hta (show t * (fracQuotRep q₁ - fracQuotRep q₂) ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) by simpa [mul_sub] using hq)
      rw [show (t⁻¹ * (a : F)) * (t * (fracQuotRep q₁ - fracQuotRep q₂)) = (t⁻¹ * t) * ((a : F) * (fracQuotRep q₁ - fracQuotRep q₂)) by ring, inv_mul_cancel₀ ht0, one_mul, ← Units.val_mul,
        show (P.t cl * 𝔯⁻¹)⁻¹ * 𝔡Inv = I₂ * FractionalIdeal.mk0 F 𝔫₂ by rw [← hJ_gauss, ← hI_gauss, ← mul_assoc, inv_mul_cancel_left]] at h1
      have h2 : (b : F) * (fracQuotRep q₁ - fracQuotRep q₂) ∈ (I₂ * FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_comm (b : F), Units.val_mul, FractionalIdeal.coe_mk0]; exact FractionalIdeal.mul_mem_mul (Submodule.sub_mem _ (Quotient.out q₁).2 (Quotient.out q₂).2) ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨b, hb, rfl⟩)
      have habF : (a : F) + (b : F) = 1 := by exact_mod_cast hab
      exact (fracQuotRep_eq_iff' q₁ q₂).mpr <| (show fracQuotRep q₁ - fracQuotRep q₂ = (a : F) * (fracQuotRep q₁ - fracQuotRep q₂) + (b : F) * (fracQuotRep q₁ - fracQuotRep q₂) by linear_combination -(fracQuotRep q₁ - fracQuotRep q₂) * habF) ▸ Submodule.add_mem _ h1 h2, fun q' ↦ by
      let y : F := ((t⁻¹ : F) * (a : F)) * fracQuotRep q'
      have hy : y ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1 := FractionalIdeal.mul_mem_mul hta (Quotient.out q').2; rwa [← Units.val_mul, show (P.t cl * 𝔯⁻¹)⁻¹ * I_gauss = I₂ by rw [← hI_gauss, inv_mul_cancel_left]] at h1
      refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, ?_⟩
      have h1 := FractionalIdeal.mul_mem_mul htM (fracQuotRep_mk_sub_mem' (J := I₂ * FractionalIdeal.mk0 F 𝔫₂) y hy)
      rw [← Units.val_mul, show (P.t cl * 𝔯⁻¹) * (I₂ * FractionalIdeal.mk0 F 𝔫₂) = 𝔡Inv by rw [← mul_assoc, hI_gauss, hJ_gauss]] at h1
      have h2 : t * y - fracQuotRep q' = (-b : 𝓞 F) • fracQuotRep q' := by
        have habF : (a : F) + (b : F) = 1 := by exact_mod_cast hab
        dsimp only [y]; rw [Algebra.smul_def, map_neg, show t * ((t⁻¹ : F) * (a : F) * fracQuotRep q') = (a : F) * fracQuotRep q' by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]]; linear_combination fracQuotRep q' * habF
      have h3' : (-b : 𝓞 F) • fracQuotRep q' ∈ (I_gauss * FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [Units.val_mul, mul_comm, FractionalIdeal.coe_mk0, Algebra.smul_def, map_neg]; exact FractionalIdeal.mul_mem_mul (Submodule.neg_mem _ ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨b, hb, rfl⟩)) (Quotient.out q').2
      rw [← Units.val_mul, hJ_gauss] at h3'; have hq' : (Submodule.Quotient.mk (Quotient.out q') : fracQuot I_gauss 𝔡Inv) = q' := Quotient.out_eq q'
      rw [← hq', Submodule.Quotient.eq]; change t * fracQuotRep (Submodule.Quotient.mk ⟨y, hy⟩ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂)) - fracQuotRep q' ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F)
      rw [show t * fracQuotRep (Submodule.Quotient.mk ⟨y, hy⟩ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂)) - fracQuotRep q' = t * (fracQuotRep (Submodule.Quotient.mk ⟨y, hy⟩ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂)) - y) + (t * y - fracQuotRep q') by ring]
      exact Submodule.add_mem _ h1 (by rw [h2]; exact h3')⟩
    let s₂ : ℂ := ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ₂ w).val
    have hs₂_sq : s₂ * s₂ = 1 := by dsimp only [s₂]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun w _ ↦ by rw [← mul_pow]; norm_num
    have hc_inv_mul : evalSignedChar χ₂⁻¹ t (P.t cl * 𝔯⁻¹)⁻¹ * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ = 1 := by
      simp only [evalSignedChar, ht0, ↓reduceDIte]
      have hsgn : (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 t then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₂⁻¹ w).val) *
          (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 t then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₂ w).val) = 1 := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun w _ ↦ by rw [charSign_inv]; split_ifs <;> [norm_num; (rw [← mul_pow]; norm_num)]
      have hch : charOnFracIdeal χ₂⁻¹ T * charOnFracIdeal χ₂ T = 1 := by
        rw [charOnFracIdeal, dite_eq_left hT_mem, charOnFracIdeal, dite_eq_left hT_mem, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      change (_ * charOnFracIdeal χ₂⁻¹ T) * (_ * charOnFracIdeal χ₂ T) = 1; rw [show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring, hsgn, hch, one_mul]
    have hterm_map : ∀ q : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂),
        evalSignedChar χ₂⁻¹ (-fracQuotRep q) I₂⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * fracQuotRep q) : ℚ) : ℂ)) =
          s₂ * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ * (evalSignedChar χ₂⁻¹ (fracQuotRep (φ q)) I_gauss⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (fracQuotRep (φ q)) : ℚ) : ℂ))) := fun q ↦ by
      have hq_mem : fracQuotRep q ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q).2
      have hsub : fracQuotRep (φ q) - t * fracQuotRep q ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) := fracQuotRep_mk_sub_mem' (J := 𝔡Inv) _ (ht_gauss _ hq_mem)
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * fracQuotRep q) : ℚ) : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (fracQuotRep (φ q)) : ℚ) : ℂ)) := by
        have hd1 : (1 : F) ∈ FractionalIdeal.dual ℤ ℚ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [show (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ 1 from by dsimp only [𝔡Inv]; rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul], FractionalIdeal.dual_dual]; exact FractionalIdeal.one_mem_one _
        simpa using (exp_trace_eq_of_sub_mem (Units.ne_zero 𝔡Inv) hd1 hsub).symm
      have hchar1 : evalSignedChar χ₂⁻¹ (fracQuotRep (φ q)) I_gauss⁻¹ = evalSignedChar χ₂⁻¹ (t * fracQuotRep q) I_gauss⁻¹ := by
        rw [← add_sub_cancel (t * fracQuotRep q) (fracQuotRep (φ q))]; exact evalSignedChar_add_mem χ₂⁻¹ (ht_gauss _ hq_mem) (by rw [← Units.val_mul, hJ_gauss]; exact hsub)
      have hchar2 : evalSignedChar χ₂⁻¹ (t * fracQuotRep q) I_gauss⁻¹ = s₂ * evalSignedChar χ₂⁻¹ t (P.t cl * 𝔯⁻¹)⁻¹ * evalSignedChar χ₂⁻¹ (-fracQuotRep q) I₂⁻¹ := by
        rw [show t * fracQuotRep q = (-t) * (-fracQuotRep q) by ring, ← hI_gauss, evalSignedChar_mul χ₂⁻¹ (Submodule.neg_mem _ htM) (Submodule.neg_mem _ hq_mem),
          show -t = (-1 : F) * t by ring, show (P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = 1 * (P.t cl * 𝔯⁻¹) by rw [one_mul],
          evalSignedChar_mul χ₂⁻¹ (Submodule.neg_mem _ (FractionalIdeal.one_mem_one _)) htM, evalSignedChar_inv_neg_one' χ₂, one_mul]
      have hchar3 : evalSignedChar χ₂⁻¹ (-fracQuotRep q) I₂⁻¹ = s₂ * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ * evalSignedChar χ₂⁻¹ (fracQuotRep (φ q)) I_gauss⁻¹ := by
        rw [hchar1, hchar2, show s₂ * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ *
            (s₂ * evalSignedChar χ₂⁻¹ t (P.t cl * 𝔯⁻¹)⁻¹ * evalSignedChar χ₂⁻¹ (-fracQuotRep q) I₂⁻¹) =
          (s₂ * s₂) * (evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ * evalSignedChar χ₂⁻¹ t (P.t cl * 𝔯⁻¹)⁻¹) * evalSignedChar χ₂⁻¹ (-fracQuotRep q) I₂⁻¹ by ring,
          hs₂_sq, mul_comm (evalSignedChar χ₂ t _), hc_inv_mul, one_mul, one_mul]
      rw [hchar3, hexp]; ring
    have hfin_outer : Finite (fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂)) := finite_fracQuot (fracQuot_mul_le' I₂ 𝔫₂)
    have hfin_gauss : Finite (fracQuot I_gauss 𝔡Inv) := by rw [← hJ_gauss]; exact finite_fracQuot (fracQuot_mul_le' I_gauss 𝔫₂)
    let : Fintype (fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂)) := Fintype.ofFinite _
    let : Fintype (fracQuot I_gauss 𝔡Inv) := Fintype.ofFinite _
    rw [show (∑ᶠ q : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂), evalSignedChar χ₂⁻¹ (-fracQuotRep q) I₂⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * fracQuotRep q) : ℚ) : ℂ))) =
        s₂ * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ * rayCharGaussSum χ₂⁻¹ by
      rw [finsum_congr hterm_map, finsum_eq_sum_of_fintype, ← Finset.mul_sum, Fintype.sum_bijective φ hφ_bij
          (fun q ↦ evalSignedChar χ₂⁻¹ (fracQuotRep (φ q)) I_gauss⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (fracQuotRep (φ q)) : ℚ) : ℂ)))
          (fun q' ↦ evalSignedChar χ₂⁻¹ (fracQuotRep q') I_gauss⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (fracQuotRep q') : ℚ) : ℂ))) (fun _ ↦ rfl),
        ← finsum_eq_sum_of_fintype, ← rayCharGaussSum_inv_eq_of_isFinitePrimitive χ₂ hprim]]
    have hgs := rayCharGaussSum_mul_inv χ₂; rw [show (finiteConductor0 χ₂ : (Ideal (𝓞 F))⁰) = 𝔫₂ from Subtype.ext hprim] at hgs
    calc rayCharGaussSum χ₂ * (s₂ * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ * rayCharGaussSum χ₂⁻¹)
        = s₂ * (rayCharGaussSum χ₂ * rayCharGaussSum χ₂⁻¹) * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ := by ring
      _ = (s₂ * s₂) * (Ideal.absNorm 𝔫₂.1 : ℂ) * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ := by rw [hgs]; dsimp only [s₂]; ring
      _ = (Ideal.absNorm 𝔫₂.1 : ℂ) * evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ := by rw [hs₂_sq, one_mul]
  · rw [show evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹ = 0 from by rw [evalSignedChar, dite_eq_right ht0, charOnFracIdeal, dite_eq_right hT_mem, mul_zero], mul_zero]
    have hncop : ¬ IsCoprime 𝔗.1 𝔫₂.1 := fun hcop ↦ hT_mem <| TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
      rw [← h𝔗₀, FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔗₀_ne]; intro hvT
      exact v.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcop) ▸ sup_le (Ideal.le_of_dvd hvT) (Ideal.le_of_dvd ((Modulus.mem_support_iff (narrowRayModulus 𝔫₂) v).mp hv))))
    let 𝔤 : (Ideal (𝓞 F))⁰ := ⟨𝔗.1 ⊔ 𝔫₂.1, mem_nonZeroDivisors_of_ne_zero fun hbot ↦ nonZeroDivisors.ne_zero 𝔫₂.2 (le_antisymm (le_sup_right.trans_eq hbot) bot_le)⟩
    let 𝔟 : (Ideal (𝓞 F))⁰ := idealDiv 𝔫₂ 𝔤
    have h𝔟𝔤 : 𝔟 * 𝔤 = 𝔫₂ := by rw [mul_comm, ← idealDiv_spec (Ideal.dvd_iff_le.mpr le_sup_right)]
    have h𝔟_dvd : 𝔟.1 ∣ 𝔫₂.1 := ⟨𝔤.1, congrArg Subtype.val h𝔟𝔤.symm⟩
    have hndvd : ¬ (finiteConductor0 χ₂⁻¹).1 ∣ 𝔟.1 := fun hd ↦ by
      rw [congrArg Subtype.val (finCond_inv χ₂)] at hd; change (RayClassCharacter.conductor χ₂).finitePart ∣ 𝔟.1 at hd; rw [hprim] at hd
      exact (fun htop ↦ hncop (Ideal.isCoprime_iff_sup_eq.mpr htop)) <| top_le_iff.mp <| Ideal.le_of_dvd <| by
        simpa [Ideal.one_eq_top] using (mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero 𝔟.2)).mp (show 𝔟.1 * 𝔤.1 ∣ 𝔟.1 * 1 by rw [mul_one, ← Submonoid.coe_mul, h𝔟𝔤]; exact hd)
    have ht_I2b : t ∈ FractionalIdeal.dual ℤ ℚ ((I₂ * FractionalIdeal.mk0 F 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      have hIb : I₂ * FractionalIdeal.mk0 F 𝔟 = M * (FractionalIdeal.mk0 F 𝔤)⁻¹ := by rw [← hM_eq, ← h𝔟𝔤, map_mul, mul_assoc I₂, mul_assoc (FractionalIdeal.mk0 F 𝔟), mul_inv_cancel, mul_one]
      rw [hIb, dual_mul_eq, hdual_M, inv_inv, ← Units.val_mul]
      have hT_le_g : (T : FractionalIdeal (𝓞 F)⁰ F) ≤ (FractionalIdeal.mk0 F 𝔤 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← h𝔗₀, FractionalIdeal.coe_mk0]; intro _ hx; obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx
        exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨r, (le_sup_left : 𝔗.1 ≤ 𝔗.1 ⊔ 𝔫₂.1) hr, rfl⟩
      have h1 := mul_le_mul_of_nonneg_left hT_le_g (FractionalIdeal.zero_le ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
      rw [← Units.val_mul, show (P.t cl * 𝔯⁻¹) * T = toPrincipalIdeal (𝓞 F) F (Units.mk0 t ht0) by dsimp only [T]; rw [mul_left_comm, mul_inv_cancel, mul_one], coe_toPrincipalIdeal, Units.val_mk0] at h1
      rw [Units.val_mul]; exact h1 (FractionalIdeal.mem_spanSingleton_self _ _)
    let f : F → ℂ := fun y ↦ evalSignedChar χ₂⁻¹ (-y) I₂⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * y) : ℚ) : ℂ))
    have hf_inv2 : ∀ x y : F, x ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) → y ∈ (I₂ * FractionalIdeal.mk0 F (𝔟 * 𝔤) : FractionalIdeal (𝓞 F)⁰ F) → f (x + y) = f x := fun x y hx hy ↦ by
      rw [← Units.val_mul, h𝔟𝔤] at hy; dsimp only [f]; rw [show -(x + y) = -x + (-y) by ring, evalSignedChar_add_mem χ₂⁻¹ (Submodule.neg_mem _ hx) (Submodule.neg_mem _ hy),
        exp_trace_eq_of_sub_mem (Units.ne_zero M) (hdual_M.symm ▸ htM) (by rw [add_sub_cancel_left, ← hM_eq]; exact hy)]
    suffices h0 : (∑ᶠ q : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂), f (fracQuotRep q)) = 0 by rw [h0, mul_zero]
    rw [finsum_fracQuot_congr rfl (congrArg (I₂ * FractionalIdeal.mk0 F ·) h𝔟𝔤.symm) f, finsum_fracQuot_mul_eq_double I₂ 𝔟 𝔤 f hf_inv2]
    refine finsum_eq_zero_of_forall_eq_zero fun q₁ ↦ ?_
    let a₀ : F := -fracQuotRep q₁
    have ha₀ : a₀ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := Submodule.neg_mem _ (Quotient.out q₁).2
    have hfin_in : Finite (fracQuot (I₂ * FractionalIdeal.mk0 F 𝔟) (I₂ * FractionalIdeal.mk0 F (𝔟 * 𝔤))) := by rw [h𝔟𝔤]; exact finite_fracQuot (fracQuot_dvd_le I₂ h𝔟_dvd)
    let : Fintype (fracQuot (I₂ * FractionalIdeal.mk0 F 𝔟) (I₂ * FractionalIdeal.mk0 F (𝔟 * 𝔤))) := Fintype.ofFinite _
    have hterm2 : ∀ q₂ : fracQuot (I₂ * FractionalIdeal.mk0 F 𝔟) (I₂ * FractionalIdeal.mk0 F (𝔟 * 𝔤)), f (fracQuotRep q₁ + fracQuotRep q₂) =
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * fracQuotRep q₁) : ℚ) : ℂ)) * evalSignedChar χ₂⁻¹ (a₀ + (-fracQuotRep q₂)) I₂⁻¹ := fun q₂ ↦ by
      have hq₂_mem : fracQuotRep q₂ ∈ (I₂ * FractionalIdeal.mk0 F 𝔟 : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q₂).2
      dsimp only [f, a₀]; rw [show -(fracQuotRep q₁ + fracQuotRep q₂) = -fracQuotRep q₁ + (-fracQuotRep q₂) by ring, exp_trace_eq_of_sub_mem (Units.ne_zero _) ht_I2b (by rw [add_sub_cancel_left]; exact hq₂_mem), mul_comm]
    rw [finsum_congr hterm2, finsum_eq_sum_of_fintype, ← Finset.mul_sum, ← finsum_eq_sum_of_fintype,
      finsum_fracQuot_congr rfl (congrArg (I₂ * FractionalIdeal.mk0 F ·) h𝔟𝔤) (fun y ↦ evalSignedChar χ₂⁻¹ (a₀ + (-y)) I₂⁻¹),
      finsum_fracQuot_neg_eq (fracQuot_dvd_le I₂ h𝔟_dvd) (fun y ↦ evalSignedChar χ₂⁻¹ (a₀ + y) I₂⁻¹)
        (fun x y hx hy ↦ by rw [← add_assoc]; exact evalSignedChar_add_mem χ₂⁻¹ (Submodule.add_mem _ ha₀ (fracQuot_mul_le' I₂ 𝔟 hx)) hy),
      finsum_evalSignedChar_coset_eq_zero h𝔟_dvd χ₂⁻¹ hndvd I₂ ha₀, mul_zero]

/-- Inner `q₂` Gauss-sum evaluation for `t ∈ J₂^∨ \ {0}` with `χ₂` finitely primitive of
conductor `𝔫₂`. -/
theorem heckeEisNonconst_q2_gauss_eval (P : PolarizationData F)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hprim : IsFinitePrimitive χ₂) (cl : NarrowClassGroup F)
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {t : F} (ht0 : t ≠ 0)
    (ht : t ∈ FractionalIdeal.dual ℤ ℚ
      ((periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F)) :
    let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
    let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
    rayCharGaussSum χ₂ *
      ∑ᶠ q₂ : fracQuot I₂ J₂,
        evalSignedChar χ₂⁻¹ (-fracQuotRep q₂)
            (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((Algebra.trace ℚ F (t * fracQuotRep q₂) : ℚ) : ℂ)) =
      open Classical in
      if t ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then
        (Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) *
          evalSignedChar χ₂ t (P.t cl * 𝔯⁻¹)⁻¹
      else 0 := by
  classical
  intro I₂ J₂
  let M : (FractionalIdeal (𝓞 F)⁰ F)ˣ := periodIdeal P cl * 𝔯
  have hI₂_inv : FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹ = I₂⁻¹ := by dsimp only [I₂]; rw [mul_inv, mul_inv, inv_inv]; ac_rfl
  have hM_eq : I₂ * FractionalIdeal.mk0 F 𝔫₂ = M := by
    dsimp only [I₂, M]; calc _ = periodIdeal P cl * 𝔯 * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel, mul_one]
  have hJ₂_eq : J₂ = I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁) := by rw [map_mul, ← mul_assoc, hM_eq]; dsimp only [J₂, M]; ac_rfl
  have hdual_M : FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F) = ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [M]; rw [dual_mul_eq, dual_periodIdeal, Units.val_mul, Units.val_inv_eq_inv_val]
  have ht_M1 : t ∈ FractionalIdeal.dual ℤ ℚ ((M * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [show M * FractionalIdeal.mk0 F 𝔫₁ = J₂ by dsimp only [M, J₂]; ac_rfl]
  let f : F → ℂ := fun y ↦ evalSignedChar χ₂⁻¹ (-y) I₂⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * y) : ℚ) : ℂ))
  have hf_inv : ∀ x y : F, x ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) → y ∈ (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁) : FractionalIdeal (𝓞 F)⁰ F) → f (x + y) = f x := fun x y hx hy ↦ by
    have hyM : y ∈ (M * FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← Units.val_mul, ← hJ₂_eq, show J₂ = M * FractionalIdeal.mk0 F 𝔫₁ by dsimp only [M, J₂]; ac_rfl] at hy; exact hy
    have hy2 : -y ∈ (I₂ * FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← Units.val_mul, hM_eq]; exact Submodule.neg_mem _ (fracQuot_mul_le' M 𝔫₁ hyM)
    dsimp only [f]; rw [show -(x + y) = -x + (-y) by ring, evalSignedChar_add_mem χ₂⁻¹ (Submodule.neg_mem _ hx) hy2,
      exp_trace_eq_of_sub_mem (Units.ne_zero (M * FractionalIdeal.mk0 F 𝔫₁)) ht_M1 (by rw [add_sub_cancel_left]; exact hyM)]
  have hinner : ∀ q₁ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂),
      (∑ᶠ q₂ : fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁)), f (fracQuotRep q₁ + fracQuotRep q₂)) =
      (if t ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then (Ideal.absNorm 𝔫₁.1 : ℂ) else 0) * f (fracQuotRep q₁) := fun q₁ ↦ by
    have hq1_mem : fracQuotRep q₁ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q₁).2
    have hterm : ∀ q₂ : fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁)), f (fracQuotRep q₁ + fracQuotRep q₂) =
        f (fracQuotRep q₁) * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * fracQuotRep q₂) : ℚ) : ℂ)) := fun q₂ ↦ by
      have hq2_mem : fracQuotRep q₂ ∈ (I₂ * FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q₂).2
      dsimp only [f]; rw [show -(fracQuotRep q₁ + fracQuotRep q₂) = -fracQuotRep q₁ + (-fracQuotRep q₂) by ring,
        evalSignedChar_add_mem χ₂⁻¹ (Submodule.neg_mem _ hq1_mem) (Submodule.neg_mem _ hq2_mem), mul_add, map_add, Rat.cast_add, mul_add, Complex.exp_add]; ring
    have hfinI : Finite (fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁))) := by
      rw [hM_eq, ← hJ₂_eq, show J₂ = M * FractionalIdeal.mk0 F 𝔫₁ by dsimp only [M, J₂]; ac_rfl]; exact finite_fracQuot (fracQuot_mul_le' M 𝔫₁)
    let : Fintype (fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁))) := Fintype.ofFinite _
    rw [finsum_congr hterm, finsum_eq_sum_of_fintype, ← Finset.mul_sum, ← finsum_eq_sum_of_fintype,
      finsum_fracQuot_congr hM_eq (show I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁) = M * FractionalIdeal.mk0 F 𝔫₁ by rw [map_mul, ← mul_assoc, hM_eq])
        (fun y ↦ Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t * y) : ℚ) : ℂ))),
      finsum_exp_trace_inner M 𝔫₁ ht_M1, hdual_M, mul_comm]
  have hfin_outer : Finite (fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂)) := finite_fracQuot (fracQuot_mul_le' I₂ 𝔫₂)
  let : Fintype (fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂)) := Fintype.ofFinite _
  simp_rw [hI₂_inv]; change rayCharGaussSum χ₂ * (∑ᶠ q₂ : fracQuot I₂ J₂, f (fracQuotRep q₂)) = _
  rw [finsum_fracQuot_congr rfl hJ₂_eq f, finsum_fracQuot_mul_eq_double I₂ 𝔫₂ 𝔫₁ f hf_inv, finsum_congr hinner]
  by_cases htM : t ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
  · rw [ite_eq_left htM, ite_eq_left htM]
    have hpull : (∑ᶠ q₁ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂), (Ideal.absNorm 𝔫₁.1 : ℂ) * f (fracQuotRep q₁)) =
        (Ideal.absNorm 𝔫₁.1 : ℂ) * ∑ᶠ q₁ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂), f (fracQuotRep q₁) := by
      simp_rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum]
    rw [hpull, show rayCharGaussSum χ₂ * ((Ideal.absNorm 𝔫₁.1 : ℂ) * ∑ᶠ q₁ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂), f (fracQuotRep q₁)) =
      (Ideal.absNorm 𝔫₁.1 : ℂ) * (rayCharGaussSum χ₂ * ∑ᶠ q₁ : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂), f (fracQuotRep q₁)) by ring,
      outer_q1_gauss_eval P χ₂ hprim cl 𝔯 ht0 htM, mul_assoc]
  · rw [ite_eq_right htM, ite_eq_right htM]; simp only [zero_mul, finsum_zero, mul_zero]

end Lib.HilbertModularForms
