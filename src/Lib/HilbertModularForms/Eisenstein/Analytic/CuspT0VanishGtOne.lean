module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashLattice
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharSums
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Lib.Speed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RealParity

/-!
# Vanishing of `cuspSlashedT0` at `s = 0` for `k ≥ 2` (`DK21` L894–899)
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma differentiableOn_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℂ → ℂ} {t : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) t) : DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) t := by
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s has ih => simp_rw [Finset.prod_insert has]; exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℂ → ℂ} {t : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) t) : DifferentiableOn ℂ (fun z ↦ ∑ i ∈ s, f i z) t := by
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s has ih => simp_rw [Finset.sum_insert has]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℂ → ℂ} {x : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun z ↦ ∏ i ∈ s, f i z) x := by
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s has ih => simp_rw [Finset.prod_insert has]; exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℂ → ℂ} {x : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) x := by
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s has ih => simp_rw [Finset.sum_insert has]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_xiZeroCont_gt_one {k : ℤ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s ↦ xiZeroCont k s y) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  have hy2 : ((2 * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hfun : (fun s ↦ xiZeroCont k s y) = fun s ↦ (-Complex.I) ^ k * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
      Complex.Gamma ((k : ℂ) + 2 * s - 1) * (Complex.Gamma ((k : ℂ) + s))⁻¹ * (Complex.Gamma s)⁻¹ := by
    ext s; simp only [xiZeroCont, show k ≠ 1 by omega, ↓reduceIte, div_eq_mul_inv, mul_inv]; ring
  rw [hfun]; intro s hs; have hsre : -(1 / 4 : ℝ) < s.re := hs
  have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s)) s :=
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hy2)
  have hgam1 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma ((k : ℂ) + 2 * s - 1)) s :=
    (Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congr_arg Complex.re h; simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m, show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]).comp s (((differentiableAt_const _).add (differentiableAt_id.const_mul 2)).sub_const 1)
  exact ((((hpow.const_mul _).mul hgam1).mul (Complex.differentiable_one_div_Gamma.differentiableAt.comp s ((differentiableAt_const _).add differentiableAt_id))).mul
    Complex.differentiable_one_div_Gamma.differentiableAt).differentiableWithinAt

private def xiZeroDivS (y : ℝ) (s : ℂ) : ℂ :=
  (-Complex.I) ^ (2 : ℤ) * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (2 : ℂ) - 2 * s) *
    Complex.Gamma ((2 : ℂ) + 2 * s - 1) * (Complex.Gamma ((2 : ℂ) + s))⁻¹ * (Complex.Gamma (s + 1))⁻¹

private lemma differentiableAt_xiZeroDivS {y : ℝ} (hy : 0 < y) : DifferentiableAt ℂ (xiZeroDivS y) 0 := by
  have hy2 : ((2 * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * y : ℝ) : ℂ) ^ (1 - (2 : ℂ) - 2 * s)) 0 :=
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hy2)
  have hgam1 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma ((2 : ℂ) + 2 * s - 1)) 0 :=
    (Complex.differentiableAt_Gamma _ fun m h ↦ by have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]).comp 0
      (((differentiableAt_const _).add (differentiableAt_id.const_mul 2)).sub_const 1)
  exact (((hpow.const_mul _).mul hgam1).mul (Complex.differentiable_one_div_Gamma.differentiableAt.comp 0 ((differentiableAt_const _).add differentiableAt_id))).mul
    (Complex.differentiable_one_div_Gamma.differentiableAt.comp 0 (differentiableAt_id.add_const 1))

private lemma xiZeroCont_two_eq (y : ℝ) (s : ℂ) : xiZeroCont 2 s y = s * xiZeroDivS y s := by
  by_cases hs : s = 0
  · subst hs; simp [xiZeroCont, Complex.Gamma_zero]
  · simp only [xiZeroCont, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, xiZeroDivS, Int.cast_ofNat]; rw [Complex.Gamma_add_one s hs]; field_simp [hs]

private lemma card_infinitePlace_eq_finrank : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  classical
  have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have h2 : NumberField.InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun w ↦ (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)⟩
  have h3 : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) := Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
  omega

omit [NumberField F] [IsTotallyReal F] in
private lemma mem_unit_mul_of_le_one {A B C D : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h : A * B = C * D) (hD : (D : FractionalIdeal (𝓞 F)⁰ F) ≤ 1) {x y : F}
    (hx : x ∈ (A : FractionalIdeal (𝓞 F)⁰ F)) (hy : y ∈ (B : FractionalIdeal (𝓞 F)⁰ F)) : x * y ∈ (C : FractionalIdeal (𝓞 F)⁰ F) := by
  have hmem : x * y ∈ ((C * D : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [← h, Units.val_mul]; exact FractionalIdeal.mul_mem_mul hx hy
  rw [Units.val_mul] at hmem; exact (mul_le_of_le_one_right (FractionalIdeal.zero_le _) hD) hmem

omit [IsTotallyReal F] in
private lemma fracQuot_mul_le_self (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔞 : (Ideal (𝓞 F))⁰) :
    ((I * FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, FractionalIdeal.coe_mk0]; exact mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one

private lemma finsum_evalSignedChar_prod_eq_zero {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (hndvd : (finiteConductor0 χ).1 ≠ 1) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (∑ᶠ p : fracQuot I (I * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)), evalSignedChar χ (fracQuotRep p) I⁻¹) = 0 := by
  have hnot : ¬ (finiteConductor0 χ).1 ∣ (1 : (Ideal (𝓞 F))⁰).1 := fun hd ↦ hndvd ((top_le_iff.mp (Ideal.le_of_dvd (by simpa using hd))).trans Ideal.one_eq_top.symm)
  have hmul : I * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = (I * FractionalIdeal.mk0 F 𝔫₁) * FractionalIdeal.mk0 F 𝔫₂ := by
    rw [show FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ from Units.ext (by simp [FractionalIdeal.coe_mk0]), mul_assoc]
  have hle2 : ((I * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((I * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := hmul ▸ fracQuot_mul_le_self _ 𝔫₂
  rw [finsum_fracQuot_mul_eq_double I 𝔫₁ 𝔫₂ (fun x ↦ evalSignedChar χ x I⁻¹) (fun x y hx hy ↦ evalSignedChar_add_mem χ hx (hle2 hy))]
  have := finite_fracQuot (fracQuot_mul_le_self I 𝔫₁); have := finite_fracQuot hle2
  let _ := Fintype.ofFinite (fracQuot I (I * FractionalIdeal.mk0 F 𝔫₁)); let _ := Fintype.ofFinite (fracQuot (I * FractionalIdeal.mk0 F 𝔫₁) (I * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)))
  simp_rw [finsum_eq_sum_of_fintype]
  have hcon : ∀ (p₁ : fracQuot I (I * FractionalIdeal.mk0 F 𝔫₁))
      (p₂ : fracQuot (I * FractionalIdeal.mk0 F 𝔫₁) (I * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))),
      evalSignedChar χ (fracQuotRep p₁ + fracQuotRep p₂) I⁻¹ = evalSignedChar χ (fracQuotRep p₁) I⁻¹ :=
    fun p₁ p₂ ↦ evalSignedChar_add_mem χ (Quotient.out p₁).2 (Quotient.out p₂).2
  simp_rw [hcon, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hcos := finsum_evalSignedChar_coset_eq_zero (h𝔟 := by simp) χ hnot I (a₀ := 0) (FractionalIdeal.zero_mem _)
  have hmk1 : I * FractionalIdeal.mk0 F 1 = I := by rw [show FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 from Units.ext (by simp), mul_one]
  simp_rw [zero_add] at hcos
  have hzero : (∑ p₁ : fracQuot I (I * FractionalIdeal.mk0 F 𝔫₁), evalSignedChar χ (fracQuotRep p₁) I⁻¹) = 0 := by
    have aux : ∀ {K} (hK : K = I), (∑ᶠ q : fracQuot K (I * FractionalIdeal.mk0 F 𝔫₁), evalSignedChar χ (fracQuotRep q) I⁻¹) =
        ∑ p₁ : fracQuot I (I * FractionalIdeal.mk0 F 𝔫₁), evalSignedChar χ (fracQuotRep p₁) I⁻¹ := fun hK ↦ by subst hK; exact finsum_eq_sum_of_fintype _
    rw [← aux hmk1]; exact hcos
  rw [hzero, mul_zero]

private lemma cusp_double_sum_eq_zero_of_finrank_one (P : PolarizationData F) (hg1 : Module.finrank ℚ F = 1)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsgn : HasCompatibleSign 2 χ₁ χ₂) (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ (2 : ℤ) = 2 ∧ RayClassCharacter.conductor χ₁ = Modulus.one F ∧ RayClassCharacter.conductor χ₂ = Modulus.one F))
    (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈ (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    (hδ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈ (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (∑ᶠ q₁ : fracQuot (𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') * (FractionalIdeal.mk0 F 𝔫₂)⁻¹)
        (𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') * FractionalIdeal.mk0 F 𝔫₁),
      ∑ᶠ q₂ : fracQuot (𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹)
          (𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)),
        evalSignedChar χ₁ (fracQuotRep q₁ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 - fracQuotRep q₂ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0) 𝔯⁻¹ *
          evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 - fracQuotRep q₂ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0)
            (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹)) = 0 := by
  classical
  let 𝔤 := cuspG P 𝔫₂ 𝒜'; let 𝔫 := FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  let B := cuspB P 𝒜'; let G := FractionalIdeal.mk0 F 𝔤; let N₂ := FractionalIdeal.mk0 F 𝔫₂; let Per := periodIdeal P 𝒜'.cl
  let M₁' := 𝔯 * B * G * N₂⁻¹; let L₁' := 𝔯 * B * G * FractionalIdeal.mk0 F 𝔫₁
  let M₂' := 𝔯 * Per * B⁻¹ * G⁻¹; let L₂' := M₂' * 𝔫; let I₂ := 𝔯 * Per * N₂⁻¹; let J₂ := I₂ * 𝔫; let K₁ := 𝔯 * 𝔫
  let α : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0; let β : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
  let γ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0; let δ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet' : α * δ - β * γ = 1 := by have h := congrArg Units.val hdet; rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h
  have hN₂G_le1 : ((N₂ * G⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    have hN₂_G : (N₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (G : FractionalIdeal (𝓞 F)⁰ F) := by rw [FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_le_coeIdeal]; exact le_sup_left
    rw [Units.val_mul]; exact (mul_le_mul_of_nonneg_right hN₂_G (FractionalIdeal.zero_le _)).trans_eq (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hα : α ∈ (B : FractionalIdeal (𝓞 F)⁰ F) := (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.a ≤ (B : FractionalIdeal (𝓞 F)⁰ F)) (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ 𝒜'.a)
  have hγ : γ ∈ ((G * B * Per⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    have hC : (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) ≤ (G : FractionalIdeal (𝓞 F)⁰ F) := by rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_le_coeIdeal]; exact le_sup_right
    have h1 := mul_le_mul_of_nonneg_right hC (FractionalIdeal.zero_le ((B * Per⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    rw [cuspC_coe_eq] at h1
    refine FractionalIdeal.spanSingleton_le_iff_mem.mp (le_trans (le_of_eq ?_) (h1.trans_eq (by simp only [Units.val_mul, Units.val_inv_eq_inv_val]; ring)))
    have hPB : ((Per : FractionalIdeal (𝓞 F)⁰ F) * (Per⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) * (((B⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) * B) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c = _
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c = FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (((Per : FractionalIdeal (𝓞 F)⁰ F) * (Per⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) *
            (((B⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) * B)) := by rw [hPB, mul_one]
      _ = _ := by dsimp only [Per, B]; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; ring
  have hmk_mul : 𝔫 = FractionalIdeal.mk0 F 𝔫₁ * N₂ := Units.ext (by simp [𝔫, N₂, FractionalIdeal.coe_mk0])
  have hL₁_eq : L₁' = M₁' * 𝔫 := by
    rw [hmk_mul, show M₁' * (FractionalIdeal.mk0 F 𝔫₁ * N₂) = L₁' * (N₂⁻¹ * N₂) by dsimp [M₁', L₁']; ac_rfl, inv_mul_cancel, mul_one]
  have := finite_fracQuot (hL₁_eq ▸ fracQuot_mul_le_self M₁' (𝔫₁ * 𝔫₂)); have := finite_fracQuot (fracQuot_mul_le_self M₂' (𝔫₁ * 𝔫₂))
  have := finite_fracQuot (fracQuot_mul_le_self 𝔯 (𝔫₁ * 𝔫₂)); have := finite_fracQuot (fracQuot_mul_le_self I₂ (𝔫₁ * 𝔫₂))
  let _ := Fintype.ofFinite (fracQuot M₁' L₁'); let _ := Fintype.ofFinite (fracQuot M₂' L₂'); let _ := Fintype.ofFinite (fracQuot 𝔯 K₁); let _ := Fintype.ofFinite (fracQuot I₂ J₂)
  let Dδ := N₂ * B⁻¹ * G⁻¹; let Dβ := Per * B⁻¹ * G⁻¹; let Dγ := G * B * Per⁻¹
  have eM₁δ : M₁' * Dδ = 𝔯 * 1 := by rw [show M₁' * Dδ = 𝔯 * (B * B⁻¹) * (G * G⁻¹) * (N₂⁻¹ * N₂) by dsimp [M₁', Dδ]; ac_rfl]; simp
  have eM₂γ : M₂' * Dγ = 𝔯 * 1 := by rw [show M₂' * Dγ = 𝔯 * (Per * Per⁻¹) * (B⁻¹ * B) * (G⁻¹ * G) by dsimp [M₂', Dγ]; ac_rfl]; simp
  have eM₁β : M₁' * Dβ = I₂ * 1 := by rw [show M₁' * Dβ = I₂ * (B * B⁻¹) * (G * G⁻¹) by dsimp [M₁', Dβ, I₂]; ac_rfl]; simp
  have eM₂α : M₂' * B = I₂ * (N₂ * G⁻¹) := by
    rw [show M₂' * B = 𝔯 * Per * G⁻¹ * (B⁻¹ * B) by dsimp [M₂']; ac_rfl, show I₂ * (N₂ * G⁻¹) = 𝔯 * Per * G⁻¹ * (N₂⁻¹ * N₂) by dsimp [I₂]; ac_rfl, inv_mul_cancel, inv_mul_cancel]
  have eB𝔯 : B * 𝔯 = M₁' * (N₂ * G⁻¹) := by rw [show M₁' * (N₂ * G⁻¹) = B * 𝔯 * (G * G⁻¹) * (N₂⁻¹ * N₂) by dsimp [M₁']; ac_rfl]; simp
  have eγI₂ : Dγ * I₂ = M₁' * 1 := by rw [show Dγ * I₂ = M₁' * (Per⁻¹ * Per) by dsimp [Dγ, I₂, M₁']; ac_rfl]; simp
  have eβ𝔯 : Dβ * 𝔯 = M₂' * 1 := by dsimp [Dβ, M₂']; rw [mul_one]; ac_rfl
  have eδI₂ : Dδ * I₂ = M₂' * 1 := by rw [show Dδ * I₂ = M₂' * (N₂ * N₂⁻¹) by dsimp [Dδ, I₂, M₂']; ac_rfl]; simp
  have shift : ∀ {A A' C D : (FractionalIdeal (𝓞 F)⁰ F)ˣ}, A * A' = C * D → (A * 𝔫) * A' = (C * 𝔫) * D := fun h ↦ by rw [mul_right_comm _ 𝔫, h, mul_right_comm _ _ 𝔫]
  have shiftR : ∀ {A A' C D : (FractionalIdeal (𝓞 F)⁰ F)ˣ}, A * A' = C * D → A * (A' * 𝔫) = (C * 𝔫) * D := fun h ↦ by rw [← mul_assoc, h, mul_right_comm _ _ 𝔫]
  have hx_mem : ∀ {u₀ v₀}, u₀ ∈ (M₁' : FractionalIdeal (𝓞 F)⁰ F) → v₀ ∈ (M₂' : FractionalIdeal (𝓞 F)⁰ F) → u₀ * δ - v₀ * γ ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) :=
    fun hu hv ↦ Submodule.sub_mem _ (mem_unit_mul_of_le_one eM₁δ le_rfl hu hδ) (mem_unit_mul_of_le_one eM₂γ le_rfl hv hγ)
  have hy_mem : ∀ {u₀ v₀}, u₀ ∈ (M₁' : FractionalIdeal (𝓞 F)⁰ F) → v₀ ∈ (M₂' : FractionalIdeal (𝓞 F)⁰ F) → u₀ * β - v₀ * α ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun hu hv ↦ Submodule.sub_mem _ (mem_unit_mul_of_le_one eM₁β le_rfl hu hβ) (mem_unit_mul_of_le_one eM₂α hN₂G_le1 hv hα)
  have hu_mem : ∀ {x y}, x ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) → y ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) → α * x - γ * y ∈ (M₁' : FractionalIdeal (𝓞 F)⁰ F) :=
    fun hx hy ↦ Submodule.sub_mem _ (mem_unit_mul_of_le_one eB𝔯 hN₂G_le1 hα hx) (mem_unit_mul_of_le_one eγI₂ le_rfl hγ hy)
  have hv_mem : ∀ {x y}, x ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) → y ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) → β * x - δ * y ∈ (M₂' : FractionalIdeal (𝓞 F)⁰ F) :=
    fun hx hy ↦ Submodule.sub_mem _ (mem_unit_mul_of_le_one eβ𝔯 le_rfl hβ hx) (mem_unit_mul_of_le_one eδI₂ le_rfl hδ hy)
  let φ : fracQuot M₁' L₁' × fracQuot M₂' L₂' → fracQuot 𝔯 K₁ × fracQuot I₂ J₂ := fun q ↦
    (Submodule.Quotient.mk ⟨_, hx_mem (Quotient.out q.1).2 (Quotient.out q.2).2⟩, Submodule.Quotient.mk ⟨_, hy_mem (Quotient.out q.1).2 (Quotient.out q.2).2⟩)
  let ψ : fracQuot 𝔯 K₁ × fracQuot I₂ J₂ → fracQuot M₁' L₁' × fracQuot M₂' L₂' := fun p ↦
    (Submodule.Quotient.mk ⟨_, hu_mem (Quotient.out p.1).2 (Quotient.out p.2).2⟩, Submodule.Quotient.mk ⟨_, hv_mem (Quotient.out p.1).2 (Quotient.out p.2).2⟩)
  have hrep : ∀ {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (x : F) (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)),
      fracQuotRep (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) - x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := fun {I J} x hx ↦ by
    have h : Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J)) = (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) := Quotient.out_eq _
    rw [Submodule.Quotient.eq] at h; exact h
  have qeq : ∀ {A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (x : F) (hx : x ∈ (A : FractionalIdeal (𝓞 F)⁰ F)) (q : fracQuot A B),
      x - fracQuotRep q ∈ (B : FractionalIdeal (𝓞 F)⁰ F) → Submodule.Quotient.mk ⟨x, hx⟩ = q := fun {A B} x hx q h ↦ by
    have hq : (Submodule.Quotient.mk (Quotient.out q) : fracQuot A B) = q := Quotient.out_eq q
    rw [← hq, Submodule.Quotient.eq]; exact h
  have inv_id1 : ∀ a b c d x y u v : F, a * d - b * c = 1 → (a * x - c * y) - u = a * (x - (u * d - v * c)) - c * (y - (u * b - v * a)) := fun a b c d x y u v h ↦ by linear_combination u * h
  have inv_id2 : ∀ a b c d x y u v : F, a * d - b * c = 1 → (b * x - d * y) - v = b * (x - (u * d - v * c)) - d * (y - (u * b - v * a)) := fun a b c d x y u v h ↦ by linear_combination v * h
  have fwd_id1 : ∀ a b c d u v x y : F, a * d - b * c = 1 → (u * d - v * c) - x = (u - (a * x - c * y)) * d - (v - (b * x - d * y)) * c := fun a b c d u v x y h ↦ by linear_combination x * h
  have fwd_id2 : ∀ a b c d u v x y : F, a * d - b * c = 1 → (u * b - v * a) - y = (u - (a * x - c * y)) * b - (v - (b * x - d * y)) * a := fun a b c d u v x y h ↦ by linear_combination y * h
  have hφ1 : ∀ q : fracQuot M₁' L₁' × fracQuot M₂' L₂', fracQuotRep (φ q).1 - (fracQuotRep q.1 * δ - fracQuotRep q.2 * γ) ∈ (K₁ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun q ↦ hrep _ (hx_mem (Quotient.out q.1).2 (Quotient.out q.2).2)
  have hφ2 : ∀ q : fracQuot M₁' L₁' × fracQuot M₂' L₂', fracQuotRep (φ q).2 - (fracQuotRep q.1 * β - fracQuotRep q.2 * α) ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun q ↦ hrep _ (hy_mem (Quotient.out q.1).2 (Quotient.out q.2).2)
  have hψ1 : ∀ p : fracQuot 𝔯 K₁ × fracQuot I₂ J₂, fracQuotRep (ψ p).1 - (α * fracQuotRep p.1 - γ * fracQuotRep p.2) ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F) :=
    fun p ↦ hrep _ (hu_mem (Quotient.out p.1).2 (Quotient.out p.2).2)
  have hψ2 : ∀ p : fracQuot 𝔯 K₁ × fracQuot I₂ J₂, fracQuotRep (ψ p).2 - (β * fracQuotRep p.1 - δ * fracQuotRep p.2) ∈ (L₂' : FractionalIdeal (𝓞 F)⁰ F) :=
    fun p ↦ hrep _ (hv_mem (Quotient.out p.1).2 (Quotient.out p.2).2)
  have hφ_bij : Function.Bijective φ := Function.bijective_iff_has_inverse.mpr ⟨ψ,
    fun ⟨q₁, q₂⟩ ↦ Prod.ext
      (qeq _ _ q₁ <| by
        rw [inv_id1 α β γ δ _ _ _ (fracQuotRep q₂) hdet']
        have hmem := Submodule.sub_mem _ (mem_unit_mul_of_le_one (shiftR eB𝔯) hN₂G_le1 hα (hφ1 (q₁, q₂))) (mem_unit_mul_of_le_one (shiftR eγI₂) le_rfl hγ (hφ2 (q₁, q₂)))
        rwa [← hL₁_eq] at hmem)
      (qeq _ _ q₂ <| by
        rw [inv_id2 α β γ δ _ _ (fracQuotRep q₁) _ hdet']
        exact Submodule.sub_mem _ (mem_unit_mul_of_le_one (shiftR eβ𝔯) le_rfl hβ (hφ1 (q₁, q₂))) (mem_unit_mul_of_le_one (shiftR eδI₂) le_rfl hδ (hφ2 (q₁, q₂)))),
    fun ⟨p₁, p₂⟩ ↦ Prod.ext
      (qeq _ _ p₁ <| by
        rw [fwd_id1 α β γ δ _ _ _ (fracQuotRep p₂) hdet']
        exact Submodule.sub_mem _ (mem_unit_mul_of_le_one (shift eM₁δ) le_rfl (hL₁_eq ▸ hψ1 (p₁, p₂)) hδ) (mem_unit_mul_of_le_one (shift eM₂γ) le_rfl (hψ2 (p₁, p₂)) hγ))
      (qeq _ _ p₂ <| by
        rw [fwd_id2 α β γ δ _ _ (fracQuotRep p₁) _ hdet']
        exact Submodule.sub_mem _ (mem_unit_mul_of_le_one (shift eM₁β) le_rfl (hL₁_eq ▸ hψ1 (p₁, p₂)) hβ) (mem_unit_mul_of_le_one (shift eM₂α) hN₂G_le1 (hψ2 (p₁, p₂)) hα))⟩
  have hI₂_inv : N₂ * Per⁻¹ * 𝔯⁻¹ = I₂⁻¹ := by simp only [I₂, mul_inv, inv_inv]; ac_rfl
  have hval : ∀ q : fracQuot M₁' L₁' × fracQuot M₂' L₂',
      evalSignedChar χ₁ (fracQuotRep q.1 * δ - fracQuotRep q.2 * γ) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (fracQuotRep q.1 * β - fracQuotRep q.2 * α) (N₂ * Per⁻¹ * 𝔯⁻¹) =
      evalSignedChar χ₁ (fracQuotRep (φ q).1) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (fracQuotRep (φ q).2) I₂⁻¹ := fun q ↦ by
    have hx_diff : (fracQuotRep q.1 * δ - fracQuotRep q.2 * γ) - fracQuotRep (φ q).1 ∈ (𝔯 * FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← neg_sub, ← Units.val_mul]; exact Submodule.neg_mem _ ((show (K₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ ((𝔯 * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) by
        rw [show K₁ = (𝔯 * FractionalIdeal.mk0 F 𝔫₁) * N₂ by simp only [K₁, hmk_mul]; ac_rfl]; exact fracQuot_mul_le_self _ 𝔫₂) (hφ1 q))
    have hy_diff : (fracQuotRep q.1 * β - fracQuotRep q.2 * α) - fracQuotRep (φ q).2 ∈ (I₂ * N₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← neg_sub, ← Units.val_mul]; exact Submodule.neg_mem _ ((show (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ ((I₂ * N₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) by
        rw [show J₂ = (I₂ * N₂) * FractionalIdeal.mk0 F 𝔫₁ by simp only [J₂, hmk_mul]; ac_rfl]; exact fracQuot_mul_le_self _ 𝔫₁) (hφ2 q))
    rw [hI₂_inv, show fracQuotRep q.1 * δ - fracQuotRep q.2 * γ = fracQuotRep (φ q).1 + ((fracQuotRep q.1 * δ - fracQuotRep q.2 * γ) - fracQuotRep (φ q).1) by ring,
      evalSignedChar_add_mem χ₁ (a := fracQuotRep (φ q).1) (Quotient.out (φ q).1).2 hx_diff,
      show fracQuotRep q.1 * β - fracQuotRep q.2 * α = fracQuotRep (φ q).2 + ((fracQuotRep q.1 * β - fracQuotRep q.2 * α) - fracQuotRep (φ q).2) by ring,
      evalSignedChar_add_mem χ₂⁻¹ (a := fracQuotRep (φ q).2) (Quotient.out (φ q).2).2 hy_diff]
  have hfac_eq : (∑ᶠ q₁ : fracQuot M₁' L₁', ∑ᶠ q₂ : fracQuot M₂' L₂',
      evalSignedChar χ₁ (fracQuotRep q₁ * δ - fracQuotRep q₂ * γ) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β - fracQuotRep q₂ * α) (N₂ * Per⁻¹ * 𝔯⁻¹)) =
      (∑ᶠ p₁ : fracQuot 𝔯 K₁, evalSignedChar χ₁ (fracQuotRep p₁) 𝔯⁻¹) * (∑ᶠ p₂ : fracQuot I₂ J₂, evalSignedChar χ₂⁻¹ (fracQuotRep p₂) I₂⁻¹) := by
    simp_rw [finsum_eq_sum_of_fintype]
    rw [← Fintype.sum_prod_type', Fintype.sum_bijective φ hφ_bij
      (fun q ↦ evalSignedChar χ₁ (fracQuotRep q.1 * δ - fracQuotRep q.2 * γ) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (fracQuotRep q.1 * β - fracQuotRep q.2 * α) (N₂ * Per⁻¹ * 𝔯⁻¹))
      (fun p ↦ evalSignedChar χ₁ (fracQuotRep p.1) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (fracQuotRep p.2) I₂⁻¹) hval, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac_eq]
  by_cases h𝔫₂ : 𝔫₂ = 1
  · by_cases hfc₁ : finiteConductor0 χ₁ = 1
    · exfalso
      have hcard : Fintype.card {w : InfinitePlace F // w.IsReal} = 1 := by rw [Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal), card_infinitePlace_eq_finrank, hg1]
      obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {w : InfinitePlace F // w.IsReal})
      let _ : Unique {w : InfinitePlace F // w.IsReal} := ⟨⟨w₀⟩, fun w ↦ Fintype.card_le_one_iff.mp hcard.le w w₀⟩
      have hprod := charSign_prod_neg_one_eq_one h𝔫₂ χ₂; rw [Fintype.prod_unique] at hprod
      have hsign2 : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ₂ w = 0 := fun w ↦ by
        have hlt := ZMod.val_lt (charSign χ₂ default)
        have hval0 : (charSign χ₂ default).val = 0 := by interval_cases hv : (charSign χ₂ default).val <;> [rfl; (simp at hprod; norm_num at hprod)]
        rw [Subsingleton.elim w default, ← ZMod.natCast_zmod_val (charSign χ₂ default), hval0, Nat.cast_zero]
      have hsign1 : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ₁ w = 0 := fun w ↦ by have h := hsgn w; rw [hsign2 w, add_zero] at h; exact h.trans (by decide : ((2 : ℤ) : ZMod 2) = 0)
      have mk_cond : ∀ {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ), (finiteConductor0 χ).1 = ⊤ → (∀ w, charSign χ w = 0) → RayClassCharacter.conductor χ = Modulus.one F := by
        intro 𝔫 χ hfin hs; ext : 1
        · rw [Modulus.one_finitePart]; exact hfin
        · rw [Modulus.one_infinitePart, Finset.eq_empty_iff_forall_notMem]; intro w hw
          rw [← HeckeCharacter.conductor_ofRayClassCharacter (χ : RayClassCharacter (narrowRayModulus 𝔫)) (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ)] at hw
          exact (HeckeCharacter.realParity_infinityType_eq_zero_iff (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ) w).mp (hs w) hw
      exact hnotex ⟨hg1, rfl, mk_cond χ₁ ((congrArg Subtype.val hfc₁).trans Ideal.one_eq_top) hsign1, mk_cond χ₂ (by rw [show (finiteConductor0 χ₂).1 = 𝔫₂.1 from hprim, h𝔫₂]; exact Ideal.one_eq_top) hsign2⟩
    · rw [finsum_evalSignedChar_prod_eq_zero χ₁ (fun h ↦ hfc₁ (Subtype.ext h)) 𝔯, zero_mul]
  · have h2 : (finiteConductor0 χ₂⁻¹).1 ≠ 1 := by rw [finCond_inv, show finiteConductor0 χ₂ = 𝔫₂ from Subtype.ext hprim]; exact fun h ↦ h𝔫₂ (Subtype.ext h)
    rw [show J₂ = I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁) by simp only [J₂, 𝔫]; rw [mul_comm 𝔫₁ 𝔫₂], finsum_evalSignedChar_prod_eq_zero χ₂⁻¹ h2 I₂, mul_zero]

/-- Analytic continuation of `cuspSlashedT0` vanishing at `s = 0` for all `k ≥ 2` (excluding
`g = 1, k = 2, χ₁ = χ₂ = 1`). -/
theorem exists_cuspSlashedT0_continuation_gt_one (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsgn : HasCompatibleSign k χ₁ χ₂) (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧ RayClassCharacter.conductor χ₂ = Modulus.one F))
    (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    (hδ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ T0 : HilbertHalfSpace F → ℂ → ℂ,
      (∀ z, DifferentiableOn ℂ (T0 z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2})) ∧
      (∀ z, ContinuousAt (T0 z) 0) ∧
      (∀ z s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) → T0 z s = cuspSlashedT0 P k χ₁ χ₂ 𝒜' z s) ∧
      (∀ z, T0 z 0 = 0) := by
  classical
  let U := eisUnits (𝔫₁ * 𝔫₂) k; let 𝔤 := cuspG P 𝔫₂ 𝒜'
  let M₁' := fun c ↦ wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  let L₁' := fun c ↦ wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁
  let M₂' := fun c ↦ wideClassRep c * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹
  let L₂' := fun c ↦ M₂' c * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  have hL₁_eq : ∀ c, L₁' c = M₁' c * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) := fun c ↦ by
    have hmk : FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ := Units.ext (by simp [FractionalIdeal.coe_mk0])
    calc L₁' c = wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁ * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) := by rw [inv_mul_cancel, mul_one]
      _ = M₁' c * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) := by rw [hmk]; dsimp [M₁']; ac_rfl
  have := fun c ↦ finite_fracQuot (hL₁_eq c ▸ fracQuot_mul_le_self (M₁' c) (𝔫₁ * 𝔫₂)); have := fun c ↦ finite_fracQuot (fracQuot_mul_le_self (M₂' c) (𝔫₁ * 𝔫₂))
  let _ := Fintype.ofFinite (ClassGroup (𝓞 F)); let _ : ∀ c, Fintype (fracQuot (M₁' c) (L₁' c)) := fun c ↦ Fintype.ofFinite _; let _ : ∀ c, Fintype (fracQuot (M₂' c) (L₂' c)) := fun c ↦ Fintype.ofFinite _
  have hU_fin : U.FiniteIndex := eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k
  have hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1 := fun _ hε ↦ hε.2
  choose c_res _ hZW using fun c ↦ exists_orbitZetaSum_continuation_uniform (le_trans (by norm_num : (1 : ℤ) ≤ 2) hk) hU_fin hUk (L₁' c)
  have h_inv : ∀ c (q₁ : fracQuot (M₁' c) (L₁' c)) ε, ε ∈ U → (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₁ ∈ (L₁' c : FractionalIdeal (𝓞 F)⁰ F) :=
    fun c q₁ ε hε ↦ mem_unit_mul_of_le_one (show FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) * M₁' c = L₁' c * 1 by rw [hL₁_eq c, mul_comm, mul_one]) le_rfl
      (by rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]; exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩) (Quotient.out q₁).2
  choose Z W hZ_diff hW_diff hWZ hWp hZ_eq using fun c q₁ ↦ hZW c (fracQuotRep q₁) (h_inv c q₁)
  let charProd := fun c (q₁ : fracQuot (M₁' c) (L₁' c)) (q₂ : fracQuot (M₂' c) (L₂' c)) ↦
    evalSignedChar χ₁ (fracQuotRep q₁ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 - fracQuotRep q₂ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0) (wideClassRep c)⁻¹ *
    evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 - fracQuotRep q₂ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0)
      (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * (wideClassRep c)⁻¹) * (idealCovolume (L₂' c) : ℂ)⁻¹
  let pre := fun s : ℂ ↦ heckeEisConst P k 𝔫₁ 𝔫₂ 𝒜'.cl * ((((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) * rayCharGaussSum χ₂
  let nr := fun (c : ClassGroup (𝓞 F)) (s : ℂ) ↦ ((((FractionalIdeal.absNorm ((wideClassRep c : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s))
  let innerZ := fun (z : HilbertHalfSpace F) (s : ℂ) ↦ pre s * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) *
    ∑ c : ClassGroup (𝓞 F), nr c s * ∑ q₁, ∑ q₂, charProd c q₁ q₂ * Z c q₁ (s - 1 / 2)
  let T0 : HilbertHalfSpace F → ℂ → ℂ := fun z s ↦ if s = 0 then 0 else innerZ z s
  have ht_ne : (((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]; exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t 𝒜'.cl))
  have hr_ne : ∀ c : ClassGroup (𝓞 F), (((FractionalIdeal.absNorm ((wideClassRep c : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 :=
    fun c ↦ by rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]; exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (wideClassRep c : (FractionalIdeal (𝓞 F)⁰ F)ˣ))
  let S : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2}
  have hpre_diff : Differentiable ℂ pre := (((differentiable_id.neg.const_cpow (Or.inl ht_ne)).const_mul _).mul_const _)
  have hnr_diff : ∀ c, Differentiable ℂ (nr c) := fun c ↦ ((differentiable_const (k : ℂ)).add (differentiable_id.const_mul 2)).const_cpow (Or.inl (hr_ne c))
  have hinner_diff : ∀ z, DifferentiableOn ℂ (innerZ z) S := fun z ↦
    (hpre_diff.differentiableOn.mul (differentiableOn_prod_finset Finset.univ fun w _ ↦ (differentiableOn_xiZeroCont_gt_one hk (z w).im_pos).mono Set.sdiff_subset)).mul
      (differentiableOn_sum_finset Finset.univ fun c _ ↦ (hnr_diff c).differentiableOn.mul (differentiableOn_sum_finset Finset.univ fun q₁ _ ↦
        differentiableOn_sum_finset Finset.univ fun _ _ ↦ DifferentiableOn.const_mul ((hZ_diff c q₁).comp ((differentiable_id.sub_const (1 / 2 : ℂ)).differentiableOn (s := S))
          fun s (hs : s ∈ S) heq ↦ hs.2 (by simp only [Set.mem_singleton_iff, id_eq] at heq ⊢; linear_combination heq)) _))
  have h0_inner : k ≠ 2 → ∀ z, innerZ z 0 = 0 := fun hk2 z ↦ by
    obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos : 0 < Fintype.card (InfinitePlace F))
    have hxi : (∏ w : InfinitePlace F, xiZeroCont k 0 (z w).im) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [xiZeroCont, show k ≠ 1 by omega, Complex.Gamma_zero])
    simp [innerZ, hxi]
  refine ⟨T0, ?_, ?_, ?_, fun _ ↦ by simp [T0]⟩
  · intro z; by_cases hk2 : k = 2
    · subst hk2; exact (hinner_diff z).congr fun s hs ↦ by simp [T0, show s ≠ 0 by simpa [S] using hs.2]
    · exact (hinner_diff z).congr fun s _ ↦ by by_cases hs0 : s = 0 <;> simp [T0, hs0, h0_inner hk2 z]
  · intro z; by_cases hk2 : k = 2
    · subst hk2; let g : ℕ := Fintype.card (InfinitePlace F)
      have hg_pos : 0 < g := by dsimp [g]; rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos
      let innerW : ℂ → ℂ := fun s ↦ pre s * ((∏ w : InfinitePlace F, xiZeroDivS (z w).im s) * s ^ (g - 1)) * ∑ c : ClassGroup (𝓞 F), nr c s * ∑ q₁, ∑ q₂, charProd c q₁ q₂ * W c q₁ (s - 1 / 2)
      have hcont : ContinuousAt innerW 0 :=
        ((hpre_diff.continuous.continuousAt).mul ((continuousAt_prod_finset _ fun w _ ↦ (differentiableAt_xiZeroDivS (z w).im_pos).continuousAt).mul (continuous_pow (g - 1)).continuousAt)).mul
          (continuousAt_sum_finset _ fun c _ ↦ (hnr_diff c).continuous.continuousAt.mul (continuousAt_sum_finset _ fun q₁ _ ↦ continuousAt_sum_finset _ fun _ _ ↦
            continuousAt_const.mul ((hW_diff c q₁).continuousAt.comp_of_eq (continuousAt_id.sub continuousAt_const) (by norm_num))))
      have heq : T0 z = innerW := by
        ext s; by_cases hs0 : s = 0
        · subst hs0; simp only [T0, ↓reduceIte, innerW]
          by_cases hg1 : g = 1
          · suffices hsum0 : (∑ c : ClassGroup (𝓞 F), nr c 0 * ∑ q₁, ∑ q₂, charProd c q₁ q₂ * W c q₁ (0 - 1 / 2)) = 0 by rw [hsum0, mul_zero]
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hW0 : ∀ q₁ : fracQuot (M₁' c) (L₁' c), W c q₁ (0 - 1 / 2) = c_res c := fun q₁ ↦ by rw [show (0 - 1 / 2 : ℂ) = (1 - (2 : ℂ)) / 2 by norm_num]; exact hWp c q₁
            have hfac : (∑ q₁ : fracQuot (M₁' c) (L₁' c), ∑ q₂ : fracQuot (M₂' c) (L₂' c), charProd c q₁ q₂ * W c q₁ (0 - 1 / 2)) =
                (∑ᶠ q₁ : fracQuot (M₁' c) (L₁' c), ∑ᶠ q₂ : fracQuot (M₂' c) (L₂' c),
                  evalSignedChar χ₁ (fracQuotRep q₁ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 - fracQuotRep q₂ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0) (wideClassRep c)⁻¹ *
                  evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 - fracQuotRep q₂ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0)
                    (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * (wideClassRep c)⁻¹)) * ((idealCovolume (L₂' c) : ℂ)⁻¹ * c_res c) := by
              simp_rw [hW0, finsum_eq_sum_of_fintype, charProd, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hfac, cusp_double_sum_eq_zero_of_finrank_one P (card_infinitePlace_eq_finrank.symm.trans hg1) χ₁ χ₂ hsgn hprim hnotex 𝒜' hdet hβ hδ (wideClassRep c), zero_mul, mul_zero]
          · simp [zero_pow (by omega : g - 1 ≠ 0)]
        · have hsp : s - 1 / 2 ≠ (1 - (2 : ℂ)) / 2 := fun h ↦ hs0 (by linear_combination h)
          have hZWs : ∀ c q₁, s * Z c q₁ (s - 1 / 2) = W c q₁ (s - 1 / 2) := fun c q₁ ↦ by rw [hWZ c q₁ _ hsp]; ring
          have hxi_prod : (∏ w : InfinitePlace F, xiZeroCont 2 s (z w).im) = ((∏ w : InfinitePlace F, xiZeroDivS (z w).im s) * s ^ (g - 1)) * s := by
            simp_rw [xiZeroCont_two_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
            rw [show s ^ g = s ^ (g - 1) * s by conv_lhs => rw [← Nat.sub_add_cancel hg_pos, pow_succ]]; ring
          simp only [T0, hs0, ↓reduceIte, innerZ, innerW, hxi_prod]; simp_rw [← hZWs, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      exact heq ▸ hcont
    · have h0mem : (0 : ℂ) ∈ S := ⟨by norm_num, fun h ↦
        hk2 (by exact_mod_cast (by linear_combination 2 * Set.mem_singleton_iff.mp h : (k : ℂ) = 2))⟩
      exact ((hinner_diff z).differentiableAt (((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton).mem_nhds h0mem)).continuousAt.congr
        (Eventually.of_forall fun s ↦ by by_cases hs0 : s = 0 <;> simp [T0, hs0, h0_inner hk2 z])
  · intro z s hs hks
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
    have hks' : 1 < 2 * (s - 1 / 2).re + (k : ℝ) := by simp only [sub_re, one_re, div_ofNat_re]; linarith
    simp only [T0, hs0, ↓reduceIte, innerZ, cuspSlashedT0, pre, nr, charProd]; simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by rw [hZ_eq c q₁ _ hks']; ring

end Lib.HilbertModularForms
