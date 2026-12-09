module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
public import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalRigidity
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Backward Single-Factor RM Stabilizer Invariance (`RMExactStabBwd`)

Proves `etaU_and_muLine_eq_of_rm_stab`: any `β : GL (Fin 2) F` with `det β = 1`,
`β ∈ GammaPrincipal P 𝔨_c c`, `β ∈ Gamma P 𝔫 c`, `β 0 1 ∈ 2 · periodIdeal P c`, and
`β 1 0 ∈ 2 · (periodIdeal P c)⁻¹` fixes `X.ηU τ` and every `muLine` torsion point
`![0, muTorsRep t]` inside `X.A_U` for all `τ : HilbertHalfSpace F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex FractionalIdeal IsDedekindDomain Limits
  MonoidalCategory CartesianMonoidalCategory NumberField NumberField.InfinitePlace Over
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.Rationality
  New New.LineBundle New.ThetaTori New.Variety
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section Backward

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rmAutomorphyForm_moebius_det_one (e : F) (N : ℕ) {β : GL (Fin 2) F}
    (hdet : (β.det : F) = 1) (τ : HilbertHalfSpace F) (x y : RMComplexSpace F) :
    rmAutomorphyForm e N (β • τ) (rmMoebiusMap 1 β τ x) (rmMoebiusMap 1 β τ y) =
      rmAutomorphyForm e N τ x y := by
  have hβ : β ∈ GL2Plus F := det_one_mem_GL2Plus hdet
  simp only [rmAutomorphyForm_apply, rmMoebiusMap, ContinuousLinearMap.pi_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one,
    Complex.ofReal_one]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hdet_eq : ((toGLReal w β).det : ℝ) = 1 := by
    change ((realEmb w).mapMatrix (β : Matrix (Fin 2) (Fin 2) F)).det = 1
    rw [← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, hdet, map_one]
  have him : ((β • τ) w).im = (τ w).im / Complex.normSq (UpperHalfPlane.denom (toGLReal w β) (τ w)) := by
    rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, hdet_eq, abs_one, one_mul]
  have hden : UpperHalfPlane.denom (toGLReal w β) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hdenc : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w β) (τ w)) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hden
  have hns : (Complex.normSq (UpperHalfPlane.denom (toGLReal w β) (τ w)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hden).ne'
  have hns_eq : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w β) (τ w)) *
      UpperHalfPlane.denom (toGLReal w β) (τ w) =
      (Complex.normSq (UpperHalfPlane.denom (toGLReal w β) (τ w)) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have htau : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
  rw [him, map_mul, map_div₀, map_one]; push_cast
  field_simp [hden, hdenc, hns, htau]; rw [← hns_eq]; ring

private lemma rmMultiplier_eq_of_two_offdiag (P : PolarizationData F) (c : NarrowClassGroup F)
    {e : F} (he : e ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F)) (N : ℕ)
    {β : GL (Fin 2) F} (hdet : (β.det : F) = 1) (hgp1 : β ∈ GammaPrincipal P 1 c)
    (hb2 : (β : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (hc2 : (β : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (τ : HilbertHalfSpace F) {l : RMComplexSpace F} (hl : l ∈ rmLattice (P.t c) τ) :
    rmMultiplier e N τ l = rmMultiplier e N (β • τ) (rmMoebiusMap 1 β τ l) := by
  obtain ⟨u, hu, rfl⟩ := hl
  have hβ_pos : β ∈ GL2Plus F := det_one_mem_GL2Plus hdet
  rw [rmMoebiusMap_rmPeriodMap 1 hβ_pos τ u, one_smul]
  obtain ⟨-, ha, -, hb, hc, hd, -, -⟩ := (mem_GammaPrincipal_iff P 1 c).mp hgp1
  simp only [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top, mul_one] at hb hc
  obtain ⟨hu0, hu1⟩ := mem_polarizationLattice.mp hu
  rw [← coe_periodIdeal P c] at hu1
  obtain ⟨b₀, hb₀, hb_eq⟩ := mem_singleton_mul.mp hb2
  obtain ⟨c₀, hc₀, hc_eq⟩ := mem_singleton_mul.mp hc2
  let a := (β : Matrix (Fin 2) (Fin 2) F) 0 0; let b := (β : Matrix (Fin 2) (Fin 2) F) 0 1
  let cF := (β : Matrix (Fin 2) (Fin 2) F) 1 0; let d := (β : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet1 : a * d - b * cF = 1 := by
    rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hdet]
  let u' := u ᵥ* (β⁻¹ : Matrix (Fin 2) (Fin 2) F)
  let q : F := b * cF * u 0 * u 1 - b₀ * d * u 0 ^ 2 - a * c₀ * u 1 ^ 2
  have hdiff_q : u' 0 * u' 1 - u 0 * u 1 = 2 * q := by
    have hu'0 : u' 0 = u 0 * d - u 1 * cF := by
      change (u ᵥ* (β⁻¹ : Matrix (Fin 2) (Fin 2) F)) 0 = _
      rw [← Matrix.coe_units_inv, inv_of_det_one hdet]
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, cF, d, sub_eq_add_neg]
    have hu'1 : u' 1 = -u 0 * b + u 1 * a := by
      change (u ᵥ* (β⁻¹ : Matrix (Fin 2) (Fin 2) F)) 1 = _
      rw [← Matrix.coe_units_inv, inv_of_det_one hdet]
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, a, b]
    rw [hu'0, hu'1]; dsimp only [q]
    have hbe : b = 2 * b₀ := hb_eq; have hce : cF = 2 * c₀ := hc_eq
    linear_combination u 0 * u 1 * hdet1 - d * u 0 ^ 2 * hbe - a * u 1 ^ 2 * hce
  have h𝔟0 : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (periodIdeal P c).ne_zero
  have hq_mem : q ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    have ht1 : b * cF * u 0 * u 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mul_mem_mul hb hc) hu0) hu1
      rwa [mul_inv_cancel₀ h𝔟0, one_mul, one_mul] at h
    have ht2 : b₀ * d * u 0 ^ 2 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [sq]; have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul hb₀ hd)
        (FractionalIdeal.mul_mem_mul hu0 hu0)
      rwa [mul_one, mul_one, mul_one] at h
    have ht3 : a * c₀ * u 1 ^ 2 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [sq]; have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul ha hc₀)
        (FractionalIdeal.mul_mem_mul hu1 hu1)
      rwa [one_mul, ← mul_assoc, inv_mul_cancel₀ h𝔟0, one_mul] at h
    exact ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem
      (((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem ht1 ht2) ht3
  obtain ⟨m, hm⟩ := trace_mem_int_of_mem_dual (e_mul_period_le_dual P c he hq_mem)
  rw [rmMultiplier, rmMultiplier, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-((N : ℤ) * m), ?_⟩
  have hsum (τ' : HilbertHalfSpace F) (v : Fin 2 → F) :
      (∑ w : InfinitePlace F,
        (((N : ℝ) * realEmb w e * rmCoordX τ' w (rmPeriodMap τ' v) *
          rmCoordY τ' w (rmPeriodMap τ' v) : ℝ) : ℂ)) =
      (((N : ℝ) * (Algebra.trace ℚ F (e * (v 0 * v 1)) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]; congr 1
    rw [← sum_realEmb_eq_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [(rmCoord_rmPeriodMap τ' v w).1, (rmCoord_rmPeriodMap τ' v w).2, map_mul, map_mul]; ring
  rw [hsum τ u, hsum (β • τ) u']
  have htr : Algebra.trace ℚ F (e * (u' 0 * u' 1)) - Algebra.trace ℚ F (e * (u 0 * u 1)) = 2 * m := by
    rw [← map_sub, ← mul_sub, hdiff_q, show e * (2 * q) = (2 : ℚ) • (e * q) by
      rw [Algebra.smul_def, map_ofNat]; ring, map_smul, smul_eq_mul, hm]
  have htrC : ((Algebra.trace ℚ F (e * (u' 0 * u' 1)) : ℝ) : ℂ) -
      ((Algebra.trace ℚ F (e * (u 0 * u 1)) : ℝ) : ℂ) = 2 * (m : ℂ) := by exact_mod_cast htr
  push_cast; linear_combination -(Real.pi * Complex.I * (N : ℂ) * htrC)

/-- **Backward Single-Factor RM Stabilizer Theorem**: any `β` with `det β = 1`,
`β ∈ GammaPrincipal P 𝔨_c c`, `β ∈ Gamma P 𝔫 c`, `β 0 1 ∈ 2 · periodIdeal P c`, and
`β 1 0 ∈ 2 · (periodIdeal P c)⁻¹` fixes `X.ηU τ` and every `muLine` torsion point
`![0, muTorsRep t]` inside `X.A_U`. -/
theorem etaU_and_muLine_eq_of_rm_stab
    (P : PolarizationData F) (c : NarrowClassGroup F) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r)
    (hpad : RMHasPadding F r 1) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O))
    {C : RMLevelClosure (P.t c) he hn hr (by omega) i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr (by omega) i ιO C)
    {β : GL (Fin 2) F} (hdet : (β.det : F) = 1)
    (hgp : β ∈ GammaPrincipal P
      (rmLevelIdeal (P.t c) he.1 (ne_zero_of_isTotallyPositive he.2.1)
        (mul_ne_zero (pow_ne_zero i hr.pos.ne')
          (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))) c)
    (hgam : β ∈ Gamma P 𝔫 c)
    (hb2 : (β : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (hc2 : (β : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (τ : HilbertHalfSpace F) :
    X.ηU (β • τ) = X.ηU τ ∧
      ∀ t : MuTorsIdx P 𝔫 c,
        ((X.u (β • τ)).expMap (rmPeriodMap (β • τ) ![0, muTorsRep t])).left ≫
            (X.toFamily (X.ηU (β • τ))).left =
          ((X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t])).left ≫
            (X.toFamily (X.ηU τ)).left := by
  classical
  let N := r * r * n; let L := r ^ i * N
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hL0 : L ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let 𝔨 := rmLevelIdeal (P.t c) he.1 he0 hL0
  have hβ_pos : β ∈ GL2Plus F := det_one_mem_GL2Plus hdet
  have hgp1 : β ∈ GammaPrincipal P 1 c := gammaPrincipal_le_one P 𝔨 c hgp
  have hdet_inv : ((β⁻¹).det : F) = 1 := by rw [map_inv, Units.val_inv_eq_inv_val, hdet, inv_one]
  let F_lin := rmMoebiusMap 1 β τ
  let F_inv := rmMoebiusMap 1 β⁻¹ (β • τ)
  have hF_lat : ∀ l ∈ rmLattice (P.t c) τ, F_lin l ∈ rmLattice (P.t c) (β • τ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [show F_lin (rmPeriodMap τ u) = _ from rmMoebiusMap_rmPeriodMap 1 hβ_pos τ u, one_smul,
      ← Matrix.coe_units_inv]
    exact ⟨_, vecMul_mem_polLattice_of_gammaPrincipal_one P c (Subgroup.inv_mem _ hgp1) hu, rfl⟩
  have hF_inv_lat : ∀ l ∈ rmLattice (P.t c) (β • τ), F_inv l ∈ rmLattice (P.t c) τ := by
    rintro _ ⟨u, hu, rfl⟩
    have hp := rmMoebiusMap_rmPeriodMap 1 (Subgroup.inv_mem _ hβ_pos) (β • τ) u
    rw [inv_smul_smul, one_smul, ← Matrix.coe_units_inv, inv_inv] at hp
    rw [show F_inv (rmPeriodMap (β • τ) u) = _ from hp]
    exact ⟨_, vecMul_mem_polLattice_of_gammaPrincipal_one P c hgp1 hu, rfl⟩
  have hriem (z w) : (rmAutomorphyForm e N (β • τ)).riemannForm (F_lin z) (F_lin w) =
      (rmAutomorphyForm e N τ).riemannForm z w := by
    simp only [New.riemannForm_def, F_lin, rmAutomorphyForm_moebius_det_one e N hdet τ]
  have hriem_inv (z w) : (rmAutomorphyForm e N τ).riemannForm (F_inv z) (F_inv w) =
      (rmAutomorphyForm e N (β • τ)).riemannForm z w := by
    have h1 := rmAutomorphyForm_moebius_det_one e N hdet_inv (β • τ)
    simp only [inv_smul_smul] at h1
    simp only [New.riemannForm_def, F_inv, h1]
  obtain ⟨φ, hφ_add, -, hφ_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X τ (β • τ) F_lin hF_lat
      (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1)
      (by simp) (fun z w ↦ by simpa [rmIntAction] using hriem z w)
  obtain ⟨φ_inv, -, -, hφi_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X (β • τ) τ F_inv hF_inv_lat
      (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1)
      (by simp) (fun z w ↦ by simpa [rmIntAction] using hriem_inv z w)
  have hcoc (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w β⁻¹) ((β • τ) w) *
        UpperHalfPlane.denom (toGLReal w β) (τ w) = 1 := by
    have hσ : UpperHalfPlane.σ (toGLReal w β) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hβ_pos w)]
    have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w β⁻¹) (toGLReal w β) (τ w)
    rw [← map_mul, inv_mul_cancel, map_one, UpperHalfPlane.denom_one, hσ,
      ContinuousAlgEquiv.refl_apply] at hc; exact hc.symm
  have h_inv_comp (z) : F_inv (F_lin z) = z := by
    ext w; simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one]
    rw [← mul_assoc, div_mul_div_comm, one_mul, hcoc w, _root_.div_one, one_mul]
  have h_comp_inv (z) : F_lin (F_inv z) = z := by
    ext w; simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one]
    rw [← mul_assoc, div_mul_div_comm, one_mul, mul_comm (UpperHalfPlane.denom _ _), hcoc w,
      _root_.div_one, one_mul]
  have hunit {A : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hφ_iso : IsIso φ := ⟨φ_inv,
    (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφ_exp, hφi_exp, h_inv_comp, Category.comp_id],
    (isSeparatingFamily_atGeneric_of_surjective (X.u (β • τ)).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφi_exp, hφ_exp, h_comp_inv, Category.comp_id]⟩
  have h_cls : (X.fiberBundle (X.ηU τ)).picClass =
      (X.fiberBundle (X.ηU (β • τ))).picClass.pull φ.left := by
    let u₁ := X.u τ; let N₁ := X.fiberBundle (X.ηU τ)
    let N₂ := (X.fiberBundle (X.ηU (β • τ))).pull φ.left
    have hN₂_emb : N₂.IsProjEmbedding (X.fiber (X.ηU τ)).hom :=
      (X.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (β • τ))).isPullback).of_isPullback
        (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact φ.w⟩)
    have hPar₁ : N₁.picClass.ParallelogramLaw := fun _ x y ↦ by
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
      simpa only [N₁, RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
        map_zero] using X.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
    have hPar₂ : N₂.picClass.ParallelogramLaw := fun T x y ↦ by
      have : IsAdditive φ := hφ_add
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (β • τ))
      have hpy : (X.fiberBundle (X.ηU (β • τ))).picClass.ParallelogramLaw := fun _ a b ↦ by
        simpa only [RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
          map_zero] using X.parallelogram (hbc.pointEquiv a) (hbc.pointEquiv b)
      have hat (w : T ⟶ X.fiber (X.ηU τ)) : N₂.picClass.atPoint w =
          (X.fiberBundle (X.ηU (β • τ))).picClass.atPoint (w ≫ φ) := by
        simp only [N₂, Pic.atPoint, ← Pic.pull_picClass, Pic.pull_comp, Over.comp_left]
      simpa only [hat, add_comp x y φ, AddGrpObj.sub_comp x y φ, AddMonObj.zero_comp φ] using
        hpy (x ≫ φ) (y ≫ φ)
    let B₁ : ThetaTori.LatticeForm u₁.lattice := rmAutomorphyForm e N τ
    have : IsPosRiemann B₁ := rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ
    have h_th₂ := (X.u_theta (β • τ)).pull (e' := atGeneric u₁.expMap) (f := φ.left) F_lin
      (fun z ↦ by rw [atGeneric_eq, atGeneric_eq, ← Over.comp_left, hφ_exp])
      (fun l hl ↦ (X.u_lattice (β • τ)).symm ▸ hF_lat l (X.u_lattice τ ▸ hl))
    let n_tors := Nat.card (RMLevelIndex (P.t c) e N)
    have hn_tors : n_tors ≠ 0 :=
      let _ : Nonempty (RMLevelIndex (P.t c) e N) := ⟨0⟩; Nat.card_pos.ne'
    rw [← Pic.pull_picClass]
    exact picClass_eq_of_hasThetaCoords_eq_riemannForm_and_char u₁ hN₂_emb hPar₁ hPar₂
      (X.u_theta τ) h_th₂
      (LinearMap.ext₂ fun z w ↦ by simpa only [riemannForm_pullForm] using (hriem z w).symm)
      (fun l hl ↦ rmMultiplier_eq_of_two_offdiag P c he.1 N hdet hgp1 hb2 hc2 τ
        (X.u_lattice τ ▸ hl))
      hn_tors fun a ha ↦ by
        have ha' : a ∈ rmDualLattice (P.t c) e N τ := fun l hl ↦ ha l (by rwa [X.u_lattice τ])
        exact ⟨by rw [X.u_lattice τ]; exact card_rmLevelIndex_nsmul_mem_rmLattice (P.t c) he hN0 τ ha',
          rm_fiber_dualLevel_translationLift hT X τ ha'⟩
  have h_fib_sec (τ' : HilbertHalfSpace F) (ω : RMLevelIndex (P.t c) e L) :
      X.fiberSections (X.ηU τ') ω = (X.u τ').expMap (rmLevelLift (P.t c) e L τ' ω) := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pointEquiv.injective
    rw [← X.σ_at ω τ']; apply OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.fiberSections] using
      (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pullSection_comp (X.σ ω)
  obtain ⟨-, ha_int, ha_𝔨, hb_𝔨, hc_𝔨, hd_int, hd_𝔨, -⟩ := (mem_GammaPrincipal_iff P 𝔨 c).mp hgp
  have h𝔨0 : (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coeIdeal_nz_ne_zero 𝔨
  have h𝔟0 : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (periodIdeal P c).ne_zero
  have h_sec (ω : RMLevelIndex (P.t c) e L) :
      X.fiberSections (X.ηU τ) ω ≫ φ = X.fiberSections (X.ηU (β • τ)) ω := by
    rw [h_fib_sec τ ω, h_fib_sec (β • τ) ω, hφ_exp,
      rmLevelLift_eq_rmPeriodMap, rmLevelLift_eq_rmPeriodMap,
      show F_lin _ = _ from rmMoebiusMap_rmPeriodMap 1 hβ_pos τ _, one_smul]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (β • τ)).eq_zero_iff, X.u_lattice (β • τ), ← map_sub]
    let u := rmLevelLiftVec (P.t c) e L ω
    have hu0 : u 0 ∈ (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      rw [mem_inv_rmLevelIdeal_iff]; dsimp only [u, rmLevelLiftVec, Matrix.cons_val_zero]
      split_ifs
      · exact ZeroMemClass.zero_mem _
      · exact rmThetaLift_mem (P.t c) e L ω.1
    have hu1 : u 1 ∈ (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mem_inv_rmLevelIdeal_mul_period_iff]; dsimp only [u, rmLevelLiftVec, Matrix.cons_val_one]
      split_ifs
      · exact ZeroMemClass.zero_mem _
      · exact (Quotient.out ω.2).2
    refine ⟨u ᵥ* (β⁻¹ : Matrix (Fin 2) (Fin 2) F) - u, mem_polarizationLattice.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Pi.sub_apply, ← Matrix.coe_units_inv, inv_of_det_one hdet]
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [show u 0 * (β : Matrix (Fin 2) (Fin 2) F) 1 1 + u 1 * -(β : Matrix (Fin 2) (Fin 2) F) 1 0 - u 0 =
        u 0 * ((β : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) - u 1 * (β : Matrix (Fin 2) (Fin 2) F) 1 0 by ring]
      have h1 := FractionalIdeal.mul_mem_mul hu0 hd_𝔨; rw [inv_mul_cancel₀ h𝔨0] at h1
      have h2 := FractionalIdeal.mul_mem_mul hu1 hc_𝔨
      have h2eq : (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) *
          ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)) = 1 := by
        calc _ = ((𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)) *
            ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ h𝔨0, mul_inv_cancel₀ h𝔟0, one_mul]
      rw [h2eq] at h2
      exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem h1 h2
    · rw [← coe_periodIdeal P c, Pi.sub_apply, ← Matrix.coe_units_inv, inv_of_det_one hdet]
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [show u 0 * -(β : Matrix (Fin 2) (Fin 2) F) 0 1 + u 1 * (β : Matrix (Fin 2) (Fin 2) F) 0 0 - u 1 =
        u 1 * ((β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1) - u 0 * (β : Matrix (Fin 2) (Fin 2) F) 0 1 by ring]
      have h1 := FractionalIdeal.mul_mem_mul hu1 ha_𝔨
      rw [mul_right_comm, inv_mul_cancel₀ h𝔨0, one_mul] at h1
      have h2 := FractionalIdeal.mul_mem_mul hu0 hb_𝔨
      rw [mul_left_comm, inv_mul_cancel₀ h𝔨0, mul_one] at h2
      exact ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem h1 h2
  obtain ⟨hη_eq, hfam_eq⟩ := rm_eq_and_toFamily_of_complex_iso hT X τ (β • τ) φ h_cls h_sec
  obtain ⟨-, -, hb_g, hc_g, -, hd_g, -⟩ := (mem_Gamma_iff P 𝔫 c).mp hgam
  have h𝔫0 : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coeIdeal_nz_ne_zero 𝔫
  have ha_g : (β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hdet1 : (β : Matrix (Fin 2) (Fin 2) F) 0 0 * (β : Matrix (Fin 2) (Fin 2) F) 1 1 -
        (β : Matrix (Fin 2) (Fin 2) F) 0 1 * (β : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
      rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hdet]
    rw [show (β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 =
      -(β : Matrix (Fin 2) (Fin 2) F) 0 0 * ((β : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) +
        (β : Matrix (Fin 2) (Fin 2) F) 0 1 * (β : Matrix (Fin 2) (Fin 2) F) 1 0 by linear_combination hdet1]
    have h1 := FractionalIdeal.mul_mem_mul ((1 : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem ha_int) hd_g
    rw [one_mul] at h1
    have h2 := FractionalIdeal.mul_mem_mul hb_g hc_g
    rw [mul_inv_cancel_left₀ h𝔟0] at h2
    exact ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h1 h2
  refine ⟨hη_eq.symm, fun t ↦ ?_⟩
  have ht_mem : muTorsRep t ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) :=
    (mem_muTorsSubmod_iff_mem_inv_mul P 𝔫 c _).mp (muTorsRep_mem P 𝔫 c t)
  have hexp_eq : (X.u (β • τ)).expMap (F_lin (rmPeriodMap τ ![0, muTorsRep t])) =
      (X.u (β • τ)).expMap (rmPeriodMap (β • τ) ![0, muTorsRep t]) := by
    rw [show F_lin _ = _ from rmMoebiusMap_rmPeriodMap 1 hβ_pos τ _, one_smul]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (β • τ)).eq_zero_iff, X.u_lattice (β • τ), ← map_sub]
    refine ⟨_, mem_polarizationLattice.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Pi.sub_apply, ← Matrix.coe_units_inv, inv_of_det_one hdet]
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, zero_add, sub_zero, mul_neg]
      refine (1 : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem ?_
      have h := FractionalIdeal.mul_mem_mul ht_mem hc_g
      have heq : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) *
          ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) = 1 := by
        calc _ = ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) *
            ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ h𝔫0, mul_inv_cancel₀ h𝔟0, one_mul]
      rwa [heq] at h
    · rw [← coe_periodIdeal P c, Pi.sub_apply, ← Matrix.coe_units_inv, inv_of_det_one hdet]
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, zero_add]
      rw [← mul_sub_one]
      have h := FractionalIdeal.mul_mem_mul ht_mem ha_g
      rwa [mul_right_comm, inv_mul_cancel₀ h𝔫0, one_mul] at h
  have h1 := congrArg (fun f : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU (β • τ)) ↦
    f.left ≫ (X.toFamily (X.ηU (β • τ))).left) (hφ_exp (rmPeriodMap τ ![0, muTorsRep t]))
  dsimp only [Over.comp_left] at h1
  rw [Category.assoc, hfam_eq, hexp_eq] at h1
  exact h1.symm

end Backward

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
