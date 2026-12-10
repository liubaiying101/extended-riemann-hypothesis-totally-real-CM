module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.KoecherConstAux
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.FullLevelPointInvariance
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularLawCZero
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.LatticeOrbitDet
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ext
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Koecher Constant Theorem on `U_ab(ℂ)` (`KoecherConst`)

Proves `exists_const_hodge_theta_iso_on_Uab`: given `[F : ℚ] ≥ 2` and any isomorphism
`e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N)`
on `X.U_ab`, the ratio `φ(τ) = kConstRatio ... τ` satisfies `φ(γ • τ)^4 = φ(τ)^4` under
`augThetaLevelGroup P cl e_pol n (r^i * r) hM_big`, hence `φ^4` is constant by Koecher's
principle (`koecher_mem_classicalSubgroupForms_of_finiteIndex` +
`exists_eq_const_of_mem_classicalSubgroupForms_zero`), and therefore `φ = c₀` is a nonzero constant
`c₀ : ℂˣ` on all of `ℍ^F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section RMKoecherConst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} (cl : NarrowClassGroup F) {p0 : ℕ} {e_pol : F}
  (he : IsOddPolChoice (P.t cl) p0 e_pol) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
  (i : ℕ) [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

private lemma thetaNullCanPowSection_smul_of_scale {S : Scheme.{0}} {T : Type}
    (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S) {θ₁ θ₂ : T → ℂ}
    (hθ₁ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ₁)
    (hθ₂ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ₂)
    {μ : ℂ} (hμ : μ ≠ 0) (hscale : ∀ s, θ₁ s = μ * θ₂ s) (k : ℕ) :
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj
      (TauCeti.tensorPow ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)) k)).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    thetaNullCanPowSection π q hθ₁ k = (μ⁻¹) ^ k • thetaNullCanPowSection π q hθ₂ k := by
  let L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj L₀).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback q).obj L₀) k).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L₀ k)).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  obtain ⟨s₀, hs₀⟩ := hθ₂.exists_ne_zero
  have h1 : θ₁ s₀ • thetaNullFiberBasis π q hθ₁ = θ₂ s₀ • thetaNullFiberBasis π q hθ₂ :=
    (thetaNullFiberCoord_eq_smul_basis π q hθ₁ s₀).symm.trans
      (thetaNullFiberCoord_eq_smul_basis π q hθ₂ s₀)
  rw [hscale s₀, mul_comm, ← smul_smul] at h1
  have h_sub : (θ₂ s₀) • (μ • thetaNullFiberBasis π q hθ₁ - thetaNullFiberBasis π q hθ₂) = 0 := by
    rw [smul_sub, sub_eq_zero, h1]
  have h_eq1 : μ • thetaNullFiberBasis π q hθ₁ = thetaNullFiberBasis π q hθ₂ := by
    rcases smul_eq_zero.mp h_sub with h0 | h0
    · exact absurd h0 hs₀
    · exact sub_eq_zero.mp h0
  have h_basis : thetaNullFiberBasis π q hθ₁ = μ⁻¹ • thetaNullFiberBasis π q hθ₂ := by
    calc thetaNullFiberBasis π q hθ₁ = (μ⁻¹ * μ) • thetaNullFiberBasis π q hθ₁ := by
          rw [inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • (μ • thetaNullFiberBasis π q hθ₁) := by rw [smul_smul]
      _ = μ⁻¹ • thetaNullFiberBasis π q hθ₂ := by rw [h_eq1]
  dsimp only [thetaNullCanPowSection]
  rw [h_basis, sectionTensorPow_baseSmul_specC, hom_app_smul_specC]

private lemma kConstRatioAt_eq_of_eq (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    {q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hη : q₁ = q₂)
    (u₁ : Uniformisation ((Over.pullback q₁).obj X.A_U) (RMComplexSpace F))
    (h0₁ : ((rmAbelianScheme X).baseChange q₁).zeroSection = (u₁.expMap 0).left)
    (u₂ : Uniformisation ((Over.pullback q₂).obj X.A_U) (RMComplexSpace F))
    (h0₂ : ((rmAbelianScheme X).baseChange q₂).zeroSection = (u₂.expMap 0).left)
    {θ₁ θ₂ : RMLevelIndex (P.t cl) e_pol (r * r * n) → ℂ}
    (hθ₁ : ((ProjSpace.hyperplaneBundle _).pull (rmThetaNullProj X)).IsHomogeneousCoords q₁ θ₁)
    (hθ₂ : ((ProjSpace.hyperplaneBundle _).pull (rmThetaNullProj X)).IsHomogeneousCoords q₂ θ₂)
    {μ : ℂ} (hμ : μ ≠ 0) (hscale : ∀ s, θ₁ s = μ * θ₂ s)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z, (transportUniformisation hη u₁).expMap z = u₂.expMap (Φ z)) :
    letI : New.AddObj ((rmAbelianScheme X).baseChange q₁).toOver := liftAddObjRM X q₁
    letI : New.AddObj ((rmAbelianScheme X).baseChange q₂).toOver := liftAddObjRM X q₂
    kConstRatioAt cl he hn hr hr1 i X e_iso q₁ u₁ h0₁ hθ₁ * (μ⁻¹) ^ (2 * N) =
      (Φ.toLinearMap.det)⁻¹ ^ N * kConstRatioAt cl he hn hr hr1 i X e_iso q₂ u₂ h0₂ hθ₂ := by
  subst hη
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) q₁
  let _ : New.AddObj ((rmAbelianScheme X).baseChange q₁).toOver := liftAddObjRM X q₁
  let B := (rmAbelianScheme X).baseChange q₁
  let u₁' : Uniformisation B.toOver (RMComplexSpace F) := u₁
  let u₂' : Uniformisation B.toOver (RMComplexSpace F) := u₂
  let _ : Module ℂ Γ((hodgeLinePow ℂ B (Module.finrank ℚ F) N).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q₁).obj (TauCeti.tensorPow (rmHodgeLine X) N)).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q₁).obj
      (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  have hcomp_eval := @hodgeLinePowComplexEval_comp F _ _ B _ u₁' u₂' h0₁ h0₂
    (Module.finrank ℚ F) _ (rmCardInfinitePlace F) Φ hΦ N
    (sectionTensorPow (hodgeLine ℂ B (Module.finrank ℚ F)) N
      (dzWedge u₁' h0₁ (Module.finrank ℚ F) (rmCardInfinitePlace F)))
  rw [hodgeLinePowComplexEval_dzWedge u₁' h0₁ (Module.finrank ℚ F) (rmCardInfinitePlace F) N]
    at hcomp_eval
  have h_ev_eq : hodgeLinePowComplexEval u₂' h0₂ (Module.finrank ℚ F) (rmCardInfinitePlace F) N
      (sectionTensorPow (hodgeLine ℂ B (Module.finrank ℚ F)) N
        (dzWedge u₁' h0₁ (Module.finrank ℚ F) (rmCardInfinitePlace F))) =
      hodgeLinePowComplexEval u₂' h0₂ (Module.finrank ℚ F) (rmCardInfinitePlace F) N
        ((Φ.toLinearMap.det)⁻¹ ^ N •
          sectionTensorPow (hodgeLine ℂ B (Module.finrank ℚ F)) N
            (dzWedge u₂' h0₂ (Module.finrank ℚ F) (rmCardInfinitePlace F))) := by
    rw [_root_.map_smul, smul_eq_mul,
      hodgeLinePowComplexEval_dzWedge u₂' h0₂ (Module.finrank ℚ F) (rmCardInfinitePlace F) N,
      mul_one, inv_pow]
    exact eq_inv_of_mul_eq_one_right hcomp_eval.symm
  have h_sec_eq : sectionTensorPow (hodgeLine ℂ B (Module.finrank ℚ F)) N
        (dzWedge u₁' h0₁ (Module.finrank ℚ F) (rmCardInfinitePlace F)) =
      (Φ.toLinearMap.det)⁻¹ ^ N •
        sectionTensorPow (hodgeLine ℂ B (Module.finrank ℚ F)) N
          (dzWedge u₂' h0₂ (Module.finrank ℚ F) (rmCardInfinitePlace F)) :=
    (hodgeLinePowComplexEval u₂' h0₂ (Module.finrank ℚ F) (rmCardInfinitePlace F) N).injective h_ev_eq
  have h_can : hodgeCanPowSectionAt cl he hn hr hr1 i X q₁ u₁ h0₁ N =
      (Φ.toLinearMap.det)⁻¹ ^ N • hodgeCanPowSectionAt cl he hn hr hr1 i X q₁ u₂ h0₂ N := by
    dsimp only [hodgeCanPowSectionAt]
    rw [h_sec_eq, hom_app_smul_specC]
    rfl
  have h1 : (kConstRatioAt cl he hn hr hr1 i X e_iso q₁ u₁ h0₁ hθ₁ * (μ⁻¹) ^ (2 * N)) •
      thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₂ (2 * N) =
      ((Φ.toLinearMap.det)⁻¹ ^ N * kConstRatioAt cl he hn hr hr1 i X e_iso q₁ u₂ h0₂ hθ₂) •
      thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₂ (2 * N) := by
    erw [← smul_smul,
      ← thetaNullCanPowSection_smul_of_scale (rmThetaNullProj X) q₁ hθ₁ hθ₂ hμ hscale (2 * N),
      ← kConstRatioAt_spec, h_can, hom_app_smul_specC, kConstRatioAt_spec, smul_smul]
  have hsub : (kConstRatioAt cl he hn hr hr1 i X e_iso q₁ u₁ h0₁ hθ₁ * (μ⁻¹) ^ (2 * N) -
      (Φ.toLinearMap.det)⁻¹ ^ N * kConstRatioAt cl he hn hr hr1 i X e_iso q₁ u₂ h0₂ hθ₂) •
      thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₂ (2 * N) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact h1
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (thetaNullCanPowSection_ne_zero _ _ _ _))

omit [NumberField.IsTotallyReal F] [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))] in
private lemma augThetaLevelGroup_pow_le {n r i : ℕ}
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e_pol ≠ 0)
    (hM_big : 8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree (P.t cl) e_pol ≠ 0) :
    augThetaLevelGroup P cl e_pol n (r ^ i * r) hM_big ≤ augThetaLevelGroup P cl e_pol n r hM := by
  intro γ ⟨hrm, hgp⟩
  refine ⟨rmThetaCongSubgroup_pow_le (P.t cl) e_pol n r i hrm, ?_⟩
  obtain ⟨hGL, ha, ha1, hb, hc, hd, hd1, hdet⟩ :=
    (mem_GammaPrincipal_iff P (natIdeal F hM_big) cl).mp hgp
  have hle : ((natIdeal F hM_big).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) := by
    intro x hx
    rw [FractionalIdeal.mem_coeIdeal] at hx ⊢
    obtain ⟨t, ht, rfl⟩ := hx
    refine ⟨t, Ideal.span_le.mpr ?_ ht, rfl⟩
    rintro _ rfl
    refine Ideal.mem_span_singleton.mpr ⟨((r ^ i * r ^ i : ℕ) : 𝓞 F), ?_⟩
    push_cast; ring
  have hmul {J : FractionalIdeal (𝓞 F)⁰ F} {y : F}
      (hy : y ∈ J * ((natIdeal F hM_big).1 : FractionalIdeal (𝓞 F)⁰ F)) :
      y ∈ J * ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (by gcongr : J * ((natIdeal F hM_big).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      J * ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F)) hy
  exact (mem_GammaPrincipal_iff P (natIdeal F hM) cl).mpr
    ⟨hGL, ha, hle ha1, hmul hb, hmul hc, hd, hle hd1, hdet⟩

/-- **Koecher constant theorem on `U_ab(ℂ)`:** for `[F : ℚ] ≥ 2` and any isomorphism
`e_iso : ω^⊗N ≅ L₀^⊗(2N)` on `X.U_ab`, there exists a nonzero constant `c₀ : ℂˣ` such that
at every `τ : HilbertHalfSpace F`, `e_iso((dz τ)^⊗N) = c₀ • e_can(τ)^⊗(2N)`. -/
theorem exists_const_hodge_theta_iso_on_Uab
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (hF : 2 ≤ Module.finrank ℚ F) {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N)) :
    ∃ c₀ : ℂˣ, ∀ τ : HilbertHalfSpace F,
      letI : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
        (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
        Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
      ((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.hom).hom.app ⊤
          (hodgeCanPowSection cl he hn hr hr1 i X τ N) =
        (c₀ : ℂ) • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
          (rmThetaNull_isHomogeneousCoords X τ) (2 * N) := by
  have hpol_ne : polDegree (P.t cl) e_pol ≠ 0 := (odd_polDegree_of_isOddPolChoice he).pos.ne'
  have hM : 8 * (r * r * n) * polDegree (P.t cl) e_pol ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))
      hpol_ne
  have hr_big : Odd (r ^ i * r) := hr.pow.mul hr
  have hr1_big : 1 < r ^ i * r := by
    have : 1 ≤ r ^ i := Nat.one_le_pow i r hr.pos
    nlinarith
  have hM_big : 8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree (P.t cl) e_pol ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero hr_big.pos.ne' hr_big.pos.ne') hn.pos.ne')) hpol_ne
  let Γ_big := augThetaLevelGroup P cl e_pol n (r ^ i * r) hM_big
  let φ : HilbertHalfSpace F → ℂ := kConstRatio cl he hn hr hr1 i X e_iso
  let g_fn : (InfinitePlace F → ℂ) → ℂ := fun z ↦ φ (fun w ↦ UpperHalfPlane.ofComplex (z w))
  have hg_an : ∀ z ∈ halfSpaceSet F, AnalyticAt ℂ g_fn z := fun z hz ↦
    kConstRatio_analyticAt cl he hn hr hr1 i X e_iso hz
  have hφ4_hol : IsHolomorphic (fun τ ↦ φ τ ^ 4) := fun z hz ↦
    (((hg_an z hz).pow 4).differentiableAt).differentiableWithinAt
  have hφ4_inv : ∀ γ ∈ Γ_big, slash 0 γ (fun τ ↦ φ τ ^ 4) = fun τ ↦ φ τ ^ 4 := by
    intro γ hγ
    ext τ
    have hγ_r : γ ∈ augThetaLevelGroup P cl e_pol n r hM :=
      augThetaLevelGroup_pow_le cl hM hM_big hγ
    have hC_pt : C.point (γ • τ) = C.point τ := rmLevelClosure_point_smul C hγ.1 τ
    have hη : X.ηU (γ • τ) = X.ηU τ :=
      (cancel_mono X.U_ab.ι).mp <| by rw [X.ηU_eq, X.ηU_eq, hC_pt]
    obtain ⟨Φ, hΦ_exp, -⟩ := exists_equiv_of_transported_uniformisation P cl X hη
    have h_af := automorphyFactor_mul_det_eq_one_of_ηU_eq P cl he hn hr hr1 i hM X hγ_r hη Φ hΦ_exp 1
    simp only [Int.ofNat_one, pow_one] at h_af
    obtain ⟨μ, hμ_ne, hμ8, hμ_th⟩ := rmThetaAb_exists_uniform_mul he hn hr hr1 hγ_r.1 τ
    have hscale : ∀ s, rmLevelThetaCoord (P.t cl) e_pol n r (γ • τ) s 0 =
        μ * rmLevelThetaCoord (P.t cl) e_pol n r τ s 0 := by
      intro s
      obtain ⟨C_s, a, b, ha, hb, hC_s⟩ :=
        rmLevelThetaCoord_eq_const_mul_rmThetaAb (P.t cl) he hn.pos.ne' hr.pos.ne' s
      rw [hC_s (γ • τ), hC_s τ, hμ_th ha hb]; ring
    have h_ratio := kConstRatioAt_eq_of_eq cl he hn hr hr1 i X e_iso hη
      (X.u (γ • τ)) (rmZeroSectionEq X (γ • τ)) (X.u τ) (rmZeroSectionEq X τ)
      (rmThetaNull_isHomogeneousCoords X (γ • τ)) (rmThetaNull_isHomogeneousCoords X τ)
      hμ_ne hscale Φ hΦ_exp
    have hdet_inv : (Φ.toLinearMap.det)⁻¹ = automorphyFactor 1 γ τ :=
      (eq_inv_of_mul_eq_one_left h_af).symm
    change automorphyFactor 0 γ τ * (φ (γ • τ) ^ 4) = φ τ ^ 4
    have haf0 : automorphyFactor 0 γ τ = 1 := by simp [automorphyFactor, detNormFactor]
    rw [haf0, one_mul]
    have h_ratio' : φ (γ • τ) * (μ⁻¹) ^ (2 * N) = automorphyFactor 1 γ τ ^ N * φ τ := by
      simpa only [φ, kConstRatio, hdet_inv] using h_ratio
    have hpow4 := congrArg (· ^ 4) h_ratio'
    rw [mul_pow, mul_pow] at hpow4
    have hμ_inv8 : ((μ⁻¹) ^ (2 * N)) ^ 4 = automorphyFactor 4 γ τ ^ N := by
      have h_eq1 : ((μ⁻¹) ^ (2 * N)) ^ 4 = ((μ ^ 8)⁻¹) ^ N := by
        rw [inv_pow, inv_pow, ← pow_mul, show 2 * N * 4 = 8 * N by ring, pow_mul, ← inv_pow]
      rw [h_eq1, eq_inv_of_mul_eq_one_right hμ8, inv_inv]
    obtain ⟨v, hdet_v, -⟩ := exists_unit_of_mem_augThetaLevelGroup P cl e_pol n r hM hγ_r
    have hnorm_real : |(Algebra.norm ℚ (γ.det : F) : ℝ)| = 1 := by
      have hv_sq : Algebra.norm ℤ ((v : 𝓞 F) ^ 2) = 1 := by
        rw [map_pow]; exact Int.isUnit_sq (v.isUnit.map (Algebra.norm ℤ))
      have hq : Algebra.norm ℚ (γ.det : F) = 1 := by
        rw [hdet_v, ← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]
        exact_mod_cast hv_sq
      exact_mod_cast (by rw [hq, abs_one] : |Algebra.norm ℚ (γ.det : F)| = 1)
    have haf4_eq : automorphyFactor 4 γ τ = automorphyFactor 1 γ τ ^ 4 := by
      have hdn1 : detNormFactor 1 γ = 1 := by
        change ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((1 : ℤ) / 2 : ℝ) : ℝ) : ℂ) = 1
        rw [hnorm_real, Real.one_rpow, Complex.ofReal_one]
      have hdn4 : detNormFactor 4 γ = 1 := by
        change ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((4 : ℤ) / 2 : ℝ) : ℝ) : ℂ) = 1
        rw [hnorm_real, Real.one_rpow, Complex.ofReal_one]
      rw [automorphyFactor, automorphyFactor, hdn1, hdn4, one_mul, one_mul, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [← zpow_natCast, ← zpow_mul]; simp
    have haf4_ne : automorphyFactor 4 γ τ ≠ 0 := by
      rw [haf4_eq]
      refine pow_ne_zero 4 ?_
      rw [automorphyFactor, show detNormFactor 1 γ = 1 by
        change ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((1 : ℤ) / 2 : ℝ) : ℝ) : ℂ) = 1
        rw [hnorm_real, Real.one_rpow, Complex.ofReal_one], one_mul]
      exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _)
    rw [hμ_inv8] at hpow4
    have hpow4' : (φ (γ • τ)) ^ 4 * automorphyFactor 4 γ τ ^ N =
        (φ τ) ^ 4 * automorphyFactor 4 γ τ ^ N := by
      calc (φ (γ • τ)) ^ 4 * automorphyFactor 4 γ τ ^ N
          = (automorphyFactor 1 γ τ ^ N) ^ 4 * φ τ ^ 4 := hpow4
        _ = (automorphyFactor 1 γ τ ^ 4) ^ N * φ τ ^ 4 := by
          rw [← pow_mul, ← pow_mul, mul_comm N 4]
        _ = (φ τ) ^ 4 * automorphyFactor 4 γ τ ^ N := by rw [← haf4_eq, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero N haf4_ne) hpow4'
  have hΓ_le : Γ_big ≤ GammaPrincipal P 1 cl := augThetaLevelGroup_le_one P cl e_pol n (r ^ i * r) hM_big
  have hΓ_fin : (Γ_big.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    finiteIndex_augThetaLevelGroup_in_one P cl e_pol n (r ^ i * r) hM_big
  have hgrowth : HasSubpolyGrowth Γ_big := hasSubpolyGrowth_augThetaLevelGroup P cl e_pol n (r ^ i * r) hM_big
  have : FiniteDimensional ℂ (ClassicalSubgroupForms Γ_big 0) := hgrowth.finiteDim 0
  have hmem0 : (fun τ ↦ φ τ ^ 4) ∈ ClassicalSubgroupForms Γ_big 0 :=
    koecher_mem_classicalSubgroupForms_of_finiteIndex hF P cl hΓ_le hΓ_fin hφ4_hol hφ4_inv
  obtain ⟨C₄, hC₄⟩ := exists_eq_const_of_mem_classicalSubgroupForms_zero hmem0
  have hfderiv_zero : ∀ z ∈ halfSpaceSet F, fderivWithin ℂ g_fn (halfSpaceSet F) z = 0 := by
    intro z hz
    have hdiff_z : DifferentiableAt ℂ g_fn z := (hg_an z hz).differentiableAt
    have hfd_pow : HasFDerivAt (fun x ↦ g_fn x ^ 4)
        ((((4 : ℕ) : ℂ) * g_fn z ^ 3) • fderiv ℂ g_fn z) z := by
      simpa only [Nat.add_one_sub_one, nsmul_eq_mul] using hdiff_z.hasFDerivAt.pow 4
    have hev_const : (fun x ↦ g_fn x ^ 4) =ᶠ[𝓝 z] fun _ ↦ C₄ := by
      filter_upwards [isOpen_halfSpaceSet.mem_nhds hz] with x _
      exact congrFun hC₄ (fun w ↦ UpperHalfPlane.ofComplex (x w))
    have hfd_zero : HasFDerivAt (fun x ↦ g_fn x ^ 4) 0 z :=
      (hasFDerivAt_const (𝕜 := ℂ) C₄ z).congr_of_eventuallyEq hev_const
    have hmul_zero := hfd_pow.unique hfd_zero
    have hg_ne : g_fn z ≠ 0 := kConstRatio_ne_zero cl he hn hr hr1 i X e_iso _
    have hcoef_ne : ((4 : ℕ) : ℂ) * g_fn z ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 hg_ne)
    have hf0 : fderiv ℂ g_fn z = 0 := (smul_eq_zero.mp hmul_zero).resolve_left hcoef_ne
    rw [fderivWithin_of_isOpen isOpen_halfSpaceSet hz, hf0]
  have hg_diffOn : DifferentiableOn ℂ g_fn (halfSpaceSet F) :=
    fun z hz ↦ (hg_an z hz).differentiableAt.differentiableWithinAt
  have hconv : Convex ℝ (halfSpaceSet F) := fun x hx y hy a b ha hb hab w ↦ by
    change 0 < (a • x w + b • y w).im
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy w
    · linarith [mul_pos ha_pos (hx w), mul_nonneg hb (hy w).le]
  have hconst_half : ∀ ⦃x⦄, x ∈ halfSpaceSet F → ∀ ⦃y⦄, y ∈ halfSpaceSet F → g_fn x = g_fn y :=
    fun _ hx _ hy ↦ hconv.is_const_of_fderivWithin_eq_zero hg_diffOn hfderiv_zero hx hy
  let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  have hz₀ : z₀ ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
  have hc₀_ne : φ τ₀ ≠ 0 := kConstRatio_ne_zero cl he hn hr hr1 i X e_iso τ₀
  refine ⟨Units.mk0 (φ τ₀) hc₀_ne, fun τ ↦ ?_⟩
  let z : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz : z ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
  have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (z w)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hτ₀_eq : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
  have h_val : φ τ = φ τ₀ := by
    simpa only [g_fn, hτ_eq, hτ₀_eq] using hconst_half hz hz₀
  change ((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.hom).hom.app ⊤
      (hodgeCanPowSection cl he hn hr hr1 i X τ N) =
    (φ τ₀) • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
      (rmThetaNull_isHomogeneousCoords X τ) (2 * N)
  rw [← h_val]
  exact kConstRatio_spec cl he hn hr hr1 i X e_iso τ

end RMKoecherConst

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
