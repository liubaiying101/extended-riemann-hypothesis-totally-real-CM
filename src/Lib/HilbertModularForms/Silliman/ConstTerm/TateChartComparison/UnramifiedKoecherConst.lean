module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.KoecherConst
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherHol
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPull
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularLawCZero
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.HolomorphicDivAux
import Lib.HilbertModularForms.Silliman.Rationality.FullLevelPointInvariance
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.LatticeOrbitDet
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Koecher Constant Theorem on `unramifiedCurve U c` (`UnramifiedKoecherConst`)

Proves `exists_const_kConstRatioUnr`: for `2 ≤ [F : ℚ]`, the global holomorphic extension `φ` of
`kConstRatioUnr` satisfies `φ(γ • τ)^4 = φ(τ)^4` under `augThetaLevelGroup` (using
`liftComplexPtBir_unique` + `holomorphic_eq_of_eqOn_ne_zero`), hence `φ` is constant `c₀ : ℂˣ`
on all of `ℍ^F` by Koecher's principle.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section UnramifiedKoecherConst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma thetaNullCanPowSection_smul_of_scale_unr {S : Scheme.{0}} {T : Type}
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
  have h_eq1 : μ • thetaNullFiberBasis π q hθ₁ = thetaNullFiberBasis π q hθ₂ :=
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [smul_sub, sub_eq_zero]; exact h1 :
      (θ₂ s₀) • (μ • thetaNullFiberBasis π q hθ₁ - thetaNullFiberBasis π q hθ₂) = 0)).resolve_left hs₀)
  have h_basis : thetaNullFiberBasis π q hθ₁ = μ⁻¹ • thetaNullFiberBasis π q hθ₂ := by
    rw [← h_eq1, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  dsimp only [thetaNullCanPowSection]
  rw [h_basis, sectionTensorPow_baseSmul_specC, hom_app_smul_specC]

private lemma kConstRatioUnrAt_eq_of_eq (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    {τ₁ τ₂ : HilbertHalfSpace F}
    (hq₁ : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ₁)
    (hq₂ : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ₂)
    (hη : (U.G.X c).ηU τ₁ = (U.G.X c).ηU τ₂)
    {μ : ℂ} (hμ : μ ≠ 0)
    (hscale : ∀ s, rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ₁ s 0 =
      μ * rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ₂ s 0)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z, (transportUniformisation hη ((U.G.X c).u τ₁)).expMap z =
      ((U.G.X c).u τ₂).expMap (Φ z)) :
    let N := unramifiedHodgeThetaExp hg U c
    kConstRatioUnrAt hg U c q_unr τ₁ hq₁ * (μ⁻¹) ^ (2 * N) =
      (Φ.toLinearMap.det)⁻¹ ^ N * kConstRatioUnrAt hg U c q_unr τ₂ hq₂ := by
  let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
  have hr1 : 1 < U.G.r c := by have := U.G.hr3 c; omega
  let e_unr := unramifiedPullbackHodgeThetaIso hg U c
  have aux : ∀ (q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme) (hq₁' : q_unr ≫ unramifiedToUab U c = q₁)
      (hq₂' : q_unr ≫ unramifiedToUab U c = q₂) (hη' : q₁ = q₂)
      (u₁ : Uniformisation ((Over.pullback q₁).obj X.A_U) (RMComplexSpace F))
      (h0₁ : ((rmAbelianScheme X).baseChange q₁).zeroSection = (u₁.expMap 0).left)
      (u₂ : Uniformisation ((Over.pullback q₂).obj X.A_U) (RMComplexSpace F))
      (h0₂ : ((rmAbelianScheme X).baseChange q₂).zeroSection = (u₂.expMap 0).left)
      {θ₁ θ₂ : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) → ℂ}
      (hθ₁ : ((ProjSpace.hyperplaneBundle _).pull (rmThetaNullProj X)).IsHomogeneousCoords q₁ θ₁)
      (hθ₂ : ((ProjSpace.hyperplaneBundle _).pull (rmThetaNullProj X)).IsHomogeneousCoords q₂ θ₂)
      (hscale' : ∀ s, θ₁ s = μ * θ₂ s)
      (hΦ' : ∀ z, (transportUniformisation hη' u₁).expMap z = u₂.expMap (Φ z)),
      letI : New.AddObj ((rmAbelianScheme X).baseChange q₁).toOver := liftAddObjRM X q₁
      letI : New.AddObj ((rmAbelianScheme X).baseChange q₂).toOver := liftAddObjRM X q₂
      let isoU (L : InvertibleSheaf X.U_ab.toScheme) (k : ℕ)
          (q_p : Spec (.of ℂ) ⟶ X.U_ab.toScheme) (hq_p : q_unr ≫ unramifiedToUab U c = q_p) :
          ((InvertibleSheaf.pullback q_p).obj (TauCeti.tensorPow L k)).obj ≅
            ((InvertibleSheaf.pullback q_unr).obj
              (TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj L) k)).obj :=
        eqToIso rfl ≪≫
          (Scheme.Modules.pullbackCongr hq_p).symm.app (TauCeti.tensorPow L k).obj ≪≫
          (Scheme.Modules.pullbackComp q_unr (unramifiedToUab U c)).symm.app (TauCeti.tensorPow L k).obj ≪≫
          (Scheme.Modules.pullback q_unr).mapIso
            ((ObjectProperty.ι _).mapIso (monoidalTensorPowIso (InvertibleSheaf.pullback (unramifiedToUab U c)) L k)) ≪≫
          eqToIso rfl
      let iso₁ := isoU (rmHodgeLine X) N q₁ hq₁' ≪≫
        (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
        (isoU (rmThetaNullLine X) (2 * N) q₁ hq₁').symm
      let iso₂ := isoU (rmHodgeLine X) N q₂ hq₂' ≪≫
        (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
        (isoU (rmThetaNullLine X) (2 * N) q₂ hq₂').symm
      let r₁ := (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₁ (2 * N)
        (iso₁.hom.app ⊤ (hodgeCanPowSectionAt c (U.G.he c) odd_one (U.G.hr c)
          hr1 (U.G.i c) X q₁ u₁ h0₁ N))).choose
      let r₂ := (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj X) q₂ hθ₂ (2 * N)
        (iso₂.hom.app ⊤ (hodgeCanPowSectionAt c (U.G.he c) odd_one (U.G.hr c)
          hr1 (U.G.i c) X q₂ u₂ h0₂ N))).choose
      r₁ * (μ⁻¹) ^ (2 * N) = (Φ.toLinearMap.det)⁻¹ ^ N * r₂ := by
    intro q₁ q₂ hq₁' hq₂' hη' u₁ h0₁ u₂ h0₂ θ₁ θ₂ hθ₁ hθ₂ hscale' hΦ' isoU iso₁ iso₂ r₁ r₂
    subst hη'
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
    let _ : Module ℂ Γ(((InvertibleSheaf.pullback q₁).obj (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    have hcomp_eval := @hodgeLinePowComplexEval_comp F _ _ B _ u₁' u₂' h0₁ h0₂
      (Module.finrank ℚ F) _ (rmCardInfinitePlace F) Φ hΦ' N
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
    have h_can : hodgeCanPowSectionAt c (U.G.he c) odd_one (U.G.hr c) hr1
          (U.G.i c) X q₁ u₁ h0₁ N =
        (Φ.toLinearMap.det)⁻¹ ^ N • hodgeCanPowSectionAt c (U.G.he c) odd_one (U.G.hr c)
          hr1 (U.G.i c) X q₁ u₂ h0₂ N := by
      dsimp only [hodgeCanPowSectionAt]; rw [h_sec_eq, hom_app_smul_specC]; rfl
    have hr₁_spec : iso₁.hom.app ⊤ (hodgeCanPowSectionAt c (U.G.he c) odd_one (U.G.hr c)
          hr1 (U.G.i c) X q₁ u₁ h0₁ N) =
        r₁ • thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₁ (2 * N) :=
      (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₁ (2 * N) _).choose_spec.1
    have hr₂_spec : iso₂.hom.app ⊤ (hodgeCanPowSectionAt c (U.G.he c) odd_one (U.G.hr c)
          hr1 (U.G.i c) X q₁ u₂ h0₂ N) =
        r₂ • thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₂ (2 * N) :=
      (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₂ (2 * N) _).choose_spec.1
    have h1 : (r₁ * (μ⁻¹) ^ (2 * N)) • thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₂ (2 * N) =
        ((Φ.toLinearMap.det)⁻¹ ^ N * r₂) • thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₂ (2 * N) := by
      erw [← smul_smul, ← thetaNullCanPowSection_smul_of_scale_unr (rmThetaNullProj X) q₁ hθ₁ hθ₂ hμ hscale' (2 * N),
        ← hr₁_spec, h_can, hom_app_smul_specC, show iso₁ = iso₂ from rfl, hr₂_spec, smul_smul]
    have h1_sub : ((r₁ * (μ⁻¹) ^ (2 * N)) - ((Φ.toLinearMap.det)⁻¹ ^ N * r₂)) •
        thetaNullCanPowSection (rmThetaNullProj X) q₁ hθ₂ (2 * N) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1_sub).resolve_right
      (thetaNullCanPowSection_ne_zero _ _ _ _))
  exact aux (X.ηU τ₁) (X.ηU τ₂) hq₁ hq₂ hη (X.u τ₁) (rmZeroSectionEq X τ₁) (X.u τ₂)
    (rmZeroSectionEq X τ₂) (rmThetaNull_isHomogeneousCoords X τ₁) (rmThetaNull_isHomogeneousCoords X τ₂) hscale hΦ

omit [NumberField.IsTotallyReal F] in
private lemma augThetaLevelGroup_pow_le_unr (cl : NarrowClassGroup F) (e_pol : F) {n r i : ℕ}
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e_pol ≠ 0)
    (hM_big : 8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree (P.t cl) e_pol ≠ 0) :
    augThetaLevelGroup P cl e_pol n (r ^ i * r) hM_big ≤
      augThetaLevelGroup P cl e_pol n r hM := by
  intro γ ⟨hrm, hgp⟩
  refine ⟨rmThetaCongSubgroup_pow_le (P.t cl) e_pol n r i hrm, ?_⟩
  obtain ⟨hGL, ha, ha1, hb, hc, hd, hd1, hdet⟩ :=
    (mem_GammaPrincipal_iff P (natIdeal F hM_big) cl).mp hgp
  have hle : ((natIdeal F hM_big).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) := by
    intro x hx; rw [FractionalIdeal.mem_coeIdeal] at hx ⊢
    obtain ⟨t, ht, rfl⟩ := hx; refine ⟨t, Ideal.span_le.mpr ?_ ht, rfl⟩
    rintro _ rfl; refine Ideal.mem_span_singleton.mpr ⟨((r ^ i * r ^ i : ℕ) : 𝓞 F), ?_⟩
    push_cast; ring
  have hmul {J : FractionalIdeal (𝓞 F)⁰ F} {y : F}
      (hy : y ∈ J * ((natIdeal F hM_big).1 : FractionalIdeal (𝓞 F)⁰ F)) :
      y ∈ J * ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (by gcongr : J * ((natIdeal F hM_big).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      J * ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F)) hy
  exact (mem_GammaPrincipal_iff P (natIdeal F hM) cl).mpr
    ⟨hGL, ha, hle ha1, hmul hb, hmul hc, hd, hle hd1, hdet⟩

theorem exists_const_kConstRatioUnr (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
    let e_unr := unramifiedPullbackHodgeThetaIso hg U c
    ∃ c₀ : ℂˣ, ∀ (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0),
      let q_unr := liftComplexPtBir U c B φO hφO τ hτ
      let iso_unr := unramifiedPullPowIso U c (rmHodgeLine X) N q_unr
          (liftComplexPtBir_comp_uab U c B φO hφO τ hτ) ≪≫
        (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
        (unramifiedPullPowIso U c (rmThetaNullLine X) (2 * N) q_unr
          (liftComplexPtBir_comp_uab U c B φO hφO τ hτ)).symm
      letI : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
          (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
      iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega) (U.G.i c) X τ N) =
        (c₀ : ℂ) • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ) (rmThetaNull_isHomogeneousCoords X τ) (2 * N) := by
  let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
  obtain ⟨φ, hφ_hol, hφ_eq⟩ := exists_holomorphic_kConstRatioUnr hg U c B φO hφO
  let H : HilbertHalfSpace F → ℂ := fun τ ↦ B.H_bir (fun w ↦ (τ w : ℂ))
  have hH : IsHolomorphic H := fun z hz ↦ by
    have hev : (fun x ↦ B.H_bir x) =ᶠ[𝓝 z] HalfPlaneFn H :=
      Filter.eventually_of_mem (isOpen_halfSpaceSet.mem_nhds hz) fun x hx ↦ by
        change B.H_bir x = B.H_bir (fun w ↦ ((UpperHalfPlane.ofComplex (x w) : UpperHalfPlane) : ℂ))
        congr 1; funext w; exact congrArg (fun u : UpperHalfPlane ↦ (u : ℂ)) (UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)).symm
    exact ((B.hH_an z hz).congr hev).differentiableAt.differentiableWithinAt
  have hH_ne : ∃ τ₀, H τ₀ ≠ 0 := ⟨X.τ₀, B.hH_τ₀⟩
  have hpol_ne : polDegree (P.t c) (U.G.e c) ≠ 0 := (odd_polDegree_of_isOddPolChoice (U.G.he c)).pos.ne'
  have hM : 8 * (U.G.r c * U.G.r c * 1) * polDegree (P.t c) (U.G.e c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (U.G.hr c).pos.ne' (U.G.hr c).pos.ne') one_ne_zero)) hpol_ne
  have hr_big : Odd (U.G.r c ^ U.G.i c * U.G.r c) := (U.G.hr c).pow.mul (U.G.hr c)
  have hM_big : 8 * ((U.G.r c ^ U.G.i c * U.G.r c) * (U.G.r c ^ U.G.i c * U.G.r c) * 1) * polDegree (P.t c) (U.G.e c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hr_big.pos.ne' hr_big.pos.ne') one_ne_zero)) hpol_ne
  let Γ_big := augThetaLevelGroup P c (U.G.e c) 1 (U.G.r c ^ U.G.i c * U.G.r c) hM_big
  have hφ4_hol : IsHolomorphic (fun τ ↦ φ τ ^ 4) := hφ_hol.pow 4
  have hφ4_inv : ∀ γ ∈ Γ_big, slash 0 γ (fun τ ↦ φ τ ^ 4) = fun τ ↦ φ τ ^ 4 := by
    intro γ hγ
    have hγ_r : γ ∈ augThetaLevelGroup P c (U.G.e c) 1 (U.G.r c) hM :=
      augThetaLevelGroup_pow_le_unr c (U.G.e c) hM hM_big hγ
    have hγ_GL : γ ∈ GL2Plus F := ((mem_GammaPrincipal_iff P (natIdeal F hM) c).mp hγ_r.2).1
    let H_γ : HilbertHalfSpace F → ℂ := fun τ ↦ H (γ • τ)
    have hH_γ : IsHolomorphic H_γ := by
      have h_eq : H_γ = slash 0 γ H := funext fun τ ↦ by
        simp [H_γ, slash, automorphyFactor, detNormFactor]
      rw [h_eq]; exact hH.slash 0 hγ_GL
    have hHH_hol : IsHolomorphic (fun τ ↦ H τ * H_γ τ) := hH.mul hH_γ
    have hHH_ne : ∃ τ₁, H τ₁ * H_γ τ₁ ≠ 0 := by
      let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      have h1 : (⟨H, hH⟩ : HolomorphicHalfSpaceRing F) ≠ 0 := fun h0 ↦
        B.hH_τ₀ (congrArg (fun x : HolomorphicHalfSpaceRing F ↦ x.1 X.τ₀) h0)
      have h2 : (⟨H_γ, hH_γ⟩ : HolomorphicHalfSpaceRing F) ≠ 0 := fun h0 ↦
        B.hH_τ₀ <| by
          have := congrArg (fun x : HolomorphicHalfSpaceRing F ↦ x.1 (γ⁻¹ • X.τ₀)) h0
          simpa [H_γ, smul_smul, inv_mul_cancel, one_smul] using this
      have h12 : (⟨H, hH⟩ : HolomorphicHalfSpaceRing F) * ⟨H_γ, hH_γ⟩ ≠ 0 := mul_ne_zero h1 h2
      by_contra hnone; push Not at hnone
      exact h12 (Subtype.ext (funext hnone))
    have h_eq_dense : ∀ τ, H τ * H_γ τ ≠ 0 → slash 0 γ (fun τ ↦ φ τ ^ 4) τ = φ τ ^ 4 := by
      intro τ hτ_ne
      have hτ_bir : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0 := left_ne_zero_of_mul hτ_ne
      have hγτ_bir : B.H_bir (fun w ↦ ((γ • τ) w : ℂ)) ≠ 0 := right_ne_zero_of_mul hτ_ne
      have hC_pt : (U.G.C c).point (γ • τ) = (U.G.C c).point τ :=
        rmLevelClosure_point_smul (U.G.C c) hγ.1 τ
      have hη : X.ηU (γ • τ) = X.ηU τ :=
        (cancel_mono X.U_ab.ι).mp <| by rw [X.ηU_eq, X.ηU_eq, hC_pt]
      have hq_same : liftComplexPtBir U c B φO hφO (γ • τ) hγτ_bir =
          liftComplexPtBir U c B φO hφO τ hτ_bir :=
        liftComplexPtBir_unique U c B φO hφO hτ_bir _
          ((liftComplexPtBir_comp_uab U c B φO hφO (γ • τ) hγτ_bir).trans hη)
          (liftComplexPtBir_comp_base U c B φO hφO (γ • τ) hγτ_bir)
      obtain ⟨Φ, hΦ_exp, -⟩ := exists_equiv_of_transported_uniformisation P c X hη
      have h_af := automorphyFactor_mul_det_eq_one_of_ηU_eq P c (U.G.he c) odd_one (U.G.hr c)
        (by have := U.G.hr3 c; omega) (U.G.i c) hM X hγ_r hη Φ hΦ_exp 1
      simp only [Int.ofNat_one, pow_one] at h_af
      obtain ⟨μ, hμ_ne, hμ8, hμ_th⟩ := rmThetaAb_exists_uniform_mul (U.G.he c) odd_one (U.G.hr c)
        (by have := U.G.hr3 c; omega) hγ_r.1 τ
      have hscale : ∀ s, rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (γ • τ) s 0 =
          μ * rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ s 0 := by
        intro s
        obtain ⟨C_s, a, b, ha, hb, hC_s⟩ :=
          rmLevelThetaCoord_eq_const_mul_rmThetaAb (P.t c) (U.G.he c) one_ne_zero
            (U.G.hr c).pos.ne' s
        rw [hC_s (γ • τ), hC_s τ, hμ_th ha hb]; ring
      have h_ratio := kConstRatioUnrAt_eq_of_eq hg U c
        (liftComplexPtBir U c B φO hφO τ hτ_bir)
        (by rw [← hq_same]; exact liftComplexPtBir_comp_uab U c B φO hφO (γ • τ) hγτ_bir)
        (liftComplexPtBir_comp_uab U c B φO hφO τ hτ_bir) hη hμ_ne hscale Φ hΦ_exp
      have hdet_inv : (Φ.toLinearMap.det)⁻¹ = automorphyFactor 1 γ τ :=
        (eq_inv_of_mul_eq_one_left h_af).symm
      change automorphyFactor 0 γ τ * (φ (γ • τ) ^ 4) = φ τ ^ 4
      have haf0 : automorphyFactor 0 γ τ = 1 := by simp [automorphyFactor, detNormFactor]
      rw [haf0, one_mul]
      have h_ratio' : φ (γ • τ) * (μ⁻¹) ^ (2 * N) = automorphyFactor 1 γ τ ^ N * φ τ := by
        rw [hφ_eq (γ • τ) hγτ_bir, hφ_eq τ hτ_bir]
        simpa only [kConstRatioUnr, hdet_inv, hq_same] using h_ratio
      have hpow4 := congrArg (· ^ 4) h_ratio'
      rw [mul_pow, mul_pow] at hpow4
      have hμ_inv8 : ((μ⁻¹) ^ (2 * N)) ^ 4 = automorphyFactor 4 γ τ ^ N := by
        have h_eq1 : ((μ⁻¹) ^ (2 * N)) ^ 4 = ((μ ^ 8)⁻¹) ^ N := by
          rw [inv_pow, inv_pow, ← pow_mul, show 2 * N * 4 = 8 * N by ring, pow_mul, ← inv_pow]
        rw [h_eq1, eq_inv_of_mul_eq_one_right hμ8, inv_inv]
      obtain ⟨v, hdet_v, -⟩ := exists_unit_of_mem_augThetaLevelGroup P c (U.G.e c) 1 (U.G.r c) hM hγ_r
      have hnorm_real : |(Algebra.norm ℚ (γ.det : F) : ℝ)| = 1 := by
        have hv_sq : Algebra.norm ℤ ((v : 𝓞 F) ^ 2) = 1 := by
          rw [map_pow]; exact Int.isUnit_sq (v.isUnit.map (Algebra.norm ℤ))
        have hq : Algebra.norm ℚ (γ.det : F) = 1 := by
          rw [hdet_v, ← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]
          exact_mod_cast hv_sq
        exact_mod_cast (by rw [hq, abs_one] : |Algebra.norm ℚ (γ.det : F)| = 1)
      have hdn (k : ℤ) : detNormFactor k γ = 1 := by
        change ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) = 1
        rw [hnorm_real, Real.one_rpow, Complex.ofReal_one]
      have haf4_eq : automorphyFactor 4 γ τ = automorphyFactor 1 γ τ ^ 4 := by
        rw [automorphyFactor, automorphyFactor, hdn 1, hdn 4, one_mul, one_mul, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [← zpow_natCast, ← zpow_mul]; simp
      have haf4_ne : automorphyFactor 4 γ τ ≠ 0 := by
        rw [haf4_eq]; refine pow_ne_zero 4 ?_
        rw [automorphyFactor, hdn 1, one_mul]
        exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _)
      rw [hμ_inv8] at hpow4
      have hpow4' : (φ (γ • τ)) ^ 4 * automorphyFactor 4 γ τ ^ N = (φ τ) ^ 4 * automorphyFactor 4 γ τ ^ N := by
        calc (φ (γ • τ)) ^ 4 * automorphyFactor 4 γ τ ^ N = (automorphyFactor 1 γ τ ^ N) ^ 4 * φ τ ^ 4 := hpow4
          _ = (automorphyFactor 1 γ τ ^ 4) ^ N * φ τ ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm N 4]
          _ = (φ τ) ^ 4 * automorphyFactor 4 γ τ ^ N := by rw [← haf4_eq, mul_comm]
      exact mul_right_cancel₀ (pow_ne_zero N haf4_ne) hpow4'
    exact holomorphic_eq_of_eqOn_ne_zero hHH_hol hHH_ne (hφ4_hol.slash 0 hγ_GL) hφ4_hol h_eq_dense
  have hΓ_le : Γ_big ≤ GammaPrincipal P 1 c := augThetaLevelGroup_le_one P c (U.G.e c) 1 (U.G.r c ^ U.G.i c * U.G.r c) hM_big
  have hΓ_fin : (Γ_big.subgroupOf (GammaPrincipal P 1 c)).FiniteIndex := finiteIndex_augThetaLevelGroup_in_one P c (U.G.e c) 1 (U.G.r c ^ U.G.i c * U.G.r c) hM_big
  have hgrowth : HasSubpolyGrowth Γ_big := hasSubpolyGrowth_augThetaLevelGroup P c (U.G.e c) 1 (U.G.r c ^ U.G.i c * U.G.r c) hM_big
  have : FiniteDimensional ℂ (ClassicalSubgroupForms Γ_big 0) := hgrowth.finiteDim 0
  have hmem0 : (fun τ ↦ φ τ ^ 4) ∈ ClassicalSubgroupForms Γ_big 0 :=
    koecher_mem_classicalSubgroupForms_of_finiteIndex hg P c hΓ_le hΓ_fin hφ4_hol hφ4_inv
  obtain ⟨C₄, hC₄⟩ := exists_eq_const_of_mem_classicalSubgroupForms_zero hmem0
  let g_fn : (InfinitePlace F → ℂ) → ℂ := HalfPlaneFn φ
  have hdiff_pt : ∀ z ∈ halfSpaceSet F, DifferentiableAt ℂ g_fn z := fun z hz ↦
    (hφ_hol z hz).differentiableAt (isOpen_halfSpaceSet.mem_nhds hz)
  have hφ_ne_all : ∀ τ : HilbertHalfSpace F, φ τ ≠ 0 := fun τ h0 ↦
    pow_ne_zero 4 (by rw [hφ_eq X.τ₀ B.hH_τ₀]; exact kConstRatioUnrAt_ne_zero hg U c _ _ _)
      ((congrFun hC₄ X.τ₀).trans (by rw [← congrFun hC₄ τ, h0, zero_pow (by norm_num)]))
  have hfderiv_zero : ∀ z ∈ halfSpaceSet F, fderivWithin ℂ g_fn (halfSpaceSet F) z = 0 := fun z hz ↦ by
    have hfd_pow : HasFDerivAt (fun x ↦ g_fn x ^ 4)
        ((((4 : ℕ) : ℂ) * g_fn z ^ 3) • fderiv ℂ g_fn z) z := by
      simpa only [Nat.add_one_sub_one, nsmul_eq_mul] using (hdiff_pt z hz).hasFDerivAt.pow 4
    have hfd_zero : HasFDerivAt (fun x ↦ g_fn x ^ 4) 0 z :=
      (hasFDerivAt_const (𝕜 := ℂ) C₄ z).congr_of_eventuallyEq <| by
        filter_upwards [isOpen_halfSpaceSet.mem_nhds hz] with x _; exact congrFun hC₄ _
    have hf0 := (smul_eq_zero.mp (hfd_pow.unique hfd_zero)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 (hφ_ne_all _)))
    rw [fderivWithin_of_isOpen isOpen_halfSpaceSet hz, hf0]
  have hconv : Convex ℝ (halfSpaceSet F) := fun x hx y hy a b ha hb hab w ↦ by
    change 0 < (a • x w + b • y w).im
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy w
    · linarith [mul_pos ha_pos (hx w), mul_nonneg hb (hy w).le]
  have hconst_half : ∀ ⦃x⦄, x ∈ halfSpaceSet F → ∀ ⦃y⦄, y ∈ halfSpaceSet F → g_fn x = g_fn y :=
    fun _ hx _ hy ↦ hconv.is_const_of_fderivWithin_eq_zero hφ_hol hfderiv_zero hx hy
  refine ⟨Units.mk0 (φ X.τ₀) (hφ_ne_all X.τ₀), fun τ hτ ↦ ?_⟩
  have h_val : φ τ = φ X.τ₀ := by
    simpa only [g_fn, HalfPlaneFn, UpperHalfPlane.ofComplex_apply_of_im_pos (τ _).im_pos,
      UpperHalfPlane.ofComplex_apply_of_im_pos (X.τ₀ _).im_pos] using
      hconst_half (fun w ↦ (τ w).im_pos) (fun w ↦ (X.τ₀ w).im_pos)
  rw [show ((Units.mk0 (φ X.τ₀) (hφ_ne_all X.τ₀) : ℂˣ) : ℂ) = φ τ from h_val.symm, hφ_eq τ hτ]
  exact kConstRatioUnrAt_spec hg U c _ τ _

end UnramifiedKoecherConst

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
