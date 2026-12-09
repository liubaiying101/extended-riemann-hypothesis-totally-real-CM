module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.OrbitCompEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdThetaGeom
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdTensorHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
import Mathlib.Tactic.ByContra

/-!
# Complex-Point Lift and Nonemptiness of Voronoi Minor Locus (`StdThetaLift`)

Constructs `stdThetaLiftPt` lifting `yOrbUnrComplexPt (stdCuspMat • τ)` to `stdThetaOpen` when
`stdThetaZeroFn τ ≠ 0`, proves `landsIn_stdMinorNvOpen_of_ne_zero`, and deduces
`nonempty_stdMinorNvOpen` and `nonempty_stdMinorNvOpenY`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsLocalRing Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section ComplexLiftAndNonempty

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Complex Jacobian determinant series sum at the Voronoi minor `stdVoronoiMinor U c_q`. -/
def stdJacFn (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) : ℂ :=
  let U := mkTrueSetup P p 𝔫; let c_q := stdClass 𝔫 c
  ∑' ν, (rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
    (stdVoronoiMinor U c_q) (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q))).coeff ν *
    eF ν.1 τ

/-- Complex `θ₀` coordinate on class `stdClass 𝔫 c`. -/
def stdThetaZeroFn (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) : ℂ :=
  let U := mkTrueSetup P p 𝔫; let c_q := stdClass 𝔫 c
  rmLevelThetaCoord (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) τ 0 0

def stdAbLiftPt (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    Spec (.of ℂ) ⟶ (yOrbUnrAbOpen (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c)).toScheme :=
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let c₀ := orbitBaseClass 𝔫 o
  IsOpenImmersion.lift (yOrbUnrAbOpen U 𝔫 o).ι
    (yOrbUnrComplexPt U 𝔫 o φO hφO (stdCuspMat P p 𝔫 c • τ)) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      change (yOrbUnrComplexPt U 𝔫 o φO hφO (stdCuspMat P p 𝔫 c • τ) ≫
        yOrbUnrToGlobal U 𝔫 o) w ∈ yOrbAbelianOpenμ U.G 𝔫 c₀
      rw [yOrbUnrComplexPt_toGlobal, ← yOrbAbelianComplexPt_comp_ι U.G 𝔫 c₀]
      exact (yOrbAbelianComplexPt U.G 𝔫 c₀ (stdCuspMat P p 𝔫 c • τ) w).2)

lemma stdAbLiftPt_comp_toGlobal (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let c₀ := orbitBaseClass 𝔫 o
    stdAbLiftPt P p 𝔫 c φO hφO τ ≫ yOrbUnrAbToGlobal U 𝔫 o =
      yOrbAbelianComplexPt U.G 𝔫 c₀ (stdCuspMat P p 𝔫 c • τ) := by
  intro U o c₀
  apply (cancel_mono (yOrbAbelianOpenμ U.G 𝔫 c₀).ι).mp
  dsimp only [stdAbLiftPt]
  rw [Category.assoc, yOrbUnrAbToGlobal_comp_ι, ← Category.assoc, IsOpenImmersion.lift_fac,
    yOrbUnrComplexPt_toGlobal, yOrbAbelianComplexPt_comp_ι]

lemma stdAbLiftPt_comp_uab (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
    let c_q := stdClass 𝔫 c
    stdAbLiftPt P p 𝔫 c φO hφO τ ≫ yOrbUnrAbToUnramified U 𝔫 o (1, q_c) ≫ unramifiedToUab U c_q =
      (U.G.X c_q).ηU τ := by
  intro U o q_c c_q
  rw [yOrbUnrAbToUnramified_comp_uab, ← Category.assoc, stdAbLiftPt_comp_toGlobal,
    yOrbAbelianComplexPt_comp_orbToAbelian, stdCuspMat, ← gl2_mul_smul, mul_inv_cancel, one_smul]

/-- Lift of `yOrbUnrComplexPt (g_std • τ)` to `(stdThetaOpen P p 𝔫 c).toScheme` when `θ₀(τ) ≠ 0`. -/
def stdThetaLiftPt (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) (hθ : stdThetaZeroFn P p 𝔫 c τ ≠ 0) :
    Spec (.of ℂ) ⟶ (stdThetaOpen P p 𝔫 c).toScheme :=
  IsOpenImmersion.lift (stdThetaOpen P p 𝔫 c).ι (stdAbLiftPt P p 𝔫 c φO hφO τ) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    change (stdAbLiftPt P p 𝔫 c φO hφO τ ≫
        yOrbUnrAbToUnramified _ 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c) ≫
        unramifiedToUab _ (stdClass 𝔫 c)) w ∈
      rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) 0
    rw [stdAbLiftPt_comp_uab]
    exact landsIn_rmThetaOpen_of_ne_zero (mkTrueSetup P p 𝔫) (stdClass 𝔫 c) τ hθ trivial)

lemma stdThetaLiftPt_comp_toY (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) (hθ : stdThetaZeroFn P p 𝔫 c τ ≠ 0) :
    stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToY P p 𝔫 c =
      yOrbUnrComplexPt (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c) φO hφO (stdCuspMat P p 𝔫 c • τ) := by
  dsimp only [stdThetaLiftPt, stdThetaToY]
  rw [← Category.assoc, IsOpenImmersion.lift_fac]
  exact IsOpenImmersion.lift_fac _ _ _

lemma stdThetaLiftPt_comp_toGlobAb (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) (hθ : stdThetaZeroFn P p 𝔫 c τ ≠ 0) :
    stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToGlobAb P p 𝔫 c =
      yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c))
        (stdCuspMat P p 𝔫 c • τ) := by
  dsimp only [stdThetaLiftPt, stdThetaToGlobAb]
  rw [← Category.assoc, IsOpenImmersion.lift_fac, stdAbLiftPt_comp_toGlobal]

lemma stdThetaLiftPt_comp_toUab (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) (hθ : stdThetaZeroFn P p 𝔫 c τ ≠ 0) :
    stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToUab P p 𝔫 c =
      ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).ηU τ := by
  dsimp only [stdThetaLiftPt, stdThetaToUab, stdThetaToUnr]
  rw [← Category.assoc, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc,
    stdAbLiftPt_comp_uab]

lemma landsIn_stdMinorNvOpen_of_ne_zero (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) (hθ : stdThetaZeroFn P p 𝔫 c τ ≠ 0)
    (hjac : stdJacFn P p 𝔫 c τ ≠ 0) :
    New.LandsIn (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ) (stdMinorNvOpen P p 𝔫 c) := by
  let U := mkTrueSetup P p 𝔫; let c_q := stdClass 𝔫 c; let X := U.G.X c_q
  let g := Module.finrank ℚ F; let i₃ := stdVoronoiMinor U c_q
  let _ : Fintype (RMLevelIndex (P.t c_q) (U.G.e c_q) (U.G.r c_q * U.G.r c_q * 1)) := U.G.instFin1 c_q
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  have _ : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have _ : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
  have hτ_open : New.LandsIn (X.ηU τ) (rmThetaOpen X 0) :=
    landsIn_rmThetaOpen_of_ne_zero U c_q τ hθ
  have hV_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ (X.ηU τ) ⁻¹ᵁ rmThetaOpen X 0 :=
    ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ_open).ge
  let e_ℂ : (InvertibleSheaf.pullback (X.ηU τ)).obj (rmHodgeLine X) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ (X.ηU τ) ≪≫
      (hodgeLineComplexIso (X.u τ) (rmZeroSectionEq X τ) g (rmCardInfinitePlace F)).symm
  let x_τ : Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj (rmHodgeLine X)).obj, ⊤) :=
    (X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤ hV_le
      (gluedLocalMinor X 0 i₃)
  have hconst_ne : (RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ g *
      (rmThetaDualBasisMatrix (P.t c_q) (U.G.he c_q)).det ≠ 0 := by
    have hcan := stdJacSign_cancel U c_q
    have hpi : twoPiIPow F 1 = (2 * Real.pi * Complex.I : ℂ) ^ g := by
      simp [twoPiIPow, rmCardInfinitePlace F, g]
    rw [hpi] at hcan
    have hne : (stdJacSign U c_q : ℂ) ≠ 0 := (isUnit_stdJacSign U c_q ℂ).ne_zero
    intro h0; apply hne; rw [← hcan, h0, mul_zero]
  have hev_ne : fromUnitSpecℂ (e_ℂ.hom.hom.app ⊤ x_τ) ≠ 0 := by
    have hev1 := fromUnitSpecℂ_hodgeTriv_eq_eval1 X.U_ab.toScheme (rmAbelianScheme X) g
      (rmCardInfinitePlace F) (X.ηU τ) (X.u τ) (rmZeroSectionEq X τ) x_τ
    have hdlog := gluedLocalMinor_complex_eq_dlog X i₃ τ hτ_open hθ
    dsimp only at hdlog
    have hrhs_ne : (RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ g *
        (rmThetaDualBasisMatrix (P.t c_q) (U.G.he c_q)).det * stdJacFn P p 𝔫 c τ ≠ 0 :=
      mul_ne_zero hconst_ne hjac
    intro h0; apply hrhs_ne
    have h0' := hev1.symm.trans h0
    exact hdlog.symm.trans (by rw [h0', mul_zero])
  let z_τ : Γ(Spec (.of ℂ), ⊤) := e_ℂ.hom.hom.app ⊤ x_τ
  have hz_unit : IsUnit z_τ := by
    let eR : Γ(Spec (.of ℂ), ⊤) ≃+* ℂ := (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
    have hne : eR z_τ ≠ 0 := by
      intro h0; apply hev_ne
      erw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
      exact h0
    exact (eR.symm_apply_apply z_τ) ▸ ((isUnit_iff_ne_zero.mpr hne).map eR.symm.toMonoidHom)
  intro w _
  have hnv_X : (X.ηU τ) w ∈ (rmHodgeLine X).obj.nonvanishingLocus (gluedLocalMinor X 0 i₃) := by
    have hbo : w ∈ (Spec (.of ℂ)).basicOpen z_τ := by
      rw [Scheme.basicOpen_of_isUnit _ hz_unit]; trivial
    let e_mod : ((InvertibleSheaf.pullback (X.ηU τ)).obj (rmHodgeLine X)).obj ≅
        𝟙_ (Spec (.of ℂ)).Modules := (ObjectProperty.ι _).mapIso e_ℂ
    have h1 : w ∈ ((InvertibleSheaf.pullback (X.ηU τ)).obj (rmHodgeLine X)).obj.nonvanishingLocus x_τ := by
      rw [← Scheme.Modules.nonvanishingLocus_hom_app e_mod]
      erw [Scheme.Modules.nonvanishingLocus_unit]
      exact hbo
    have h2 := (X.ηU τ).nonvanishingLocus_pullbackSectionsLE hV_le (gluedLocalMinor X 0 i₃)
    erw [h2] at h1
    exact h1.2
  have hnv_W : stdMinorNvOpen P p 𝔫 c =
      (⊤ : (stdThetaOpen P p 𝔫 c).toScheme.Opens) ⊓
        stdThetaToUab P p 𝔫 c ⁻¹ᵁ (rmHodgeLine X).obj.nonvanishingLocus (gluedLocalMinor X 0 i₃) := by
    dsimp only [stdMinorNvOpen, stdMinorSec, RMThetaChartCtx.globalMinor,
      RMChartMinorCtx.pullbackSectionTop]
    erw [Scheme.Modules.nonvanishingLocus_hom_app
      (eqToIso (InvertibleSheaf.pullback_obj_obj (stdThetaToUab P p 𝔫 c) (rmHodgeLine X)).symm),
      (stdThetaToUab P p 𝔫 c).nonvanishingLocus_pullbackSectionsLE]
    rfl
  rw [hnv_W]
  refine ⟨trivial, ?_⟩
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, stdThetaLiftPt_comp_toUab]
  exact hnv_X

lemma stdRawJacDet_complex_ne_zero (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let c_q := stdClass 𝔫 c
    rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
      (stdVoronoiMinor U c_q) (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q)) ≠ 0 := by
  intro U c_q h0
  obtain ⟨φO, hφO⟩ := exists_oUnr_complex_embedding U
  obtain ⟨μ, hμ⟩ := stdVoronoiMinor_rawJacDet_not_mem_span U c_q
  apply hμ
  have hmap : TateCuspData.mapFormalQSeries φO
      (rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
        (stdVoronoiMinor U c_q) (stdZetaO U c_q)) = 0 := by
    rw [rmThetaRawJacDet_map, stdZetaO_map_eq U c_q φO hφO, h0]
  have hc : φO ((rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
      (stdVoronoiMinor U c_q) (stdZetaO U c_q)).coeff μ) = 0 :=
    congrArg (fun q ↦ q.coeff μ) hmap
  rw [(oUnr_hom_injective U φO).eq_iff.mp (hc.trans (map_zero φO).symm)]
  exact Ideal.zero_mem _

lemma nonempty_stdMinorNvOpen (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Nonempty (stdMinorNvOpen P p 𝔫 c) := by
  let U := mkTrueSetup P p 𝔫; let c_q := stdClass 𝔫 c
  obtain ⟨φO, hφO⟩ := exists_oUnr_complex_embedding U
  let M_th := rmThetaQLattice (P.t c_q) (U.G.he c_q).2.1
    (mul_ne_zero (mul_ne_zero (U.G.hr c_q).pos.ne' (U.G.hr c_q).pos.ne') one_ne_zero)
  let _ : IsDomain (FormalQSeries F M_th ℂ) := isDomain_formalQSeries
  let q_θ := rmLevelThetaNullQSeries (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) 0
    (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q))
  let q_j := rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
    (stdVoronoiMinor U c_q) (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q))
  have hprod_ne : q_θ * q_j ≠ 0 :=
    mul_ne_zero (isUnit_rmLevelThetaNullQSeries_zero _ _ _ _ _).ne_zero
      (stdRawJacDet_complex_ne_zero P p 𝔫 c)
  have hconv : IsConvergentQSeries (q_θ * q_j)
      (fun τ ↦ stdThetaZeroFn P p 𝔫 c τ * stdJacFn P p 𝔫 c τ) :=
    hasSum_formalQSeries_mul (isConvergentQSeries_rmLevelThetaNull_zero U c_q)
      (isConvergentQSeries_rmThetaRawJacDet_tsum U c_q (stdVoronoiMinor U c_q))
  have hex : ∃ τ₀ : HilbertHalfSpace F, stdThetaZeroFn P p 𝔫 c τ₀ * stdJacFn P p 𝔫 c τ₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (fun τ ↦ stdThetaZeroFn P p 𝔫 c τ * stdJacFn P p 𝔫 c τ) = 0 := funext hall
    rw [h0] at hconv
    exact hprod_ne (formalQSeries_eq_zero_of_isConvergentQSeries_zero hconv)
  obtain ⟨τ₀, hτ₀⟩ := hex
  exact ⟨⟨stdThetaLiftPt P p 𝔫 c φO hφO τ₀ (left_ne_zero_of_mul hτ₀) (closedPoint ℂ),
    landsIn_stdMinorNvOpen_of_ne_zero P p 𝔫 c φO hφO τ₀
      (left_ne_zero_of_mul hτ₀) (right_ne_zero_of_mul hτ₀) trivial⟩⟩

lemma nonempty_stdMinorNvOpenY (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Nonempty (stdMinorNvOpenY P p 𝔫 c) := by
  obtain ⟨⟨x, hx⟩⟩ := nonempty_stdMinorNvOpen P p 𝔫 c
  exact ⟨⟨stdThetaToY P p 𝔫 c x, x, hx, rfl⟩⟩

end ComplexLiftAndNonempty

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
