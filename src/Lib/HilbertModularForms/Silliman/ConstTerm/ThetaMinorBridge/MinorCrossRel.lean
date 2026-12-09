module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinor
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRel
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinorTubeQSeries
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelLemmas
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Mathlib.Tactic.LinearCombination

/-!
# Affine-Chart Cross-Relations for Theta Minor `q`-Series

Provides `exists_minor_cross_rel_qSeries`: clears denominators on an affine cusp chart `W_Y` to
obtain `O_unr`-integral `q`-series cross-relations `mapO b * f m = mapO a * f i₂` (`b ≠ 0`) for
every minor tuple `m`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section CrossRel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Coefficientwise injectivity of `TateCuspData.mapFormalQSeries`. -/
lemma mapFormalQSeries_injective_optc {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (TateCuspData.mapFormalQSeries (M := M) f) :=
  fun _ _ h ↦ FormalQSeries.ext (funext fun ν ↦ hf (congrArg (fun q ↦ q.coeff ν) h))

private lemma fiber_minor_rel_zero
    {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
    {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    {Y : Scheme.{0}} {W_Y U_Y : Y.Opens} (p_ab : U_Y.toScheme ⟶ X.U_ab.toScheme)
    {f₀ b_m : Γ(Y, W_Y)} {p_m : ℕ}
    {i₂ m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)}
    (hU₀_VU : U_Y.ι ⁻¹ᵁ Y.basicOpen f₀ ≤ p_ab ⁻¹ᵁ rmThetaOpen X m₀)
    (hres_eq :
      let L_U := (Scheme.Modules.pullback p_ab).obj (rmHodgeLine X).obj
      let V_U := p_ab ⁻¹ᵁ rmThetaOpen X m₀
      let U₀_Y := U_Y.ι ⁻¹ᵁ Y.basicOpen f₀
      let hU₀_WY : U₀_Y ≤ U_Y.ι ⁻¹ᵁ W_Y := U_Y.ι.preimage_mono (Y.basicOpen_le f₀)
      let s_U (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :=
        p_ab.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X m₀) V_U le_rfl
          (gluedLocalMinor X m₀ m')
      (U_Y.ι.appLE W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) •
          L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m) =
        (U_Y.ι.appLE W_Y U₀_Y hU₀_WY).hom b_m •
          L_U.presheaf.map (homOfLE hU₀_VU).op (s_U i₂))
    (qY : Spec (.of ℂ) ⟶ U_Y.toScheme) (τ' : HilbertHalfSpace F)
    (hq_eq : qY ≫ p_ab = X.ηU τ')
    (hW_τ : New.LandsIn (qY ≫ U_Y.ι) W_Y)
    (hτm : New.LandsIn (X.ηU τ') (rmThetaOpen X m₀)) (coeff : ℂ) :
    let det_fn (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) : ℂ :=
      (RMChartMinorCtx.rmCoordSign F : ℂ) *
        (coeff * Matrix.det (Matrix.of fun (a b : Fin (Module.finrank ℚ F)) ↦
          fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ' (m' b) z /
            rmLevelThetaCoord (P.t cl) e_pol n r τ' m₀ z) 0 (Pi.single (rmPlaceEquiv F a) 1)))
    ofSection f₀ (.of ℂ) (qY ≫ U_Y.ι) *
        (ofSection f₀ (.of ℂ) (qY ≫ U_Y.ι) ^ p_m * det_fn m -
          ofSection b_m (.of ℂ) (qY ≫ U_Y.ι) * det_fn i₂) = 0 := by
  intro det_fn
  by_cases hf0 : ofSection f₀ (.of ℂ) (qY ≫ U_Y.ι) = 0
  · simp [hf0]
  · let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ')).toOver := liftAddObjRM X (X.ηU τ')
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ')
    let L_X := (rmHodgeLine X).obj
    let L_U := (Scheme.Modules.pullback p_ab).obj L_X
    let V_U := p_ab ⁻¹ᵁ rmThetaOpen X m₀
    let U₀_Y := U_Y.ι ⁻¹ᵁ Y.basicOpen f₀
    have hU₀_WY : U₀_Y ≤ U_Y.ι ⁻¹ᵁ W_Y := U_Y.ι.preimage_mono (Y.basicOpen_le f₀)
    let s_U (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :=
      p_ab.pullbackSectionsLE L_X (rmThetaOpen X m₀) V_U le_rfl (gluedLocalMinor X m₀ m')
    have hqU₀ : New.LandsIn qY U₀_Y := fun pt hpt ↦ by
      show U_Y.ι (qY pt) ∈ Y.basicOpen f₀
      rw [← Scheme.Hom.comp_apply]
      exact mem_basicOpen_of_ofSection_ne_zero_theta (qY ≫ U_Y.ι) hW_τ hf0 hpt
    have hqU₀_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ qY ⁻¹ᵁ U₀_Y :=
      ((landsIn_iff_preimage_eq_top qY U₀_Y).mp hqU₀).ge
    have hqθ_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ X.ηU τ' ⁻¹ᵁ rmThetaOpen X m₀ :=
      ((landsIn_iff_preimage_eq_top (X.ηU τ') (rmThetaOpen X m₀)).mp hτm).ge
    let e_ℂ : (Scheme.Modules.pullback qY).obj L_U ≅ (Scheme.Modules.pullback (X.ηU τ')).obj L_X :=
      (Scheme.Modules.pullbackComp qY p_ab).app L_X ≪≫
        eqToIso (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj L_X) hq_eq)
    let _ : Module ℂ Γ((Scheme.Modules.pullback (X.ηU τ')).obj L_X, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    have h_pb_smul (x : Γ(Y, W_Y)) (m') :
        e_ℂ.hom.app ⊤ (qY.pullbackSectionsLE L_U U₀_Y ⊤ hqU₀_top
            ((U_Y.ι.appLE W_Y U₀_Y hU₀_WY).hom x • L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m'))) =
          ofSection x (.of ℂ) (qY ≫ U_Y.ι) •
            (X.ηU τ').pullbackSectionsLE L_X (rmThetaOpen X m₀) ⊤ hqθ_top (gluedLocalMinor X m₀ m') := by
      rw [pullbackSectionsLE_smul_ofSection, ofSection_appLE_comp_eq U_Y.ι qY hU₀_WY hqU₀ x,
        hom_app_smul_specC,
        complexChartPullbackIso_app_sU X qY (X.ηU τ') hq_eq m₀ hU₀_VU hqU₀_top hqθ_top m']
    have hsec := congrArg (fun z ↦ e_ℂ.hom.app ⊤ (qY.pullbackSectionsLE L_U U₀_Y ⊤ hqU₀_top z)) hres_eq
    rw [h_pb_smul (f₀ ^ p_m) m, h_pb_smul b_m i₂] at hsec
    let φ : (Scheme.Modules.pullback (X.ηU τ')).obj L_X ⟶
        (hodgeLinePow ℂ ((rmAbelianScheme X).baseChange (X.ηU τ')) (Module.finrank ℚ F) 1).obj :=
      (globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
          (Module.finrank ℚ F) ℂ (X.ηU τ')).hom ≫
        (ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ')) (Module.finrank ℚ F))).inv.hom
    have hmap := congrArg (fun sec : Γ((Scheme.Modules.pullback (X.ηU τ')).obj L_X, ⊤) ↦
      hodgeLinePowComplexEval (X.u τ') (rmZeroSectionEq X τ') (Module.finrank ℚ F)
        (rmCardInfinitePlace F) 1 (φ.app ⊤ sec)) hsec
    rw [hodgeLinePowComplexEval_pullback_smul (X.u τ') (rmZeroSectionEq X τ') _ _ φ,
      hodgeLinePowComplexEval_pullback_smul (X.u τ') (rmZeroSectionEq X τ') _ _ φ] at hmap
    have hev (m') : hodgeLinePowComplexEval (X.u τ') (rmZeroSectionEq X τ') (Module.finrank ℚ F)
        (rmCardInfinitePlace F) 1 (φ.app ⊤
          ((X.ηU τ').pullbackSectionsLE L_X (rmThetaOpen X m₀) ⊤ hqθ_top (gluedLocalMinor X m₀ m'))) =
        (RMChartMinorCtx.rmCoordSign F : ℂ) * Matrix.det (Matrix.of fun a b ↦
          fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ' (m' b) z /
            rmLevelThetaCoord (P.t cl) e_pol n r τ' m₀ z) 0 (Pi.single (rmPlaceEquiv F a) 1)) :=
      hodgeLinePowComplexEval_gluedLocalMinor X m₀ m' τ' hτm
    have hf_pow : ofSection (f₀ ^ p_m) (.of ℂ) (qY ≫ U_Y.ι) = ofSection f₀ (.of ℂ) (qY ≫ U_Y.ι) ^ p_m := by
      rw [ofSection_eq hW_τ, ofSection_eq hW_τ, map_pow]
    rw [hf_pow, hev m, hev i₂] at hmap
    dsimp only [det_fn]
    linear_combination ofSection f₀ (.of ℂ) (qY ≫ U_Y.ι) * coeff * hmap

/-- Clears denominators on an affine cusp chart `W_Y` to produce `O_unr`-integral `q`-series
cross-relations `mapO b * f m = mapO a * f i₂` (`b ≠ 0`) for every minor `m`. -/
lemma exists_minor_cross_rel_qSeries
    (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    (φ_unr : O_unr →+* ℂ) (hφ_inj : Function.Injective φ_unr)
    (γ' : GL (Fin 2) F)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (M.X cl).U_ab.toScheme}
    (ctx : RMThetaChartCtx (M.X cl) ι_f) (hm₀ : ctx.m₀ = 0)
    {Y : Scheme.{0}} {W_Y U_Y : Y.Opens} (hW_Y : IsAffineOpen W_Y)
    (p_ab : U_Y.toScheme ⟶ (M.X cl).U_ab.toScheme)
    (ι_Y : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ U_Y.toScheme)
    (hι_Y : ι_Y ≫ p_ab = ι_f) (hι_WY : New.LandsIn (ι_Y ≫ U_Y.ι) W_Y)
    (qExp_Y : Γ(Y, W_Y) →+* FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
    (hq_pull_Y : ∀ f : Γ(Y, W_Y),
      ((ι_Y ≫ U_Y.ι).appLE W_Y ⊤ ((landsIn_iff_preimage_eq_top_gen _ _).mp hι_WY).ge).hom f =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (qExp_Y f))
    (q_Y : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U_Y.toScheme))
    (hq_ab : ∀ τ, q_Y τ ≫ p_ab = (M.X cl).ηU (γ' • τ))
    (hq_eval_Y : ∀ f : Γ(Y, W_Y), ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      New.LandsIn (q_Y τ ≫ U_Y.ι) W_Y ∧
        QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (qExp_Y f).1.1) τ
          (ofSection f (.of ℂ) (q_Y τ ≫ U_Y.ι)))
    (hlands : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      New.LandsIn ((M.X cl).ηU (γ' • τ)) (rmThetaOpen (M.X cl) 0))
    (f : (Fin (Module.finrank ℚ F) → OrbitT M cl) → FormalQSeries F M_hi ℂ)
    (hf_eval : ∀ m, ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      QSeriesEvalP3 (f m) τ (thetaMinorAnalyticFn M cl γ' m τ))
    (η : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme)
    (i₂ : Fin (Module.finrank ℚ F) → OrbitT M cl)
    (hgen₂ : η ∈ ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (M.X cl))).obj.nonvanishingLocus
      (ctx.globalMinor i₂))
    (m : Fin (Module.finrank ℚ F) → OrbitT M cl) :
    ∃ (a b : FormalQSeries F M_hi O_unr), b ≠ 0 ∧
      TateCuspData.mapFormalQSeries φ_unr b * f m =
        TateCuspData.mapFormalQSeries φ_unr a * f i₂ := by
  let X := M.X cl
  let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  let U_f := (formalPunctured T I).toScheme
  let : IsDomain (FormalQSeries F M_hi O_unr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_hi ℂ) := isDomain_formalQSeries
  let L_X := (rmHodgeLine X).obj
  let L_U := (Scheme.Modules.pullback p_ab).obj L_X
  let V_U : U_Y.toScheme.Opens := p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀
  let s_U (m' : Fin (Module.finrank ℚ F) → OrbitT M cl) : Γ(L_U, V_U) :=
    p_ab.pullbackSectionsLE L_X (rmThetaOpen X ctx.m₀) V_U le_rfl (gluedLocalMinor X ctx.m₀ m')
  have hι_VU : ⊤ ≤ ι_Y ⁻¹ᵁ V_U := by
    have : ι_Y ⁻¹ᵁ V_U = ι_f ⁻¹ᵁ rmThetaOpen X ctx.m₀ := by
      rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ rmThetaOpen X ctx.m₀) hι_Y
    rw [this]; exact ctx.htop_Dθ
  have hη_loc₂ : ι_Y η ∈ L_U.nonvanishingLocus (s_U i₂) := by
    have h1 := hgen₂
    rw [← Scheme.Modules.nonvanishingLocus_hom_app (cuspChartPullbackIso hι_Y (rmHodgeLine X)),
      cuspChartPullbackIso_globalMinor X hι_Y ctx hι_VU i₂,
      ι_Y.nonvanishingLocus_pullbackSectionsLE hι_VU (s_U i₂)] at h1
    exact h1.2
  let V_nv : Y.Opens := ⟨U_Y.ι '' (L_U.nonvanishingLocus (s_U i₂) : Set U_Y.toScheme),
    (inferInstance : IsOpenImmersion U_Y.ι).base_open.isOpenMap _ (L_U.nonvanishingLocus (s_U i₂)).isOpen⟩
  let x_nv : V_nv := ⟨U_Y.ι (ι_Y η), ⟨ι_Y η, hη_loc₂, rfl⟩⟩
  obtain ⟨f₀, hf₀_le, hη_f₀⟩ := hW_Y.exists_basicOpen_le x_nv (hι_WY (Set.mem_univ η))
  let U₀_Y : U_Y.toScheme.Opens := U_Y.ι ⁻¹ᵁ Y.basicOpen f₀
  have hU₀_nv : U₀_Y ≤ L_U.nonvanishingLocus (s_U i₂) := fun x hx ↦ by
    obtain ⟨z, hz, hzx⟩ := hf₀_le hx
    exact ((inferInstance : IsOpenImmersion U_Y.ι).base_open.injective hzx) ▸ hz
  have hU₀_VU : U₀_Y ≤ V_U := hU₀_nv.trans (L_U.nonvanishingLocus_le _)
  have hU₀_WY : U₀_Y ≤ U_Y.ι ⁻¹ᵁ W_Y := U_Y.ι.preimage_mono (Y.basicOpen_le f₀)
  have hf₀_range : Y.basicOpen f₀ ≤ U_Y.ι.opensRange := fun _ h ↦ by
    obtain ⟨z, _, hz⟩ := hf₀_le h; exact ⟨z, hz⟩
  have hU₀_nv' : U₀_Y ≤ L_U.nonvanishingLocus (L_U.presheaf.map (homOfLE hU₀_VU).op (s_U i₂)) := by
    rw [Scheme.Modules.nonvanishingLocus_map (homOfLE hU₀_VU)]; exact le_inf le_rfl hU₀_nv
  obtain ⟨c_m, hc_m⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hU₀_nv'
    (L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m))
  have : IsIso (U_Y.ι.app (Y.basicOpen f₀)) := U_Y.ι.isIso_app (Y.basicOpen f₀) hf₀_range
  let c'_m : Γ(Y, Y.basicOpen f₀) := (inv (U_Y.ι.app (Y.basicOpen f₀))).hom c_m
  obtain ⟨b_m, p_m, hbp⟩ :=
    isLocalization_clear_denom_theta f₀ (hW_Y.isLocalization_basicOpen f₀) c'_m
  have hbp_U₀ : (U_Y.ι.appLE W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) * c_m =
      (U_Y.ι.appLE W_Y U₀_Y hU₀_WY).hom b_m := by
    have h_app := congrArg (U_Y.ι.app (Y.basicOpen f₀)).hom hbp
    have hc_id : (U_Y.ι.app (Y.basicOpen f₀)).hom c'_m = c_m := by
      dsimp only [c'_m]; rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
    have h_nat (x : Γ(Y, W_Y)) : (U_Y.ι.app (Y.basicOpen f₀)).hom
        (algebraMap Γ(Y, W_Y) Γ(Y, Y.basicOpen f₀) x) = (U_Y.ι.appLE W_Y U₀_Y hU₀_WY).hom x :=
      ConcreteCategory.congr_hom (U_Y.ι.toShHom.hom.c.naturality (homOfLE (Y.basicOpen_le f₀)).op) x
    rw [map_mul, hc_id, h_nat (f₀ ^ p_m), h_nat b_m] at h_app; exact h_app
  have hres_eq : (U_Y.ι.appLE W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) •
        L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m) =
      (U_Y.ι.appLE W_Y U₀_Y hU₀_WY).hom b_m •
        L_U.presheaf.map (homOfLE hU₀_VU).op (s_U i₂) := by
    rw [← hc_m, smul_smul, hbp_U₀]
  have hf₀_ne : (qExp_Y f₀).1.1 ≠ 0 := by
    intro h0
    have hq0 : qExp_Y f₀ = 0 := Subtype.ext (Subtype.ext h0)
    have hpre : η ∈ U_f.basicOpen (((ι_Y ≫ U_Y.ι).app W_Y).hom f₀) := by
      rw [← (ι_Y ≫ U_Y.ι).preimage_basicOpen f₀]; exact hη_f₀
    have hu_germ := (U_f.mem_basicOpen (((ι_Y ≫ U_Y.ι).app W_Y).hom f₀) η
      ((ι_Y ≫ U_Y.ι).preimage_mono (Y.basicOpen_le f₀) hη_f₀)).mp hpre
    have hzero : ((ι_Y ≫ U_Y.ι).appLE W_Y ⊤ ((landsIn_iff_preimage_eq_top_gen _ _).mp hι_WY).ge).hom f₀ = 0 := by
      rw [hq_pull_Y f₀, hq0, puncturedFun, map_zero, map_zero]
    have hres := TopCat.Presheaf.germ_res_apply U_f.presheaf
      (homOfLE ((landsIn_iff_preimage_eq_top_gen _ _).mp hι_WY).ge) η (Set.mem_univ η)
      (((ι_Y ≫ U_Y.ι).app W_Y).hom f₀)
    rw [← hres] at hu_germ
    change IsUnit (U_f.presheaf.germ ⊤ η (Set.mem_univ η)
      (((ι_Y ≫ U_Y.ι).appLE W_Y ⊤ ((landsIn_iff_preimage_eq_top_gen _ _).mp hι_WY).ge).hom f₀)) at hu_germ
    rw [hzero, map_zero] at hu_germ
    exact not_isUnit_zero hu_germ
  let mapO := TateCuspData.mapFormalQSeries (M := M_hi) φ_unr
  have hzero_ev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      QSeriesEvalP3 (mapO (qExp_Y f₀).1.1 *
        ((mapO (qExp_Y f₀).1.1) ^ p_m * f m - mapO (qExp_Y b_m).1.1 * f i₂)) τ 0 := by
    filter_upwards [hq_eval_Y f₀, hq_eval_Y b_m, hlands, hf_eval m, hf_eval i₂]
      with τ ⟨hW_τ, hqf⟩ ⟨_, hqb⟩ hL_τ hfm hfi
    have hL' : New.LandsIn (X.ηU (γ' • τ)) (rmThetaOpen X ctx.m₀) := by rwa [hm₀]
    have hcomb := qSeriesEvalP3_mul hqf
      (qSeriesEvalP3_sub_p3 (qSeriesEvalP3_mul (qSeriesEvalP3_pow hqf p_m) hfm)
        (qSeriesEvalP3_mul hqb hfi))
    have hfib := fiber_minor_rel_zero X ctx.m₀ p_ab hU₀_VU hres_eq (q_Y τ) (γ' • τ) (hq_ab τ)
      hW_τ hL' ((rmLevelThetaCoord (P.t cl) (M.e cl) 1 (M.r cl) (γ' • τ) 0 0)⁻¹ ^ 2)
    dsimp only at hfib; simp only [hm₀] at hfib
    dsimp only [thetaMinorAnalyticFn] at hcomb
    rwa [hfib] at hcomb
  obtain ⟨Y₀, hY₀, htube⟩ := exists_tube_of_eventually_atImInfty hzero_ev
  have hprod_zero := qSeries_eq_of_eval_on_tube (q₂ := 0) hY₀ htube (fun τ _ ↦ by
    rw [← map_zero (FormalQSeries.constHom (M := M_hi))]
    exact isConvergentQSeries_constHom (M := M_hi) (0 : ℂ) τ)
  have hmf₀_ne : mapO (qExp_Y f₀).1.1 ≠ 0 :=
    (map_ne_zero_iff mapO (mapFormalQSeries_injective_optc hφ_inj)).mpr hf₀_ne
  refine ⟨(qExp_Y b_m).1.1, (qExp_Y f₀).1.1 ^ p_m, pow_ne_zero p_m hf₀_ne, ?_⟩
  rw [map_pow]; exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left hmf₀_ne)

end CrossRel

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
