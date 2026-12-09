module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.AffineCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelLemmas
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowRootDescent
import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# Cross-Relation `hrel` on `D_+(θ_{m₀})` via Affine Cusp Chart `W_Y`

Proves `hrel : ∀ j k, puncturedFun T I (compat.h_T k) • ctx.globalMinor j =
puncturedFun T I (compat.h_T j) • ctx.globalMinor k` without requiring an affine open `ctx.V`
containing all of `U_formal`, by clearing denominators in `AffineCuspChart` via
`thetaMinor_scheme_clear_denom`, `thetaMinor_qseries_vanish`, and `thetaMinor_cross_rel_algebra`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section ThetaCrossRel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

private lemma mapFormalQSeries_clear_denom_expand {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O_unr : Type} [CommRing O_unr] (φ : O_unr →+* ℂ)
    {L : Submodule ℤ F}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    [IsDomain O_unr]
    (a b c d : FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr) (p : ℕ) :
    TateCuspData.mapFormalQSeries φ (a * (a ^ p * c - b * d)).1.1 =
      TateCuspData.mapFormalQSeries φ a.1.1 *
        ((TateCuspData.mapFormalQSeries φ a.1.1) ^ p * TateCuspData.mapFormalQSeries φ c.1.1 -
          TateCuspData.mapFormalQSeries φ b.1.1 * TateCuspData.mapFormalQSeries φ d.1.1) := by
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub,
    map_mul, map_sub, map_pow]

private lemma thetaMinor_q_fiber_vanish
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMThetaChartCtx X ι_f) (compat : RMThetaQExpCompat X ctx)
    (Ych : AffineCuspChart X ctx compat)
    {f₀ b_m : Γ(Ych.Y, Ych.W_Y)} {p_m : ℕ}
    {i₂ m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)}
    (hU₀_nv : (Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀) ≤
      ((Scheme.Modules.pullback Ych.p_ab).obj (rmHodgeLine X).obj).nonvanishingLocus
        (Ych.p_ab.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀)
          (Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀) le_rfl (gluedLocalMinor X ctx.m₀ i₂)))
    (hres_eq :
      let L_U := (Scheme.Modules.pullback Ych.p_ab).obj (rmHodgeLine X).obj
      let V_U := Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀
      let U₀_Y := Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀
      let hU₀_VU : U₀_Y ≤ V_U := hU₀_nv.trans (L_U.nonvanishingLocus_le _)
      let hU₀_WY : U₀_Y ≤ Ych.U_Y.ι ⁻¹ᵁ Ych.W_Y := Ych.U_Y.ι.preimage_mono (Ych.Y.basicOpen_le f₀)
      let s_U (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :=
        Ych.p_ab.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀) V_U le_rfl
          (gluedLocalMinor X ctx.m₀ m')
      (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) •
          L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m) =
        (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom b_m •
          L_U.presheaf.map (homOfLE hU₀_VU).op (s_U i₂))
    (τ : HilbertHalfSpace F) (q : Spec (.of ℂ) ⟶ X.U_ab.toScheme)
    (hq_eq : Ych.q_Y τ ≫ Ych.p_ab = q)
    (hW_τ : New.LandsIn (Ych.q_Y τ ≫ Ych.U_Y.ι) Ych.W_Y)
    (hτm : New.LandsIn q (rmThetaOpen X ctx.m₀))
    [New.AddObj ((rmAbelianScheme X).baseChange q).toOver]
    (u_pt : Uniformisation ((rmAbelianScheme X).baseChange q).toOver (RMComplexSpace F))
    (h0_pt : ((rmAbelianScheme X).baseChange q).zeroSection = (u_pt.expMap 0).left)
    (coeff : ℂ) :
    let L_X := (rmHodgeLine X).obj
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) q
    let _ : Module ℂ Γ((Scheme.Modules.pullback q).obj L_X, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    let ev (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) : ℂ :=
      hodgeLinePowComplexEval u_pt h0_pt (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
            (Module.finrank ℚ F) ℂ q).hom.app ⊤
            (q.pullbackSectionsLE L_X (rmThetaOpen X ctx.m₀) ⊤
              ((landsIn_iff_preimage_eq_top_gen q (rmThetaOpen X ctx.m₀)).mp hτm).ge
              (gluedLocalMinor X ctx.m₀ m'))))
    ofSection f₀ (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) *
        (ofSection f₀ (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) ^ p_m * (coeff * ev m) -
          ofSection b_m (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) * (coeff * ev i₂)) = 0 := by
  intro L_X _ _ _ ev
  by_cases hf0 : ofSection f₀ (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) = 0
  · simp [hf0]
  · let L_U := (Scheme.Modules.pullback Ych.p_ab).obj L_X
    let V_U := Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀
    let U₀_Y := Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀
    have hU₀_VU : U₀_Y ≤ V_U := hU₀_nv.trans (L_U.nonvanishingLocus_le _)
    have hU₀_WY : U₀_Y ≤ Ych.U_Y.ι ⁻¹ᵁ Ych.W_Y := Ych.U_Y.ι.preimage_mono (Ych.Y.basicOpen_le f₀)
    let s_U (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :=
      Ych.p_ab.pullbackSectionsLE L_X (rmThetaOpen X ctx.m₀) V_U le_rfl (gluedLocalMinor X ctx.m₀ m')
    have hqU₀_WY : New.LandsIn (Ych.q_Y τ ≫ Ych.U_Y.ι) (Ych.Y.basicOpen f₀) :=
      mem_basicOpen_of_ofSection_ne_zero_theta (Ych.q_Y τ ≫ Ych.U_Y.ι) hW_τ hf0
    have hqU₀ : New.LandsIn (Ych.q_Y τ) U₀_Y := fun pt hpt ↦ by
      show Ych.U_Y.ι (Ych.q_Y τ pt) ∈ Ych.Y.basicOpen f₀
      rw [← Scheme.Hom.comp_apply]
      exact hqU₀_WY hpt
    have hqU₀_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ Ych.q_Y τ ⁻¹ᵁ U₀_Y :=
      ((landsIn_iff_preimage_eq_top (Ych.q_Y τ) U₀_Y).mp hqU₀).ge
    have hqθ_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ rmThetaOpen X ctx.m₀ :=
      ((landsIn_iff_preimage_eq_top q (rmThetaOpen X ctx.m₀)).mp hτm).ge
    let e_ℂ : (Scheme.Modules.pullback (Ych.q_Y τ)).obj L_U ≅
        (Scheme.Modules.pullback q).obj L_X :=
      (Scheme.Modules.pullbackComp (Ych.q_Y τ) Ych.p_ab).app L_X ≪≫
        eqToIso (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj L_X) hq_eq)
    have h_pb_smul (x : Γ(Ych.Y, Ych.W_Y))
        (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
        e_ℂ.hom.app ⊤ ((Ych.q_Y τ).pullbackSectionsLE L_U U₀_Y ⊤ hqU₀_top
            ((Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom x •
              L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m'))) =
          ofSection x (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) •
            q.pullbackSectionsLE L_X (rmThetaOpen X ctx.m₀) ⊤ hqθ_top
              (gluedLocalMinor X ctx.m₀ m') := by
      rw [pullbackSectionsLE_smul_ofSection, ofSection_appLE_comp_eq Ych.U_Y.ι (Ych.q_Y τ)
        hU₀_WY hqU₀ x, hom_app_smul_specC,
        complexChartPullbackIso_app_sU X (Ych.q_Y τ) q hq_eq ctx.m₀ hU₀_VU hqU₀_top hqθ_top m']
    have hsec_eq := congrArg (fun z ↦ e_ℂ.hom.app ⊤
      ((Ych.q_Y τ).pullbackSectionsLE L_U U₀_Y ⊤ hqU₀_top z)) hres_eq
    rw [h_pb_smul (f₀ ^ p_m) m, h_pb_smul b_m i₂] at hsec_eq
    let φ : (Scheme.Modules.pullback q).obj L_X ⟶
        (hodgeLinePow ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F) 1).obj :=
      (globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
          (Module.finrank ℚ F) ℂ q).hom ≫
        (ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F))).inv.hom
    have hmap_ev := congrArg (fun sec : Γ((Scheme.Modules.pullback q).obj L_X, ⊤) ↦
      hodgeLinePowComplexEval u_pt h0_pt (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
        (φ.app ⊤ sec)) hsec_eq
    rw [hodgeLinePowComplexEval_pullback_smul u_pt h0_pt _ _ φ,
      hodgeLinePowComplexEval_pullback_smul u_pt h0_pt _ _ φ] at hmap_ev
    have hf₀_pow_ℂ : ofSection (f₀ ^ p_m) (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) =
        ofSection f₀ (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) ^ p_m := by
      rw [ofSection_eq hW_τ, ofSection_eq hW_τ, map_pow]
    change ofSection (f₀ ^ p_m) (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) * ev m =
      ofSection b_m (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) * ev i₂ at hmap_ev
    rw [hf₀_pow_ℂ] at hmap_ev
    calc ofSection f₀ (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) *
          (ofSection f₀ (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) ^ p_m * (coeff * ev m) -
            ofSection b_m (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) * (coeff * ev i₂))
        = ofSection f₀ (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) * coeff *
            (ofSection f₀ (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) ^ p_m * ev m -
              ofSection b_m (.of ℂ) (Ych.q_Y τ ≫ Ych.U_Y.ι) * ev i₂) := by ring
      _ = 0 := by rw [hmap_ev, sub_self, mul_zero]

private lemma thetaMinor_qseries_vanish
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMThetaChartCtx X ι_f) (compat : RMThetaQExpCompat X ctx)
    (Ych : AffineCuspChart X ctx compat)
    {f₀ b_m : Γ(Ych.Y, Ych.W_Y)} {p_m : ℕ}
    {i₂ m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)}
    (hU₀_nv : (Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀) ≤
      ((Scheme.Modules.pullback Ych.p_ab).obj (rmHodgeLine X).obj).nonvanishingLocus
        (Ych.p_ab.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀)
          (Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀) le_rfl (gluedLocalMinor X ctx.m₀ i₂)))
    (hres_eq :
      let L_U := (Scheme.Modules.pullback Ych.p_ab).obj (rmHodgeLine X).obj
      let V_U := Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀
      let U₀_Y := Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀
      let hU₀_VU : U₀_Y ≤ V_U := hU₀_nv.trans (L_U.nonvanishingLocus_le _)
      let hU₀_WY : U₀_Y ≤ Ych.U_Y.ι ⁻¹ᵁ Ych.W_Y := Ych.U_Y.ι.preimage_mono (Ych.Y.basicOpen_le f₀)
      let s_U (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :=
        Ych.p_ab.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀) V_U le_rfl
          (gluedLocalMinor X ctx.m₀ m')
      (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) •
          L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m) =
        (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom b_m •
          L_U.presheaf.map (homOfLE hU₀_VU).op (s_U i₂)) :
    Ych.qExp_Y f₀ * (Ych.qExp_Y f₀ ^ p_m * compat.h_T m - Ych.qExp_Y b_m * compat.h_T i₂) = 0 := by
  have h_map : TateCuspData.mapFormalQSeries compat.φ_unr
      (Ych.qExp_Y f₀ * (Ych.qExp_Y f₀ ^ p_m * compat.h_T m -
        Ych.qExp_Y b_m * compat.h_T i₂)).1.1 = 0 := by
    refine formalQSeries_eq_zero_of_eventually_atImInfty ?_
    filter_upwards [Ych.hq_eval_Y f₀, Ych.hq_eval_Y b_m, compat.h_minor_eval m,
      compat.h_minor_eval i₂] with τ ⟨hW_τ, hf₀_ev⟩ ⟨_, hb_ev⟩
      ⟨hτm, u_τ, hu_τ, hm_ev⟩ ⟨_, u_τ₂, hu_τ₂, hi₂_ev⟩
    dsimp only at hf₀_ev hb_ev hu_τ hu_τ₂ hm_ev hi₂_ev
    have hu_eq : (u_τ : ℂ) = (u_τ₂ : ℂ) := hu_τ.2.unique hu_τ₂.2
    rw [← hu_eq] at hi₂_ev
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU (compat.τ_cusp τ))).toOver :=
      liftAddObjRM X (X.ηU (compat.τ_cusp τ))
    have h_eq_ℂ := thetaMinor_q_fiber_vanish X ctx compat Ych hU₀_nv hres_eq τ
      (X.ηU (compat.τ_cusp τ)) (Ych.hq_ab τ) hW_τ hτm (X.u (compat.τ_cusp τ))
      (rmZeroSectionEq X (compat.τ_cusp τ))
      ((compat.C_minor : ℂ)⁻¹ * (u_τ : ℂ) *
        (rmLevelThetaCoord (P.t cl) e_pol n r (compat.τ_cusp τ) ctx.m₀ 0)⁻¹ ^ 2)
    rw [mapFormalQSeries_clear_denom_expand compat.φ_unr (Ych.qExp_Y f₀) (Ych.qExp_Y b_m)
      (compat.h_T m) (compat.h_T i₂) p_m, ← h_eq_ℂ]
    exact qSeriesEvalP3_mul hf₀_ev (qSeriesEvalP3_sub_p3
      (qSeriesEvalP3_mul (qSeriesEvalP3_pow hf₀_ev p_m) hm_ev)
      (qSeriesEvalP3_mul hb_ev hi₂_ev))
  apply Subtype.ext; apply Subtype.ext; ext ν; apply compat.hφ_unr_inj
  have hν := congrArg (fun g : FormalQSeries F M_hi ℂ ↦ g.coeff ν) h_map
  change compat.φ_unr ((Ych.qExp_Y f₀ * (Ych.qExp_Y f₀ ^ p_m * compat.h_T m -
      Ych.qExp_Y b_m * compat.h_T i₂)).1.1.coeff ν) = 0 at hν
  simpa only [ZeroMemClass.coe_zero, FormalQSeries.coeff_zero, map_zero] using hν

/-- Proves cross-relation `hrel : puncturedFun (compat.h_T k) • ctx.globalMinor j =
puncturedFun (compat.h_T j) • ctx.globalMinor k` on `U_formal` using an `AffineCuspChart` `Ych`
and `eq_zero_of_res_eq_zero_theta`. -/
theorem exists_thetaMinor_cross_rel
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ) (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMThetaChartCtx X ι_f) (compat : RMThetaQExpCompat X ctx)
    (Ych : AffineCuspChart X ctx compat)
    (i₂ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (hgen₂ : (⟨specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ,
          specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
          (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme) ∈
        ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus
          (ctx.globalMinor i₂))
    (hh₂ : puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T i₂) ≠ 0) :
    ∀ j k,
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T k) • ctx.globalMinor j =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) • ctx.globalMinor k := by
  let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  let U_f := (formalPunctured T I).toScheme
  have : IsDomain T := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  have h_mem : specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ ∈ formalPunctured T I :=
    specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
  let η : U_f := ⟨_, h_mem⟩
  have : IsIntegral (formalPunctured T I).toScheme := isIntegral_formalPunctured T I _ h_mem
  have : IsNormalScheme (formalPunctured T I).toScheme := isNormalScheme_formalPunctured T I
  let L_X := (rmHodgeLine X).obj
  let L_U := (Scheme.Modules.pullback Ych.p_ab).obj L_X
  let V_U : Ych.U_Y.toScheme.Opens := Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀
  let s_U (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) : Γ(L_U, V_U) :=
    Ych.p_ab.pullbackSectionsLE L_X (rmThetaOpen X ctx.m₀) V_U le_rfl (gluedLocalMinor X ctx.m₀ m)
  have hι_VU : ⊤ ≤ Ych.ι_Y ⁻¹ᵁ V_U := by
    have : Ych.ι_Y ⁻¹ᵁ V_U = ι_f ⁻¹ᵁ rmThetaOpen X ctx.m₀ := by
      rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ rmThetaOpen X ctx.m₀) Ych.hι_Y
    rw [this]; exact ctx.htop_Dθ
  let e_Y := cuspChartPullbackIso Ych.hι_Y (rmHodgeLine X)
  have hη_loc₂ : Ych.ι_Y η ∈ L_U.nonvanishingLocus (s_U i₂) := by
    have h1 := hgen₂
    rw [← Scheme.Modules.nonvanishingLocus_hom_app e_Y,
      cuspChartPullbackIso_globalMinor X Ych.hι_Y ctx hι_VU i₂,
      Ych.ι_Y.nonvanishingLocus_pullbackSectionsLE hι_VU (s_U i₂)] at h1
    exact h1.2
  have h_open_nv : Ych.U_Y.ι (Ych.ι_Y η) ∈ Ych.U_Y.ι ''ᵁ L_U.nonvanishingLocus (s_U i₂) :=
    ⟨Ych.ι_Y η, hη_loc₂, rfl⟩
  obtain ⟨f₀, hf₀_le, hη_f₀⟩ :=
    Ych.hW_Y.exists_basicOpen_le ⟨Ych.U_Y.ι (Ych.ι_Y η), h_open_nv⟩ (Ych.hι_WY (Set.mem_univ η))
  let U₀_Y : Ych.U_Y.toScheme.Opens := Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀
  have hη_U₀ : η ∈ Ych.ι_Y ⁻¹ᵁ U₀_Y := hη_f₀
  have hU₀_nv : U₀_Y ≤ L_U.nonvanishingLocus (s_U i₂) := fun x hx ↦ by
    obtain ⟨z, hz, hzx⟩ := hf₀_le hx
    exact ((inferInstance : IsOpenImmersion Ych.U_Y.ι).base_open.injective hzx) ▸ hz
  have hf₀_range : Ych.Y.basicOpen f₀ ≤ Ych.U_Y.ι.opensRange := fun _ h ↦ by
    obtain ⟨z, _, hz⟩ := hf₀_le h; rw [← hz]; exact ⟨z, rfl⟩
  have hf₀_ne_T : Ych.qExp_Y f₀ ≠ 0 := by
    intro h0
    have hpre : η ∈ U_f.basicOpen (((Ych.ι_Y ≫ Ych.U_Y.ι).app Ych.W_Y).hom f₀) := by
      rw [← (Ych.ι_Y ≫ Ych.U_Y.ι).preimage_basicOpen f₀]; exact hη_f₀
    have hu_germ := (U_f.mem_basicOpen (((Ych.ι_Y ≫ Ych.U_Y.ι).app Ych.W_Y).hom f₀) η
      ((Ych.ι_Y ≫ Ych.U_Y.ι).preimage_mono (Ych.Y.basicOpen_le f₀) hη_f₀)).mp hpre
    have hzero : ((Ych.ι_Y ≫ Ych.U_Y.ι).appLE Ych.W_Y ⊤
        ((landsIn_iff_preimage_eq_top_gen _ _).mp Ych.hι_WY).ge).hom f₀ = 0 := by
      rw [Ych.hq_pull_Y f₀, h0]
      change ((formalPunctured T I).ι.appTop).hom ((Scheme.ΓSpecIso (.of T)).inv.hom 0) = 0
      rw [map_zero, map_zero]
    have hres : U_f.presheaf.germ ⊤ η trivial
        (((Ych.ι_Y ≫ Ych.U_Y.ι).appLE Ych.W_Y ⊤
          ((landsIn_iff_preimage_eq_top_gen _ _).mp Ych.hι_WY).ge).hom f₀) =
        U_f.presheaf.germ ((Ych.ι_Y ≫ Ych.U_Y.ι) ⁻¹ᵁ Ych.W_Y) η (Ych.hι_WY (Set.mem_univ η))
          (((Ych.ι_Y ≫ Ych.U_Y.ι).app Ych.W_Y).hom f₀) :=
      TopCat.Presheaf.germ_res_apply U_f.presheaf _ η _ _
    rw [← hres, congrArg (U_f.presheaf.germ ⊤ η trivial) hzero, map_zero] at hu_germ
    exact not_isUnit_zero hu_germ
  have hqf₀_ne_Uf : puncturedFun T I (Ych.qExp_Y f₀) ≠ 0 :=
    puncturedFun_ne_zero _ h_mem hf₀_ne_T
  let pf : T →+* Γ(U_f, ⊤) :=
    ((formalPunctured T I).ι.appTop).hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom
  have h_minor_rel (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
      ∃ (b_m : Γ(Ych.Y, Ych.W_Y)) (p_m : ℕ),
        pf (Ych.qExp_Y f₀) ^ p_m • ctx.globalMinor m =
          pf (Ych.qExp_Y b_m) • ctx.globalMinor i₂ ∧
        Ych.qExp_Y f₀ ^ p_m * compat.h_T m = Ych.qExp_Y b_m * compat.h_T i₂ := by
    obtain ⟨b_m, p_m, hres_eq, hscheme_rel⟩ :=
      thetaMinor_scheme_clear_denom X ctx compat Ych hι_VU hf₀_range hη_U₀ hU₀_nv m
    have h_q0 := thetaMinor_qseries_vanish X ctx compat Ych hU₀_nv hres_eq
    exact ⟨b_m, p_m, hscheme_rel, sub_eq_zero.mp ((mul_eq_zero.mp h_q0).resolve_left hf₀_ne_T)⟩
  choose b p hscheme hT using h_minor_rel
  exact thetaMinor_cross_rel_algebra
    (fun r hr x y hxy ↦ eq_of_smul_eq_of_ne_zero ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj hr hxy)
    (pf (Ych.qExp_Y f₀)) (pf (compat.h_T i₂)) p (fun m ↦ pf (Ych.qExp_Y (b m)))
    (fun m ↦ pf (compat.h_T m)) ctx.globalMinor i₂
    (fun j k ↦ mul_ne_zero (pow_ne_zero _ hqf₀_ne_Uf) hh₂)
    hscheme
    (fun m ↦ by simpa only [pf, map_mul, map_pow] using congrArg pf (hT m))

end ThetaCrossRel

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
