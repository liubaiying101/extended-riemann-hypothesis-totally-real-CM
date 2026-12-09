module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherRelHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherConst
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherDenseUniq
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoord
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# Unramified-Curve Koecher Power Relation (`he_pow`) and Nonvanishing

1. `exists_koecherPowRel_of_unramified_compat`: derives `he_pow` on `U_formal` via
   `exists_const_kConstRatioUnr`, `exists_localPowCoord_unr`, and
   `formalQSeries_eq_zero_of_eventually_atImInfty_of_hol_ne_zero`.
2. `compat_h_T_ne_zero_of_nonvanishing_unr`: deduces `hh₂` from `he_pow` and `hgen₂`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section BypassRel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Koecher power relation (`he_pow`) from unramified-curve chart ↔ Fourier compatibility.** -/
theorem exists_koecherPowRel_of_unramified_compat (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (U.G.X c).U_ab.toScheme}
    (ctx : RMThetaChartCtx (U.G.X c) ι_f)
    (compat : RMThetaQExpCompat (U.G.X c) ctx)
    (compat_unr : RMThetaUnrQExpCompat U c ctx compat)
    (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (hi₃ : compat.h_T i₃ ≠ 0) :
    let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
    let I := FormalRingQ0Lat.augIdeal O_unr
    let N := unramifiedHodgeThetaExp hg U c
    ∃ (d₀ n₀ : O_unr), d₀ ≠ 0 ∧ n₀ ≠ 0 ∧
      ∃ (u_θ : (Fin (Module.finrank ℚ F) →
            RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) →
          Γ((formalPunctured T I).toScheme, ⊤)ˣ),
        ∀ j,
          puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) *
            (show Γ((formalPunctured T I).toScheme, ⊤) from
              Scheme.Modules.Hom.app (formalHodgePowTriv_of_unramified_thetaCtx hg U c compat_unr.ι_unr
                  compat_unr.hfac ctx).hom ⊤
                (Scheme.Modules.tensorPowSection (ctx.globalMinor j) N)) =
          puncturedFun T I (FormalRingQ0Lat.constHom O_unr n₀) *
            (u_θ j : Γ((formalPunctured T I).toScheme, ⊤)) *
            puncturedFun T I (compat.h_T j) ^ N := by
  intro T I N
  let X := U.G.X c
  let _ : IsDomain T := isDomain_formalRingQ0Lat
  obtain ⟨c₀, hc₀⟩ := exists_const_kConstRatioUnr hg U c compat_unr.B compat_unr.φ_O compat_unr.hφ_O
  choose g hg_scheme hg_complex using
    fun m ↦ exists_localPowCoord_unr hg U c compat_unr.ι_unr compat_unr.hfac ctx m
  let C_total : ℂˣ := c₀ * compat.C_minor ^ N
  let A_T (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) : T :=
    compat_unr.qExp_unr (g m) * (compat.u_norm : T) ^ N
  let M_mob (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ :=
    UpperHalfPlane.num (toGLReal w compat_unr.γ_cusp) (z w) /
      UpperHalfPlane.denom (toGLReal w compat_unr.γ_cusp) (z w)
  have hM_maps : Set.MapsTo M_mob (halfSpaceSet F) (halfSpaceSet F) := fun z hz w ↦ by
    let τ : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (z v)
    have hτ : (τ w : ℂ) = z w :=
      congrArg (fun u : UpperHalfPlane ↦ (u : ℂ)) (UpperHalfPlane.ofComplex_apply_of_im_pos (hz w))
    have hdet := toGLReal_det_pos compat_unr.hγ_cusp w
    change 0 < (M_mob z w).im
    rw [show M_mob z w = ((toGLReal w compat_unr.γ_cusp • τ w : UpperHalfPlane) : ℂ) by
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet, hτ]]
    exact (toGLReal w compat_unr.γ_cusp • τ w).im_pos
  have hM_an : ∀ z ∈ halfSpaceSet F, AnalyticAt ℂ M_mob z := fun z hz ↦ by
    rw [analyticAt_pi_iff]
    intro w
    have hproj : AnalyticAt ℂ (fun x : InfinitePlace F → ℂ ↦ x w) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w).analyticAt z
    have hnum : AnalyticAt ℂ (fun x ↦ UpperHalfPlane.num (toGLReal w compat_unr.γ_cusp) (x w)) z :=
      (analyticAt_const.mul hproj).add analyticAt_const
    have hden : AnalyticAt ℂ (fun x ↦ UpperHalfPlane.denom (toGLReal w compat_unr.γ_cusp) (x w)) z :=
      (analyticAt_const.mul hproj).add analyticAt_const
    exact hnum.div hden (UpperHalfPlane.denom_ne_zero_of_im _ (hz w).ne')
  let H_γ : (InfinitePlace F → ℂ) → ℂ := fun z ↦ compat_unr.B.H_bir (M_mob z)
  have hH_γ_an : AnalyticOnNhd ℂ H_γ (halfSpaceSet F) := fun z hz ↦
    (compat_unr.B.hH_an (M_mob z) (hM_maps hz)).comp (hM_an z hz)
  have hM_smul (τ : HilbertHalfSpace F) :
      M_mob (fun w ↦ (τ w : ℂ)) = fun w ↦ ((compat_unr.γ_cusp • τ) w : ℂ) := funext fun w ↦
    (UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos compat_unr.hγ_cusp w) (τ w)).symm
  let τ_pre : HilbertHalfSpace F := compat_unr.γ_cusp⁻¹ • X.τ₀
  let z_pre : InfinitePlace F → ℂ := fun w ↦ (τ_pre w : ℂ)
  have hz_pre : z_pre ∈ halfSpaceSet F := fun w ↦ (τ_pre w).im_pos
  have hH_pre_ne : H_γ z_pre ≠ 0 := by
    have hsmul : compat_unr.γ_cusp • τ_pre = X.τ₀ := by
      dsimp only [τ_pre]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
    change compat_unr.B.H_bir (M_mob (fun w ↦ (τ_pre w : ℂ))) ≠ 0
    rw [hM_smul τ_pre, hsmul]; exact compat_unr.B.hH_τ₀
  have h_series_eq (m : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) :
      TateCuspData.mapFormalQSeries compat.φ_unr (A_T m).1.1 =
        FormalQSeries.constHom (C_total : ℂ) *
          TateCuspData.mapFormalQSeries compat.φ_unr ((compat.h_T m) ^ N).1.1 := by
    apply sub_eq_zero.mp
    apply formalQSeries_eq_zero_of_eventually_atImInfty_of_hol_ne_zero hH_γ_an hz_pre hH_pre_ne
    filter_upwards [compat_unr.hq_eval_unr (g m), compat.h_minor_eval m] with τ hgτ hm_eval hτ_bir
    have hτ_bir' : compat_unr.B.H_bir (fun w ↦ ((compat_unr.γ_cusp • τ) w : ℂ)) ≠ 0 := by
      simpa only [H_γ, hM_smul τ] using hτ_bir
    obtain ⟨_, hg_ev⟩ := hgτ hτ_bir'
    let τ' := compat_unr.γ_cusp • τ
    have hm_eval' := minor_eval_subst (M_hi := M_hi) (U.G.X c) ctx.m₀ m
      (TateCuspData.mapFormalQSeries compat.φ_unr
        ((compat.u_norm : FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr).1.1))
      (TateCuspData.mapFormalQSeries compat.φ_unr (compat.h_T m).1.1)
      compat.C_minor τ (compat_unr.hτ_cusp τ) hm_eval
    obtain ⟨hτ, u_τ, hu_τ, hm_ev⟩ := hm_eval'
    have hθ₀ : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ' ctx.m₀ 0 ≠ 0 :=
      thetaCoord_ne_zero_of_landsIn_rmThetaOpen X ctx.m₀ hτ
    let q_unr := liftComplexPtBir U c compat_unr.B compat_unr.φ_O compat_unr.hφ_O τ' hτ_bir'
    have hloc := hg_complex m τ' hτ q_unr
      (liftComplexPtBir_comp_uab U c compat_unr.B compat_unr.φ_O compat_unr.hφ_O _ hτ_bir')
    have hkr : kConstRatioUnrAt hg U c q_unr τ'
        (liftComplexPtBir_comp_uab U c compat_unr.B compat_unr.φ_O compat_unr.hφ_O _ hτ_bir') = (c₀ : ℂ) :=
      kConstRatioUnrAt_eq_of_bir_const hg U c compat_unr.B compat_unr.φ_O compat_unr.hφ_O c₀ hc₀ τ' hτ_bir'
    rw [hkr] at hloc
    dsimp only at hg_ev hu_τ hm_ev hloc
    have hmap_sub : TateCuspData.mapFormalQSeries compat.φ_unr (A_T m).1.1 -
        FormalQSeries.constHom (C_total : ℂ) *
          TateCuspData.mapFormalQSeries compat.φ_unr ((compat.h_T m) ^ N).1.1 =
        TateCuspData.mapFormalQSeries compat.φ_unr (compat_unr.qExp_unr (g m)).1.1 *
          (TateCuspData.mapFormalQSeries compat.φ_unr ((compat.u_norm : T).1.1)) ^ N -
          FormalQSeries.constHom ((c₀ * compat.C_minor ^ N : ℂˣ) : ℂ) *
            (TateCuspData.mapFormalQSeries compat.φ_unr (compat.h_T m).1.1) ^ N := by
      simp only [A_T, C_total, Subring.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [hmap_sub]
    exact qSeriesEval_match_aux hθ₀ hloc hg_ev hu_τ hm_ev
  have hi₃N : (compat.h_T i₃) ^ N ≠ 0 := pow_ne_zero N hi₃
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : PosSupport M_hi, ((compat.h_T i₃) ^ N).1.1.coeff ν₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hi₃N (Subtype.ext (Subtype.ext (by ext ν; exact hnone ν)))
  let d₀ : O_unr := ((compat.h_T i₃) ^ N).1.1.coeff ν₀
  let n₀ : O_unr := (A_T i₃).1.1.coeff ν₀
  have hd₀ : d₀ ≠ 0 := hν₀
  have hrel_c0 : compat.φ_unr n₀ = (C_total : ℂ) * compat.φ_unr d₀ := by
    have h0 := congrArg (fun q : FormalQSeries F M_hi ℂ ↦ q.coeff ν₀) (h_series_eq i₃)
    rwa [coeff_constHom_mul_unr] at h0
  have hn₀ : n₀ ≠ 0 := by
    intro h0
    have hφ0 : compat.φ_unr n₀ = 0 := by rw [h0, map_zero]
    rw [hφ0] at hrel_c0
    rcases mul_eq_zero.mp hrel_c0.symm with hC0 | hd0
    · exact Units.ne_zero C_total hC0
    · exact hd₀ (compat.hφ_unr_inj (hd0.trans (map_zero _).symm))
  have hT_rel (j : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) :
      FormalRingQ0Lat.constHom O_unr d₀ * A_T j =
        FormalRingQ0Lat.constHom O_unr n₀ * (compat.h_T j) ^ N := by
    apply Subtype.ext; apply Subtype.ext; ext ν; apply compat.hφ_unr_inj
    have hc_eq : compat.φ_unr ((A_T j).1.1.coeff ν) =
        (C_total : ℂ) * compat.φ_unr (((compat.h_T j) ^ N).1.1.coeff ν) := by
      have h0 := congrArg (fun q : FormalQSeries F M_hi ℂ ↦ q.coeff ν) (h_series_eq j)
      rwa [coeff_constHom_mul_unr] at h0
    have hL : (FormalRingQ0Lat.constHom O_unr d₀ * A_T j).1.1.coeff ν = d₀ * (A_T j).1.1.coeff ν :=
      coeff_constHom_mul_unr d₀ (A_T j).1.1 ν
    have hR : (FormalRingQ0Lat.constHom O_unr n₀ * (compat.h_T j) ^ N).1.1.coeff ν =
        n₀ * ((compat.h_T j) ^ N).1.1.coeff ν :=
      coeff_constHom_mul_unr n₀ ((compat.h_T j) ^ N).1.1 ν
    rw [hL, hR, map_mul, map_mul, hc_eq, hrel_c0]; ring
  let pfun : T →+* Γ((formalPunctured T I).toScheme, ⊤) :=
    ((formalPunctured T I).ι.appTop).hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom
  let u_θ_base : Γ((formalPunctured T I).toScheme, ⊤)ˣ :=
    (Units.map pfun.toMonoidHom compat.u_norm)⁻¹ ^ N
  refine ⟨d₀, n₀, hd₀, hn₀, fun _ ↦ u_θ_base, fun j ↦ ?_⟩
  have hp_eq := congrArg pfun (hT_rel j)
  change pfun (FormalRingQ0Lat.constHom O_unr d₀ * A_T j) =
    pfun (FormalRingQ0Lat.constHom O_unr n₀ * (compat.h_T j) ^ N) at hp_eq
  rw [map_mul, map_mul, map_mul, map_pow, map_pow] at hp_eq
  change puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) *
      (puncturedFun T I (compat_unr.qExp_unr (g j)) * pfun (compat.u_norm : T) ^ N) =
    puncturedFun T I (FormalRingQ0Lat.constHom O_unr n₀) *
      puncturedFun T I (compat.h_T j) ^ N at hp_eq
  rw [← compat_unr.hq_pull_unr (g j), ← hg_scheme j] at hp_eq
  let e_app : Γ((formalPunctured T I).toScheme, ⊤) :=
    Scheme.Modules.Hom.app (formalHodgePowTriv_of_unramified_thetaCtx hg U c compat_unr.ι_unr
        compat_unr.hfac ctx).hom ⊤
      (Scheme.Modules.tensorPowSection (ctx.globalMinor j) N)
  change puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) * (e_app * pfun (compat.u_norm : T) ^ N) =
    puncturedFun T I (FormalRingQ0Lat.constHom O_unr n₀) * puncturedFun T I (compat.h_T j) ^ N at hp_eq
  have hinv : pfun (compat.u_norm : T) ^ N * (u_θ_base : Γ((formalPunctured T I).toScheme, ⊤)) = 1 := by
    change (Units.map pfun.toMonoidHom compat.u_norm : Γ((formalPunctured T I).toScheme, ⊤)) ^ N *
        ((Units.map pfun.toMonoidHom compat.u_norm)⁻¹ : Γ((formalPunctured T I).toScheme, ⊤)ˣ) ^ N = 1
    rw [← mul_pow, Units.mul_inv]; exact one_pow N
  calc puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) * e_app
      = puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) *
          (e_app * (pfun (compat.u_norm : T) ^ N *
            (u_θ_base : Γ((formalPunctured T I).toScheme, ⊤)))) := by rw [hinv, mul_one]
    _ = (puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) *
          (e_app * pfun (compat.u_norm : T) ^ N)) *
          (u_θ_base : Γ((formalPunctured T I).toScheme, ⊤)) := by ring
    _ = puncturedFun T I (FormalRingQ0Lat.constHom O_unr n₀) *
          (u_θ_base : Γ((formalPunctured T I).toScheme, ⊤)) *
          puncturedFun T I (compat.h_T j) ^ N := by rw [hp_eq]; ring

/-- Nonvanishing of `ctx.globalMinor i₂` at `η_{(ϖ)}` implies `puncturedFun (compat.h_T i₂) ≠ 0`. -/
theorem compat_h_T_ne_zero_of_nonvanishing_unr (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (U.G.X c).U_ab.toScheme}
    (ctx : RMThetaChartCtx (U.G.X c) ι_f)
    (compat : RMThetaQExpCompat (U.G.X c) ctx)
    (compat_unr : RMThetaUnrQExpCompat U c ctx compat)
    {d₀ n₀ : O_unr} (hd₀ : d₀ ≠ 0)
    (u_θ : (Fin (Module.finrank ℚ F) →
        RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) →
      Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)).toScheme, ⊤)ˣ)
    (he_pow : ∀ j,
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (FormalRingQ0Lat.constHom O_unr d₀) *
        (show Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme, ⊤) from
          Scheme.Modules.Hom.app (formalHodgePowTriv_of_unramified_thetaCtx hg U c compat_unr.ι_unr
              compat_unr.hfac ctx).hom ⊤
            (Scheme.Modules.tensorPowSection (ctx.globalMinor j) (unramifiedHodgeThetaExp hg U c))) =
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (FormalRingQ0Lat.constHom O_unr n₀) *
        (u_θ j : Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme, ⊤)) *
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) ^ (unramifiedHodgeThetaExp hg U c))
    {i₂ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)}
    (hgen₂ :
      (⟨specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ,
          specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
          (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme) ∈
        ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (U.G.X c))).obj.nonvanishingLocus
          (ctx.globalMinor i₂)) :
    puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T i₂) ≠ 0 := by
  let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  let _ : IsDomain T := isDomain_formalRingQ0Lat
  have hN := unramifiedHodgeThetaExp_pos hg U c
  let N := unramifiedHodgeThetaExp hg U c
  have h_mem : specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ ∈ formalPunctured T I :=
    specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
  let η : (formalPunctured T I).toScheme := ⟨_, h_mem⟩
  intro h0
  let e₂ : Γ((formalPunctured T I).toScheme, ⊤) :=
    Scheme.Modules.Hom.app (formalHodgePowTriv_of_unramified_thetaCtx hg U c compat_unr.ι_unr
        compat_unr.hfac ctx).hom ⊤ (Scheme.Modules.tensorPowSection (ctx.globalMinor i₂) N)
  have h_e2_η : η ∈ (formalPunctured T I).toScheme.basicOpen e₂ := by
    have hgen' := hgen₂
    rw [← Scheme.Modules.nonvanishingLocus_tensorPowSection (ctx.globalMinor i₂) hN,
      ← Scheme.Modules.nonvanishingLocus_hom_app
        (formalHodgePowTriv_of_unramified_thetaCtx hg U c compat_unr.ι_unr compat_unr.hfac ctx)] at hgen'
    erw [Scheme.Modules.nonvanishingLocus_unit] at hgen'; exact hgen'
  have hbot : (⊥ : PrimeSpectrum T) ∈ formalPunctured T I :=
    ((PrimeSpectrum.le_iff_specializes _ _).mp
      (bot_le : (⊥ : PrimeSpectrum T) ≤ (show PrimeSpectrum T from
        specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ))).mem_open
      (formalPunctured T I).isOpen h_mem
  have h_e2_bot : (⟨(⊥ : PrimeSpectrum T), hbot⟩ : (formalPunctured T I).toScheme) ∈
      (formalPunctured T I).toScheme.basicOpen e₂ := by
    have hsp : (⟨(⊥ : PrimeSpectrum T), hbot⟩ : (formalPunctured T I).toScheme) ⤳ η :=
      (inferInstance : IsOpenImmersion (formalPunctured T I).ι).base_open.toIsInducing.specializes_iff.mp
        ((PrimeSpectrum.le_iff_specializes _ _).mp (bot_le : (⊥ : PrimeSpectrum T) ≤ _))
    exact hsp.mem_open ((formalPunctured T I).toScheme.basicOpen e₂).isOpen h_e2_η
  have h_d_bot : (⟨(⊥ : PrimeSpectrum T), hbot⟩ : (formalPunctured T I).toScheme) ∈
      (formalPunctured T I).toScheme.basicOpen
        (puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀)) :=
    (mem_basicOpen_puncturedFun _ hbot _).mpr
      (by rw [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]; exact constHom_ne_zero hd₀)
  have h_prod_bot : (⟨(⊥ : PrimeSpectrum T), hbot⟩ : (formalPunctured T I).toScheme) ∈
      (formalPunctured T I).toScheme.basicOpen
        (puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) * e₂) := by
    rw [Scheme.basicOpen_mul]; exact ⟨h_d_bot, h_e2_bot⟩
  have heq := he_pow i₂
  change puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) * e₂ = _ * _ * _ ^ N at heq
  rw [h0, zero_pow hN.ne', mul_zero] at heq
  rw [heq, Scheme.basicOpen_zero] at h_prod_bot
  exact h_prod_bot

end BypassRel

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
