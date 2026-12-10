module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowRel
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.KoecherConst
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentMinor
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Koecher Power Relation Descent (`he_pow`) and Nonvanishing

1. `exists_koecherPowRel_of_compat`: combines `rmKoecherConst_on_Uab`,
   `exists_localPowCoord`, `formalQSeries_eq_zero_of_eventually_atImInfty`, and 1-coefficient
   rationality descent from a single nonzero index `i₃` (`compat.h_T i₃ ≠ 0`) to prove `he_pow`:
   `d₀ • e(s_j^{⊗ N}) = n₀ • u_θ j * (h_T j)^N` with `d₀, n₀ ∈ O_unr \ {0}` and
   `u_θ j ∈ Γ(U_formal, ⊤)ˣ`.
2. `compat_h_T_ne_zero_of_nonvanishing`: deduces `puncturedFun T I (compat.h_T i₂) ≠ 0` (`hh₂`)
   from `he_pow` and `η ∈ nonvanishingLocus (ctx.globalMinor i₂)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section KoecherPowDescentMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

private lemma coeff_constHom_mul_p3 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (c : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom c * f).coeff ν = c * f.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν, (FormalQSeries.constHom c).coeff p.1 * f.coeff p.2 = c * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
  · change (if PosSupport.zero M = PosSupport.zero M then c else 0) * f.coeff ν = c * f.coeff ν; simp
  · intro p hp hne
    have hp1 : p.1 ≠ PosSupport.zero M := fun h0 ↦ hne (Prod.ext h0 (Subtype.ext (by
      have hsum := FormalQSeries.mem_posPairs.mp hp
      rw [h0] at hsum; simpa [PosSupport.zero] using hsum)))
    change (if p.1 = PosSupport.zero M then c else 0) * f.coeff p.2 = 0; simp [hp1]
  · intro hmt
    exact absurd (FormalQSeries.mem_posPairs (ν := ν).mpr (by
      change (PosSupport.zero M).1 + ν.1 = ν.1; simp [PosSupport.zero])) hmt

lemma qSeriesEvalP3_constHom_mul_p3 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : ℂ)
    {f : FormalQSeries F M ℂ} {τ : HilbertHalfSpace F} {A : ℂ} (hf : QSeriesEvalP3 f τ A) :
    QSeriesEvalP3 (FormalQSeries.constHom c * f) τ (c * A) :=
  qSeriesEvalP3_mul (qSeriesEvalP3_constHom c τ) hf

lemma qSeriesEvalP3_sub_p3 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f g : FormalQSeries F M ℂ} {τ : HilbertHalfSpace F} {A B : ℂ}
    (hf : QSeriesEvalP3 f τ A) (hg : QSeriesEvalP3 g τ B) :
    QSeriesEvalP3 (f - g) τ (A - B) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  have hneg : -g = FormalQSeries.constHom (-1 : ℂ) * g := by
    ext ν; rw [coeff_constHom_mul_p3]; change -g.coeff ν = (-1 : ℂ) * g.coeff ν; ring
  rw [hneg, show -B = (-1 : ℂ) * B from by ring]
  exact qSeriesEvalP3_add hf (qSeriesEvalP3_constHom_mul_p3 (-1) hg)

lemma thetaCoord_ne_zero_of_landsIn_V' (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)
    {τ : HilbertHalfSpace F} (hτ : New.LandsIn (X.ηU τ) ctx.V') :
    rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ 0 ≠ 0 := by
  let q := X.ηU τ
  obtain ⟨w, hw, hw_eq⟩ := hτ (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  have hpt : (rmThetaNullProj X) (q (IsLocalRing.closedPoint ℂ)) ∈
      (ProjSpace.hyperplaneBundle _).opens ctx.m₀ := by
    have hw0 : ctx.A_V.zeroSection ≫ ctx.j_V = ctx.hV.fromSpec ≫ (rmAbelianScheme X).zeroSection := by
      dsimp only [RMChartMinorCtx.A_V, RMChartMinorCtx.j_V]
      erw [AbelianScheme.zeroSection_baseChange (rmAbelianScheme X) ctx.hV.fromSpec]
      exact Limits.pullback.lift_fst _ _ _
    have h0 := congrArg (fun f : Spec (.of Γ(X.U_ab.toScheme, ctx.V)) ⟶ (rmAbelianScheme X).toScheme ↦
      f w) hw0
    change ctx.j_V (ctx.A_V.zeroSection w) = (rmAbelianScheme X).zeroSection (ctx.hV.fromSpec w) at h0
    have hw' : (rmAbelianScheme X).zeroSection (ctx.hV.fromSpec w) ∈ X.N_U.opens ctx.m₀ := by
      rw [← h0]; exact hw
    change q (IsLocalRing.closedPoint ℂ) ∈
        (rmThetaNullProj X) ⁻¹ᵁ (ProjSpace.hyperplaneBundle _).opens ctx.m₀
    rw [← rmZeroSection_preimage_opens_eq X ctx.m₀]
    change (rmAbelianScheme X).zeroSection (q (IsLocalRing.closedPoint ℂ)) ∈ X.N_U.opens ctx.m₀
    rw [← hw_eq]; exact hw'
  exact ((rmThetaNull_isHomogeneousCoords X τ ctx.m₀).1.mp
    (landsIn_specLocalRing_of_closedPoint q hpt)).ne_zero

/-- **Koecher power relation (`he_pow`) from chart ↔ Fourier compatibility:**
given `hF : 2 ≤ [F : ℚ]`, `e_iso : ω^{⊗ N} ≅ L₀^{⊗ (2N)}`, `compat : RMChartQExpCompat X ctx`,
and any index `i₃` with `compat.h_T i₃ ≠ 0`, produces nonzero `d₀, n₀ ∈ O_unr` and units
`u_θ : κ → Γ(U_formal, ⊤)ˣ` satisfying `d₀ • e(s_j^{⊗ N}) = n₀ • u_θ j * (h_T j)^N`. -/
theorem exists_koecherPowRel_of_compat (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (hF : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMChartMinorCtx X ι_f) [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (compat : RMChartQExpCompat X ctx)
    {N : ℕ} (hN : 0 < N)
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (hi₃ : compat.h_T i₃ ≠ 0) :
    let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
    let I := FormalRingQ0Lat.augIdeal O_unr
    ∃ (d₀ n₀ : O_unr), d₀ ≠ 0 ∧ n₀ ≠ 0 ∧
      ∃ (u_θ : (Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) →
          Γ((formalPunctured T I).toScheme, ⊤)ˣ),
        ∀ j,
          puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) *
            (show Γ((formalPunctured T I).toScheme, ⊤) from
              Scheme.Modules.Hom.app (formalHodgePowTriv X ctx e_iso).hom ⊤
                (Scheme.Modules.tensorPowSection (ctx.globalMinor j) N)) =
          puncturedFun T I (FormalRingQ0Lat.constHom O_unr n₀) *
            (u_θ j : Γ((formalPunctured T I).toScheme, ⊤)) *
            puncturedFun T I (compat.h_T j) ^ N := by
  intro T I
  let _ : IsDomain T := isDomain_formalRingQ0Lat
  obtain ⟨c₀, hc₀⟩ := exists_const_hodge_theta_iso_on_Uab cl he hn hr hr1 i X hF e_iso
  have hk_const (τ : HilbertHalfSpace F) :
      kConstRatio cl he hn hr hr1 i X e_iso τ = (c₀ : ℂ) := by
    let _ : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
        (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    exact (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
      (rmThetaNull_isHomogeneousCoords X τ) (2 * N) _).unique
      (kConstRatio_spec cl he hn hr hr1 i X e_iso τ) (hc₀ τ)
  choose g hg_scheme hg_complex using fun m ↦ exists_localPowCoord X ctx hN e_iso m
  let C_total : ℂˣ := c₀ * compat.C_minor ^ N
  let A_T (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) : T :=
    compat.qExp (g m) * (compat.u_norm : T) ^ N
  have h_series_eq (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
      TateCuspData.mapFormalQSeries compat.φ_unr (A_T m).1.1 =
        FormalQSeries.constHom (C_total : ℂ) *
          TateCuspData.mapFormalQSeries compat.φ_unr ((compat.h_T m) ^ N).1.1 := by
    apply sub_eq_zero.mp
    apply formalQSeries_eq_zero_of_eventually_atImInfty
    filter_upwards [compat.hq_eval (g m), compat.h_minor_eval m] with τ ⟨_, hgτ⟩
      ⟨hτ, u_τ, hu_τ, hm_eval⟩
    dsimp only at hgτ hu_τ hm_eval
    let τ' := compat.τ_cusp τ
    have hθ₀ : rmLevelThetaCoord (P.t cl) e_pol n r τ' ctx.m₀ 0 ≠ 0 :=
      thetaCoord_ne_zero_of_landsIn_V' X ctx hτ
    have hloc := hg_complex m τ' hτ
    rw [hk_const τ'] at hloc
    let θ₀ : ℂ := rmLevelThetaCoord (P.t cl) e_pol n r τ' ctx.m₀ 0
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ')).toOver :=
      liftAddObjRM X (X.ηU τ')
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
      X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ')
    let eval_m : ℂ :=
      hodgeLinePowComplexEval (X.u τ') (rmZeroSectionEq X τ') (Module.finrank ℚ F)
        (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ'))
            (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
            (Module.finrank ℚ F) ℂ (X.ηU τ')).hom.app ⊤
            ((X.ηU τ').pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤
              ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (ctx.localMinor m))))
    let val_h : ℂ := (compat.C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * eval_m
    have heval_eq : eval_m = (compat.C_minor : ℂ) * (u_τ : ℂ)⁻¹ * θ₀ ^ 2 * val_h := by
      have hθ₀' : θ₀ ≠ 0 := hθ₀
      dsimp only [val_h]
      have hc : (compat.C_minor : ℂ) ≠ 0 := Units.ne_zero _
      have hu : (u_τ : ℂ) ≠ 0 := Units.ne_zero _
      field_simp [hc, hu, hθ₀']
    have hval_match : ofSection (g m) (.of ℂ) (X.ηU τ') * (u_τ : ℂ) ^ N =
        (C_total : ℂ) * val_h ^ N := by
      have hloc' : ofSection (g m) (.of ℂ) (X.ηU τ') * θ₀ ^ (2 * N) = (c₀ : ℂ) * eval_m ^ N := hloc
      rw [heval_eq] at hloc'
      have hpow : ((compat.C_minor : ℂ) * (u_τ : ℂ)⁻¹ * θ₀ ^ 2 * val_h) ^ N =
          (compat.C_minor : ℂ) ^ N * (u_τ : ℂ)⁻¹ ^ N * θ₀ ^ (2 * N) * val_h ^ N := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 N]
      rw [hpow] at hloc'
      have hcancel : ofSection (g m) (.of ℂ) (X.ηU τ') =
          (C_total : ℂ) * (u_τ : ℂ)⁻¹ ^ N * val_h ^ N := by
        have hθN : θ₀ ^ (2 * N) ≠ 0 := pow_ne_zero _ hθ₀
        apply mul_right_cancel₀ hθN
        calc ofSection (g m) (.of ℂ) (X.ηU τ') * θ₀ ^ (2 * N)
            = (c₀ : ℂ) * ((compat.C_minor : ℂ) ^ N * (u_τ : ℂ)⁻¹ ^ N * θ₀ ^ (2 * N) *
                val_h ^ N) := hloc'
          _ = ((C_total : ℂ) * (u_τ : ℂ)⁻¹ ^ N * val_h ^ N) * θ₀ ^ (2 * N) := by
              dsimp only [C_total]; push_cast; ring
      rw [hcancel]
      have huN : (u_τ : ℂ)⁻¹ ^ N * (u_τ : ℂ) ^ N = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (Units.ne_zero _), one_pow]
      calc (C_total : ℂ) * (u_τ : ℂ)⁻¹ ^ N * val_h ^ N * (u_τ : ℂ) ^ N
          = (C_total : ℂ) * ((u_τ : ℂ)⁻¹ ^ N * (u_τ : ℂ) ^ N) * val_h ^ N := by ring
        _ = (C_total : ℂ) * val_h ^ N := by rw [huN, mul_one]
    have hA_eval : QSeriesEvalP3 (TateCuspData.mapFormalQSeries compat.φ_unr (A_T m).1.1) τ
        (ofSection (g m) (.of ℂ) (X.ηU τ') * (u_τ : ℂ) ^ N) := by
      have hmap : TateCuspData.mapFormalQSeries compat.φ_unr (A_T m).1.1 =
          TateCuspData.mapFormalQSeries compat.φ_unr (compat.qExp (g m)).1.1 *
            (TateCuspData.mapFormalQSeries compat.φ_unr
              ((compat.u_norm : T).1.1)) ^ N := by
        change TateCuspData.mapFormalQSeries compat.φ_unr
            ((compat.qExp (g m)).1.1 * ((compat.u_norm : T).1.1) ^ N) = _
        rw [map_mul, map_pow]
      rw [hmap]
      exact qSeriesEvalP3_mul hgτ (qSeriesEvalP3_pow hu_τ N)
    have hR_eval : QSeriesEvalP3
        (FormalQSeries.constHom (C_total : ℂ) *
          TateCuspData.mapFormalQSeries compat.φ_unr ((compat.h_T m) ^ N).1.1) τ
        ((C_total : ℂ) * val_h ^ N) := by
      have hmap : TateCuspData.mapFormalQSeries compat.φ_unr ((compat.h_T m) ^ N).1.1 =
          (TateCuspData.mapFormalQSeries compat.φ_unr (compat.h_T m).1.1) ^ N :=
        map_pow _ _ N
      rw [hmap]
      exact qSeriesEvalP3_constHom_mul_p3 (C_total : ℂ) (qSeriesEvalP3_pow hm_eval N)
    have hdiff := qSeriesEvalP3_sub_p3 hA_eval hR_eval
    rwa [hval_match, sub_self] at hdiff
  have hi₃N : (compat.h_T i₃) ^ N ≠ 0 := pow_ne_zero N hi₃
  have hne_coeff : ∃ ν₀ : PosSupport M_hi, ((compat.h_T i₃) ^ N).1.1.coeff ν₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hi₃N
    exact Subtype.ext (Subtype.ext (by ext ν; exact hnone ν))
  obtain ⟨ν₀, hν₀⟩ := hne_coeff
  let d₀ : O_unr := ((compat.h_T i₃) ^ N).1.1.coeff ν₀
  let n₀ : O_unr := (A_T i₃).1.1.coeff ν₀
  have hd₀ : d₀ ≠ 0 := hν₀
  have hrel_c0 : compat.φ_unr n₀ = (C_total : ℂ) * compat.φ_unr d₀ := by
    have h0 := congrArg (fun q : FormalQSeries F M_hi ℂ ↦ q.coeff ν₀) (h_series_eq i₃)
    rwa [coeff_constHom_mul_p3] at h0
  have hn₀ : n₀ ≠ 0 := by
    intro h0
    have hφ0 : compat.φ_unr n₀ = 0 := by rw [h0, map_zero]
    rw [hφ0] at hrel_c0
    rcases mul_eq_zero.mp hrel_c0.symm with hC0 | hd0
    · exact Units.ne_zero C_total hC0
    · exact hd₀ (compat.hφ_unr_inj (hd0.trans (map_zero _).symm))
  have hT_rel (j : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
      FormalRingQ0Lat.constHom O_unr d₀ * A_T j =
        FormalRingQ0Lat.constHom O_unr n₀ * (compat.h_T j) ^ N := by
    apply Subtype.ext; apply Subtype.ext; ext ν
    apply compat.hφ_unr_inj
    have hc_eq : compat.φ_unr ((A_T j).1.1.coeff ν) =
        (C_total : ℂ) * compat.φ_unr (((compat.h_T j) ^ N).1.1.coeff ν) := by
      have h0 := congrArg (fun q : FormalQSeries F M_hi ℂ ↦ q.coeff ν) (h_series_eq j)
      rwa [coeff_constHom_mul_p3] at h0
    have hL : (FormalRingQ0Lat.constHom O_unr d₀ * A_T j).1.1.coeff ν = d₀ * (A_T j).1.1.coeff ν :=
      coeff_constHom_mul_p3 d₀ (A_T j).1.1 ν
    have hR : (FormalRingQ0Lat.constHom O_unr n₀ * (compat.h_T j) ^ N).1.1.coeff ν =
        n₀ * ((compat.h_T j) ^ N).1.1.coeff ν :=
      coeff_constHom_mul_p3 n₀ ((compat.h_T j) ^ N).1.1 ν
    rw [hL, hR, map_mul, map_mul, hc_eq, hrel_c0]; ring
  let pfun : T →+* Γ((formalPunctured T I).toScheme, ⊤) :=
    ((formalPunctured T I).ι.appTop).hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom
  let u_θ_base : Γ((formalPunctured T I).toScheme, ⊤)ˣ :=
    (Units.map pfun.toMonoidHom compat.u_norm)⁻¹ ^ N
  refine ⟨d₀, n₀, hd₀, hn₀, fun _ ↦ u_θ_base, fun j ↦ ?_⟩
  have hp_eq := congrArg pfun (hT_rel j)
  change puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀ * A_T j) =
    puncturedFun T I (FormalRingQ0Lat.constHom O_unr n₀ * (compat.h_T j) ^ N) at hp_eq
  change pfun (FormalRingQ0Lat.constHom O_unr d₀ * A_T j) =
    pfun (FormalRingQ0Lat.constHom O_unr n₀ * (compat.h_T j) ^ N) at hp_eq
  rw [map_mul, map_mul, map_mul, map_pow, map_pow] at hp_eq
  change puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) *
      (puncturedFun T I (compat.qExp (g j)) * pfun (compat.u_norm : T) ^ N) =
    puncturedFun T I (FormalRingQ0Lat.constHom O_unr n₀) *
      puncturedFun T I (compat.h_T j) ^ N at hp_eq
  rw [← compat.hq_pull (g j), ← hg_scheme j] at hp_eq
  let e_app : Γ((formalPunctured T I).toScheme, ⊤) :=
    Scheme.Modules.Hom.app (formalHodgePowTriv X ctx e_iso).hom ⊤
      (Scheme.Modules.tensorPowSection (ctx.globalMinor j) N)
  change puncturedFun T I (FormalRingQ0Lat.constHom O_unr d₀) *
      (e_app * pfun (compat.u_norm : T) ^ N) =
    puncturedFun T I (FormalRingQ0Lat.constHom O_unr n₀) *
      puncturedFun T I (compat.h_T j) ^ N at hp_eq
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

/-- From `he_pow`, nonvanishing of `ctx.globalMinor i₂` at `η_{(ϖ)}` implies `compat.h_T i₂ ≠ 0`. -/
theorem compat_h_T_ne_zero_of_nonvanishing
    {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMChartMinorCtx X ι_f) [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (compat : RMChartQExpCompat X ctx)
    {N : ℕ} (hN : 0 < N)
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    {d₀ n₀ : O_unr} (hd₀ : d₀ ≠ 0)
    (u_θ : (Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) →
      Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)).toScheme, ⊤)ˣ)
    (he_pow : ∀ j,
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (FormalRingQ0Lat.constHom O_unr d₀) *
        (show Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme, ⊤) from
          Scheme.Modules.Hom.app (formalHodgePowTriv X ctx e_iso).hom ⊤
            (Scheme.Modules.tensorPowSection (ctx.globalMinor j) N)) =
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (FormalRingQ0Lat.constHom O_unr n₀) *
        (u_θ j : Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme, ⊤)) *
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) ^ N)
    {i₂ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)}
    (hgen₂ :
      (⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ,
          specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
          (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme) ∈
        ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus
          (ctx.globalMinor i₂)) :
    puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T i₂) ≠ 0 := by
  let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  let _ : IsDomain T := isDomain_formalRingQ0Lat
  have h_mem : specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ ∈ formalPunctured T I :=
    specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
  let η : (formalPunctured T I).toScheme := ⟨_, h_mem⟩
  intro h0
  let e₂ : Γ((formalPunctured T I).toScheme, ⊤) :=
    Scheme.Modules.Hom.app (formalHodgePowTriv X ctx e_iso).hom ⊤
      (Scheme.Modules.tensorPowSection (ctx.globalMinor i₂) N)
  have h_e2_η : η ∈ (formalPunctured T I).toScheme.basicOpen e₂ := by
    have hgen' := hgen₂
    rw [← Scheme.Modules.nonvanishingLocus_tensorPowSection (ctx.globalMinor i₂) hN,
      ← Scheme.Modules.nonvanishingLocus_hom_app (formalHodgePowTriv X ctx e_iso)] at hgen'
    erw [Scheme.Modules.nonvanishingLocus_unit] at hgen'
    exact hgen'
  have hbot : (⊥ : PrimeSpectrum T) ∈ formalPunctured T I :=
    ((PrimeSpectrum.le_iff_specializes _ _).mp
      (bot_le : (⊥ : PrimeSpectrum T) ≤ (show PrimeSpectrum T from
        specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ))).mem_open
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

end KoecherPowDescentMain

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
