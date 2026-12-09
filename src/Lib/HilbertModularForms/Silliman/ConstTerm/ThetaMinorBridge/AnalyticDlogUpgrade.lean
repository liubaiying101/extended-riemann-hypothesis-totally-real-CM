module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianVoronoi
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ComplexDlogBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinor
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.DualBasisDet
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinorTubeQSeries
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.QExpNorm
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticChartCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactDescent
import Mathlib.Tactic.Ring

/-!
# Exact Standard-`∞` `dlog` Normalization & Cusp-Tube Convergence Upgrade

1. `CMinorNormProp` & `gluedLocalMinor_complex_eq_dlog_disc`: exact standard-`∞` (`m₀ = 0`)
   `C_minor = ± (2πi)^g · N(P.t cl) · √|disc(F)|` formula combining
   `gluedLocalMinor_complex_eq_dlog_twoPiI` and `det_rmThetaDualBasisMatrix_eq_sign_mul`.
2. `std_voronoi_hunit₃`: Voronoi special-fiber nonvanishing for a standard-`∞` chart.
3. `isConvergentQSeries_of_modularForm_tube_cleared_denom` &
   `isConvergentQSeries_of_modularForm_and_atImInfty`: upgrades cusp-tube (`atImInfty`)
   cleared-denominator or direct `QSeriesEvalP3` matching to global `IsConvergentQSeries` on `ℍ^g`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing MonoidalCategory NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section DlogAndTubeUpgrade

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Explicit `C_minor` normalization hypothesis matching
`(2πi)^g · N(P.t cl) · N(𝔟) · √|disc(F)|` up to `φO (O_unrˣ)`. -/
def CMinorNormProp (P : PolarizationData F) (cl : NarrowClassGroup F)
    (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {O_unr : Type} [CommRing O_unr]
    (φO : O_unr →+* ℂ) (C_minor : ℂˣ) : Prop :=
  ∃ u : O_unrˣ,
    (C_minor : ℂ) = φO (u : O_unr) * twoPiIPow F 1 *
      ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
      ((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
      (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)

/-- Standard-`∞` (`m₀ = 0`) exact `dlog` evaluation of `gluedLocalMinor` with explicit
`(2πi)^g · N(P.t cl) · √|disc(F)|` factor (combining `gluedLocalMinor_complex_eq_dlog_twoPiI` and
`det_rmThetaDualBasisMatrix_eq_sign_mul`). -/
theorem gluedLocalMinor_complex_eq_dlog_disc
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ}
    {e_pol : F} {he : IsOddPolChoice (P.t cl) p0 e_pol}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))] :
    ∃ s : ℤˣ, ∀ (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
      (τ : HilbertHalfSpace F) (hτ : New.LandsIn (X.ηU τ) (rmThetaOpen X 0))
      (_hθ₀ : rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0 ≠ 0),
      let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
      have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
      have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
      (rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0) ^ (Module.finrank ℚ F) *
        hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
          (rmCardInfinitePlace F) 1
          (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
              (Module.finrank ℚ F))).inv.hom.app ⊤)
            ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
              (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
              ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤
                ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (gluedLocalMinor X 0 m)))) =
      (RMChartMinorCtx.rmCoordSign F : ℂ) * ((s : ℤ) : ℂ) * twoPiIPow F 1 *
        ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
        (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) *
        ∑' ν, (rmThetaRawJacDet (P.t cl) he hn hr m
          (zetaLevelComplex (P.t cl) e_pol n r)).coeff ν * eF ν.1 τ := by
  obtain ⟨s, hs⟩ := det_rmThetaDualBasisMatrix_eq_sign_mul (P.t cl) he
  refine ⟨s, fun m τ hτ hθ₀ ↦ ?_⟩
  have h := gluedLocalMinor_complex_eq_dlog_twoPiI X m τ hτ hθ₀
  dsimp only at h ⊢
  rw [h, hs]; ring

/-- The standard-`∞` `dlog` constant `rmCoordSign F * s * twoPiIPow F 1 * N(P.t cl) * √|disc(F)|`
satisfies `CMinorNormProp P cl 1 φO` with unit `u ∈ {±1} ⊆ O_unrˣ`. -/
lemma cMinorNormProp_std (P : PolarizationData F) (cl : NarrowClassGroup F)
    {O_unr : Type} [CommRing O_unr] (φO : O_unr →+* ℂ) (s : ℤˣ) (C_minor : ℂˣ)
    (hC : (C_minor : ℂ) = (RMChartMinorCtx.rmCoordSign F : ℂ) * ((s : ℤ) : ℂ) * twoPiIPow F 1 *
      ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
      (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)) :
    CMinorNormProp P cl 1 φO C_minor := by
  have hsq : RMChartMinorCtx.rmCoordSign F * RMChartMinorCtx.rmCoordSign F = 1 :=
    Int.cast_injective (α := ℂ) (by simpa [sq] using RMChartMinorCtx.rmCoordSign_sq F)
  let cs : ℤˣ := ⟨RMChartMinorCtx.rmCoordSign F, RMChartMinorCtx.rmCoordSign F, hsq, hsq⟩
  let u_int : ℤˣ := cs * s
  refine ⟨Units.map (Int.castRingHom O_unr).toMonoidHom u_int, ?_⟩
  have hφu : φO ((Units.map (Int.castRingHom O_unr).toMonoidHom u_int : O_unrˣ) : O_unr) =
      (RMChartMinorCtx.rmCoordSign F : ℂ) * ((s : ℤ) : ℂ) := by
    change φO ((u_int : ℤ) : O_unr) = _
    rw [map_intCast]; dsimp only [u_int, cs, Units.val_mul]; push_cast; rfl
  rw [hC, hφu, Units.val_one, map_one, Rat.cast_one, mul_one]

/-- Standard-`∞` Voronoi special-fiber nonvanishing for a chart whose `h_T` matches
`rmThetaRawJacDet` up to a unit on a Voronoi tuple. -/
theorem std_voronoi_hunit₃
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ}
    {e_pol : F} (he : IsOddPolChoice (P.t cl) p0 e_pol)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_hi : M_hi = rmThetaQLattice (P.t cl) he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    {p_prime : ℕ} (hp : p_prime.Prime) (hJ : ∀ z : ℤ, (z : O_unr) ∈ Ideal.span {ϖ} → (p_prime : ℤ) ∣ z)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    (h_T : (Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) →
      FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
    (hP5 : ∀ (c_v : Fin (Module.finrank ℚ F) →
          ((invMulP (P.t cl) he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ),
      (∀ k, (c_v k : F) ∈ voronoiSet
        (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
        (((invMulP (P.t cl) he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
        (traceForm e_pol) (r * n : ℕ)) →
      ∃ (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
        (ζ : O_unrˣ) (u_det : O_unr), IsUnit u_det ∧ ∀ μ : PosSupport M_hi,
        (h_T i₃).1.1.coeff μ =
          u_det * (hM_hi ▸ rmThetaRawJacDet (P.t cl) he hn hr
            (voronoiLevelIndex (P.t cl) he hn hr c_v) ζ).coeff μ) :
    ∃ i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n),
      (⟨specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ,
          specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
        (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr)).toScheme) ∈
        (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr)).toScheme.basicOpen
          (puncturedFun _ (FormalRingQ0Lat.augIdeal O_unr) (h_T i₃)) := by
  obtain ⟨c_v, hc_vor, hc_det⟩ :=
    exists_rmJacobian_det_not_mem_span (P.t cl) he hn hr hr1 hp hJ
  obtain ⟨i₃, ζ, u_det, hu_det, hdet_eq⟩ := hP5 c_v hc_vor
  obtain ⟨A, ν, u, _, _, hν, hsupp, hu, hlead, hA_det⟩ :=
    rmThetaRawJacDet_voronoi_hP5 (P.t cl) he hn hr hM_hi ζ c_v hc_vor
  obtain ⟨μ, hμ⟩ := hc_det A ν hν hsupp u hu hlead
  have hμ_i₃ : (h_T i₃).1.1.coeff μ ∉ Ideal.span {ϖ} := by
    rw [hdet_eq μ, ← hA_det μ, Ideal.unit_mul_mem_iff_mem (Ideal.span {ϖ}) hu_det]; exact hμ
  exact ⟨i₃, mem_basicOpen_specialFiberPointOfDVR_of_coeff_not_mem
    (FormalRingQ0Lat.augIdeal O_unr) ϖ hϖ
    (specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos) (h_T i₃) ⟨μ, hμ_i₃⟩⟩

private lemma formalQSeriesOfLe_trans {M₁ M₂ M₃ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h₁₂ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (h₂₃ : (M₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₃)
    (q : FormalQSeries F M₁ ℂ) :
    formalQSeriesOfLe h₂₃ ℂ (formalQSeriesOfLe h₁₂ ℂ q) = formalQSeriesOfLe (h₁₂.trans h₂₃) ℂ q := by
  classical
  apply FormalQSeries.ext; funext ν
  change (if h : ν.1 ∈ (M₂ : FractionalIdeal (𝓞 F)⁰ F) then
      (if h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h', ν.2.2⟩ else 0) else 0) =
    if h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h', ν.2.2⟩ else 0
  by_cases h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
  · rw [dite_eq_left (h₁₂ h'), dite_eq_left h']
  · by_cases h : ν.1 ∈ (M₂ : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left h, dite_eq_right h']
    · rw [dite_eq_right h, dite_eq_right h']

/-- Upgrades a cusp-tube (`atImInfty`) cleared-denominator identity `D_s * q = N_s` against a
scaled modular form `α * f τ g₀` to global `IsConvergentQSeries` on all of `ℍ^g`. -/
theorem isConvergentQSeries_of_modularForm_tube_cleared_denom
    {M₁ M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (α : ℂ) (q : FormalQSeries F M₁ ℂ)
    {D_s N_s : FormalQSeries F M_hi ℂ} {fD fN : HilbertHalfSpace F → ℂ}
    (hD_ne : D_s ≠ 0) (hmul : D_s * formalQSeriesOfLe hM₁ ℂ q = N_s)
    (hev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      QSeriesEvalP3 D_s τ (fD τ) ∧ QSeriesEvalP3 N_s τ (fN τ) ∧
        fD τ * (α * f τ g₀) = fN τ) :
    IsConvergentQSeries q (fun τ ↦ α * f τ g₀) := by
  let M_f := dualFracUnit (cuspPeriodIdeal 𝔫 g₀)
  obtain ⟨_, M_sup, _, hMhi_le, hMf_le, _⟩ := exists_commonLatticeRefinement M_hi M_f
  let : IsDomain (FormalQSeries F M_sup ℂ) := isDomain_formalQSeries
  have hM₁_sup : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := hM₁.trans hMhi_le
  have hD_sup_ne : formalQSeriesOfLe hMhi_le ℂ D_s ≠ 0 := fun h0 ↦
    hD_ne (formalQSeriesOfLe_inj hMhi_le ℂ (h0.trans (map_zero _).symm))
  let Q_f : FormalQSeries F M_sup ℂ :=
    formalQSeriesOfLe hMf_le ℂ (FormalQSeries.constHom α * fourierFormalQSeries 𝔫 f g₀)
  have hQf_conv : IsConvergentQSeries Q_f (fun τ ↦ α * f τ g₀) := fun τ ↦
    qSeriesEvalP3_formalQSeriesOfLe hMf_le _
      (qSeriesEvalP3_constHom_mul_p3 α (modularForm_isConvergentQSeries hf g₀ τ))
  obtain ⟨Y₀, hY₀, htube⟩ := exists_tube_of_eventually_atImInfty hev
  have hprod_eq : formalQSeriesOfLe hMhi_le ℂ D_s * Q_f = formalQSeriesOfLe hMhi_le ℂ N_s :=
    qSeries_eq_of_eval_on_tube hY₀
      (fun τ hτ ↦ by
        obtain ⟨hD, _, hrel⟩ := htube τ hτ
        simpa only [hrel] using
          qSeriesEvalP3_mul (qSeriesEvalP3_formalQSeriesOfLe hMhi_le D_s hD) (hQf_conv τ))
      (fun τ hτ ↦ qSeriesEvalP3_formalQSeriesOfLe hMhi_le N_s (htube τ hτ).2.1)
  have hmul_sup : formalQSeriesOfLe hMhi_le ℂ D_s * formalQSeriesOfLe hM₁_sup ℂ q =
      formalQSeriesOfLe hMhi_le ℂ N_s := by
    rw [← formalQSeriesOfLe_trans hM₁ hMhi_le q, ← map_mul, hmul]
  have hq_eq : formalQSeriesOfLe hM₁_sup ℂ q = Q_f :=
    mul_left_cancel₀ hD_sup_ne (hmul_sup.trans hprod_eq.symm)
  exact isConvergentQSeries_of_formalQSeriesOfLe hM₁_sup (hq_eq.symm ▸ hQf_conv)

/-- Direct `atImInfty` specialization of `isConvergentQSeries_of_modularForm_tube_cleared_denom`. -/
theorem isConvergentQSeries_of_modularForm_and_atImInfty
    {M₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (α : ℂ) (q : FormalQSeries F M₁ ℂ)
    (hev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, QSeriesEvalP3 q τ (α * f τ g₀)) :
    IsConvergentQSeries q (fun τ ↦ α * f τ g₀) := by
  classical
  let : IsDomain (FormalQSeries F M₁ ℂ) := isDomain_formalQSeries
  have hid : formalQSeriesOfLe (le_refl (M₁ : FractionalIdeal (𝓞 F)⁰ F)) ℂ q = q :=
    FormalQSeries.ext (funext fun ν ↦ dite_eq_left ν.2.1)
  exact isConvergentQSeries_of_modularForm_tube_cleared_denom le_rfl hf g₀ α q
    (D_s := 1) (N_s := q) (fD := fun _ ↦ 1) (fN := fun τ ↦ α * f τ g₀)
    one_ne_zero (by rw [one_mul, hid])
    (hev.mono fun τ hτ ↦ ⟨by
      rw [← map_one (FormalQSeries.constHom (M := M₁))]
      exact isConvergentQSeries_constHom (M := M₁) (1 : ℂ) τ, hτ, one_mul _⟩)

end DlogAndTubeUpgrade

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
