module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.QSeriesEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinor
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoord
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPull
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Helpers for the Unramified-Curve Koecher Power Relation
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

section BypassRelHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma coeff_constHom_mul_unr {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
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

lemma qSeriesEval_match_aux {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {N : ℕ} {g_ser u_ser h_ser : FormalQSeries F M_hi ℂ} {τ : HilbertHalfSpace F}
    {g_val θ₀ eval_m : ℂ} {c₀ u_τ C_minor : ℂˣ}
    (hθ₀ : θ₀ ≠ 0)
    (hloc : g_val * θ₀ ^ (2 * N) = (c₀ : ℂ) * eval_m ^ N)
    (hg_ev : QSeriesEvalP3 g_ser τ g_val)
    (hu_τ : QSeriesEvalP3 u_ser τ (u_τ : ℂ))
    (hm_ev : QSeriesEvalP3 h_ser τ ((C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * eval_m)) :
    QSeriesEvalP3 (g_ser * u_ser ^ N - FormalQSeries.constHom ((c₀ * C_minor ^ N : ℂˣ) : ℂ) * h_ser ^ N) τ 0 := by
  let val_h : ℂ := (C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * eval_m
  have heval_eq : eval_m = (C_minor : ℂ) * (u_τ : ℂ)⁻¹ * θ₀ ^ 2 * val_h := by
    dsimp only [val_h]
    have hc : (C_minor : ℂ) ≠ 0 := Units.ne_zero _
    have hu : (u_τ : ℂ) ≠ 0 := Units.ne_zero _
    field_simp [hc, hu, hθ₀]
  have hval_match : g_val * (u_τ : ℂ) ^ N = ((c₀ * C_minor ^ N : ℂˣ) : ℂ) * val_h ^ N := by
    rw [heval_eq] at hloc
    have hpow : ((C_minor : ℂ) * (u_τ : ℂ)⁻¹ * θ₀ ^ 2 * val_h) ^ N =
        (C_minor : ℂ) ^ N * (u_τ : ℂ)⁻¹ ^ N * θ₀ ^ (2 * N) * val_h ^ N := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 N]
    rw [hpow] at hloc
    have hcancel : g_val = ((c₀ * C_minor ^ N : ℂˣ) : ℂ) * (u_τ : ℂ)⁻¹ ^ N * val_h ^ N := by
      apply mul_right_cancel₀ (pow_ne_zero _ hθ₀)
      calc g_val * θ₀ ^ (2 * N)
          = (c₀ : ℂ) * ((C_minor : ℂ) ^ N * (u_τ : ℂ)⁻¹ ^ N * θ₀ ^ (2 * N) * val_h ^ N) := hloc
        _ = (((c₀ * C_minor ^ N : ℂˣ) : ℂ) * (u_τ : ℂ)⁻¹ ^ N * val_h ^ N) * θ₀ ^ (2 * N) := by
            push_cast; ring
    rw [hcancel]
    have huN : (u_τ : ℂ)⁻¹ ^ N * (u_τ : ℂ) ^ N = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (Units.ne_zero _), one_pow]
    calc ((c₀ * C_minor ^ N : ℂˣ) : ℂ) * (u_τ : ℂ)⁻¹ ^ N * val_h ^ N * (u_τ : ℂ) ^ N
        = ((c₀ * C_minor ^ N : ℂˣ) : ℂ) * ((u_τ : ℂ)⁻¹ ^ N * (u_τ : ℂ) ^ N) * val_h ^ N := by ring
      _ = ((c₀ * C_minor ^ N : ℂˣ) : ℂ) * val_h ^ N := by rw [huN, mul_one]
  have hdiff := qSeriesEvalP3_sub_p3
    (qSeriesEvalP3_mul hg_ev (qSeriesEvalP3_pow hu_τ N))
    (qSeriesEvalP3_constHom_mul_p3 ((c₀ * C_minor ^ N : ℂˣ) : ℂ) (qSeriesEvalP3_pow hm_ev N))
  rwa [hval_match, sub_self] at hdiff

lemma minor_eval_subst {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
    {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (u_ser h_ser : FormalQSeries F M_hi ℂ) (C_minor : ℂˣ) (τ : HilbertHalfSpace F)
    {t₁ t₂ : HilbertHalfSpace F} (ht : t₁ = t₂)
    (hm : ∃ (hτ : New.LandsIn (X.ηU t₁) (rmThetaOpen X m₀)) (u_τ : ℂˣ),
        QSeriesEvalP3 u_ser τ (u_τ : ℂ) ∧
        let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU t₁)).toOver := liftAddObjRM X (X.ηU t₁)
        have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
        have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU t₁)
        let θ₀ : ℂ := rmLevelThetaCoord (P.t cl) e_pol n r t₁ m₀ 0
        let eval_m : ℂ :=
          hodgeLinePowComplexEval (X.u t₁) (rmZeroSectionEq X t₁) (Module.finrank ℚ F)
            (rmCardInfinitePlace F) 1
            (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU t₁))
                (Module.finrank ℚ F))).inv.hom.app ⊤)
              ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                (Module.finrank ℚ F) ℂ (X.ηU t₁)).hom.app ⊤
                ((X.ηU t₁).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X m₀) ⊤
                  ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge
                  (gluedLocalMinor X m₀ m))))
        QSeriesEvalP3 h_ser τ ((C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * eval_m)) :
    ∃ (hτ : New.LandsIn (X.ηU t₂) (rmThetaOpen X m₀)) (u_τ : ℂˣ),
      QSeriesEvalP3 u_ser τ (u_τ : ℂ) ∧
      let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU t₂)).toOver := liftAddObjRM X (X.ηU t₂)
      have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
      have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU t₂)
      let θ₀ : ℂ := rmLevelThetaCoord (P.t cl) e_pol n r t₂ m₀ 0
      let eval_m : ℂ :=
        hodgeLinePowComplexEval (X.u t₂) (rmZeroSectionEq X t₂) (Module.finrank ℚ F)
          (rmCardInfinitePlace F) 1
          (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU t₂))
              (Module.finrank ℚ F))).inv.hom.app ⊤)
            ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
              (Module.finrank ℚ F) ℂ (X.ηU t₂)).hom.app ⊤
              ((X.ηU t₂).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X m₀) ⊤
                ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge
                (gluedLocalMinor X m₀ m))))
      QSeriesEvalP3 h_ser τ ((C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * eval_m) := by
  subst ht; exact hm

lemma eq_of_eq_smul_theta {M : Type*} [AddCommGroup M] [Module ℂ M]
    {a c : ℂ} {s x : M} (hs : s ≠ 0) (h1 : x = a • s) (h2 : x = c • s) : a = c := by
  have hsub : (a - c) • s = 0 := by rw [sub_smul, sub_eq_zero]; exact h1.symm.trans h2
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hs)

lemma kConstRatioUnrAt_eq_of_bir_const (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (c₀ : ℂˣ)
    (hc₀ :
      let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
      let e_unr := unramifiedPullbackHodgeThetaIso hg U c
      ∀ (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0),
        let q_unr := liftComplexPtBir U c B φO hφO τ hτ
        let iso_unr := unramifiedPullPowIso U c (rmHodgeLine X) N q_unr
            (liftComplexPtBir_comp_uab U c B φO hφO τ hτ) ≪≫
          (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
          (unramifiedPullPowIso U c (rmThetaNullLine X) (2 * N) q_unr
            (liftComplexPtBir_comp_uab U c B φO hφO τ hτ)).symm
        letI : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
            (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
          Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
        iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
            (by have := U.G.hr3 c; omega) (U.G.i c) X τ N) =
          (c₀ : ℂ) • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
            (rmThetaNull_isHomogeneousCoords X τ) (2 * N))
    (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0) :
    kConstRatioUnrAt hg U c (liftComplexPtBir U c B φO hφO τ hτ) τ
        (liftComplexPtBir_comp_uab U c B φO hφO τ hτ) = (c₀ : ℂ) := by
  let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
      (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  exact eq_of_eq_smul_theta (thetaNullCanPowSection_ne_zero _ _ _ _)
    (kConstRatioUnrAt_spec hg U c (liftComplexPtBir U c B φO hφO τ hτ) τ
      (liftComplexPtBir_comp_uab U c B φO hφO τ hτ))
    (hc₀ τ hτ)


end BypassRelHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
