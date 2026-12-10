module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.QSeriesEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalQExpMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.TateSheafGenerators
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.AnalyticDlogUpgrade
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.DiscRescaleEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.NormalizedTateTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.Spec
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ComplexDlogBridge
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI

/-!
# Analytic Convergence Layer: `hconv_std`, `E12(-t)`-Shifted `hconv_orb`, and `hraw_orb`

Provides the adelic cusp-matching and convergence theorems for `S7AnalyticGlueBridgeData`:
1. `E12_mem_BorelPlus`, `modularForm_eval_diagEmb_inv_eq_slash`, `modularForm_eval_E12_shift`,
   `rawConstTerm_diagEmb_E12_mul`, and `modularForm_eval_cuspRepToGL_of_match`.
2. `hconv_std_compat_of_tube_cleared_denom` and `hconv_std_compat_discRescaled` (unshifted
   `hconv_std_compat` cancelling `N(P.t c) * √|disc(F)|`).
3. `hconv_orb_shifted_of_tube_cleared_denom`, `hconv_orb_compat_of_zero_shift` (at `t = 0`),
   and `hraw_orb_of_shifted_isConvergentQSeries`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section AdelicShiftAndGlue

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma E12_mem_BorelPlus (b : F) : E12 b ∈ BorelPlus F :=
  ⟨E12_mem_GL2Plus b, by simp [E12_coe]⟩

lemma modularForm_eval_diagEmb_inv_eq_slash {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (τ : HilbertHalfSpace F) :
    f τ (diagEmb γ⁻¹ * g) = slash k γ (fun z ↦ f z g) τ := by
  have h := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (diagEmb γ⁻¹ * g)) τ
  have hmul : diagEmb γ * (diagEmb γ⁻¹ * g) = g := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [hmul] at h; exact h.symm

lemma modularForm_eval_E12_shift {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (b : F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (τ : HilbertHalfSpace F) :
    f (E12 b • τ) (diagEmb (E12 b) * g) = f τ g := by
  have h := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 (E12 b) (E12_mem_GL2Plus b) g) τ
  have hdet : ((E12 b).det : F) = 1 := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, E12_coe, Matrix.det_fin_two]
  have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w (E12 b)) (τ w) = 1 := by
    simp [UpperHalfPlane.denom, toGLReal, E12_coe]
  rw [slash, automorphyFactor, detNormFactor, hdet, map_one, Rat.cast_one, abs_one,
    Real.one_rpow, Complex.ofReal_one, one_mul,
    Finset.prod_eq_one fun w _ ↦ by rw [hden w, one_zpow], one_mul] at h
  exact h

lemma rawConstTerm_diagEmb_E12_mul {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (b : F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    rawConstTerm 𝔫 f (diagEmb (E12 b) * g) = rawConstTerm 𝔫 f g := by
  have h := rawConstTerm_mul_borel hf (E12_mem_BorelPlus b) g
  have h00 : ((E12 b : Matrix (Fin 2) (Fin 2) F) 0 0) = 1 := by simp [E12_coe]
  have h11 : ((E12 b : Matrix (Fin 2) (Fin 2) F) 1 1) = 1 := by simp [E12_coe]
  have hsgn : borelSign k ℂ (E12 b) = 1 := by
    classical unfold borelSign; simp [h11, map_one, zero_lt_one]
  rw [h00, h11, hsgn, map_one, Rat.cast_one, abs_one, Real.one_rpow, Real.one_rpow,
    one_mul, Complex.ofReal_one, one_mul, one_mul] at h
  exact h

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Translates `spec.hcusp_match q` into the `E12(-t)`-shifted `slash` evaluation and `rawConstTerm`
identity for any `f ∈ ModularForms k (K1 𝔫)`. -/
theorem modularForm_eval_cuspRepToGL_of_match {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {pkg : PrimeToPCuspPackage F p 𝔫}
    {chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (IsLocalRing.maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))}
    (spec : OrbitChartQExpSpec U 𝔫 pkg chartOrb) (q : Quotient (cuspDiaSetoid p 𝔫))
    {k : ℤ} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    let γ_g := orbitElem U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) 1 (compQ pkg q) * spec.g_q q
    ∃ t : F,
      (∀ τ : HilbertHalfSpace F,
        f (E12 (-t) • τ) (cuspRepToGL pkg.P' (pkg.rep q)) =
          f τ (diagEmb γ_g⁻¹ * componentRep P (pkg.rep q).cl)) ∧
      (∀ τ : HilbertHalfSpace F,
        f (E12 (-t) • τ) (cuspRepToGL pkg.P' (pkg.rep q)) =
          slash k γ_g (fun z ↦ f z (componentRep P (pkg.rep q).cl)) τ) ∧
      rawConstTerm 𝔫 f (cuspRepToGL pkg.P' (pkg.rep q)) =
        rawConstTerm 𝔫 f (diagEmb γ_g⁻¹ * componentRep P (pkg.rep q).cl) := by
  intro γ_g
  obtain ⟨t, u, hu, hmatch⟩ := spec.hcusp_match q
  have hγ_g : γ_g ∈ GL2Plus F :=
    mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 _ 1 (compQ pkg q)) (spec.hg_q_gl2 q)
  have hstep (τ : HilbertHalfSpace F) :
      f (E12 (-t) • τ) (cuspRepToGL pkg.P' (pkg.rep q)) =
        f τ (diagEmb γ_g⁻¹ * componentRep P (pkg.rep q).cl) := by
    rw [hmatch, mem_invariantSubmodule_iff.mp hf.1.1.2 u hu, modularForm_eval_E12_shift hf (-t)]
  refine ⟨t, hstep, fun τ ↦ (hstep τ).trans
    (modularForm_eval_diagEmb_inv_eq_slash hf hγ_g _ τ), ?_⟩
  rw [hmatch, rawConstTerm_mul_K1 hf hu, rawConstTerm_diagEmb_E12_mul hf (-t)]

/-- Unshifted `hconv_std_compat` (matching `FinalGlue/Input.lean:324–334`) from a cusp-tube
cleared-denominator identity against `Gdata` (e.g. `evalDataGlob_discRescaled`). -/
theorem hconv_std_compat_of_tube_cleared_denom {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q} (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
    (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ) (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO)
    (q : ℕ) (r : Fin pkgHT.m)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (c : NarrowClassGroup F) {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : ((OC.chart (stdInftyCuspFin P p 𝔫 c)).M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {D_s N_s : FormalQSeries F M_hi ℂ} {fD fN : HilbertHalfSpace F → ℂ}
    (hD_ne : D_s ≠ 0)
    (hmul : D_s * formalQSeriesOfLe hM ℂ (TateCuspData.mapFormalQSeries φO
      (TT.tateQExpLiftLinear q r (stdInftyCuspFin P p 𝔫 c) s₀).1.1) = N_s)
    (hev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
      let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
        H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
      QSeriesEvalP3 D_s τ (fD τ) ∧ QSeriesEvalP3 N_s τ (fN τ) ∧
        fD τ * (twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
          evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)) =
          fN τ) :
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (stdInftyCuspFin P p 𝔫 c) s₀).1.1)
      (fun τ ↦ twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
        evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)) := by
  intro k C
  let fRaw := evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀)
  have hf_gam : ∀ cl, ∀ γ ∈ Gamma P 𝔫 cl, slash (k : ℤ) γ (fRaw cl) = fRaw cl := fun cl γ hγ ↦ by
    have h1 : slash (k : ℤ) γ (twoPiIPow F (-(k : ℤ)) • fRaw cl) =
        twoPiIPow F (-(k : ℤ)) • fRaw cl :=
      anOOfLift_gamma TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ pkgHT.heℒ C q r s₀ cl γ hγ
    rw [show slash (k : ℤ) γ (twoPiIPow F (-(k : ℤ)) • fRaw cl) =
        twoPiIPow F (-(k : ℤ)) • slash (k : ℤ) γ (fRaw cl) from
      (slashLinear (k : ℤ) γ).map_smul _ _] at h1
    exact funext fun τ ↦ mul_left_cancel₀ (twoPiIPow_ne_zero F _) (congrFun h1 τ)
  let F_mod : AdelicFn F := ofComponents P (k : ℤ) 𝔫 fRaw
  have hF_mod : F_mod ∈ ModularForms (k : ℤ) (K1 𝔫) :=
    evalHodgeRaw_mem_ModularForms TT Gdata φO hφO q r s₀
  have hF_eq (τ : HilbertHalfSpace F) : F_mod τ (componentRep P c) = fRaw c τ :=
    congrFun (component_ofComponents P hf_gam c) τ
  have hconv := isConvergentQSeries_of_modularForm_tube_cleared_denom hM hF_mod
    (componentRep P c) (twoPiIPow F (-(k : ℤ)) * normFactor P (k : ℤ) c) _ hD_ne hmul
    (hev.mono fun τ ⟨hD, hN, hrel⟩ ↦ ⟨hD, hN, by rw [hF_eq τ, mul_assoc]; exact hrel⟩)
  simpa only [hF_eq, mul_assoc] using hconv

/-- Specialization of `hconv_std_compat_of_tube_cleared_denom` to `evalDataGlob_discRescaled` on
`mkTrueSetup P p 𝔫`, reducing the evaluation target via `normFactor_mul_evalHodgeRaw_evalDataGlob_discRescaled`
to the unrescaled `evalViaTriv₁` divided by `(2πi)^g · N(P.t c) · √|disc(F)|` to the `k`-th power. -/
theorem hconv_std_compat_discRescaled {hg : 2 ≤ Module.finrank ℚ F}
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫)
    {pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫)}
    {OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q}
    (TT : TrueFormalTateTrivInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT OC)
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (q : ℕ) (r : Fin pkgHT.m)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (c : NarrowClassGroup F) {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : ((OC.chart (stdInftyCuspFin P p 𝔫 c)).M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {D_s N_s : FormalQSeries F M_hi ℂ} {fD fN : HilbertHalfSpace F → ℂ}
    (hD_ne : D_s ≠ 0)
    (hmul : D_s * formalQSeriesOfLe hM ℂ (TateCuspData.mapFormalQSeries φO
      (TT.tateQExpLiftLinear q r (stdInftyCuspFin P p 𝔫 c) s₀).1.1) = N_s)
    (hev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
      let s_k := liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀
      let C₁ := (evalDataGlob_discRescaled hg P p 𝔫 hpos).ofCanonicalEmbedding (hg := hg) (mkTrueSetup P p 𝔫) 𝔫
        pkgHT.Q.toPow.toQuot (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
        (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob pkgHT.m pkgHT.hm φO hφO
      QSeriesEvalP3 D_s τ (fD τ) ∧ QSeriesEvalP3 N_s τ (fN τ) ∧
        ∀ (q₀ : (famUnres_trueSetup P p 𝔫 c).Y ⟶ TT.hodge.U'.toScheme)
          (eω₀ : (InvertibleSheaf.pullback ((famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)).obj TT.hodge.ω ≅
            (InvertibleSheaf.pullback (famUnres_trueSetup P p 𝔫 c).p_U).obj
              (globalHodgeLine (famUnres_trueSetup P p 𝔫 c).S (famUnres_trueSetup P p 𝔫 c).A
                (famUnres_trueSetup P p 𝔫 c).g)),
          HEq q₀ (C₁.q c) → HEq eω₀ (C₁.eω c) →
          fD τ * (((twoPiIPow F 1 *
              ((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
              (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ))⁻¹) ^ k *
            evalViaTriv₁ ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)
              (fiberTriv₁ TT.hodge.ω (famUnres_trueSetup P p 𝔫 c) q₀ eω₀ τ) k s_k) = fN τ) :
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C₁ := (evalDataGlob_discRescaled hg P p 𝔫 hpos).ofCanonicalEmbedding (hg := hg) (mkTrueSetup P p 𝔫) 𝔫
      pkgHT.Q.toPow.toQuot (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob pkgHT.m pkgHT.hm φO hφO
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (stdInftyCuspFin P p 𝔫 c) s₀).1.1)
      (fun τ ↦ twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
        evalHodgeRaw C₁ k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)) :=
  hconv_std_compat_of_tube_cleared_denom TT (evalDataGlob_discRescaled hg P p 𝔫 hpos) φO hφO
    q r s₀ c hM hD_ne hmul (hev.mono fun τ ⟨hD, hN, hrel⟩ ↦ ⟨hD, hN, by
      obtain ⟨q₀, eω₀, hq₀, heω₀, hdisc⟩ := normFactor_mul_evalHodgeRaw_evalDataGlob_discRescaled
        P p 𝔫 hpos pkgHT.Q.toPow.toQuot pkgHT.m pkgHT.hm φO hφO (2 * (pkgHT.m * q + r.1) + 1)
        (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ
      have htp : twoPiIPow F (-((2 * (pkgHT.m * q + r.1) + 1 : ℕ) : ℤ)) =
          ((twoPiIPow F 1)⁻¹) ^ (2 * (pkgHT.m * q + r.1) + 1) := by
        rw [inv_pow, twoPiIPow_one_eq, ← twoPiIPow_natCast_eq]; exact zpow_neg _ _
      rw [hdisc, ← mul_assoc (twoPiIPow F _), htp, ← mul_pow, ← mul_inv_rev,
        mul_comm (_ * _) (twoPiIPow F 1), ← mul_assoc (twoPiIPow F 1)]
      exact hrel q₀ eω₀ hq₀ heω₀⟩)

/-- `E12(-t)`-shifted `hconv_orb` from a cusp-tube cleared-denominator comparison against `Gdata`
at `diagEmb γ_g⁻¹ * componentRep P (OC.pkg.rep q_orb).cl`. -/
theorem hconv_orb_shifted_of_tube_cleared_denom {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q} (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
    (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ) (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO)
    (q : ℕ) (r : Fin pkgHT.m) (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (t : F) {γ_g : GL (Fin 2) F} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (hmatch : cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb) =
      diagEmb (E12 (-t)) * (diagEmb γ_g⁻¹ * componentRep P (OC.pkg.rep q_orb).cl) * u)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : ((OC.chart (Quotient.out q_orb)).M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {D_s N_s : FormalQSeries F M_hi ℂ} {fD fN : HilbertHalfSpace F → ℂ}
    (hD_ne : D_s ≠ 0)
    (hmul : D_s * formalQSeriesOfLe hM ℂ (TateCuspData.mapFormalQSeries φO
      (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1) = N_s)
    (hev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
      let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
        H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
      QSeriesEvalP3 D_s τ (fD τ) ∧ QSeriesEvalP3 N_s τ (fN τ) ∧
        fD τ * (normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
          ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) τ
            (diagEmb γ_g⁻¹ * componentRep P (OC.pkg.rep q_orb).cl)) = fN τ) :
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1)
      (fun τ ↦ normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) (E12 (-t) • τ)
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb))) := by
  intro k C
  let F_mod : AdelicFn F :=
    ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s)
  have hF_mod : F_mod ∈ ModularForms k (K1 𝔫) := anOOfLift_mem_ModularForms TT Gdata φO hφO q r s
  have hconv := isConvergentQSeries_of_modularForm_tube_cleared_denom hM hF_mod
    (diagEmb γ_g⁻¹ * componentRep P (OC.pkg.rep q_orb).cl)
    (normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl) _ hD_ne hmul hev
  have hsh (τ : HilbertHalfSpace F) :
      F_mod (E12 (-t) • τ) (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
        F_mod τ (diagEmb γ_g⁻¹ * componentRep P (OC.pkg.rep q_orb).cl) := by
    rw [hmatch, mem_invariantSubmodule_iff.mp hF_mod.1.1.2 u hu,
      modularForm_eval_E12_shift hF_mod (-t)]
  simpa only [← hsh] using hconv

/-- Exact `hraw_orb` identity deduced from the `E12(-t)`-shifted `hconv_orb` (since `E12 (-t)`
preserves `atImInfty`, the unipotent shift cancels in the constant term). -/
theorem hraw_orb_of_shifted_isConvergentQSeries {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q} (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
    (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ) (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO)
    (q : ℕ) (r : Fin pkgHT.m) (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (t : F)
    (hconv :
      let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
      let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
        H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
      IsConvergentQSeries
        (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1)
        (fun τ ↦ normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
          ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) (E12 (-t) • τ)
            (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)))) :
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        rawConstTerm 𝔫 (ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s))
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      φO (TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s) := by
  intro k C
  let F_mod := ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s)
  have hF_mod : F_mod ∈ ModularForms k (K1 𝔫) := anOOfLift_mem_ModularForms TT Gdata φO hφO q r s
  have ht_raw := ((tendsto_rawConstTerm hF_mod (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb))).comp
    (tendsto_atImInfty_borel (E12_mem_BorelPlus (-t)))).const_mul
      (normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl)
  have ht_q := tendsto_atImInfty_of_isConvergentQSeries hconv
  have hconst : FormalQSeries.constCoeffHom
      (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1) =
      φO (TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s) := rfl
  have : Filter.NeBot (atImInfty (F := F)) := by
    rw [atImInfty]; refine Filter.comap_neBot fun S hS ↦ ?_
    obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS
    choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
    exact ⟨fun w ↦ ⟨((max (1 : ℝ) (m w) : ℝ) : ℂ) * Complex.I, by simp⟩,
      hTS fun w _ ↦ hm w _ (by simp)⟩
  rw [hconst] at ht_q
  exact tendsto_nhds_unique ht_raw ht_q

/-- Unshifted `hconv_orb_compat` (`FinalGlue/Input.lean:335–348`) when `t = 0`. -/
theorem hconv_orb_compat_of_zero_shift {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q} (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
    (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ) (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO)
    (q : ℕ) (r : Fin pkgHT.m) (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (hconv :
      let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
      let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
        H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
      IsConvergentQSeries
        (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1)
        (fun τ ↦ normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
          ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s)
            (E12 (-(0 : F)) • τ) (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)))) :
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1)
      (fun τ ↦ normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) τ
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb))) := by
  have h1 : E12 (-(0 : F)) = 1 := by
    apply Units.ext; rw [neg_zero, E12_coe, Units.val_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  simpa only [h1, one_smul] using hconv

end AdelicShiftAndGlue

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
