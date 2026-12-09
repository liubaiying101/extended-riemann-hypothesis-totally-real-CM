module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianQSeries
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.RescaledComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinor
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.OrbitTateTriv
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
import Mathlib.Tactic.Choose

/-!
# Single-Point `dlog`, Convergence, and `TrueAnalyticTateBridgeInput`

Connects unramified-curve formal Tate trivialisations to `AnalyticFrame`:
1. `gluedLocalMinor_complex_eq_dlog_twoPiI`: single-point `ctx_τ : RMChartMinorCtx X (X.ηU τ)`
   complex `dlog` evaluation (`ctx_τ.hodgeLinePowComplexEval_localMinor` via `ThetaChartCompat`)
   normalized by `twoPiIPow F 1`, plus `normFactor` cancellation
   (`normFactor_mul_rescaled_evalViaTriv₁`).
2. `evalHodgeRaw_mem_ModularForms`, `anOOfLift_mem_ModularForms`, `hconv_std_of_cleared_denom`,
   `hraw_orb_of_isConvergentQSeries`, and `hraw_orb_of_cleared_denom` proving `hconv_std` and
   `hraw_orb` via `IsConvergentQSeries` and cleared-denominator `dlog` comparisons.
3. `mkTrueAnalyticTateBridgeInput_of_tateTriv`: constructs `TrueAnalyticTateBridgeInput` from
   `TrueFormalTateTrivInput` (supplied by `mkTrueFormalTateTrivInput_of_optionC`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section SinglePointDlog

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem twoPiIPow_one_eq (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    twoPiIPow F 1 = (2 * Real.pi * Complex.I : ℂ) ^ Module.finrank ℚ F := by
  simp [twoPiIPow, rmCardInfinitePlace F]

theorem twoPiIPow_natCast_eq (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℕ) :
    twoPiIPow F (k : ℤ) = ((2 * Real.pi * Complex.I : ℂ) ^ Module.finrank ℚ F) ^ k := by
  simp [twoPiIPow, rmCardInfinitePlace F]

/-- Single-point `ctx_τ : RMChartMinorCtx X (X.ηU τ)` complex `dlog` evaluation of
`gluedLocalMinor X 0 m` normalized by `twoPiIPow F 1` (invoking `hodgeLinePowComplexEval_gluedLocalMinor`). -/
theorem gluedLocalMinor_complex_eq_dlog_twoPiI
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ}
    {e_pol : F} {he : IsOddPolChoice (P.t cl) p0 e_pol}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (τ : HilbertHalfSpace F) (hτ : New.LandsIn (X.ηU τ) (rmThetaOpen X 0))
    (hθ₀ : rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0 ≠ 0) :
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
    (RMChartMinorCtx.rmCoordSign F : ℂ) * twoPiIPow F 1 *
      (rmThetaDualBasisMatrix (P.t cl) he).det *
      ∑' ν, (rmThetaRawJacDet (P.t cl) he hn hr m
        (zetaLevelComplex (P.t cl) e_pol n r)).coeff ν * eF ν.1 τ := by
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
  dsimp only
  have h := gluedLocalMinor_complex_eq_dlog X m τ hτ hθ₀
  dsimp only at h
  exact h.trans (by rw [← twoPiIPow_one_eq F])

/-- C3 cancellation of `normFactor P (k : ℤ) c` via `rescaleHodgePullbackFamily (normFactorScale P c)`. -/
theorem normFactor_mul_rescaled_evalViaTriv₁
    (P : PolarizationData F) (c : NarrowClassGroup F) {U' : Scheme.{0}}
    (ω : InvertibleSheaf U') (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (hfg : fam.g = Module.finrank ℚ F)
    (τ : HilbertHalfSpace F) (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) :
    normFactor P (k : ℤ) c *
        evalViaTriv₁ (fam.D.η τ ≫ fam.U.ι ≫ q)
          (fiberTriv₁ ω (rescaleHodgePullbackFamily fam (normFactorScale P c)
            (normFactorScale_ne_zero P c)) q eω τ) k s =
      evalViaTriv₁ (fam.D.η τ ≫ fam.U.ι ≫ q) (fiberTriv₁ ω fam q eω τ) k s := by
  have hres := evalViaTriv₁_rescale ω fam q eω (normFactorScale P c)
    (normFactorScale_ne_zero P c) τ k s
  have hcan := normFactorScale_mul_normFactor P c ((rmCardInfinitePlace F).trans hfg.symm) k
  rw [hres, ← mul_assoc, mul_comm (normFactor P (k : ℤ) c), hcan, one_mul]

theorem isConvergentQSeries_smul_twoPiIPow {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ} (k : ℤ)
    (hq : IsConvergentQSeries q (fun τ ↦ twoPiIPow F (-k) * Ffn τ)) :
    IsConvergentQSeries (twoPiIPow F k • q) Ffn := by
  have h1 := hasSum_formalQSeries_mul (isConvergentQSeries_constHom (twoPiIPow F k)) hq
  change IsConvergentQSeries (twoPiIPow F k • q) _ at h1
  have hfn : (fun τ ↦ twoPiIPow F k * (twoPiIPow F (-k) * Ffn τ)) = Ffn := funext fun τ ↦ by
    rw [← mul_assoc, twoPiIPow_mul_inv, one_mul]
  rwa [hfn] at h1

end SinglePointDlog

section ConvergenceAndRawConst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q} (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC)
  (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
  (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ) (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO)
  (q : ℕ) (r : Fin pkgHT.m)

private lemma evalHodgeRaw_gamma
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤)) :
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm φO hφO
    let fRaw := evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s)
    ∀ cl, ∀ γ ∈ Gamma P 𝔫 cl, slash (k : ℤ) γ (fRaw cl) = fRaw cl := by
  intro k C fRaw cl γ hγ
  have h1 := anOOfLift_gamma TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ pkgHT.heℒ C q r s cl γ hγ
  have h1' : slash (k : ℤ) γ (twoPiIPow F (-(k : ℤ)) • fRaw cl) =
      twoPiIPow F (-(k : ℤ)) • fRaw cl := h1
  rw [show slash (k : ℤ) γ (twoPiIPow F (-(k : ℤ)) • fRaw cl) =
      twoPiIPow F (-(k : ℤ)) • slash (k : ℤ) γ (fRaw cl) from
    (slashLinear (k : ℤ) γ).map_smul _ _] at h1'
  exact funext fun τ ↦ mul_left_cancel₀ (twoPiIPow_ne_zero F _) (congrFun h1' τ)

theorem evalHodgeRaw_mem_ModularForms
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤)) :
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm φO hφO
    ofComponents P (k : ℤ) 𝔫
        (evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s)) ∈
      ModularForms (k : ℤ) (K1 𝔫) := by
  intro k C
  let fRaw := evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s)
  have hhol : ∀ c, IsHolomorphic (fRaw c) := evalHodgeRaw_holo C k _
  have hgam := evalHodgeRaw_gamma TT Gdata φO hφO q r s
  exact ofComponents_mem_ModularForms P hgam hhol
    fun c ↦ koecher_isBigO_slash_of_Gamma hg P (hhol c) (hgam c)

theorem anOOfLift_mem_ModularForms
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤)) :
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm φO hφO
    ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) ∈
      ModularForms k (K1 𝔫) := by
  intro k C
  exact ofComponents_mem_ModularForms P
    (anOOfLift_gamma TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ pkgHT.heℒ C q r s)
    (anOOfLift_holo TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s)
    fun c ↦ koecher_isBigO_slash_of_Gamma hg P
      (anOOfLift_holo TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s c)
      (anOOfLift_gamma TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ pkgHT.heℒ C q r s c)

/-- Cleared-denominator criterion for `hconv_std` at standard-`∞` cusp `c` for any formal series
`q_ser : FormalQSeries F M₀ O'` (including unshifted standard-`∞` chart expansions). -/
theorem hconv_std_of_cleared_denom
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (c : NarrowClassGroup F) {M₀ M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (q_ser : FormalQSeries F M₀ (levelCoverTrue U 𝔫).E.O')
    (hM : (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {D_s N_s : FormalQSeries F M_hi ℂ} {fD fN : HilbertHalfSpace F → ℂ}
    (hD_ne : D_s ≠ 0) (hD_conv : IsConvergentQSeries D_s fD) (hN_conv : IsConvergentQSeries N_s fN)
    (hmul : D_s * formalQSeriesOfLe hM ℂ (TateCuspData.mapFormalQSeries φO q_ser) = N_s)
    {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
      let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm φO hφO
      fD τ * (twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
        evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)) =
        fN τ) :
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm φO hφO
    IsConvergentQSeries
      (twoPiIPow F (k : ℤ) • TateCuspData.mapFormalQSeries φO q_ser)
      (fun τ ↦ normFactor P (k : ℤ) c *
        evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ) := by
  intro k C
  let F_mod : AdelicFn F := normFactor P (k : ℤ) c • ofComponents P (k : ℤ) 𝔫
    (evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀))
  have hF_mod : F_mod ∈ ModularForms (k : ℤ) (K1 𝔫) :=
    (ModularForms (k : ℤ) (K1 𝔫)).smul_mem _ (evalHodgeRaw_mem_ModularForms TT Gdata φO hφO q r s₀)
  have hF_eq (τ : HilbertHalfSpace F) :
      F_mod τ (componentRep P c) = normFactor P (k : ℤ) c *
        evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ := by
    have hcomp := congrFun (component_ofComponents P (evalHodgeRaw_gamma TT Gdata φO hφO q r s₀) c) τ
    change normFactor P (k : ℤ) c * component P c (ofComponents P (k : ℤ) 𝔫 (evalHodgeRaw C k
      (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀))) τ = _
    rw [hcomp]
  have hconv0 := isConvergentQSeries_of_cleared_denom_modularForm hM φO hF_mod
    (g₀ := componentRep P c) q_ser
    hD_ne hD_conv hN_conv hmul (by
      filter_upwards [hev] with z hz; dsimp only at hz ⊢; rw [hF_eq _]; exact hz)
  refine isConvergentQSeries_smul_twoPiIPow (k : ℤ) ?_
  simpa only [hF_eq] using hconv0

/-- Constant-term `hraw_orb` deduced directly from `IsConvergentQSeries` at the orbit cusp rep. -/
theorem hraw_orb_of_isConvergentQSeries (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (hconv :
      let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
      let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm φO hφO
      IsConvergentQSeries
        (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1)
        (fun τ ↦ normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
          ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) τ
            (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)))) :
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm φO hφO
    normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        rawConstTerm 𝔫 (ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s))
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      φO (TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s) := by
  intro k C
  let F_mod := ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s)
  have hF_mod : F_mod ∈ ModularForms k (K1 𝔫) := anOOfLift_mem_ModularForms TT Gdata φO hφO q r s
  have ht_raw := (tendsto_rawConstTerm hF_mod (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb))).const_mul
    (normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl)
  have ht_q := tendsto_atImInfty_of_isConvergentQSeries hconv
  have hconst : FormalQSeries.constCoeffHom
      (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1) =
      φO (TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s) := rfl
  have : Filter.NeBot (atImInfty (F := F)) := by
    rw [atImInfty]
    refine Filter.comap_neBot fun t ht ↦ ?_
    obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp ht
    choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
    exact ⟨fun w ↦ ⟨((max (1 : ℝ) (m w) : ℝ) : ℂ) * Complex.I, by simp⟩,
      hTS fun w _ ↦ hm w _ (by simp)⟩
  rw [hconst] at ht_q
  exact tendsto_nhds_unique ht_raw ht_q

/-- Cleared-denominator criterion for `hraw_orb` at orbit representative `q_orb`. -/
theorem hraw_orb_of_cleared_denom (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : ((OC.chart (Quotient.out q_orb)).M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {D_s N_s : FormalQSeries F M_hi ℂ} {fD fN : HilbertHalfSpace F → ℂ}
    (hD_ne : D_s ≠ 0) (hD_conv : IsConvergentQSeries D_s fD) (hN_conv : IsConvergentQSeries N_s fN)
    (hmul : D_s * formalQSeriesOfLe hM ℂ (TateCuspData.mapFormalQSeries φO
        (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1) = N_s)
    {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
      let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm φO hφO
      fD τ * (normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) τ
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb))) = fN τ) :
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm φO hφO
    normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        rawConstTerm 𝔫 (ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s))
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      φO (TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s) := by
  intro k C
  let F_mod : AdelicFn F := (twoPiIPow F k * normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl) •
    ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s)
  have hF_mod : F_mod ∈ ModularForms k (K1 𝔫) :=
    (ModularForms k (K1 𝔫)).smul_mem _ (anOOfLift_mem_ModularForms TT Gdata φO hφO q r s)
  have hF_eq (τ : HilbertHalfSpace F) :
      twoPiIPow F (-k) * F_mod τ (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
        normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
          ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) τ
            (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) := by
    change twoPiIPow F (-k) * ((twoPiIPow F k * normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl) *
        ofComponents P k 𝔫 (anOOfLift TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ C q r s) τ
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb))) = _
    rw [← mul_assoc, ← mul_assoc, twoPiIPow_inv_mul, one_mul]
  have hconv := isConvergentQSeries_of_cleared_denom_modularForm hM φO hF_mod
    (g₀ := cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb))
    (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1
    hD_ne hD_conv hN_conv hmul (by
      filter_upwards [hev] with z hz; dsimp only at hz ⊢; rw [hF_eq _]; exact hz)
  refine hraw_orb_of_isConvergentQSeries TT Gdata φO hφO q r q_orb s ?_
  simpa only [hF_eq] using hconv

end ConvergenceAndRawConst

section OptionCAnalyticAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}

/-- Assembles `TrueAnalyticTateBridgeInput U 𝔫 pkgHT OC E` from `TT`, `evalDataGlob`, `wTriv`,
`hbdry_orb`, and convergence compatibility at `stdInftyCuspFin` and `Quotient.out q_orb`. -/
def mkTrueAnalyticTateBridgeInput_of_tateTriv
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
      (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm) hpos)
    (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC)
    (evalDataGlob : HPosProp F p 𝔫 → GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
    (wTriv : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ)
    (hwTriv : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → wTriv c₁ = wTriv c₂)
    (hconv_std_compat : ∀ (hpos : HPosProp F p 𝔫) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
      (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin pkgHT.m)
      (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
      (c : NarrowClassGroup F),
      let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
      let C := (evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
        H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
      IsConvergentQSeries
        (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (stdInftyCuspFin P p 𝔫 c) s₀).1.1)
        (fun τ ↦ twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
          evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)))
    (hconv_orb_compat : ∀ (hpos : HPosProp F p 𝔫) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
      (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin pkgHT.m)
      (q_orb : Quotient (cuspDiaSetoid p 𝔫))
      (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (mkS7HodgeSheafODataTrue hg U 𝔫
        pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm).ℰ_O r, ⊤)),
      let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
      let C := (evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
        H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
      IsConvergentQSeries
        (TateCuspData.mapFormalQSeries φO (TT.tateQExpLiftLinear q r (Quotient.out q_orb) s).1.1)
        (fun τ ↦ normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
          ofComponents P k 𝔫 (anOOfLift (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot
            H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm) pkgHT.Q.hπ_over pkgHT.eℒ C q r s) τ
            (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb))))
    (hbdry_orb : ∀ (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin pkgHT.m)
      (q_orb : Quotient (cuspDiaSetoid p 𝔫))
      (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (mkS7HodgeSheafODataTrue hg U 𝔫
        pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm).ℰ_O r, ⊤)),
      (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData (mkS7HodgeSheafODataTrue
          hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm) E) hpos
          (htrivO₀_of_boundaryData U 𝔫 pkgHT.Q OC (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot
            H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm) E wTriv hwTriv) q r s).1
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
        (tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' (Quotient.out q_orb) :
          (levelCoverTrue U 𝔫).E.O') * TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s) :
    TrueAnalyticTateBridgeInput U 𝔫 pkgHT OC E where
  TT := TT
  evalDataGlob := evalDataGlob
  wTriv := wTriv
  hwTriv := hwTriv
  stdM c := (OC.chart (stdInftyCuspFin P p 𝔫 c)).M_hi
  stdQExpLinear := stdQExpLinearOfTateTriv TT
  hconv_std hpos φO hφO q r s₀ c :=
    isConvergentQSeries_smul_twoPiIPow _ (hconv_std_compat hpos φO hφO q r s₀ c)
  hraw_orb hpos φO hφO q r q_orb s :=
    hraw_orb_of_isConvergentQSeries TT (evalDataGlob hpos) φO hφO q r q_orb s
      (hconv_orb_compat hpos φO hφO q r q_orb s)
  hbdry_orb := hbdry_orb

end OptionCAnalyticAssembly
