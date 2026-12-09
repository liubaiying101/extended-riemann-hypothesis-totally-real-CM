module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.AnalyticCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.OrbComplexEvalHodge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamTheta
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchUnconditional
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactNormRatioAux
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw Orbit Constant-Term Comparison

Relates `rawConstTerm` at `cuspRepToGL pkg.P' (pkg.rep q)` to `FormalQSeries.constCoeffHom Qs`
for the `seamTheta`-scaled orbit complex evaluation `evalViaTriv₁ (η_unr_unconditional …) (orbComplexTriv₁ …)`:

1. `exists_seam_sign`: extracts `s : ℤˣ` with `γ • τ = γ_g • τ` and
   `automorphyFactor 1 γ τ = s * automorphyFactor 1 γ_g τ`.
2. `oc_unconditional_pkg`: `(oc_unconditional P p 𝔫 hg hsqf).pkg = mkPrimeToPCuspPackage p 𝔫`.
3. `rawConstTerm_eq_constCoeff_of_seam`: proves `rawConstTerm` matching from `IsConvergentQSeries`
   at `atImInfty`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter FractionalIdeal IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section SeamRawOrb

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `exists_seam_sign` (Task R0): `classCrossMat P p 𝔫 cl * g_q` and
`orbitElem U.G 𝔫 c₀ 1 (compQ pkg q) * g_q` induce the same Möbius action on `ℍ^F`, and their
weight-1 automorphy factors differ by a constant sign `s : ℤˣ`. -/
theorem exists_seam_sign
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let U := mkTrueSetup P p 𝔫; let pkg := mkPrimeToPCuspPackage p 𝔫
    let g_q := (compat_unconditional P p 𝔫 hg hsqf q).g_q
    let c₀ := orbitBaseClass 𝔫 (orbIdx pkg q); let cl := (pkg.rep q).cl
    let γ := classCrossMat P p 𝔫 cl * g_q
    let γ_g := orbitElem U.G 𝔫 c₀ 1 (compQ pkg q) * g_q
    ∃ s : ℤˣ, ∀ τ : HilbertHalfSpace F,
      γ • τ = γ_g • τ ∧
      automorphyFactor 1 γ τ = ((s : ℤ) : ℂ) * automorphyFactor 1 γ_g τ := by
  intro U pkg g_q c₀ cl γ γ_g
  have hsm : ∀ τ : HilbertHalfSpace F,
      classCrossMat P p 𝔫 cl • τ = orbitElem U.G 𝔫 c₀ 1 (compQ pkg q) • τ := fun τ ↦ by
    have h := classCrossMat_smul P p 𝔫 cl τ
    rwa [← orbIdx_eq_orbitIdxOfClass_rep pkg q, ← compQ_eq_orbitQOfClass_rep pkg q] at h
  obtain ⟨r, hr⟩ := eq_scalarGLF_mul_of_smul_eq (classCrossMat_mem_GL2Plus P p 𝔫 cl)
    (orbitElem_mem_GL2Plus U.G 𝔫 c₀ 1 (compQ pkg q)) hsm
  have hγ_eq : γ = scalarGLF r * γ_g := by
    dsimp only [γ, γ_g]; rw [hr, mul_assoc]
  have hγ_g : γ_g ∈ GL2Plus F :=
    mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ 1 (compQ pkg q))
      (compat_unconditional P p 𝔫 hg hsqf q).hg_pos
  refine ⟨normSignUnit (r : F), fun τ ↦ ⟨?_, ?_⟩⟩
  · rw [hγ_eq, gl2_mul_smul, GeneralCuspSiegel.scalarGLF_smul]
  · rw [hγ_eq, GlobalEval.automorphyFactor_one_mul (GeneralCuspSiegel.scalarGLF_mem_GL2Plus r) hγ_g τ,
      automorphyFactor_one_scalarGLF r (γ_g • τ)]

/-- `(oc_unconditional P p 𝔫 hg hsqf).pkg` coincides definitionally with
`mkPrimeToPCuspPackage p 𝔫`. -/
lemma oc_unconditional_pkg
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    (oc_unconditional P p 𝔫 hg hsqf).pkg = mkPrimeToPCuspPackage p 𝔫 :=
  rfl

private lemma modularForm_eval_cuspMatch_eq {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {γ_g : GL (Fin 2) F} (hγ_g : γ_g ∈ GL2Plus F) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (gcl g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hmatch : g₀ = diagEmb b * (diagEmb γ_g⁻¹ * gcl) * u) (τ : HilbertHalfSpace F) :
    f (b • τ) g₀ =
      automorphyFactor k b⁻¹ (b • τ) * (automorphyFactor k γ_g τ * f (γ_g • τ) gcl) := by
  rw [hmatch, mem_invariantSubmodule_iff.mp hf.1.1.2 u hu]
  have hb_inv : b⁻¹ ∈ GL2Plus F := inv_mem hb.1
  have h1 := modularForm_eval_diagEmb_inv_eq_slash hf hb_inv (diagEmb γ_g⁻¹ * gcl) (b • τ)
  rw [inv_inv] at h1
  have h2 := modularForm_eval_diagEmb_inv_eq_slash hf hγ_g gcl τ
  change f (b • τ) (diagEmb b * (diagEmb γ_g⁻¹ * gcl)) =
    automorphyFactor k b⁻¹ (b • τ) * (automorphyFactor k γ_g τ * f (γ_g • τ) gcl)
  rw [h1]
  change automorphyFactor k b⁻¹ (b • τ) * f (b⁻¹ • (b • τ)) (diagEmb γ_g⁻¹ * gcl) = _
  rw [inv_smul_smul, h2]
  rfl

omit [IsTotallyReal F] in
private lemma normFactor_natCast_eq_pow (P' : PolarizationData F) (k : ℕ) (cl : NarrowClassGroup F) :
    normFactor P' (k : ℤ) cl = (normFactor P' 1 cl) ^ k := by
  have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P'.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  unfold normFactor
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast _ k, ← Real.rpow_mul hpos.le]
  congr 2; push_cast; ring

omit [IsTotallyReal F] in
private lemma normFactor_one_ne_zero (P' : PolarizationData F) (c : NarrowClassGroup F) :
    normFactor P' 1 c ≠ 0 := by
  have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P'.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  unfold normFactor
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'

private lemma seam_weight1_scalar_cancel
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (pkg : PrimeToPCuspPackage F p 𝔫) (q : Quotient (cuspDiaSetoid p 𝔫))
    (s_c : ℤˣ) (b : GL (Fin 2) F) (Θ : ℂ) (τ : HilbertHalfSpace F)
    (hΘ : Θ = seamTheta P pkg q s_c b τ) :
    let c₀ := orbitBaseClass 𝔫 (orbIdx pkg q)
    let A : ℂ := ((normFactorScale P c₀)⁻¹ * discrScale F) ^ Module.finrank ℚ F
    Θ * A * ((s_c : ℤ) : ℂ) =
      (twoPiIPow F 1)⁻¹ * normFactor pkg.P' 1 (pkg.rep q).cl * (automorphyFactor 1 b τ)⁻¹ := by
  intro c₀ A
  have hA_nf : ((normFactorScale P c₀)⁻¹ ^ Module.finrank ℚ F) = (normFactor P 1 c₀)⁻¹ := by
    have h := normFactorScale_inv_pow_inv_eq_normFactor_one P c₀ Geometry.Compactification.card_infinitePlace_eq_finrank
    rw [← h, inv_inv]
  have hA_eq : A = (normFactor P 1 c₀)⁻¹ * discrScale F ^ Module.finrank ℚ F := by
    dsimp only [A]; rw [mul_pow, hA_nf]
  have hd_ne : discrScale F ^ Module.finrank ℚ F ≠ 0 := pow_ne_zero _ (discrScale_ne_zero F)
  have hnf_ne : normFactor P 1 c₀ ≠ 0 := normFactor_one_ne_zero P c₀
  have hs_sq : ((s_c : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s_c with rfl | rfl <;> norm_num
  rw [hΘ, hA_eq]
  dsimp only [seamTheta]
  field_simp [hd_ne, hnf_ne]
  rw [hs_sq]; ring

/-- `rawConstTerm_eq_constCoeff_of_seam` (Task R1): raw constant-term matching at the orbit cusp
representative `pkg.rep q` from convergence of the `seamTheta`-scaled `orbComplexTriv₁` evaluation
against `Qs`. -/
theorem rawConstTerm_eq_constCoeff_of_seam
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (φO' : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO' : φO'.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (q' : ℕ) (r : Fin (pkgHT_unconditional P p 𝔫 hg).m) (q : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow (pkgHT_unconditional P p 𝔫 hg).Q.toPow.toQuot.ℒ_even q').obj ⊗
      (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ℰ_O r, ⊤))
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (Qs : FormalQSeries F M ℂ)
    (s_c : ℤˣ) (b : GL (Fin 2) F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (Θ : ℂ)
    (hb : b ∈ BorelPlus F) (hu : u ∈ K1 𝔫)
    (hmatch : let U := mkTrueSetup P p 𝔫; let pkg := mkPrimeToPCuspPackage p 𝔫
      let c₀ := orbitBaseClass 𝔫 (orbIdx pkg q)
      let g_q := (compat_unconditional P p 𝔫 hg hsqf q).g_q
      cuspRepToGL pkg.P' (pkg.rep q) =
        diagEmb b * (diagEmb (orbitElem U.G 𝔫 c₀ 1 (compQ pkg q) * g_q)⁻¹ *
          componentRep P (pkg.rep q).cl) * u)
    (hΘ : ∀ τ : HilbertHalfSpace F, Θ = seamTheta P (mkPrimeToPCuspPackage p 𝔫) q s_c b τ)
    (hs_c : let U := mkTrueSetup P p 𝔫; let pkg := mkPrimeToPCuspPackage p 𝔫
      let g_q := (compat_unconditional P p 𝔫 hg hsqf q).g_q
      let c₀ := orbitBaseClass 𝔫 (orbIdx pkg q); let cl := (pkg.rep q).cl
      let γ := classCrossMat P p 𝔫 cl * g_q
      let γ_g := orbitElem U.G 𝔫 c₀ 1 (compQ pkg q) * g_q
      ∀ τ : HilbertHalfSpace F,
        γ • τ = γ_g • τ ∧ automorphyFactor 1 γ τ = ((s_c : ℤ) : ℂ) * automorphyFactor 1 γ_g τ) :
    let U := mkTrueSetup P p 𝔫; let pkg := mkPrimeToPCuspPackage p 𝔫
    let pkgHT := pkgHT_unconditional P p 𝔫 hg; let H := hodgeOfPkg pkgHT
    let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let kN : ℕ := 2 * (pkgHT.m * q' + r.1) + 1
    let k : ℤ := 2 * (pkgHT.m * q' + r.1) + 1
    let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO' hφO'
    let t := liftSectionToHodgePowO H pkgHT.Q.hπ_over pkgHT.eℒ q' r s
    let g_q := (compat_unconditional P p 𝔫 hg hsqf q).g_q
    IsConvergentQSeries Qs (fun τ ↦ Θ ^ kN *
      evalViaTriv₁ (η_unr_unconditional P p 𝔫 (orbIdx pkg q) (compQ pkg q) g_q φO' hφO' τ)
        (orbComplexTriv₁ P p 𝔫 hg hsqf φO' hφO' q τ) kN t) →
    normFactor pkg.P' k (pkg.rep q).cl *
        rawConstTerm 𝔫 (ofComponents P k 𝔫 (anOOfLift H pkgHT.Q.hπ_over pkgHT.eℒ C q' r s))
          (cuspRepToGL pkg.P' (pkg.rep q)) =
      FormalQSeries.constCoeffHom Qs := by
  intro U pkg pkgHT H H_lin kN k C t g_q hconv
  let c₀ := orbitBaseClass 𝔫 (orbIdx pkg q)
  let cl := (pkg.rep q).cl
  let γ := classCrossMat P p 𝔫 cl * g_q
  let γ_g := orbitElem U.G 𝔫 c₀ 1 (compQ pkg q) * g_q
  let A : ℂ := ((normFactorScale P c₀)⁻¹ * discrScale F) ^ Module.finrank ℚ F
  let F_mod : AdelicFn F := ofComponents P k 𝔫 (anOOfLift H pkgHT.Q.hπ_over pkgHT.eℒ C q' r s)
  have hgam := anOOfLift_gamma H pkgHT.Q.hπ_over pkgHT.eℒ pkgHT.heℒ C q' r s
  have hhol := anOOfLift_holo H pkgHT.Q.hπ_over pkgHT.eℒ C q' r s
  have hF_mod : F_mod ∈ ModularForms k (K1 𝔫) :=
    ofComponents_mem_ModularForms P hgam hhol
      fun cl' ↦ koecher_isBigO_slash_of_Gamma hg P (hhol cl') (hgam cl')
  have hγ_g : γ_g ∈ GL2Plus F :=
    mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ 1 (compQ pkg q))
      (compat_unconditional P p 𝔫 hg hsqf q).hg_pos
  have hk_cast : (kN : ℤ) = k := by dsimp only [kN, k]; push_cast; rfl
  have hpt (τ : HilbertHalfSpace F) :
      normFactor pkg.P' k cl * F_mod (b • τ) (cuspRepToGL pkg.P' (pkg.rep q)) =
        Θ ^ kN * evalViaTriv₁
          (η_unr_unconditional P p 𝔫 (orbIdx pkg q) (compQ pkg q) g_q φO' hφO' τ)
          (orbComplexTriv₁ P p 𝔫 hg hsqf φO' hφO' q τ) kN t := by
    have hmod := modularForm_eval_cuspMatch_eq hF_mod hb hγ_g hu
      (componentRep P cl) (cuspRepToGL pkg.P' (pkg.rep q)) hmatch τ
    have hcomp : F_mod (γ_g • τ) (componentRep P cl) =
        twoPiIPow F (-k) * evalHodgeRaw C kN t cl (γ_g • τ) := by
      have hc := congrFun (component_ofComponents P hgam cl) (γ_g • τ)
      change F_mod (γ_g • τ) (componentRep P cl) =
        anOOfLift H pkgHT.Q.hπ_over pkgHT.eℒ C q' r s cl (γ_g • τ) at hc
      rw [hc]
      dsimp only [anOOfLift, evalHodgeSectionℂ, kN, k, t]
      change twoPiIPow F (-(2 * (pkgHT.m * q' + r.1) + 1 : ℕ)) * _ = _
      congr 1
    have hev := evalViaTriv₁_orbComplex_eq_automorphyFactor_evalHodgeRaw hg P p 𝔫 hpos hsqf q
      φO' hφO' kN t τ
    dsimp only at hev
    have hb_inv : automorphyFactor 1 b⁻¹ (b • τ) = (automorphyFactor 1 b τ)⁻¹ := by
      have h := GlobalEval.automorphyFactor_one_mul (inv_mem hb.1) hb.1 τ
      rw [inv_mul_cancel, automorphyFactor_one_one] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    have htp : twoPiIPow F (-k) = ((twoPiIPow F 1)⁻¹) ^ kN := by
      rw [← hk_cast]; simp only [twoPiIPow, zpow_one, zpow_neg, zpow_natCast, inv_pow]
    have hnf_pow : normFactor pkg.P' k cl = (normFactor pkg.P' 1 cl) ^ kN := by
      rw [← hk_cast]; exact normFactor_natCast_eq_pow pkg.P' kN cl
    have hsc := seam_weight1_scalar_cancel P p 𝔫 pkg q s_c b Θ τ (hΘ τ)
    have hauto_b : automorphyFactor k b⁻¹ (b • τ) = ((automorphyFactor 1 b τ)⁻¹) ^ kN := by
      rw [← hk_cast, automorphyFactor_natCast_eq_pow kN b⁻¹ (b • τ), hb_inv]
    have hauto_γg : automorphyFactor k γ_g τ = (automorphyFactor 1 γ_g τ) ^ kN := by
      rw [← hk_cast, automorphyFactor_natCast_eq_pow]
    have hauto_γ : automorphyFactor (kN : ℤ) γ τ =
        ((s_c : ℤ) : ℂ) ^ kN * (automorphyFactor 1 γ_g τ) ^ kN := by
      rw [automorphyFactor_natCast_eq_pow, (hs_c τ).2, mul_pow]
    have hscalar : normFactor pkg.P' k cl * automorphyFactor k b⁻¹ (b • τ) *
          automorphyFactor k γ_g τ * twoPiIPow F (-k) =
        Θ ^ kN * (A ^ kN * automorphyFactor (kN : ℤ) γ τ) := by
      rw [hnf_pow, hauto_b, hauto_γg, htp, hauto_γ]
      calc (normFactor pkg.P' 1 cl) ^ kN * ((automorphyFactor 1 b τ)⁻¹) ^ kN *
            (automorphyFactor 1 γ_g τ) ^ kN * ((twoPiIPow F 1)⁻¹) ^ kN
          = ((twoPiIPow F 1)⁻¹ * normFactor pkg.P' 1 cl * (automorphyFactor 1 b τ)⁻¹) ^ kN *
              (automorphyFactor 1 γ_g τ) ^ kN := by
            rw [mul_pow, mul_pow]; ring
        _ = (Θ * A * ((s_c : ℤ) : ℂ)) ^ kN * (automorphyFactor 1 γ_g τ) ^ kN := by
            rw [hsc]
        _ = Θ ^ kN * (A ^ kN * (((s_c : ℤ) : ℂ) ^ kN * (automorphyFactor 1 γ_g τ) ^ kN)) := by
            rw [mul_pow, mul_pow]; ring
    rw [hmod, hcomp, hev, ← (hs_c τ).1]
    calc normFactor pkg.P' k cl *
          (automorphyFactor k b⁻¹ (b • τ) *
            (automorphyFactor k γ_g τ * (twoPiIPow F (-k) * evalHodgeRaw C kN t cl (γ • τ))))
        = (normFactor pkg.P' k cl * automorphyFactor k b⁻¹ (b • τ) *
            automorphyFactor k γ_g τ * twoPiIPow F (-k)) *
            evalHodgeRaw C kN t cl (γ • τ) := by ring
      _ = (Θ ^ kN * (A ^ kN * automorphyFactor (kN : ℤ) γ τ)) *
            evalHodgeRaw C kN t cl (γ • τ) := by rw [hscalar]
      _ = Θ ^ kN * (A ^ kN * automorphyFactor (kN : ℤ) γ τ *
            evalHodgeRaw C kN t cl (γ • τ)) := by ring
  have ht_raw := (((tendsto_rawConstTerm hF_mod (cuspRepToGL pkg.P' (pkg.rep q))).comp
    (tendsto_atImInfty_borel hb)).const_mul (normFactor pkg.P' k cl)).congr (fun τ ↦ hpt τ)
  have ht_q := tendsto_atImInfty_of_isConvergentQSeries hconv
  have : Filter.NeBot (atImInfty (F := F)) := by
    rw [atImInfty]; refine Filter.comap_neBot fun S hS ↦ ?_
    obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS
    choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
    exact ⟨fun w ↦ ⟨((max (1 : ℝ) (m w) : ℝ) : ℂ) * Complex.I, by simp⟩,
      hTS fun w _ ↦ hm w _ (by simp)⟩
  exact tendsto_nhds_unique ht_raw ht_q

end SeamRawOrb

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
