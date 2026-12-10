module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorHodgeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactCuspMinorVoronoi
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactNormRatioAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchLattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Weight-1 Normalization Ratio (`ExactNormRatio`)

Proves `exact_weight1_norm_ratio`, matching `C_orb` (from `evenCuspDlogConst` + `factorCrossMat`) and
`C_an` (from `fiberTriv₁_trueSetup_eq_orbitTriv₀` + `normFactor P' 1 cl` + general `BorelPlus` cusp
equivalence) up to the explicit `ℤ`-scalar `s_tot * N(𝔞_j) * N(pkg.J q) ∈ U.S.OUnrˣ`.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section NormRatio

variable {F : Type} [Field F] [NumberField F]

private lemma detNormFactor_one_eq_rpow (γ : GL (Fin 2) F) :
    detNormFactor 1 γ = ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  simp [detNormFactor]

private lemma detNormFactor_one_mul (γ₁ γ₂ : GL (Fin 2) F) :
    detNormFactor 1 (γ₁ * γ₂) = detNormFactor 1 γ₁ * detNormFactor 1 γ₂ := by
  unfold detNormFactor; rw [← Complex.ofReal_mul]; congr 1
  simp only [map_mul, Units.val_mul, Rat.cast_mul, abs_mul]
  exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)

private lemma detNormFactor_one_inv (γ : GL (Fin 2) F) :
    detNormFactor 1 γ⁻¹ = (detNormFactor 1 γ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← detNormFactor_one_mul, mul_inv_cancel]; simp [detNormFactor]

private lemma absNorm_real_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))

private lemma rpow_half_mul_self_eq (x : ℝ) (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_add' hx (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-- Exact weight-1 complex normalization ratio between `C_orb` and `C_an`: they agree up to the
explicit `ℤ`-scalar `s_tot * N(𝔞_j) * N(pkg.J q)` (a unit in `(mkTrueSetup P p 𝔫).S.OUnr`). -/
theorem exact_weight1_norm_ratio [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (pkg : PrimeToPCuspPackage F p 𝔫)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (o : OrbitIndex 𝔫) (ho : o = orbitIdxOfClass 𝔫 (pkg.rep q_orb).cl)
    (q₀ : OrbitQ 𝔫) (hq₀ : q₀ = orbitQOfClass 𝔫 (pkg.rep q_orb).cl)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (g_q : GL (Fin 2) F)
    {m_s : F} (hm_s : m_s ∈ (periodIdeal P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) :
      FractionalIdeal (𝓞 F)⁰ F))
    {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (hmatch : cuspRepToGL pkg.P' (pkg.rep q_orb) =
      diagEmb b *
        (diagEmb (orbitElem (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) 1 q₀ * g_q)⁻¹ *
          componentRep P (pkg.rep q_orb).cl) * u)
    (s_sign : ℤˣ) (s_j : ℤˣ) (s_c : ℤˣ) :
    let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
    let γ_j := factorCrossMat P p 𝔫 o j; let 𝔞_j := factorCrossIdeal P p 𝔫 o j
    let γ' := E12 m_s * (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q)
    let C_orb : ℂ := (evenCuspDlogConst P c_j γ' s_sign)⁻¹ * detNormFactor 1 γ_j * ((s_j : ℤ) : ℂ)
    ∃ s_tot : ℤˣ, ∀ τ : HilbertHalfSpace F,
      (((s_tot : ℤ) : ℂ) * (Ideal.absNorm 𝔞_j : ℂ) *
          (Ideal.absNorm (pkg.J q_orb : Ideal (𝓞 F)) : ℂ)) * C_orb =
        ((s_c : ℤ) : ℂ) * (twoPiIPow F 1)⁻¹ * ((discrScale F ^ Module.finrank ℚ F)⁻¹) *
          normFactor P 1 c₀ * normFactor pkg.P' 1 (pkg.rep q_orb).cl *
          (automorphyFactor 1 b τ)⁻¹ := by
  subst ho; subst hq₀
  intro U c₀ c_j γ_j 𝔞_j γ' C_orb
  let 𝒜 := pkg.rep q_orb; let cl := 𝒜.cl
  let o := orbitIdxOfClass 𝔫 cl; let q₀ := orbitQOfClass 𝔫 cl
  let γ_c := classCrossMat P p 𝔫 cl; let 𝔞_c := classCrossIdeal P p 𝔫 cl
  let γ_g := orbitElem U.G 𝔫 c₀ 1 q₀ * g_q
  let γ₀ := γ_g * b⁻¹
  have hγ_c_eq : orbitClass 𝔫 c₀ q₀ = cl := orbitClass_orbitIdx_orbitQ 𝔫 cl
  obtain ⟨r_j, hr_j⟩ := eq_scalarGLF_mul_of_smul_eq (factorCrossMat_mem_GL2Plus P p 𝔫 o j)
    (orbitElem_mem_GL2Plus U.G 𝔫 c₀ j.1 j.2) (factorCrossMat_smul P p 𝔫 o j)
  obtain ⟨r_c, hr_c⟩ := eq_scalarGLF_mul_of_smul_eq (classCrossMat_mem_GL2Plus P p 𝔫 cl)
    (orbitElem_mem_GL2Plus U.G 𝔫 c₀ 1 q₀) (classCrossMat_smul P p 𝔫 cl)
  have hmatch₀ : cuspRepToGL pkg.P' 𝒜 =
      diagEmb (E12 (-(0 : F))) * (diagEmb γ₀⁻¹ * componentRep P 𝒜.cl) * u := by
    have hE0 : E12 (-(0 : F)) = 1 := Units.ext <| by ext i k; fin_cases i <;> fin_cases k <;> simp [E12_coe]
    have hinv : γ₀⁻¹ = b * γ_g⁻¹ := by dsimp only [γ₀]; rw [mul_inv_rev, inv_inv]
    rw [hE0, map_one, one_mul, hmatch, hinv, map_mul]; simp only [mul_assoc]; rfl
  obtain ⟨hdet₀, hU1₀⟩ := cuspMatch_det_and_cuspU1 (pkg.hrep_det q_orb) hu hmatch₀
  let s_b := normSignUnit ((b : Matrix (Fin 2) (Fin 2) F) 1 1)
  refine ⟨s_sign * s_j * s_c * s_b, fun τ ↦ ?_⟩
  have hdet_ne (γ : GL (Fin 2) F) : detNormFactor 1 γ ≠ 0 := by
    rw [detNormFactor_one_eq_rpow]
    have h : (Algebra.norm ℚ (γ.det : F) : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr h) _).ne'
  have hdet_scalar (r : Fˣ) : detNormFactor 1 (scalarGLF r) = ((|(Algebra.norm ℚ (r : F) : ℝ)| : ℝ) : ℂ) := by
    rw [detNormFactor_one_eq_rpow, scalarGLF_det, map_pow, Rat.cast_pow, abs_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hdet_E12 : detNormFactor 1 (E12 m_s) = 1 := by
    rw [detNormFactor_one_eq_rpow, Matrix.GeneralLinearGroup.val_det_apply, E12_coe]; simp
  have hdet_γ' : detNormFactor 1 γ' * ((|(Algebra.norm ℚ (r_j : F) : ℝ)| : ℝ) : ℂ) =
      detNormFactor 1 γ_j * detNormFactor 1 g_q := by
    dsimp only [γ', γ_j]
    rw [detNormFactor_one_mul, hdet_E12, one_mul, detNormFactor_one_mul, hr_j,
      detNormFactor_one_mul, hdet_scalar]; ring
  have hdet_γg : detNormFactor 1 γ_g * ((|(Algebra.norm ℚ (r_c : F) : ℝ)| : ℝ) : ℂ) =
      detNormFactor 1 γ_c * detNormFactor 1 g_q := by
    dsimp only [γ_g, γ_c]
    rw [detNormFactor_one_mul, hr_c, detNormFactor_one_mul, hdet_scalar]; ring
  have hinv_m (γ : GL (Fin 2) F) :
      ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = (γ : Matrix (Fin 2) (Fin 2) F)⁻¹ :=
    (Matrix.inv_eq_right_inv γ.val_inv).symm
  have hqabs (q : ℚ) : ((|q| : ℚ) : ℂ) = ((|(q : ℝ)| : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ratCast, Rat.cast_abs]
  have hU1_j : ((FractionalIdeal.absNorm (cuspU1 P c₀ g_q : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) =
      (Ideal.absNorm 𝔞_j : ℂ) * ((|(Algebra.norm ℚ (r_j : F) : ℝ)| : ℝ) : ℂ) *
        ((FractionalIdeal.absNorm (cuspU1 P c_j γ' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) := by
    have h1 := cuspU1_of_crossLat P c₀ c_j (α := γ_j) (𝔞 := 𝔞_j)
      (fun v ↦ by rw [hinv_m]; exact factorCrossMat_lat P p 𝔫 o j v) g_q
    have h2 : (cuspU1 P c_j (γ_j * g_q) : FractionalIdeal (𝓞 F)⁰ F) =
        spanSingleton (𝓞 F)⁰ (r_j : F) * (cuspU1 P c_j γ' : FractionalIdeal (𝓞 F)⁰ F) := by
      dsimp only [γ']; rw [cuspU1_E12_mul P c_j hm_s]; dsimp only [γ_j]
      rw [hr_j, mul_assoc]; exact cuspU1_scalar_mul P c_j r_j _
    rw [h1, h2, map_mul, map_mul, coeIdeal_absNorm, absNorm_span_singleton,
      Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, hqabs, ← mul_assoc]
  have hlat_c : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice ((P.t c₀) : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ_c⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞_c • polarizationLattice ((P.t cl) : FractionalIdeal (𝓞 F)⁰ F) :=
    fun v ↦ by simpa only [orbitClass_orbitIdx_orbitQ] using classCrossMat_lat P p 𝔫 cl v
  have hU1_c : ((FractionalIdeal.absNorm (cuspU1 P c₀ g_q : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) =
      (Ideal.absNorm 𝔞_c : ℂ) * ((|(Algebra.norm ℚ (r_c : F) : ℝ)| : ℝ) : ℂ) *
        ((FractionalIdeal.absNorm (cuspU1 P cl γ_g : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) := by
    have h1 := cuspU1_of_crossLat P c₀ cl (α := γ_c) (𝔞 := 𝔞_c)
      (fun v ↦ by rw [hinv_m]; exact hlat_c v) g_q
    have h2 : (cuspU1 P cl (γ_c * g_q) : FractionalIdeal (𝓞 F)⁰ F) =
        spanSingleton (𝓞 F)⁰ (r_c : F) * (cuspU1 P cl γ_g : FractionalIdeal (𝓞 F)⁰ F) := by
      dsimp only [γ_c, γ_g]; rw [hr_c, mul_assoc]; exact cuspU1_scalar_mul P cl r_c _
    rw [h1, h2, map_mul, map_mul, coeIdeal_absNorm, absNorm_span_singleton,
      Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, hqabs, ← mul_assoc]
  have hdj_inv := detNormFactor_one_inv_of_cross_lattice (factorCrossMat_lat P p 𝔫 o j)
  have hdc_inv := detNormFactor_one_inv_of_cross_lattice hlat_c
  have hdj_eq : detNormFactor 1 γ_j = (detNormFactor 1 γ_j⁻¹)⁻¹ := by
    rw [detNormFactor_one_inv, inv_inv]
  have hdc_eq : detNormFactor 1 γ_c = (detNormFactor 1 γ_c⁻¹)⁻¹ := by
    rw [detNormFactor_one_inv, inv_inv]
  set α := (b : Matrix (Fin 2) (Fin 2) F) 0 0
  set δ := (b : Matrix (Fin 2) (Fin 2) F) 1 1
  have hα0 : α ≠ 0 := (borel_diag_entries_ne_zero hb).1
  have hδ0 : δ ≠ 0 := (borel_diag_entries_ne_zero hb).2
  have hnα_pos : 0 < |(Algebra.norm ℚ α : ℝ)| := abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hα0)
  have hnδ_pos : 0 < |(Algebra.norm ℚ δ : ℝ)| := abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hδ0)
  have hU1_g : ((FractionalIdeal.absNorm (cuspU1 P cl γ_g : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) =
      ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) *
        ((FractionalIdeal.absNorm (cuspU1 P cl γ₀ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) := by
    have hgg : γ_g = γ₀ * b := by dsimp only [γ₀]; group
    rw [hgg, cuspU1_mul_borel P cl γ₀ hb.2, map_mul, absNorm_span_singleton, Rat.cast_mul, hqabs]
  have hdet_g0_b : detNormFactor 1 γ_g = detNormFactor 1 γ₀ * detNormFactor 1 b := by
    have hgg : γ_g = γ₀ * b := by dsimp only [γ₀]; group
    rw [hgg, detNormFactor_one_mul]
  have hdet_b : detNormFactor 1 b =
      ((|(Algebra.norm ℚ α : ℝ)| ^ (1 / 2 : ℝ) * |(Algebra.norm ℚ δ : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hb_det : (b.det : F) = α * δ := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb.2, mul_zero, sub_zero]
    rw [detNormFactor_one_eq_rpow, hb_det, map_mul, Rat.cast_mul, abs_mul, Real.mul_rpow hnα_pos.le hnδ_pos.le]
  have hnorm_det0 : |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| =
      ((FractionalIdeal.absNorm (pkg.P'.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
        (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ))⁻¹ := by
    have h := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F)) hdet₀
    simp only [coe_toPrincipalIdeal, Units.val_mul, Units.val_inv_eq_inv_val, absNorm_span_singleton,
      map_mul, map_inv₀] at h
    exact_mod_cast h
  have hU1₀_n : ((FractionalIdeal.absNorm (cuspU1 P cl γ₀ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) =
      ((FractionalIdeal.absNorm (pkg.P'.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
        (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ))⁻¹ *
        (Ideal.absNorm (pkg.J q_orb : Ideal (𝓞 F)) : ℂ) := by
    have h := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F)) hU1₀
    simp only [Units.val_mul, map_mul, hdet₀, Units.val_inv_eq_inv_val, map_inv₀,
      pkg.hrep_J q_orb, coeIdeal_absNorm] at h
    exact_mod_cast h
  have hdet₀_eq : detNormFactor 1 γ₀ =
      ((((FractionalIdeal.absNorm (pkg.P'.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ) *
        (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [detNormFactor_one_eq_rpow, hnorm_det0,
      Real.mul_rpow (absNorm_real_pos _).le (inv_nonneg.mpr (absNorm_real_pos _).le),
      Real.inv_rpow (absNorm_real_pos _).le]
  have hnf_eq (Q : PolarizationData F) (c : NarrowClassGroup F) :
      normFactor Q 1 c =
        (((((FractionalIdeal.absNorm (Q.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    unfold normFactor; congr 1
    rw [Int.cast_one, neg_div, Real.rpow_neg (absNorm_real_pos _).le]
  have htp_eq : twoPiIPow F 1 = (2 * Real.pi * Complex.I) ^ Module.finrank ℚ F := by
    rw [twoPiIPow, zpow_one, Geometry.Compactification.card_infinitePlace_eq_finrank]
  have hsign_inv (s : ℤˣ) : (((s : ℤ) : ℂ))⁻¹ = ((s : ℤ) : ℂ) := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  have hnrj_ne : ((|(Algebra.norm ℚ (r_j : F) : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr r_j.ne_zero)).ne'
  have hnrc_ne : ((|(Algebra.norm ℚ (r_c : F) : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr r_c.ne_zero)).ne'
  have hN𝔞j_ne : (Ideal.absNorm 𝔞_j : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (factorCrossIdeal_ne_bot P p 𝔫 o j))
  have hN𝔞c_ne : (Ideal.absNorm 𝔞_c : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (classCrossIdeal_ne_bot P p 𝔫 cl))
  have hNJ_ne : (Ideal.absNorm (pkg.J q_orb : Ideal (𝓞 F)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero (pkg.J q_orb).2))
  have hr_half_ne {x : ℝ} (hx : 0 < x) : ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
  have hI_sq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) =
        ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, rpow_half_mul_self_eq _ (absNorm_real_pos I).le, Complex.ofReal_ratCast]
  have hα_sq : ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) =
      ((|(Algebra.norm ℚ α : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((|(Algebra.norm ℚ α : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, rpow_half_mul_self_eq _ hnα_pos.le]
  have hinv_rpow_eq {x : ℝ} (hx : 0 < x) : ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (((x ^ (1 / 2 : ℝ) : ℝ) : ℂ))⁻¹ := by
    rw [Real.rpow_neg hx.le, Complex.ofReal_inv]
  have hinv_rpow_eq' {x : ℝ} (hx : 0 < x) : ((x ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) = (((x ^ (1 / 2 : ℝ) : ℝ) : ℂ))⁻¹ := by
    rw [neg_div, Real.rpow_neg hx.le, Complex.ofReal_inv]
  have h2pi_ne : (twoPiIPow F 1 : ℂ) ≠ 0 := by
    rw [htp_eq]; exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hdisc_ne : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  have hdet_γ'_inv :
      (((|(Algebra.norm ℚ (γ'.det : F) : ℝ)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹ = detNormFactor 1 γ' := by
    rw [hinv_rpow_eq (abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr γ'.det.ne_zero)),
      inv_inv, detNormFactor_one_eq_rpow]
  have hdet_γ'_val : detNormFactor 1 γ' =
      detNormFactor 1 γ_j * detNormFactor 1 g_q * (((|(Algebra.norm ℚ (r_j : F) : ℝ)| : ℝ) : ℂ))⁻¹ := by
    rw [← hdet_γ', mul_inv_cancel_right₀ hnrj_ne]
  have hdet_gq_val : detNormFactor 1 g_q =
      detNormFactor 1 γ_g * ((|(Algebra.norm ℚ (r_c : F) : ℝ)| : ℝ) : ℂ) * (detNormFactor 1 γ_c)⁻¹ := by
    rw [hdet_γg, mul_comm (detNormFactor 1 γ_c), mul_inv_cancel_right₀ (hdet_ne γ_c)]
  have hU1_j_inv : (((FractionalIdeal.absNorm (cuspU1 P c_j γ' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ))⁻¹ =
      (Ideal.absNorm 𝔞_j : ℂ) * ((|(Algebra.norm ℚ (r_j : F) : ℝ)| : ℝ) : ℂ) *
        (((FractionalIdeal.absNorm (cuspU1 P c₀ g_q : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ))⁻¹ := by
    rw [hU1_j, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero hN𝔞j_ne hnrj_ne)]
  have hU1_c_inv : (((FractionalIdeal.absNorm (cuspU1 P c₀ g_q : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ))⁻¹ =
      (Ideal.absNorm 𝔞_c : ℂ)⁻¹ * (((|(Algebra.norm ℚ (r_c : F) : ℝ)| : ℝ) : ℂ))⁻¹ *
        (((FractionalIdeal.absNorm (cuspU1 P cl γ_g : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ))⁻¹ := by
    rw [hU1_c, mul_inv, mul_inv]
  dsimp only [C_orb, evenCuspDlogConst]
  rw [discrScale_pow_finrank, automorphyFactor_one_borelPlus_inv hb τ, ← htp_eq]
  simp only [mul_inv, hdet_γ'_inv, hsign_inv, Units.val_mul, Int.cast_mul, hnf_eq,
    Complex.ofReal_mul, Complex.ofReal_inv]
  rw [hdet_γ'_val, hdet_gq_val, hdet_g0_b, hdet_b, hdet₀_eq, hU1_j_inv, hU1_c_inv, hU1_g, hU1₀_n,
    hdj_eq, hdc_eq, hdj_inv, hdc_inv,
    hinv_rpow_eq' (absNorm_real_pos (P.t c_j)), hinv_rpow_eq' (absNorm_real_pos (P.t cl)),
    hI_sq (P.t c_j), hI_sq (P.t cl), hI_sq (pkg.P'.t cl), hα_sq]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv]
  rw [show (b : Matrix (Fin 2) (Fin 2) F) 0 0 = α from rfl, hinv_rpow_eq hnα_pos]
  set p0 : ℂ := ((((FractionalIdeal.absNorm (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set pj : ℂ := ((((FractionalIdeal.absNorm (P.t c_j : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set pc : ℂ := ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set pp : ℂ := ((((FractionalIdeal.absNorm (pkg.P'.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set a2 : ℂ := ((|(Algebra.norm ℚ α : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set d2 : ℂ := ((|(Algebra.norm ℚ δ : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hp0 : p0 ≠ 0 := hr_half_ne (absNorm_real_pos _)
  have hpj : pj ≠ 0 := hr_half_ne (absNorm_real_pos _)
  have hpc : pc ≠ 0 := hr_half_ne (absNorm_real_pos _)
  have hpp : pp ≠ 0 := hr_half_ne (absNorm_real_pos _)
  have ha2 : a2 ≠ 0 := hr_half_ne hnα_pos
  have hd2 : d2 ≠ 0 := hr_half_ne hnδ_pos
  have halg : ∀ {G : Type} [CommGroup G] (s1 sj sc sb aj ac nj rj rc p0 pj pc pp a2 d2 tp ds : G),
      s1 * s1 = 1 → sj * sj = 1 →
      ((s1 * sj * sc * sb) * aj * nj) *
        (s1 * tp⁻¹ *
          ((aj * pj⁻¹ * p0)⁻¹ *
            ((pp * pc⁻¹) * (a2 * d2) * rc * (ac * pc⁻¹ * p0)⁻¹⁻¹) * rj⁻¹) *
          (pj * pj)⁻¹ *
          (aj * rj * (ac⁻¹ * rc⁻¹ * ((a2 * a2) * ((pp * pp) * (pc * pc)⁻¹ * nj))⁻¹)) *
          ds⁻¹ * (aj * pj⁻¹ * p0)⁻¹ * sj) =
      sc * tp⁻¹ * ds⁻¹ * p0⁻¹ * pp⁻¹ * (sb * (a2⁻¹ * d2)) := by
    intro G _ s1 sj sc sb aj ac nj rj rc p0 pj pc pp a2 d2 tp ds hs1 hsj
    simp only [mul_inv_rev, inv_inv]
    calc _ = (s1 * s1) * (sj * sj) * (aj * aj⁻¹) * (aj * aj⁻¹) * (ac * ac⁻¹) * (nj * nj⁻¹) *
          (rj * rj⁻¹) * (rc * rc⁻¹) * (p0 * p0⁻¹) * (pj * pj⁻¹) * (pj * pj⁻¹) *
          (pc * pc⁻¹) * (pc * pc⁻¹) * (pp * pp⁻¹) * (a2 * a2⁻¹) *
          (sc * tp⁻¹ * ds⁻¹ * p0⁻¹ * pp⁻¹ * (sb * (a2⁻¹ * d2))) :=
        Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
      _ = _ := by simp only [hs1, hsj, mul_inv_cancel, one_mul]
  have h1s : (Units.mk0 ((s_sign : ℤ) : ℂ) (Int.cast_ne_zero.mpr s_sign.ne_zero)) *
      (Units.mk0 ((s_sign : ℤ) : ℂ) (Int.cast_ne_zero.mpr s_sign.ne_zero)) = 1 := by
    apply Units.ext; rcases Int.units_eq_one_or s_sign with rfl | rfl <;> norm_num
  have h2s : (Units.mk0 ((s_j : ℤ) : ℂ) (Int.cast_ne_zero.mpr s_j.ne_zero)) *
      (Units.mk0 ((s_j : ℤ) : ℂ) (Int.cast_ne_zero.mpr s_j.ne_zero)) = 1 := by
    apply Units.ext; rcases Int.units_eq_one_or s_j with rfl | rfl <;> norm_num
  have hres := congrArg Units.val (halg
    (Units.mk0 _ (Int.cast_ne_zero.mpr s_sign.ne_zero))
    (Units.mk0 _ (Int.cast_ne_zero.mpr s_j.ne_zero))
    (Units.mk0 _ (Int.cast_ne_zero.mpr s_c.ne_zero))
    (Units.mk0 _ (Int.cast_ne_zero.mpr s_b.ne_zero))
    (Units.mk0 _ hN𝔞j_ne) (Units.mk0 _ hN𝔞c_ne) (Units.mk0 _ hNJ_ne)
    (Units.mk0 _ hnrj_ne) (Units.mk0 _ hnrc_ne)
    (Units.mk0 _ hp0) (Units.mk0 _ hpj) (Units.mk0 _ hpc) (Units.mk0 _ hpp)
    (Units.mk0 _ ha2) (Units.mk0 _ hd2) (Units.mk0 _ h2pi_ne) (Units.mk0 _ hdisc_ne) h1s h2s)
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at hres
  exact hres

end NormRatio

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
