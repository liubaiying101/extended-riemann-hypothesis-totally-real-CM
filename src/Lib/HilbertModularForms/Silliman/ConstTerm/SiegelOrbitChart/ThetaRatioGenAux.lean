module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGenBuild
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelAlgebraicRel
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.GammaCoreIdeal
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioForms
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.YOrbGamma
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Uniform Theta Transform & Modular Helpers (`ThetaRatioGenAux`)

Helper lemmas for `ThetaRatioGen`:
1. `automorphyFactor_nsmul`, `automorphyFactor_cocycle`, `homogEval_smul`,
   `classicalModularForm_of_gammaPrincipal_hol`, `analyticOnNhd_homogEval_complex`.
2. `levSeriesℂ`, `levFnℂ`, `torsSeriesℂ`, `torsFnℂ` over `ℂ`.
3. `uniform_theta_smul`: uniform `8`-th-root multiplier law for `levFnℂ` and `torsFnℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ModHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma automorphyFactor_zero_eq_one (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    automorphyFactor 0 γ z = 1 := by
  simp [automorphyFactor, detNormFactor]

lemma automorphyFactor_nsmul (m : ℕ) (k : ℤ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    automorphyFactor ((m : ℤ) * k) γ z = automorphyFactor k γ z ^ m := by
  induction m with
  | zero => simpa using automorphyFactor_zero_eq_one γ z
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, automorphyFactor_add, ih, pow_succ]

lemma automorphyFactor_cocycle (k : ℤ) {γ₁ γ₂ : GL (Fin 2) F}
    (hγ₁ : γ₁ ∈ GL2Plus F) (hγ₂ : γ₂ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    automorphyFactor k (γ₁ * γ₂) τ =
      automorphyFactor k γ₂ τ * automorphyFactor k γ₁ (γ₂ • τ) := by
  have h := congrFun (slash_mul k hγ₁ hγ₂ (fun _ ↦ (1 : ℂ))) τ
  simpa [slash, mul_one] using h

lemma homogEval_smul {ι A : Type*} [CommRing A] (φ : A →+* ℂ) (d : ℕ)
    (μ D : ℂ) (N : ι → ℂ) (Q : MvPolynomial ι A) (hdeg : Q.totalDegree ≤ d) :
    homogEval φ d (μ * D) (fun g ↦ μ * N g) Q = μ ^ d * homogEval φ d D N Q := by
  rw [homogEval, homogEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : (m.sum fun _ e ↦ e) ≤ d := (MvPolynomial.le_totalDegree hm).trans hdeg
  have hprod : ∏ g ∈ m.support, (μ * N g) ^ m g =
      μ ^ (m.sum fun _ e ↦ e) * ∏ g ∈ m.support, N g ^ m g := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have hpow : μ ^ (m.sum fun _ e ↦ e) * μ ^ (d - m.sum fun _ e ↦ e) = μ ^ d := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hprod, mul_pow]
  calc φ (Q.coeff m) * (μ ^ (m.sum fun _ e ↦ e) * ∏ g ∈ m.support, N g ^ m g) *
        (μ ^ (d - m.sum fun _ e ↦ e) * D ^ (d - m.sum fun _ e ↦ e))
      = (μ ^ (m.sum fun _ e ↦ e) * μ ^ (d - m.sum fun _ e ↦ e)) *
          (φ (Q.coeff m) * (∏ g ∈ m.support, N g ^ m g) * D ^ (d - m.sum fun _ e ↦ e)) := by ring
    _ = μ ^ d * (φ (Q.coeff m) * (∏ g ∈ m.support, N g ^ m g) * D ^ (d - m.sum fun _ e ↦ e)) := by
          rw [hpow]

lemma classicalModularForm_of_gammaPrincipal_hol (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (k : ℤ) (M : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {φ : HilbertHalfSpace F → ℂ}
    (han : AnalyticOnNhd ℂ (fun z ↦ φ (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F))
    (hinv : ∀ δ ∈ GammaPrincipal P M c, slash k δ φ = φ) :
    ClassicalModularForm (GammaPrincipal P M c) k φ :=
  ⟨han.differentiableOn, hinv, koecher_isBigO_slash_of_GammaPrincipal hF P han.differentiableOn hinv⟩

omit [NumberField.IsTotallyReal F] in
lemma analyticOnNhd_homogEval_complex {ι A : Type*} [CommRing A] (φ : A →+* ℂ) (d : ℕ)
    {gD : HilbertHalfSpace F → ℂ} {gN : ι → HilbertHalfSpace F → ℂ}
    (hD : AnalyticOnNhd ℂ (fun z ↦ gD (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F))
    (hN : ∀ i, AnalyticOnNhd ℂ (fun z ↦ gN i (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F))
    (Q : MvPolynomial ι A) :
    AnalyticOnNhd ℂ (fun z ↦ homogEval φ d (gD (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (fun i ↦ gN i (fun w ↦ UpperHalfPlane.ofComplex (z w))) Q) (halfSpaceSet F) := fun z₀ hz₀ ↦ by
  refine (Finset.analyticAt_sum Q.support (f := fun m z ↦
      φ (Q.coeff m) * (∏ i ∈ m.support, gN i (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ m i) *
        gD (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ (d - m.sum fun _ e ↦ e)) fun m _ ↦ ?_).congr
    (Filter.Eventually.of_forall fun z ↦ by simp [homogEval, Finset.sum_apply])
  have hprod : AnalyticAt ℂ (fun z ↦ ∏ i ∈ m.support, gN i (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ m i) z₀ :=
    (Finset.analyticAt_prod m.support fun i _ ↦ (hN i z₀ hz₀).pow (m i)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [Finset.prod_apply])
  exact ((analyticAt_const (v := φ (Q.coeff m))).mul hprod).mul ((hD z₀ hz₀).pow _)

end ModHelpers

section ThetaComplexSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

def levSeriesℂ (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    [Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W)]
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ U.G (orbitClass 𝔫 c₀ k.2))
    (s : OrbitT U.G (orbitClass 𝔫 c₀ k.2)) : FormalQSeries F cp.M_big ℂ :=
  let c_k := orbitClass 𝔫 c₀ k.2
  bruhatLevelThetaQSeries (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t c_k) (U.G.e c_k) (U.G.he c_k).2.1
    1 (U.G.r c_k) cp.M_W one_ne_zero
    (rmLevelU0 (P.t c_k) (U.G.e c_k) (U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1)) ω)
    (rmLevelU1 (P.t c_k) (U.G.e c_k) (U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1)) ω)
    s (cp.hMs k)

def levFnℂ (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ U.G (orbitClass 𝔫 c₀ k.2))
    (s : OrbitT U.G (orbitClass 𝔫 c₀ k.2)) (τ : HilbertHalfSpace F) : ℂ :=
  let c_k := orbitClass 𝔫 c₀ k.2
  let γ' := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)
  let u₀ := rmLevelU0 (P.t c_k) (U.G.e c_k) (U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1)) ω
  let u₁ := rmLevelU1 (P.t c_k) (U.G.e c_k) (U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1)) ω
  (bruhatAutomorphy (cp.hγ'_pu k).1 (cp.hγ'_00 k) τ)⁻¹ *
    rmShiftScaleFactor (U.G.e c_k) (U.G.r c_k * U.G.r c_k * 1) u₀ u₁ (γ' • τ) *
    rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) s (rmPeriodMap (γ' • τ) ![u₀, u₁])

def torsSeriesℂ (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    [Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W)]
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
    (s : OrbitT U.G (orbitClass 𝔫 c₀ k.2)) : FormalQSeries F cp.M_big ℂ :=
  let c_k := orbitClass 𝔫 c₀ k.2
  bruhatLevelThetaQSeries (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t c_k) (U.G.e c_k) (U.G.he c_k).2.1
    1 (U.G.r c_k) cp.M_W one_ne_zero 0 (muTorsRep t) s (cp.hMs k)

def torsFnℂ (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
    (s : OrbitT U.G (orbitClass 𝔫 c₀ k.2)) (τ : HilbertHalfSpace F) : ℂ :=
  let c_k := orbitClass 𝔫 c₀ k.2
  let γ' := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)
  (bruhatAutomorphy (cp.hγ'_pu k).1 (cp.hγ'_00 k) τ)⁻¹ *
    rmShiftScaleFactor (U.G.e c_k) (U.G.r c_k * U.G.r c_k * 1) 0 (muTorsRep t) (γ' • τ) *
    rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) s
      (rmPeriodMap (γ' • τ) ![0, muTorsRep t])

theorem uniform_theta_smul (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) {δ : GL (Fin 2) F} (hδ_pos : δ ∈ GL2Plus F)
    (hδ : (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)) * δ *
      (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q))⁻¹ ∈
        rmThetaCongSubgroup (P.t (orbitClass 𝔫 c₀ k.2)) (U.G.e (orbitClass 𝔫 c₀ k.2)) 1
          (rmThetaRatioMod U 𝔫 (orbitClass 𝔫 c₀ k.2)))
    (τ : HilbertHalfSpace F) :
    ∃ lam_k : ℂ, lam_k ≠ 0 ∧ automorphyFactor 4 δ τ * lam_k ^ 8 = 1 ∧
      (∀ ω s, levFnℂ U 𝔫 c₀ cp k ω s (δ • τ) = lam_k * levFnℂ U 𝔫 c₀ cp k ω s τ) ∧
      (∀ t s, torsFnℂ U 𝔫 c₀ cp k t s (δ • τ) = lam_k * torsFnℂ U 𝔫 c₀ cp k t s τ) := by
  let c_k := orbitClass 𝔫 c₀ k.2
  let γ' := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)
  let δ' := γ' * δ * γ'⁻¹
  have hγ'_pos : γ' ∈ GL2Plus F := (cp.hγ'_pu k).1
  have hδ'_pos : δ' ∈ GL2Plus F := gl2Plus_conj_iff.mpr hδ_pos
  obtain ⟨C_k, hCk_ne, hCk⟩ := bruhatAutomorphy_pow_eight (cp.hγ'_pu k).1 (cp.hγ'_00 k)
  obtain ⟨μ_k, hμ_ne, hμ8, hμ_eq⟩ := rmThetaAb_exists_uniform_mul_of_dvd_three
    (U.G.he c_k) (rmThetaRatioMod_ne_zero U 𝔫 c_k) (three_dvd_rmThetaRatioMod U 𝔫 c_k) hδ (γ' • τ)
  let b1 := bruhatAutomorphy (cp.hγ'_pu k).1 (cp.hγ'_00 k) τ
  let b2 := bruhatAutomorphy (cp.hγ'_pu k).1 (cp.hγ'_00 k) (δ • τ)
  have hb1 : b1 ≠ 0 := bruhatAutomorphy_ne_zero _ _ _
  have hb2 : b2 ≠ 0 := bruhatAutomorphy_ne_zero _ _ _
  let lam_k : ℂ := b2⁻¹ * b1 * μ_k
  have hlam_ne : lam_k ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hb2) hb1) hμ_ne
  have hcoc1 := automorphyFactor_cocycle 4 hγ'_pos hδ_pos τ
  have hcoc2 := automorphyFactor_cocycle 4 hδ'_pos hγ'_pos τ
  have hγδ_eq : δ' * γ' = γ' * δ := by dsimp only [δ']; group
  have hcoc : automorphyFactor 4 δ τ * automorphyFactor 4 γ' (δ • τ) =
      automorphyFactor 4 γ' τ * automorphyFactor 4 δ' (γ' • τ) := by
    rw [← hcoc1, ← hcoc2, hγδ_eq]
  have hlam8 : automorphyFactor 4 δ τ * lam_k ^ 8 = 1 := by
    have haγ1 : automorphyFactor 4 γ' τ ≠ 0 := automorphyFactor_ne_zero_of_gl 4 γ' τ
    have hpow : lam_k ^ 8 = (b2 ^ 8)⁻¹ * b1 ^ 8 * μ_k ^ 8 := by dsimp only [lam_k]; ring
    rw [hpow, hCk (δ • τ), hCk τ, mul_inv, inv_inv]
    calc automorphyFactor 4 δ τ * (((C_k)⁻¹ * automorphyFactor 4 γ' (δ • τ)) *
          (C_k * (automorphyFactor 4 γ' τ)⁻¹) * μ_k ^ 8)
        = (C_k⁻¹ * C_k) * ((automorphyFactor 4 δ τ * automorphyFactor 4 γ' (δ • τ)) *
            (automorphyFactor 4 γ' τ)⁻¹ * μ_k ^ 8) := by ring
      _ = 1 * ((automorphyFactor 4 γ' τ * automorphyFactor 4 δ' (γ' • τ)) *
            (automorphyFactor 4 γ' τ)⁻¹ * μ_k ^ 8) := by rw [inv_mul_cancel₀ hCk_ne, hcoc]
      _ = (automorphyFactor 4 γ' τ * (automorphyFactor 4 γ' τ)⁻¹) *
            (automorphyFactor 4 δ' (γ' • τ) * μ_k ^ 8) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ haγ1, one_mul, hμ8]
  refine ⟨lam_k, hlam_ne, hlam8, fun ω s ↦ ?_, fun t s ↦ ?_⟩
  · dsimp only [levFnℂ]
    rw [mul_assoc (bruhatAutomorphy _ _ (δ • τ))⁻¹, mul_assoc (bruhatAutomorphy _ _ τ)⁻¹,
      rmLevelThetaCoord_periodMap_eq_rmThetaAb (P.t c_k) (U.G.he c_k) odd_one (U.G.hr c_k) _ _ s (γ' • (δ • τ)),
      rmLevelThetaCoord_periodMap_eq_rmThetaAb (P.t c_k) (U.G.he c_k) odd_one (U.G.hr c_k) _ _ s (γ' • τ)]
    have hsm : γ' • (δ • τ) = δ' • (γ' • τ) := by
      rw [← gl2_mul_smul, ← gl2_mul_smul]; congr 1; dsimp only [δ']; group
    have hmem := ab_chars_mem_ratioMod U 𝔫 c_k ω s
    dsimp only [c_k] at hmem
    rw [hsm, hμ_eq hmem.1 hmem.2]
    dsimp only [lam_k, c_k, b1, b2]
    field_simp [bruhatAutomorphy_ne_zero (cp.hγ'_pu k).1 (cp.hγ'_00 k) τ,
      bruhatAutomorphy_ne_zero (cp.hγ'_pu k).1 (cp.hγ'_00 k) (δ • τ)]
  · dsimp only [torsFnℂ]
    rw [mul_assoc (bruhatAutomorphy _ _ (δ • τ))⁻¹, mul_assoc (bruhatAutomorphy _ _ τ)⁻¹,
      rmLevelThetaCoord_periodMap_eq_rmThetaAb (P.t c_k) (U.G.he c_k) odd_one (U.G.hr c_k) _ _ s (γ' • (δ • τ)),
      rmLevelThetaCoord_periodMap_eq_rmThetaAb (P.t c_k) (U.G.he c_k) odd_one (U.G.hr c_k) _ _ s (γ' • τ)]
    have hsm : γ' • (δ • τ) = δ' • (γ' • τ) := by
      rw [← gl2_mul_smul, ← gl2_mul_smul]; congr 1; dsimp only [δ']; group
    have hmem := tors_chars_mem_ratioMod U 𝔫 c_k t s
    dsimp only [c_k] at hmem
    rw [hsm, hμ_eq hmem.1 hmem.2]
    dsimp only [lam_k, c_k, b1, b2]
    field_simp [bruhatAutomorphy_ne_zero (cp.hγ'_pu k).1 (cp.hγ'_00 k) τ,
      bruhatAutomorphy_ne_zero (cp.hγ'_pu k).1 (cp.hγ'_00 k) (δ • τ)]

end ThetaComplexSeries

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
