module

public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedRiemannAux
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMRiemannExact
import Lib.Shimura.ThetaNormality.NormalGeneration
import Mathlib.RingTheory.PiTensorProduct

/-!
# Even-Parity `δ`-Independent Shifted Riemann Relation

Proves `rmShiftedRiemann_evenPad`: the exact `δ`-independent Riemann relation for shifted
symmetric theta coordinates `rmShiftedThetaProduct` whenever `∑ (p k).1 - ∑ (q k).1 ∈ 2 𝓞_F`.
-/

@[expose] public section

noncomputable section

open Complex NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Exact `δ`-independent shifted Riemann relation whenever `∑ (p k).1 - ∑ (q k).1 ∈ 2 𝓞_F`. -/
theorem rmShiftedRiemann_evenPad (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (δ : RMTwoTorsionIndex P) {K : Type} [Fintype K] [Fintype (RMLevelIndex P e (r * r * n))]
    {p q : K → 𝓞 F × 𝓞 F}
    (hp1 : ∑ l : K, (p l).1 * (p l).1 = (r : 𝓞 F)) (hp2 : ∑ l : K, (p l).1 * (p l).2 = 0)
    (hq1 : ∑ l : K, (q l).1 * (q l).1 = (r : 𝓞 F)) (hq2 : ∑ l : K, (q l).1 * (q l).2 = 0)
    (heven : ∃ c : 𝓞 F, ∑ l : K, (p l).1 - ∑ l : K, (q l).1 = (2 : 𝓞 F) * c)
    {μ μ' : K → RMLevelIndex P e (r * r * n)}
    (hsum : ∑ k : K, rmLevelIndexSmul P e (r * r * n) (p k).1 (μ k) =
      ∑ k : K, rmLevelIndexSmul P e (r * r * n) (q k).1 (μ' k))
    (w z : RMComplexSpace F) :
    (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
        rmShiftedThetaProduct P e n r τ δ q μ' w 0 * rmShiftedThetaProduct P e n r τ δ p μ w z =
      (((r * n) ^ Module.finrank ℚ F * polDegree P e : ℕ) : ℂ) *
        ∑ s : RMLevelIndex P e (r * r * n),
          rmShiftedThetaProduct P e n r τ δ p
            (fun k ↦ μ k - rmLevelIndexSmul P e (r * r * n) (p k).1 s) w 0 *
          rmShiftedThetaProduct P e n r τ δ q
            (fun k ↦ μ' k + rmLevelIndexSmul P e (r * r * n) (q k).1 s) w z := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let N := r * r * n; let B := rmAutomorphyForm e N τ; let χ := rmMultiplier e N τ
  let Lr := rmRTorsionLattice P e n r τ; let M := Nat.card (RMLevelIndex P e N)
  let u := rmTwoTorsionLift P τ δ
  have hL_le := rmLattice_le_rmRTorsionLattice P he hn hr τ
  have := rmLattice_discrete P τ; have := rmLattice_isZLattice P τ
  have := isFullRankLattice_rmRTorsionLattice P he hn hr τ
  have hAH_Lr := isAppellHumbert_rmRTorsionLattice P he hn hr τ
  have hdual : (r • B).dualLattice (L := Lr) = rmDualLattice P e N τ := by
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
    have hrf (a b : RMComplexSpace F) : (r • B).riemannForm a b = (r : ℝ) * B.riemannForm a b := by
      simp [riemannForm_def]
    refine le_antisymm (fun x hx l hl ↦ ?_) (fun x hx l hl ↦ ?_)
    · obtain ⟨k, hk⟩ := hx ((r : ℝ)⁻¹ • l) (mem_rmRTorsionLattice_of_nsmul_mem P he hn hr τ
        (by rw [← Nat.cast_smul_eq_nsmul ℝ r, smul_smul, mul_inv_cancel₀ hrR, one_smul]; exact hl))
      rw [hrf, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrR, one_mul] at hk; exact ⟨k, hk⟩
    · obtain ⟨k, hk⟩ := hx (r • l) hl.2; rw [map_nsmul, nsmul_eq_mul, ← hrf] at hk; exact ⟨k, hk⟩
  let t := ∑ k : K, rmLevelIndexSmul P e N (p k).1 (μ k)
  let sp := ∑ l : K, (p l).1; let sq := ∑ l : K, (q l).1
  have hdatum : IsAppellHumbert (L := Lr) (r • B)
      (fun l ↦ (χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t + rmIntAction sp u)) :=
    (hAH_Lr.nsmul r).mul_riemannPhase (rmLevelLift P e N τ t + rmIntAction sp u) B
  have hpos : IsPosRiemann (r • B) := (rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ).nsmul hr.pos.ne'
  have h_adj (c : 𝓞 F) (x y : RMComplexSpace F) :
      B.riemannForm (rmIntAction c x) y = B.riemannForm x (rmIntAction c y) := by
    simp only [riemannForm_def]; congr 3
    · exact rmAutomorphyForm_rmIntAction_adj e N τ c x y
    · exact (rmAutomorphyForm_rmIntAction_adj e N τ c y x).symm
  have hsum_act (a : K → 𝓞 F) (v : RMComplexSpace F) :
      ∑ k : K, rmIntAction (a k) v = rmIntAction (∑ k : K, a k) v := by
    ext x; simp [rmIntAction, map_sum, Finset.sum_mul]
  have h_even_phase {x : RMComplexSpace F} (hx : x ∈ rmDualLattice P e N τ) :
      B.riemannPhase (rmIntAction sq x) u = B.riemannPhase (rmIntAction sp x) u := by
    obtain ⟨c, hc⟩ := heven
    have hsp_eq : sp = sq + 2 * c := eq_add_of_sub_eq' hc
    have h2x : rmIntAction ((2 : 𝓞 F) * c) x = (2 : ℕ) • rmIntAction c x := by
      ext w'; simp [rmIntAction, map_mul, map_ofNat]; ring
    have hcl : rmIntAction c x ∈ rmDualLattice P e N τ := fun m hm ↦ by
      rw [h_adj c x m]; exact hx _ (rmIntAction_mem_rmLattice P τ c hm)
    obtain ⟨k, hk⟩ := hcl _ (two_smul_rmTwoTorsionLift_mem P τ δ)
    have h1 : B.riemannPhase (rmIntAction ((2 : 𝓞 F) * c) x) u = 1 := by
      have heq : B.riemannForm (rmIntAction ((2 : 𝓞 F) * c) x) u = (k : ℝ) := by
        rw [h2x, map_nsmul, LinearMap.smul_apply, ← map_nsmul, hk]
      rw [RealComplexForm.riemannPhase, heq, coe_fourierChar_eq_exp,
        show (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I)
          by simp; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hadd_act : rmIntAction sp x = rmIntAction sq x + rmIntAction ((2 : 𝓞 F) * c) x := by
      ext w'; simp [hsp_eq, rmIntAction, map_add, add_mul]
    simp only [hadd_act, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp] at h1 ⊢
    rw [map_add, LinearMap.add_apply, Complex.ofReal_add, mul_add, Complex.exp_add, h1, mul_one]
  have hphase_sum {a : K → 𝓞 F} {ν : K → RMLevelIndex P e N}
      (htν : ∑ k : K, rmLevelIndexSmul P e N (a k) (ν k) = t)
      {x : RMComplexSpace F} (hx : x ∈ rmDualLattice P e N τ) :
      (∑ k : K, B.riemannForm (rmIntAction (a k) x) (rmLevelLift P e N τ (ν k))) -
        B.riemannForm x (rmLevelLift P e N τ t) ∈ Set.range (Int.cast : ℤ → ℝ) := by
    simp_rw [h_adj, ← map_sum, ← map_sub]
    obtain ⟨m, hm⟩ := hx _ (htν ▸ rmLevelLift_linComb_sub_mem' P e N τ a ν)
    exact ⟨m, hm.symm⟩
  have h_act_mul (c₁ c₂ : 𝓞 F) (z' : RMComplexSpace F) :
      rmIntAction (c₁ * c₂) z' = rmIntAction c₁ (rmIntAction c₂ z') := by
    ext w'; simp [rmIntAction, map_mul, mul_assoc]
  have thetaShift_prod {a : K → 𝓞 F × 𝓞 F} (ha1 : ∑ l : K, (a l).1 * (a l).1 = (r : 𝓞 F))
      (ha2 : ∑ l : K, (a l).1 * (a l).2 = 0) (ν : K → RMLevelIndex P e N)
      (v z' : RMComplexSpace F) :
      (r • B).thetaShift v (rmShiftedThetaProduct P e n r τ δ a ν w) z' =
        ∏ k : K, B.thetaShift (rmIntAction (a k).1 v) (rmShiftedThetaCoord P e n r τ δ (ν k))
          (rmIntAction (a k).1 z' + rmIntAction (a k).2 w) := by
    have hnorm (z'' : RMComplexSpace F) :
        ∑ k : K, B (rmIntAction (a k).1 v) (rmIntAction (a k).1 z'') = (r • B) v z'' := by
      dsimp only [B, N]
      simp_rw [rmAutomorphyForm_rmIntAction_adj, ← h_act_mul]
      rw [← map_sum, hsum_act, ha1]
      have hact : rmIntAction (r : 𝓞 F) z'' = (r : ℂ) • z'' := by
        ext x; simp [rmIntAction, smul_eq_mul]
      rw [hact, map_smul]; simp [smul_eq_mul]
    have horth : ∑ k : K, B (rmIntAction (a k).1 v) (rmIntAction (a k).2 w) = 0 := by
      dsimp only [B, N]
      simp_rw [rmAutomorphyForm_rmIntAction_adj, ← h_act_mul]
      rw [← map_sum, hsum_act, ha2, show rmIntAction (0 : 𝓞 F) w = 0 by ext _; simp [rmIntAction],
        map_zero]
    simp only [rmShiftedThetaProduct, thetaShift_apply_apply, Finset.prod_mul_distrib,
      ← Complex.exp_sum, map_add]
    congr 1; · congr 1; simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
        hnorm z', hnorm v, horth]; ring
    · refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [add_right_comm]
  have hLag_mem := rmLagTheta0_mem_thetaSpace_rmRTorsionLattice P he hn hr τ
  have hmem {a : K → 𝓞 F × 𝓞 F} (ha1 : ∑ l : K, (a l).1 * (a l).1 = (r : 𝓞 F))
      (ha2 : ∑ l : K, (a l).1 * (a l).2 = 0)
      (hsp : ∀ {x : RMComplexSpace F}, x ∈ rmDualLattice P e N τ →
        B.riemannPhase (rmIntAction (∑ l : K, (a l).1) x) u = B.riemannPhase (rmIntAction sp x) u)
      {ν : K → RMLevelIndex P e N} (htν : ∑ k : K, rmLevelIndexSmul P e N (a k).1 (ν k) = t) :
      rmShiftedThetaProduct P e n r τ δ a ν w ∈
        (r • B).thetaSpace (L := Lr)
          (fun l ↦ (χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t + rmIntAction sp u)) := by
    refine ⟨?_, fun l hl z' ↦ ?_⟩
    · have hdiff_k (k : K) : Differentiable ℂ fun z' ↦
          rmShiftedThetaCoord P e n r τ δ (ν k) (rmIntAction (a k).1 z' + rmIntAction (a k).2 w) := by
        simp_rw [rmShiftedThetaCoord]
        have h1 : Differentiable ℂ fun z' ↦
            Complex.exp (-B u (rmIntAction (a k).1 z' + rmIntAction (a k).2 w)) :=
          ((B u).differentiable.comp ((rmIntAction (a k).1).differentiable.add_const _)).neg.cexp
        have h2 : Differentiable ℂ fun z' ↦
            rmLevelThetaCoord P e n r τ (ν k) (rmIntAction (a k).1 z' + rmIntAction (a k).2 w + u) :=
          (rmLevelThetaCoord_differentiable P he hn hr τ (ν k)).comp
            (((rmIntAction (a k).1).differentiable.add_const _).add_const _)
        exact h1.mul h2
      classical
      have hdiff : ∀ s : Finset K, Differentiable ℂ fun z' ↦
          ∏ k ∈ s, rmShiftedThetaCoord P e n r τ δ (ν k)
            (rmIntAction (a k).1 z' + rmIntAction (a k).2 w) :=
        fun s ↦ Finset.induction_on s (by simp [differentiable_const]) fun k s hk ih ↦ by
          simp_rw [Finset.prod_insert hk]; exact (hdiff_k k).mul ih
      exact hdiff Finset.univ
    · have hshift : (r • B).thetaShift l (rmShiftedThetaProduct P e n r τ δ a ν w) =
          ((χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t + rmIntAction sp u)) •
            rmShiftedThetaProduct P e n r τ δ a ν w := by
        ext z'; rw [thetaShift_prod ha1 ha2 ν l z']
        have hfk (k : K) : B.thetaShift (rmIntAction (a k).1 l)
            (rmShiftedThetaCoord P e n r τ δ (ν k)) =
            (χ (rmIntAction (a k).1 l) *
              B.riemannPhase (rmIntAction (a k).1 l) (rmLevelLift P e N τ (ν k)) *
              B.riemannPhase (rmIntAction (a k).1 l) u) •
                rmShiftedThetaCoord P e n r τ δ (ν k) := by
          ext y
          rw [thetaShift_rmShiftedThetaCoord P e n r τ δ (rmIntAction (a k).1 l) (ν k) y]
          have hrl : rmIntAction (a k).1 l ∈ Lr := mem_rmRTorsionLattice_of_nsmul_mem P he hn hr τ
            (by rw [← Nat.cast_smul_eq_nsmul ℂ r, ← map_smul, Nat.cast_smul_eq_nsmul ℂ r]
                exact rmIntAction_mem_rmLattice P τ (a k).1 hl.2)
          have hLag_shift : B.thetaShift (rmIntAction (a k).1 l) (rmLagTheta0 P e n r τ) =
              χ (rmIntAction (a k).1 l) • rmLagTheta0 P e n r τ := by
            ext x; have hx := hLag_mem.2 _ hrl x
            rw [thetaShift_apply_apply, hx, Pi.smul_apply, smul_eq_mul, Complex.exp_neg,
              mul_comm (χ _), mul_assoc, ← mul_assoc (Complex.exp _)⁻¹,
              inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
          have hlvl : B.thetaShift (rmIntAction (a k).1 l) (rmLevelThetaCoord P e n r τ (ν k)) =
              (χ (rmIntAction (a k).1 l) *
                B.riemannPhase (rmIntAction (a k).1 l) (rmLevelLift P e N τ (ν k))) •
                  rmLevelThetaCoord P e n r τ (ν k) := by
            rw [rmLevelThetaCoord, map_smul, hAH_Lr.thetaShift_comm, hLag_shift, map_smul,
              smul_smul, smul_smul, smul_smul]; congr 1; ring
          rw [hlvl, Pi.smul_apply, smul_eq_mul]
          simp only [rmShiftedThetaCoord, Pi.smul_apply, smul_eq_mul]; ring
        dsimp only [B, N, χ] at hfk ⊢
        simp_rw [hfk, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
          rmMultiplier_rmIntAction_prod e (r * r * n) τ ha1 l]
        obtain ⟨m, hm⟩ := hphase_sum htν hl.1
        have hph1 : ∏ k : K, (rmAutomorphyForm e (r * r * n) τ).riemannPhase
            (rmIntAction (a k).1 l) (rmLevelLift P e (r * r * n) τ (ν k)) =
            (rmAutomorphyForm e (r * r * n) τ).riemannPhase l
              (rmLevelLift P e (r * r * n) τ t) := by
          simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_sum]
          rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, ← Finset.mul_sum,
            ← mul_sub, ← Complex.ofReal_sum, ← Complex.ofReal_sub, ← hm,
            Complex.ofReal_intCast, mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I]
        have hph2 : ∏ k : K, (rmAutomorphyForm e (r * r * n) τ).riemannPhase
            (rmIntAction (a k).1 l) u =
            (rmAutomorphyForm e (r * r * n) τ).riemannPhase l (rmIntAction sp u) := by
          change ∏ k : K, B.riemannPhase (rmIntAction (a k).1 l) u = B.riemannPhase l (rmIntAction sp u)
          simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_sum]
          simp_rw [h_adj _ l u]
          rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← map_sum, hsum_act (fun k ↦ (a k).1) u]
          have heq_sp := hsp hl.1
          rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp,
            RealComplexForm.riemannPhase, coe_fourierChar_eq_exp,
            h_adj _ l u, h_adj sp l u] at heq_sp
          exact heq_sp
        have hph_add : (rmAutomorphyForm e (r * r * n) τ).riemannPhase l
            (rmLevelLift P e (r * r * n) τ t + rmIntAction sp u) =
            (rmAutomorphyForm e (r * r * n) τ).riemannPhase l (rmLevelLift P e (r * r * n) τ t) *
              (rmAutomorphyForm e (r * r * n) τ).riemannPhase l (rmIntAction sp u) := by
          simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, map_add, Complex.ofReal_add,
            mul_add, Complex.exp_add]
        rw [hph1, hph2, hph_add]
        dsimp only [rmShiftedThetaProduct, Pi.smul_apply, smul_eq_mul]
        simp only [Pi.pow_apply]; ring
      have hz := congrFun hshift z'
      rw [thetaShift_apply_apply, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)]
        at hz
      rw [hz]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hshift_aux {a : K → 𝓞 F × 𝓞 F} (ha1 : ∑ l : K, (a l).1 * (a l).1 = (r : 𝓞 F))
      (ha2 : ∑ l : K, (a l).1 * (a l).2 = 0) {ν ν' : K → RMLevelIndex P e N}
      (htν : ∑ k : K, rmLevelIndexSmul P e N (a k).1 (ν k) = t)
      {v : RMComplexSpace F} (hv : v ∈ rmDualLattice P e N τ)
      (hk : ∀ k : K, B.thetaShift (rmIntAction (a k).1 v)
          (rmShiftedThetaCoord P e n r τ δ (ν k)) =
        (rmRescaledMult P e n r τ (rmIntAction (a k).1 v) *
          Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
            (B.riemannForm (rmIntAction (a k).1 v) (rmLevelLift P e N τ (ν k)) : ℂ)) *
          B.riemannPhase (rmIntAction (a k).1 v) u) •
          rmShiftedThetaCoord P e n r τ δ (ν' k))
      (z' : RMComplexSpace F) :
      (r • B).thetaShift v (rmShiftedThetaProduct P e n r τ δ a ν w) z' =
        (rmRescaledMult P e n r τ v ^ r *
          Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
            (B.riemannForm v (rmLevelLift P e N τ t) : ℂ)) *
          B.riemannPhase (rmIntAction (∑ l : K, (a l).1) v) u) *
        rmShiftedThetaProduct P e n r τ δ a ν' w z' := by
    rw [thetaShift_prod ha1 ha2 ν v z']
    dsimp only [B, N] at hk ⊢; simp_rw [hk, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    have hrm : ∏ k : K, rmRescaledMult P e n r τ (rmIntAction (a k).1 v) =
        rmRescaledMult P e n r τ v ^ r := by
      simp only [rmRescaledMult, Finset.prod_pow, rmMultiplier_rmIntAction_prod e (r * r * n) τ ha1 v]
      ring
    obtain ⟨m, hm⟩ := hphase_sum htν hv
    have hexp : ∏ k : K, Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
        ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmIntAction (a k).1 v)
          (rmLevelLift P e (r * r * n) τ (ν k)) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
          ((rmAutomorphyForm e (r * r * n) τ).riemannForm v
            (rmLevelLift P e (r * r * n) τ t) : ℂ)) := by
      simp only [← Complex.exp_sum, ← Finset.mul_sum]
      rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, ← mul_sub,
        ← Complex.ofReal_sum, ← Complex.ofReal_sub, ← hm, Complex.ofReal_intCast,
        show (-2 : ℂ) * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (m : ℂ) =
          (-(((M / 2 : ℕ) : ℤ) * m) : ℤ) * (2 * Real.pi * Complex.I) by
            simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hph : ∏ k : K, (rmAutomorphyForm e (r * r * n) τ).riemannPhase (rmIntAction (a k).1 v) u =
        (rmAutomorphyForm e (r * r * n) τ).riemannPhase
          (rmIntAction (∑ l : K, (a l).1) v) u := by
      change ∏ k : K, B.riemannPhase (rmIntAction (a k).1 v) u =
        B.riemannPhase (rmIntAction (∑ l : K, (a l).1) v) u
      simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_sum]
      simp_rw [h_adj _ v u]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← map_sum, hsum_act (fun k ↦ (a k).1) u,
        ← h_adj _ v u]
    rw [hrm, hexp, hph]; simp [rmShiftedThetaProduct]
  let pt (s : RMLevelIndex P e N) : (r • B).dualLattice (L := Lr) :=
    ⟨rmLevelLift P e N τ s, hdual.ge (rmLevelLift_mem_rmDualLattice P he hN0 τ s)⟩
  have h_perm (u' : (r • B).dualLattice (L := Lr)) :
      ∃ e' : RMLevelIndex P e N ≃ RMLevelIndex P e N, ∀ s, ↑(u' + pt s - pt (e' s)) ∈ Lr := by
    obtain ⟨x, hx0, hx1, hxu⟩ := exists_periodMap_of_mem_rmDualLattice' P he hn hr τ (hdual.le u'.2)
    let su : RMLevelIndex P e N :=
      (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩)
    refine ⟨Equiv.addLeft su, fun s ↦ hL_le ?_⟩
    rw [show ((u' + pt s - pt (Equiv.addLeft su s) : (r • B).dualLattice (L := Lr)) :
        RMComplexSpace F) = (u'.1 - rmLevelLift P e N τ su) +
          (rmLevelLift P e N τ su + rmLevelLift P e N τ s - rmLevelLift P e N τ (su + s)) by
      dsimp [pt]; abel]
    exact add_mem (hxu ▸ rmPeriodMap_sub_rmLevelLift_mem' P e N τ hx0 hx1)
      (rmLevelLift_add_sub_mem' P e N τ su s)
  have h_appell := hdatum.sum_shift_mul_shift (hp := hpos) (RMLevelIndex P e N) pt h_perm
    ⟨_, hmem hq1 hq2 h_even_phase hsum.symm⟩ ⟨_, hmem hp1 hp2 (fun _ ↦ rfl) rfl⟩ 0 z
  have hsqrt : (Lr.toAddSubgroup.relIndex ((r • B).dualLattice (L := Lr)).toAddSubgroup).sqrt =
      (r * n) ^ Module.finrank ℚ F * polDegree P e := by
    rw [show Lr.toAddSubgroup.relIndex ((r • B).dualLattice (L := Lr)).toAddSubgroup =
        ((r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 from
      hdual ▸ relIndex_rmRTorsionLattice_rmDualLattice P he hn hr τ, Nat.sqrt_eq']
  rw [hsqrt] at h_appell
  refine h_appell.symm.trans (congrArg (((((r * n) ^ Module.finrank ℚ F * polDegree P e : ℕ) :
      ℂ)) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_))
  have hk_sub (c : 𝓞 F) : rmIntAction c (rmLevelLift P e N τ s) -
      rmLevelLift P e N τ (rmLevelIndexSmul P e N c s) ∈ rmLattice P τ := by
    simpa only [Fin.sum_univ_one] using
      rmLevelLift_linComb_sub_mem' P e N τ (K := Fin 1) (fun _ ↦ c) (fun _ ↦ s)
  have hp_sh := hshift_aux hp1 hp2 rfl (neg_mem (hdual.le (pt s).2)) (fun k ↦ by
    have hsub : rmIntAction (p k).1 (-(pt s : RMComplexSpace F)) -
        rmLevelLift P e N τ (-rmLevelIndexSmul P e N (p k).1 s) ∈ rmLattice P τ := by
      have heq : rmIntAction (p k).1 (-(pt s : RMComplexSpace F)) -
          rmLevelLift P e N τ (-rmLevelIndexSmul P e N (p k).1 s) =
          -(rmIntAction (p k).1 (rmLevelLift P e N τ s) -
            rmLevelLift P e N τ (rmLevelIndexSmul P e N (p k).1 s)) -
          (rmLevelLift P e N τ (-rmLevelIndexSmul P e N (p k).1 s) +
            rmLevelLift P e N τ (rmLevelIndexSmul P e N (p k).1 s)) := by
        simp [pt, map_neg]; abel
      rw [heq]
      exact sub_mem (neg_mem (hk_sub (p k).1)) (rmLevelLift_neg_add_mem P e N τ _)
    have hts := rmLevelThetaCoord_thetaShift_of_sub_mem' P he hn hr τ hsub (μ k)
    ext y; rw [thetaShift_rmShiftedThetaCoord, hts, neg_add_eq_sub]
    simp only [rmShiftedThetaCoord, Pi.smul_apply, smul_eq_mul]; ring) 0
  have hq_sh := hshift_aux hq1 hq2 hsum.symm (hdual.le (pt s).2) (fun k ↦ by
    have hts := rmLevelThetaCoord_thetaShift_of_sub_mem' P he hn hr τ (hk_sub (q k).1) (μ' k)
    ext y; rw [thetaShift_rmShiftedThetaCoord, hts, add_comm (rmLevelIndexSmul P e N (q k).1 s)]
    simp only [rmShiftedThetaCoord, Pi.smul_apply, smul_eq_mul]; ring) z
  have hneg_mult : rmRescaledMult P e n r τ (-pt s) = rmRescaledMult P e n r τ (pt s) := by
    simp only [rmRescaledMult, rmMultiplier, rmCoordX, rmCoordY, Pi.neg_apply, Complex.neg_im,
      Complex.neg_re]; congr 3; exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hmult_sq : rmRescaledMult P e n r τ (pt s) ^ r * rmRescaledMult P e n r τ (pt s) ^ r = 1 := by
    rw [← mul_pow, ← pow_two, rmRescaledMult_sq_eq_one P he hn hr τ (hdual.le (pt s).2), one_pow]
  have hexp_cancel : Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
        (B.riemannForm (-pt s) (rmLevelLift P e N τ t) : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
        (B.riemannForm (pt s) (rmLevelLift P e N τ t) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp [map_neg]
  have hphase_cancel : B.riemannPhase (rmIntAction sp (-pt s)) u *
      B.riemannPhase (rmIntAction sq (pt s)) u = 1 := by
    simp only [h_even_phase (hdual.le (pt s).2), RealComplexForm.riemannPhase, coe_fourierChar_eq_exp,
      map_neg, LinearMap.neg_apply, Complex.ofReal_neg, mul_neg, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero]
  change (r • B).thetaShift (-(pt s : RMComplexSpace F))
      (rmShiftedThetaProduct P e n r τ δ p μ w) 0 *
    (r • B).thetaShift (pt s : RMComplexSpace F)
      (rmShiftedThetaProduct P e n r τ δ q μ' w) z = _
  rw [hp_sh, hq_sh, hneg_mult]
  have hsimp : (rmRescaledMult P e n r τ (pt s) ^ r *
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
          (B.riemannForm (-pt s) (rmLevelLift P e N τ t) : ℂ)) *
        B.riemannPhase (rmIntAction sp (-pt s)) u) *
      (rmRescaledMult P e n r τ (pt s) ^ r *
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
          (B.riemannForm (pt s) (rmLevelLift P e N τ t) : ℂ)) *
        B.riemannPhase (rmIntAction sq (pt s)) u) = 1 := by
    calc _ = (rmRescaledMult P e n r τ (pt s) ^ r * rmRescaledMult P e n r τ (pt s) ^ r) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
            (B.riemannForm (-pt s) (rmLevelLift P e N τ t) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
            (B.riemannForm (pt s) (rmLevelLift P e N τ t) : ℂ))) *
        (B.riemannPhase (rmIntAction sp (-pt s)) u *
          B.riemannPhase (rmIntAction sq (pt s)) u) := by ring
      _ = 1 * 1 * 1 := by rw [hmult_sq, hexp_cancel, hphase_cancel]
      _ = 1 := by ring
  calc _ = ((rmRescaledMult P e n r τ (pt s) ^ r *
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
          (B.riemannForm (-pt s) (rmLevelLift P e N τ t) : ℂ)) *
        B.riemannPhase (rmIntAction sp (-pt s)) u) *
      (rmRescaledMult P e n r τ (pt s) ^ r *
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
          (B.riemannForm (pt s) (rmLevelLift P e N τ t) : ℂ)) *
        B.riemannPhase (rmIntAction sq (pt s)) u)) *
      (rmShiftedThetaProduct P e n r τ δ p
          (fun k ↦ μ k - rmLevelIndexSmul P e N (p k).1 s) w 0 *
        rmShiftedThetaProduct P e n r τ δ q
          (fun k ↦ μ' k + rmLevelIndexSmul P e N (q k).1 s) w z) := by ring
    _ = _ := by rw [hsimp, one_mul]

end Lib.HilbertModularForms.Geometry.Engine
