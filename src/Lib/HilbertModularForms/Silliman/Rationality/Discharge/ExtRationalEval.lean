module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtAnalyticMap
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGAGACompat
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Pointwise Chart Evaluation on Good Loci for `C0_ext` (`ExtRationalEval`)

1. `eval_Pα_at_halfSpace`: evaluates `pkg.P_α` pointwise at `τ ∈ ℍ^F` where `pkg.f₀ τ ≠ 0`.
2. `pkg_f0_pow_mem_Γ₀`: `pkg.f₀ ^ extIndexInOne ep ∈ classicalSubgroupSubmodule pkg.Γ₀ w_ext`.
3. `f_std_holomorphic` & `chart_a_b_good_eq`: `evChart_ext ep j a'_j = evChart_ext ep j b'_j * f_std`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section RationalEvalHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma eval_Pα_at_halfSpace (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep)
    {τ : HilbertHalfSpace F} (hf0 : pkg.f₀.1 τ ≠ 0) :
    MvPolynomial.eval (fun a ↦ (rmExtNullForm ep a).1 τ / pkg.f₀.1 τ) pkg.P_α =
      pkg.A_prim.1 τ / pkg.f₀.1 τ ^ pkg.m_prim := by
  let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  let evH : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  let deg := pkg.P_α.totalDegree
  have : Finite (ExtIndex ep) := ep.instFiniteExt; let : Fintype (ExtIndex ep) := Fintype.ofFinite _
  let eExt := Fintype.equivFin (ExtIndex ep); let P' := MvPolynomial.rename eExt pkg.P_α
  have hdeg' : P'.totalDegree ≤ deg := MvPolynomial.totalDegree_rename_le _ _
  let C_P := mvpolyClearDen (fun k ↦ rmExtNullForm ep (eExt.symm k)) (fun _ ↦ pkg.f₀) P' deg
  have hC_alg : emb (C_P * pkg.f₀ ^ pkg.m_prim) =
      emb (pkg.A_prim * (∏ _k : Fin (Fintype.card (ExtIndex ep)), pkg.f₀ ^ deg)) := by
    have hmap := map_mvpolyClearDen emb (fun k ↦ rmExtNullForm ep (eExt.symm k)) (fun _ ↦ pkg.f₀)
      (fun k ↦ emb (rmExtNullForm ep (eExt.symm k)) / emb pkg.f₀)
      (fun k ↦ mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr pkg.hf₀_ne))
      P' hdeg'
    have hren : MvPolynomial.eval₂Hom (algebraMap ℂ _)
          (fun k ↦ emb (rmExtNullForm ep (eExt.symm k)) / emb pkg.f₀) P' =
        MvPolynomial.eval₂ (algebraMap ℂ _) (fun a ↦ emb (rmExtNullForm ep a) / emb pkg.f₀) pkg.P_α := by
      dsimp only [P']; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
      congr 1; funext a; simp
    have hPα' : MvPolynomial.eval₂ (algebraMap ℂ _) (fun a ↦ emb (rmExtNullForm ep a) / emb pkg.f₀) pkg.P_α =
        emb pkg.A_prim / emb (pkg.f₀ ^ pkg.m_prim) := pkg.hP_α
    have hprod_eq : (∏ _x : Fin (Fintype.card (ExtIndex ep)), emb (pkg.f₀ ^ deg)) =
        ∏ _x : Fin (Fintype.card (ExtIndex ep)), emb pkg.f₀ ^ deg := by simp
    have hd : emb pkg.A_prim / emb (pkg.f₀ ^ pkg.m_prim) * emb (pkg.f₀ ^ pkg.m_prim) = emb pkg.A_prim :=
      div_mul_cancel₀ _ ((map_ne_zero_iff emb (IsFractionRing.injective (HolomorphicHalfSpaceRing F)
        (FractionRing (HolomorphicHalfSpaceRing F)))).mpr (pow_ne_zero _ pkg.hf₀_ne))
    rw [map_mul, map_mul, map_prod, hprod_eq, show emb C_P = _ from hmap, hren, hPα', mul_assoc, hd,
      mul_comm]
  have hC_ring := IsFractionRing.injective (HolomorphicHalfSpaceRing F)
    (FractionRing (HolomorphicHalfSpaceRing F)) hC_alg
  have hev_ring := congrArg evH hC_ring
  have hC_ev := map_mvpolyClearDen evH (fun k ↦ rmExtNullForm ep (eExt.symm k)) (fun _ ↦ pkg.f₀)
    (fun k ↦ (rmExtNullForm ep (eExt.symm k)).1 τ / pkg.f₀.1 τ) (fun k ↦ mul_div_cancel₀ _ hf0) P' hdeg'
  have hren_ev : MvPolynomial.eval₂Hom (algebraMap ℂ ℂ)
        (fun k ↦ (rmExtNullForm ep (eExt.symm k)).1 τ / pkg.f₀.1 τ) P' =
      MvPolynomial.eval (fun a ↦ (rmExtNullForm ep a).1 τ / pkg.f₀.1 τ) pkg.P_α := by
    dsimp only [P']; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
    change MvPolynomial.eval₂ (RingHom.id ℂ) _ pkg.P_α = _; simp [MvPolynomial.eval_eq]
  simp only [map_mul, map_prod, map_pow] at hev_ring
  change evH C_P * pkg.f₀.1 τ ^ pkg.m_prim =
    pkg.A_prim.1 τ * (∏ _k : Fin (Fintype.card (ExtIndex ep)), pkg.f₀.1 τ ^ deg) at hev_ring
  change evH C_P = _ at hC_ev
  rw [hC_ev, hren_ev] at hev_ring
  have hprod_nz : (∏ _k : Fin (Fintype.card (ExtIndex ep)), evH pkg.f₀ ^ deg) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hf0
  rw [eq_div_iff (pow_ne_zero _ hf0)]
  exact mul_left_cancel₀ hprod_nz (by linear_combination hev_ring)

lemma pkg_f0_pow_mem_Γ₀ (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) :
    pkg.f₀ ^ extIndexInOne ep ∈ classicalSubgroupSubmodule pkg.Γ₀
      (((extIndexInOne ep * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) := by
  have hfi : (pkg.Γ₀.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    have : ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
      finiteIndex_extThetaLevelGroup_in_one ep
    Subgroup.finiteIndex_of_le (H := (extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl))
      fun _ h ↦ Subgroup.mem_subgroupOf.mpr (pkg.hΓ₁Γ₀ (Subgroup.mem_subgroupOf.mp h))
  refine koecher_mem_classicalSubgroupForms_of_finiteIndex hF P cl pkg.hΓ₀G hfi
    (pkg.f₀ ^ extIndexInOne ep).2 fun γ hγ ↦ ?_
  obtain ⟨c_γ, hc_pow, hf0_sl, -, -⟩ := exists_slash_const_of_mem_Γ₀ hF ep pkg hγ
  change slash (↑(extIndexInOne ep) * ↑(2 * 2 ^ Module.finrank ℚ F)) γ
    (fun τ ↦ pkg.f₀.1 τ ^ extIndexInOne ep) = fun τ ↦ pkg.f₀.1 τ ^ extIndexInOne ep
  rw [slash_pow]
  ext τ
  exact (congrArg (· ^ extIndexInOne ep) (hf0_sl τ)).trans (by rw [mul_pow, hc_pow, one_mul])

/-- Holomorphic quotient `f(τ) / h_j(τ)^D` on the chart open `V_chart ep j.1`. -/
def f_std_holomorphic (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) {k : ℤ} (D : ℕ)
    {Γ : Subgroup (GL (Fin 2) F)} (f : ClassicalSubgroupForms Γ k) :
    HodgeFrame.HolomorphicOnOpen F (V_chart ep j.1) :=
  ⟨fun z ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (z.1 w)) /
      (rmExtNullForm ep j.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z.1 w)) ^ D,
    fun z₀ hz₀ ↦ by
      have hnum : DifferentiableAt ℂ (fun z ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀ :=
        ((mem_classicalSubgroupForms_iff.mp f.2).2.1 z₀ hz₀.1).differentiableAt
          (isOpen_halfSpaceSet.mem_nhds hz₀.1)
      have hden : DifferentiableAt ℂ
          (fun z ↦ (rmExtNullForm ep j.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ D) z₀ :=
        (((rmExtNullForm ep j.1).2 z₀ hz₀.1).differentiableAt (isOpen_halfSpaceSet.mem_nhds hz₀.1)).pow D
      have hinv : DifferentiableAt ℂ
          (fun z ↦ ((rmExtNullForm ep j.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ D)⁻¹) z₀ :=
        (differentiableAt_inv (pow_ne_zero D hz₀.2)).comp z₀ hden
      refine (hnum.mul hinv).differentiableWithinAt.congr_of_eventuallyEq (nhdsWithin_le_nhds ?_) ?_
      · filter_upwards [(isOpen_V_chart ep j.1).mem_nhds hz₀] with z hz
        rw [extendZero_apply_of_mem _ hz, div_eq_mul_inv]; rfl
      · rw [extendZero_apply_of_mem _ hz₀, div_eq_mul_inv]; rfl⟩

omit [NumberField.IsTotallyReal F] in
lemma mvpoly_eval_halfSpace_eq {g D : ℕ} (f_basis : Fin g → HolomorphicHalfSpaceRing F)
    (f₀ : HolomorphicHalfSpaceRing F) (Q : MvPolynomial (Fin g) ℂ) (hD : Q.totalDegree ≤ D)
    {τ : HilbertHalfSpace F} (hf0 : f₀.1 τ ≠ 0) :
    (mvpolyClearDen f_basis (fun _ ↦ f₀) Q D).1 τ =
      (f₀.1 τ ^ D) ^ g * MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) Q := by
  let evH : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have h := map_mvpolyClearDen evH f_basis (fun _ ↦ f₀)
    (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (fun k ↦ mul_div_cancel₀ _ hf0) Q hD
  change (mvpolyClearDen f_basis (fun _ ↦ f₀) Q D).1 τ =
    (∏ _x : Fin g, f₀.1 τ ^ D) * MvPolynomial.eval₂Hom (algebraMap ℂ ℂ) _ Q at h
  simpa [Finset.prod_const] using h

lemma rat_clear_eq {K : Type*} [Field K] (r0 aden S Q : K) (g D D_A D_Q e : ℕ) (hQ : Q ≠ 0) :
    r0 ^ (g * D_Q) * (r0 ^ (g * D_A) * aden ^ e * S) * r0 ^ D =
      (r0 ^ (g * D_A) * aden ^ e * (r0 ^ (g * D_Q) * Q)) * ((S / Q) * r0 ^ D) := by
  calc r0 ^ (g * D_Q) * (r0 ^ (g * D_A) * aden ^ e * S) * r0 ^ D
      = (r0 ^ (g * D_A) * aden ^ e * r0 ^ (g * D_Q)) * S * r0 ^ D := by ring
    _ = (r0 ^ (g * D_A) * aden ^ e * r0 ^ (g * D_Q)) * (Q * (S / Q)) * r0 ^ D := by
        rw [mul_div_cancel₀ _ hQ]
    _ = _ := by ring

lemma chart_a_b_good_eq (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) {d : ℕ} (_ : 0 < d) (j : ExtNonemptyIdx ep)
    (f : ClassicalSubgroupForms pkg.Γ₀ (((extIndexInOne ep * d * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)))
    (P_cov Q₀ : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
    (A : Fin pkg.e_deg → MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
    (hP_cov : P_cov ≠ 0) (hQ₀ : Q₀ ≠ 0)
    (αSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin pkg.e_deg → ℂ)
    (τSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin pkg.e_deg → HilbertHalfSpace F)
    (hsplit : ∀ x, MvPolynomial.eval x (monicDiscriminant pkg.R pkg.e_deg * pkg.B_all) ≠ 0 →
      pkg.R.map (MvPolynomial.eval x) = ∏ j : Fin pkg.e_deg, (Polynomial.X - Polynomial.C (αSheet x j)))
    (hSheet_x : ∀ x, MvPolynomial.eval x (monicDiscriminant pkg.R pkg.e_deg * pkg.B_all) ≠ 0 →
      ∀ (ish : Fin pkg.e_deg) (k : Fin (Fintype.card (InfinitePlace F))),
        pkg.f₀.1 (τSheet x ish) ≠ 0 ∧ (pkg.f_basis k).1 (τSheet x ish) = x k * pkg.f₀.1 (τSheet x ish) ∧
          pkg.A_prim.1 (τSheet x ish) / pkg.f₀.1 (τSheet x ish) ^ pkg.m_prim = αSheet x ish)
    (h_eq : ∀ x, MvPolynomial.eval x P_cov ≠ 0 → MvPolynomial.eval x Q₀ ≠ 0 ∧ ∀ ish : Fin pkg.e_deg,
      MvPolynomial.eval x Q₀ * ((f.1 (τSheet x ish) * (pkg.f₀ ^ extIndexInOne ep).1 (τSheet x ish)) /
          (pkg.f₀ ^ extIndexInOne ep).1 (τSheet x ish) ^ (d + 1)) =
        ∑ m : Fin pkg.e_deg, MvPolynomial.eval x (A m) * (αSheet x ish) ^ (m : ℕ)) :
    let D := extIndexInOne ep * d
    let D_A := Finset.univ.sup fun m : Fin pkg.e_deg ↦ (A m).totalDegree
    let D_Q := Q₀.totalDegree; let D_P := pkg.P_α.totalDegree
    let : Algebra ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) := y0CAlgebra ep (W_ℂ ep j.1)
    let : Finite (ExtIndex ep) := ep.instFiniteExt; let : Fintype (ExtIndex ep) := Fintype.ofFinite _
    let eExt := Fintype.equivFin (ExtIndex ep)
    let f0_j := extF0W ep pkg j; let fk_j := extFkW ep pkg j
    let αNum_j := mvpolyClearDen (fun k ↦ extRatioA ep j (eExt.symm k)) (fun _ ↦ f0_j)
      (MvPolynomial.rename eExt pkg.P_α) D_P
    let αDen_j := f0_j ^ (Fintype.card (ExtIndex ep) * D_P)
    let cQ_j := mvpolyClearDen fk_j (fun _ ↦ f0_j) Q₀ D_Q
    let cA_j (m : Fin pkg.e_deg) := mvpolyClearDen fk_j (fun _ ↦ f0_j) (A m) D_A
    let cSum_j := ∑ m : Fin pkg.e_deg, cA_j m * αNum_j ^ (m : ℕ) * αDen_j ^ (pkg.e_deg - (m : ℕ))
    let a'_j := f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) * cSum_j * f0_j ^ D
    let b'_j := f0_j ^ (Fintype.card (InfinitePlace F) * D_A) * αDen_j ^ pkg.e_deg * cQ_j
    evChart_ext ep j a'_j = evChart_ext ep j b'_j * f_std_holomorphic ep j D f := by
  intro D D_A D_Q D_P _ _ _ eExt f0_j fk_j αNum_j αDen_j cQ_j cA_j cSum_j a'_j b'_j
  let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let f_std := f_std_holomorphic ep j D f
  ext z₀ hz₀; by_contra hdiff
  have hf_cont : ContinuousAt (fun z ↦ extendZero F (V_chart ep j.1) (evChart_ext ep j a'_j).1 z -
      extendZero F (V_chart ep j.1) (evChart_ext ep j b'_j).1 z *
        extendZero F (V_chart ep j.1) f_std.1 z) z₀ :=
    ((evChart_ext ep j a'_j).2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz₀)).sub
      (((evChart_ext ep j b'_j).2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz₀)).mul
        (f_std.2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz₀)))
  have hdiff' : extendZero F (V_chart ep j.1) (evChart_ext ep j a'_j).1 z₀ -
      extendZero F (V_chart ep j.1) (evChart_ext ep j b'_j).1 z₀ *
        extendZero F (V_chart ep j.1) f_std.1 z₀ ≠ 0 := by
    rw [extendZero_apply_of_mem _ hz₀, extendZero_apply_of_mem _ hz₀, extendZero_apply_of_mem _ hz₀]
    exact sub_ne_zero.mpr hdiff
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_V_chart ep j.1).mem_nhds hz₀) (hf_cont.eventually_ne hdiff'))
  let G_P := mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) P_cov P_cov.totalDegree
  let B_full := monicDiscriminant pkg.R pkg.e_deg * pkg.B_all
  let G_B := mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) B_full B_full.totalDegree
  let G_Q := mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) Q₀ Q₀.totalDegree
  have hGP_ne : G_P ≠ 0 := mvpoly_nonzero_on_halfSpace pkg.hf₀_ne pkg.hx_indep hP_cov
  have hGB_ne : G_B ≠ 0 := mvpoly_nonzero_on_halfSpace pkg.hf₀_ne pkg.hx_indep pkg.hlifts.1
  have hGQ_ne : G_Q ≠ 0 := mvpoly_nonzero_on_halfSpace pkg.hf₀_ne pkg.hx_indep hQ₀
  obtain ⟨z₁, hz₁_ball, hz₁_ne⟩ := halfSpaceSet_restrict_ne_zero
    (mul_ne_zero pkg.hf₀_ne (mul_ne_zero hGP_ne (mul_ne_zero hGB_ne hGQ_ne)))
    hr fun u hu ↦ (hr_sub hu).1.1
  have hz₁ := (hr_sub hz₁_ball).1; let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₁ w)
  have hf0_τ : pkg.f₀.1 τ₁ ≠ 0 := fun h ↦ hz₁_ne (by change pkg.f₀.1 τ₁ * _ = 0; rw [h, zero_mul])
  have hGP_τ : G_P.1 τ₁ ≠ 0 := fun h ↦ hz₁_ne (by change _ * (G_P.1 τ₁ * _) = 0; rw [h, zero_mul, mul_zero])
  have hGB_τ : G_B.1 τ₁ ≠ 0 := fun h ↦ hz₁_ne (by change _ * (_ * (G_B.1 τ₁ * _)) = 0; rw [h, zero_mul, mul_zero, mul_zero])
  let x₁ : Fin (Fintype.card (InfinitePlace F)) → ℂ := fun k ↦ (pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁
  have hPx₁ : MvPolynomial.eval x₁ P_cov ≠ 0 := fun h ↦ hGP_τ <| by
    rw [mvpoly_eval_halfSpace_eq pkg.f_basis pkg.f₀ P_cov le_rfl hf0_τ]; exact mul_eq_zero_of_right _ h
  have hBx₁ : MvPolynomial.eval x₁ B_full ≠ 0 := fun h ↦ hGB_τ <| by
    rw [mvpoly_eval_halfSpace_eq pkg.f_basis pkg.f₀ B_full le_rfl hf0_τ]; exact mul_eq_zero_of_right _ h
  have hQx₁ : MvPolynomial.eval x₁ Q₀ ≠ 0 := (h_eq x₁ hPx₁).1
  let α₁ : ℂ := pkg.A_prim.1 τ₁ / pkg.f₀.1 τ₁ ^ pkg.m_prim
  have hR_zero : (pkg.R.map (MvPolynomial.eval x₁)).eval α₁ = 0 := pkg.hR_ann τ₁ hf0_τ
  rw [hsplit x₁ hBx₁, Polynomial.eval_prod] at hR_zero
  obtain ⟨ish, -, hish⟩ := Finset.prod_eq_zero_iff.mp hR_zero
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hish
  obtain ⟨hf0_s, -, hα_s⟩ := hSheet_x x₁ hBx₁ ish ⟨0, Fintype.card_pos⟩
  have hfx_s : (fun k ↦ (pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁) =
      fun k ↦ (pkg.f_basis k).1 (τSheet x₁ ish) / pkg.f₀.1 (τSheet x₁ ish) := funext fun k ↦ by
    have h2 := (hSheet_x x₁ hBx₁ ish k).2.1; rw [h2, mul_div_cancel_right₀ _ hf0_s]
  obtain ⟨γ, hγ, hγ_eq⟩ := pkg.hsep_Γ₀ τ₁ (τSheet x₁ ish) hf0_τ hf0_s hBx₁ hfx_s (hish.trans hα_s.symm)
  have hf_rat_eq : f.1 τ₁ / pkg.f₀.1 τ₁ ^ D =
      (∑ m : Fin pkg.e_deg, MvPolynomial.eval x₁ (A m) * α₁ ^ (m : ℕ)) / MvPolynomial.eval x₁ Q₀ := by
    have hf0_pow_sl := (mem_classicalSubgroupForms_iff.mp (pkg_f0_pow_mem_Γ₀ hF ep pkg)).1 γ hγ
    have hf0_D_sl : slash (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) γ
        (fun τ ↦ (pkg.f₀ ^ extIndexInOne ep).1 τ ^ d) = fun τ ↦ (pkg.f₀ ^ extIndexInOne ep).1 τ ^ d := by
      have h := slash_pow ((extIndexInOne ep * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ) γ
        (pkg.f₀ ^ extIndexInOne ep).1 d
      have hwt : (d : ℤ) * ↑(extIndexInOne ep * (2 * 2 ^ Module.finrank ℚ F)) =
          ↑(D * (2 * 2 ^ Module.finrank ℚ F)) := by
        dsimp only [D]; push_cast; ring
      rw [← hwt]; ext τ
      exact (congr_fun h τ).trans (congrArg (· ^ d) (congr_fun hf0_pow_sl τ))
    have haf_f := congr_fun ((mem_classicalSubgroupForms_iff.mp f.2).1 γ hγ) τ₁
    have haf_0 := congr_fun hf0_D_sl τ₁; dsimp only [slash] at haf_f haf_0
    have hpow_D (τ : HilbertHalfSpace F) : (pkg.f₀ ^ extIndexInOne ep).1 τ ^ d = pkg.f₀.1 τ ^ D := by
      change (pkg.f₀.1 τ ^ extIndexInOne ep) ^ d = _; rw [← pow_mul]
    have haf_nz : automorphyFactor (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) γ τ₁ ≠ 0 :=
      automorphyFactor_ne_zero_of_gl _ γ τ₁
    have heq_f : f.1 τ₁ / pkg.f₀.1 τ₁ ^ D = f.1 (τSheet x₁ ish) / pkg.f₀.1 (τSheet x₁ ish) ^ D := by
      have hf1 : automorphyFactor (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) γ τ₁ *
          f.1 (τSheet x₁ ish) = f.1 τ₁ := by rw [← hγ_eq]; exact haf_f
      have h01 : automorphyFactor (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) γ τ₁ *
          pkg.f₀.1 (τSheet x₁ ish) ^ D = pkg.f₀.1 τ₁ ^ D := by
        rw [← hpow_D τ₁, ← hpow_D (τSheet x₁ ish), ← hγ_eq]; exact haf_0
      rw [← hf1, ← h01, mul_div_mul_left _ _ haf_nz]
    have h_sh := (h_eq x₁ hPx₁).2 ish
    have hf0_pow_nz : (pkg.f₀ ^ extIndexInOne ep).1 (τSheet x₁ ish) ≠ 0 :=
      pow_ne_zero _ hf0_s
    rw [pow_succ, mul_div_mul_right _ _ hf0_pow_nz, hpow_D] at h_sh
    rw [heq_f, eq_div_iff hQx₁, mul_comm, h_sh]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hish]
  let ev_j := (openHolEvalAlgHom hz₁).comp (evChart_ext ep j)
  have hev0_eq : ev_j f0_j = pkg.f₀.1 τ₁ / (rmExtNullForm ep j.1).1 τ₁ := extF0W_eval ep pkg j hz₁
  have hx_ev (k : Fin (Fintype.card (InfinitePlace F))) : ev_j f0_j * x₁ k = ev_j (fk_j k) := by
    change ev_j f0_j * x₁ k = (evChart_ext ep j (fk_j k)).eval hz₁
    rw [hev0_eq, extFkW_eval ep pkg j k hz₁]; dsimp only [x₁, τ₁]
    rw [mul_comm, div_mul_div_cancel₀ hf0_τ]
  have hcQ_ev : ev_j cQ_j = ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) * MvPolynomial.eval x₁ Q₀ := by
    have hm := map_mvpolyClearDen ev_j fk_j (fun _ ↦ f0_j) x₁ hx_ev Q₀ le_rfl
    dsimp only [cQ_j] at hm ⊢
    rw [hm, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm Q₀.totalDegree _]; rfl
  have hcA_ev (m : Fin pkg.e_deg) :
      ev_j (cA_j m) = ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) * MvPolynomial.eval x₁ (A m) := by
    have hm := map_mvpolyClearDen ev_j fk_j (fun _ ↦ f0_j) x₁ hx_ev (A m)
      (Finset.le_sup (f := fun n : Fin pkg.e_deg ↦ (A n).totalDegree) (Finset.mem_univ m))
    dsimp only [cA_j] at hm ⊢
    rw [hm, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm D_A _]; rfl
  have hα_ev_pt (k : Fin (Fintype.card (ExtIndex ep))) :
      ev_j f0_j * ((rmExtNullForm ep (eExt.symm k)).1 τ₁ / pkg.f₀.1 τ₁) = ev_j (extRatioA ep j (eExt.symm k)) := by
    change ev_j f0_j * _ = (evChart_ext ep j (extRatioA ep j (eExt.symm k))).eval hz₁
    rw [hev0_eq, extRatioA_eval ep j (eExt.symm k) hz₁]; dsimp only [τ₁]
    rw [mul_comm, div_mul_div_cancel₀ hf0_τ]
  have hαNum_ev : ev_j αNum_j = ev_j αDen_j * α₁ := by
    have hm := map_mvpolyClearDen ev_j (fun k ↦ extRatioA ep j (eExt.symm k)) (fun _ ↦ f0_j)
      (fun k ↦ (rmExtNullForm ep (eExt.symm k)).1 τ₁ / pkg.f₀.1 τ₁) hα_ev_pt
      (MvPolynomial.rename eExt pkg.P_α) (MvPolynomial.totalDegree_rename_le _ _)
    have hren : MvPolynomial.eval₂Hom (algebraMap ℂ ℂ)
          (fun k ↦ (rmExtNullForm ep (eExt.symm k)).1 τ₁ / pkg.f₀.1 τ₁) (MvPolynomial.rename eExt pkg.P_α) =
        MvPolynomial.eval (fun a ↦ (rmExtNullForm ep a).1 τ₁ / pkg.f₀.1 τ₁) pkg.P_α := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
      change MvPolynomial.eval₂ (RingHom.id ℂ) _ pkg.P_α = _; simp [MvPolynomial.eval_eq]
    rw [hren, eval_Pα_at_halfSpace ep pkg hf0_τ, Finset.prod_const, Finset.card_fin,
      ← pow_mul, mul_comm pkg.P_α.totalDegree _] at hm
    dsimp only [αNum_j, αDen_j]; rw [hm, map_pow]
  have hcSum_ev : ev_j cSum_j = ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) *
      (ev_j αDen_j) ^ pkg.e_deg * ∑ m : Fin pkg.e_deg, MvPolynomial.eval x₁ (A m) * α₁ ^ (m : ℕ) := by
    dsimp only [cSum_j]; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, hcA_ev, hαNum_ev]
    calc ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) * MvPolynomial.eval x₁ (A m) *
            (ev_j αDen_j * α₁) ^ (m : ℕ) * ev_j αDen_j ^ (pkg.e_deg - (m : ℕ))
        = ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) *
            (ev_j αDen_j ^ (m : ℕ) * ev_j αDen_j ^ (pkg.e_deg - (m : ℕ))) *
            (MvPolynomial.eval x₁ (A m) * α₁ ^ (m : ℕ)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel' m.2.le]
  have heq_z₁ : (evChart_ext ep j a'_j).eval hz₁ = (evChart_ext ep j b'_j).eval hz₁ * f_std.eval hz₁ := by
    change ev_j a'_j = ev_j b'_j * (f.1 τ₁ / (rmExtNullForm ep j.1).1 τ₁ ^ D)
    have hf_eq : f.1 τ₁ / (rmExtNullForm ep j.1).1 τ₁ ^ D =
        ((∑ m : Fin pkg.e_deg, MvPolynomial.eval x₁ (A m) * α₁ ^ (m : ℕ)) / MvPolynomial.eval x₁ Q₀) *
          (ev_j f0_j) ^ D := by
      rw [← hf_rat_eq, hev0_eq, div_pow, div_mul_div_cancel₀ (pow_ne_zero D hf0_τ)]
    rw [hf_eq]
    have ha : ev_j a'_j = ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) *
        (ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) * (ev_j αDen_j) ^ pkg.e_deg *
          ∑ m : Fin pkg.e_deg, MvPolynomial.eval x₁ (A m) * α₁ ^ (m : ℕ)) * ev_j f0_j ^ D := by
      dsimp only [a'_j]; rw [map_mul, map_mul, map_pow, map_pow, hcSum_ev]
    have hb : ev_j b'_j = ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) *
        (ev_j αDen_j) ^ pkg.e_deg *
        (ev_j f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) * MvPolynomial.eval x₁ Q₀) := by
      dsimp only [b'_j]; rw [map_mul, map_mul, map_pow, map_pow, hcQ_ev]
    rw [ha, hb]
    exact rat_clear_eq (ev_j f0_j) (ev_j αDen_j) _ _ (Fintype.card (InfinitePlace F)) D D_A D_Q pkg.e_deg hQx₁
  have hbad := (hr_sub hz₁_ball).2
  rw [Set.mem_ofPred_eq, extendZero_apply_of_mem _ hz₁, extendZero_apply_of_mem _ hz₁,
    extendZero_apply_of_mem _ hz₁] at hbad
  exact hbad (sub_eq_zero.mpr heq_z₁)

end RationalEvalHelpers

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
