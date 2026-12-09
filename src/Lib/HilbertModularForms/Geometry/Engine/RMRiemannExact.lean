module

public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.Shimura.ThetaNormality.NormalGeneration
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Exact Constant in the CM-Free `𝓞_F`-Riemann Theta Relation

Computes the exact relative index `[rmDualLattice (r² n) : rmRTorsionLattice] = ((r n)^g · deg)²`
and deduces `rmLevelRiemann_relation_exact` with the explicit `τ`-independent constant
`((r * n) ^ Module.finrank ℚ F * polDegree P e : ℂ)`, feeding regular Riemann coefficients on
`LevelThetaClosure`.
-/

@[expose] public section

noncomputable section

open Complex Finset NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem relIndex_rmLattice_rmRTorsionLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) :
    (rmLattice P τ).toAddSubgroup.relIndex (rmRTorsionLattice P e n r τ).toAddSubgroup =
      r ^ (2 * Module.finrank ℚ F) := by
  have := rmLattice_discrete P τ; have := rmLattice_isZLattice P τ
  have hr0 : r ≠ 0 := hr.pos.ne'; have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
  let e1 : rmRTorsionLattice P e n r τ ≃ₗ[ℤ] rmLattice P τ :=
    { toFun := fun u ↦ ⟨r • u.1, u.2.2⟩, map_add' := fun u v ↦ Subtype.ext (smul_add r u.1 v.1), map_smul' := fun c u ↦ Subtype.ext (smul_comm r c u.1)
      invFun := fun y ↦ ⟨(r : ℝ)⁻¹ • y.1, mem_rmRTorsionLattice_of_nsmul_mem P he hn hr τ (by rw [← Nat.cast_smul_eq_nsmul ℝ r, smul_smul, mul_inv_cancel₀ hrR, one_smul]; exact y.2)⟩
      left_inv := fun u ↦ Subtype.ext (by dsimp; rw [← Nat.cast_smul_eq_nsmul ℝ r, smul_smul, inv_mul_cancel₀ hrR, one_smul])
      right_inv := fun y ↦ Subtype.ext (by dsimp; rw [← Nat.cast_smul_eq_nsmul ℝ r, smul_smul, mul_inv_cancel₀ hrR, one_smul]) }
  let d := 2 * Module.finrank ℚ F
  have hfin : Module.finrank ℤ (rmLattice P τ) = d := by
    have heq : (TauCeti.HilbertModular.polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ ≃ₗ[ℤ] rmLattice P τ :=
      Submodule.equivMapOfInjective (rmPeriodMap τ) (rmPeriodMap_injective τ) _
    rw [← heq.finrank_eq]; exact TauCeti.HilbertModular.finrank_int_polarizationLattice P.ne_zero
  let b := (Module.finBasis ℤ (rmLattice P τ)).reindex (finCongr hfin); have : NeZero r := ⟨hr0⟩
  let f : rmRTorsionLattice P e n r τ →ₗ[ℤ] (Fin d → ZMod r) :=
    { toFun := fun u i ↦ (b.equivFun (e1 u) i : ZMod r), map_add' := fun u v ↦ by ext i; simp, map_smul' := fun c u ↦ by ext i; simp [zsmul_eq_mul] }
  have hsurj : Function.Surjective f := fun g ↦ by
    choose c hc using fun i ↦ ZMod.intCast_surjective (g i); refine ⟨e1.symm (b.equivFun.symm c), funext fun i ↦ ?_⟩
    show ((b.equivFun (e1 (e1.symm (b.equivFun.symm c))) i : ℤ) : ZMod r) = g i; rw [e1.apply_symm_apply, b.equivFun.apply_symm_apply]; exact hc i
  have hker : LinearMap.ker f = (rmLattice P τ).submoduleOf (rmRTorsionLattice P e n r τ) := by
    ext ⟨u, hu⟩; rw [LinearMap.mem_ker, funext_iff]
    change (∀ i, ((b.equivFun (e1 ⟨u, hu⟩) i : ℤ) : ZMod r) = 0) ↔ u ∈ rmLattice P τ
    simp_rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun hdiv ↦ ?_, fun huL i ↦ ?_⟩
    · choose w hw using hdiv; let y : rmLattice P τ := b.equivFun.symm w
      have hy : (r : ℤ) • y = e1 ⟨u, hu⟩ := by
        apply b.equivFun.injective; ext i; rw [map_zsmul, Pi.smul_apply, smul_eq_mul, b.equivFun.apply_symm_apply, hw i]
      have hyR : (r : ℝ) • y.1 = (r : ℝ) • u := by
        simpa [e1, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ r] using congrArg (fun z : rmLattice P τ ↦ z.1) hy
      exact (smul_right_inj hrR).mp hyR ▸ y.2
    · have he1 : e1 ⟨u, hu⟩ = (r : ℤ) • (⟨u, huL⟩ : rmLattice P τ) := by ext1; simp [e1]
      rw [he1, map_zsmul]; exact ⟨b.equivFun ⟨u, huL⟩ i, rfl⟩
  have hcard := Nat.card_congr (f.quotKerEquivOfSurjective hsurj).toEquiv; rw [hker] at hcard
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  change Nat.card (rmRTorsionLattice P e n r τ ⧸ (rmLattice P τ).submoduleOf (rmRTorsionLattice P e n r τ)) = _
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem relIndex_rmRTorsionLattice_rmDualLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) :
    (rmRTorsionLattice P e n r τ).toAddSubgroup.relIndex
        (rmDualLattice P e (r * r * n) τ).toAddSubgroup =
      ((r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hmul := AddSubgroup.relIndex_mul_relIndex (rmLattice P τ).toAddSubgroup (rmRTorsionLattice P e n r τ).toAddSubgroup
    (rmDualLattice P e (r * r * n) τ).toAddSubgroup (rmLattice_le_rmRTorsionLattice P he hn hr τ) (fun _ h ↦ h.1)
  have hLD : (rmLattice P τ).toAddSubgroup.relIndex (rmDualLattice P e (r * r * n) τ).toAddSubgroup =
      ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]; exact card_rmDualTorsion P he hN0 τ
  rw [relIndex_rmLattice_rmRTorsionLattice P he hn hr τ, hLD] at hmul
  have hrhs : ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 =
      r ^ (2 * Module.finrank ℚ F) * ((r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by simp only [mul_pow, ← pow_mul]; ring
  rw [hrhs] at hmul; exact mul_left_cancel₀ (pow_ne_zero _ hr.pos.ne') hmul
private lemma rmIntAction_mul (c₁ c₂ : 𝓞 F) (z : RMComplexSpace F) : rmIntAction (c₁ * c₂) z = rmIntAction c₁ (rmIntAction c₂ z) := by ext w; simp [rmIntAction, map_mul, mul_assoc]
private lemma rmIntAction_natCast (k : ℕ) (z : RMComplexSpace F) : rmIntAction (k : 𝓞 F) z = (k : ℂ) • z := by ext w; simp [rmIntAction]
private lemma rmRTorsionLattice_dualLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    (r • rmAutomorphyForm e (r * r * n) τ).dualLattice (L := rmRTorsionLattice P e n r τ) = rmDualLattice P e (r * r * n) τ := by
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  have hrf (a b : RMComplexSpace F) : (r • rmAutomorphyForm e (r * r * n) τ).riemannForm a b = (r : ℝ) * (rmAutomorphyForm e (r * r * n) τ).riemannForm a b := by simp [riemannForm_def]
  refine le_antisymm (fun u hu l hl ↦ ?_) (fun u hu l hl ↦ ?_)
  · obtain ⟨k, hk⟩ := hu ((r : ℝ)⁻¹ • l) (mem_rmRTorsionLattice_of_nsmul_mem P he hn hr τ (by rw [← Nat.cast_smul_eq_nsmul ℝ r, smul_smul, mul_inv_cancel₀ hrR, one_smul]; exact hl))
    rw [hrf, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrR, one_mul] at hk; exact ⟨k, hk⟩
  · obtain ⟨k, hk⟩ := hu (r • l) hl.2; rw [map_nsmul, nsmul_eq_mul, ← hrf] at hk; exact ⟨k, hk⟩
private lemma odd_card_rmLevelIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) : Odd (Nat.card (RMLevelIndex P e (r * r * n))) := by
  rw [card_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')]
  exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
private lemma exists_periodMap_of_mem_rmDualLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) {u : RMComplexSpace F}
    (hu : u ∈ rmDualLattice P e (r * r * n) τ) :
    ∃ x : Fin 2 → F, x 0 ∈ rmDualIdeal0 P e (r * r * n) ∧ x 1 ∈ rmDualIdeal1 e (r * r * n) ∧ rmPeriodMap τ x = u := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : (Nat.card (RMLevelIndex P e (r * r * n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (odd_card_rmLevelIndex P he hn hr).pos.ne'
  obtain ⟨y, -, hy⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ hu
  have heq : rmPeriodMap τ ((Nat.card (RMLevelIndex P e (r * r * n)) : F)⁻¹ • y) = u := (smul_right_inj (M := RMComplexSpace F) hM0).mp <| by
    rw [Nat.cast_smul_eq_nsmul ℝ _ u, ← hy, Nat.cast_smul_eq_nsmul ℝ, ← map_nsmul, ← Nat.cast_smul_eq_nsmul F, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (odd_card_rmLevelIndex P he hn hr).pos.ne'), one_smul]
  have hx := (mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hN0 τ _).mp (heq ▸ hu)
  exact ⟨_, hx.1, hx.2, heq⟩
private lemma rmLevelLift_sub_periodMap_mem' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e n) :
    rmLevelLift P e n τ s - rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈ rmLattice P τ := by
  classical
  have h0 : (if s.1 = 0 then 0 else rmThetaLift P e n s.1) - rmThetaLift P e n s.1 ∈ rmLatIdeal0 (F := F) := by
    by_cases h : s.1 = 0 <;> simp [h, rmThetaLift_zero_mem_lat]
  have h1 : (if s.2 = 0 then 0 else rmDualLift1 P e n s.2) - rmDualLift1 P e n s.2 ∈ rmLatIdeal1 P := by
    split_ifs with h
    · rw [zero_sub, neg_mem_iff]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp
        (show Submodule.Quotient.mk (Quotient.out s.2) = 0 from (Quotient.out_eq s.2).trans h)
    · simp
  rw [rmLevelLift, ← map_sub]
  exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩
private lemma rmPeriodMap_sub_rmLevelLift_mem' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) {x : Fin 2 → F} (hx0 : x 0 ∈ rmDualIdeal0 P e n) (hx1 : x 1 ∈ rmDualIdeal1 e n) :
    rmPeriodMap τ x - rmLevelLift P e n τ (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩) ∈ rmLattice P τ := by
  let s : RMLevelIndex P e n := (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩)
  have h0 : x 0 - rmThetaLift P e n s.1 ∈ rmLatIdeal0 (F := F) := (Submodule.Quotient.eq (rmLatIdeal0.submoduleOf (rmDualIdeal0 P e n))).mp (Quotient.out_eq s.1).symm
  have h1 : x 1 - rmDualLift1 P e n s.2 ∈ rmLatIdeal1 P := (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp (Quotient.out_eq s.2).symm
  have hpm : rmPeriodMap τ x - rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈ rmLattice P τ := by
    rw [← map_sub]; exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩
  simpa using sub_mem hpm (rmLevelLift_sub_periodMap_mem' P e n τ s)
private lemma rmLevelLift_linComb_sub_mem' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) {K : Type} [Fintype K] (a : K → 𝓞 F) (ν : K → RMLevelIndex P e n) :
    ∑ k : K, rmIntAction (a k) (rmLevelLift P e n τ (ν k)) - rmLevelLift P e n τ (∑ k : K, rmLevelIndexSmul P e n (a k) (ν k)) ∈ rmLattice P τ := by
  let xk (k : K) : Fin 2 → F := fun i ↦ (a k : F) * ![rmThetaLift P e n (ν k).1, rmDualLift1 P e n (ν k).2] i
  have hsum1 : ∑ k : K, rmIntAction (a k) (rmLevelLift P e n τ (ν k)) - rmPeriodMap τ (∑ k : K, xk k) ∈ rmLattice P τ := by
    rw [map_sum, ← Finset.sum_sub_distrib]; refine (rmLattice P τ).sum_mem fun k _ ↦ ?_
    rw [show xk k = fun i ↦ (a k : F) * ![rmThetaLift P e n (ν k).1, rmDualLift1 P e n (ν k).2] i from rfl, ← rmIntAction_rmPeriodMap, ← map_sub]
    exact rmIntAction_mem_rmLattice P τ (a k) (rmLevelLift_sub_periodMap_mem' P e n τ (ν k))
  have hx0k (k : K) : xk k 0 ∈ rmDualIdeal0 P e n := by simpa [xk, rmDualIdeal0, Algebra.smul_def] using Submodule.smul_mem (((FractionalIdeal.spanSingleton
    (𝓞 F)⁰ ((n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (a k) (rmThetaLift_mem P e n (ν k).1)
  have hx1k (k : K) : xk k 1 ∈ rmDualIdeal1 e n := by simpa [xk, rmDualIdeal1, rmDualLift1, Algebra.smul_def] using Submodule.smul_mem (((FractionalIdeal.spanSingleton
    (𝓞 F)⁰ ((n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (a k) (Quotient.out (ν k).2).2
  have hx0 : (∑ k : K, xk k) 0 ∈ rmDualIdeal0 P e n := by rw [Finset.sum_apply]; exact (rmDualIdeal0 P e n).sum_mem fun k _ ↦ hx0k k
  have hx1 : (∑ k : K, xk k) 1 ∈ rmDualIdeal1 e n := by rw [Finset.sum_apply]; exact (rmDualIdeal1 e n).sum_mem fun k _ ↦ hx1k k
  have hmk : (Submodule.Quotient.mk ⟨(∑ k : K, xk k) 0, hx0⟩, Submodule.Quotient.mk ⟨(∑ k : K, xk k) 1, hx1⟩) = ∑ k : K, rmLevelIndexSmul P e n (a k) (ν k) := by
    have h0 : (⟨(∑ k, xk k) 0, hx0⟩ : rmDualIdeal0 P e n) = ∑ k, ⟨xk k 0, hx0k k⟩ := by ext; simp [Finset.sum_apply]
    have h1 : (⟨(∑ k, xk k) 1, hx1⟩ : rmDualIdeal1 e n) = ∑ k, ⟨xk k 1, hx1k k⟩ := by ext; simp [Finset.sum_apply]
    ext; · rw [Prod.fst_sum, h0, ← Submodule.mkQ_apply]; exact map_sum (rmLatIdeal0.submoduleOf (rmDualIdeal0 P e n)).mkQ _ _
    · rw [Prod.snd_sum, h1, ← Submodule.mkQ_apply]; exact map_sum ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n)).mkQ _ _
  have htot := add_mem hsum1 (hmk ▸ rmPeriodMap_sub_rmLevelLift_mem' P e n τ hx0 hx1); rwa [sub_add_sub_cancel] at htot
private lemma rmMultiplier_add_mem_rmLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {u l : RMComplexSpace F} (hu : u ∈ rmDualLattice P e (r * r * n) τ) (hl : l ∈ rmLattice P τ) :
    rmMultiplier e (r * r * n) τ (u + l) = rmMultiplier e (r * r * n) τ u * rmMultiplier e (r * r * n) τ l *
      Complex.exp (Real.pi * Complex.I * ((rmAutomorphyForm e (r * r * n) τ).riemannForm u l : ℂ)) := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hNe : (((r * r * n : ℕ) : F) * e) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hN0) (ne_zero_of_isTotallyPositive he.2.1)
  obtain ⟨x, hx0, _, rfl⟩ := exists_periodMap_of_mem_rmDualLattice P he hn hr τ hu; obtain ⟨y, hy, rfl⟩ := hl
  have hx0' : (((r * r * n : ℕ) : F) * e) * x 0 ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx0
    obtain ⟨z, hz, hxz⟩ := hx0; rwa [hxz, mul_inv_cancel_left₀ hNe]
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp
    (by simpa [mul_assoc] using FractionalIdeal.mul_mem_mul hx0' (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).2) 1 (FractionalIdeal.one_mem_one _)
  rw [Algebra.traceForm_apply, mul_one] at hk
  have hk' : Algebra.trace ℚ F (((r * r * n : ℕ) : ℚ) • (e * x 0 * y 1)) = k := by rw [Rat.smul_def, Rat.cast_natCast]; convert hk.symm using 2; push_cast; ring
  rw [map_smul, smul_eq_mul] at hk'
  have htr : ((r * r * n : ℕ) : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * x 0 * y 1) : ℂ) = k := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_intCast]
      using congrArg (fun a : ℝ ↦ (a : ℂ)) (show ((r * r * n : ℕ) : ℝ) * ∑ w, realEmb w (e * x 0 * y 1) = k by rw [sum_realEmb_eq_trace]; exact_mod_cast hk')
  have harg (v : Fin 2 → F) : ∑ w : InfinitePlace F, ((r * r * n : ℕ) : ℂ) * (realEmb w e : ℂ) * (rmCoordX τ w (rmPeriodMap τ v) : ℂ) *
      (rmCoordY τ w (rmPeriodMap τ v) : ℂ) = ((r * r * n : ℕ) : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * v 0 * v 1) : ℂ) := by
    simp_rw [(rmCoord_rmPeriodMap τ v _).1, (rmCoord_rmPeriodMap τ v _).2, map_mul]; simp only [Complex.ofReal_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hE : ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmPeriodMap τ x) (rmPeriodMap τ y) : ℂ) =
      ((r * r * n : ℕ) : ℂ) * (∑ w, (realEmb w (e * x 1 * y 0) : ℂ) - ∑ w, (realEmb w (e * x 0 * y 1) : ℂ)) := by
    rw [rmAutomorphyForm_riemannForm_periodMap]
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_ratCast, mul_sub, map_sub, map_mul, Complex.ofReal_sub, Finset.sum_sub_distrib, mul_assoc]
      using congrArg (fun a : ℝ ↦ (a : ℂ)) (congrArg (((r * r * n : ℕ) : ℝ) * ·) (sum_realEmb_eq_trace (e * (x 1 * y 0 - x 0 * y 1))).symm)
  simp only [rmMultiplier, ← Complex.exp_add, ← map_add]; simp only [Complex.ofReal_mul, Complex.ofReal_natCast, harg]
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, hE]
  have hsplit : ∑ w : InfinitePlace F, (realEmb w (e * (x + y) 0 * (x + y) 1) : ℂ) = ∑ w, (realEmb w (e * x 0 * x 1) : ℂ) +
      ∑ w, (realEmb w (e * y 0 * y 1) : ℂ) + ∑ w, (realEmb w (e * x 1 * y 0) : ℂ) + ∑ w, (realEmb w (e * x 0 * y 1) : ℂ) := by
    simp only [Pi.add_apply, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  have hexp : Real.pi * Complex.I * (((r * r * n : ℕ) : ℂ) * (∑ w, (realEmb w (e * x 0 * x 1) : ℂ) + ∑ w, (realEmb w (e * y 0 * y 1) : ℂ) +
      ∑ w, (realEmb w (e * x 1 * y 0) : ℂ) + ∑ w, (realEmb w (e * x 0 * y 1) : ℂ))) -
      (Real.pi * Complex.I * (((r * r * n : ℕ) : ℂ) * ∑ w, (realEmb w (e * x 0 * x 1) : ℂ)) + Real.pi * Complex.I * (((r * r * n : ℕ) : ℂ) * ∑ w, (realEmb w (e * y 0 * y 1) : ℂ)) +
      Real.pi * Complex.I * (((r * r * n : ℕ) : ℂ) * (∑ w, (realEmb w (e * x 1 * y 0) : ℂ) - ∑ w, (realEmb w (e * x 0 * y 1) : ℂ)))) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination (2 * Real.pi * Complex.I) * htr
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
private lemma rmLevelThetaCoord_thetaShift_of_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) {u : RMComplexSpace F}
    {s t : RMLevelIndex P e (r * r * n)} (hsub : u - rmLevelLift P e (r * r * n) τ s ∈ rmLattice P τ) :
    (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLevelThetaCoord P e n r τ t) = (rmRescaledMult P e n r τ u *
      Complex.exp (-2 * Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) *
        ((rmAutomorphyForm e (r * r * n) τ).riemannForm u (rmLevelLift P e (r * r * n) τ t) : ℂ))) • rmLevelThetaCoord P e n r τ (s + t) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; set M := Nat.card (RMLevelIndex P e (r * r * n))
  let lift := rmLevelLift P e (r * r * n) τ; let B := rmAutomorphyForm e (r * r * n) τ; let l := u - lift s; have hl : l ∈ rmLattice P τ := hsub
  have hu_eq : u = lift s + l := by dsimp [l]; abel
  have hAH := rmIsAppellHumbert P he.1 (r * r * n) τ; have hs_dual : lift s ∈ rmDualLattice P e (r * r * n) τ := rmLevelLift_mem_rmDualLattice P he hN0 τ s
  have ht_dual : lift t ∈ rmDualLattice P e (r * r * n) τ := rmLevelLift_mem_rmDualLattice P he hN0 τ t
  have hM_odd : M = 2 * (M / 2) + 1 := by have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp (odd_card_rmLevelIndex P he hn hr); omega
  have hχl : rmRescaledMult P e n r τ l = rmMultiplier e (r * r * n) τ l := by
    change rmMultiplier e (r * r * n) τ l ^ M = _; rw [hM_odd, pow_add, pow_mul, pow_one, rmMultiplier_sq_eq_one P he.1 (r * r * n) τ l hl, one_pow, one_mul]
  obtain ⟨k₁, hk₁⟩ := hs_dual l hl
  have hexp_l : Complex.exp (-(Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ))) = Complex.exp (Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ)) ^ M := by
    rw [← Complex.exp_natCast_mul, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    have hM1 : (M : ℂ) + 1 = 2 * ((M / 2 : ℕ) : ℂ) + 2 := by exact_mod_cast (by omega : M + 1 = 2 * (M / 2) + 2)
    have h1 : -(Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ)) - (M : ℂ) * (Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ)) =
        (-(((M / 2 : ℕ) : ℤ) * k₁ + k₁) : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [B, lift] at hk₁ ⊢; rw [hk₁]; simp only [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast, Complex.ofReal_intCast]
      linear_combination -(Real.pi * Complex.I * (k₁ : ℂ)) * hM1
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  have hrm : rmRescaledMult P e n r τ u = Complex.exp (-(Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ))) * rmMultiplier e (r * r * n) τ l * rmRescaledMult P e n r τ (lift s) := by
    conv_lhs => rw [hu_eq, rmRescaledMult, rmMultiplier_add_mem_rmLattice P he hn hr τ hs_dual hl, mul_pow, mul_pow]
    change _ * rmRescaledMult P e n r τ l * _ = _; rw [hχl, ← hexp_l]; dsimp [rmRescaledMult]; ring
  obtain ⟨k₂, hk₂⟩ := ht_dual l hl
  have hexp_t : Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (lift s) (lift t) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm u (lift t) : ℂ)) := by
    rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    have hE_sub : (B.riemannForm (lift s) (lift t) : ℂ) - B.riemannForm u (lift t) = (k₂ : ℂ) := by
      have hswap : B.riemannForm l (lift t) = -B.riemannForm (lift t) l := by simp [B, riemannForm_def, ← neg_div]
      rw [hu_eq, map_add, LinearMap.add_apply, hswap, hk₂]; simp [Complex.ofReal_intCast]
    have h1 : -2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (lift s) (lift t) : ℂ) -
        -2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm u (lift t) : ℂ) = (-(((M / 2 : ℕ) : ℤ) * k₂) : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]; linear_combination (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ)) * hE_sub
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  rw [hu_eq, hAH.thetaShift_add_eq_smul_of_mem (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ t) (lift s) hl,
    rmLevelThetaCoord_thetaShift P he hn hr τ s t, smul_smul, ← hu_eq, hrm, hexp_t]; congr 1; ring
private lemma thetaShift_rmLevelThetaProduct_eq_prod (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) {K : Type} [Fintype K] {p : K → 𝓞 F × 𝓞 F} (hp1 : ∑ l : K, (p l).1 * (p l).1 = (r : 𝓞 F))
    (hp2 : ∑ l : K, (p l).1 * (p l).2 = 0) (μ : K → RMLevelIndex P e (r * r * n)) (u w z : RMComplexSpace F) :
    (r • rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLevelThetaProduct P e n r τ p μ w) z =
      ∏ k : K, (rmAutomorphyForm e (r * r * n) τ).thetaShift (rmIntAction (p k).1 u) (rmLevelThetaCoord P e n r τ (μ k)) (rmIntAction (p k).1 z + rmIntAction (p k).2 w) := by
  have hsum_act (a : K → 𝓞 F) (v : RMComplexSpace F) : ∑ k : K, rmIntAction (a k) v = rmIntAction (∑ k : K, a k) v := by ext x; simp [rmIntAction, map_sum, Finset.sum_mul]
  have hnorm (z' : RMComplexSpace F) : ∑ k : K, rmAutomorphyForm e (r * r * n) τ (rmIntAction (p k).1 u) (rmIntAction (p k).1 z') = (r : ℂ) * rmAutomorphyForm e (r * r * n) τ u z' := by
    simp_rw [rmAutomorphyForm_rmIntAction_adj, ← rmIntAction_mul]; rw [← map_sum, hsum_act, hp1, rmIntAction_natCast, map_smul, smul_eq_mul]
  have horth : ∑ k : K, rmAutomorphyForm e (r * r * n) τ (rmIntAction (p k).1 u) (rmIntAction (p k).2 w) = 0 := by
    simp_rw [rmAutomorphyForm_rmIntAction_adj, ← rmIntAction_mul]; rw [← map_sum, hsum_act, hp2, show rmIntAction (0 : 𝓞 F) w = 0 by ext _; simp [rmIntAction], map_zero]
  simp only [rmLevelThetaProduct, thetaShift_apply_apply, FunLike.coe_smul, Pi.smul_apply, Finset.prod_mul_distrib, ← Complex.exp_sum, map_add]
  congr 1; · congr 1; simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, hnorm, horth]; ring
  · refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [add_right_comm]
omit [NumberField.IsTotallyReal F] in
private lemma rmLevelIndexSmul_neg (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (c : 𝓞 F) (s : RMLevelIndex P e N) :
    rmLevelIndexSmul P e N c (-s) = -rmLevelIndexSmul P e N c s := by
  have hq {S : Submodule ℤ F} {L : Submodule ℤ S} (a : S ⧸ L) : Quotient.out (-a) + Quotient.out a ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero]; have h1 : Submodule.Quotient.mk (Quotient.out (-a)) = -a := Quotient.out_eq _
    have h2 : Submodule.Quotient.mk (Quotient.out a) = a := Quotient.out_eq _
    change Submodule.mkQ L (Quotient.out (-a) + Quotient.out a) = 0; rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, h1, h2, neg_add_cancel]
  ext <;> refine eq_neg_iff_add_eq_zero.mpr ?_
  · change Submodule.mkQ _ _ + Submodule.mkQ _ _ = 0; rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hsm := Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) c
      (show (↑(Quotient.out (-s.1)) + ↑(Quotient.out s.1) : F) ∈ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) from hq s.1)
    rw [Algebra.smul_def] at hsm; change (↑c * rmThetaLift P e N (-s).1 + ↑c * rmThetaLift P e N s.1 : F) ∈ rmLatIdeal0
    rw [← mul_add]; simpa only [rmThetaLift, NumberField.RingOfIntegers.coe_eq_algebraMap, Prod.fst_neg, rmLatIdeal0, Submodule.restrictScalars_mem] using hsm
  · change Submodule.mkQ _ _ + Submodule.mkQ _ _ = 0; rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hsm := Submodule.smul_mem ((TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) c
      (show (↑(Quotient.out (-s.2)) + ↑(Quotient.out s.2) : F) ∈ ((TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) from hq s.2)
    rw [Algebra.smul_def] at hsm; change (↑c * rmDualLift1 P e N (-s).2 + ↑c * rmDualLift1 P e N s.2 : F) ∈ rmLatIdeal1 P
    rw [← mul_add]; simpa only [rmDualLift1, NumberField.RingOfIntegers.coe_eq_algebraMap, Prod.snd_neg, rmLatIdeal1, Submodule.restrictScalars_mem] using hsm

theorem rmLevelRiemann_relation_exact (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {K : Type} [Fintype K] [Fintype (RMLevelIndex P e (r * r * n))]
    {p q : K → 𝓞 F × 𝓞 F} (hp : IsRMRiemannTuple r p) (hq : IsRMRiemannTuple r q)
    {μ μ' : K → RMLevelIndex P e (r * r * n)}
    (hsum : ∑ k : K, rmLevelIndexSmul P e (r * r * n) (p k).1 (μ k) =
      ∑ k : K, rmLevelIndexSmul P e (r * r * n) (q k).1 (μ' k))
    (w z : RMComplexSpace F) :
    (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
        rmLevelThetaProduct P e n r τ q μ' w 0 * rmLevelThetaProduct P e n r τ p μ w z =
      (((r * n) ^ Module.finrank ℚ F * polDegree P e : ℕ) : ℂ) *
        ∑ s : RMLevelIndex P e (r * r * n),
          rmLevelThetaProduct P e n r τ p (fun k ↦ μ k - rmLevelIndexSmul P e (r * r * n) (p k).1 s) w 0 *
          rmLevelThetaProduct P e n r τ q (fun k ↦ μ' k + rmLevelIndexSmul P e (r * r * n) (q k).1 s) w z := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let N := r * r * n; let B := rmAutomorphyForm e N τ; let χ := rmMultiplier e N τ
  let Lr := rmRTorsionLattice P e n r τ; let M := Nat.card (RMLevelIndex P e N)
  have hL_le : rmLattice P τ ≤ Lr := rmLattice_le_rmRTorsionLattice P he hn hr τ
  have := rmLattice_discrete P τ; have := rmLattice_isZLattice P τ; have := isFullRankLattice_rmRTorsionLattice P he hn hr τ
  have hAH_Lr : IsAppellHumbert (L := Lr) B χ := isAppellHumbert_rmRTorsionLattice P he hn hr τ
  have hdual : (r • B).dualLattice (L := Lr) = rmDualLattice P e N τ := rmRTorsionLattice_dualLattice P he hn hr τ
  let t := ∑ k : K, rmLevelIndexSmul P e N (p k).1 (μ k)
  have hdatum : IsAppellHumbert (L := Lr) (r • B) (fun l ↦ (χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t)) :=
    (hAH_Lr.nsmul r).mul_riemannPhase (rmLevelLift P e N τ t) B
  have hpos : IsPosRiemann (r • B) := (rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ).nsmul hr.pos.ne'
  have hphase_sum {a : K → 𝓞 F} {ν : K → RMLevelIndex P e N} (htν : ∑ k : K, rmLevelIndexSmul P e N (a k) (ν k) = t)
      {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e N τ) :
      (∑ k : K, B.riemannForm (rmIntAction (a k) u) (rmLevelLift P e N τ (ν k))) - B.riemannForm u (rmLevelLift P e N τ t) ∈ Set.range (Int.cast : ℤ → ℝ) := by
    have h1 (k : K) : B.riemannForm (rmIntAction (a k) u) (rmLevelLift P e N τ (ν k)) = B.riemannForm u (rmIntAction (a k) (rmLevelLift P e N τ (ν k))) := by
      simp only [riemannForm_def]; congr 3; exact rmAutomorphyForm_rmIntAction_adj e N τ (a k) u _; exact (rmAutomorphyForm_rmIntAction_adj e N τ (a k) _ u).symm
    simp_rw [h1, ← map_sum, ← map_sub]; obtain ⟨m, hm⟩ := hu _ (htν ▸ rmLevelLift_linComb_sub_mem' P e N τ a ν); exact ⟨m, hm.symm⟩
  have hLag_mem := rmLagTheta0_mem_thetaSpace_rmRTorsionLattice P he hn hr τ
  have hmem {a : K → 𝓞 F × 𝓞 F} (ha : IsRMRiemannTuple r a) {ν : K → RMLevelIndex P e N} (htν : ∑ k : K, rmLevelIndexSmul P e N (a k).1 (ν k) = t) :
      rmLevelThetaProduct P e n r τ a ν w ∈ (r • B).thetaSpace (L := Lr) (fun l ↦ (χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t)) := by
    refine ⟨?_, fun l hl z' ↦ ?_⟩
    · have hdiff_k (k : K) : Differentiable ℂ fun z' ↦ rmLevelThetaCoord P e n r τ (ν k) (rmIntAction (a k).1 z' + rmIntAction (a k).2 w) :=
        (rmLevelThetaCoord_differentiable P he hn hr τ (ν k)).comp ((rmIntAction (a k).1).differentiable.add_const _)
      classical
      have hdiff : ∀ s : Finset K, Differentiable ℂ fun z' ↦ ∏ k ∈ s, rmLevelThetaCoord P e n r τ (ν k) (rmIntAction (a k).1 z' + rmIntAction (a k).2 w) :=
        fun s ↦ Finset.induction_on s (by simp [differentiable_const]) fun k s hk ih ↦ by simp_rw [Finset.prod_insert hk]; exact (hdiff_k k).mul ih
      exact hdiff Finset.univ
    · have hshift : (r • B).thetaShift l (rmLevelThetaProduct P e n r τ a ν w) = ((χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t)) • rmLevelThetaProduct P e n r τ a ν w := by
        ext z'; rw [thetaShift_rmLevelThetaProduct_eq_prod P e n r τ ha.1 ha.2 ν l w z']
        have hfk (k : K) : B.thetaShift (rmIntAction (a k).1 l) (rmLevelThetaCoord P e n r τ (ν k)) =
            (χ (rmIntAction (a k).1 l) * B.riemannPhase (rmIntAction (a k).1 l) (rmLevelLift P e N τ (ν k))) • rmLevelThetaCoord P e n r τ (ν k) := by
          have hrl : rmIntAction (a k).1 l ∈ Lr := mem_rmRTorsionLattice_of_nsmul_mem P he hn hr τ
            (by rw [← Nat.cast_smul_eq_nsmul ℂ r, ← map_smul, Nat.cast_smul_eq_nsmul ℂ r]; exact rmIntAction_mem_rmLattice P τ (a k).1 hl.2)
          have hLag_shift : B.thetaShift (rmIntAction (a k).1 l) (rmLagTheta0 P e n r τ) = χ (rmIntAction (a k).1 l) • rmLagTheta0 P e n r τ := by
            ext u; have hu := hLag_mem.2 _ hrl u
            rw [thetaShift_apply_apply, hu, Pi.smul_apply, smul_eq_mul, Complex.exp_neg, mul_comm (χ _), mul_assoc, ← mul_assoc (Complex.exp _)⁻¹, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
          rw [rmLevelThetaCoord, map_smul, hAH_Lr.thetaShift_comm, hLag_shift, map_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
        dsimp only [B, N, χ] at hfk ⊢; simp_rw [hfk, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, rmMultiplier_rmIntAction_prod e (r * r * n) τ ha.1 l]
        obtain ⟨m, hm⟩ := hphase_sum htν hl.1
        have hph : ∏ k : K, (rmAutomorphyForm e (r * r * n) τ).riemannPhase (rmIntAction (a k).1 l) (rmLevelLift P e (r * r * n) τ (ν k)) =
            (rmAutomorphyForm e (r * r * n) τ).riemannPhase l (rmLevelLift P e (r * r * n) τ t) := by
          simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_sum]
          rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, ← Finset.mul_sum, ← mul_sub, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
            ← hm, Complex.ofReal_intCast, mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I]
        rw [hph]; simp [rmLevelThetaProduct]
      have hz := congrFun hshift z'; rw [thetaShift_apply_apply, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at hz
      simpa [mul_left_comm, mul_assoc] using hz
  have hshift_prod {a : K → 𝓞 F × 𝓞 F} (ha : IsRMRiemannTuple r a) {ν : K → RMLevelIndex P e N}
      (htν : ∑ k : K, rmLevelIndexSmul P e N (a k).1 (ν k) = t) {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e N τ)
      {s' : RMLevelIndex P e N} (hsub : u - rmLevelLift P e N τ s' ∈ rmLattice P τ) (z' : RMComplexSpace F) :
      (r • B).thetaShift u (rmLevelThetaProduct P e n r τ a ν w) z' = (rmRescaledMult P e n r τ u ^ r * Complex.exp (-2 * Real.pi * Complex.I *
        ((M / 2 : ℕ) : ℂ) * (B.riemannForm u (rmLevelLift P e N τ t) : ℂ))) * rmLevelThetaProduct P e n r τ a (fun k ↦ ν k + rmLevelIndexSmul P e N (a k).1 s') w z' := by
    rw [thetaShift_rmLevelThetaProduct_eq_prod P e n r τ ha.1 ha.2 ν u w z']
    have hk (k : K) : B.thetaShift (rmIntAction (a k).1 u) (rmLevelThetaCoord P e n r τ (ν k)) =
        (rmRescaledMult P e n r τ (rmIntAction (a k).1 u) * Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
          (B.riemannForm (rmIntAction (a k).1 u) (rmLevelLift P e N τ (ν k)) : ℂ))) • rmLevelThetaCoord P e n r τ (ν k + rmLevelIndexSmul P e N (a k).1 s') := by
      have huk_sub : rmIntAction (a k).1 u - rmLevelLift P e N τ (rmLevelIndexSmul P e N (a k).1 s') ∈ rmLattice P τ := by
        rw [show rmIntAction (a k).1 u - rmLevelLift P e N τ (rmLevelIndexSmul P e N (a k).1 s') = rmIntAction (a k).1 (u - rmLevelLift P e N τ s') +
          (rmIntAction (a k).1 (rmLevelLift P e N τ s') - rmLevelLift P e N τ (rmLevelIndexSmul P e N (a k).1 s')) by rw [map_sub]; abel]
        have hlin := rmLevelLift_linComb_sub_mem' P e N τ (K := Fin 1) (fun _ ↦ (a k).1) (fun _ ↦ s'); simp only [Fin.sum_univ_one] at hlin
        exact add_mem (rmIntAction_mem_rmLattice P τ (a k).1 hsub) hlin
      simpa only [add_comm] using rmLevelThetaCoord_thetaShift_of_sub_mem P he hn hr τ huk_sub
    dsimp only [B, N] at hk ⊢; simp_rw [hk, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    have hrm : ∏ k : K, rmRescaledMult P e n r τ (rmIntAction (a k).1 u) = rmRescaledMult P e n r τ u ^ r := by
      simp only [rmRescaledMult, Finset.prod_pow, rmMultiplier_rmIntAction_prod e (r * r * n) τ ha.1 u]; ring
    obtain ⟨m, hm⟩ := hphase_sum htν hu
    have hexp : ∏ k : K, Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmIntAction (a k).1 u) (rmLevelLift P e (r * r * n) τ (ν k)) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * ((rmAutomorphyForm e (r * r * n) τ).riemannForm u (rmLevelLift P e (r * r * n) τ t) : ℂ)) := by
      simp only [← Complex.exp_sum, ← Finset.mul_sum]; rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, ← mul_sub, ← Complex.ofReal_sum,
        ← Complex.ofReal_sub, ← hm, Complex.ofReal_intCast, show (-2 : ℂ) * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (m : ℂ) =
          (-(((M / 2 : ℕ) : ℤ) * m) : ℤ) * (2 * Real.pi * Complex.I) by simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [hrm, hexp]; simp [rmLevelThetaProduct]
  let pt (s : RMLevelIndex P e N) : (r • B).dualLattice (L := Lr) := ⟨rmLevelLift P e N τ s, hdual.ge (rmLevelLift_mem_rmDualLattice P he hN0 τ s)⟩
  have h_perm (u : (r • B).dualLattice (L := Lr)) : ∃ e' : RMLevelIndex P e N ≃ RMLevelIndex P e N, ∀ s, ↑(u + pt s - pt (e' s)) ∈ Lr := by
    obtain ⟨x, hx0, hx1, hxu⟩ := exists_periodMap_of_mem_rmDualLattice P he hn hr τ (hdual.le u.2)
    let su : RMLevelIndex P e N := (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩); refine ⟨Equiv.addLeft su, fun s ↦ hL_le ?_⟩
    rw [show ((u + pt s - pt (Equiv.addLeft su s) : (r • B).dualLattice (L := Lr)) : RMComplexSpace F) =
        (u.1 - rmLevelLift P e N τ su) + (rmLevelLift P e N τ su + rmLevelLift P e N τ s - rmLevelLift P e N τ (su + s)) by dsimp [pt]; abel]
    exact add_mem (hxu ▸ rmPeriodMap_sub_rmLevelLift_mem' P e N τ hx0 hx1) (rmLevelLift_add_sub_mem' P e N τ su s)
  have h_appell := hdatum.sum_shift_mul_shift (hp := hpos) (RMLevelIndex P e N) pt h_perm ⟨_, hmem hq hsum.symm⟩ ⟨_, hmem hp rfl⟩ 0 z
  have hsqrt : (Lr.toAddSubgroup.relIndex ((r • B).dualLattice (L := Lr)).toAddSubgroup).sqrt = (r * n) ^ Module.finrank ℚ F * polDegree P e := by
    rw [show Lr.toAddSubgroup.relIndex ((r • B).dualLattice (L := Lr)).toAddSubgroup = ((r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2
      from hdual ▸ relIndex_rmRTorsionLattice_rmDualLattice P he hn hr τ, Nat.sqrt_eq']
  rw [hsqrt] at h_appell
  refine h_appell.symm.trans (congrArg (((((r * n) ^ Module.finrank ℚ F * polDegree P e : ℕ) : ℂ)) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_))
  have hneg_sub : -(pt s : RMComplexSpace F) - rmLevelLift P e N τ (-s) ∈ rmLattice P τ := by simpa [pt, sub_eq_add_neg, add_comm] using neg_mem (rmLevelLift_neg_add_mem P e N τ s)
  have hp_sh := hshift_prod hp rfl (neg_mem (hdual.le (pt s).2)) hneg_sub 0; have hq_sh := hshift_prod hq hsum.symm (hdual.le (pt s).2) (by rw [sub_self]; exact zero_mem _) z
  have hneg_mult : rmRescaledMult P e n r τ (-pt s) = rmRescaledMult P e n r τ (pt s) := by
    simp only [rmRescaledMult, rmMultiplier, rmCoordX, rmCoordY, Pi.neg_apply, Complex.neg_im, Complex.neg_re]; congr 3; exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hmult_sq : rmRescaledMult P e n r τ (pt s) ^ r * rmRescaledMult P e n r τ (pt s) ^ r = 1 := by rw [← mul_pow, ← sq, rmRescaledMult_sq_eq_one P he hn hr τ (hdual.le (pt s).2), one_pow]
  have hexp_cancel : Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (-pt s) (rmLevelLift P e N τ t) : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (pt s) (rmLevelLift P e N τ t) : ℂ)) = 1 := by rw [← Complex.exp_add]; simp [map_neg]
  have hrearr (a b c d e : ℂ) : a * b * c * (a * d * e) = (a * a) * (b * d) * (c * e) := by ring
  change (r • B).thetaShift (-(pt s : RMComplexSpace F)) (rmLevelThetaProduct P e n r τ p μ w) 0 * (r • B).thetaShift (pt s : RMComplexSpace F) (rmLevelThetaProduct P e n r τ q μ' w) z = _
  rw [hp_sh, hq_sh, hneg_mult]; simp_rw [rmLevelIndexSmul_neg, ← sub_eq_add_neg]; rw [hrearr, hmult_sq, hexp_cancel, one_mul, one_mul]

end Lib.HilbertModularForms.Geometry.Engine
