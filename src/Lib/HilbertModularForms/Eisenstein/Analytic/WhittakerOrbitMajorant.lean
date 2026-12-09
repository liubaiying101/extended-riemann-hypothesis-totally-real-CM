module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
public import Mathlib.RingTheory.DedekindDomain.Different
import Lib.HilbertModularForms.Eisenstein.Analytic.InnerLatticeSum
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Orbit-balanced summable majorant `exists_balanced_orbit_majorant`

Constructs balanced unit representatives `ε_q` on `U`-orbits and proves summable polynomial-times-
exponential domination for `(u, t)` pairs over `(L₁, L₂^∨)`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exp_prod_majorant {E_u E_t α y_lb c_bal C_bal a₀ b₀ Ku Kt : ℝ}
    (hα : 0 < α) (hy_lb : 0 < y_lb) (hc_bal : 0 < c_bal) (hC_bal : c_bal ≤ C_bal)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hKu : 0 < Ku) (_hKt : 0 < Kt)
    {u' t' : F} {Nu : ℝ} (hNu_ge : a₀ ≤ Nu)
    (hNt_ge : b₀ ≤ ∑ w : InfinitePlace F, |realEmb w t'|)
    (hbal_lb : ∀ w : InfinitePlace F, c_bal * Nu ≤ |realEmb w u'|)
    (hbal_ub : ∀ w : InfinitePlace F, |realEmb w u'| ≤ C_bal * Nu)
    (hKule : ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ E_u * Real.exp (-(α * c_bal * y_lb * (b₀ / 2) / ((Fintype.card (InfinitePlace F) : ℝ) * C_bal)) * x) ≤
        Ku * (1 + x) ^ (-(2 : ℝ)))
    (hKtle : ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ E_t * Real.exp (-(α * c_bal * y_lb * (a₀ / 2)) * x) ≤
        Kt * (1 + x) ^ (-(2 : ℝ))) :
    (∏ w : InfinitePlace F, (1 + |realEmb w u'|) ^ E_u) *
      (∏ w : InfinitePlace F, (1 + |realEmb w t'|) ^ E_t) *
      Real.exp (-α * ∑ w : InfinitePlace F, |realEmb w u'| * y_lb * |realEmb w t'|) ≤
    (Ku ^ Fintype.card (InfinitePlace F) * Kt ^ Fintype.card (InfinitePlace F)) *
      ((∏ w : InfinitePlace F, (1 + |realEmb w u'|) ^ (-(2 : ℝ))) *
       (∏ w : InfinitePlace F, (1 + |realEmb w t'|) ^ (-(2 : ℝ)))) := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr Fintype.card_pos
  let δ_u : ℝ := α * c_bal * y_lb * (b₀ / 2) / ((g : ℝ) * C_bal)
  let δ_t : ℝ := α * c_bal * y_lb * (a₀ / 2)
  have hNu_sum : ∑ w : InfinitePlace F, |realEmb w u'| ≤ (g : ℝ) * C_bal * Nu :=
    (Finset.sum_le_sum fun w _ ↦ hbal_ub w).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
  have hCpos : 0 < (g : ℝ) * C_bal := mul_pos hgpos (hc_bal.trans_le hC_bal)
  have hdiv : (∑ w : InfinitePlace F, |realEmb w u'|) / ((g : ℝ) * C_bal) ≤ Nu :=
    (div_le_iff₀ hCpos).mpr (by linarith)
  have hsum1 : c_bal * Nu * ∑ w : InfinitePlace F, |realEmb w t'| ≤
      ∑ w : InfinitePlace F, |realEmb w u'| * |realEmb w t'| := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hbal_lb w) (abs_nonneg _)
  have hexp_le : δ_u * (∑ w : InfinitePlace F, |realEmb w u'|) + δ_t * (∑ w : InfinitePlace F, |realEmb w t'|) ≤
      α * ∑ w : InfinitePlace F, |realEmb w u'| * y_lb * |realEmb w t'| := by
    have hprod_ge : (a₀ / 2) * (∑ w : InfinitePlace F, |realEmb w t'|) + (b₀ / 2) * Nu ≤
        Nu * ∑ w : InfinitePlace F, |realEmb w t'| := by
      have h1 : (a₀ / 2) * (∑ w : InfinitePlace F, |realEmb w t'|) ≤ (Nu / 2) * (∑ w : InfinitePlace F, |realEmb w t'|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have h2 : (b₀ / 2) * Nu ≤ ((∑ w : InfinitePlace F, |realEmb w t'|) / 2) * Nu :=
        mul_le_mul_of_nonneg_right (by linarith) (ha₀.le.trans hNu_ge)
      linarith
    have hsum2 : y_lb * ∑ w : InfinitePlace F, |realEmb w u'| * |realEmb w t'| =
        ∑ w : InfinitePlace F, |realEmb w u'| * y_lb * |realEmb w t'| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc δ_u * (∑ w, |realEmb w u'|) + δ_t * (∑ w, |realEmb w t'|)
        = α * c_bal * y_lb * ((a₀ / 2) * (∑ w, |realEmb w t'|) + (b₀ / 2) * ((∑ w, |realEmb w u'|) / ((g : ℝ) * C_bal))) := by
          dsimp [δ_u, δ_t]; ring
      _ ≤ α * c_bal * y_lb * (Nu * ∑ w, |realEmb w t'|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (add_le_add_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) _).trans hprod_ge
      _ = α * (y_lb * (c_bal * Nu * ∑ w, |realEmb w t'|)) := by ring
      _ ≤ α * ∑ w, |realEmb w u'| * y_lb * |realEmb w t'| := by rw [← hsum2]; gcongr
  have hexp_split : Real.exp (-α * ∑ w : InfinitePlace F, |realEmb w u'| * y_lb * |realEmb w t'|) ≤
      (∏ w : InfinitePlace F, Real.exp (-δ_u * |realEmb w u'|)) *
      (∏ w : InfinitePlace F, Real.exp (-δ_t * |realEmb w t'|)) := by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
    simp_rw [← Finset.mul_sum]
    linarith
  have hu_prod : (∏ w : InfinitePlace F, (1 + |realEmb w u'|) ^ E_u) *
      (∏ w : InfinitePlace F, Real.exp (-δ_u * |realEmb w u'|)) ≤
      Ku ^ g * ∏ w : InfinitePlace F, (1 + |realEmb w u'|) ^ (-(2 : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ hKule _ (abs_nonneg _)).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ])
  have ht_prod : (∏ w : InfinitePlace F, (1 + |realEmb w t'|) ^ E_t) *
      (∏ w : InfinitePlace F, Real.exp (-δ_t * |realEmb w t'|)) ≤
      Kt ^ g * ∏ w : InfinitePlace F, (1 + |realEmb w t'|) ^ (-(2 : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ hKtle _ (abs_nonneg _)).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ])
  calc (∏ w, (1 + |realEmb w u'|) ^ E_u) * (∏ w, (1 + |realEmb w t'|) ^ E_t) *
          Real.exp (-α * ∑ w, |realEmb w u'| * y_lb * |realEmb w t'|)
      ≤ (∏ w, (1 + |realEmb w u'|) ^ E_u) * (∏ w, (1 + |realEmb w t'|) ^ E_t) *
          ((∏ w, Real.exp (-δ_u * |realEmb w u'|)) * (∏ w, Real.exp (-δ_t * |realEmb w t'|))) := by gcongr
    _ = ((∏ w, (1 + |realEmb w u'|) ^ E_u) * (∏ w, Real.exp (-δ_u * |realEmb w u'|))) *
          ((∏ w, (1 + |realEmb w t'|) ^ E_t) * (∏ w, Real.exp (-δ_t * |realEmb w t'|))) := by ring
    _ ≤ (Ku ^ g * ∏ w, (1 + |realEmb w u'|) ^ (-(2 : ℝ))) *
          (Kt ^ g * ∏ w, (1 + |realEmb w t'|) ^ (-(2 : ℝ))) := mul_le_mul hu_prod ht_prod (by positivity) (by positivity)
    _ = (Ku ^ g * Kt ^ g) * ((∏ w, (1 + |realEmb w u'|) ^ (-(2 : ℝ))) *
          (∏ w, (1 + |realEmb w t'|) ^ (-(2 : ℝ)))) := by ring

omit [NumberField.IsTotallyReal F] in
private lemma summable_orbit_pair_majorant (U : Subgroup (𝓞 F)ˣ)
    (I₁ L₂ L₂dual : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL₂dual : (L₂dual : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (S_Q : Set (@Quotient F (@MulAction.orbitRel U F _ (diagUnitActionF U))))
    (ε_q : @Quotient F (@MulAction.orbitRel U F _ (diagUnitActionF U)) → U)
    (hu_mem : ∀ q ∈ S_Q, (((ε_q q).1 : 𝓞 F) : F) * Quotient.out q ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F))
    (φ : F → ℝ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ₁ : Summable fun x : (I₁ : FractionalIdeal (𝓞 F)⁰ F) ↦ φ x.1)
    (hφ₂ : Summable fun x : (L₂dual : FractionalIdeal (𝓞 F)⁰ F) ↦ φ x.1) (C : ℝ) :
    open Classical in
    Summable fun p : @Quotient F (@MulAction.orbitRel U F _ (diagUnitActionF U)) ×
        {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)} ↦
      if p.1 ∈ S_Q then
        C * (φ ((((ε_q p.1).1 : 𝓞 F) : F) * Quotient.out p.1) *
             φ (((((ε_q p.1)⁻¹).1 : 𝓞 F) : F) * p.2.1))
      else 0 := by
  let _ : MulAction U F := diagUnitActionF U
  classical
  let Q := @Quotient F (@MulAction.orbitRel U F _ (diagUnitActionF U))
  let D := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)}
  let act : U → D → D := fun ε t ↦ ⟨((ε.1 : 𝓞 F) : F) * t.1, by
    simpa [Algebra.smul_def] using (FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (ε.1 : 𝓞 F) t.2⟩
  let eQT : Q × D ≃ Q × D :=
    { toFun := fun p ↦ (p.1, act (ε_q p.1)⁻¹ p.2), invFun := fun p ↦ (p.1, act (ε_q p.1) p.2)
      left_inv := fun ⟨q, t⟩ ↦ Prod.ext rfl (Subtype.ext <| by
        simp only [act, ← mul_assoc, ← map_mul]
        rw [show (((ε_q q).1 : 𝓞 F) * (((ε_q q)⁻¹).1 : 𝓞 F)) = 1 by rw [← Units.val_mul]; simp, map_one, one_mul])
      right_inv := fun ⟨q, t⟩ ↦ Prod.ext rfl (Subtype.ext <| by
        simp only [act, ← mul_assoc, ← map_mul]
        rw [show ((((ε_q q)⁻¹).1 : 𝓞 F) * ((ε_q q).1 : 𝓞 F)) = 1 by rw [← Units.val_mul]; simp, map_one, one_mul]) }
  let u_q : Q → F := fun q ↦ (((ε_q q).1 : 𝓞 F) : F) * Quotient.out q
  have hu_quot : ∀ q : Q, @Quotient.mk F (@MulAction.orbitRel U F _ (diagUnitActionF U)) (u_q q) = q := fun q ↦
    (Quotient.sound (s := @MulAction.orbitRel U F _ (diagUnitActionF U)) ⟨ε_q q, rfl⟩).trans (Quotient.out_eq q)
  let f : Q → ℝ := S_Q.indicator fun q ↦ φ (u_q q)
  let gD : D → ℝ := fun t ↦ φ t.1
  let ιQ : S_Q → (I₁ : FractionalIdeal (𝓞 F)⁰ F) := fun q ↦ ⟨u_q q.1, hu_mem q.1 q.2⟩
  have hinjQ : Function.Injective ιQ := fun q₁ q₂ h ↦ Subtype.ext <|
    (hu_quot q₁.1).symm.trans ((congrArg (@Quotient.mk F (@MulAction.orbitRel U F _ (diagUnitActionF U))) (congrArg Subtype.val h)).trans (hu_quot q₂.1))
  have hf : Summable f := summable_subtype_iff_indicator.mp (hφ₁.comp_injective hinjQ)
  have hgD : Summable gD := by
    let eD : D ≃ (L₂dual : FractionalIdeal (𝓞 F)⁰ F) := Equiv.subtypeEquivRight fun x ↦ by rw [hL₂dual]; rfl
    exact hφ₂.comp_injective eD.injective
  have hM : Summable fun p : Q × D ↦ C * (f (eQT p).1 * gD (eQT p).2) :=
    (eQT.summable_iff.mpr (hf.mul_of_nonneg hgD
      (fun q ↦ Set.indicator_nonneg (fun _ _ ↦ hφ_nn _) q) (fun _ ↦ hφ_nn _))).mul_left C
  exact hM.congr fun p ↦ by
    by_cases hp : p.1 ∈ S_Q
    · simp [hp, f, gD, eQT, act, u_q]
    · simp [hp, f, eQT]

theorem exists_balanced_orbit_majorant (U : Subgroup (𝓞 F)ˣ) (hU : U.FiniteIndex)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ : F)
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    {α y_lb E_u E_t : ℝ} (hα : 0 < α) (hy_lb : 0 < y_lb) (hEu : 0 ≤ E_u) (hEt : 0 ≤ E_t) :
    letI : MulAction U F := diagUnitActionF U
    open Classical in
    ∃ (I₁ L₂dual : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ε_q : Quotient (MulAction.orbitRel U F) → U)
      (M : Quotient (MulAction.orbitRel U F) ×
        {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)} → ℝ)
      (c_u : ℝ), 0 < c_u ∧ Summable M ∧
      ∀ (q : Quotient (MulAction.orbitRel U F))
        (t : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)}),
        Quotient.out q ≠ 0 → Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) → t.1 ≠ 0 →
        let u' : F := ((ε_q q).1 : 𝓞 F) * Quotient.out q
        let t' : F := (((ε_q q)⁻¹).1 : 𝓞 F) * t.1
        u' ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ u' ≠ 0 ∧ t' ∈ (L₂dual : FractionalIdeal (𝓞 F)⁰ F) ∧ t' ≠ 0 ∧
        (∀ w : InfinitePlace F, c_u ≤ |realEmb w u'|) ∧
        (∏ w : InfinitePlace F, (1 + |realEmb w u'|) ^ E_u) *
          (∏ w : InfinitePlace F, (1 + |realEmb w t'|) ^ E_t) *
          Real.exp (-α * ∑ w : InfinitePlace F, |realEmb w u'| * y_lb * |realEmb w t'|) ≤ M (q, t) := by
  let _ : MulAction U F := diagUnitActionF U
  classical
  obtain ⟨I₁, hI₁⟩ := exists_unit_ideal_containing_coset L₁ u₀
  let L₂dual : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)) (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero L₂))
  obtain ⟨c_bal, C_bal, hc_bal, hC_bal, hbal⟩ := exists_subgroup_unit_balance (F := F) hU
  have hex : ∀ q : Quotient (MulAction.orbitRel U F), ∃ ε : U, Quotient.out q ≠ 0 →
      ∀ w, c_bal * |(Algebra.norm ℚ (((ε.1 : 𝓞 F) : F) * Quotient.out q) : ℝ)| ^
          (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤ |realEmb w (((ε.1 : 𝓞 F) : F) * Quotient.out q)| ∧
        |realEmb w (((ε.1 : 𝓞 F) : F) * Quotient.out q)| ≤
          C_bal * |(Algebra.norm ℚ (((ε.1 : 𝓞 F) : F) * Quotient.out q) : ℝ)| ^
            (1 / (Fintype.card (InfinitePlace F) : ℝ)) := fun q ↦ by
    by_cases hq0 : Quotient.out q = 0
    · exact ⟨1, fun h ↦ absurd hq0 h⟩
    · obtain ⟨ε, hεU, hεb⟩ := hbal (Quotient.out q) hq0
      have hNe : |(Algebra.norm ℚ (((ε : 𝓞 F) : F) * Quotient.out q) : ℝ)| = |(Algebra.norm ℚ (Quotient.out q) : ℝ)| := by
        rw [← prod_abs_realEmb]; simp_rw [map_mul, abs_mul, Finset.prod_mul_distrib, prod_abs_unit, one_mul, prod_abs_realEmb]
      exact ⟨⟨ε, hεU⟩, fun _ w ↦ by rw [hNe]; exact hεb w⟩
  choose ε_q hε_q using hex
  have hu_mem : ∀ q : Quotient (MulAction.orbitRel U F), Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) →
      (((ε_q q).1 : 𝓞 F) : F) * Quotient.out q ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) := fun q hq ↦ by
    apply hI₁
    rw [show (((ε_q q).1 : 𝓞 F) : F) * Quotient.out q - u₀ =
        (((ε_q q).1 : 𝓞 F) : F) * (Quotient.out q - u₀) + ((((ε_q q).1 : 𝓞 F) : F) - 1) * u₀ by ring]
    exact ((L₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
      (by simpa [Algebra.smul_def] using ((L₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem ((ε_q q).1 : 𝓞 F) hq)
      (hU1 (ε_q q).1 (ε_q q).2)
  let g : ℕ := Fintype.card (InfinitePlace F); have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr Fintype.card_pos
  have hI1pos : (0 : ℝ) < (FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I₁))))
  have hL2pos : (0 : ℝ) < (FractionalIdeal.absNorm (L₂dual : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero L₂dual))))
  let a₀ : ℝ := ((FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / (g : ℝ))
  let b₀ : ℝ := (g : ℝ) * ((FractionalIdeal.absNorm (L₂dual : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (1 / (g : ℝ))
  have ha₀ : 0 < a₀ := Real.rpow_pos_of_pos hI1pos _
  have hb₀ : 0 < b₀ := mul_pos hgpos (Real.rpow_pos_of_pos hL2pos _)
  let δ_u : ℝ := α * c_bal * y_lb * (b₀ / 2) / ((g : ℝ) * C_bal); let δ_t : ℝ := α * c_bal * y_lb * (a₀ / 2)
  have hδu : 0 < δ_u := by have := hc_bal.trans_le hC_bal; positivity
  have hδt : 0 < δ_t := by positivity
  obtain ⟨Ku, hKu, hKule⟩ := one_add_rpow_mul_exp_le δ_u E_u hδu hEu
  obtain ⟨Kt, hKt, hKtle⟩ := one_add_rpow_mul_exp_le δ_t E_t hδt hEt
  let S_Q : Set (Quotient (MulAction.orbitRel U F)) :=
    {q | Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)}
  let φ : F → ℝ := fun x ↦ ∏ w : InfinitePlace F, (1 + |realEmb w x|) ^ (-(2 : ℝ))
  have hM := summable_orbit_pair_majorant U I₁ L₂ L₂dual rfl S_Q ε_q (fun q hq ↦ hu_mem q hq.2) φ
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (summable_prod_inv_one_add_abs_rpow I₁ (by norm_num : (1 : ℝ) < 2))
    (summable_prod_inv_one_add_abs_rpow L₂dual (by norm_num : (1 : ℝ) < 2)) (Ku ^ g * Kt ^ g)
  refine ⟨I₁, L₂dual, ε_q, _, c_bal * a₀, mul_pos hc_bal ha₀, hM, fun q t hq0 hqL ht0 ↦ ?_⟩
  let u' : F := ((ε_q q).1 : 𝓞 F) * Quotient.out q; let t' : F := (((ε_q q)⁻¹).1 : 𝓞 F) * t.1
  have hu'_mem : u' ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) := hu_mem q hqL
  have hu'0 : u' ≠ 0 := mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr (ε_q q).1.ne_zero) hq0
  have ht'_mem : t' ∈ (L₂dual : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [t', L₂dual, Algebra.smul_def] using
      (FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (((ε_q q)⁻¹).1 : 𝓞 F) t.2
  have ht'0 : t' ≠ 0 := mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr ((ε_q q)⁻¹ : U).1.ne_zero) ht0
  have hbal_q := hε_q q hq0
  let Nu : ℝ := |(Algebra.norm ℚ u' : ℝ)| ^ (1 / (g : ℝ))
  have hNu_ge : a₀ ≤ Nu := Real.rpow_le_rpow hI1pos.le (absNorm_le_norm_of_mem_ideal hu'_mem hu'0) (by positivity)
  have hNt_ge : b₀ ≤ ∑ w : InfinitePlace F, |realEmb w t'| := by
    have h1 := am_gm_infinitePlace (fun w ↦ |realEmb w t'|) (fun _ ↦ abs_nonneg _); rw [prod_abs_realEmb] at h1
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL2pos.le (absNorm_le_norm_of_mem_ideal ht'_mem ht'0) (by positivity)) hgpos.le).trans h1
  refine ⟨hu'_mem, hu'0, ht'_mem, ht'0, fun w ↦ (mul_le_mul_of_nonneg_left hNu_ge hc_bal.le).trans (hbal_q w).1, ?_⟩
  have hmem : q ∈ S_Q := ⟨hq0, hqL⟩
  simp only [hmem, ↓reduceIte]
  exact exp_prod_majorant hα hy_lb hc_bal hC_bal ha₀ hb₀ hKu hKt hNu_ge hNt_ge
    (fun w ↦ (hbal_q w).1) (fun w ↦ (hbal_q w).2) hKule hKtle

end Lib.HilbertModularForms
