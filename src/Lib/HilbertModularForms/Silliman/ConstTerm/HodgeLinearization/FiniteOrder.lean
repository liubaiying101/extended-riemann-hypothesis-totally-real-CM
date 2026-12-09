module

public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite Order of Lattice-Preserving Unitary Endomorphisms

1. `exists_pos_mul_norm_sq_le_riemannForm`: for a positive Riemann form `B` on a finite-dimensional
   complex normed space `V`, there exists `c > 0` with `c * ‖v‖ ^ 2 ≤ B.riemannForm v (I • v)`.
2. `finite_lattice_riemannForm_le`: for any discrete `ℤ`-submodule `Λ ⊆ V`, every sublevel set
   `{v : Λ | B.riemannForm v (I • v) ≤ R}` is finite.
3. `exists_pow_eq_one_of_preserves_posRiemann`: any `Φ : V →L[ℂ] V` preserving a full-rank lattice
   `Λ` and `v ↦ B.riemannForm v (I • v)` has finite order (`∃ d > 0, Φ ^ d = 1`).
-/

@[expose] public section

noncomputable section

open Complex Submodule
open New

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section FiniteOrder

variable {V : Type*} [FinComplexSpace V]

private lemma continuous_riemannForm_self_I (B : RealComplexForm V) :
    Continuous fun v : V ↦ B.riemannForm v (Complex.I • v) := by
  have h1 : Continuous fun v : V ↦ B v (Complex.I • v) :=
    B.continuous.clm_apply (continuous_const_smul Complex.I)
  have h2 : Continuous fun v : V ↦ B (Complex.I • v) v :=
    (B.continuous.comp (continuous_const_smul Complex.I)).clm_apply continuous_id
  simp_rw [riemannForm_def]
  exact (Complex.continuous_im.comp (h1.sub h2)).div_const (2 * Real.pi)

private lemma riemannForm_self_I_smul (B : RealComplexForm V) (t : ℝ) (v : V) :
    B.riemannForm (t • v) (Complex.I • (t • v)) = t ^ 2 * B.riemannForm v (Complex.I • v) := by
  have hcomm : Complex.I • (t • v) = t • (Complex.I • v) := smul_comm Complex.I t v
  rw [hcomm, map_smul, LinearMap.map_smul B.riemannForm t v, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma riemannForm_self_I_nonneg (B : RealComplexForm V) [IsPosRiemann B] (v : V) :
    0 ≤ B.riemannForm v (Complex.I • v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (IsPosRiemann.riemannForm_pos v hv).le

/-- Coercivity of a positive Riemann form: there exists `c > 0` with
`c * ‖v‖ ^ 2 ≤ B.riemannForm v (I • v)` for all `v : V`. -/
theorem exists_pos_mul_norm_sq_le_riemannForm (B : RealComplexForm V) [IsPosRiemann B] :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖v‖ ^ 2 ≤ B.riemannForm v (Complex.I • v) := by
  by_cases hV : ∀ v : V, v = 0
  · exact ⟨1, one_pos, fun v ↦ by simp [hV v]⟩
  · push Not at hV
    obtain ⟨v₁, hv₁⟩ := hV
    let S : Set V := Metric.sphere 0 1
    have hS_ne : S.Nonempty :=
      ⟨‖v₁‖⁻¹ • v₁, by
        simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁)]⟩
    have : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    have hS_cpt : IsCompact S := isCompact_sphere 0 1
    obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
      hS_cpt.exists_isMinOn hS_ne (continuous_riemannForm_self_I B).continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      simp [S, h0] at hv₀S
    refine ⟨B.riemannForm v₀ (Complex.I • v₀), IsPosRiemann.riemannForm_pos v₀ hv₀_ne, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hwS : ‖v‖⁻¹ • v ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hle : B.riemannForm v₀ (Complex.I • v₀) ≤
          B.riemannForm (‖v‖⁻¹ • v) (Complex.I • (‖v‖⁻¹ • v)) := hv₀_min hwS
      rw [riemannForm_self_I_smul, inv_pow] at hle
      have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      calc B.riemannForm v₀ (Complex.I • v₀) * ‖v‖ ^ 2
          ≤ ((‖v‖ ^ 2)⁻¹ * B.riemannForm v (Complex.I • v)) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle hsq_pos.le
        _ = B.riemannForm v (Complex.I • v) := by
            rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]

/-- Every sublevel set `{v : Λ | B.riemannForm v (I • v) ≤ R}` of a positive Riemann form on a
discrete `ℤ`-submodule `Λ ⊆ V` is finite. -/
theorem finite_lattice_riemannForm_le (Λ : Submodule ℤ V) [DiscreteTopology Λ]
    (B : RealComplexForm V) [IsPosRiemann B] (R : ℝ) :
    ({v : Λ | B.riemannForm v.1 (Complex.I • v.1) ≤ R}).Finite := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_sq_le_riemannForm B
  let M : ℝ := Real.sqrt (max R 0 / c)
  have : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have h_closed : IsClosed (Λ : Set V) := Λ.toAddSubgroup.isClosed_of_discreteTopology
  have h_cpt : IsCompact ((Λ : Set V) ∩ Metric.closedBall 0 M) :=
    (isCompact_closedBall (0 : V) M).inter_left h_closed
  have h_disc : IsDiscrete ((Λ : Set V) ∩ Metric.closedBall 0 M) :=
    IsDiscrete.mono ⟨inferInstance⟩ Set.inter_subset_left
  have h_fin : ((Λ : Set V) ∩ Metric.closedBall 0 M).Finite := h_cpt.finite h_disc
  refine (h_fin.preimage Subtype.val_injective.injOn).subset fun v hv ↦ ?_
  refine ⟨v.2, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖v.1‖ ^ 2 ≤ max R 0 / c := by
    rw [le_div_iff₀ hc]
    calc ‖v.1‖ ^ 2 * c = c * ‖v.1‖ ^ 2 := mul_comm _ _
      _ ≤ B.riemannForm v.1 (Complex.I • v.1) := hbound v.1
      _ ≤ R := hv
      _ ≤ max R 0 := le_max_left R 0
  calc ‖v.1‖ = Real.sqrt (‖v.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v.1)).symm
    _ ≤ Real.sqrt (max R 0 / c) := Real.sqrt_le_sqrt hsq

private lemma pow_apply_mem_lattice {Λ : Submodule ℤ V} {Φ : V →L[ℂ] V}
    (hΦ_lat : ∀ l ∈ Λ, Φ l ∈ Λ) : ∀ (m : ℕ) {v : V}, v ∈ Λ → (Φ ^ m) v ∈ Λ
  | 0, _, hv => hv
  | m + 1, v, hv => by
      rw [pow_succ']
      exact hΦ_lat _ (pow_apply_mem_lattice hΦ_lat m hv)

private lemma pow_apply_riemannForm_eq {B : RealComplexForm V} {Φ : V →L[ℂ] V}
    (hΦ_q : ∀ v : V, B.riemannForm (Φ v) (Complex.I • Φ v) = B.riemannForm v (Complex.I • v)) :
    ∀ (m : ℕ) (v : V),
      B.riemannForm ((Φ ^ m) v) (Complex.I • (Φ ^ m) v) = B.riemannForm v (Complex.I • v)
  | 0, _ => rfl
  | m + 1, v => by
      rw [pow_succ']
      change B.riemannForm (Φ ((Φ ^ m) v)) (Complex.I • Φ ((Φ ^ m) v)) = _
      rw [hΦ_q, pow_apply_riemannForm_eq hΦ_q m v]

private lemma pow_injective {Φ : V →L[ℂ] V} (hΦ_inj : Function.Injective Φ) :
    ∀ m : ℕ, Function.Injective (Φ ^ m)
  | 0 => Function.injective_id
  | m + 1 => by
      rw [pow_succ']
      exact hΦ_inj.comp (pow_injective hΦ_inj m)

/-- Any `ℂ`-linear endomorphism `Φ : V →L[ℂ] V` preserving a full-rank lattice `Λ` and the
quadratic form `v ↦ B.riemannForm v (I • v)` of a positive Riemann form `B` has finite order. -/
theorem exists_pow_eq_one_of_preserves_posRiemann (Λ : Submodule ℤ V) [IsFullRankLattice Λ]
    (B : RealComplexForm V) [IsPosRiemann B] {Φ : V →L[ℂ] V}
    (hΦ_lat : ∀ l ∈ Λ, Φ l ∈ Λ)
    (hΦ_q : ∀ v : V, B.riemannForm (Φ v) (Complex.I • Φ v) = B.riemannForm v (Complex.I • v)) :
    ∃ d : ℕ, 0 < d ∧ Φ ^ d = 1 := by
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hpos : 0 < B.riemannForm v (Complex.I • v) := IsPosRiemann.riemannForm_pos v hv0
    have hzero : B.riemannForm (Φ v) (Complex.I • Φ v) = 0 := by simp [hv]
    linarith [hΦ_q v]
  have : Module.Finite ℤ Λ := inferInstance
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := Λ)
  let R : ℝ := ∑ s ∈ S, B.riemannForm s.1 (Complex.I • s.1)
  let B_fin : Set Λ := {v : Λ | B.riemannForm v.1 (Complex.I • v.1) ≤ R}
  have : Finite B_fin := (finite_lattice_riemannForm_le Λ B R).to_subtype
  let f : ℕ → (S → B_fin) := fun m s ↦
    ⟨⟨(Φ ^ m) s.1.1, pow_apply_mem_lattice hΦ_lat m s.1.2⟩, by
      change B.riemannForm ((Φ ^ m) s.1.1) (Complex.I • (Φ ^ m) s.1.1) ≤ R
      rw [pow_apply_riemannForm_eq hΦ_q m s.1.1]
      exact Finset.single_le_sum (fun t _ ↦ riemannForm_self_I_nonneg B t.1) s.2⟩
  obtain ⟨m₁, m₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h_order : ∀ a b : ℕ, a < b → f a = f b → ∃ d : ℕ, 0 < d ∧ Φ ^ d = 1 := by
    intro a b hab hfab
    let d := b - a
    have hd : 0 < d := Nat.sub_pos_of_lt hab
    have hbd : a + d = b := Nat.add_sub_of_le hab.le
    have hgen : ∀ s ∈ S, (Φ ^ d) s.1 = s.1 := fun s hs ↦ by
      have h_at := congrArg (fun g : S → B_fin ↦ (g ⟨s, hs⟩).1.1) hfab
      change (Φ ^ a) s.1 = (Φ ^ b) s.1 at h_at
      rw [← hbd, pow_add] at h_at
      exact pow_injective hΦ_inj a h_at.symm
    have hlat : ∀ l ∈ Λ, (Φ ^ d) l = l := by
      let eqSub : Submodule ℤ Λ :=
        { carrier := {x : Λ | (Φ ^ d) x.1 = x.1}
          zero_mem' := map_zero _
          add_mem' := fun hx hy ↦ by
            change (Φ ^ d) ( _ + _ ) = _ + _
            rw [map_add, hx, hy]
          smul_mem' := fun c _ hx ↦ by
            change (Φ ^ d) (c • _) = c • _
            rw [map_zsmul, hx] }
      have htop : (⊤ : Submodule ℤ Λ) ≤ eqSub := by
        rw [← hS, Submodule.span_le]
        exact fun s hs ↦ hgen s hs
      intro l hl
      exact htop (Submodule.mem_top (x := (⟨l, hl⟩ : Λ)))
    refine ⟨d, hd, ?_⟩
    ext v
    have hspan : v ∈ Submodule.span ℝ (Λ : Set V) := by
      rw [IsZLattice.span_top (K := ℝ) (L := Λ)]; exact Submodule.mem_top
    refine Submodule.span_induction (fun l hl ↦ hlat l hl) (by simp)
      (fun x y _ _ hx hy ↦ by simp [map_add, hx, hy])
      (fun c x _ hx ↦ by
        change (Φ ^ d) ((c : ℝ) • x) = (c : ℝ) • x
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul, hx]
        rfl)
      hspan
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h_order m₁ m₂ hlt hfeq
  · exact h_order m₂ m₁ hgt hfeq.symm

end FiniteOrder

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
