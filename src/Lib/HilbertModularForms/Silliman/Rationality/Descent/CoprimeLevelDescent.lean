module

public import Lib.HilbertModularForms.Eisenstein.GroupRingW
import Lib.HilbertModularForms.Silliman.Rationality.Descent.CoprimeK1Split

/-!
# Integral Span Intersection and Coprime-Level Rationality Descent (`CoprimeLevelDescent`)

1. `intSpan_inf_of_intSpan`: if `V₁, V₂ ≤ QExpansion F ℂ` are each spanned over `ℂ` by their
   `ℤ`-integral points, then `V₁ ⊓ V₂` is also spanned over `ℂ` by its `ℤ`-integral points.
2. `integralLatticeFull_of_coprime_levels` & `cuspFormsOver_of_coprime_levels`: descends odd-weight
   rationality from coprime auxiliary levels `𝔫 * c₁.𝔠` and `𝔫 * c₂.𝔠` to `𝔫`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField
open Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section IntegralSpanIntersection

variable {F : Type} [Field F] [NumberField F]

/-- If `V₁, V₂ ≤ QExpansion F ℂ` are each spanned over `ℂ` by their `ℤ`-integral points,
then `V₁ ⊓ V₂` is also spanned over `ℂ` by its `ℤ`-integral points. -/
theorem intSpan_inf_of_intSpan (V₁ V₂ : Submodule ℂ (QExpansion F ℂ))
    (h₁ : V₁ ≤ Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) V₁.toAddSubgroup :
        Set (QExpansion F ℤ))))
    (h₂ : V₂ ≤ Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) V₂.toAddSubgroup :
        Set (QExpansion F ℤ)))) :
    V₁ ⊓ V₂ ≤ Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) (V₁ ⊓ V₂).toAddSubgroup :
        Set (QExpansion F ℤ))) := by
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  have hexp (V : Submodule ℂ (QExpansion F ℂ))
      (hV : V ≤ Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
        (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) V.toAddSubgroup :
          Set (QExpansion F ℤ))))
      {v : QExpansion F ℂ} (hv : v ∈ V) :
      ∃ (s : Finset _) (u : _ → QExpansion F ℚ),
        (∀ i ∈ s, ∃ (d : ℤ) (z : QExpansion F ℤ), d ≠ 0 ∧
          QExpansion.map (Int.castRingHom ℚ) z = d • u i ∧
          QExpansion.map (Int.castRingHom ℂ) z ∈ V) ∧
        v = ∑ i ∈ s, B i • QExpansion.map (algebraMap ℚ ℂ) (u i) := by
    have hv' := hV hv
    clear hv
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨z, hz, rfl⟩
      have h1_eq : (1 : ℂ) = ∑ i ∈ (B.repr 1).support, (B.repr 1 i : ℂ) * B i := by
        have hr := B.linearCombination_repr (1 : ℂ)
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def, eq_ratCast] using hr.symm
      refine ⟨(B.repr 1).support, fun i ↦ B.repr 1 i • QExpansion.map (Int.castRingHom ℚ) z,
        fun i _ ↦ ?_, ?_⟩
      · let q := B.repr 1 i
        refine ⟨(q.den : ℤ), q.num • z, Int.natCast_ne_zero.mpr q.pos.ne', ?_, ?_⟩
        · have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
            Int.cast_natCast, mul_comm (q.den : ℚ) q, hq]
        · rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]; exact V.smul_mem _ hz
      · have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
          RingHom.ext_int _ _
        have hterm (i) : B i • QExpansion.map (algebraMap ℚ ℂ)
            (B.repr 1 i • QExpansion.map (Int.castRingHom ℚ) z) =
            ((B.repr 1 i : ℂ) * B i) • QExpansion.map (Int.castRingHom ℂ) z := by
          rw [← QExpansion.mapSemilinear_apply (algebraMap ℚ ℂ),
            (QExpansion.mapSemilinear (algebraMap ℚ ℂ)).map_smulₛₗ,
            QExpansion.mapSemilinear_apply, ← QExpansion.map_comp, hcomp, smul_smul, eq_ratCast,
            mul_comm]
        simp_rw [hterm, ← Finset.sum_smul, ← h1_eq, one_smul]
    | zero => exact ⟨∅, fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s₁, u₁, hu₁, rfl⟩ := hx; obtain ⟨s₂, u₂, hu₂, rfl⟩ := hy
      refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then u₁ i else 0) + (if i ∈ s₂ then u₂ i else 0),
        fun i _ ↦ ?_, ?_⟩
      · have hpiece (s : Finset _) (u : _ → QExpansion F ℚ)
            (hu : ∀ j ∈ s, ∃ (d : ℤ) (z : QExpansion F ℤ), d ≠ 0 ∧
              QExpansion.map (Int.castRingHom ℚ) z = d • u j ∧ QExpansion.map (Int.castRingHom ℂ) z ∈ V) :
            ∃ (d : ℤ) (z : QExpansion F ℤ), d ≠ 0 ∧
              QExpansion.map (Int.castRingHom ℚ) z = d • (if i ∈ s then u i else 0) ∧
              QExpansion.map (Int.castRingHom ℂ) z ∈ V := by
          by_cases hi : i ∈ s
          · simpa [hi] using hu i hi
          · exact ⟨1, 0, one_ne_zero, by simp [hi], by simp⟩
        obtain ⟨d₁, z₁, hd₁, hz₁, hv₁⟩ := hpiece s₁ u₁ hu₁
        obtain ⟨d₂, z₂, hd₂, hz₂, hv₂⟩ := hpiece s₂ u₂ hu₂
        refine ⟨d₁ * d₂, d₂ • z₁ + d₁ • z₂, mul_ne_zero hd₁ hd₂, ?_, ?_⟩
        · rw [map_add, map_zsmul, map_zsmul, hz₁, hz₂, smul_add, smul_smul, smul_smul, mul_comm d₂ d₁]
        · rw [map_add, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ]
          exact V.add_mem (V.smul_mem _ hv₁) (V.smul_mem _ hv₂)
      · simp_rw [map_add, smul_add, Finset.sum_add_distrib]; congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ hi ↦ by simp [hi])]
          exact Finset.sum_congr rfl fun _ hi ↦ by simp [hi]
        · rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ hi ↦ by simp [hi])]
          exact Finset.sum_congr rfl fun _ hi ↦ by simp [hi]
    | smul c x _ hx =>
      obtain ⟨s, u, hu, rfl⟩ := hx
      have hterm (i) : c • (B i • QExpansion.map (algebraMap ℚ ℂ) (u i)) =
          ∑ j ∈ (B.repr (c * B i)).support, B j • QExpansion.map (algebraMap ℚ ℂ) (B.repr (c * B i) j • u i) := by
        have hr : c * B i = ∑ j ∈ (B.repr (c * B i)).support, (B.repr (c * B i) j : ℂ) * B j := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def, eq_ratCast] using
            (B.linearCombination_repr (c * B i)).symm
        conv_lhs => rw [smul_smul, hr, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext <;> (simp only [QExpansion.map, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, smul_eq_mul, eq_ratCast, Rat.cast_mul]; ring)
      let S' := s.biUnion fun i ↦ (B.repr (c * B i)).support
      refine ⟨S', fun j ↦ ∑ i ∈ s, B.repr (c * B i) j • u i, fun j _ ↦ ?_, ?_⟩
      · have hsum_z : ∀ t : Finset _, (∀ i ∈ t, ∃ (d : ℤ) (z : QExpansion F ℤ), d ≠ 0 ∧
            QExpansion.map (Int.castRingHom ℚ) z = d • u i ∧ QExpansion.map (Int.castRingHom ℂ) z ∈ V) →
            ∃ (d : ℤ) (z : QExpansion F ℤ), d ≠ 0 ∧
              QExpansion.map (Int.castRingHom ℚ) z = d • (∑ i ∈ t, B.repr (c * B i) j • u i) ∧
              QExpansion.map (Int.castRingHom ℂ) z ∈ V := by
          intro t ht
          induction t using Finset.induction with
          | empty => exact ⟨1, 0, one_ne_zero, by simp, by simp⟩
          | @insert a t ha iht =>
            obtain ⟨d₁, z₁, hd₁, hz₁, hv₁⟩ := ht a (Finset.mem_insert_self a t)
            obtain ⟨d₂, z₂, hd₂, hz₂, hv₂⟩ := iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
            let q := B.repr (c * B a) j
            have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
            refine ⟨(q.den : ℤ) * d₁ * d₂, (d₂ * q.num) • z₁ + ((q.den : ℤ) * d₁) • z₂,
              mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr q.pos.ne') hd₁) hd₂, ?_, ?_⟩
            · rw [Finset.sum_insert ha, map_add, map_zsmul, map_zsmul, hz₁, hz₂, smul_add]
              congr 1
              · rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
                  ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
                congr 1; dsimp only [q] at hq ⊢; push_cast; rw [← hq]; ring
              · rw [smul_smul, mul_comm ((q.den : ℤ) * d₁) d₂]
            · rw [map_add, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ,
                ← Int.cast_smul_eq_zsmul ℂ]
              exact V.add_mem (V.smul_mem _ hv₁) (V.smul_mem _ hv₂)
        exact hsum_z s hu
      · rw [Finset.smul_sum]
        calc ∑ i ∈ s, c • (B i • QExpansion.map (algebraMap ℚ ℂ) (u i))
            = ∑ i ∈ s, ∑ j ∈ (B.repr (c * B i)).support,
                B j • QExpansion.map (algebraMap ℚ ℂ) (B.repr (c * B i) j • u i) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = ∑ i ∈ s, ∑ j ∈ S',
                B j • QExpansion.map (algebraMap ℚ ℂ) (B.repr (c * B i) j • u i) :=
              Finset.sum_congr rfl fun i hi ↦
                Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i ↦ (B.repr (c * B i)).support) hi) fun j _ hj ↦ by
                  rw [Finsupp.notMem_support_iff.mp hj, zero_smul, map_zero, smul_zero]
          _ = ∑ j ∈ S', B j • QExpansion.map (algebraMap ℚ ℂ) (∑ i ∈ s, B.repr (c * B i) j • u i) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_sum, Finset.smul_sum]
  let L_both : Submodule ℂ (QExpansion F ℂ) :=
    Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) (V₁ ⊓ V₂).toAddSubgroup :
        Set (QExpansion F ℤ)))
  intro v ⟨hv₁, hv₂⟩
  obtain ⟨s₁, u₁, hu₁, hv_eq1⟩ := hexp V₁ h₁ hv₁
  obtain ⟨s₂, u₂, hu₂, hv_eq2⟩ := hexp V₂ h₂ hv₂
  let t := s₁ ∪ s₂
  let w₁ : _ → QExpansion F ℚ := fun i ↦ if i ∈ s₁ then u₁ i else 0
  let w₂ : _ → QExpansion F ℚ := fun i ↦ if i ∈ s₂ then u₂ i else 0
  have heq_sum : ∑ i ∈ t, B i • QExpansion.map (algebraMap ℚ ℂ) (w₁ i - w₂ i) = 0 := by
    have h1' : v = ∑ i ∈ t, B i • QExpansion.map (algebraMap ℚ ℂ) (w₁ i) := by
      rw [hv_eq1, ← Finset.sum_subset Finset.subset_union_left (fun _ _ hi ↦ by simp [w₁, hi])]
      exact Finset.sum_congr rfl fun _ hi ↦ by simp [w₁, hi]
    have h2' : v = ∑ i ∈ t, B i • QExpansion.map (algebraMap ℚ ℂ) (w₂ i) := by
      rw [hv_eq2, ← Finset.sum_subset Finset.subset_union_right (fun _ _ hi ↦ by simp [w₂, hi])]
      exact Finset.sum_congr rfl fun _ hi ↦ by simp [w₂, hi]
    simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib, ← h1', ← h2', sub_self]
  have hw_eq : ∀ i ∈ t, w₁ i = w₂ i := fun i hi ↦ by
    have hcoord : ∀ (f : QExpansion F ℚ → ℚ) (fC : QExpansion F ℂ →+ ℂ),
        (∀ b x, fC (b • QExpansion.map (algebraMap ℚ ℂ) x) = f x • b) →
        f (w₁ i - w₂ i) = 0 := fun f fC hf ↦ by
      have h0 := congrArg fC heq_sum
      rw [map_zero, map_sum] at h0
      have h0' : ∑ j ∈ t, f (w₁ j - w₂ j) • B j = 0 :=
        (Finset.sum_congr rfl fun j _ ↦ (hf (B j) (w₁ j - w₂ j)).symm).trans h0
      exact (linearIndependent_iff'.mp B.linearIndependent) t _ h0' i hi
    refine sub_eq_zero.mp (Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_))
    · exact hcoord (fun x ↦ x.1 𝔪) ⟨⟨fun x ↦ x.1 𝔪, rfl⟩, fun _ _ ↦ rfl⟩
        (fun b x ↦ by change b * algebraMap ℚ ℂ (x.1 𝔪) = _; rw [Algebra.smul_def, mul_comm])
    · exact hcoord (fun x ↦ x.2 cl) ⟨⟨fun x ↦ x.2 cl, rfl⟩, fun _ _ ↦ rfl⟩
        (fun b x ↦ by change b * algebraMap ℚ ℂ (x.2 cl) = _; rw [Algebra.smul_def, mul_comm])
  change v ∈ L_both; rw [hv_eq1]
  refine L_both.sum_mem fun i hi ↦ L_both.smul_mem (B i) ?_
  obtain ⟨d₁, z₁, hd₁, hz₁, hz₁V₁⟩ := hu₁ i hi
  have hi2 : u₁ i = w₂ i := by
    have := hw_eq i (Finset.mem_union_left s₂ hi)
    simpa [w₁, hi] using this
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have hu_memV₂ : QExpansion.map (algebraMap ℚ ℂ) (u₁ i) ∈ V₂ := by
    rw [hi2]; by_cases h2i : i ∈ s₂
    · simp only [w₂, h2i, ↓reduceIte]
      obtain ⟨d₂, z₂, hd₂, hz₂, hz₂V₂⟩ := hu₂ i h2i
      have hzd : QExpansion.map (Int.castRingHom ℂ) z₂ =
          (d₂ : ℂ) • QExpansion.map (algebraMap ℚ ℂ) (u₂ i) := by
        rw [← hcomp, QExpansion.map_comp, hz₂, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
      rw [hzd] at hz₂V₂
      have hd2C : (d₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd₂
      simpa [smul_smul, hd2C] using V₂.smul_mem (d₂ : ℂ)⁻¹ hz₂V₂
    · simp [w₂, h2i]
  have hz₁_C : QExpansion.map (Int.castRingHom ℂ) z₁ =
      (d₁ : ℂ) • QExpansion.map (algebraMap ℚ ℂ) (u₁ i) := by
    rw [← hcomp, QExpansion.map_comp, hz₁, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
  have hz₁_both : z₁ ∈ AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) (V₁ ⊓ V₂).toAddSubgroup :=
    ⟨hz₁V₁, by rw [hz₁_C]; exact V₂.smul_mem (d₁ : ℂ) hu_memV₂⟩
  have hspan : (d₁ : ℂ) • QExpansion.map (algebraMap ℚ ℂ) (u₁ i) ∈ L_both := by
    rw [← hz₁_C]; exact Submodule.subset_span ⟨z₁, hz₁_both, rfl⟩
  have hd1C : (d₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd₁
  simpa [smul_smul, hd1C] using L_both.smul_mem (d₁ : ℂ)⁻¹ hspan

variable [NumberField.IsTotallyReal F]

theorem integralLatticeFull_of_coprime_levels (P : PolarizationData F) (k : ℤ)
    {𝔫 𝔠₁ 𝔠₂ : (Ideal (𝓞 F))⁰} (hcop : IsCoprime 𝔠₁.1 𝔠₂.1)
    (h₁ : IntegralLatticeFull P k (𝔫 * 𝔠₁)) (h₂ : IntegralLatticeFull P k (𝔫 * 𝔠₂)) :
    IntegralLatticeFull P k 𝔫 := by
  have heq := qExpImage_ModularForms_eq_inf_of_coprime P k (𝔫 := 𝔫) hcop
  change qExpImage P k (ModularForms k (K1 𝔫)) ≤ Submodule.span ℂ
    ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ))
        (qExpImage P k (ModularForms k (K1 𝔫))).toAddSubgroup : Set (QExpansion F ℤ)))
  rw [heq]
  exact intSpan_inf_of_intSpan _ _ h₁ h₂

theorem cuspFormsOver_of_coprime_levels (P : PolarizationData F) (k : ℤ)
    {𝔫 𝔠₁ 𝔠₂ : (Ideal (𝓞 F))⁰} (hcop : IsCoprime 𝔠₁.1 𝔠₂.1)
    (h₁ : qExpImage P k (CuspForms k (K1 (𝔫 * 𝔠₁))) ≤ cuspFormsOver P k (K1 (𝔫 * 𝔠₁)) ℂ)
    (h₂ : qExpImage P k (CuspForms k (K1 (𝔫 * 𝔠₂))) ≤ cuspFormsOver P k (K1 (𝔫 * 𝔠₂)) ℂ) :
    qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  have heq := qExpImage_CuspForms_eq_inf_of_coprime P k (𝔫 := 𝔫) hcop
  change qExpImage P k (CuspForms k (K1 𝔫)) ≤ Submodule.span ℂ
    ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ))
        (qExpImage P k (CuspForms k (K1 𝔫))).toAddSubgroup : Set (QExpansion F ℤ)))
  rw [heq]
  exact intSpan_inf_of_intSpan _ _ h₁ h₂

end IntegralSpanIntersection

end Lib.HilbertModularForms.Silliman.Rationality.Descent
