module

public import Lib.Adelic.Unitary.Defs
public import Lib.HilbertGalois.Carayol.CarayolSimilLevelStab
public import Lib.HilbertGalois.Carayol.CarayolSplitSimilHecke
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux4
import Lib.HilbertGalois.Carayol.CarayolSimilFactor

/-!
# Carayol Level Cover Peeling (`carayolCongrLevelStab ≤ carayolNeatK0`)

1. `carayolCongrLevelStab`: `carayolLevelStab ∩ {k | ∀ w ∈ W_congr, k_w ≡ 1 mod ϖ_w^(m w)}`.
2. `carayolLevelStab_mem_adelicCarayolOrder`: every `k ∈ carayolLevelStab` lies in
   `adelicCarayolOrder 𝒪 d` (together with `k⁻¹`), including at `carayolSplitNegHalf`.
3. `carayolCongrLevelStab_le_neatK0`: 3-peel inclusion `carayolCongrLevelStab ≤ carayolNeatK0`
   (peeling `{w₁}`, `T_approx`, and central units on `carayolSplitNegHalf d Q b`).
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CongrLevelStab

omit [NumberField.IsTotallyReal F] in
lemma notMem_splitNegHalf_star_of_mem {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    {w : New.FinPlace (cmCompositum F d)} (hw : w ∈ carayolSplitNegHalf (F := F) d Q b) :
    star w ∉ carayolSplitNegHalf (F := F) d Q b := by
  rcases hw with ⟨q, hq, hqw, hbw⟩
  rintro ⟨q', hq', hq'sw, hb'sw⟩
  have hq'w : (q' : 𝓞 (cmCompositum F d)) ∈ w.asIdeal := by
    simpa [New.mem_star_place] using hq'sw
  have hqq' : q = q' := by
    have h1 : (q : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 (cmCompositum F d))) w.asIdeal := by simpa using hqw
    have h2 : (q' : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 (cmCompositum F d))) w.asIdeal := by simpa using hq'w
    by_contra hne
    have hcop : IsCoprime (q : ℤ) (q' : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using ((Nat.coprime_primes (hQ q hq) (hQ q' hq')).mpr hne))
    obtain ⟨u, v, huv⟩ := hcop
    have h1_mem : (1 : 𝓞 (cmCompositum F d)) ∈ w.asIdeal := by
      have hcast := congrArg (algebraMap ℤ (𝓞 (cmCompositum F d))) huv
      simp only [map_add, map_mul, map_one] at hcast
      rw [← hcast]
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h1) (w.asIdeal.mul_mem_left _ h2)
    exact (w.asIdeal.eq_top_iff_one.not.mp w.isPrime.ne_top) h1_mem
  subst hqq'
  have hpos : carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)) ∈ (star w).asIdeal := by
    rw [New.mem_star_place]
    simpa [map_sub, map_intCast] using hbw
  obtain ⟨u, v, huv⟩ := hb q hq
  have h1_mem : (1 : 𝓞 (cmCompositum F d)) ∈ (star w).asIdeal := by
    rw [← huv]
    exact (star w).asIdeal.add_mem ((star w).asIdeal.mul_mem_left _ hpos)
      ((star w).asIdeal.mul_mem_left _ hb'sw)
  exact ((star w).asIdeal.eq_top_iff_one.not.mp (star w).isPrime.ne_top) h1_mem

/-- Subgroup `carayolLevelStab ∩ {k | ∀ w ∈ W_congr, k_w ≡ 1 mod ϖ_w^(m w)}`. -/
def carayolCongrLevelStab {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m_b : ℕ)
    (W_congr : Finset (New.FinPlace (cmCompositum F d)))
    (m : New.FinPlace (cmCompositum F d) → ℕ)
    (hW_not_neg : ∀ w ∈ W_congr, w ∉ carayolSplitNegHalf (F := F) d Q b) :
    Subgroup (carayolSimilAdelic D d) where
  carrier := {k | k ∈ carayolLevelStab 𝒪 d α Q b N₁ m_b ∧
    ∀ w ∈ W_congr, ∃ y ∈ localCarayolOrder 𝒪 d w,
      carayolEvalAtE D (cmCompositum F d) w k.val.val - 1 = ((New.uniformizer w).val ^ (m w)) • y}
  one_mem' := ⟨(carayolLevelStab 𝒪 d α Q b N₁ m_b).one_mem,
    fun w _ ↦ ⟨0, (localCarayolOrder 𝒪 d w).zero_mem, by simp⟩⟩
  mul_mem' {k₁ k₂} h₁ h₂ := by
    refine ⟨(carayolLevelStab 𝒪 d α Q b N₁ m_b).mul_mem h₁.1 h₂.1, fun w hw ↦ ?_⟩
    obtain ⟨y₁, hy₁, hky₁⟩ := h₁.2 w hw
    obtain ⟨y₂, hy₂, hky₂⟩ := h₂.2 w hw
    have hk₂_ord : carayolEvalAtE D (cmCompositum F d) w k₂.val.val ∈ localCarayolOrder 𝒪 d w := by
      have h1 := (h₂.1.2.1 (carayolSingleAdd D d w 1) (fun v ↦ by
        by_cases hv : v = w
        · rw [hv]; simp [carayolSelfDualLocal, hW_not_neg w hw, carayolEvalAtE_singleAdd_same]
        · rw [carayolEvalAtE_singleAdd_ne hv]; exact zero_mem _)).1 w
      rw [map_mul, carayolEvalAtE_singleAdd_same, one_mul] at h1
      simpa [carayolSelfDualLocal, hW_not_neg w hw] using h1
    refine ⟨y₁ * carayolEvalAtE D (cmCompositum F d) w k₂.val.val + y₂,
      (localCarayolOrder 𝒪 d w).add_mem ((localCarayolOrder 𝒪 d w).mul_mem hy₁ hk₂_ord) hy₂, ?_⟩
    change carayolEvalAtE D (cmCompositum F d) w (k₁.val.val * k₂.val.val) - 1 = _
    rw [map_mul, smul_add, ← smul_mul_assoc, ← hky₁, ← hky₂, sub_mul, one_mul]; abel
  inv_mem' {k} hk := by
    refine ⟨(carayolLevelStab 𝒪 d α Q b N₁ m_b).inv_mem hk.1, fun w hw ↦ ?_⟩
    obtain ⟨y, hy, hky⟩ := hk.2 w hw
    have hki_ord : carayolEvalAtE D (cmCompositum F d) w (k⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d w := by
      have h1 := (hk.1.2.1 (carayolSingleAdd D d w 1) (fun v ↦ by
        by_cases hv : v = w
        · rw [hv]; simp [carayolSelfDualLocal, hW_not_neg w hw, carayolEvalAtE_singleAdd_same]
        · rw [carayolEvalAtE_singleAdd_ne hv]; exact zero_mem _)).2 w
      rw [map_mul, carayolEvalAtE_singleAdd_same, one_mul] at h1
      simpa [carayolSelfDualLocal, hW_not_neg w hw] using h1
    refine ⟨-(carayolEvalAtE D (cmCompositum F d) w (k⁻¹ : carayolSimilAdelic D d).val.val * y),
      (localCarayolOrder 𝒪 d w).neg_mem ((localCarayolOrder 𝒪 d w).mul_mem hki_ord hy), ?_⟩
    have hmul : carayolEvalAtE D (cmCompositum F d) w (k⁻¹ : carayolSimilAdelic D d).val.val *
        carayolEvalAtE D (cmCompositum F d) w k.val.val = 1 := by
      rw [← map_mul]; change carayolEvalAtE D _ w ((k.1⁻¹ * k.1).val) = 1
      rw [inv_mul_cancel, Units.val_one, map_one]
    rw [smul_neg, ← mul_smul_comm, ← hky, mul_sub, hmul, mul_one, neg_sub]

/-- Every element of `carayolLevelStab` (and its inverse) lies in `adelicCarayolOrder 𝒪 d`. -/
lemma carayolLevelStab_mem_adelicCarayolOrder {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    {N₁ m_b : ℕ} {k : carayolSimilAdelic D d} (hk : k ∈ carayolLevelStab 𝒪 d α Q b N₁ m_b) :
    k.val.val ∈ adelicCarayolOrder 𝒪 d ∧
      (k⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
  let E := cmCompositum F d
  have h_not_neg (w : New.FinPlace E) (hnot : w ∉ carayolSplitNegHalf (F := F) d Q b) :
      carayolEvalAtE D E w k.val.val ∈ localCarayolOrder 𝒪 d w ∧
        carayolEvalAtE D E w (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w := by
    have h1 := hk.2.1 (carayolSingleAdd D d w 1) (fun v ↦ by
      by_cases hv : v = w
      · rw [hv]; simp [carayolSelfDualLocal, hnot, carayolEvalAtE_singleAdd_same]
      · rw [carayolEvalAtE_singleAdd_ne hv]; exact zero_mem _)
    refine ⟨?_, ?_⟩
    · have ha := h1.1 w; rw [map_mul, carayolEvalAtE_singleAdd_same, one_mul] at ha
      simpa [carayolSelfDualLocal, hnot] using ha
    · have hb' := h1.2 w; rw [map_mul, carayolEvalAtE_singleAdd_same, one_mul] at hb'
      simpa [carayolSelfDualLocal, hnot] using hb'
  obtain ⟨ε, hε_eq⟩ : ∃ ε : (New.Ô ℚ)ˣ,
      k.val.val * carayolStarAdelic k.val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
    obtain ⟨c, ε, hc_pos, hrel⟩ := k.property
    have hc1 : c = 1 :=
      (rat_pos_mul_unit_Ô_inj hc_pos (carayolSimilScaleVal_pos k)
        (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re
          (hrel.symm.trans k.property.choose_spec.choose_spec.2)))).trans hk.1
    rw [hc1, map_one, one_mul] at hrel; exact ⟨ε, hrel⟩
  have hstar_eval (w : New.FinPlace E) (y : carayolAdelicAlg D E) :
      carayolEvalAtE D E (star (star w)) (carayolStarAdelic y) =
        localConjStar (star w) (carayolEvalAtE D E (star w) y) := by
    have hstar_at (z : New.𝔸f E) :
        (star z) (star (star w)) = New.conjLoc (rfl : star (star w) = star (star w)) (z (star w)) := by
      rw [New.star_eq_adeleMap]
      exact New.adeleMap_apply (starRingEnd E) (star_star (star w)) z
    exact QuaternionAlgebra.ext (hstar_at y.re) (congrArg Neg.neg (hstar_at y.imI))
      (congrArg Neg.neg (hstar_at y.imJ)) (congrArg Neg.neg (hstar_at y.imK))
  have hstar_eq_mul : k.val.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) *
        carayolStarAdelic (k⁻¹ : carayolSimilAdelic D d).val.val := by
    have hmul_st : carayolStarAdelic k.val.val *
        carayolStarAdelic (k⁻¹ : carayolSimilAdelic D d).val.val = 1 := by
      rw [← carayolStarAdelic_mul (cmCompositum_star_algebraMap F d)]
      change carayolStarAdelic ((k.1⁻¹ * k.1).val) = 1
      rw [inv_mul_cancel, Units.val_one]; ext <;> simp [carayolStarAdelic]
    calc k.val.val = k.val.val * (carayolStarAdelic k.val.val *
            carayolStarAdelic (k⁻¹ : carayolSimilAdelic D d).val.val) := by rw [hmul_st, mul_one]
      _ = _ := by rw [← mul_assoc, hε_eq]
  have hstar_inv_eq : (k⁻¹ : carayolSimilAdelic D d).val.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)) *
        carayolStarAdelic k.val.val := by
    have hε_inv : carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)) *
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) = 1 := by
      rw [← map_mul, ← map_mul]
      have h1 : ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ) = 1 := by
        exact_mod_cast (show (ε⁻¹ * ε : (New.Ô ℚ)ˣ).val.val = 1 by simp)
      rw [h1, map_one, map_one]
    have hkk : (k⁻¹ : carayolSimilAdelic D d).val.val * k.val.val = 1 := by simp
    have hcomm (x : carayolAdelicAlg D E) (c : New.𝔸f E) :
        x * carayolCMInclAdelic D E c = carayolCMInclAdelic D E c * x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic] <;> ring
    calc (k⁻¹ : carayolSimilAdelic D d).val.val
        = (k⁻¹ : carayolSimilAdelic D d).val.val *
            (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)) *
              (k.val.val * carayolStarAdelic k.val.val)) := by rw [hε_eq, hε_inv, mul_one]
      _ = carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)) *
            (((k⁻¹ : carayolSimilAdelic D d).val.val * k.val.val) * carayolStarAdelic k.val.val) := by
          rw [← mul_assoc, hcomm, mul_assoc, mul_assoc]
      _ = _ := by rw [hkk, one_mul]
  have heps_mem (u : (New.Ô ℚ)ˣ) (w : New.FinPlace E) :
      carayolEvalAtE D E w (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (u.val : New.𝔸f ℚ))) ∈
        localCarayolOrder 𝒪 d w := by
    have hv : New.evalAt w (New.finAdeleIncl ℚ E (u.val : New.𝔸f ℚ)) ∈ New.LocInt w := by
      rw [New.mem_LocInt, New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl]
      obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) (rfl : w.below ℚ = w.below ℚ)
      rw [hr]; exact pow_le_one₀ zero_le (New.mem_Ô.mp u.val.2 _)
    have heq : carayolEvalAtE D E w (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (u.val : New.𝔸f ℚ))) =
        algebraMap (New.LocField w) (carayolLocalAlg D E w)
          (algebraMap (New.LocInt w) (New.LocField w) ⟨_, hv⟩) :=
      QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
    rw [heq]; exact Subring.subset_closure (Or.inl ⟨⟨_, hv⟩, rfl⟩)
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · by_cases hw : w ∈ carayolSplitNegHalf (F := F) d Q b
    · have hsw := notMem_splitNegHalf_star_of_mem hQ hb hw
      rw [← star_star w, hstar_eq_mul, map_mul, hstar_eval]
      exact (localCarayolOrder 𝒪 d (star (star w))).mul_mem (heps_mem ε (star (star w)))
        (localConjStar_mem_localCarayolOrder 𝒪 d (star w) (h_not_neg (star w) hsw).2)
    · exact (h_not_neg w hw).1
  · by_cases hw : w ∈ carayolSplitNegHalf (F := F) d Q b
    · have hsw := notMem_splitNegHalf_star_of_mem hQ hb hw
      rw [← star_star w, hstar_inv_eq, map_mul, hstar_eval]
      exact (localCarayolOrder 𝒪 d (star (star w))).mul_mem (heps_mem ε⁻¹ (star (star w)))
        (localConjStar_mem_localCarayolOrder 𝒪 d (star w) (h_not_neg (star w) hsw).1)
    · exact (h_not_neg w hw).2

/-- Lift any `M_loc ∈ localIntGL (Fin 2) w` at a split place `w` (`star w ≠ w`) to `localIntGL (Fin 2) (w.below F)`. -/
lemma lift_localIntGL_to_below {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) (hw_star : star w ≠ w)
    {M_loc : GL (Fin 2) (New.LocField w)} (hM : M_loc ∈ New.localIntGL (Fin 2) w) :
    ∃ M₀ : GL (Fin 2) (New.LocField (w.below F)),
      M₀ ∈ New.localIntGL (Fin 2) (w.below F) ∧
      M₀.val.map (carayolLocFieldIncl d w) = M_loc.val := by
  have hsurj := surjective_carayolLocFieldIncl_of_star_ne hw_star
  have hm := New.mem_intGL.mp hM
  choose a0 ha0_int ha0_eq using fun i j ↦ hsurj.2 (M_loc.val i j) (hm.1 i j)
  choose b0 hb0_int hb0_eq using fun i j ↦ hsurj.2 (M_loc⁻¹.val i j) (hm.2 i j)
  let A₀ : Matrix (Fin 2) (Fin 2) (New.LocInt (w.below F)) := Matrix.of fun i j ↦ ⟨a0 i j, ha0_int i j⟩
  let B₀ : Matrix (Fin 2) (Fin 2) (New.LocInt (w.below F)) := Matrix.of fun i j ↦ ⟨b0 i j, hb0_int i j⟩
  have hinj : Function.Injective (carayolLocFieldIncl d w) := (carayolLocFieldIncl d w).injective
  have hAB : A₀ * B₀ = 1 := by
    apply Matrix.ext; intro i j; apply Subtype.ext; apply hinj
    have hlhs : ((A₀ * B₀) i j).val = a0 i 0 * b0 0 j + a0 i 1 * b0 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, A₀, B₀]
    rw [hlhs, map_add, map_mul, map_mul, ha0_eq, ha0_eq, hb0_eq, hb0_eq]
    have h1 := congrFun (congrFun M_loc.val_inv i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    change M_loc.val i 0 * M_loc⁻¹.val 0 j + M_loc.val i 1 * M_loc⁻¹.val 1 j = _ at h1
    rw [h1]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hBA : B₀ * A₀ = 1 := by
    apply Matrix.ext; intro i j; apply Subtype.ext; apply hinj
    have hlhs : ((B₀ * A₀) i j).val = b0 i 0 * a0 0 j + b0 i 1 * a0 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, A₀, B₀]
    rw [hlhs, map_add, map_mul, map_mul, ha0_eq, ha0_eq, hb0_eq, hb0_eq]
    have h1 := congrFun (congrFun M_loc.inv_val i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    change M_loc⁻¹.val i 0 * M_loc.val 0 j + M_loc⁻¹.val i 1 * M_loc.val 1 j = _ at h1
    rw [h1]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let M₀_int : GL (Fin 2) (New.LocInt (w.below F)) := ⟨A₀, B₀, hAB, hBA⟩
  exact ⟨Matrix.GeneralLinearGroup.map (New.LocInt (w.below F)).subtype M₀_int, ⟨M₀_int, rfl⟩,
    Matrix.ext fun i j ↦ ha0_eq i j⟩

end CongrLevelStab

end Lib.HilbertGalois.Carayol
