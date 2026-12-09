module

public import Lib.HilbertModularForms.Silliman.Theta.WeilFinite

/-!
# Weyl Swap Action and Stabilizer of `L_{t,f}` under `weilFinite`

Computes `weilFinite slSwap Φ` in terms of `B_E8` and proves that `weilFinite g` stabilizes the
indicator of `L_adelic t` whenever `g ∈ SL₂(𝔸ᶠ)` preserves `(a Ô)^4 × (𝔇⁻¹ t⁻¹ a Ô)^4`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.Theta

section SwapAndStabilizer

variable {F : Type} [Field F] [NumberField F]

/-- Explicit inverse formula for `2 × 2` matrices of determinant `1`. -/
theorem sl2_inv_entries (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    (g⁻¹).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  have hm : g.1 * !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← sub_eq_add_neg]; exact hdet
    · ring
    · ring
    · rw [mul_comm (g.1 1 1), mul_comm (g.1 1 0), add_comm, ← sub_eq_add_neg]; exact hdet
  have hmul : (g⁻¹).1 * g.1 = 1 := by
    have h := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M.1)
      (inv_mul_cancel g)
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using h
  have h1 := congrArg ((g⁻¹).1 * ·) hm
  rw [← Matrix.mul_assoc, hmul, Matrix.one_mul, Matrix.mul_one] at h1
  exact h1.symm

theorem weilFinite_slSwap {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    weilFinite (slSwap (F := F)) Φ =
      fun x ↦ ((|(NumberField.discr F : ℝ)| ^ 4 : ℝ)⁻¹ : ℂ) *
        ∫ y : Fin 8 → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(B_E8 y x)) : ℂ) * Φ y ∂(muVec F 8) := by
  refine funext fun x ↦ ?_
  have hinv_mat : ((slSwap (F := F))⁻¹).1 = !![0, 1; -1, 0] := by
    rw [sl2_inv_entries]
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [slSwap]
  let u := (U_adelic_GL_A (F := F))⁻¹.val.mulVec x
  have hux : (U_adelic_GL_A (F := F)).val.mulVec u = x := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, (U_adelic_GL_A (F := F)).mul_inv, Matrix.one_mulVec]
  let Ψ := toU Φ
  have hΨ : Ψ ∈ TestFn F 8 := toU_mem_TestFn hΦ
  rw [weilFinite, fromU]
  change partialFourier4Inv (sl2PolarAct slSwap (partialFourier4 Ψ)) u = _
  rw [← join8_split8 u, partialFourier4Inv_apply]
  have hact : ∀ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      sl2PolarAct slSwap (partialFourier4 Ψ) (join8 (split8 u).1 z) =
        partialFourier4 Ψ (join8 (-z) (split8 u).1) := fun z ↦ by
    rw [sl2PolarAct_apply, hinv_mat]
    simp
  simp_rw [hact]
  have hneg : (∫ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (dot4 (split8 u).2 z) : ℂ) *
          partialFourier4 Ψ (join8 (-z) (split8 u).1) ∂(muVec F 4)) =
      ∫ v₁ : Fin 4 → 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (-(dot4 (split8 u).2 v₁)) : ℂ) *
          partialFourier4 Ψ (join8 v₁ (split8 u).1) ∂(muVec F 4) := by
    rw [← distribHaarChar_neg_one 4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v₁ ↦ ?_)
    simp [dot4_neg_right, neg_neg]
  let H : (Fin 4 → 𝔸ᶠ[𝓞 F, F]) × (Fin 4 → 𝔸ᶠ[𝓞 F, F]) → ℂ := fun p ↦
    (finiteAdeleAddChar F (-(dot4 p.1 (split8 u).2 + dot4 p.2 (split8 u).1)) : ℂ) *
      Ψ (join8 p.1 p.2)
  have hH_pull : ∀ v₁ : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      (finiteAdeleAddChar F (-(dot4 (split8 u).2 v₁)) : ℂ) *
          partialFourier4 Ψ (join8 v₁ (split8 u).1) =
        ∫ v₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F], H (v₁, v₂) ∂(muVec F 4) := fun v₁ ↦ by
    dsimp [partialFourier4]
    rw [split8_join8, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v₂ ↦ ?_)
    dsimp [H]
    rw [dot4_comm (split8 u).2 v₁, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have hH_comp : (fun w : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦ H (split8 w)) =
      fun w ↦ (finiteAdeleAddChar F (-(B_E8 ((U_adelic_GL_A (F := F)).val.mulVec w) x)) : ℂ) *
        Ψ w := by
    refine funext fun w ↦ ?_
    dsimp [H]
    have hB := B_E8_mulVec_U_join8 (F := F) (split8 w).1 (split8 w).2 (split8 u).1 (split8 u).2
    rw [join8_split8 w, join8_split8 u, hux] at hB
    rw [hB, join8_split8 w]
  have hH_test8 : (fun w : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦ H (split8 w)) ∈ TestFn F 8 := by
    rw [hH_comp]
    have hcont : Continuous (fun w : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦
        -(B_E8 ((U_adelic_GL_A (F := F)).val.mulVec w) x)) := by
      dsimp [B_E8, Matrix.mulVec, dotProduct]; fun_prop
    have hχ : IsLocallyConstant (fun w : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦
        (finiteAdeleAddChar F (-(B_E8 ((U_adelic_GL_A (F := F)).val.mulVec w) x)) : ℂ)) :=
      isLocallyConstant_finiteAdeleAddChar.comp_continuous hcont
    rw [mem_TestFn_iff] at hΨ ⊢
    exact ⟨hχ.mul hΨ.1, hΨ.2.mul_left⟩
  have hH_int8 : Integrable (fun w : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦ H (split8 w)) (muVec F 8) :=
    TestFn.integrable hH_test8
  have hH_int : Integrable H ((muVec F 4).prod (muVec F 4)) := by
    have hcomp : (fun p : (Fin 4 → 𝔸ᶠ[𝓞 F, F]) × (Fin 4 → 𝔸ᶠ[𝓞 F, F]) ↦
        H (split8 (join8 p.1 p.2))) = H := by
      funext p; rw [split8_join8]
    rw [← hcomp]
    exact (measurePreserving_join8.integrable_comp_emb join8Homeomorph.measurableEmbedding).mpr
      hH_int8
  rw [hneg]
  simp_rw [hH_pull]
  rw [← integral_prod H hH_int]
  have hjoin_eq : (∫ p : (Fin 4 → 𝔸ᶠ[𝓞 F, F]) × (Fin 4 → 𝔸ᶠ[𝓞 F, F]), H p
        ∂((muVec F 4).prod (muVec F 4))) =
      ∫ w : Fin 8 → 𝔸ᶠ[𝓞 F, F], H (split8 w) ∂(muVec F 8) := by
    rw [← measurePreserving_join8.integral_comp join8Homeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change H (split8 (join8 p.1 p.2)) = H p
    rw [split8_join8]
  rw [hjoin_eq, hH_comp]
  have hU_mp := measurePreserving_mulVec_GL_integral (U_adelic (F := F))
  have hU_emb : MeasurableEmbedding (fun y : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦
      (U_adelic_GL_A (F := F)).val.mulVec y) :=
    (mulVecHomeomorph (U_adelic_GL_A (F := F))).toHomeomorph.measurableEmbedding
  have hU_int := hU_mp.integral_comp hU_emb
    (g := fun y : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦ (finiteAdeleAddChar F (-(B_E8 y x)) : ℂ) * Φ y)
  dsimp [Ψ, toU] at hU_int ⊢
  congr 1

/-- Stabilization of `1_{L_{t,f}}` by congruence-type subgroups of `SL₂(𝔸ᶠ)`. -/
theorem weilFinite_stabilize_L_adelic (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg00 : g.1 0 0 ∈ integralAdeles (𝓞 F) F)
    (hg01 : g.1 0 1 ∈ finiteAdelicIdeal ((Units.mk0
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) * t⁻¹))
    (hg10 : g.1 1 0 ∈ finiteAdelicIdeal (((Units.mk0
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) * t⁻¹)⁻¹))
    (hg11 : g.1 1 1 ∈ integralAdeles (𝓞 F) F) :
    weilFinite g ((L_adelic t : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1) =
      (L_adelic t : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1 := by
  let diffInv : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  let ϖ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := diffInv * t⁻¹
  let Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
    (L_adelic t : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1
  have hΦ : Φ ∈ TestFn F 8 := L_adelic_indicator_mem_TestFn t
  let a := splitA t
  let b := splitB t
  have h_dual_eq : diffInv * (a * b)⁻¹ = ϖ * a := by
    have hsplit : a ^ 2 * b = t := split_eq t
    have hab : a * b = t * a⁻¹ := by
      calc a * b = a⁻¹ * (a ^ 2 * b) := by rw [sq]; group
        _ = t * a⁻¹ := by rw [hsplit, mul_comm]
    rw [hab, mul_inv_rev, inv_inv]; dsimp [ϖ]; rw [mul_assoc, mul_comm a, ← mul_assoc]
  have htoU : ∀ u₁ u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      toU Φ (join8 u₁ u₂) =
        (∏ j : Fin 4, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
          (u₁ j)) *
        (∏ j : Fin 4, (finiteAdelicIdeal (a * b) : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (u₂ j)) := fun u₁ u₂ ↦ by
    dsimp [toU, Φ]
    have hmem : (U_adelic_GL_A (F := F)).val.mulVec (join8 u₁ u₂) ∈ L_adelic t ↔
        (∀ j : Fin 4, u₁ j ∈ finiteAdelicIdeal a) ∧
        (∀ j : Fin 4, u₂ j ∈ finiteAdelicIdeal (a * b)) := by
      change (∀ j : Fin 4, ((U_adelic_GL_A (F := F))⁻¹.val.mulVec
          ((U_adelic_GL_A (F := F)).val.mulVec (join8 u₁ u₂))) (Fin.castAdd 4 j) ∈
            finiteAdelicIdeal a) ∧
        (∀ j : Fin 4, ((U_adelic_GL_A (F := F))⁻¹.val.mulVec
          ((U_adelic_GL_A (F := F)).val.mulVec (join8 u₁ u₂))) (Fin.natAdd 4 j) ∈
            finiteAdelicIdeal (a * b)) ↔ _
      rw [Matrix.mulVec_mulVec, (U_adelic_GL_A (F := F)).inv_mul, Matrix.one_mulVec]
      constructor
      · intro h; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · simpa [join8] using h.1 j
        · have h4 : ¬ (Fin.natAdd 4 j).1 < 4 := by simp [Fin.natAdd]
          simpa [join8, h4] using h.2 j
      · intro h; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · simpa [join8] using h.1 j
        · have h4 : ¬ (Fin.natAdd 4 j).1 < 4 := by simp [Fin.natAdd]
          simpa [join8, h4] using h.2 j
    by_cases hm : (U_adelic_GL_A (F := F)).val.mulVec (join8 u₁ u₂) ∈ L_adelic t
    · have hm' := hmem.mp hm
      rw [Set.indicator_of_mem hm]
      simp [Set.indicator_of_mem (hm'.1 _), Set.indicator_of_mem (hm'.2 _)]
    · rw [Set.indicator_of_notMem hm]
      rcases not_and_or.mp (mt hmem.mpr hm) with h1 | h2
      · obtain ⟨j, hj⟩ := not_forall.mp h1
        symm; exact mul_eq_zero_of_left
          (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Set.indicator_of_notMem hj])) _
      · obtain ⟨j, hj⟩ := not_forall.mp h2
        symm; exact mul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Set.indicator_of_notMem hj]))
  let cVol : ℂ := (((finiteAdeleHaar F).real (finiteAdelicIdeal (a * b)) : ℝ) ^ 4 : ℂ)
  have hpf : ∀ x : Fin 8 → 𝔸ᶠ[𝓞 F, F],
      partialFourier4 (toU Φ) x =
        cVol * (∏ j : Fin 4, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((split8 x).1 j)) *
        (∏ j : Fin 4, (finiteAdelicIdeal (ϖ * a) : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((split8 x).2 j)) := fun x ↦ by
    dsimp [partialFourier4]
    let f₁ : ℂ := ∏ j : Fin 4, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator
      (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((split8 x).1 j)
    let g₄ : Fin 4 → 𝔸ᶠ[𝓞 F, F] → ℂ := fun j y ↦
      (finiteAdeleAddChar F (-(y * (split8 x).2 j)) : ℂ) *
        (finiteAdelicIdeal (a * b) : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) y
    have hfun : (fun u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦
        (finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ) *
          toU Φ (join8 (split8 x).1 u₂)) =
        fun u₂ ↦ f₁ * ∏ j : Fin 4, g₄ j (u₂ j) := by
      refine funext fun u₂ ↦ ?_
      rw [htoU]
      have hc : (finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ) =
          ∏ j : Fin 4, (finiteAdeleAddChar F (-(u₂ j * (split8 x).2 j)) : ℂ) := by
        dsimp [dot4]; rw [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod]
        have hcp : ∀ (s : Finset (Fin 4)) (χ : Fin 4 → Circle),
            ((∏ j ∈ s, χ j : Circle) : ℂ) = ∏ j ∈ s, (χ j : ℂ) := fun s χ ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih => simp [Finset.prod_insert hk, Circle.coe_mul, ih]
        exact hcp Finset.univ _
      rw [hc, mul_left_comm _ f₁, ← Finset.prod_mul_distrib]
    rw [hfun, integral_const_mul, integral_muVec_pi_mul g₄]
    · have hf_ind : ∀ j : Fin 4,
          (∫ y : 𝔸ᶠ[𝓞 F, F], g₄ j y ∂(finiteAdeleHaar F)) =
            (((finiteAdeleHaar F).real (finiteAdelicIdeal (a * b)) : ℝ) : ℂ) *
              (finiteAdelicIdeal (ϖ * a) : Set 𝔸ᶠ[𝓞 F, F]).indicator
                (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((split8 x).2 j) := fun j ↦ by
        have hfour := finiteAdeleFourier_indicator_sub (K := F) (a * b) 0 ((split8 x).2 j)
        rw [finiteAdeleFourier_apply] at hfour
        simp_rw [sub_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_smul,
          Circle.smul_def] at hfour
        change ∫ y, g₄ j y ∂(finiteAdeleHaar F) =
          (finiteAdelicIdeal (diffInv * (a * b)⁻¹) : Set 𝔸ᶠ[𝓞 F, F]).indicator
            (fun _ ↦ (((finiteAdeleHaar F).real (finiteAdelicIdeal (a * b)) : ℝ) : ℂ))
            ((split8 x).2 j) at hfour
        rw [hfour, h_dual_eq]
        by_cases hm : (split8 x).2 j ∈ finiteAdelicIdeal (ϖ * a)
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; simp only [Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
      simp_rw [hf_ind, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp [cVol, f₁]; ring
    · intro j
      have hloc : IsLocallyConstant (g₄ j) :=
        (isLocallyConstant_finiteAdeleAddChar.comp_continuous
          (Continuous.neg (continuous_id.mul continuous_const))).mul
          (by simpa only [sub_zero] using
            isLocallyConstant_finiteAdelicIdeal_indicator (a * b) (0 : 𝔸ᶠ[𝓞 F, F]))
      have hcs : HasCompactSupport (g₄ j) := by
        refine (HasCompactSupport.of_support_subset_isCompact
          (Units.isCompact_finiteAdelicIdeal (a * b)) fun y hy ↦ ?_).mul_left
        rw [Function.mem_support] at hy
        by_contra hnot; exact hy (Set.indicator_of_notMem hnot _)
      exact hloc.continuous.integrable_of_hasCompactSupport hcs
  have hact_eq : sl2PolarAct g (partialFourier4 (toU Φ)) = partialFourier4 (toU Φ) := by
    refine funext fun x ↦ ?_
    rw [← join8_split8 x, sl2PolarAct_apply, hpf, hpf, split8_join8, split8_join8]
    have hinv_mat := sl2_inv_entries g
    have h00 : (g⁻¹).1 0 0 ∈ integralAdeles (𝓞 F) F := by rw [hinv_mat]; exact hg11
    have h01 : (g⁻¹).1 0 1 ∈ finiteAdelicIdeal ϖ := by
      rw [hinv_mat]; exact (finiteAdelicIdeal ϖ).neg_mem hg01
    have h10 : (g⁻¹).1 1 0 ∈ finiteAdelicIdeal ϖ⁻¹ := by
      rw [hinv_mat]; exact (finiteAdelicIdeal ϖ⁻¹).neg_mem hg10
    have h11 : (g⁻¹).1 1 1 ∈ integralAdeles (𝓞 F) F := by rw [hinv_mat]; exact hg00
    have hiff : ((∀ j : Fin 4, ((g⁻¹).1 0 0 • (split8 x).1 + (g⁻¹).1 1 0 • (split8 x).2) j ∈
            finiteAdelicIdeal a) ∧
          (∀ j : Fin 4, ((g⁻¹).1 0 1 • (split8 x).1 + (g⁻¹).1 1 1 • (split8 x).2) j ∈
            finiteAdelicIdeal (ϖ * a))) ↔
        ((∀ j : Fin 4, (split8 x).1 j ∈ finiteAdelicIdeal a) ∧
          (∀ j : Fin 4, (split8 x).2 j ∈ finiteAdelicIdeal (ϖ * a))) := by
      constructor
      · intro ⟨h1, h2⟩
        let w₁ := (g⁻¹).1 0 0 • (split8 x).1 + (g⁻¹).1 1 0 • (split8 x).2
        let w₂ := (g⁻¹).1 0 1 • (split8 x).1 + (g⁻¹).1 1 1 • (split8 x).2
        have hw_back : (split8 x).1 = g.1 0 0 • w₁ + g.1 1 0 • w₂ ∧
            (split8 x).2 = g.1 0 1 • w₁ + g.1 1 1 • w₂ := by
          have hmul : sl2BlockMat g.1 * sl2BlockMat (g⁻¹).1 = 1 := by
            rw [← sl2BlockMat_mul]
            have h : (g⁻¹).1 * g.1 = 1 := by
              have hm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M.1)
                (inv_mul_cancel g)
              simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using hm
            rw [h, sl2BlockMat_one]
          have hv := congrArg (fun M : Matrix (Fin 8) (Fin 8) 𝔸ᶠ[𝓞 F, F] ↦
              M.mulVec (join8 (split8 x).1 (split8 x).2)) hmul
          rw [← Matrix.mulVec_mulVec, sl2BlockMat_mulVec, sl2BlockMat_mulVec,
            Matrix.one_mulVec] at hv
          exact ⟨by simpa [w₁, w₂] using congrArg (fun z ↦ (split8 z).1) hv.symm,
                 by simpa [w₁, w₂] using congrArg (fun z ↦ (split8 z).2) hv.symm⟩
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [hw_back.1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          refine (finiteAdelicIdeal a).add_mem
            ((finiteAdelicIdeal a).smul_mem ⟨g.1 0 0, hg00⟩ (h1 j)) ?_
          have hm := mul_mem_finiteAdelicIdeal hg10 (h2 j)
          rwa [← mul_assoc, inv_mul_cancel, one_mul] at hm
        · rw [hw_back.2, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          refine (finiteAdelicIdeal (ϖ * a)).add_mem ?_
            ((finiteAdelicIdeal (ϖ * a)).smul_mem ⟨g.1 1 1, hg11⟩ (h2 j))
          exact mul_mem_finiteAdelicIdeal hg01 (h1 j)
      · intro ⟨h1, h2⟩
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine (finiteAdelicIdeal a).add_mem
            ((finiteAdelicIdeal a).smul_mem ⟨(g⁻¹).1 0 0, h00⟩ (h1 j)) ?_
          have hm := mul_mem_finiteAdelicIdeal h10 (h2 j)
          rwa [← mul_assoc, inv_mul_cancel, one_mul] at hm
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine (finiteAdelicIdeal (ϖ * a)).add_mem ?_
            ((finiteAdelicIdeal (ϖ * a)).smul_mem ⟨(g⁻¹).1 1 1, h11⟩ (h2 j))
          exact mul_mem_finiteAdelicIdeal h01 (h1 j)
    by_cases hx : (∀ j : Fin 4, (split8 x).1 j ∈ finiteAdelicIdeal a) ∧
        (∀ j : Fin 4, (split8 x).2 j ∈ finiteAdelicIdeal (ϖ * a))
    · have hx' := hiff.mpr hx
      have hp1 : (∏ j : Fin 4, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
          (((g⁻¹).1 0 0 • (split8 x).1 + (g⁻¹).1 1 0 • (split8 x).2) j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx'.1 j) _
      have hp2 : (∏ j : Fin 4, (finiteAdelicIdeal (ϖ * a) : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
          (((g⁻¹).1 0 1 • (split8 x).1 + (g⁻¹).1 1 1 • (split8 x).2) j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx'.2 j) _
      have hp3 : (∏ j : Fin 4, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((split8 x).1 j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx.1 j) _
      have hp4 : (∏ j : Fin 4, (finiteAdelicIdeal (ϖ * a) : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((split8 x).2 j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx.2 j) _
      rw [hp1, hp2, hp3, hp4]
    · have hx' : ¬ ((∀ j : Fin 4, ((g⁻¹).1 0 0 • (split8 x).1 + (g⁻¹).1 1 0 • (split8 x).2) j ∈
            finiteAdelicIdeal a) ∧
          (∀ j : Fin 4, ((g⁻¹).1 0 1 • (split8 x).1 + (g⁻¹).1 1 1 • (split8 x).2) j ∈
            finiteAdelicIdeal (ϖ * a))) := mt hiff.mp hx
      have h_zero : ∀ {v₁ v₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F]},
          ¬ ((∀ j : Fin 4, v₁ j ∈ finiteAdelicIdeal a) ∧
            (∀ j : Fin 4, v₂ j ∈ finiteAdelicIdeal (ϖ * a))) →
          cVol * (∏ j : Fin 4, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator
              (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (v₁ j)) *
            (∏ j : Fin 4, (finiteAdelicIdeal (ϖ * a) : Set 𝔸ᶠ[𝓞 F, F]).indicator
              (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (v₂ j)) = 0 := fun {v₁ v₂} hnot ↦ by
        rcases not_and_or.mp hnot with hv1 | hv2
        · obtain ⟨j, hj⟩ := not_forall.mp hv1
          exact mul_eq_zero_of_left (mul_eq_zero_of_right _
            (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj 1))) _
        · obtain ⟨j, hj⟩ := not_forall.mp hv2
          exact mul_eq_zero_of_right _
            (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj 1))
      rw [h_zero hx', h_zero hx]
  rw [weilFinite, hact_eq, partialFourier4Inv_partialFourier4 (toU_mem_TestFn hΦ), fromU_toU]

end SwapAndStabilizer

end Lib.HilbertModularForms.Silliman.Theta
