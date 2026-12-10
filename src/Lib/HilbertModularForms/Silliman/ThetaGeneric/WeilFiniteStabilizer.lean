module

public import Lib.HilbertModularForms.Silliman.Theta.WeilFiniteStabilizer
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.WeilFinite

/-!
# Weyl Swap Action and Stabilizer of `L_{t,f}` under `weilFinite` for `ThetaLatticeData`

* `weilFinite_slSwap`: computes `weilFinite D slSwap Φ` with `|disc F|^m` normalization and
  `B_mat D.G`;
* `weilFinite_stabilize_L_adelic`: proves that `weilFinite D g` stabilizes the indicator of
  `L_adelic D t` whenever `g ∈ SL₂(𝔸ᶠ)` preserves `(a Ô)^m × (𝔇⁻¹ t⁻¹ a Ô)^m`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (splitA splitB split_eq TestFn mem_TestFn_iff
  isLocallyConstant_finiteAdelicIdeal_indicator mulVecHomeomorph muVec
  measurePreserving_mulVec_GL_integral TestFn.integrable integral_muVec_pi_mul
  distribHaarChar_neg_one slSwap sl2_inv_entries)

section SwapAndStabilizer

variable {F : Type} [Field F] [NumberField F] {m p : ℕ}

theorem weilFinite_slSwap (D : ThetaLatticeData m p F)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    weilFinite D (slSwap (F := F)) Φ =
      fun x ↦ ((|(NumberField.discr F : ℝ)| ^ m : ℝ)⁻¹ : ℂ) *
        ∫ y : Fin (m + m) → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(B_mat D.G y x)) : ℂ) * Φ y ∂(muVec F (m + m)) := by
  refine funext fun x ↦ ?_
  have hinv_mat : ((slSwap (F := F))⁻¹).1 = !![0, 1; -1, 0] := by
    rw [sl2_inv_entries]
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [slSwap]
  let u := D.U_adelic_GL_A⁻¹.val.mulVec x
  have hux : D.U_adelic_GL_A.val.mulVec u = x := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, D.U_adelic_GL_A.mul_inv, Matrix.one_mulVec]
  let Ψ := toU D Φ
  have hΨ : Ψ ∈ TestFn F (m + m) := toU_mem_TestFn D hΦ
  rw [weilFinite, fromU]
  change partialFourierInv m (sl2PolarAct m slSwap (partialFourier m Ψ)) u = _
  rw [← append_splitVec u, partialFourierInv_apply]
  have hact : ∀ z : Fin m → 𝔸ᶠ[𝓞 F, F],
      sl2PolarAct m slSwap (partialFourier m Ψ) (Fin.append (splitVec u).1 z) =
        partialFourier m Ψ (Fin.append (-z) (splitVec u).1) := fun z ↦ by
    rw [sl2PolarAct_apply, hinv_mat]; simp
  simp_rw [hact]
  have hneg : (∫ z : Fin m → 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (dotVec (splitVec u).2 z) : ℂ) *
          partialFourier m Ψ (Fin.append (-z) (splitVec u).1) ∂(muVec F m)) =
      ∫ v₁ : Fin m → 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (-(dotVec (splitVec u).2 v₁)) : ℂ) *
          partialFourier m Ψ (Fin.append v₁ (splitVec u).1) ∂(muVec F m) := by
    rw [← distribHaarChar_neg_one m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v₁ ↦ ?_)
    simp [dotVec_neg_right, neg_neg]
  let H : (Fin m → 𝔸ᶠ[𝓞 F, F]) × (Fin m → 𝔸ᶠ[𝓞 F, F]) → ℂ := fun q ↦
    (finiteAdeleAddChar F (-(dotVec q.1 (splitVec u).2 + dotVec q.2 (splitVec u).1)) : ℂ) *
      Ψ (Fin.append q.1 q.2)
  have hH_pull : ∀ v₁ : Fin m → 𝔸ᶠ[𝓞 F, F],
      (finiteAdeleAddChar F (-(dotVec (splitVec u).2 v₁)) : ℂ) *
          partialFourier m Ψ (Fin.append v₁ (splitVec u).1) =
        ∫ v₂ : Fin m → 𝔸ᶠ[𝓞 F, F], H (v₁, v₂) ∂(muVec F m) := fun v₁ ↦ by
    dsimp [partialFourier]
    rw [splitVec_append, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v₂ ↦ ?_)
    dsimp [H]
    rw [dotVec_comm (splitVec u).2 v₁, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have hH_comp : (fun w : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦ H (splitVec w)) =
      fun w ↦ (finiteAdeleAddChar F (-(B_mat D.G (D.U_adelic_GL_A.val.mulVec w) x)) : ℂ) *
        Ψ w := by
    refine funext fun w ↦ ?_
    dsimp [H]
    have hB := B_mulVec_U_append D (splitVec w).1 (splitVec w).2 (splitVec u).1 (splitVec u).2
    rw [append_splitVec w, append_splitVec u, hux] at hB
    rw [hB, append_splitVec w]
  have hH_test : (fun w : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦ H (splitVec w)) ∈ TestFn F (m + m) := by
    rw [hH_comp]
    have hcont : Continuous (fun w : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦
        -(B_mat D.G (D.U_adelic_GL_A.val.mulVec w) x)) := by
      dsimp [B_mat, Matrix.mulVec, dotProduct]; fun_prop
    have hχ : IsLocallyConstant (fun w : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦
        (finiteAdeleAddChar F (-(B_mat D.G (D.U_adelic_GL_A.val.mulVec w) x)) : ℂ)) :=
      Theta.isLocallyConstant_finiteAdeleAddChar.comp_continuous hcont
    rw [mem_TestFn_iff] at hΨ ⊢
    exact ⟨hχ.mul hΨ.1, hΨ.2.mul_left⟩
  have hH_int : Integrable H ((muVec F m).prod (muVec F m)) := by
    have hcomp : (fun q : (Fin m → 𝔸ᶠ[𝓞 F, F]) × (Fin m → 𝔸ᶠ[𝓞 F, F]) ↦
        H (splitVec (Fin.append q.1 q.2))) = H := funext fun q ↦ by rw [splitVec_append]
    rw [← hcomp]
    exact ((measurePreserving_append m).integrable_comp_emb
      (appendHomeomorph m).measurableEmbedding).mpr (TestFn.integrable hH_test)
  rw [hneg]
  simp_rw [hH_pull]
  rw [← integral_prod H hH_int]
  have hjoin_eq : (∫ q : (Fin m → 𝔸ᶠ[𝓞 F, F]) × (Fin m → 𝔸ᶠ[𝓞 F, F]), H q
        ∂((muVec F m).prod (muVec F m))) =
      ∫ w : Fin (m + m) → 𝔸ᶠ[𝓞 F, F], H (splitVec w) ∂(muVec F (m + m)) := by
    rw [← (measurePreserving_append m).integral_comp (appendHomeomorph m).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only; rw [splitVec_append]
  rw [hjoin_eq, hH_comp]
  have hU_mp := measurePreserving_mulVec_GL_integral D.U_adelic
  have hU_emb : MeasurableEmbedding (fun y : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦
      D.U_adelic_GL_A.val.mulVec y) :=
    (mulVecHomeomorph D.U_adelic_GL_A).toHomeomorph.measurableEmbedding
  have hU_int := hU_mp.integral_comp hU_emb
    (g := fun y : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (-(B_mat D.G y x)) : ℂ) * Φ y)
  dsimp [Ψ, toU] at hU_int ⊢
  congr 1

/-- Stabilization of `1_{L_{t,f}}` by congruence-type subgroups of `SL₂(𝔸ᶠ)`. -/
theorem weilFinite_stabilize_L_adelic (D : ThetaLatticeData m p F)
    (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg00 : g.1 0 0 ∈ integralAdeles (𝓞 F) F)
    (hg01 : g.1 0 1 ∈ finiteAdelicIdeal ((Units.mk0
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) * t⁻¹))
    (hg10 : g.1 1 0 ∈ finiteAdelicIdeal (((Units.mk0
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) * t⁻¹)⁻¹))
    (hg11 : g.1 1 1 ∈ integralAdeles (𝓞 F) F) :
    weilFinite D g ((L_adelic D t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1) =
      (L_adelic D t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1 := by
  let diffInv : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  let ϖ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := diffInv * t⁻¹
  let Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
    (L_adelic D t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1
  have hΦ : Φ ∈ TestFn F (m + m) := L_adelic_indicator_mem_TestFn D t
  let a := splitA t
  let b := splitB t
  have h_dual_eq : diffInv * (a * b)⁻¹ = ϖ * a := by
    have hsplit : a ^ 2 * b = t := split_eq t
    have hab : a * b = t * a⁻¹ := by
      calc a * b = a⁻¹ * (a ^ 2 * b) := by rw [sq]; group
        _ = t * a⁻¹ := by rw [hsplit, mul_comm]
    rw [hab, mul_inv_rev, inv_inv]; dsimp [ϖ]; rw [mul_assoc, mul_comm a, ← mul_assoc]
  have htoU : ∀ u₁ u₂ : Fin m → 𝔸ᶠ[𝓞 F, F],
      toU D Φ (Fin.append u₁ u₂) =
        (∏ j : Fin m, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
          (u₁ j)) *
        (∏ j : Fin m, (finiteAdelicIdeal (a * b) : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (u₂ j)) := fun u₁ u₂ ↦ by
    dsimp [toU, Φ]
    have hmem : D.U_adelic_GL_A.val.mulVec (Fin.append u₁ u₂) ∈ L_adelic D t ↔
        (∀ j : Fin m, u₁ j ∈ finiteAdelicIdeal a) ∧
        (∀ j : Fin m, u₂ j ∈ finiteAdelicIdeal (a * b)) := by
      change (∀ j : Fin m, (D.U_adelic_GL_A⁻¹.val.mulVec
          (D.U_adelic_GL_A.val.mulVec (Fin.append u₁ u₂))) (Fin.castAdd m j) ∈
            finiteAdelicIdeal a) ∧
        (∀ j : Fin m, (D.U_adelic_GL_A⁻¹.val.mulVec
          (D.U_adelic_GL_A.val.mulVec (Fin.append u₁ u₂))) (Fin.natAdd m j) ∈
            finiteAdelicIdeal (a * b)) ↔ _
      rw [Matrix.mulVec_mulVec, D.U_adelic_GL_A.inv_mul, Matrix.one_mulVec]
      simp_rw [Fin.append_left, Fin.append_right]
    by_cases hm : D.U_adelic_GL_A.val.mulVec (Fin.append u₁ u₂) ∈ L_adelic D t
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
  let cVol : ℂ := (((finiteAdeleHaar F).real (finiteAdelicIdeal (a * b)) : ℝ) ^ m : ℂ)
  have hpf : ∀ x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F],
      partialFourier m (toU D Φ) x =
        cVol * (∏ j : Fin m, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((splitVec x).1 j)) *
        (∏ j : Fin m, (finiteAdelicIdeal (ϖ * a) : Set 𝔸ᶠ[𝓞 F, F]).indicator
          (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((splitVec x).2 j)) := fun x ↦ by
    dsimp [partialFourier]
    let f₁ : ℂ := ∏ j : Fin m, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator
      (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((splitVec x).1 j)
    let gm : Fin m → 𝔸ᶠ[𝓞 F, F] → ℂ := fun j y ↦
      (finiteAdeleAddChar F (-(y * (splitVec x).2 j)) : ℂ) *
        (finiteAdelicIdeal (a * b) : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) y
    have hfun : (fun u₂ : Fin m → 𝔸ᶠ[𝓞 F, F] ↦
        (finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ) *
          toU D Φ (Fin.append (splitVec x).1 u₂)) =
        fun u₂ ↦ f₁ * ∏ j : Fin m, gm j (u₂ j) := by
      refine funext fun u₂ ↦ ?_
      rw [htoU]
      have hc : (finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ) =
          ∏ j : Fin m, (finiteAdeleAddChar F (-(u₂ j * (splitVec x).2 j)) : ℂ) := by
        dsimp [dotVec]; rw [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod]
        have hcp : ∀ (s : Finset (Fin m)) (χ : Fin m → Circle),
            ((∏ j ∈ s, χ j : Circle) : ℂ) = ∏ j ∈ s, (χ j : ℂ) := fun s χ ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih => simp [Finset.prod_insert hk, Circle.coe_mul, ih]
        exact hcp Finset.univ _
      rw [hc, mul_left_comm _ f₁, ← Finset.prod_mul_distrib]
    rw [hfun, integral_const_mul, integral_muVec_pi_mul gm]
    · have hf_ind : ∀ j : Fin m,
          (∫ y : 𝔸ᶠ[𝓞 F, F], gm j y ∂(finiteAdeleHaar F)) =
            (((finiteAdeleHaar F).real (finiteAdelicIdeal (a * b)) : ℝ) : ℂ) *
              (finiteAdelicIdeal (ϖ * a) : Set 𝔸ᶠ[𝓞 F, F]).indicator
                (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((splitVec x).2 j) := fun j ↦ by
        have hfour := finiteAdeleFourier_indicator_sub (K := F) (a * b) 0 ((splitVec x).2 j)
        rw [finiteAdeleFourier_apply] at hfour
        simp_rw [sub_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_smul,
          Circle.smul_def] at hfour
        change ∫ y, gm j y ∂(finiteAdeleHaar F) =
          (finiteAdelicIdeal (diffInv * (a * b)⁻¹) : Set 𝔸ᶠ[𝓞 F, F]).indicator
            (fun _ ↦ (((finiteAdeleHaar F).real (finiteAdelicIdeal (a * b)) : ℝ) : ℂ))
            ((splitVec x).2 j) at hfour
        rw [hfour, h_dual_eq]
        by_cases hm : (splitVec x).2 j ∈ finiteAdelicIdeal (ϖ * a)
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; simp only [Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
      simp_rw [hf_ind, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp [cVol, f₁]; ring
    · intro j
      have hloc : IsLocallyConstant (gm j) :=
        (Theta.isLocallyConstant_finiteAdeleAddChar.comp_continuous
          (Continuous.neg (continuous_id.mul continuous_const))).mul
          (by simpa only [sub_zero] using
            isLocallyConstant_finiteAdelicIdeal_indicator (a * b) (0 : 𝔸ᶠ[𝓞 F, F]))
      have hcs : HasCompactSupport (gm j) :=
        (HasCompactSupport.of_support_subset_isCompact (Units.isCompact_finiteAdelicIdeal (a * b))
          fun y hy ↦ by_contra fun h ↦ hy (Set.indicator_of_notMem h _)).mul_left
      exact hloc.continuous.integrable_of_hasCompactSupport hcs
  have hact_eq : sl2PolarAct m g (partialFourier m (toU D Φ)) = partialFourier m (toU D Φ) := by
    refine funext fun x ↦ ?_
    rw [← append_splitVec x, sl2PolarAct_apply, hpf, hpf, splitVec_append, splitVec_append]
    have hinv_mat := sl2_inv_entries g
    have h00 : (g⁻¹).1 0 0 ∈ integralAdeles (𝓞 F) F := by rw [hinv_mat]; exact hg11
    have h01 : (g⁻¹).1 0 1 ∈ finiteAdelicIdeal ϖ := by
      rw [hinv_mat]; exact (finiteAdelicIdeal ϖ).neg_mem hg01
    have h10 : (g⁻¹).1 1 0 ∈ finiteAdelicIdeal ϖ⁻¹ := by
      rw [hinv_mat]; exact (finiteAdelicIdeal ϖ⁻¹).neg_mem hg10
    have h11 : (g⁻¹).1 1 1 ∈ integralAdeles (𝓞 F) F := by rw [hinv_mat]; exact hg00
    have hiff : ((∀ j : Fin m, ((g⁻¹).1 0 0 • (splitVec x).1 + (g⁻¹).1 1 0 • (splitVec x).2) j ∈
            finiteAdelicIdeal a) ∧
          (∀ j : Fin m, ((g⁻¹).1 0 1 • (splitVec x).1 + (g⁻¹).1 1 1 • (splitVec x).2) j ∈
            finiteAdelicIdeal (ϖ * a))) ↔
        ((∀ j : Fin m, (splitVec x).1 j ∈ finiteAdelicIdeal a) ∧
          (∀ j : Fin m, (splitVec x).2 j ∈ finiteAdelicIdeal (ϖ * a))) := by
      constructor
      · intro ⟨h1, h2⟩
        let w₁ := (g⁻¹).1 0 0 • (splitVec x).1 + (g⁻¹).1 1 0 • (splitVec x).2
        let w₂ := (g⁻¹).1 0 1 • (splitVec x).1 + (g⁻¹).1 1 1 • (splitVec x).2
        have hw_back : (splitVec x).1 = g.1 0 0 • w₁ + g.1 1 0 • w₂ ∧
            (splitVec x).2 = g.1 0 1 • w₁ + g.1 1 1 • w₂ := by
          have hmul : sl2BlockMat m g.1 * sl2BlockMat m (g⁻¹).1 = 1 := by
            rw [← sl2BlockMat_mul]
            have h : (g⁻¹).1 * g.1 = 1 := by
              have hm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M.1)
                (inv_mul_cancel g)
              simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
                using hm
            rw [h, sl2BlockMat_one]
          have hv := congrArg (fun M : Matrix (Fin (m + m)) (Fin (m + m)) 𝔸ᶠ[𝓞 F, F] ↦
              M.mulVec (Fin.append (splitVec x).1 (splitVec x).2)) hmul
          rw [← Matrix.mulVec_mulVec, sl2BlockMat_mulVec, sl2BlockMat_mulVec,
            Matrix.one_mulVec] at hv
          exact ⟨by simpa [w₁, w₂] using congrArg (fun z ↦ (splitVec z).1) hv.symm,
                 by simpa [w₁, w₂] using congrArg (fun z ↦ (splitVec z).2) hv.symm⟩
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [hw_back.1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          refine (finiteAdelicIdeal a).add_mem
            ((finiteAdelicIdeal a).smul_mem ⟨g.1 0 0, hg00⟩ (h1 j)) ?_
          have hm := mul_mem_finiteAdelicIdeal hg10 (h2 j)
          rwa [← mul_assoc, inv_mul_cancel, one_mul] at hm
        · rw [hw_back.2, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          exact (finiteAdelicIdeal (ϖ * a)).add_mem (mul_mem_finiteAdelicIdeal hg01 (h1 j))
            ((finiteAdelicIdeal (ϖ * a)).smul_mem ⟨g.1 1 1, hg11⟩ (h2 j))
      · intro ⟨h1, h2⟩
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine (finiteAdelicIdeal a).add_mem
            ((finiteAdelicIdeal a).smul_mem ⟨(g⁻¹).1 0 0, h00⟩ (h1 j)) ?_
          have hm := mul_mem_finiteAdelicIdeal h10 (h2 j)
          rwa [← mul_assoc, inv_mul_cancel, one_mul] at hm
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact (finiteAdelicIdeal (ϖ * a)).add_mem (mul_mem_finiteAdelicIdeal h01 (h1 j))
            ((finiteAdelicIdeal (ϖ * a)).smul_mem ⟨(g⁻¹).1 1 1, h11⟩ (h2 j))
    by_cases hx : (∀ j : Fin m, (splitVec x).1 j ∈ finiteAdelicIdeal a) ∧
        (∀ j : Fin m, (splitVec x).2 j ∈ finiteAdelicIdeal (ϖ * a))
    · have hx' := hiff.mpr hx
      simp only [Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx'.1 j) (1 : 𝔸ᶠ[𝓞 F, F] → ℂ),
        Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx'.2 j) (1 : 𝔸ᶠ[𝓞 F, F] → ℂ),
        Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx.1 j) (1 : 𝔸ᶠ[𝓞 F, F] → ℂ),
        Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx.2 j) (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)]
    · have hx' := mt hiff.mp hx
      have h_zero : ∀ {v₁ v₂ : Fin m → 𝔸ᶠ[𝓞 F, F]},
          ¬ ((∀ j : Fin m, v₁ j ∈ finiteAdelicIdeal a) ∧
            (∀ j : Fin m, v₂ j ∈ finiteAdelicIdeal (ϖ * a))) →
          cVol * (∏ j : Fin m, (finiteAdelicIdeal a : Set 𝔸ᶠ[𝓞 F, F]).indicator
              (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (v₁ j)) *
            (∏ j : Fin m, (finiteAdelicIdeal (ϖ * a) : Set 𝔸ᶠ[𝓞 F, F]).indicator
              (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (v₂ j)) = 0 := fun {v₁ v₂} hnot ↦ by
        rcases not_and_or.mp hnot with hv1 | hv2
        · obtain ⟨j, hj⟩ := not_forall.mp hv1
          exact mul_eq_zero_of_left (mul_eq_zero_of_right _
            (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj 1))) _
        · obtain ⟨j, hj⟩ := not_forall.mp hv2
          exact mul_eq_zero_of_right _
            (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj 1))
      rw [h_zero hx', h_zero hx]
  rw [weilFinite, hact_eq, partialFourierInv_partialFourier (toU_mem_TestFn D hΦ), fromU_toU]

end SwapAndStabilizer

end Lib.HilbertModularForms.Silliman.ThetaGeneric
