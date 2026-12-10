module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP03
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP05Aux1
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_norm_sq_sum (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (θ : K₂ˣ →* ℂˣ) (hreg : IsRegularDepth0Char v₀ K₂ θ) :
    ∑' M : GL (Fin 2) (New.ResField v₀),
        depth0CuspidalChar v₀ K₂ θ M * depth0CuspidalChar v₀ K₂ θ M⁻¹ =
      (Nat.card (GL (Fin 2) (New.ResField v₀)) : ℂ) := by
  let k := New.ResField v₀
  let G := GL (Fin 2) k
  have hdim : Module.finrank k K₂ = 2 := hreg.1
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  have : Module.Finite k K₂ := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Finite K₂ := Module.finite_of_finite k
  have : Fintype K₂ := Fintype.ofFinite K₂
  have : Fintype G := Fintype.ofFinite G
  rw [tsum_fintype]
  let q : ℕ := v₀.q
  have hq_gt : 1 < q := v₀.one_lt_q
  have hcard_k : Fintype.card k = q := by
    rw [← Nat.card_eq_fintype_card]; exact New.card_ResField v₀
  have hcard_k_units : Fintype.card kˣ = q - 1 := by rw [Fintype.card_units, hcard_k]
  have hcard_K2 : Fintype.card K₂ = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k), hdim,
      New.card_ResField v₀]
  have hcard_K2_units : Fintype.card K₂ˣ = q ^ 2 - 1 := by rw [Fintype.card_units, hcard_K2]
  let S₀ : Finset G := Finset.univ.filter fun M =>
    ∃ c : kˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c
  let S₁ : Finset G := Finset.univ.filter fun M =>
    M ∉ S₀ ∧ ∃ c : kˣ, ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0
  let S₂ : Finset G := Finset.univ.filter fun M =>
    M ∉ S₀ ∧ M ∉ S₁ ∧ ∃ a b : kˣ, a ≠ b ∧
      (M : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 ∧ (M.det : k) = a.1 * b.1
  let S₃ : Finset G := Finset.univ.filter fun M => M ∉ S₀ ∧ M ∉ S₁ ∧ M ∉ S₂
  let f : G → ℂ := fun M => depth0CuspidalChar v₀ K₂ θ M * depth0CuspidalChar v₀ K₂ θ M⁻¹
  have h_part : ∑ M : G, f M =
      (∑ M ∈ S₀, f M) + (∑ M ∈ S₁, f M) + (∑ M ∈ S₂, f M) + (∑ M ∈ S₃, f M) := by
    have h0123 : Finset.univ = S₀ ∪ (S₁ ∪ (S₂ ∪ S₃)) := by
      ext M
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      simp only [Finset.mem_univ, true_iff]
      by_cases h0 : M ∈ S₀
      · exact Or.inl h0
      · by_cases h1 : M ∈ S₁
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : M ∈ S₂
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, h2⟩)))
    have hd0 : Disjoint S₀ (S₁ ∪ (S₂ ∪ S₃)) := by
      rw [Finset.disjoint_left]; intro M hM0 hM
      rcases Finset.mem_union.mp hM with h1 | h23
      · exact (Finset.mem_filter.mp h1).2.1 hM0
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · exact (Finset.mem_filter.mp h2).2.1 hM0
        · exact (Finset.mem_filter.mp h3).2.1 hM0
    have hd1 : Disjoint S₁ (S₂ ∪ S₃) := by
      rw [Finset.disjoint_left]; intro M hM1 hM
      rcases Finset.mem_union.mp hM with h2 | h3
      · exact (Finset.mem_filter.mp h2).2.2.1 hM1
      · exact (Finset.mem_filter.mp h3).2.2.1 hM1
    have hd2 : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]; intro M hM2 hM3
      exact (Finset.mem_filter.mp hM3).2.2.2 hM2
    rw [h0123, Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2]; ring
  -- Sum over S₀
  have h_sum0 : ∑ M ∈ S₀, f M = ((q : ℂ) - 1) ^ 3 := by
    have hS₀_eq : S₀ = Finset.univ.image (Matrix.GeneralLinearGroup.scalar (Fin 2) : kˣ → G) := by
      ext M
      simp only [S₀, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact exists_congr fun c => eq_comm
    have hinj : Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) : kˣ → G) := by
      intro c₁ c₂ h
      exact Units.ext (by
        have := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 0 0) h
        simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using this)
    rw [hS₀_eq, Finset.sum_image (fun c₁ _ c₂ _ h => hinj h)]
    have hterm : ∀ c : kˣ, f (Matrix.GeneralLinearGroup.scalar (Fin 2) c) = ((q : ℂ) - 1) ^ 2 := by
      intro c
      have hinv : (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ =
          Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ := by
        ext i j; simp [Matrix.GeneralLinearGroup.scalar]
      dsimp [f]
      rw [hinv, depth0CuspidalChar_scalar, depth0CuspidalChar_scalar, map_inv, map_inv,
        Units.val_inv_eq_inv_val]
      have hmul : (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
          ((θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Units.ne_zero _)
      calc (((q : ℂ) - 1) * (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ)) *
            (((q : ℂ) - 1) * ((θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ)⁻¹))
          = ((q : ℂ) - 1) ^ 2 * ((θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
              ((θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ)⁻¹)) := by ring
        _ = ((q : ℂ) - 1) ^ 2 := by rw [hmul, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, hcard_k_units, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
  -- Sum over S₁
  have h_sum1 : ∑ M ∈ S₁, f M = ((q : ℂ) - 1) ^ 2 * ((q : ℂ) + 1) := by
    let P₁ := kˣ × (kˣ ⊕ (k × kˣ))
    let φ₁ : P₁ → G := fun
      | (c, Sum.inl b) => Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.scalar (Fin 2) c.1 + !![0, b.1; 0, 0]) (by
            rw [Matrix.det_fin_two]; simp [Matrix.scalar_apply, c.ne_zero])
      | (c, Sum.inr (a, e)) => Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.scalar (Fin 2) c.1 + !![a, -(a ^ 2 / e.1); e.1, -a]) (by
            rw [Matrix.det_fin_two]; simp only [Matrix.add_apply, Matrix.scalar_apply,
              Matrix.diagonal_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            have he0 : e.1 ≠ 0 := e.ne_zero
            calc (c.1 + a) * (c.1 + -a) - (0 + -(a ^ 2 / e.1)) * (0 + e.1)
                = c.1 ^ 2 - (a ^ 2 - (a ^ 2 / e.1) * e.1) := by ring
              _ = c.1 ^ 2 := by rw [div_mul_cancel₀ _ he0, sub_self, sub_zero]
              _ ≠ 0 := pow_ne_zero 2 c.ne_zero)
    have hφ₁_mem : ∀ p : P₁, φ₁ p ∈ S₁ := by
      rintro ⟨c, ⟨b⟩ | ⟨a, e⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ⟨c, ?_⟩⟩
        · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          intro d hd
          have h01 := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 0 1) hd
          simp [φ₁, Matrix.GeneralLinearGroup.scalar] at h01
        · have hsub : (((φ₁ (c, Sum.inl b) : G) : Matrix (Fin 2) (Fin 2) k) -
              Matrix.scalar (Fin 2) c.1) = !![0, b.1; 0, 0] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [φ₁]
          rw [hsub, sq]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ⟨c, ?_⟩⟩
        · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          intro d hd
          have h10 := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 1 0) hd
          simp [φ₁, Matrix.GeneralLinearGroup.scalar] at h10
        · have hsub : (((φ₁ (c, Sum.inr (a, e)) : G) : Matrix (Fin 2) (Fin 2) k) -
              Matrix.scalar (Fin 2) c.1) = !![a, -(a ^ 2 / e.1); e.1, -a] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [φ₁]
          rw [hsub, sq]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [e.ne_zero] <;> ring
    have hφ₁_inj : Function.Injective φ₁ := by
      rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ heq
      have hc_eq : c₁ = c₂ := by
        have hnilp : ∀ (c : kˣ) (x : kˣ ⊕ (k × kˣ)),
            ((φ₁ (c, x) : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
          intro c x
          rcases x with b | ⟨a, e⟩
          · have hs : ((φ₁ (c, Sum.inl b) : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) =
                !![0, b.1; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [φ₁]
            rw [hs, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          · have hs : ((φ₁ (c, Sum.inr (a, e)) : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) =
                !![a, -(a ^ 2 / e.1); e.1, -a] := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [φ₁]
            rw [hs, sq]; ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [e.ne_zero] <;> ring
        exact Units.ext (mat2_parabolic_unique_c (φ₁ (c₁, x₁) : Matrix (Fin 2) (Fin 2) k)
          (hnilp c₁ x₁) (heq ▸ hnilp c₂ x₂))
      subst hc_eq
      rcases x₁ with b₁ | ⟨a₁, e₁⟩ <;> rcases x₂ with b₂ | ⟨a₂, e₂⟩
      · have h01 := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 0 1) heq
        have hb : b₁ = b₂ := Units.ext (by simpa [φ₁] using h01)
        rw [hb]
      · exfalso
        have h10 := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 1 0) heq
        have he0 : e₂.1 = 0 := by simpa [φ₁] using h10.symm
        exact e₂.ne_zero he0
      · exfalso
        have h10 := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 1 0) heq
        have he0 : e₁.1 = 0 := by simp [φ₁] at h10
        exact e₁.ne_zero he0
      · have h00 := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 0 0) heq
        have h10 := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 1 0) heq
        have ha : a₁ = a₂ := by simpa [φ₁] using h00
        have he : e₁ = e₂ := Units.ext (by simp [φ₁] at h10; exact h10)
        rw [ha, he]
    have hS₁_eq : S₁ = Finset.univ.image φ₁ := by
      ext M; constructor
      · intro hM
        rw [Finset.mem_filter] at hM
        obtain ⟨-, hnot_sc, c, hc⟩ := hM
        let N : Matrix (Fin 2) (Fin 2) k := (M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1
        obtain ⟨htrN, _⟩ := mat2_nilpotent_trace_det N hc
        have hc_sq : N * N = 0 := by simpa [N, sq] using hc
        have hN00 : N 0 0 * N 0 0 + N 0 1 * N 1 0 = 0 := by
          have := congr_fun (congr_fun hc_sq 0) 0
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        have hN11 : N 0 1 * N 1 0 + N 1 1 * N 1 1 = 0 := by
          have := congr_fun (congr_fun hc_sq 1) 1
          simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (N 1 0) (N 0 1)] using this
        have hN11_eq : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right (by
          simpa [Matrix.trace, Fin.sum_univ_two] using htrN)
        rw [Finset.mem_image]
        by_cases h10 : N 1 0 = 0
        · have hN00' : N 0 0 * N 0 0 = 0 := by simpa [h10] using hN00
          have hN11' : N 1 1 * N 1 1 = 0 := by simpa [h10] using hN11
          have h00 := mul_self_eq_zero.mp hN00'
          have h11 := mul_self_eq_zero.mp hN11'
          have hM00 : M.val 0 0 = c.1 := sub_eq_zero.mp (by simpa [N, Matrix.scalar_apply] using h00)
          have hM10 : M.val 1 0 = 0 := by simpa [N, Matrix.scalar_apply] using h10
          have hM11 : M.val 1 1 = c.1 := sub_eq_zero.mp (by simpa [N, Matrix.scalar_apply] using h11)
          have h01_ne : N 0 1 ≠ 0 := by
            intro h01
            apply hnot_sc
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, c, ?_⟩
            apply Units.ext; ext i j; fin_cases i <;> fin_cases j
            · exact hM00
            · simpa [N, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using h01
            · simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using hM10
            · exact hM11
          refine ⟨(c, Sum.inl (Units.mk0 (N 0 1) h01_ne)), Finset.mem_univ _, ?_⟩
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j
          · simp [φ₁, Matrix.scalar_apply, hM00]
          · simp [φ₁, N, Matrix.scalar_apply]
          · simp [φ₁, Matrix.scalar_apply, hM10]
          · simp [φ₁, Matrix.scalar_apply, hM11]
        · have h01_eq : N 0 1 = -(N 0 0 ^ 2 / N 1 0) := by
            have h' : N 0 1 * N 1 0 = -(N 0 0 ^ 2) := by linear_combination hN00
            field_simp [h10]; linear_combination h'
          have hM01 : N 0 1 = M.val 0 1 := by simp [N, Matrix.scalar_apply]
          have hM10 : N 1 0 = M.val 1 0 := by simp [N, Matrix.scalar_apply]
          have hM11 : c.1 + N 1 1 = M.val 1 1 := by simp [N, Matrix.scalar_apply]
          refine ⟨(c, Sum.inr (N 0 0, Units.mk0 (N 1 0) h10)), Finset.mem_univ _, ?_⟩
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j
          · simp [φ₁, N, Matrix.scalar_apply]
          · simp [φ₁, Matrix.scalar_apply, ← h01_eq, hM01]
          · simp [φ₁, Matrix.scalar_apply, hM10]
          · simp [φ₁, Matrix.scalar_apply, ← hN11_eq, hM11]
      · intro hM
        rw [Finset.mem_image] at hM
        obtain ⟨p, -, rfl⟩ := hM
        exact hφ₁_mem p
    rw [hS₁_eq, Finset.sum_image (fun p₁ _ p₂ _ h => hφ₁_inj h)]
    have hterm1 : ∀ p : P₁, f (φ₁ p) = 1 := by
      rintro ⟨c, x⟩
      have hnot_sc : φ₁ (c, x) ∉ S₀ := (Finset.mem_filter.mp (hφ₁_mem (c, x))).2.1
      have hnot_sc' : ¬ ∃ d : kˣ, φ₁ (c, x) = Matrix.GeneralLinearGroup.scalar (Fin 2) d := by
        simpa [S₀] using hnot_sc
      have hnilp : (((φ₁ (c, x) : G) : Matrix (Fin 2) (Fin 2) k) -
          Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
        rcases x with b | ⟨a, e⟩
        · have hs : ((φ₁ (c, Sum.inl b) : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) =
              !![0, b.1; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [φ₁]
          rw [hs, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · have hs : ((φ₁ (c, Sum.inr (a, e)) : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) =
              !![a, -(a ^ 2 / e.1); e.1, -a] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [φ₁]
          rw [hs, sq]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [e.ne_zero] <;> ring
      have hval := depth0CuspidalChar_parabolic v₀ K₂ θ hnot_sc' hnilp
      have hinv_val := depth0CuspidalChar_inv v₀ K₂ hdim θ (φ₁ (c, x))
      simp only [f, hinv_val, hval, map_neg, finite_hom_conj_eq_inv]
      have hmul : (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
          ((θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Units.ne_zero _)
      linear_combination hmul
    simp only [hterm1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, hcard_k_units, hcard_k,
      Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring
  -- Sum over S₂
  have h_sum2 : ∑ M ∈ S₂, f M = 0 := by
    refine Finset.sum_eq_zero fun M hM => ?_
    rw [Finset.mem_filter] at hM
    obtain ⟨a, b, hab, htr, hdet⟩ := hM.2.2.2
    simp [f, depth0CuspidalChar_splitReg v₀ K₂ θ hab htr hdet]
  -- Sum over S₃
  have h_sum3 : ∑ M ∈ S₃, f M = (q : ℂ) * ((q : ℂ) - 1) ^ 3 :=
    depth0CuspidalChar_norm_sq_sum_S3 v₀ K₂ θ hreg
  have hcard_G : (Nat.card G : ℂ) = (q : ℂ) * ((q : ℂ) - 1) ^ 2 * ((q : ℂ) + 1) := by
    have hcard_nat : Nat.card G = (q ^ 2 - 1) * (q ^ 2 - q) := by
      rw [Matrix.card_GL_field, Fin.prod_univ_two, hcard_k, Fin.val_zero, Fin.val_one,
        pow_zero, pow_one]
    rw [hcard_nat, Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2),
      Nat.cast_sub (by nlinarith : q ≤ q ^ 2), Nat.cast_pow, Nat.cast_one]
    ring
  rw [h_part, h_sum0, h_sum1, h_sum2, h_sum3, hcard_G]
  ring

end Lib.HilbertGalois.LCO
