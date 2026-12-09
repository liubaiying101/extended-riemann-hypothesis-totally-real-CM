module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP07
public import Mathlib.Algebra.Quaternion
import Lib.HilbertModularForms.Analytic.Forms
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
lemma cuspRep_character_parabolic {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) (ψ : Multiplicative (New.ResField v₀) →* ℂˣ)
    {a0 : New.ResField v₀} (ha0 : ψ (Multiplicative.ofAdd a0) ≠ 1)
    {M : GL (Fin 2) (New.ResField v₀)}
    (hnon : ¬ ∃ c : (New.ResField v₀)ˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c)
    (c : (New.ResField v₀)ˣ)
    (hc : (M.val - Matrix.scalar (Fin 2) c.1) ^ 2 = 0) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (indRep (cuspSubgroup (New.ResField v₀)) (cuspChar θ ψ)).character M =
      -(θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom c) : ℂ) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  let G := GL (Fin 2) k
  let N : Matrix (Fin 2) (Fin 2) k := M.val - Matrix.scalar (Fin 2) c.1
  have hN0 : N ≠ 0 := by
    intro h0
    apply hnon
    refine ⟨c, Units.ext ?_⟩
    exact sub_eq_zero.mp h0
  have hcol : ∃ w₀ : Fin 2 → k, N *ᵥ w₀ ≠ 0 := by
    by_contra! hw
    apply hN0
    ext i j
    fin_cases j
    · have h := congrFun (hw ![1, 0]) i
      simpa [Matrix.mulVec, dotProduct] using h
    · have h := congrFun (hw ![0, 1]) i
      simpa [Matrix.mulVec, dotProduct] using h
  obtain ⟨w₀, hw₀⟩ := hcol
  let v₁ : Fin 2 → k := N *ᵥ w₀
  have hNv1 : N *ᵥ v₁ = 0 := by
    dsimp only [v₁]
    rw [Matrix.mulVec_mulVec, ← sq, hc, Matrix.zero_mulVec]
  have hlin : ∀ r s : k, r • v₁ + s • w₀ = 0 → r = 0 ∧ s = 0 := by
    intro r s hrs
    have h1 := congrArg (fun x => N *ᵥ x) hrs
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv1, smul_zero, zero_add,
      Matrix.mulVec_zero] at h1
    have hs : s = 0 := by
      by_contra hs0
      apply hw₀
      have := congrArg (fun x => s⁻¹ • x) h1
      simpa [smul_smul, hs0] using this
    rw [hs, zero_smul, add_zero] at hrs
    have hr : r = 0 := by
      by_contra hr0
      apply hw₀
      have := congrArg (fun x => r⁻¹ • x) hrs
      simpa [smul_smul, hr0] using this
    exact ⟨hr, hs⟩
  let P₀ : Matrix (Fin 2) (Fin 2) k := !![v₁ 0, w₀ 0; v₁ 1, w₀ 1]
  have hP0_det : P₀.det ≠ 0 := by
    intro hdet0
    rw [Matrix.det_fin_two] at hdet0
    dsimp only [P₀] at hdet0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hdet0
    have hrel0 : (-w₀ 0) • v₁ + (v₁ 0) • w₀ = 0 := by
      ext i; fin_cases i
      · simp; ring
      · simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change (-w₀ 0) * v₁ 1 + v₁ 0 * w₀ 1 = 0
        linear_combination hdet0
    have hrel1 : (w₀ 1) • v₁ + (-v₁ 1) • w₀ = 0 := by
      ext i; fin_cases i
      · simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change w₀ 1 * v₁ 0 + (-v₁ 1) * w₀ 0 = 0
        linear_combination hdet0
      · simp; ring
    obtain ⟨hw00, _⟩ := hlin _ _ hrel0
    obtain ⟨hw01, _⟩ := hlin _ _ hrel1
    have hw_zero : w₀ = 0 := by
      ext i; fin_cases i
      · exact neg_eq_zero.mp hw00
      · exact hw01
    exact hw₀ (by rw [hw_zero, Matrix.mulVec_zero])
  let P : G := Matrix.GeneralLinearGroup.mkOfDetNeZero P₀ hP0_det
  let E : Matrix (Fin 2) (Fin 2) k := !![0, 1; 0, 0]
  have hPE : P.val * E = N * P.val := by
    have hPval : P.val = P₀ := rfl
    rw [hPval]
    have hNv1_0 : N 0 0 * v₁ 0 + N 0 1 * v₁ 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hNv1 0
    have hNv1_1 : N 1 0 * v₁ 0 + N 1 1 * v₁ 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hNv1 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [P₀, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · change v₁ 0 * 0 + w₀ 0 * 0 = N 0 0 * v₁ 0 + N 0 1 * v₁ 1
      rw [hNv1_0]; ring
    · simp [v₁, Matrix.mulVec, dotProduct]
    · change v₁ 1 * 0 + w₀ 1 * 0 = N 1 0 * v₁ 0 + N 1 1 * v₁ 1
      rw [hNv1_1]; ring
    · simp [v₁, Matrix.mulVec, dotProduct]
  have hPMP : (P⁻¹ * M * P).val = Matrix.scalar (Fin 2) c.1 + E := by
    have hM_eq : M.val = Matrix.scalar (Fin 2) c.1 + N := (add_sub_cancel _ _).symm
    rw [Units.val_mul, Units.val_mul, hM_eq, mul_add, add_mul]
    have h1 : P⁻¹.val * Matrix.scalar (Fin 2) c.1 * P.val = Matrix.scalar (Fin 2) c.1 :=
      mat2_conj_scalar P c.1
    have h2 : P⁻¹.val * N * P.val = E := by
      rw [mul_assoc, ← hPE, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [h1, h2]
  rw [indRep_character]
  have hreindex : ∑ y : G, (if h : y⁻¹ * M * y ∈ cuspSubgroup k
        then (cuspChar θ ψ ⟨y⁻¹ * M * y, h⟩ : ℂ) else 0) =
      ∑ y : G, (if h : y⁻¹ * (P⁻¹ * M * P) * y ∈ cuspSubgroup k
        then (cuspChar θ ψ ⟨y⁻¹ * (P⁻¹ * M * P) * y, h⟩ : ℂ) else 0) := by
    refine Fintype.sum_equiv (Equiv.mulLeft P⁻¹) _ _ fun y => ?_
    have heq : (P⁻¹ * y)⁻¹ * (P⁻¹ * M * P) * (P⁻¹ * y) = y⁻¹ * M * y := by group
    have hl : (Equiv.mulLeft P⁻¹) y = P⁻¹ * y := rfl
    rw [hl, heq]
  rw [hreindex]
  have hconj_val (y : G) : (y⁻¹ * (P⁻¹ * M * P) * y).val =
      Matrix.scalar (Fin 2) c.1 + (y⁻¹).val * E * y.val := by
    rw [Units.val_mul, Units.val_mul, hPMP, mul_add, add_mul, mat2_conj_scalar y c.1]
  have hy_inv_eq (y : G) : (y⁻¹).val = (y.det.1)⁻¹ • y.val.adjugate := by
    have h1 : (y⁻¹).val = y.val⁻¹ := (Matrix.inv_eq_right_inv (Units.mul_inv y)).symm
    rw [h1, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.GeneralLinearGroup.val_det_apply]
  have hconj_entries (y : G) :
      (y⁻¹ * (P⁻¹ * M * P) * y).val 1 0 = -(y.det.1)⁻¹ * (y.val 1 0) ^ 2 ∧
      (y⁻¹ * (P⁻¹ * M * P) * y).val 0 0 = c.1 + (y.det.1)⁻¹ * (y.val 1 1 * y.val 1 0) ∧
      (y⁻¹ * (P⁻¹ * M * P) * y).val 1 1 = c.1 - (y.det.1)⁻¹ * (y.val 1 0 * y.val 1 1) ∧
      (y⁻¹ * (P⁻¹ * M * P) * y).val 0 1 = (y.det.1)⁻¹ * (y.val 1 1) ^ 2 := by
    rw [hconj_val, hy_inv_eq]
    have hentry (i j : Fin 2) :
        (Matrix.scalar (Fin 2) c.1 + (y.det.1)⁻¹ • y.val.adjugate * E * y.val) i j =
          Matrix.scalar (Fin 2) c.1 i j + (y.det.1)⁻¹ * (y.val.adjugate * E * y.val) i j := by
      simp [Matrix.smul_apply]
    rw [hentry 1 0, hentry 0 0, hentry 1 1, hentry 0 1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
          Fin.isValue, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, E]
        ring
  have hmem_iff (y : G) : y⁻¹ * (P⁻¹ * M * P) * y ∈ cuspSubgroup k ↔ y.val 1 0 = 0 := by
    constructor
    · intro hy
      obtain ⟨h10, _⟩ := hy
      rw [(hconj_entries y).1, neg_mul, neg_eq_zero, mul_eq_zero] at h10
      rcases h10 with hd | hy10
      · exact absurd (inv_eq_zero.mp hd) y.det.ne_zero
      · exact sq_eq_zero_iff.mp hy10
    · intro hy10
      refine ⟨?_, ?_⟩
      · change (y⁻¹ * (P⁻¹ * M * P) * y).val 1 0 = 0
        rw [(hconj_entries y).1, hy10]; ring
      · change (y⁻¹ * (P⁻¹ * M * P) * y).val 0 0 = (y⁻¹ * (P⁻¹ * M * P) * y).val 1 1
        rw [(hconj_entries y).2.1, (hconj_entries y).2.2.1, hy10]; ring
  let B_sub : Finset G := Finset.univ.filter fun y : G => y.val 1 0 = 0
  have hsum_filter : ∑ y : G, (if h : y⁻¹ * (P⁻¹ * M * P) * y ∈ cuspSubgroup k
        then (cuspChar θ ψ ⟨y⁻¹ * (P⁻¹ * M * P) * y, h⟩ : ℂ) else 0) =
      ∑ y : B_sub, (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
        (ψ (Multiplicative.ofAdd (y.1.val 1 1 / (y.1.val 0 0 * c.1))) : ℂ) := by
    have hite : ∑ y : G, (if h : y⁻¹ * (P⁻¹ * M * P) * y ∈ cuspSubgroup k
          then (cuspChar θ ψ ⟨y⁻¹ * (P⁻¹ * M * P) * y, h⟩ : ℂ) else 0) =
        ∑ y : G, (if y.val 1 0 = 0 then (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
          (ψ (Multiplicative.ofAdd (y.val 1 1 / (y.val 0 0 * c.1))) : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy10 : y.val 1 0 = 0
      · have hym : y⁻¹ * (P⁻¹ * M * P) * y ∈ cuspSubgroup k := (hmem_iff y).mpr hy10
        simp only [hym, ↓reduceDIte, hy10, ↓reduceIte, cuspChar, MonoidHom.coe_mk, OneHom.coe_mk,
          Units.val_mul]
        have h00_eq : (y⁻¹ * (P⁻¹ * M * P) * y).val 0 0 = c.1 := by
          rw [(hconj_entries y).2.1, hy10]; ring
        have hdet_eq : (y.det.1) = y.val 0 0 * y.val 1 1 := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hy10]; ring
        have hy00 : y.val 0 0 ≠ 0 := fun h0 => y.det.ne_zero (by rw [hdet_eq, h0, zero_mul])
        have hy11 : y.val 1 1 ≠ 0 := fun h0 => y.det.ne_zero (by rw [hdet_eq, h0, mul_zero])
        have h01_eq : (y⁻¹ * (P⁻¹ * M * P) * y).val 0 1 /
            (y⁻¹ * (P⁻¹ * M * P) * y).val 0 0 = y.val 1 1 / (y.val 0 0 * c.1) := by
          rw [(hconj_entries y).2.2.2, h00_eq, hdet_eq]
          field_simp [hy00, hy11, c.ne_zero]
        have hc_eq : Units.mk0 ((y⁻¹ * (P⁻¹ * M * P) * y).val 0 0)
            (cuspSubgroup_diag_ne_zero hym) = c := Units.ext h00_eq
        rw [hc_eq, h01_eq]
      · have hym : y⁻¹ * (P⁻¹ * M * P) * y ∉ cuspSubgroup k := fun h => hy10 ((hmem_iff y).mp h)
        simp only [hym, ↓reduceDIte, hy10, ↓reduceIte]
    rw [hite, ← Finset.sum_filter (p := fun y : G => y.val 1 0 = 0), ← Finset.sum_coe_sort B_sub]
  let eB : (kˣ × k) × kˣ ≃ B_sub :=
    { toFun := fun ⟨⟨a, b⟩, d⟩ =>
        ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a.1, b; 0, d.1]
          (by rw [Matrix.det_fin_two]; simp [mul_ne_zero a.ne_zero d.ne_zero]),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      invFun := fun y =>
        let hy10 : y.1.val 1 0 = 0 := (Finset.mem_filter.mp y.2).2
        let hdet : y.1.val 0 0 * y.1.val 1 1 = y.1.det.1 := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hy10]; ring
        have ha : y.1.val 0 0 ≠ 0 := fun h0 => y.1.det.ne_zero (by rw [← hdet, h0, zero_mul])
        have hd : y.1.val 1 1 ≠ 0 := fun h0 => y.1.det.ne_zero (by rw [← hdet, h0, mul_zero])
        ((Units.mk0 (y.1.val 0 0) ha, y.1.val 0 1), Units.mk0 (y.1.val 1 1) hd)
      left_inv := fun ⟨⟨a, b⟩, d⟩ => Prod.ext (Prod.ext (Units.ext rfl) rfl) (Units.ext rfl)
      right_inv := fun y => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        have hy10 : y.1.val 1 0 = 0 := (Finset.mem_filter.mp y.2).2
        fin_cases i <;> fin_cases j <;> simp [hy10] }
  have heB_sum : ∑ y : B_sub, (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
        (ψ (Multiplicative.ofAdd (y.1.val 1 1 / (y.1.val 0 0 * c.1))) : ℂ) =
      ∑ p : kˣ × k, ∑ d : kˣ, (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
        (ψ (Multiplicative.ofAdd (d.1 / (p.1.1 * c.1))) : ℂ) := by
    trans ∑ p : (kˣ × k) × kˣ, (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
        (ψ (Multiplicative.ofAdd (p.2.1 / (p.1.1.1 * c.1))) : ℂ)
    · exact (Fintype.sum_equiv eB _ _ fun ⟨⟨a, b⟩, d⟩ => rfl).symm
    · exact Fintype.sum_prod_type _
  rw [hsum_filter, heB_sum]
  have hinner (p : kˣ × k) :
      ∑ d : kˣ, (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) *
        (ψ (Multiplicative.ofAdd (d.1 / (p.1.1 * c.1))) : ℂ) =
      -(θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) := by
    rw [← Finset.mul_sum]
    have hre : ∑ d : kˣ, (ψ (Multiplicative.ofAdd (d.1 / (p.1.1 * c.1))) : ℂ) =
        ∑ u : kˣ, (ψ (Multiplicative.ofAdd u.1) : ℂ) := by
      refine Fintype.sum_equiv (Equiv.mulRight (p.1 * c)⁻¹) _ _ fun d => ?_
      change _ = (ψ (Multiplicative.ofAdd (d.1 * (p.1 * c)⁻¹.1)) : ℂ)
      rw [Units.val_inv_eq_inv_val, Units.val_mul, ← div_eq_mul_inv]
    rw [hre, sum_units_nontrivial_addChar ψ ha0, mul_neg_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
  have hcard_H : (Nat.card (cuspSubgroup k) : ℂ) =
      ((Fintype.card kˣ * Fintype.card k : ℕ) : ℂ) := by
    rw [cuspSubgroup_card, mul_comm]
  have hH_ne : ((Fintype.card kˣ * Fintype.card k : ℕ) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card kˣ * Fintype.card k := mul_pos Fintype.card_pos Fintype.card_pos
    exact Nat.cast_ne_zero.mpr this.ne'
  dsimp only [k] at hcard_H hH_ne ⊢
  rw [hcard_H, ← mul_assoc, inv_mul_cancel₀ hH_ne, one_mul]

omit [NumberField.IsTotallyReal F] in
lemma cuspRep_character_zero_of_no_double_root {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) (ψ : Multiplicative (New.ResField v₀) →* ℂˣ)
    {M : GL (Fin 2) (New.ResField v₀)}
    (hno : ∀ c : (New.ResField v₀)ˣ,
      (M.val - Matrix.scalar (Fin 2) c.1) ^ 2 ≠ 0) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (indRep (cuspSubgroup (New.ResField v₀)) (cuspChar θ ψ)).character M = 0 := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  rw [indRep_character]
  have hnone : ∀ y : GL (Fin 2) k, y⁻¹ * M * y ∉ cuspSubgroup k := by
    intro y hy
    let c := Units.mk0 ((y⁻¹ * M * y).val 0 0) (cuspSubgroup_diag_ne_zero hy)
    have hconj : ((y⁻¹ * M * y).val - Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
      have htri : (y⁻¹ * M * y).val - Matrix.scalar (Fin 2) c.1 =
          !![0, (y⁻¹ * M * y).val 0 1; 0, 0] := by
        ext i j
        fin_cases i <;> fin_cases j
        · simp [c]
        · simp [Matrix.scalar_apply]
        · change (y⁻¹ * M * y).val 1 0 - 0 = 0
          rw [sub_zero]; exact hy.1
        · change (y⁻¹ * M * y).val 1 1 - c.1 = 0
          exact sub_eq_zero.mpr hy.2.symm
      rw [htri, sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have heq : (y⁻¹ * M * y).val - Matrix.scalar (Fin 2) c.1 =
        (y⁻¹).val * (M.val - Matrix.scalar (Fin 2) c.1) * y.val := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mat2_conj_scalar y c.1]
    have hsq : (y⁻¹).val * (M.val - Matrix.scalar (Fin 2) c.1) ^ 2 * y.val = 0 := by
      let N₁ := M.val - Matrix.scalar (Fin 2) c.1
      have hsq_eq : ((y⁻¹).val * N₁ * y.val) * ((y⁻¹).val * N₁ * y.val) =
          (y⁻¹).val * (N₁ * N₁) * y.val := by
        calc ((y⁻¹).val * N₁ * y.val) * ((y⁻¹).val * N₁ * y.val)
            = (y⁻¹).val * N₁ * (y.val * (y⁻¹).val) * N₁ * y.val := by simp only [mul_assoc]
          _ = (y⁻¹).val * N₁ * 1 * N₁ * y.val := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = (y⁻¹).val * (N₁ * N₁) * y.val := by simp only [mul_one, mul_assoc]
      rw [sq, ← hsq_eq, ← heq, ← sq]
      exact hconj
    have hM0 : (M.val - Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
      have := congrArg (fun X => y.val * X * (y⁻¹).val) hsq
      rw [mul_zero, zero_mul] at this
      calc (M.val - Matrix.scalar (Fin 2) c.1) ^ 2
          = (y.val * (y⁻¹).val) * (M.val - Matrix.scalar (Fin 2) c.1) ^ 2 *
              (y.val * (y⁻¹).val) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one]
        _ = y.val * ((y⁻¹).val * (M.val - Matrix.scalar (Fin 2) c.1) ^ 2 * y.val) *
              (y⁻¹).val := by simp only [mul_assoc]
        _ = 0 := this
    exact hno c hM0
  have hsum0 : ∑ y : GL (Fin 2) k, (if h : y⁻¹ * M * y ∈ cuspSubgroup k
      then (cuspChar θ ψ ⟨y⁻¹ * M * y, h⟩ : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun y _ => by simp [hnone y]
  rw [hsum0, mul_zero]

omit [NumberField.IsTotallyReal F] in
lemma mat2_cayley_hamilton {k : Type} [Field k] (A : Matrix (Fin 2) (Fin 2) k) :
    A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

omit [NumberField.IsTotallyReal F] in
lemma k2_exists_non_base (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2) :
    ∃ α : K₂, α ∉ Set.range (algebraMap (New.ResField v₀) K₂) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : FiniteDimensional k K₂ := .of_finrank_pos (hdeg ▸ Nat.zero_lt_two)
  let B := Module.finBasisOfFinrankEq k K₂ hdeg
  by_contra! h
  have hle : (⊤ : Submodule k K₂) ≤ Submodule.span k {(1 : K₂)} := by
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := h (B i)
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  have hle_rank : Module.finrank k K₂ ≤ Module.finrank k (Submodule.span k {(1 : K₂)}) := by
    simpa using Submodule.finrank_mono hle
  rw [finrank_span_singleton (one_ne_zero : (1 : K₂) ≠ 0)] at hle_rank
  have hdeg' : Module.finrank k K₂ = 2 := hdeg
  omega

noncomputable def k2QuadBasis (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (α : K₂) (hα : α ∉ Set.range (algebraMap (New.ResField v₀) K₂)) :
    Module.Basis (Fin 2) (New.ResField v₀) K₂ := by
  let k := New.ResField v₀
  have : FiniteDimensional k K₂ := .of_finrank_pos (hdeg ▸ Nat.zero_lt_two)
  let v : Fin 2 → K₂ := ![1, α]
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 • (1 : K₂) + c 1 • α = 0 := by
      simpa [v, Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hα
      refine ⟨-(c 0) / c 1, ?_⟩
      rw [← Algebra.algebraMap_eq_smul_one, Algebra.smul_def] at h0
      have h1' : algebraMap (New.ResField v₀) K₂ (c 1) ≠ 0 := (map_ne_zero _).mpr h1
      change algebraMap (New.ResField v₀) K₂ (-(c 0) / c 1) = α
      rw [map_div₀, map_neg, div_eq_iff h1']
      linear_combination -h0
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one,
        ← RingHom.map_zero (algebraMap k K₂)] at h0
      exact (algebraMap k K₂).injective h0
    fin_cases i <;> assumption
  refine Module.Basis.mk hli ?_
  have htop : Submodule.span k (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdeg]
  exact htop.ge

noncomputable def k2AlgHom_basis (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2) :
    Module.Basis (Fin 2) (New.ResField v₀) K₂ :=
  have : FiniteDimensional (New.ResField v₀) K₂ := .of_finrank_pos (hdeg ▸ Nat.zero_lt_two)
  Module.finBasisOfFinrankEq (New.ResField v₀) K₂ hdeg

noncomputable def k2AlgHom (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2) :
    K₂ →ₐ[New.ResField v₀] Matrix (Fin 2) (Fin 2) (New.ResField v₀) :=
  let k := New.ResField v₀
  let B := k2AlgHom_basis v₀ K₂ hdeg
  (LinearMap.toMatrixAlgEquiv B).toAlgHom.comp (Algebra.lmul k K₂)

omit [NumberField.IsTotallyReal F] in
lemma k2AlgHom_injective (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2) :
    Function.Injective (k2AlgHom v₀ K₂ hdeg) :=
  (k2AlgHom v₀ K₂ hdeg).toRingHom.injective

end Lib.HilbertGalois.LCO
