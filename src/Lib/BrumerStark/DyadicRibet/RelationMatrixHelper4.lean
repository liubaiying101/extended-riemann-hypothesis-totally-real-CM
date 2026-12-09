module

public import Lib.BrumerStark.DyadicRibet.RelationMatrixDefs
import Lib.BrumerStark.DyadicRibet.RelationMatrixHelper1
import Lib.BrumerStark.DyadicRibet.RelationMatrixHelper2
import Mathlib.Tactic.Lemma

/-!
# Helper part 4 for `RelationMatrix`: BS2 Lemma 7.4 and Abstract Block-Reduction of `matD`
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.RelationMatrixHelper

lemma lemma74_local_eq {S : RibetInput} (A : AugRelData S)
    (pIdx : (v : Fin A.shape.s) × Fin (A.shape.m v)) :
    (S.M (A.placeEquiv pIdx.1).1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 1 1 *
        A.rhoMat (A.shape.colL pIdx) 0 1 =
      (S.M (A.placeEquiv pIdx.1).1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 1 *
        (algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal pIdx) -
          A.rhoMat (A.shape.colL pIdx) 0 0) := by
  let v := (A.placeEquiv pIdx.1).1
  let σ : S.𝒢v v := ⟨A.g (A.shape.colL pIdx), A.hL pIdx⟩
  let Mv : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) := S.M v
  let L : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) :=
    (((S.M v)⁻¹ * S.ρ σ * S.M v : GL (Fin 2) (FractionRing S.𝕋)) : Matrix _ _ _)
  have hloc := S.hloc v σ
  have hconj : (S.ρ σ : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) * Mv = Mv * L := by
    have hgl : S.M v * ((S.M v)⁻¹ * S.ρ σ * S.M v) = S.ρ σ * S.M v := by
      simp [mul_assoc]
    exact (congrArg (fun x : GL (Fin 2) (FractionRing S.𝕋) ↦
      (x : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) hgl).symm
  let c : S.𝕋 := ((S.ψ σ : S.𝕋ˣ) : S.𝕋)
  have hconj' : A.rhoMat (A.shape.colL pIdx) * Mv = Mv * (L - c • 1) := by
    rw [AugRelData.rhoMat, ribetDeltaGen, sub_mul, mul_sub, hconj, Algebra.smul_mul_assoc,
      one_mul, Algebra.mul_smul_comm, mul_one]
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) ↦ M 0 1) hconj'
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.isValue, Fin.zero_ne_one, ↓reduceIte, smul_zero, sub_zero] at h01
  have hc1 : c • (1 : FractionRing S.𝕋) = algebraMap S.𝕋 (FractionRing S.𝕋) c := by
    rw [Algebra.smul_def, mul_one]
  have hL01 : L 0 1 = 0 := hloc.2.1
  have hL11 : L 1 1 = algebraMap S.𝕋 (FractionRing S.𝕋) ((S.ξ v σ : S.𝕋ˣ) : S.𝕋) := hloc.2.2
  rw [hL01, hL11, hc1] at h01
  have hx : algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal pIdx) =
      algebraMap S.𝕋 (FractionRing S.𝕋) ((S.ξ v σ : S.𝕋ˣ) : S.𝕋) -
        algebraMap S.𝕋 (FractionRing S.𝕋) c := by
    simp [AugRelData.xVal, v, σ, c]
  rw [hx]
  linear_combination h01

theorem lemma74_det_matD'_eq_zero_aux (S : RibetInput) (hM0 : S.M S.v₀ = 1) (A : AugRelData S) :
    A.matD'.det = 0 := by
  classical
  refine eq_zero_of_forall_fracToAtPrime fun p _ hp ↦ ?_
  let _ : Field (Localization.AtPrime p) := fieldAtPrime p hp
  let φ : FractionRing S.𝕋 →+* Localization.AtPrime p := fracToAtPrime p hp
  change φ A.matD'.det = 0
  rw [RingHom.map_det]
  by_cases hD : ∃ v : Fin A.shape.s,
      φ ((S.M (A.placeEquiv v).1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 1 1) = 0
  · obtain ⟨v, hv⟩ := hD
    let Mv : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) := S.M (A.placeEquiv v).1
    have hdet_ne : (φ.mapMatrix Mv).det ≠ 0 := by
      have h1 : (Mv * ((S.M (A.placeEquiv v).1)⁻¹ : GL (Fin 2) (FractionRing S.𝕋))).det = 1 := by
        have hm : Mv * (((S.M (A.placeEquiv v).1)⁻¹ : GL (Fin 2) (FractionRing S.𝕋)) :
            Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) = 1 :=
          (S.M (A.placeEquiv v).1).mul_inv
        rw [hm, Matrix.det_one]
      rw [Matrix.det_mul] at h1
      intro h0
      have h1' := congrArg φ h1
      rw [map_mul, map_one, RingHom.map_det, h0, zero_mul] at h1'
      exact zero_ne_one h1'
    have hB_ne : φ (Mv 0 1) ≠ 0 := by
      intro hB0
      apply hdet_ne
      rw [Matrix.det_fin_two]
      simp [Mv, hv, hB0]
    refine Matrix.det_eq_zero_of_column_eq_zero (Sum.inr v) fun rIdx ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AugRelData.matD', Matrix.of_apply]
    rcases A.shape.rowColEquiv.symm rIdx with u | τ | pIdx
    · simp
    · simp
    · by_cases hvp : v = pIdx.1
      · subst hvp
        have h73 := congrArg φ (lemma74_local_eq A pIdx)
        simp only [map_mul] at h73
        rw [hv, zero_mul] at h73
        have hfac : φ (algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal pIdx) -
            A.rhoMat (A.shape.colL pIdx) 0 0) = 0 :=
          (mul_eq_zero.mp h73.symm).resolve_left hB_ne
        simpa using hfac
      · simp [hvp]
  · push Not at hD
    let w : A.shape.ColIdx → Localization.AtPrime p := fun
      | Sum.inl l => φ (A.rhoMat l 0 1)
      | Sum.inr v =>
        -(φ ((S.M (A.placeEquiv v).1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 1)) /
          φ ((S.M (A.placeEquiv v).1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 1 1)
    have hw_ne : w ≠ 0 := by
      obtain ⟨l, hl⟩ := exists_rho_zero_one_ne_zero_atPrime S A.g A.hspan p hp
      intro hw0
      exact hl (by simpa [w, AugRelData.rhoMat] using congrFun hw0 (Sum.inl l))
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, funext fun rIdx ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, AugRelData.matD', Matrix.of_apply]
    rcases A.shape.rowColEquiv.symm rIdx with u | τ | pIdx
    · simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hrel := A.hRel u
      cases hk : A.shape.rowKind u with
      | none =>
        rw [hk] at hrel
        have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) ↦ φ (M 0 1)) hrel
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, map_sum,
          map_zero] at h01
        simp only [Algebra.smul_def, map_mul] at h01
        simpa [w, AugRelData.rhoMat] using h01
      | some ij =>
        rcases ij with ⟨i, j⟩
        rw [hk] at hrel
        have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) ↦ φ (M 0 1)) hrel
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.sum_apply, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
          smul_zero, add_zero, map_add, map_mul, map_sum] at h01
        simp only [Algebra.smul_def, mul_one, map_mul, map_sub] at h01
        simp only [map_sub, map_add, sub_mul, Finset.sum_sub_distrib, apply_ite φ, map_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, w, AugRelData.rhoMat,
          AugRelData.nu]
        rw [← h01]
        ring
    · simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero, apply_ite φ, map_one,
        ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, w]
      have hloc0 := S.hloc S.v₀ ⟨A.g (A.shape.colB0 τ), A.hB0 τ⟩
      have h01 : A.rhoMat (A.shape.colB0 τ) 0 1 = 0 := by
        have hgl : ((S.M S.v₀)⁻¹ * S.ρ (A.g (A.shape.colB0 τ)) * S.M S.v₀ :
            GL (Fin 2) (FractionRing S.𝕋)) = S.ρ (A.g (A.shape.colB0 τ)) := by
          simp [hM0]
        have h := hloc0.2.1
        rw [hgl] at h
        simpa [AugRelData.rhoMat, ribetDeltaGen] using h
      rw [h01, map_zero]
    · simp only [apply_ite φ, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, w]
      have hDv : φ ((S.M (A.placeEquiv pIdx.1).1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 1 1) ≠ 0 :=
        hD pIdx.1
      have h73 := congrArg φ (lemma74_local_eq A pIdx)
      simp only [map_mul] at h73
      field_simp [hDv]
      linear_combination h73

lemma mem_I_of_augRelData_block {S : RibetInput} (A : AugRelData S)
    (M₀ : Matrix (Fin A.shape.k ⊕ Fin A.shape.s) (Fin A.shape.k ⊕ Fin A.shape.s) S.𝕋)
    (rowAdd : (Fin A.shape.k ⊕ Fin A.shape.s) →
      (Fin A.shape.m₀ ⊕ ((v : Fin A.shape.s) × Fin (A.shape.m v))) → S.𝕋)
    (hCoeffInit : ∀ (a : Fin A.shape.k ⊕ Fin A.shape.s) (i : Fin A.shape.k),
      A.coeff (finSumFinEquiv a) (A.shape.colInit i) = M₀ a (Sum.inl i))
    (hCoeffB0 : ∀ (a : Fin A.shape.k ⊕ Fin A.shape.s) (τ : Fin A.shape.m₀),
      A.coeff (finSumFinEquiv a) (A.shape.colB0 τ) + rowAdd a (Sum.inl τ) = 0)
    (hCoeffL : ∀ (a : Fin A.shape.k ⊕ Fin A.shape.s) (p : (v : Fin A.shape.s) × Fin (A.shape.m v)),
      A.coeff (finSumFinEquiv a) (A.shape.colL p) + rowAdd a (Sum.inr p) = 0)
    (hM0Inr : ∀ (a : Fin A.shape.k ⊕ Fin A.shape.s) (v : Fin A.shape.s),
      ∑ p : (w : Fin A.shape.s) × Fin (A.shape.m w),
        rowAdd a (Sum.inr p) * (if v = p.1 then A.nu (A.shape.colL p) else 0) =
        M₀ a (Sum.inr v))
    (hD : A.matD.det ∈ S.I) :
    M₀.det ∈ S.I := by
  classical
  let sh := A.shape
  let α := Fin sh.k ⊕ Fin sh.s
  let β := Fin sh.m₀ ⊕ ((v : Fin sh.s) × Fin (sh.m v))
  let eRow : sh.ColIdx ≃ α ⊕ β :=
    sh.rowColEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl β))
  let eCol : sh.ColIdx ≃ α ⊕ β :=
    (Equiv.sumCongr sh.colEquiv.symm (Equiv.refl (Fin sh.s))).trans
      { toFun := fun
          | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
          | Sum.inl (Sum.inr b) => Sum.inr b
          | Sum.inr v => Sum.inl (Sum.inr v)
        invFun := fun
          | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
          | Sum.inl (Sum.inr v) => Sum.inr v
          | Sum.inr b => Sum.inl (Sum.inr b)
        left_inv := fun | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl | Sum.inr _ => rfl
        right_inv := fun | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl | Sum.inr _ => rfl }
  have heRow_inl : ∀ a : α, A.shape.rowColEquiv.symm (eRow.symm (Sum.inl a)) =
      Sum.inl (finSumFinEquiv a) :=
    fun a ↦ by simp [eRow, sh]
  have heRow_inr : ∀ b : β, A.shape.rowColEquiv.symm (eRow.symm (Sum.inr b)) = Sum.inr b :=
    fun b ↦ by simp [eRow, sh]; rfl
  have heCol_inl_inl : ∀ i : Fin sh.k, eCol.symm (Sum.inl (Sum.inl i)) = Sum.inl (A.shape.colInit i) :=
    fun _ ↦ rfl
  have heCol_inl_inr : ∀ v : Fin sh.s, eCol.symm (Sum.inl (Sum.inr v)) = Sum.inr v :=
    fun _ ↦ rfl
  have heCol_inr_inl : ∀ τ : Fin sh.m₀, eCol.symm (Sum.inr (Sum.inl τ)) = Sum.inl (A.shape.colB0 τ) :=
    fun _ ↦ rfl
  have heCol_inr_inr : ∀ p : (v : Fin sh.s) × Fin (sh.m v),
      eCol.symm (Sum.inr (Sum.inr p)) = Sum.inl (A.shape.colL p) :=
    fun _ ↦ rfl
  refine mem_I_of_aug_block_det S.I A.matD M₀ eRow eCol rowAdd
    (fun b₁ b₂ ↦ ?_) (fun a b ↦ ?_) (fun a₁ a₂ ↦ ?_) hD
  · rcases b₁ with τ₁ | p₁ <;> rcases b₂ with τ₂ | p₂
    · by_cases h : τ₁ = τ₂
      · subst h; simp [AugRelData.matD, heRow_inr, heCol_inr_inl]
      · simp [AugRelData.matD, heRow_inr, heCol_inr_inl, MatrixShape.colB0, Ne.symm h]
        exact fun heq ↦ h (Sum.inl.inj heq)
    · simp [AugRelData.matD, heRow_inr, heCol_inr_inr, MatrixShape.colB0, MatrixShape.colL]
    · simp [AugRelData.matD, heRow_inr, heCol_inr_inl, MatrixShape.colB0, MatrixShape.colL]
    · by_cases h : p₁ = p₂
      · subst h; simp [AugRelData.matD, heRow_inr, heCol_inr_inr]
      · simp [AugRelData.matD, heRow_inr, heCol_inr_inr, MatrixShape.colL, Ne.symm h]
        exact fun heq ↦ h (Sum.inr.inj heq)
  · rcases b with τ | p
    · simp only [AugRelData.matD, Matrix.of_apply, heRow_inl, heCol_inr_inl]
      exact hCoeffB0 a τ
    · simp only [AugRelData.matD, Matrix.of_apply, heRow_inl, heCol_inr_inr]
      exact hCoeffL a p
  · rcases a₂ with i | v
    · have hzero : ∀ b : β, A.matD (eRow.symm (Sum.inr b)) (eCol.symm (Sum.inl (Sum.inl i))) = 0 := by
        intro b; rcases b with τ | p <;>
          simp [AugRelData.matD, heRow_inr, heCol_inl_inl, MatrixShape.colInit,
            MatrixShape.colB0, MatrixShape.colL]
      simp_rw [hzero]
      simp only [mul_zero, Finset.sum_const_zero, add_zero, AugRelData.matD,
        Matrix.of_apply, heRow_inl, heCol_inl_inl]
      exact hCoeffInit a₁ i
    · have htl0 : A.matD (eRow.symm (Sum.inl a₁)) (eCol.symm (Sum.inl (Sum.inr v))) = 0 := by
        simp [AugRelData.matD, heRow_inl, heCol_inl_inr]
      rw [htl0, zero_add, Fintype.sum_sum_type]
      have hIII0 : ∑ τ : Fin sh.m₀, rowAdd a₁ (Sum.inl τ) *
          A.matD (eRow.symm (Sum.inr (Sum.inl τ))) (eCol.symm (Sum.inl (Sum.inr v))) = 0 := by
        simp [AugRelData.matD, heRow_inr, heCol_inl_inr]
      rw [hIII0, zero_add]
      have hL : ∀ p : (w : Fin sh.s) × Fin (sh.m w),
          A.matD (eRow.symm (Sum.inr (Sum.inr p))) (eCol.symm (Sum.inl (Sum.inr v))) =
            if v = p.1 then A.nu (A.shape.colL p) else 0 := fun p ↦ by
        simp only [AugRelData.matD, Matrix.of_apply, heRow_inr, heCol_inl_inr]
      simp_rw [hL]
      exact hM0Inr a₁ v

end Lib.BrumerStark.DyadicRibet.RelationMatrixHelper
