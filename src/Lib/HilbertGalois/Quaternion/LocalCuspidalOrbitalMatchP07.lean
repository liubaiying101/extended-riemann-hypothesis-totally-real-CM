module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP06
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma cuspSubgroup_diag_ne_zero {k : Type} [Field k] {M : GL (Fin 2) k}
    (hM : M ∈ cuspSubgroup k) : M.val 0 0 ≠ 0 := by
  intro h0
  have hdet0 : (M.det : k) = 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, hM.1]
    simp
  exact M.det.ne_zero hdet0

noncomputable def cuspChar {k K₂ : Type} [Field k] [Field K₂] [Algebra k K₂]
    (θ : K₂ˣ →* ℂˣ) (ψ : Multiplicative k →* ℂˣ) : cuspSubgroup k →* ℂˣ where
  toFun M :=
    θ (Units.map (algebraMap k K₂).toMonoidHom
        (Units.mk0 (M.1.val 0 0) (cuspSubgroup_diag_ne_zero M.2))) *
      ψ (Multiplicative.ofAdd (M.1.val 0 1 / M.1.val 0 0))
  map_one' := by
    have h1 : Units.mk0 ((1 : cuspSubgroup k).1.val 0 0) (cuspSubgroup_diag_ne_zero (1 : cuspSubgroup k).2) = 1 :=
      Units.ext (by simp)
    rw [h1, map_one, map_one, one_mul]
    have h2 : (1 : cuspSubgroup k).1.val 0 1 / (1 : cuspSubgroup k).1.val 0 0 = 0 := by simp
    rw [h2, ofAdd_zero, map_one]
  map_mul' A B := by
    have hA0 : A.1.val 0 0 ≠ 0 := cuspSubgroup_diag_ne_zero A.2
    have hB0 : B.1.val 0 0 ≠ 0 := cuspSubgroup_diag_ne_zero B.2
    have hAB00 : (A.1 * B.1).val 0 0 = A.1.val 0 0 * B.1.val 0 0 := by
      change (A.1.val * B.1.val) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, B.2.1]
    have hAB01 : (A.1 * B.1).val 0 1 = A.1.val 0 0 * B.1.val 0 1 + A.1.val 0 1 * B.1.val 1 1 := by
      change (A.1.val * B.1.val) 0 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hmul1 : Units.mk0 ((A * B).1.val 0 0) (cuspSubgroup_diag_ne_zero (A * B).2) =
        Units.mk0 (A.1.val 0 0) hA0 * Units.mk0 (B.1.val 0 0) hB0 :=
      Units.ext hAB00
    have hmul2 : ((A * B).1.val 0 1 / (A * B).1.val 0 0) =
        (A.1.val 0 1 / A.1.val 0 0) + (B.1.val 0 1 / B.1.val 0 0) := by
      change (A.1 * B.1).val 0 1 / (A.1 * B.1).val 0 0 = _
      rw [hAB01, hAB00, ← B.2.2]
      field_simp [hA0, hB0]
      ring
    rw [hmul1, map_mul, map_mul, hmul2, ofAdd_add, map_mul]
    ac_rfl

omit [NumberField.IsTotallyReal F] in
lemma mat2_conj_scalar {k : Type} [Field k] (y : GL (Fin 2) k) (r : k) :
    (y⁻¹).val * Matrix.scalar (Fin 2) r * y.val = Matrix.scalar (Fin 2) r := by
  rw [mul_assoc, Matrix.scalar_commute r (fun _ => mul_comm _ _) y.val,
    ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

omit [NumberField.IsTotallyReal F] in
lemma mat2_conj_scalar' {k : Type} [Field k] (y : GL (Fin 2) k) (r : k) :
    y.val * Matrix.scalar (Fin 2) r * (y⁻¹).val = Matrix.scalar (Fin 2) r := by
  rw [mul_assoc, Matrix.scalar_commute r (fun _ => mul_comm _ _) (y⁻¹).val,
    ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

omit [NumberField.IsTotallyReal F] in
lemma cuspSubgroup_card {k : Type} [Field k] [Fintype k] :
    Nat.card (cuspSubgroup k) = Fintype.card k * Fintype.card kˣ := by
  let e : kˣ × k ≃ cuspSubgroup k :=
    { toFun := fun ⟨a, b⟩ =>
        ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a.1, b; 0, a.1]
          (by rw [Matrix.det_fin_two]; simp [a.ne_zero]),
          by refine ⟨rfl, rfl⟩⟩
      invFun := fun M => (Units.mk0 (M.1.val 0 0) (cuspSubgroup_diag_ne_zero M.2), M.1.val 0 1)
      left_inv := fun ⟨a, b⟩ => Prod.ext (Units.ext rfl) rfl
      right_inv := fun M => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M.2.1, M.2.2] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

omit [NumberField.IsTotallyReal F] in
lemma cuspRep_character_scalar {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) (ψ : Multiplicative (New.ResField v₀) →* ℂˣ)
    (c : (New.ResField v₀)ˣ) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (indRep (cuspSubgroup (New.ResField v₀)) (cuspChar θ ψ)).character
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
      (((v₀.q : ℂ) ^ 2 - 1) *
        (θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom c) : ℂ)) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  let G := GL (Fin 2) k
  rw [indRep_character]
  have hM : ∀ y : G, y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    intro y
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    exact mat2_conj_scalar y c.1
  have hmem : Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ cuspSubgroup k :=
    ⟨by simp, by simp⟩
  have hval : (cuspChar θ ψ ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c, hmem⟩ : ℂ) =
      (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) := by
    change ((θ (Units.map (algebraMap k K₂).toMonoidHom
        (Units.mk0 ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).val 0 0)
          (cuspSubgroup_diag_ne_zero hmem))) *
      ψ (Multiplicative.ofAdd ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).val 0 1 /
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val 0 0)) : ℂˣ) : ℂ) = _
    have h1 : Units.mk0 ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).val 0 0)
        (cuspSubgroup_diag_ne_zero hmem) = c := Units.ext (by simp)
    have h2 : (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val 0 1 /
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val 0 0 = 0 := by simp
    rw [h1, h2, ofAdd_zero, map_one, mul_one]
  have hsum : ∀ y : G, (if h : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y ∈ cuspSubgroup k
      then (cuspChar θ ψ ⟨y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y, h⟩ : ℂ) else 0) =
      (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) := by
    intro y
    have hy : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y ∈ cuspSubgroup k := by
      rw [hM y]; exact hmem
    simp only [hy, ↓reduceDIte]
    have hsub : (⟨y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y, hy⟩ : cuspSubgroup k) =
        ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c, hmem⟩ := Subtype.ext (hM y)
    rw [hsub, hval]
  have hsum_univ : ∑ y : G, (if h : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y ∈ cuspSubgroup k
      then (cuspChar θ ψ ⟨y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y, h⟩ : ℂ) else 0) =
      (Nat.card G : ℂ) * (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) := by
    calc _ = ∑ _y : G, (θ (Units.map (algebraMap k K₂).toMonoidHom c) : ℂ) :=
          Finset.sum_congr rfl fun y _ => hsum y
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [hsum_univ]
  have hcard_k : Fintype.card k = v₀.q := by rw [← Nat.card_eq_fintype_card, New.card_ResField]
  have hcard_ku : Fintype.card kˣ = v₀.q - 1 := by
    rw [Fintype.card_units, hcard_k]
  have hcard_GL : Nat.card G = (v₀.q ^ 2 - 1) * (v₀.q * (v₀.q - 1)) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two, hcard_k]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.mod_succ, pow_one]
    have hq2 : 1 ≤ v₀.q := by have := v₀.one_lt_q; omega
    have hsub : v₀.q ^ 2 - v₀.q = v₀.q * (v₀.q - 1) := by
      zify [hq2, show v₀.q ≤ v₀.q ^ 2 by nlinarith]; ring
    rw [hsub]
  have hcard_H : Nat.card (cuspSubgroup k) = v₀.q * (v₀.q - 1) := by
    rw [cuspSubgroup_card, hcard_k, hcard_ku]
  have hH_ne : (v₀.q : ℂ) * ((v₀.q : ℂ) - 1) ≠ 0 := by
    have hq2 : 2 ≤ v₀.q := v₀.one_lt_q
    have h1 : (v₀.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (v₀.q : ℂ) - 1 ≠ 0 := by
      intro h0
      have hq1 : (v₀.q : ℂ) = (1 : ℕ) := by simpa using sub_eq_zero.mp h0
      exact absurd (Nat.cast_injective hq1) (by omega)
    exact mul_ne_zero h1 h2
  rw [hcard_GL, hcard_H]
  have hq2 : 1 ≤ v₀.q := by have := v₀.one_lt_q; omega
  have hq_sq : 1 ≤ v₀.q ^ 2 := by nlinarith [v₀.one_lt_q]
  push_cast [hq2, hq_sq]
  dsimp only [k]
  field_simp [hH_ne]
  rw [mul_div_cancel_left₀ _ hH_ne]

end Lib.HilbertGalois.LCO
