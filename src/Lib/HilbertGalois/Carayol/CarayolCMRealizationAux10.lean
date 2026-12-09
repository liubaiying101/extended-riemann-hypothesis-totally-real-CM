module

public import Lib.Adelic.Adeles.Basic
public import Lib.ClassField.Places.GaloisDefs
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Carayol CM Realization Helpers (Part 10): `M₂` Skolem–Noether & Hecke Independence

1. `algEquiv_mat_two_inner`: every `R`-algebra automorphism of `M₂(R)` (`R` field) is inner.
2. `intGL_conj_subset_intGL`: any `P ∈ GL₂(LocField v)` normalizing `GL₂(LocInt v)` lies in
   `(LocField v)ˣ · GL₂(LocInt v)`.
3. `indefQuatHeckeT_eq_of_isMaximalCompactAt`: if `K ≤ K_big`, `IsMaximalCompactAt D K v φ₁`,
   `IsMaximalCompactAt D K_big v φ₂`, and `f` is `K_big`-invariant, then
   `indefQuatHeckeT D v φ₁ K f = indefQuatHeckeT D v φ₂ K_big f` and
   `D.diagAtPlace v φ₁ ϖ ϖ = D.diagAtPlace v φ₂ ϖ ϖ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Matrix
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SkolemNoetherMatTwo

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma algEquiv_mat_two_inner {R : Type*} [Field R]
    (ψ : Matrix (Fin 2) (Fin 2) R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) :
    ∃ P : GL (Fin 2) R, ∀ X : Matrix (Fin 2) (Fin 2) R, ψ X = P.val * X * P⁻¹.val := by
  let E (p q : Fin 2) : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun r c ↦ if r = p ∧ c = q then 1 else 0
  have hE_mul (p q r s : Fin 2) : E p q * E r s = if q = r then E p s else 0 := by
    ext a b
    by_cases hqr : q = r
    · subst hqr; simp only [↓reduceIte, E, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
      by_cases hp : a = p <;> by_cases hs : b = s <;> fin_cases q <;> simp [hp, hs]
    · simp only [hqr, ↓reduceIte, E, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.zero_apply]
      fin_cases q <;> fin_cases r <;> simp_all
  have hE00_ne : ψ (E 0 0) ≠ 0 := fun h0 ↦ by
    have h := congrArg ψ.symm h0
    rw [ψ.symm_apply_apply, map_zero] at h
    simpa [E] using congrFun (congrFun h 0) 0
  have hcol : ∃ c : Fin 2, (ψ (E 0 0)).col c ≠ 0 := by
    by_contra h; push Not at h; apply hE00_ne
    ext i j; exact congrFun (h j) i
  obtain ⟨c, hc⟩ := hcol
  let v₀ : Fin 2 → R := fun i ↦ ψ (E 0 0) i c
  let v₁ : Fin 2 → R := ψ (E 1 0) *ᵥ v₀
  have hv₀_ne : v₀ ≠ 0 := hc
  have hv₀_fix : ψ (E 0 0) *ᵥ v₀ = v₀ := by
    have hmul : ψ (E 0 0) * ψ (E 0 0) = ψ (E 0 0) := by
      rw [← map_mul, hE_mul]; simp
    ext i; exact congrFun (congrFun hmul i) c
  have hv₁_01 : ψ (E 0 1) *ᵥ v₁ = v₀ := by
    dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← map_mul, hE_mul]; simp [hv₀_fix]
  have hv₀_10 : ψ (E 0 0) *ᵥ v₁ = 0 := by
    dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← map_mul, hE_mul]; simp
  have hv₁_10 : ψ (E 1 0) *ᵥ v₁ = 0 := by
    dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← map_mul, hE_mul]; simp
  have hv₁_11 : ψ (E 1 1) *ᵥ v₁ = v₁ := by
    dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← map_mul, hE_mul]; simp
  have hv₀_01 : ψ (E 0 1) *ᵥ v₀ = 0 := by
    rw [← hv₀_fix, Matrix.mulVec_mulVec, ← map_mul, hE_mul]; simp
  have hv₀_11 : ψ (E 1 1) *ᵥ v₀ = 0 := by
    rw [← hv₀_fix, Matrix.mulVec_mulVec, ← map_mul, hE_mul]; simp
  let P_mat : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if j = 0 then v₀ i else v₁ i
  have hP_det : P_mat.det ≠ 0 := by
    by_contra h0
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : w 0 • v₀ + w 1 • v₁ = 0 := by
      ext i; have h := congrFun hw_ker i
      simpa [P_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h
    have h0' : w 0 • v₀ = 0 := by
      have := congrArg (ψ (E 0 0) *ᵥ ·) hsum
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul, hv₀_fix, hv₀_10] using this
    have h1' : w 1 • v₀ = 0 := by
      have := congrArg (ψ (E 0 1) *ᵥ ·) hsum
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul, hv₀_01, hv₁_01] using this
    have hw0 : w 0 = 0 := (smul_eq_zero.mp h0').resolve_right hv₀_ne
    have hw1 : w 1 = 0 := (smul_eq_zero.mp h1').resolve_right hv₀_ne
    exact hw_ne (funext fun i ↦ by fin_cases i <;> assumption)
  have hP_inv_mul : (P_mat.det⁻¹ • P_mat.adjugate) * P_mat = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hP_det, one_smul]
  have hP_mul_inv : P_mat * (P_mat.det⁻¹ • P_mat.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hP_det, one_smul]
  let P : GL (Fin 2) R := ⟨P_mat, P_mat.det⁻¹ • P_mat.adjugate, hP_mul_inv, hP_inv_mul⟩
  have hE_eq (a b : Fin 2) : ψ (E a b) * P_mat = P_mat * E a b := by
    ext i j
    have hmul0 (A : Matrix (Fin 2) (Fin 2) R) : (A * P_mat) i 0 = (A *ᵥ v₀) i := by
      simp [P_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hmul1 (A : Matrix (Fin 2) (Fin 2) R) : (A * P_mat) i 1 = (A *ᵥ v₁) i := by
      simp [P_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> fin_cases j
    · simpa [E, P_mat, Matrix.mul_apply, Fin.sum_univ_two, hmul0] using congrFun hv₀_fix i
    · simpa [E, P_mat, Matrix.mul_apply, Fin.sum_univ_two, hmul1] using congrFun hv₀_10 i
    · simpa [E, P_mat, Matrix.mul_apply, Fin.sum_univ_two, hmul0] using congrFun hv₀_01 i
    · simpa [E, P_mat, Matrix.mul_apply, Fin.sum_univ_two, hmul1] using congrFun hv₁_01 i
    · change (ψ (E 1 0) * P_mat) i 0 = (P_mat * E 1 0) i 0
      rw [hmul0]
      have rhs_eq : (P_mat * E 1 0) i 0 = v₁ i := by
        simp [E, P_mat, Matrix.mul_apply]
      rw [rhs_eq]
    · simpa [E, P_mat, Matrix.mul_apply, Fin.sum_univ_two, hmul1] using congrFun hv₁_10 i
    · simpa [E, P_mat, Matrix.mul_apply, Fin.sum_univ_two, hmul0] using congrFun hv₀_11 i
    · simpa [E, P_mat, Matrix.mul_apply, Fin.sum_univ_two, hmul1] using congrFun hv₁_11 i
  refine ⟨P, fun X ↦ ?_⟩
  have hX_eq : X = ∑ a : Fin 2, ∑ b : Fin 2, X a b • E a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Fin.sum_univ_two]
  have hmul : ψ X * P.val = P.val * X := by
    conv_lhs => rw [hX_eq]
    conv_rhs => rw [hX_eq]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    exact congrArg (X a b • ·) (hE_eq a b)
  calc ψ X = ψ X * (P.val * P⁻¹.val) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (ψ X * P.val) * P⁻¹.val := (Matrix.mul_assoc _ _ _).symm
    _ = P.val * X * P⁻¹.val := by rw [hmul]

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma intGL_conj_subset_intGL (v : New.FinPlace F) (P : GL (Fin 2) (New.LocField v))
    (hconj : ∀ g : GL (Fin 2) (New.LocInt v),
      P.val * (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype g).val * P⁻¹.val ∈
        Set.range (fun h : GL (Fin 2) (New.LocInt v) ↦
          (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype h).val)) :
    ∃ (c : (New.LocField v)ˣ) (U : GL (Fin 2) (New.LocInt v)),
      P.val = c.val • (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype U).val := by
  have hP_ne0 : P.val ≠ 0 := fun h0 ↦ by
    have h1 := P.val_inv; rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have h_ex_max : ∃ idx : Fin 2 × Fin 2,
      ∀ k : Fin 2 × Fin 2, Valued.v (P.val k.1 k.2) ≤ Valued.v (P.val idx.1 idx.2) :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin 2 × Fin 2 ↦ Valued.v (P.val k.1 k.2))
      |>.imp fun idx ⟨_, hidx⟩ k ↦ by
        rw [← hidx]; exact Finset.le_sup' (fun k : Fin 2 × Fin 2 ↦ Valued.v (P.val k.1 k.2))
          (Finset.mem_univ k)
  obtain ⟨⟨i₀, j₀⟩, hmax_v⟩ := h_ex_max
  have hP_i₀j₀_ne : P.val i₀ j₀ ≠ 0 := fun h0 ↦ hP_ne0 <| Matrix.ext fun i j ↦ by
    have hle := hmax_v (i, j); rw [h0, map_zero, nonpos_iff_eq_zero] at hle
    exact (Valuation.zero_iff Valued.v).mp hle
  let c : (New.LocField v)ˣ := Units.mk0 (P.val i₀ j₀) hP_i₀j₀_ne
  let Q : Matrix (Fin 2) (Fin 2) (New.LocField v) := c⁻¹.val • P.val
  let Q_inv : Matrix (Fin 2) (Fin 2) (New.LocField v) := c.val • P⁻¹.val
  have hQ_mul_inv : Q * Q_inv = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hQ_inv_mul : Q_inv * Q = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hQ_int (i j : Fin 2) : Q i j ∈ New.LocInt v := by
    rw [New.mem_LocInt]
    change Valued.v (c⁻¹.val * P.val i j) ≤ 1
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    change (Valued.v (P.val i₀ j₀))⁻¹ * Valued.v (P.val i j) ≤ 1
    rw [← div_eq_inv_mul]
    exact div_le_one_of_le₀ (hmax_v (i, j)) zero_le
  have hQ_i₀j₀ : Q i₀ j₀ = 1 := by
    change (P.val i₀ j₀)⁻¹ * P.val i₀ j₀ = 1; exact inv_mul_cancel₀ hP_i₀j₀_ne
  have hconj_int {X : Matrix (Fin 2) (Fin 2) (New.LocField v)}
      (hX : ∃ g : GL (Fin 2) (New.LocInt v),
        X = (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype g).val) :
      ∀ a b : Fin 2, (Q * X * Q_inv) a b ∈ New.LocInt v := fun a b ↦ by
    obtain ⟨g, rfl⟩ := hX
    obtain ⟨h, hh⟩ := hconj g
    have heq : Q * (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype g).val * Q_inv =
        P.val * (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype g).val * P⁻¹.val := by
      simp [Q, Q_inv, smul_smul, mul_assoc]
    rw [heq, ← hh]
    exact (h.val a b).2
  let E (p q : Fin 2) : Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    Matrix.of fun r c ↦ if r = p ∧ c = q then 1 else 0
  have hE_int (p q a b : Fin 2) : (Q * E p q * Q_inv) a b ∈ New.LocInt v := by
    let M_one : GL (Fin 2) (New.LocInt v) := 1
    let M_01 : GL (Fin 2) (New.LocInt v) :=
      ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let M_10 : GL (Fin 2) (New.LocInt v) :=
      ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let M_swap : GL (Fin 2) (New.LocInt v) :=
      ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let M_fib : GL (Fin 2) (New.LocInt v) :=
      ⟨!![1, 1; 1, 0], !![0, 1; 1, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have h1 := hconj_int ⟨M_one, rfl⟩ a b
    have h01' : E 0 1 = (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_01).val -
        (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_one).val := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, M_01, M_one]
    have h10' : E 1 0 = (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_10).val -
        (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_one).val := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, M_10, M_one]
    have h00' : E 0 0 = (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_fib).val -
        (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_swap).val := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, M_fib, M_swap]
    have h11' : E 1 1 = (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_one).val - E 0 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, M_one]
    have sub_mem {A B : Matrix (Fin 2) (Fin 2) (New.LocField v)}
        (hA : (Q * A * Q_inv) a b ∈ New.LocInt v) (hB : (Q * B * Q_inv) a b ∈ New.LocInt v) :
        (Q * (A - B) * Q_inv) a b ∈ New.LocInt v := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      exact (New.LocInt v).toSubring.sub_mem hA hB
    have h00_mem : (Q * E 0 0 * Q_inv) a b ∈ New.LocInt v := by
      rw [h00']; exact sub_mem (hconj_int ⟨M_fib, rfl⟩ a b) (hconj_int ⟨M_swap, rfl⟩ a b)
    have h01_mem : (Q * E 0 1 * Q_inv) a b ∈ New.LocInt v := by
      rw [h01']; exact sub_mem (hconj_int ⟨M_01, rfl⟩ a b) h1
    have h10_mem : (Q * E 1 0 * Q_inv) a b ∈ New.LocInt v := by
      rw [h10']; exact sub_mem (hconj_int ⟨M_10, rfl⟩ a b) h1
    have h11_mem : (Q * E 1 1 * Q_inv) a b ∈ New.LocInt v := by
      rw [h11']; exact sub_mem h1 h00_mem
    fin_cases p <;> fin_cases q <;> [exact h00_mem; exact h01_mem; exact h10_mem; exact h11_mem]
  have hQ_inv_int (b d : Fin 2) : Q_inv b d ∈ New.LocInt v := by
    have heq : (Q * E j₀ b * Q_inv) i₀ d = Q_inv b d := by
      rcases eq_or_ne j₀ 0 with rfl | hj₀
      · simp [Matrix.mul_apply, Fin.sum_univ_two, E, hQ_i₀j₀]
      · have hj₁ : j₀ = 1 := Fin.ext (by omega)
        subst hj₁
        simp [Matrix.mul_apply, Fin.sum_univ_two, E, hQ_i₀j₀]
    rw [← heq]; exact hE_int j₀ b i₀ d
  let U : GL (Fin 2) (New.LocInt v) :=
    ⟨Matrix.of fun i j ↦ ⟨Q i j, hQ_int i j⟩,
      Matrix.of fun i j ↦ ⟨Q_inv i j, hQ_inv_int i j⟩,
      Matrix.ext fun i j ↦ Subtype.ext <| by
        have h := congrFun (congrFun hQ_mul_inv i) j
        simp only [Matrix.mul_apply, Matrix.one_apply] at h ⊢
        split_ifs at h ⊢ <;> exact h,
      Matrix.ext fun i j ↦ Subtype.ext <| by
        have h := congrFun (congrFun hQ_inv_mul i) j
        simp only [Matrix.mul_apply, Matrix.one_apply] at h ⊢
        split_ifs at h ⊢ <;> exact h⟩
  refine ⟨c, U, ?_⟩
  have hUQ : (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype U).val = Q := by
    apply Matrix.ext; intro i j; rfl
  rw [hUQ]
  change P.val = c.val • (c⁻¹.val • P.val)
  rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

end SkolemNoetherMatTwo

end Lib.HilbertGalois.Carayol
