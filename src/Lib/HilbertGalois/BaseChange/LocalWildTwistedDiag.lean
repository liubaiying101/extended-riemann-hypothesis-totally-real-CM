module

public import Lib.Adelic.Adeles.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import Lib.HilbertGalois.BaseChange.LocalWildGalois
import Lib.HilbertGalois.BaseChange.LocalWildTwistedFixedPoint
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Twisted diagonalization of a matrix close to `[[0, *], [0, unit]]`

`exists_twisted_diag_of_entries`: for a valuation-preserving `τ` with right inverse `τ'`, a matrix
`A ∈ GL₂(L_w)` with integral first row, `v(A₁₀) ≤ ε`, `v(A₁₁) = 1`, `v(det A) ≤ ε < 1` is
`τ`-conjugate to a diagonal matrix by an explicit `g = [[1 + y t, y], [t, 1]]` with `y ∈ 𝓞_w`,
`v(t) ≤ ε` (first `exists_twisted_eigenvector`, then `twisted_unipotent_bijective`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildTwistedDiag

variable {L : Type} [Field L] [NumberField L]

/-- **Twisted diagonalization from entry estimates**: `g⁻¹ A τ(g) = diag(α₁, α₂)` with `g` integral
of determinant `1`, `g₁₁ = 1`, `v(g₁₀) ≤ ε`, `v(α₂ - A₁₁) ≤ ε` and `α₁ α₂ = det A`. -/
theorem exists_twisted_diag_of_entries {w : New.FinPlace L}
    (τ τ' : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z)
    (hττ' : ∀ z : New.LocField w, τ (τ' z) = z)
    {ε : WithZero (Multiplicative ℤ)} (hε : ε < 1) {A : GL (Fin 2) (New.LocField w)}
    (h00 : Valued.v (A.val 0 0) ≤ 1) (h01 : Valued.v (A.val 0 1) ≤ 1)
    (h10 : Valued.v (A.val 1 0) ≤ ε) (h11 : Valued.v (A.val 1 1) = 1)
    (hdet : Valued.v A.val.det ≤ ε) :
    ∃ (g : GL (Fin 2) (New.LocField w)) (α₁ α₂ : (New.LocField w)ˣ),
      g.val 1 1 = 1 ∧ g.val.det = 1 ∧ Valued.v (g.val 0 0) ≤ 1 ∧ Valued.v (g.val 0 1) ≤ 1 ∧
      Valued.v (g.val 1 0) ≤ ε ∧ Valued.v (α₂.val - A.val 1 1) ≤ ε ∧
      α₁.val * α₂.val = A.val.det ∧
      g⁻¹ * A * Matrix.GeneralLinearGroup.map τ g = TauCeti.diagGL ![α₁, α₂] := by
  set a := A.val 0 0
  set b := A.val 0 1
  set c := A.val 1 0
  set e := A.val 1 1
  have hdet_eq : a * e - b * c = A.val.det := (Matrix.det_fin_two A.val).symm
  have hdet_lt : Valued.v (a * e - b * c) < 1 := (hdet_eq ▸ hdet).trans_lt hε
  obtain ⟨y, hy_val, hy_eq⟩ :=
    exists_twisted_eigenvector τ hτ h00 h01 (h10.trans_lt hε) h11 hdet_lt
  set α₂_val : New.LocField w := c * τ y + e
  have hcy_val : Valued.v (c * τ y) ≤ ε := by
    rw [Valuation.map_mul, hτ]
    exact (mul_le_of_le_one_right' hy_val).trans h10
  have hα₂_sub : Valued.v (α₂_val - e) ≤ ε := by
    simpa [α₂_val] using hcy_val
  have hα₂_val : Valued.v α₂_val = 1 := by
    change Valued.v (c * τ y + e) = 1
    rw [Valuation.map_add_eq_of_lt_right Valued.v (by simpa [h11] using hcy_val.trans_lt hε), h11]
  have hα₂_ne : α₂_val ≠ 0 := (Valuation.ne_zero_iff Valued.v).mp (by rw [hα₂_val]; simp)
  let α₂ : (New.LocField w)ˣ := Units.mk0 α₂_val hα₂_ne
  set α₁_val : New.LocField w := a - c * y
  have hα_prod : α₁_val * α₂_val = A.val.det := by
    dsimp only [α₁_val, α₂_val]
    rw [← hdet_eq]
    linear_combination c * hy_eq
  have hdet_ne : A.val.det ≠ 0 := A.det.ne_zero
  have hα₁_ne : α₁_val ≠ 0 := left_ne_zero_of_mul (hα_prod.symm ▸ hdet_ne)
  let α₁ : (New.LocField w)ˣ := Units.mk0 α₁_val hα₁_ne
  have hα₁_val : Valued.v α₁_val ≤ ε := by
    have hv := congrArg Valued.v hα_prod
    rw [Valuation.map_mul, hα₂_val, mul_one] at hv
    exact hv.symm ▸ hdet
  have hτ' : ∀ z : New.LocField w, Valued.v (τ' z) = Valued.v z := fun z ↦ by
    rw [← hτ (τ' z), hττ' z]
  have hbij := twisted_unipotent_bijective τ' hτ' (hα₁_val.trans_lt hε) hα₂_val
  obtain ⟨s, hs⟩ := hbij.2 ⟨c, New.mem_LocInt.mpr (h10.trans hε.le)⟩
  have hs_eq : α₁_val * τ' s.val - α₂_val * s.val = c := congrArg Subtype.val hs
  have hs_val : Valued.v s.val ≤ ε := by
    by_contra hlt
    push Not at hlt
    have hs_pos : 0 < Valued.v s.val := bot_le.trans_lt hlt
    have h1 : Valued.v (α₁_val * τ' s.val) < Valued.v s.val := by
      rw [Valuation.map_mul, hτ']
      exact mul_lt_of_lt_one_left hs_pos (hα₁_val.trans_lt hε)
    have h2 : Valued.v (α₂_val * s.val) = Valued.v s.val := by
      rw [Valuation.map_mul, hα₂_val, one_mul]
    have h3 : α₂_val * s.val = α₁_val * τ' s.val - c := by linear_combination -hs_eq
    have h4 : Valued.v s.val < Valued.v s.val := by
      calc Valued.v s.val
          = Valued.v (α₂_val * s.val) := h2.symm
        _ = Valued.v (α₁_val * τ' s.val - c) := by rw [h3]
        _ ≤ max (Valued.v (α₁_val * τ' s.val)) (Valued.v c) := Valuation.map_sub _ _ _
        _ < Valued.v s.val := max_lt h1 (h10.trans_lt hlt)
    exact lt_irrefl _ h4
  set t : New.LocField w := τ' s.val
  have ht_val : Valued.v t ≤ ε := by dsimp only [t]; rwa [hτ']
  have hτt : τ t = s.val := hττ' s.val
  have ht_eq : c + α₂_val * τ t = α₁_val * t := by
    rw [hτt]
    linear_combination -hs_eq
  let M : Matrix (Fin 2) (Fin 2) (New.LocField w) := !![1 + y * t, y; t, 1]
  have hM_det : M.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [M]
  let g : GL (Fin 2) (New.LocField w) := Matrix.nonsingInvUnit M (hM_det ▸ isUnit_one)
  have hg00 : g.val 0 0 = 1 + y * t := rfl
  have hg01 : g.val 0 1 = y := rfl
  have hg10 : g.val 1 0 = t := rfl
  have hg11 : g.val 1 1 = 1 := rfl
  have hyt_val : Valued.v (y * t) ≤ 1 := by
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' hy_val).trans (ht_val.trans hε.le)
  have hg00_val : Valued.v (g.val 0 0) ≤ 1 := by
    rw [hg00]
    exact (Valuation.map_add _ _ _).trans (max_le (by simp) hyt_val)
  have hconj : g⁻¹ * A * Matrix.GeneralLinearGroup.map τ g = TauCeti.diagGL ![α₁, α₂] := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    have hτg00 : (Matrix.GeneralLinearGroup.map τ g).val 0 0 = τ (1 + y * t) := rfl
    have hτg01 : (Matrix.GeneralLinearGroup.map τ g).val 0 1 = τ y := rfl
    have hτg10 : (Matrix.GeneralLinearGroup.map τ g).val 1 0 = τ t := rfl
    have hτg11 : (Matrix.GeneralLinearGroup.map τ g).val 1 1 = 1 := map_one τ
    have hD00 : (TauCeti.diagGL ![α₁, α₂]).val 0 0 = α₁_val := by simp [α₁]
    have hD01 : (TauCeti.diagGL ![α₁, α₂]).val 0 1 = 0 := by simp
    have hD10 : (TauCeti.diagGL ![α₁, α₂]).val 1 0 = 0 := by simp
    have hD11 : (TauCeti.diagGL ![α₁, α₂]).val 1 1 = α₂_val := by simp [α₂]
    have h00' : (A * Matrix.GeneralLinearGroup.map τ g).val 0 0 =
        (g * TauCeti.diagGL ![α₁, α₂]).val 0 0 := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hg00, hg01, hτg00, hτg10, hD00, hD10, map_add, map_one, map_mul]
      change a * (1 + τ y * τ t) + b * τ t = (1 + y * t) * α₁_val + y * 0
      linear_combination (τ t) * hy_eq + y * ht_eq
    have h01' : (A * Matrix.GeneralLinearGroup.map τ g).val 0 1 =
        (g * TauCeti.diagGL ![α₁, α₂]).val 0 1 := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hg00, hg01, hτg01, hτg11, hD01, hD11]
      change a * τ y + b * 1 = (1 + y * t) * 0 + y * α₂_val
      linear_combination hy_eq
    have h10' : (A * Matrix.GeneralLinearGroup.map τ g).val 1 0 =
        (g * TauCeti.diagGL ![α₁, α₂]).val 1 0 := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hg10, hg11, hτg00, hτg10, hD00, hD10, map_add, map_one, map_mul]
      change c * (1 + τ y * τ t) + e * τ t = t * α₁_val + 1 * 0
      linear_combination ht_eq
    have h11' : (A * Matrix.GeneralLinearGroup.map τ g).val 1 1 =
        (g * TauCeti.diagGL ![α₁, α₂]).val 1 1 := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hg10, hg11, hτg01, hτg11, hD01, hD11]
      change c * τ y + e * 1 = t * 0 + 1 * α₂_val
      ring
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j
    · exact h00'
    · exact h01'
    · exact h10'
    · exact h11'
  exact ⟨g, α₁, α₂, hg11, hM_det, hg00_val, hy_val, ht_val, hα₂_sub, hα_prod, hconj⟩

end WildTwistedDiag

end Lib.HilbertGalois.BaseChange
