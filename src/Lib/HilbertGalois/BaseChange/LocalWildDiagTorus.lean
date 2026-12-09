module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Diagonal matrices: (twisted) centralizers and level membership

* `diag_of_twisted_conj_diagGL`: a `τ`-conjugator between two diagonal matrices with strictly
  ordered valuations is diagonal;
* `mem_locCentralizer_diagGL_iff`, `mem_locTwistedCentralizer_diagGL_iff`: the (twisted)
  centralizer of a regular diagonal matrix is the (`τ`-fixed) diagonal torus;
* `diagGL_mem_locK1`, `diagGL_mem_locWildLevel`: `diag(u, 1)` lies in the level subgroups.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildDiagTorus

variable {F : Type} [Field F] [NumberField F]

/-- If `y⁻¹ diag(β₁, β₂) τ(y) = diag(ζ₁, ζ₂)` with `v(β₁) < v(β₂)`, `v(ζ₁) < v(ζ₂)` and `τ`
valuation preserving, then `y` is diagonal and `β_i τ(y_ii) = y_ii ζ_i`. -/
theorem diag_of_twisted_conj_diagGL {v : New.FinPlace F} (τ : New.LocField v →+* New.LocField v)
    (hτ : ∀ z : New.LocField v, Valued.v (τ z) = Valued.v z)
    {y : GL (Fin 2) (New.LocField v)} {β₁ β₂ ζ₁ ζ₂ : (New.LocField v)ˣ}
    (hβ : Valued.v β₁.val < Valued.v β₂.val) (hζ : Valued.v ζ₁.val < Valued.v ζ₂.val)
    (hy : y⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ y =
      TauCeti.diagGL ![ζ₁, ζ₂]) :
    y.val 0 1 = 0 ∧ y.val 1 0 = 0 ∧ β₁.val * τ (y.val 0 0) = y.val 0 0 * ζ₁.val ∧
      β₂.val * τ (y.val 1 1) = y.val 1 1 * ζ₂.val := by
  have hmul : TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ y =
      y * TauCeti.diagGL ![ζ₁, ζ₂] := by
    calc TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ y
        = y * (y⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ y) := by group
      _ = y * TauCeti.diagGL ![ζ₁, ζ₂] := by rw [hy]
  have hentry (i j : Fin 2) :
      (TauCeti.diagGL ![β₁, β₂]).val i i * τ (y.val i j) =
        y.val i j * (TauCeti.diagGL ![ζ₁, ζ₂]).val j j := by
    have h := congrArg (fun g : GL (Fin 2) (New.LocField v) ↦ g.val i j) hmul
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.GeneralLinearGroup.map_apply] using h
  have h00 : β₁.val * τ (y.val 0 0) = y.val 0 0 * ζ₁.val := by simpa using hentry 0 0
  have h01 : β₁.val * τ (y.val 0 1) = y.val 0 1 * ζ₂.val := by simpa using hentry 0 1
  have h10 : β₂.val * τ (y.val 1 0) = y.val 1 0 * ζ₁.val := by simpa using hentry 1 0
  have h11 : β₂.val * τ (y.val 1 1) = y.val 1 1 * ζ₂.val := by simpa using hentry 1 1
  have hval_eq {x : New.LocField v} {α γ : (New.LocField v)ˣ}
      (hx : x ≠ 0) (heq : α.val * τ x = x * γ.val) : Valued.v α.val = Valued.v γ.val := by
    have hv := congrArg Valued.v heq
    rw [Valuation.map_mul, Valuation.map_mul, hτ x, mul_comm (Valued.v x)] at hv
    exact mul_right_cancel₀ ((Valuation.ne_zero_iff Valued.v).mpr hx) hv
  have hdet : y.val 0 0 * y.val 1 1 - y.val 0 1 * y.val 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact (Matrix.GeneralLinearGroup.det y).ne_zero
  have hy01 : y.val 0 1 = 0 := by
    by_contra hb
    have hβ₁ζ₂ := hval_eq hb h01
    by_cases ha : y.val 0 0 = 0
    · have hc : y.val 1 0 ≠ 0 := by intro hc; apply hdet; simp [ha, hc]
      have hβ₂ζ₁ := hval_eq hc h10
      exact absurd (hβ.trans (hβ₂ζ₁.symm ▸ hζ)) (by rw [hβ₁ζ₂]; exact lt_irrefl _)
    · have hβ₁ζ₁ := hval_eq ha h00
      exact hζ.ne (hβ₁ζ₁.symm.trans hβ₁ζ₂)
  have hd : y.val 1 1 ≠ 0 := by
    intro hd; apply hdet; simp [hy01, hd]
  have hy10 : y.val 1 0 = 0 := by
    by_contra hc
    have hβ₂ζ₁ := hval_eq hc h10
    have hβ₂ζ₂ := hval_eq hd h11
    exact hζ.ne (hβ₂ζ₁.symm.trans hβ₂ζ₂)
  exact ⟨hy01, hy10, h00, h11⟩

/-- The centralizer of `diag(a, b)`, `a ≠ b`, consists of the diagonal matrices. -/
theorem mem_locCentralizer_diagGL_iff {v : New.FinPlace F} {a b : (New.LocField v)ˣ}
    (hab : a ≠ b) {h : GL (Fin 2) (New.LocField v)} :
    h ∈ locCentralizer (TauCeti.diagGL ![a, b]) ↔ h.val 0 1 = 0 ∧ h.val 1 0 = 0 := by
  constructor
  · intro hh
    change h⁻¹ * TauCeti.diagGL ![a, b] * h = TauCeti.diagGL ![a, b] at hh
    have hcomm : TauCeti.diagGL ![a, b] * h = h * TauCeti.diagGL ![a, b] := by
      calc TauCeti.diagGL ![a, b] * h
          = h * (h⁻¹ * TauCeti.diagGL ![a, b] * h) := by group
        _ = h * TauCeti.diagGL ![a, b] := by rw [hh]
    have hab' : a.val - b.val ≠ 0 := sub_ne_zero.mpr (Units.val_injective.ne hab)
    have h01 : a.val * h.val 0 1 = h.val 0 1 * b.val := by
      have e := congrArg (fun g : GL (Fin 2) (New.LocField v) ↦ g.val 0 1) hcomm
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using e
    have h10 : b.val * h.val 1 0 = h.val 1 0 * a.val := by
      have e := congrArg (fun g : GL (Fin 2) (New.LocField v) ↦ g.val 1 0) hcomm
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using e
    refine ⟨?_, ?_⟩
    · have : (a.val - b.val) * h.val 0 1 = 0 := by linear_combination h01
      exact (mul_eq_zero.mp this).resolve_left hab'
    · have : (a.val - b.val) * h.val 1 0 = 0 := by linear_combination -h10
      exact (mul_eq_zero.mp this).resolve_left hab'
  · rintro ⟨h01, h10⟩
    change h⁻¹ * TauCeti.diagGL ![a, b] * h = TauCeti.diagGL ![a, b]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    ext i j
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h01, h10, mul_comm]

/-- The `τ`-twisted centralizer of `diag(β₁, β₂)`, `v(β₁) < v(β₂)`, consists of the diagonal
matrices with `τ`-fixed entries (in particular it does not depend on `β₁, β₂`). -/
theorem mem_locTwistedCentralizer_diagGL_iff {v : New.FinPlace F}
    (τ : New.LocField v →+* New.LocField v)
    (hτ : ∀ z : New.LocField v, Valued.v (τ z) = Valued.v z) {β₁ β₂ : (New.LocField v)ˣ}
    (hβ : Valued.v β₁.val < Valued.v β₂.val) {h : GL (Fin 2) (New.LocField v)} :
    h ∈ locTwistedCentralizer τ (TauCeti.diagGL ![β₁, β₂]) ↔
      h.val 0 1 = 0 ∧ h.val 1 0 = 0 ∧ τ (h.val 0 0) = h.val 0 0 ∧ τ (h.val 1 1) = h.val 1 1 := by
  constructor
  · intro hh
    obtain ⟨h01, h10, h00, h11⟩ := diag_of_twisted_conj_diagGL τ hτ hβ hβ hh
    refine ⟨h01, h10, ?_, ?_⟩
    · exact mul_left_cancel₀ β₁.ne_zero (h00.trans (mul_comm _ _))
    · exact mul_left_cancel₀ β₂.ne_zero (h11.trans (mul_comm _ _))
  · rintro ⟨h01, h10, h00, h11⟩
    change h⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ h =
      TauCeti.diagGL ![β₁, β₂]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    ext i j
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.map_apply, h01, h10, h00, h11, mul_comm]

/-- `diag(u, 1) ∈ K₁(v^r)` for a unit `u`. -/
theorem diagGL_mem_locK1 {v : New.FinPlace F} (r : ℕ) {u : (New.LocField v)ˣ}
    (hu : Valued.v u.val = 1) : TauCeti.diagGL ![u, 1] ∈ locK1 v r := by
  let u' : (New.LocInt v)ˣ :=
    { val := ⟨u.val, New.mem_LocInt.mpr hu.le⟩
      inv := ⟨u⁻¹.val, New.mem_LocInt.mpr (by simp [hu])⟩
      val_inv := Subtype.ext u.val_inv
      inv_val := Subtype.ext u.inv_val }
  have hmap : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))
      (TauCeti.diagGL ![u', 1]) = TauCeti.diagGL ![u, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u']
  refine ⟨⟨TauCeti.diagGL ![u', 1], hmap, by simp⟩, by simp⟩

/-- `diag(u, 1) ∈ K'_v` for a unit `u ∈ H`. -/
theorem diagGL_mem_locWildLevel {v : New.FinPlace F} {r' : ℕ} {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    {u : (New.LocField v)ˣ} (hu : Valued.v u.val = 1) (huH : u ∈ H) :
    TauCeti.diagGL ![u, 1] ∈ locWildLevel v r' H U₂ hU₂_unit hU₂_cong := by
  refine ⟨(diagGL_mem_locK1 r' hu).1, ?_, 1, one_mem _, by simp⟩
  have hdet : Matrix.GeneralLinearGroup.det (TauCeti.diagGL ![u, 1]) = u := by
    ext
    simp
  rw [hdet]
  exact huH

end WildDiagTorus

end Lib.HilbertGalois.BaseChange
