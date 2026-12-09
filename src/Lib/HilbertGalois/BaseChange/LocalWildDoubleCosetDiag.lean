module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.LocalWildTwistedDiag
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# (Twisted) diagonalization inside the level for the two Hecke double cosets

* `exists_locK1_twisted_diag`: every `A ∈ K₁(w^r) diag(x_L^M, 1) K₁(w^r)` (`M ≥ r > 0`) is
  `τ`-conjugate by some `g ∈ K₁(w^r)` to `diag(α₁, α₂)` with `v(α₁) = v(x_L)^M`, `v(α₂) = 1`;
* `exists_locWildLevel_conj_diag`: every `g ∈ K'_v diag(x^M, 1) K'_v` (`M ≥ r' > 0`) is conjugate
  by some `h ∈ K'_v` to `diag(μ₁, μ₂)` with `μ₁ ∈ x^M (𝓞_vˣ ∩ H)`, `μ₂ ∈ U₂` (refining
  `hensel_split_of_congruence_pow`).
Both follow from `exists_twisted_diag_of_entries` (with `τ = id` for the second).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildDoubleCosetDiag

variable {F : Type} [Field F] [NumberField F]

private lemma locGamma0_diag_mul_bounds {w : New.FinPlace F} {r M : ℕ} (hr : 0 < r)
    (hM : r ≤ M) {x : (New.LocField w)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {k₁ k₂ : GL (Fin 2) (New.LocField w)} (hk₁ : k₁ ∈ locGamma0 w r)
    (hk₂ : k₂ ∈ locGamma0 w r) :
    let A := k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂
    Valued.v (A.val 0 0) ≤ 1 ∧ Valued.v (A.val 0 1) ≤ 1 ∧
      Valued.v (A.val 1 0) ≤ WithZero.exp (-(r : ℤ)) ∧
      Valued.v (A.val 1 1 - k₁.val 1 1 * k₂.val 1 1) ≤ WithZero.exp (-(r : ℤ)) ∧
      Valued.v A.val.det = WithZero.exp (-(M : ℤ)) := by
  intro A
  obtain ⟨hk₁_le, hk₁_det, hk₁_10⟩ := mem_locGamma0_iff.mp hk₁
  obtain ⟨hk₂_le, hk₂_det, hk₂_10⟩ := mem_locGamma0_iff.mp hk₂
  have hxm_val : Valued.v (x ^ M).val = WithZero.exp (-(M : ℤ)) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  have hexp_le : WithZero.exp (-(M : ℤ)) ≤ WithZero.exp (-(r : ℤ)) :=
    WithZero.exp_le_exp.mpr (by omega)
  have hexp_lt1 : WithZero.exp (-(r : ℤ)) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hxm_le1 : Valued.v (x ^ M).val ≤ 1 := by
    rw [hxm_val]; exact hexp_le.trans hexp_lt1.le
  have hA_entry : ∀ i j, A.val i j =
      k₁.val i 0 * (x ^ M).val * k₂.val 0 j + k₁.val i 1 * k₂.val 1 j := fun i j ↦ by
    simp [A, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hA_entry 0 0]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_mul]
      exact mul_le_one' (mul_le_one' (hk₁_le 0 0) hxm_le1) (hk₂_le 0 0)
    · rw [Valuation.map_mul]
      exact mul_le_one' (hk₁_le 0 1) (hk₂_le 1 0)
  · rw [hA_entry 0 1]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_mul]
      exact mul_le_one' (mul_le_one' (hk₁_le 0 0) hxm_le1) (hk₂_le 0 1)
    · rw [Valuation.map_mul]
      exact mul_le_one' (hk₁_le 0 1) (hk₂_le 1 1)
  · rw [hA_entry 1 0]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_mul, hxm_val]
      exact (mul_le_of_le_one_right' (hk₂_le 0 0)).trans
        ((mul_le_of_le_one_left' (hk₁_le 1 0)).trans hexp_le)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hk₁_le 1 1)).trans hk₂_10
  · have hsub : A.val 1 1 - k₁.val 1 1 * k₂.val 1 1 = k₁.val 1 0 * (x ^ M).val * k₂.val 0 1 := by
      rw [hA_entry 1 1]; ring
    rw [hsub, Valuation.map_mul, Valuation.map_mul, hxm_val]
    exact (mul_le_of_le_one_right' (hk₂_le 0 1)).trans
      ((mul_le_of_le_one_left' (hk₁_10.trans hexp_lt1.le)).trans hexp_le)
  · have hdiag_det : (TauCeti.diagGL ![x ^ M, 1]).det = x ^ M := Units.ext (by simp)
    have hdet_eq : A.val.det = k₁.val.det * (x ^ M).val * k₂.val.det := by
      have : A.det = k₁.det * x ^ M * k₂.det := by simp [A, map_mul, hdiag_det]
      exact congrArg Units.val this
    rw [hdet_eq, Valuation.map_mul, Valuation.map_mul, hk₁_det, hk₂_det, one_mul, mul_one, hxm_val]

/-- **Twisted diagonalization inside `K₁(w^r)`** for `A ∈ K₁(w^r) diag(x_L^M, 1) K₁(w^r)`. -/
theorem exists_locK1_twisted_diag {w : New.FinPlace F} (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {p : ℕ} (hp : 0 < p)
    (hτ_pow : τ ^ p = 1) {r M : ℕ} (hr : 0 < r) (hM : r ≤ M) {x_L : (New.LocField w)ˣ}
    (hx_L : Valued.v x_L.val = WithZero.exp (-1)) {A : GL (Fin 2) (New.LocField w)}
    (hA : A ∈ (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
      {TauCeti.diagGL ![x_L ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w)))) :
    ∃ (g : GL (Fin 2) (New.LocField w)) (α₁ α₂ : (New.LocField w)ˣ), g ∈ locK1 w r ∧
      Valued.v (α₁ * x_L⁻¹ ^ M).val = 1 ∧ Valued.v α₂.val = 1 ∧
      g⁻¹ * A * Matrix.GeneralLinearGroup.map τ g = TauCeti.diagGL ![α₁, α₂] := by
  rw [Set.mem_mul] at hA
  obtain ⟨A₁, hA₁, k₂, hk₂, rfl⟩ := hA
  rw [Set.mem_mul] at hA₁
  obtain ⟨k₁, hk₁, d, hd, rfl⟩ := hA₁
  rw [Set.mem_singleton_iff] at hd; subst hd
  set ε : WithZero (Multiplicative ℤ) := WithZero.exp (-(r : ℤ))
  have hε : ε < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  obtain ⟨h00, h01, h10, h11_sub, hdet⟩ := locGamma0_diag_mul_bounds hr hM hx_L hk₁.1 hk₂.1
  have hk₁_11 : Valued.v (k₁.val 1 1) ≤ 1 := (mem_locGamma0_iff.mp hk₁.1).1 1 1
  have h11 : Valued.v ((k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1) = 1 := by
    have hk12_sub : Valued.v (k₁.val 1 1 * k₂.val 1 1 - 1) ≤ ε := by
      have hsplit : k₁.val 1 1 * k₂.val 1 1 - 1 =
          k₁.val 1 1 * (k₂.val 1 1 - 1) + (k₁.val 1 1 - 1) := by ring
      rw [hsplit]
      exact (Valuation.map_add _ _ _).trans
        (max_le (by rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' hk₁_11).trans hk₂.2) hk₁.2)
    have hsub1 : Valued.v ((k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1 - 1) ≤ ε := by
      have hsplit : (k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1 - 1 =
          ((k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1 - k₁.val 1 1 * k₂.val 1 1) +
            (k₁.val 1 1 * k₂.val 1 1 - 1) := by ring
      rw [hsplit]
      exact (Valuation.map_add _ _ _).trans (max_le h11_sub hk12_sub)
    rw [show (k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1 =
      ((k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1 - 1) + 1 by ring]
    rw [Valuation.map_add_eq_of_lt_right _ (by simpa using hsub1.trans_lt hε), map_one]
  have hdet_le : Valued.v (k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val.det ≤ ε := by
    rw [hdet]; exact WithZero.exp_le_exp.mpr (by omega)
  have hττ' : ∀ z : New.LocField w, τ ((τ ^ (p - 1)) z) = z := fun z ↦ by
    have hpow : τ * τ ^ (p - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hp, hτ_pow]
    exact congrFun (congrArg DFunLike.coe hpow) z
  obtain ⟨g, α₁, α₂, hg11, hgdet, hg00, hg01, hg10, hα₂_sub, hα_mul, hconj⟩ :=
    exists_twisted_diag_of_entries τ (τ ^ (p - 1)) hτ hττ' hε h00 h01 h10 h11 hdet_le
  have hg_mem : g ∈ locK1 w r := by
    refine ⟨mem_locGamma0_iff.mpr ⟨fun i j ↦ ?_, by simp [hgdet], hg10⟩, by simp [hg11]⟩
    fin_cases i <;> fin_cases j <;> simp [hg00, hg01, hg10.trans hε.le, hg11]
  have hα₂_val : Valued.v α₂.val = 1 := by
    rw [show α₂.val = (α₂.val - (k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1) +
      (k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1 by ring]
    rw [Valuation.map_add_eq_of_lt_right _ (hα₂_sub.trans_lt (hε.trans_eq h11.symm)), h11]
  have hα₁_val : Valued.v (α₁ * x_L⁻¹ ^ M).val = 1 := by
    have hmul_val : Valued.v α₁.val * Valued.v α₂.val = WithZero.exp (-(M : ℤ)) := by
      rw [← Valuation.map_mul, hα_mul, hdet]
    rw [hα₂_val, mul_one] at hmul_val
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Valuation.map_mul, map_pow, map_inv₀, hx_L, hmul_val]
    rw [← WithZero.exp_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
    simp
  exact ⟨g, α₁, α₂, hg_mem, hα₁_val, hα₂_val, hconj⟩

/-- **Diagonalization inside `K'_v`** for `g ∈ K'_v diag(x^M, 1) K'_v`. -/
theorem exists_locWildLevel_conj_diag {v : New.FinPlace F} {r' M : ℕ} (hr' : 0 < r')
    (hM : r' ≤ M) {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H) {g : GL (Fin 2) (New.LocField v)}
    (hg : g ∈ (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v))) *
      {TauCeti.diagGL ![x ^ M, 1]} *
      (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v)))) :
    ∃ (h : GL (Fin 2) (New.LocField v)) (μ₁ μ₂ : (New.LocField v)ˣ),
      h ∈ locWildLevel v r' H U₂ hU₂_unit hU₂_cong ∧ μ₂ ∈ U₂ ∧ μ₁ * x⁻¹ ^ M ∈ H ∧
      Valued.v (μ₁ * x⁻¹ ^ M).val = 1 ∧ h⁻¹ * g * h = TauCeti.diagGL ![μ₁, μ₂] := by
  rw [Set.mem_mul] at hg
  obtain ⟨g₁, hg₁, k₂, hk₂, rfl⟩ := hg
  rw [Set.mem_mul] at hg₁
  obtain ⟨k₁, hk₁, d, hd, rfl⟩ := hg₁
  rw [Set.mem_singleton_iff] at hd; subst hd
  rcases hk₁ with ⟨hk₁_γ, hk₁_det, u₁, hu₁, hu₁_eq⟩
  rcases hk₂ with ⟨hk₂_γ, hk₂_det, u₂, hu₂, hu₂_eq⟩
  set ε : WithZero (Multiplicative ℤ) := WithZero.exp (-(r' : ℤ))
  have hε : ε < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  obtain ⟨h00, h01, h10, h11_sub, hdet⟩ := locGamma0_diag_mul_bounds hr' hM hx hk₁_γ hk₂_γ
  let u₀ : (New.LocField v)ˣ := u₁ * u₂
  have hu₀_mem : u₀ ∈ U₂ := mul_mem hu₁ hu₂
  have hu₀_val : Valued.v u₀.val = 1 := hU₂_unit u₀ hu₀_mem
  have hg11_sub : Valued.v ((k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val 1 1 - u₀.val) ≤ ε := by
    simpa [u₀, Units.val_mul, hu₁_eq, hu₂_eq] using h11_sub
  have h11 : Valued.v ((k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val 1 1) = 1 := by
    rw [show (k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val 1 1 =
      ((k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val 1 1 - u₀.val) + u₀.val by ring]
    rw [Valuation.map_add_eq_of_lt_right _ (hg11_sub.trans_lt (hε.trans_eq hu₀_val.symm)), hu₀_val]
  have hdet_le : Valued.v (k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val.det ≤ ε := by
    rw [hdet]; exact WithZero.exp_le_exp.mpr (by omega)
  obtain ⟨h, μ₁, μ₂, hh11, hhdet, hh00, hh01, hh10, hμ₂_sub, hμ_mul, hconj⟩ :=
    exists_twisted_diag_of_entries (RingHom.id _) (RingHom.id _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hε h00 h01 h10 h11 hdet_le
  have hconj' : h⁻¹ * (k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂) * h = TauCeti.diagGL ![μ₁, μ₂] := by
    have hmap : Matrix.GeneralLinearGroup.map (RingHom.id (New.LocField v)) h = h := by
      ext i j; rfl
    rwa [hmap] at hconj
  have hh_mem : h ∈ locWildLevel v r' H U₂ hU₂_unit hU₂_cong := by
    refine ⟨mem_locGamma0_iff.mpr ⟨fun i j ↦ ?_, by simp [hhdet], hh10⟩, ?_, 1, one_mem U₂, by simp [hh11]⟩
    · fin_cases i <;> fin_cases j <;> simp [hh00, hh01, hh10.trans hε.le, hh11]
    · have hdet_one : Matrix.GeneralLinearGroup.det h = 1 := Units.ext hhdet
      rw [hdet_one]; exact one_mem H
  have hμ₂_U₂ : μ₂ ∈ U₂ := by
    have hz_val : Valued.v ((μ₂ * u₀⁻¹).val - 1) ≤ ε := by
      have hsplit : (μ₂ * u₀⁻¹).val - 1 =
          ((μ₂.val - (k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val 1 1) +
            ((k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val 1 1 - u₀.val)) * u₀⁻¹.val := by
        calc (μ₂ * u₀⁻¹).val - 1
            = μ₂.val * u₀⁻¹.val - u₀.val * u₀⁻¹.val := by simp [Units.val_mul]
          _ = ((μ₂.val - (k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val 1 1) +
              ((k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).val 1 1 - u₀.val)) * u₀⁻¹.val := by ring
      rw [hsplit, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, hu₀_val, inv_one, mul_one]
      exact (Valuation.map_add _ _ _).trans (max_le hμ₂_sub hg11_sub)
    obtain ⟨w, hw, hw_eq⟩ := hU₂_cong (μ₂ * u₀⁻¹).val hz_val
    have hμ₂_eq : μ₂ = u₀ * w := Units.ext (by
      rw [Units.val_mul, hw_eq, ← Units.val_mul, mul_comm μ₂ u₀⁻¹, mul_inv_cancel_left])
    rw [hμ₂_eq]; exact mul_mem hu₀_mem hw
  have hprod : μ₁ * x⁻¹ ^ M * μ₂ = k₁.det * k₂.det := by
    apply Units.ext
    have hdiag_det : (TauCeti.diagGL ![x ^ M, 1]).det = x ^ M := Units.ext (by simp)
    have hdet_g : (k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).det = k₁.det * x ^ M * k₂.det := by
      simp [map_mul, hdiag_det]
    calc (μ₁ * x⁻¹ ^ M * μ₂).val
        = (μ₁.val * μ₂.val) * (x⁻¹ ^ M).val := by simp [Units.val_mul]; ring
      _ = (k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂).det.val * (x⁻¹ ^ M).val := by rw [hμ_mul]; rfl
      _ = (k₁.det * x ^ M * k₂.det * (x ^ M)⁻¹).val := by rw [hdet_g, inv_pow, ← Units.val_mul]
      _ = (k₁.det * k₂.det).val := by
          rw [mul_assoc (k₁.det * x ^ M) k₂.det, mul_comm k₂.det, ← mul_assoc,
            mul_assoc k₁.det, mul_inv_cancel, mul_one]
  have hμ₁_H : μ₁ * x⁻¹ ^ M ∈ H := by
    have hmem : μ₁ * x⁻¹ ^ M = k₁.det * k₂.det * μ₂⁻¹ := by
      rw [← hprod, mul_assoc, mul_inv_cancel, mul_one]
    rw [hmem]
    exact mul_mem (mul_mem hk₁_det hk₂_det) (inv_mem (hU₂_H hμ₂_U₂))
  have hμ₁_val : Valued.v (μ₁ * x⁻¹ ^ M).val = 1 := by
    have hk₁_det_val : Valued.v k₁.val.det = 1 := (mem_locGamma0_iff.mp hk₁_γ).2.1
    have hk₂_det_val : Valued.v k₂.val.det = 1 := (mem_locGamma0_iff.mp hk₂_γ).2.1
    have hmul_val := congrArg (fun u : (New.LocField v)ˣ ↦ Valued.v u.val) hprod
    rw [Units.val_mul, Units.val_mul, Valuation.map_mul, Valuation.map_mul,
      hU₂_unit μ₂ hμ₂_U₂, mul_one] at hmul_val
    rw [Units.val_mul, Valuation.map_mul, hmul_val,
      show (k₁.det * k₂.det : (New.LocField v)ˣ).val = k₁.val.det * k₂.val.det from rfl,
      Valuation.map_mul, hk₁_det_val, hk₂_det_val, mul_one]
  exact ⟨h, μ₁, μ₂, hh_mem, hμ₂_U₂, hμ₁_H, hμ₁_val, hconj'⟩

end WildDoubleCosetDiag

end Lib.HilbertGalois.BaseChange
