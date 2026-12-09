module

public import Lib.AlgebraicGeometry.Degeneration.ThetaFourierBasis
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Heisenberg Translation Operators on Theta Spaces

Defines the Heisenberg translation operators `thetaTranslate x χ_x c` on `EntireLaurent K g`,
proves composition, commutator, and iteration formulas, and establishes invariance and action on
the canonical Fourier basis `thetaBasis` of `ThetaSpace a` under the compatibility condition.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

section Helpers
private lemma evalChar_zsmul {G : Type*} [CommGroup G] {g : ℕ} (k : ℤ) (m : Fin g → ℤ) (x : Fin g → G) :
    evalChar (k • m) x = evalChar m x ^ k := by
  simp only [evalChar, Pi.smul_apply, smul_eq_mul]; simp_rw [mul_comm k, zpow_mul]; rw [← Finset.prod_zpow]
end Helpers

section Heisenberg
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

/-- Heisenberg translation operator `(T_{x,χ_x,c} f)(z) = c · z^{χ_x} · f(x · z)`. -/
def thetaTranslate (x : Fin g → Kˣ) (χ_x : Fin g → ℤ) (c : Kˣ) (f : EntireLaurent K g) : EntireLaurent K g :=
  EntireLaurent.monomial χ_x (c : K) * EntireLaurent.translate x f

theorem thetaTranslate_coeff (x : Fin g → Kˣ) (χ_x : Fin g → ℤ) (c : Kˣ) (f : EntireLaurent K g) (m : Fin g → ℤ) :
    (thetaTranslate x χ_x c f).coeff m = (c : K) * (evalChar (m - χ_x) x).val * f.coeff (m - χ_x) := by
  rw [thetaTranslate, EntireLaurent.mul_coeff, tsum_eq_single χ_x (fun a ha ↦ by simp [ha])]
  simp only [EntireLaurent.monomial_coeff, ↓reduceIte, EntireLaurent.translate_coeff]; ring

@[simp] theorem thetaTranslate_coeff_add (x : Fin g → Kˣ) (χ_x : Fin g → ℤ) (c : Kˣ) (f : EntireLaurent K g) (m : Fin g → ℤ) :
    (thetaTranslate x χ_x c f).coeff (m + χ_x) = (c : K) * (evalChar m x).val * f.coeff m := by
  rw [thetaTranslate_coeff, add_sub_cancel_right]

theorem thetaTranslate_comp (x₁ x₂ : Fin g → Kˣ) (χ₁ χ₂ : Fin g → ℤ) (c₁ c₂ : Kˣ) (f : EntireLaurent K g) :
    thetaTranslate x₁ χ₁ c₁ (thetaTranslate x₂ χ₂ c₂ f) =
      thetaTranslate (x₁ * x₂) (χ₁ + χ₂) (c₁ * c₂ * evalChar χ₂ x₁) f := by
  ext m
  simp only [thetaTranslate_coeff, sub_add_eq_sub_sub, Units.val_mul, evalChar_mul]
  have hev : (evalChar χ₂ x₁).val * (evalChar (m - χ₁ - χ₂) x₁).val = (evalChar (m - χ₁) x₁).val := by
    rw [← Units.val_mul, ← evalChar_add]; congr 2; abel
  calc (c₁ : K) * (evalChar (m - χ₁) x₁).val * ((c₂ : K) * (evalChar (m - χ₁ - χ₂) x₂).val * f.coeff (m - χ₁ - χ₂))
      = (c₁ : K) * (c₂ : K) * (evalChar (m - χ₁) x₁).val * (evalChar (m - χ₁ - χ₂) x₂).val * f.coeff (m - χ₁ - χ₂) := by ring
    _ = _ := by rw [← hev]; ring

theorem thetaTranslate_commutator (x₁ x₂ : Fin g → Kˣ) (χ₁ χ₂ : Fin g → ℤ) (c₁ c₂ : Kˣ) (f : EntireLaurent K g) :
    thetaTranslate x₁ χ₁ c₁ (thetaTranslate x₂ χ₂ c₂ f) =
      ((evalChar χ₂ x₁ * (evalChar χ₁ x₂)⁻¹ : Kˣ) : K) • thetaTranslate x₂ χ₂ c₂ (thetaTranslate x₁ χ₁ c₁ f) := by
  rw [thetaTranslate_comp, thetaTranslate_comp]
  ext m
  rw [EntireLaurent.smul_coeff, thetaTranslate_coeff, thetaTranslate_coeff, mul_comm x₁ x₂, add_comm χ₁ χ₂]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  have hinv : (evalChar χ₁ x₂).val⁻¹ * (evalChar χ₁ x₂).val = 1 := inv_mul_cancel₀ (evalChar χ₁ x₂).ne_zero
  calc (c₁ : K) * (c₂ : K) * (evalChar χ₂ x₁).val * (evalChar (m - (χ₂ + χ₁)) (x₂ * x₁)).val * f.coeff (m - (χ₂ + χ₁))
      = (evalChar χ₂ x₁).val * 1 * ((c₂ : K) * (c₁ : K)) * (evalChar (m - (χ₂ + χ₁)) (x₂ * x₁)).val * f.coeff (m - (χ₂ + χ₁)) := by ring
    _ = (evalChar χ₂ x₁).val * ((evalChar χ₁ x₂).val⁻¹ * (evalChar χ₁ x₂).val) * ((c₂ : K) * (c₁ : K)) *
          (evalChar (m - (χ₂ + χ₁)) (x₂ * x₁)).val * f.coeff (m - (χ₂ + χ₁)) := by rw [hinv]
    _ = _ := by ring

theorem thetaTranslate_iterate (x : Fin g → Kˣ) (χ_x : Fin g → ℤ) (c : Kˣ) (f : EntireLaurent K g) (N : ℕ) :
    (thetaTranslate x χ_x c)^[N] f =
      thetaTranslate (x ^ N) ((N : ℤ) • χ_x) (c ^ N * evalChar χ_x x ^ ((N : ℤ) * ((N : ℤ) - 1) / 2)) f := by
  induction N with
  | zero => ext m; simp [thetaTranslate_coeff]
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, thetaTranslate_comp, ← pow_succ']
    have hN : χ_x + (N : ℤ) • χ_x = ((N : ℤ) + 1) • χ_x := by rw [add_smul, one_smul, add_comm]
    have hk : (N : ℤ) * ((N : ℤ) - 1) / 2 + (N : ℤ) = ((N : ℤ) + 1) * (((N : ℤ) + 1) - 1) / 2 :=
      Int.eq_ediv_of_mul_eq_right two_ne_zero (by rw [mul_add, Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd]; ring)
    have hc : c * (c ^ N * evalChar χ_x x ^ ((N : ℤ) * ((N : ℤ) - 1) / 2)) * evalChar ((N : ℤ) • χ_x) x =
        c ^ (N + 1) * evalChar χ_x x ^ (((N : ℤ) + 1) * (((N : ℤ) + 1) - 1) / 2) := by
      rw [evalChar_zsmul, ← hk, zpow_add, pow_succ']; ac_rfl
    simp only [Nat.cast_succ]
    rw [hN, hc]

theorem thetaTranslate_mem_thetaSpace {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)
    {x : Fin g → Kˣ} {χ_x : Fin g → ℤ} (c : Kˣ) (hcompat : ∀ y : Y, evalChar χ_x y.1 = evalChar (a.φ y) x)
    {f : EntireLaurent K g} (hf : f ∈ ThetaSpace a) : thetaTranslate x χ_x c f ∈ ThetaSpace a := by
  rw [mem_thetaSpace_iff, a.isEquivariant_iff_coeff] at hf ⊢
  intro y m
  rw [thetaTranslate_coeff, thetaTranslate_coeff, add_sub_right_comm, hf y (m - χ_x)]
  have hev : (evalChar (m - χ_x + a.φ y) x).val * (evalChar (m - χ_x) y.1).val =
      (evalChar m y.1).val * (evalChar (m - χ_x) x).val := by
    rw [evalChar_add, ← Units.val_mul, ← Units.val_mul]; congr 1
    rw [← hcompat y, mul_assoc, ← evalChar_add, add_sub_cancel, mul_comm]
  calc (c : K) * (evalChar (m - χ_x + a.φ y) x).val * ((a.d y : K) * (evalChar (m - χ_x) y.1).val * f.coeff (m - χ_x))
      = (c : K) * (a.d y : K) * ((evalChar (m - χ_x + a.φ y) x).val * (evalChar (m - χ_x) y.1).val) * f.coeff (m - χ_x) := by ring
    _ = _ := by rw [hev]; ring

/-- Heisenberg translation operator as a `K`-linear endomorphism of `ThetaSpace a`. -/
def thetaTranslateLinear {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)
    (x : Fin g → Kˣ) (χ_x : Fin g → ℤ) (c : Kˣ) (hcompat : ∀ y : Y, evalChar χ_x y.1 = evalChar (a.φ y) x) :
    ThetaSpace a →ₗ[K] ThetaSpace a where
  toFun f := ⟨thetaTranslate x χ_x c f.1, thetaTranslate_mem_thetaSpace a c hcompat f.2⟩
  map_add' f₁ f₂ := Subtype.ext <| by simp [thetaTranslate, map_add, mul_add]
  map_smul' r f := Subtype.ext <| by simp [thetaTranslate, map_smul, Algebra.mul_smul_comm]

theorem thetaTranslate_thetaBasis {Y : Subgroup (Fin g → Kˣ)} {a : EntireAutomorphyFactor K g Y} (ha : a.IsAmple)
    {x : Fin g → Kˣ} {χ_x : Fin g → ℤ} (c : Kˣ) (hcompat : ∀ y : Y, evalChar χ_x y.1 = evalChar (a.φ y) x)
    (χ : Fin g → ℤ) :
    thetaTranslate x χ_x c (a.thetaBasis ha χ) = ((c : K) * (evalChar χ x).val) • a.thetaBasis ha (χ + χ_x) := by
  ext m
  rw [thetaTranslate_coeff, EntireLaurent.smul_coeff]
  by_cases hm : m - (χ + χ_x) ∈ a.polRange
  · obtain ⟨y, hy⟩ := hm
    have hm1 : m - χ_x = χ + a.φ y := by rw [hy]; abel
    have hm2 : m = (χ + χ_x) + a.φ y := by rw [hy]; abel
    rw [hm1, a.thetaBasis_coeff_add_φ, hm2, a.thetaBasis_coeff_add_φ, evalChar_add, evalChar_add, ← hcompat y]
    simp only [Units.val_mul]; ring
  · have hm' : m - χ_x - χ ∉ a.polRange := by simpa [sub_add_eq_sub_sub, add_comm χ χ_x] using hm
    rw [a.thetaBasis_coeff_eq_zero ha hm', a.thetaBasis_coeff_eq_zero ha hm, mul_zero, mul_zero]
end Heisenberg

end Lib.AlgebraicGeometry.Degeneration
