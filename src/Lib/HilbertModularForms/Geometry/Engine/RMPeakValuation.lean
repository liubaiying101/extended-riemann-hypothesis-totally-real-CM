module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordNorm
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordParity
import Lib.HilbertModularForms.Geometry.Engine.RMRiemannOneZero
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.Speed
import Mathlib.Algebra.Order.Star.Real

/-!
# Peak Pattern of the RM Theta Constants under Good Reduction

Under `HasGoodReduction` at `v` with `v |T| = 1`, every index `s` is `u + (s - u)` with the theta
constants `θ_u(0)`, `θ_{-u}(0)`, `θ_{s-u}(0)` all of largest valuation (CM-free analogue of
`New.ThetaTori.ThetaTorus.exists_forall_valuation_thetaCoord_zero_le`). The proof combines the
`(1, 0)`-tuple Riemann relation with the multiplicative sup norm.
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rm_mul_sizeAt_le_inf_mul_thetaNorm_pow (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {v : Valuation ℂ ℝ≥0} {s o u : RMLevelIndex P e (r * r * n)} {k : ℕ} (hr_eq : r = 2 + k + 1)
    (hv : v (Nat.card (RMLevelIndex P e (r * r * n))) = 1)
    (ho : ∀ t : RMLevelIndex P e (r * r * n), v (rmLevelThetaCoord P e n r τ t 0) ≤ v (rmLevelThetaCoord P e n r τ o 0))
    (hu : ∀ t : RMLevelIndex P e (r * r * n), v (rmLevelThetaCoord P e n r τ (s - t) 0) ⊓ v (rmLevelThetaCoord P e n r τ (-t) 0) ≤
      v (rmLevelThetaCoord P e n r τ (s - u) 0) ⊓ v (rmLevelThetaCoord P e n r τ (-u) 0))
    (h_top : rmLevelThetaCoord P e n r τ o 0 ≠ 0) (z : torsionPoints (rmLattice P τ)) :
    v (rmLevelThetaCoord P e n r τ o 0) *
        (LatticeForm.sizeAt (L := rmLattice P τ) v (rmAutomorphyForm e (r * r * n) τ) (rmLevelThetaCoord P e n r τ s) z *
          LatticeForm.sizeAt (L := rmLattice P τ) v (rmAutomorphyForm e (r * r * n) τ) (rmLevelThetaCoord P e n r τ (r • o - s)) z *
          LatticeForm.sizeAt (L := rmLattice P τ) v ((k + 1) • rmAutomorphyForm e (r * r * n) τ) (rmLevelThetaCoord P e n r τ 0 ^ (k + 1)) z) ≤
      (v (rmLevelThetaCoord P e n r τ (s - u) 0) ⊓ v (rmLevelThetaCoord P e n r τ (-u) 0)) *
        LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ 0) ^ r := by
  have hr0 : r ≠ 0 := by omega
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr0 hr0) hn.pos.ne')
  let : Fintype (RMLevelIndex P e (r * r * n)) := Fintype.ofFinite _
  set B := rmAutomorphyForm e (r * r * n) τ
  set θ := rmLevelThetaCoord P e n r τ
  set top : ℝ≥0 := v (θ o 0)
  set best : ℝ≥0 := v (θ (s - u) 0) ⊓ v (θ (-u) 0)
  set ρ : ℝ≥0 := LatticeForm.thetaNorm (L := rmLattice P τ) B v (θ 0)
  set φ := LatticeForm.sizeAt (L := rmLattice P τ) v B (θ s) *
    LatticeForm.sizeAt (L := rmLattice P τ) v B (θ (r • o - s)) *
    LatticeForm.sizeAt (L := rmLattice P τ) v ((k + 1) • B) (θ 0 ^ (k + 1))
  let κ : Type := Option (Fin 2 ⊕ Fin k)
  let μ : κ → RMLevelIndex P e (r * r * n) :=
    fun i ↦ i.elim (r • o - s) (Sum.elim ![s, 0] 0)
  have hK : Fintype.card κ = r := by simp [κ, hr_eq]
  have hμ : ∑ i : κ, μ i = r • o := by simp [κ, μ]
  obtain ⟨c, -, h_riemann⟩ := rmLevelRiemann_oneZero P he hn hr τ hK o μ hμ (z : RMComplexSpace F)
  have hc_le : ∀ m : ℕ, v (m : ℂ) ≤ 1 :=
    Nat.rec (by simp) fun _ ih ↦ by
      rw [Nat.cast_succ]
      exact (v.map_add _ _).trans (max_le ih v.map_one.le)
  have h_le (t : RMLevelIndex P e (r * r * n)) :
      v (θ t z) ≤ v (Complex.exp (B z z / 2)) * ρ :=
    valuation_rmLevelThetaCoord_le P he hn hr τ v t z
  have h_bound :
      v ((Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) * θ o 0 ^ r * ∏ i : κ, θ (μ i) z) ≤
        best * top ^ (k + 2) * (v (Complex.exp (B z z / 2)) * ρ) ^ r := by
    rw [h_riemann, map_mul]
    calc v (c : ℂ) * v (∑ t : RMLevelIndex P e (r * r * n),
            (∏ i : κ, θ (μ i - t) 0) * θ (o + t) z ^ r)
        ≤ 1 * v (∑ t : RMLevelIndex P e (r * r * n),
            (∏ i : κ, θ (μ i - t) 0) * θ (o + t) z ^ r) := by grw [hc_le c]
      _ = v (∑ t : RMLevelIndex P e (r * r * n),
            (∏ i : κ, θ (μ i - t) 0) * θ (o + t) z ^ r) := one_mul _
      _ ≤ best * top ^ (k + 2) * (v (Complex.exp (B z z / 2)) * ρ) ^ r := by
        refine v.map_sum_le fun t _ ↦ ?_
        have h_pair : v (θ (s - t) 0) * v (θ (-t) 0) ≤ best * top := by
          grw [← min_mul_max, hu t, max_le (ho (s - t)) (ho (-t))]
        calc v ((∏ i : κ, θ (μ i - t) 0) * θ (o + t) z ^ r)
            = v (θ (r • o - s - t) 0) * (v (θ (s - t) 0) * v (θ (-t) 0) * v (θ (-t) 0) ^ k) *
                v (θ (o + t) z) ^ r := by simp [κ, μ]
          _ ≤ top * (best * top * top ^ k) * (v (Complex.exp (B z z / 2)) * ρ) ^ r := by
              grw [h_pair, ho (r • o - s - t), ho (-t), h_le (o + t)]
          _ = best * top ^ (k + 2) * (v (Complex.exp (B z z / 2)) * ρ) ^ r := by ring
  have h_e_pos : 0 < v (Complex.exp (B z z / 2)) := by
    simp [Valuation.pos_iff, Complex.exp_ne_zero]
  have h_top_pos : 0 < top := by simpa [top, Valuation.pos_iff] using h_top
  have h_φ : φ z * v (Complex.exp (B z z / 2)) ^ r = v (∏ i : κ, θ (μ i) z) := by
    simp only [φ, Pi.mul_apply, sizeAt_pow, Pi.pow_apply]
    simp [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, κ, μ, hr_eq, Complex.exp_neg,
      field, pow_add, mul_pow]
  have h_const : v ((Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) * θ o 0 ^ r) = top ^ r := by
    rw [map_mul, ← Nat.card_eq_fintype_card, hv, one_mul, map_pow]
  refine le_of_mul_le_mul_left ?_ (mul_pos (pow_pos h_top_pos (k + 2)) (pow_pos h_e_pos r))
  calc top ^ (k + 2) * v (Complex.exp (B z z / 2)) ^ r * (top * φ z)
      = v ((Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) * θ o 0 ^ r * ∏ i : κ, θ (μ i) z) := by
        rw [map_mul, h_const, ← h_φ, hr_eq]
        ring
    _ ≤ best * top ^ (k + 2) * (v (Complex.exp (B z z / 2)) * ρ) ^ r := h_bound
    _ = top ^ (k + 2) * v (Complex.exp (B z z / 2)) ^ r * (best * ρ ^ r) := by ring

theorem exists_forall_valuation_rmLevelThetaCoord_zero_le (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (hr3 : 3 ≤ r) {v : Valuation ℂ ℝ≥0}
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r)
    (hv : v (Nat.card (RMLevelIndex P e (r * r * n))) = 1) (s : RMLevelIndex P e (r * r * n)) :
    ∃ u : RMLevelIndex P e (r * r * n), ∀ i ∈ [u, -u, s - u], ∀ t : RMLevelIndex P e (r * r * n),
      v (rmLevelThetaCoord P e n r τ t 0) ≤ v (rmLevelThetaCoord P e n r τ i 0) := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hr0 : r ≠ 0 := by omega
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr0 hr0) hn.pos.ne')
  obtain ⟨k, hr_eq⟩ : ∃ k : ℕ, r = 2 + k + 1 := Nat.exists_eq_add_of_lt (by omega)
  set B := rmAutomorphyForm e (r * r * n) τ
  set θ := rmLevelThetaCoord P e n r τ
  obtain ⟨o, ho⟩ := Finite.exists_max fun t : RMLevelIndex P e (r * r * n) ↦ v (θ t 0)
  obtain ⟨u, hu⟩ := Finite.exists_max fun t : RMLevelIndex P e (r * r * n) ↦
    v (θ (s - t) 0) ⊓ v (θ (-t) 0)
  set top : ℝ≥0 := v (θ o 0)
  set best : ℝ≥0 := v (θ (s - u) 0) ⊓ v (θ (-u) 0)
  have h_best : top ≤ best := by
    set ρ : ℝ≥0 := LatticeForm.thetaNorm (L := rmLattice P τ) B v (θ 0)
    have hρ : 0 < ρ := rmLevelThetaCoord_thetaNorm_pos P he hn hr τ v 0
    have h_top : θ o 0 ≠ 0 := by
      intro h_zero
      obtain ⟨t₀, ht₀⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ (by omega) 0
      have hle : v (θ t₀ 0) ≤ 0 := (ho t₀).trans_eq (by simp [top, h_zero])
      exact ht₀ (v.zero_iff.mp (nonpos_iff_eq_zero.mp hle))
    have h_size_mem (t : RMLevelIndex P e (r * r * n)) :
        LatticeForm.sizeAt (L := rmLattice P τ) v B (θ t) ∈ LatticeForm.sizes (L := rmLattice P τ) v B :=
      .of_mem_thetaSpace G.toIsAmpleType (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ t)
    set φ := LatticeForm.sizeAt (L := rmLattice P τ) v B (θ s) *
      LatticeForm.sizeAt (L := rmLattice P τ) v B (θ (r • o - s)) *
      LatticeForm.sizeAt (L := rmLattice P τ) v ((k + 1) • B) (θ 0 ^ (k + 1))
    have h_sz_mul :
        LatticeForm.sizeAt (L := rmLattice P τ) v B (θ s) *
            LatticeForm.sizeAt (L := rmLattice P τ) v B (θ (r • o - s)) ∈
          LatticeForm.sizes (L := rmLattice P τ) v (B + B) := by
      simpa [Pi.mul_def] using mul_shift_mem_sizes (h_size_mem s) (h_size_mem (r • o - s)) 0
    have h_norm : iSup φ = ρ ^ r := by
      rw [G.hasMultiplicativeNorm h_sz_mul
          (.of_mem_thetaSpace (G.toIsAmpleType.nsmul k.succ_ne_zero)
            (thetaSpace.pow (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ 0) _)),
        G.hasMultiplicativeNorm (h_size_mem _) (h_size_mem _)]
      change LatticeForm.thetaNorm (L := rmLattice P τ) B v (θ s) *
          LatticeForm.thetaNorm (L := rmLattice P τ) B v (θ (r • o - s)) *
          LatticeForm.thetaNorm (L := rmLattice P τ) ((k + 1) • B) v (θ 0 ^ (k + 1)) = ρ ^ r
      rw [rmLevelThetaCoord_thetaNorm_eq P he hn hr τ v s,
        rmLevelThetaCoord_thetaNorm_eq P he hn hr τ v (r • o - s),
        rmLevelThetaCoord_pow_thetaNorm_eq P he hn hr τ v 0 (k + 1)]
      change ρ * ρ * ρ ^ (k + 1) = ρ ^ r
      rw [hr_eq]
      ring
    have h_value : ∀ z : torsionPoints (rmLattice P τ), top * φ z ≤ best * ρ ^ r :=
      rm_mul_sizeAt_le_inf_mul_thetaNorm_pow P he hn hr τ hr_eq hv ho hu h_top
    exact le_of_mul_le_mul_right (by simpa [h_norm] using mul_iSup_le h_value) (pow_pos hρ r)
  refine ⟨u, List.forall_mem_cons.mpr ⟨fun t ↦ ?_,
    List.forall_mem_cons.mpr ⟨fun t ↦ (ho t).trans (h_best.trans inf_le_right),
      List.forall_mem_cons.mpr ⟨fun t ↦ (ho t).trans (h_best.trans inf_le_left),
        fun _ h ↦ nomatch h⟩⟩⟩⟩
  calc v (θ t 0) ≤ top := ho t
    _ ≤ best := h_best
    _ ≤ v (θ (-u) 0) := inf_le_right
    _ = v (θ u 0) := (valuation_rmLevelThetaCoord_neg_zero P he hn hr τ v u).symm

end Lib.HilbertModularForms.Geometry.Engine
