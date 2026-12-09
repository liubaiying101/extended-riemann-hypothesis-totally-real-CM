module

public import Lib.Adelic.Unitary.Defs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Explicit Skolem–Noether for `M₂(K)` and `GL₂(𝓞_w)`-normalizers

Provides `skolem_noether_mat2` and `skolem_noether_int_of_conj_localIntGL`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Explicit Skolem–Noether for `M₂(K)`: every `K`-algebra automorphism of `M₂(K)` is conjugation
by an element of `GL₂(K)`. -/
theorem skolem_noether_mat2 {K : Type*} [Field K]
    (α : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :
    ∃ h : GL (Fin 2) K, ∀ M : Matrix (Fin 2) (Fin 2) K, α M = h.1 * M * h.inv := by
  let E00 : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
  let E01 : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
  let E10 : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]
  let E11 : Matrix (Fin 2) (Fin 2) K := !![0, 0; 0, 1]
  have hE00_ne0 : E00 ≠ 0 := fun h ↦
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [E00] using congrFun (congrFun h 0) 0)
  let A := α E00
  have hA2 : A * A = A := by rw [← map_mul, show E00 * E00 = E00 by ext i j; fin_cases i <;> fin_cases j <;> simp [E00]]
  have hA_ne0 : A ≠ 0 := fun h ↦ hE00_ne0 (α.injective (by simp [A, h]))
  have hA_col : (∃ j : Fin 2, (fun r ↦ A r j) ≠ 0) := by
    by_contra! h
    apply hA_ne0
    ext i j; exact congrFun (h j) i
  obtain ⟨j₀, hj₀⟩ := hA_col
  let v₀ : Fin 2 → K := fun r ↦ A r j₀
  have hv₀_mul : A *ᵥ v₀ = v₀ := by
    ext r
    have h2 := congrFun (congrFun hA2 r) j₀
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, v₀] using h2
  let v₁ : Fin 2 → K := α E10 *ᵥ v₀
  have h0110 : E01 * E10 = E00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E10, E00]
  have h0010 : E00 * E10 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E10]
  have h1010 : E10 * E10 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E10]
  have h0100 : E01 * E00 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E00]
  have h11_eq : E11 = 1 - E00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E00]
  have hA_v1 : A *ᵥ v₁ = 0 := by
    dsimp [v₁]
    rw [Matrix.mulVec_mulVec, ← map_mul, show E00 * E10 = 0 from h0010, map_zero, Matrix.zero_mulVec]
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ hj₀ <| by
    have hv : A *ᵥ v₀ = 0 := by
      dsimp [A]
      rw [← h0110, map_mul, ← Matrix.mulVec_mulVec]
      change α E01 *ᵥ v₁ = 0
      rw [h, Matrix.mulVec_zero]
    rwa [hv₀_mul] at hv
  let hMat : Matrix (Fin 2) (Fin 2) K := !![v₀ 0, v₁ 0; v₀ 1, v₁ 1]
  have hhDet : hMat.det ≠ 0 := by
    intro hd
    have hcols : (v₁ 0) • v₀ - (v₀ 0) • v₁ = 0 := by
      ext r; fin_cases r
      · simp; ring
      · have hd' : v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1 = 0 := by simpa [hMat, Matrix.det_fin_two] using hd
        simp; linear_combination -hd'
    have hA_c : (v₁ 0) • v₀ = 0 := by
      have h1 := congrArg (A *ᵥ ·) hcols
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hv₀_mul, hA_v1, smul_zero, sub_zero,
        Matrix.mulVec_zero] at h1
      exact h1
    have hv10 : v₁ 0 = 0 := (smul_eq_zero.mp hA_c).resolve_right hj₀
    have hv00 : v₀ 0 = 0 := (smul_eq_zero.mp (by simpa [hv10] using hcols)).resolve_right hv₁_ne
    have hA_c' : (v₁ 1) • v₀ = 0 := by
      have hcols' : (v₁ 1) • v₀ - (v₀ 1) • v₁ = 0 := by
        ext r; fin_cases r
        · simp [hv10, hv00]
        · simp; ring
      have h1 := congrArg (A *ᵥ ·) hcols'
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hv₀_mul, hA_v1, smul_zero, sub_zero,
        Matrix.mulVec_zero] at h1
      exact h1
    have hv11 : v₁ 1 = 0 := (smul_eq_zero.mp hA_c').resolve_right hj₀
    exact hv₁_ne (funext fun r ↦ by fin_cases r <;> assumption)
  let h : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' hMat (isUnit_iff_ne_zero.mpr hhDet)
  have hh_col0 : (fun r ↦ h.1 r 0) = v₀ := funext fun r ↦ by fin_cases r <;> rfl
  have hh_col1 : (fun r ↦ h.1 r 1) = v₁ := funext fun r ↦ by fin_cases r <;> rfl
  have hmul_eq (M : Matrix (Fin 2) (Fin 2) K) (h0 : α M *ᵥ v₀ = h.1 *ᵥ (M *ᵥ Pi.single 0 1))
      (h1 : α M *ᵥ v₁ = h.1 *ᵥ (M *ᵥ Pi.single 1 1)) : α M = h.1 * M * h.inv := by
    suffices hs : α M * h.1 = h.1 * M by
      calc α M = (α M * h.1) * h.inv := by rw [mul_assoc, h.val_inv, mul_one]
        _ = h.1 * M * h.inv := by rw [hs]
    ext r j
    fin_cases j
    · change (α M * h.1) r 0 = (h.1 * M) r 0
      rw [show (α M * h.1) r 0 = ((α M * h.1) *ᵥ Pi.single 0 1) r from
          (congrFun (Matrix.mulVec_single_one (α M * h.1) 0) r).symm,
        show (h.1 * M) r 0 = ((h.1 * M) *ᵥ Pi.single 0 1) r from
          (congrFun (Matrix.mulVec_single_one (h.1 * M) 0) r).symm,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show h.1 *ᵥ Pi.single 0 1 = v₀ by rw [Matrix.mulVec_single_one]; exact hh_col0]
      exact congrFun h0 r
    · change (α M * h.1) r 1 = (h.1 * M) r 1
      rw [show (α M * h.1) r 1 = ((α M * h.1) *ᵥ Pi.single 1 1) r from
          (congrFun (Matrix.mulVec_single_one (α M * h.1) 1) r).symm,
        show (h.1 * M) r 1 = ((h.1 * M) *ᵥ Pi.single 1 1) r from
          (congrFun (Matrix.mulVec_single_one (h.1 * M) 1) r).symm,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show h.1 *ᵥ Pi.single 1 1 = v₁ by rw [Matrix.mulVec_single_one]; exact hh_col1]
      exact congrFun h1 r
  have hα00 : α E00 = h.1 * E00 * h.inv := hmul_eq E00
    (by change A *ᵥ v₀ = h.1 *ᵥ (E00 *ᵥ Pi.single 0 1)
        rw [hv₀_mul, ← hh_col0]
        ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, E00])
    (by change A *ᵥ v₁ = h.1 *ᵥ (E00 *ᵥ Pi.single 1 1)
        rw [hA_v1]
        ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, E00])
  have hα10 : α E10 = h.1 * E10 * h.inv := hmul_eq E10
    (by change v₁ = h.1 *ᵥ (E10 *ᵥ Pi.single 0 1)
        rw [← hh_col1]
        ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, E10])
    (by dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← map_mul, h1010, map_zero, Matrix.zero_mulVec]
        ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, E10])
  have hα01 : α E01 = h.1 * E01 * h.inv := hmul_eq E01
    (by have h0 : α E01 *ᵥ (α E00 *ᵥ v₀) = 0 := by
          rw [Matrix.mulVec_mulVec, ← map_mul, h0100, map_zero, Matrix.zero_mulVec]
        rw [show α E00 *ᵥ v₀ = v₀ from hv₀_mul] at h0
        rw [h0]; ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, E01])
    (by dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← map_mul, h0110]
        change A *ᵥ v₀ = _; rw [hv₀_mul, ← hh_col0]
        ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, E01])
  have hα11 : α E11 = h.1 * E11 * h.inv := by
    rw [h11_eq, map_sub, map_one, hα00, mul_sub, sub_mul, mul_one, h.val_inv]
  refine ⟨h, fun M ↦ ?_⟩
  have hM : M = M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11]
  conv_lhs => rw [hM, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    hα00, hα01, hα10, hα11]
  conv_rhs => rw [hM]
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, smul_mul_assoc]

/-- If conjugation by `h ∈ GL₂(F_w)` maps `GL₂(𝓞_w)` into `GL₂(𝓞_w)`, then `h` is a scalar times
an element of `GL₂(𝓞_w)` (valid in ALL residue characteristics including `2`). -/
theorem skolem_noether_int_of_conj_localIntGL (w : New.FinPlace F)
    (h : GL (Fin 2) (New.LocField w))
    (hconj : ∀ k ∈ New.localIntGL (Fin 2) w, h * k * h⁻¹ ∈ New.localIntGL (Fin 2) w) :
    ∃ (c : (New.LocField w)ˣ) (u : GL (Fin 2) (New.LocField w)),
      u ∈ New.localIntGL (Fin 2) w ∧ h = Matrix.GeneralLinearGroup.scalar (Fin 2) c * u := by
  let S : Set ℤ := {k | ∃ i j : Fin 2, h.1 i j ≠ 0 ∧ Valued.v (h.1 i j) = WithZero.exp k}
  have hS_ne : S.Nonempty := by
    by_contra h0
    have hz : h.1 = 0 := Matrix.ext fun i j ↦ by_contra fun hne ↦
      h0 ⟨_, i, j, hne, (WithZero.exp_log (Valued.v.ne_zero_iff.mpr hne)).symm⟩
    exact h.det.ne_zero (by simp [hz])
  let ub : ℤ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
    WithZero.log (Valued.v (h.1 p.1 p.2))
  have hS_bdd : BddAbove S := ⟨ub, fun k ⟨i, j, _, hk⟩ ↦ by
    have hk' : k = WithZero.log (Valued.v (h.1 i j)) := by rw [hk, WithZero.log_exp]
    rw [hk']; exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ WithZero.log (Valued.v (h.1 p.1 p.2)))
      (Finset.mem_univ (i, j))⟩
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Int.exists_greatest_of_bdd hS_bdd hS_ne
  obtain ⟨i₀, j₀, _, hij₀_val⟩ := hk₀_mem
  let c : (New.LocField w)ˣ := New.uniformizer w ^ (-k₀)
  let u : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ * h
  have hc_val : Valued.v (c : New.LocField w) = WithZero.exp k₀ := by
    simp [c, map_zpow₀, New.v_uniformizer]
  have hu_apply (i j : Fin 2) : u.1 i j = (c⁻¹ : New.LocField w) * h.1 i j := by
    change (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ * h).1 i j = _
    simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Units.val_inv_eq_inv_val]
    fin_cases i <;> simp
  have hu_le (i j : Fin 2) : Valued.v (u.1 i j) ≤ 1 := by
    rw [hu_apply, map_mul, map_inv₀, hc_val, ← WithZero.exp_neg]
    by_cases h0 : h.1 i j = 0
    · simp [h0]
    · rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr h0), ← WithZero.exp_add, ← WithZero.exp_zero,
        WithZero.exp_le_exp]
      have hle := hk₀_max _ ⟨i, j, h0, (WithZero.exp_log (Valued.v.ne_zero_iff.mpr h0)).symm⟩
      omega
  have hu_unit : Valued.v (u.1 i₀ j₀) = 1 := by
    rw [hu_apply, map_mul, map_inv₀, hc_val, hij₀_val, ← WithZero.exp_neg, ← WithZero.exp_add,
      neg_add_cancel, WithZero.exp_zero]
  have hu_conj_mem (k : GL (Fin 2) (New.LocField w)) (hk : k ∈ New.localIntGL (Fin 2) w) :
      u * k * u⁻¹ ∈ New.localIntGL (Fin 2) w := by
    have hsc (x : (New.LocField w)ˣ) (M : GL (Fin 2) (New.LocField w)) :
        Matrix.GeneralLinearGroup.scalar (Fin 2) x * M =
          M * Matrix.GeneralLinearGroup.scalar (Fin 2) x := by
      apply Units.ext; refine Matrix.ext fun a b ↦ ?_
      simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    have heq : u * k * u⁻¹ = h * k * h⁻¹ := by
      let s := Matrix.GeneralLinearGroup.scalar (Fin 2) (R := New.LocField w)
      calc (s c⁻¹ * h) * k * (s c⁻¹ * h)⁻¹
          = (h * s c⁻¹) * k * (s c * h⁻¹) := by
            rw [hsc c⁻¹ h, _root_.mul_inv_rev, ← map_inv, inv_inv]
        _ = (h * s c⁻¹) * k * (h⁻¹ * s c) := by rw [hsc c h⁻¹]
        _ = h * (s c⁻¹ * k) * (h⁻¹ * s c) := by simp only [mul_assoc]
        _ = h * (k * s c⁻¹) * (h⁻¹ * s c) := by rw [hsc c⁻¹ k]
        _ = (h * k) * (s c⁻¹ * h⁻¹) * s c := by simp only [mul_assoc]
        _ = (h * k) * (h⁻¹ * s c⁻¹) * s c := by rw [hsc c⁻¹ h⁻¹]
        _ = (h * k * h⁻¹) * (s c⁻¹ * s c) := by simp only [mul_assoc]
        _ = h * k * h⁻¹ := by rw [← map_mul, inv_mul_cancel, map_one, mul_one]
    rw [heq]; exact hconj k hk
  let mkGL (M M' : Matrix (Fin 2) (Fin 2) (New.LocField w)) (h1 : M * M' = 1) (h2 : M' * M = 1)
      (hm : ∀ a b, M a b ∈ New.LocInt w) (hm' : ∀ a b, M' a b ∈ New.LocInt w) :
      {g : GL (Fin 2) (New.LocField w) // g ∈ New.localIntGL (Fin 2) w ∧ g.1 = M} :=
    ⟨⟨M, M', h1, h2⟩, New.mem_intGL.mpr ⟨hm, hm'⟩, rfl⟩
  have hneg1 : (-1 : New.LocField w) ∈ New.LocInt w := New.mem_LocInt.mpr (by simp)
  let g1 := mkGL !![0, 1; 1, 0] !![0, 1; 1, 0] (by ext r s; fin_cases r <;> fin_cases s <;> simp)
    (by ext r s; fin_cases r <;> fin_cases s <;> simp)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
  let g2 := mkGL !![1, 1; 1, 0] !![0, 1; 1, -1] (by ext r s; fin_cases r <;> fin_cases s <;> simp)
    (by ext r s; fin_cases r <;> fin_cases s <;> simp)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [hneg1])
  let g3 := mkGL !![1, 1; 0, 1] !![1, -1; 0, 1] (by ext r s; fin_cases r <;> fin_cases s <;> simp)
    (by ext r s; fin_cases r <;> fin_cases s <;> simp)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [hneg1])
  let g4 := mkGL !![1, 0; 1, 1] !![1, 0; -1, 1] (by ext r s; fin_cases r <;> fin_cases s <;> simp)
    (by ext r s; fin_cases r <;> fin_cases s <;> simp)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [hneg1])
  have hbasis_int (M : Matrix (Fin 2) (Fin 2) (New.LocField w))
      (hM : ∀ a b, M a b ∈ New.LocInt w) (a b : Fin 2) :
      (u.1 * M * u.inv) a b ∈ New.LocInt w := by
    have hE00 : M 0 0 • (g2.1.1 - g1.1.1) + M 0 1 • (g3.1.1 - 1) + M 1 0 • (g4.1.1 - 1) +
        M 1 1 • (1 - (g2.1.1 - g1.1.1)) = M := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [g1.2.2, g2.2.2, g3.2.2, g4.2.2]
    let R : Subring (New.LocField w) := (New.LocInt w).toSubring
    have hmem_gl (k : GL (Fin 2) (New.LocField w)) (hk : k ∈ New.localIntGL (Fin 2) w) :
        (u.1 * k.1 * u.inv) a b ∈ R :=
      (New.mem_intGL.mp (hu_conj_mem k hk)).1 a b
    have hE1 := R.sub_mem (hmem_gl g2.1 g2.2.1) (hmem_gl g1.1 g1.2.1)
    have hE2 := R.sub_mem (hmem_gl g3.1 g3.2.1) (hmem_gl 1 (New.localIntGL (Fin 2) w).one_mem)
    have hE3 := R.sub_mem (hmem_gl g4.1 g4.2.1) (hmem_gl 1 (New.localIntGL (Fin 2) w).one_mem)
    have hE4 := R.sub_mem (hmem_gl 1 (New.localIntGL (Fin 2) w).one_mem) hE1
    have hcomb : _ ∈ New.LocInt w := R.add_mem (R.add_mem (R.add_mem
      (R.mul_mem (hM 0 0) hE1) (R.mul_mem (hM 0 1) hE2))
      (R.mul_mem (hM 1 0) hE3)) (R.mul_mem (hM 1 1) hE4)
    convert hcomb using 1
    conv_lhs => rw [← hE00]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Algebra.mul_smul_comm, smul_mul_assoc,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; rfl
  have hu_inv_le (r s : Fin 2) : Valued.v (u.inv r s) ≤ 1 := by
    let E : Matrix (Fin 2) (Fin 2) (New.LocField w) := Matrix.single j₀ r 1
    have hE : ∀ a b, E a b ∈ New.LocInt w := fun a b ↦ by
      dsimp [E, Matrix.single_apply]; split_ifs <;> simp
    have hint := hbasis_int E hE i₀ s
    have hval : (u.1 * E * u.inv) i₀ s = u.1 i₀ j₀ * u.inv r s := by
      simp [E, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases j₀ <;> fin_cases r <;> simp
    rw [hval, New.mem_LocInt, map_mul, hu_unit, one_mul] at hint
    exact hint
  refine ⟨c, u, New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr (hu_le i j),
    fun i j ↦ New.mem_LocInt.mpr (hu_inv_le i j)⟩, Units.ext ?_⟩
  simp [u]

end Lib.HilbertGalois.SJL
