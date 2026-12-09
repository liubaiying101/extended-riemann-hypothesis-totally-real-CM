module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP34
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP35
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma split_stab_raw {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (δ : GL (Fin 2) (New.LocField u))
    {lam₁ lam₂ : New.LocField u} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂]) (x : New.LocField u) (z : GL (Fin 2) (New.LocField u)) :
    z ∈ Subgroup.centralizer {δ} ⊓ (New.localIntGL (Fin 2) u).map (MulAut.conj (glUpperOne u x)).toMonoidHom ↔
      ∃ m : ↥(Subgroup.centralizer {δ} ⊓ New.localIntGL (Fin 2) u), m.1 = z ∧
        Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x) + x) ≤ 1 := by
  let K_u := New.localIntGL (Fin 2) u
  let Z_δ := Subgroup.centralizer {δ}
  change z ∈ Z_δ ⊓ K_u.map (MulAut.conj (glUpperOne u x)).toMonoidHom ↔
      ∃ m : ↥(Z_δ ⊓ K_u), m.1 = z ∧
        Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x) + x) ≤ 1
  simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨hzZ, k, hkK, hzk⟩
    have hzk' : k = (glUpperOne u x)⁻¹ * z * glUpperOne u x := by
      calc k = (glUpperOne u x)⁻¹ * ((glUpperOne u x) * k * (glUpperOne u x)⁻¹) *
            (glUpperOne u x) := by group
        _ = (glUpperOne u x)⁻¹ * z * glUpperOne u x := by rw [hzk]
    obtain ⟨hz01, hz10⟩ := (mem_centralizer_diag_iff hne hδ z).mp hzZ
    have hx_inv : (glUpperOne u x)⁻¹.1 = !![1, -x; 0, 1] := by
      have hmul : (glUpperOne u x).1 * !![1, -x; 0, 1] = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩,
          ⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
      calc ((glUpperOne u x)⁻¹).1 = ((glUpperOne u x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = ((glUpperOne u x)⁻¹).1 * ((glUpperOne u x).1 * !![1, -x; 0, 1]) := by rw [hmul]
        _ = ((glUpperOne u x)⁻¹ * glUpperOne u x).1 * !![1, -x; 0, 1] := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = !![1, -x; 0, 1] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hk_eq : k.1 = !![z.1 0 0, (z.1 0 0 - z.1 1 1) * x; 0, z.1 1 1] := by
      have hx_mat : (glUpperOne u x).1 = !![1, x; 0, 1] := rfl
      rw [hzk', Units.val_mul, Units.val_mul, hx_inv, hx_mat]
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hz10]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hz01, hz10]; ring⟩,
        ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hz10]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hz01, hz10]; ring⟩⟩
    have hk_int := (mem_localIntGL_iff_det u k).mp hkK
    have h00_le := hk_int.1 0 0
    have h11_le := hk_int.1 1 1
    have h01_le := hk_int.1 0 1
    have hdet_eq : Valued.v k.1.det = 1 := hk_int.2
    rw [hk_eq] at h00_le h11_le h01_le hdet_eq
    change Valued.v (z.1 0 0) ≤ 1 at h00_le
    change Valued.v (z.1 1 1) ≤ 1 at h11_le
    change Valued.v ((z.1 0 0 - z.1 1 1) * x) ≤ 1 at h01_le
    change Valued.v (!![z.1 0 0, (z.1 0 0 - z.1 1 1) * x; 0, z.1 1 1]).det = 1 at hdet_eq
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul] at hdet_eq
    have hz00 : Valued.v (z.1 0 0) = 1 := le_antisymm h00_le (by
      by_contra! hlt
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h11_le zero_le zero_lt_one).ne hdet_eq)
    have hz11 : Valued.v (z.1 1 1) = 1 := le_antisymm h11_le (by
      by_contra! hlt
      exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h00_le hlt zero_le zero_lt_one).ne hdet_eq)
    have hzK : z ∈ K_u := (mem_localIntGL_iff_det u z).mpr ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hz01, hz10, hz00, hz11],
      by change Valued.v z.1.det = 1
         rw [Matrix.det_fin_two, hz01, zero_mul, sub_zero, map_mul, hz00, hz11, mul_one]⟩
    refine ⟨⟨z, hzZ, hzK⟩, rfl, ?_⟩
    have h11ne : z.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hz11]; exact one_ne_zero)
    have heq_mul : -(z.1 0 0 * (z.1 1 1)⁻¹ * x) + x = -((z.1 1 1)⁻¹ * ((z.1 0 0 - z.1 1 1) * x)) := by
      field_simp [h11ne]; ring
    rw [heq_mul, Valuation.map_neg, map_mul, map_inv₀, hz11, inv_one, one_mul]
    exact h01_le
  · rintro ⟨m, rfl, hdiff_le⟩
    obtain ⟨hm01, hm10, hm00, hm11⟩ := split_diag_M_properties u δ hne hδ m
    have hm11_ne : m.1.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hm11]; exact one_ne_zero)
    have h01_le : Valued.v ((m.1.1 0 0 - m.1.1 1 1) * x) ≤ 1 := by
      have heq_mul : (m.1.1 0 0 - m.1.1 1 1) * x = -m.1.1 1 1 * (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x) + x) := by
        field_simp [hm11_ne]; ring
      rw [heq_mul, map_mul, Valuation.map_neg, hm11, one_mul]; exact hdiff_le
    have hx_inv : (glUpperOne u x)⁻¹.1 = !![1, -x; 0, 1] := by
      have hmul : (glUpperOne u x).1 * !![1, -x; 0, 1] = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩,
          ⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
      calc ((glUpperOne u x)⁻¹).1 = ((glUpperOne u x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = ((glUpperOne u x)⁻¹).1 * ((glUpperOne u x).1 * !![1, -x; 0, 1]) := by rw [hmul]
        _ = ((glUpperOne u x)⁻¹ * glUpperOne u x).1 * !![1, -x; 0, 1] := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = !![1, -x; 0, 1] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    let k := (glUpperOne u x)⁻¹ * m.1 * glUpperOne u x
    have hk_eq : k.1 = !![m.1.1 0 0, (m.1.1 0 0 - m.1.1 1 1) * x; 0, m.1.1 1 1] := by
      have hx_mat : (glUpperOne u x).1 = !![1, x; 0, 1] := rfl
      dsimp only [k]; rw [Units.val_mul, Units.val_mul, hx_inv, hx_mat]
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hm10]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hm01, hm10]; ring⟩,
        ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hm10]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hm01, hm10]; ring⟩⟩
    have hkK : k ∈ K_u := (mem_localIntGL_iff_det u k).mpr ⟨fun i j ↦ by
      revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; rw [hk_eq]
      exact ⟨⟨by simp [hm00], h01_le⟩, ⟨by simp, by simp [hm11]⟩⟩,
      by change Valued.v k.1.det = 1
         rw [hk_eq, Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul, hm00, hm11, mul_one]⟩
    exact ⟨m.2.1, k, hkK, by dsimp only [k]; group⟩

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
