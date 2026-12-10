module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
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

omit [Algebra F New.Ω] in
lemma elliptic_F_vertex_unique (v : New.FinPlace F)
    (m₁ m₂ : ℤ) (x₁ x₂ : New.LocField v) (c : (New.LocField v)ˣ)
    (k : GL (Fin 2) (New.LocField v)) (hk : k ∈ New.localIntGL (Fin 2) v)
    (heq : glUpperBot v ((New.uniformizer v) ^ m₁) 1 x₁ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c *
        glUpperBot v ((New.uniformizer v) ^ m₂) 1 x₂ * k) :
    Valued.v (c : New.LocField v) = 1 ∧ m₁ = m₂ ∧
      Valued.v (x₁ - x₂) ≤ WithZero.exp (-m₁) := by
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  have hk_eq : k = (glUpperBot v (ϖ ^ m₂) 1 x₂)⁻¹ *
      (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ * glUpperBot v (ϖ ^ m₁) 1 x₁ := by
    calc k = (glUpperBot v (ϖ ^ m₂) 1 x₂)⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c * glUpperBot v (ϖ ^ m₂) 1 x₂ * k) := by group
      _ = _ := by rw [← heq]
  have hb2_inv : (glUpperBot v (ϖ ^ m₂) 1 x₂)⁻¹.1 =
      !![(ϖ : New.LocField v) ^ (-m₂), -x₂ * (ϖ : New.LocField v) ^ (-m₂); 0, 1] := by
    simpa [Units.val_zpow_eq_zpow_val, zpow_neg] using glUpperBot_inv v (ϖ ^ m₂) x₂
  have hsc_inv : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹).1 =
      !![(c : New.LocField v)⁻¹, 0; 0, (c : New.LocField v)⁻¹] := by
    rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ from (map_inv _ _).symm, scalar_gl_val]
    simp
  have hup1 : (glUpperBot v (ϖ ^ m₁) 1 x₁).1 = !![(ϖ : New.LocField v) ^ m₁, x₁; 0, 1] := by
    simp [glUpperBot, Units.val_zpow_eq_zpow_val]
  have hk_mat : k.1 = !![(c : New.LocField v)⁻¹ * (ϖ : New.LocField v) ^ (m₁ - m₂),
      (c : New.LocField v)⁻¹ * (ϖ : New.LocField v) ^ (-m₂) * (x₁ - x₂);
      0, (c : New.LocField v)⁻¹] := by
    rw [hk_eq, Units.val_mul, Units.val_mul, hb2_inv, hsc_inv, hup1]
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_sub₀ ϖ.ne_zero]; ring,
        by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring⟩,
      ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
        by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  have hk_int := (mem_localIntGL_iff_det v k).mp hk
  have h00 := hk_int.1 0 0
  have h11 := hk_int.1 1 1
  have h01 := hk_int.1 0 1
  have hdet : Valued.v k.1.det = 1 := hk_int.2
  rw [hk_mat] at h00 h11 h01 hdet
  change Valued.v ((c : New.LocField v)⁻¹ * (ϖ : New.LocField v) ^ (m₁ - m₂)) ≤ 1 at h00
  change Valued.v ((c : New.LocField v)⁻¹) ≤ 1 at h11
  change Valued.v ((c : New.LocField v)⁻¹ * (ϖ : New.LocField v) ^ (-m₂) * (x₁ - x₂)) ≤ 1 at h01
  change Valued.v (!![(c : New.LocField v)⁻¹ * (ϖ : New.LocField v) ^ (m₁ - m₂), _;
      0, (c : New.LocField v)⁻¹] : Matrix _ _ (New.LocField v)).det = 1 at hdet
  rw [Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul] at hdet
  have h00_eq : Valued.v ((c : New.LocField v)⁻¹ * (ϖ : New.LocField v) ^ (m₁ - m₂)) = 1 :=
    le_antisymm h00 (by
      by_contra! hlt
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h11 zero_le zero_lt_one).ne hdet)
  have h11_eq : Valued.v ((c : New.LocField v)⁻¹) = 1 :=
    le_antisymm h11 (by
      by_contra! hlt
      exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h00 hlt zero_le zero_lt_one).ne hdet)
  have hc_v : Valued.v (c : New.LocField v) = 1 := by
    rw [map_inv₀, inv_eq_one] at h11_eq; exact h11_eq
  have hm_eq : m₁ = m₂ := by
    rw [map_mul, h11_eq, one_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
      show (m₁ - m₂) • (-1 : ℤ) = -(m₁ - m₂) by simp, ← WithZero.exp_zero, WithZero.exp_inj] at h00_eq
    omega
  refine ⟨hc_v, hm_eq, ?_⟩
  rw [map_mul, map_mul, h11_eq, one_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
    show (-m₂) • (-1 : ℤ) = m₂ by simp] at h01
  have hx := mul_le_mul_of_nonneg_left h01 (WithZero.exp_pos (a := -m₂)).le
  rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul, mul_one] at hx
  rw [← hm_eq] at hx
  exact hx

omit [Algebra F New.Ω] in
lemma elliptic_F_conj_δ₀ (v : New.FinPlace F) {t Δ : New.LocField v}
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (m : ℤ) (x : New.LocField v) :
    let ϖ : (New.LocField v)ˣ := New.uniformizer v
    let b := glUpperBot v (ϖ ^ m) 1 x
    (b⁻¹ * δ₀ * b).1 = !![t - x, (ϖ : New.LocField v) ^ (-m) * (Δ - x ^ 2);
      (ϖ : New.LocField v) ^ m, t + x] := by
  intro ϖ b
  have hb_inv : (b⁻¹).1 = !![(ϖ : New.LocField v) ^ (-m), -x * (ϖ : New.LocField v) ^ (-m); 0, 1] := by
    simpa [b, Units.val_zpow_eq_zpow_val] using glUpperBot_inv v (ϖ ^ m) x
  have hb_val : b.1 = !![(ϖ : New.LocField v) ^ m, x; 0, 1] := by
    simp [b, glUpperBot, Units.val_zpow_eq_zpow_val]
  rw [Units.val_mul, Units.val_mul, hb_inv, hδ₀, hb_val]
  rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
  exact ⟨⟨(by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, mul_zero, add_zero, mul_one]
        rw [add_mul, mul_comm ((ϖ : New.LocField v) ^ (-m)) t, mul_assoc t,
          ← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero, mul_one,
          mul_assoc (-x), ← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero, mul_one]
        ring),
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)⟩,
    ⟨(by simp [Matrix.mul_apply, Fin.sum_univ_two]),
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)⟩⟩

omit [Algebra F New.Ω] in
lemma elliptic_Z_δ_decomp (v : New.FinPlace F)
    (h2v : Valued.v (2 : New.LocField v) = 1) {t Δ : New.LocField v}
    (hΔ_ns : ¬ IsSquare Δ) {d_Δ : ℕ} (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t]) :
    let _ϖ : (New.LocField v)ˣ := New.uniformizer v
    let Z_δ := Subgroup.centralizer {δ₀}
    let hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
    let Pi_δ : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mk'' !![0, Δ; 1, 0]
      (by rw [Matrix.det_fin_two_of]; simp [hΔ_ne])
    Pi_δ ∈ Z_δ ∧ Pi_δ ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Δ hΔ_ne) ∧
    Valued.v (Pi_δ.det : New.LocField v) = WithZero.exp (-(d_Δ : ℤ)) ∧
    (∀ z ∈ Z_δ,
      (∃ c : (New.LocField v)ˣ, Valued.v ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * z).det :
        New.LocField v) = 1) ∨
      (Odd d_Δ ∧ ∃ c : (New.LocField v)ˣ, Valued.v
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * Pi_δ⁻¹ * z).det : New.LocField v) = 1)) := by
  intro ϖ Z_δ hΔ_ne Pi_δ
  have hPi_Z : Pi_δ ∈ Z_δ := (elliptic_centralizer_mem_iff hδ₀ Pi_δ).mpr ⟨rfl, by simp [Pi_δ]⟩
  have hPi_sq : Pi_δ ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Δ hΔ_ne) := by
    apply Units.ext
    rw [pow_two, Units.val_mul]
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨by simp [Pi_δ, Matrix.mul_apply, Fin.sum_univ_two],
        by simp [Pi_δ, Matrix.mul_apply, Fin.sum_univ_two]⟩,
      ⟨by simp [Pi_δ, Matrix.mul_apply, Fin.sum_univ_two],
        by simp [Pi_δ, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  have hPi_det : Valued.v (Pi_δ.det : New.LocField v) = WithZero.exp (-(d_Δ : ℤ)) := by
    change Valued.v (!![0, Δ; 1, 0] : Matrix _ _ (New.LocField v)).det = _
    rw [Matrix.det_fin_two_of, zero_mul, zero_sub, mul_one, Valuation.map_neg, hΔ_v]
  refine ⟨hPi_Z, hPi_sq, hPi_det, fun z hzZ ↦ ?_⟩
  obtain ⟨h11, h01⟩ := (elliptic_centralizer_mem_iff hδ₀ z).mp hzZ
  have hdet_eq : Valued.v (z.det : New.LocField v) =
      max (Valued.v (z.1 0 0) ^ 2) (Valued.v Δ * Valued.v (z.1 1 0) ^ 2) := by
    change Valued.v z.1.det = _
    rw [Matrix.det_fin_two, h11, h01, show z.1 0 0 * z.1 0 0 - Δ * z.1 1 0 * z.1 1 0 =
      z.1 0 0 ^ 2 - Δ * z.1 1 0 ^ 2 by ring]
    exact elliptic_det_val_eq_max v h2v hΔ_ne hΔ_ns (z.1 0 0) (z.1 1 0)
  have hdet_ne : Valued.v (z.det : New.LocField v) ≠ 0 :=
    Valued.v.zero_iff.not.mpr z.det.ne_zero
  obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp hdet_ne
  have hdet_parity : Even (Multiplicative.toAdd r) ∨
      (Odd d_Δ ∧ Odd (Multiplicative.toAdd r)) := by
    have hcase : Valued.v (z.det : New.LocField v) = Valued.v (z.1 0 0) ^ 2 ∨
        Valued.v (z.det : New.LocField v) = Valued.v Δ * Valued.v (z.1 1 0) ^ 2 := by
      rw [hdet_eq]; exact le_total _ _ |>.elim (fun h ↦ Or.inr (max_eq_right h))
        (fun h ↦ Or.inl (max_eq_left h))
    rcases hcase with h00 | h10
    · left
      have hz00 : z.1 0 0 ≠ 0 := fun h0 ↦ hdet_ne (by rw [h00, h0, Valuation.map_zero]; simp)
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hz00)
      rw [← hr, ← hk, ← WithZero.coe_pow, WithZero.coe_inj] at h00
      have hlog := congrArg Multiplicative.toAdd h00
      simp only [toAdd_pow, nsmul_eq_mul] at hlog
      exact ⟨Multiplicative.toAdd k, by omega⟩
    · have hz10 : z.1 1 0 ≠ 0 := fun h0 ↦ hdet_ne (by rw [h10, h0, Valuation.map_zero]; simp)
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hz10)
      rw [← hr, hΔ_v, ← hk, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj] at h10
      have hlog := congrArg Multiplicative.toAdd h10
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      rcases Nat.even_or_odd d_Δ with he | ho
      · left
        obtain ⟨d₀, hd₀⟩ := he
        exact ⟨-(d₀ : ℤ) + Multiplicative.toAdd k, by omega⟩
      · right
        refine ⟨ho, ?_⟩
        obtain ⟨d₀, hd₀⟩ := ho
        exact ⟨-(d₀ : ℤ) - 1 + Multiplicative.toAdd k, by omega⟩
  rcases hdet_parity with ⟨e, he⟩ | ⟨ho, e, he⟩
  · left
    refine ⟨ϖ ^ e, ?_⟩
    have hsc : ((Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ ^ e)).det : New.LocField v) =
        ((ϖ : New.LocField v) ^ e) ^ 2 := by
      change (Matrix.scalar (Fin 2) ((ϖ ^ e : (New.LocField v)ˣ).1)).det = _
      rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two,
        Units.val_zpow_eq_zpow_val, sq]
    rw [map_mul, Units.val_mul, map_mul, hsc, map_pow, map_zpow₀, New.v_uniformizer v, ← hr,
      WithZero.exp, ← WithZero.coe_zpow, ← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_one,
      WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  · right
    refine ⟨ho, ϖ ^ (e + ((d_Δ + 1) / 2 : ℕ)), ?_⟩
    have hsc (n : ℤ) : ((Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ ^ n)).det : New.LocField v) =
        ((ϖ : New.LocField v) ^ n) ^ 2 := by
      change (Matrix.scalar (Fin 2) ((ϖ ^ n : (New.LocField v)ˣ).1)).det = _
      rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two,
        Units.val_zpow_eq_zpow_val, sq]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
      hsc, map_pow, map_zpow₀, New.v_uniformizer v,
      show (Pi_δ⁻¹.det : New.LocField v) = (Pi_δ.det : New.LocField v)⁻¹ from by
        rw [map_inv, Units.val_inv_eq_inv_val],
      map_inv₀, hPi_det, ← hr]
    simp only [WithZero.exp]
    rw [← WithZero.coe_zpow, ← WithZero.coe_pow, ← WithZero.coe_inv,
      ← WithZero.coe_mul, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul,
      nsmul_eq_mul, toAdd_one]
    obtain ⟨d₀, hd₀⟩ := ho
    rw [he, hd₀, show (2 * d₀ + 1 + 1) / 2 = d₀ + 1 by omega]
    push_cast; ring

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
