module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP47
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP48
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
variable {F : Type} [Field F] [NumberField F]

abbrev ellipticFAlpha (v : New.FinPlace F) (d_Δ : ℕ) : Type :=
  let B₀ := locIntBallSubgroup v 0
  {p : Σ m : Fin (d_Δ + 1), B₀ ⧸ (locIntBallSubgroup v (m.1 : ℤ)).addSubgroupOf B₀ //
    Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}

abbrev ellipticFRep (v : New.FinPlace F) (d_Δ : ℕ) (a : ellipticFAlpha v d_Δ) :
    GL (Fin 2) (New.LocField v) :=
  glUpperBot v ((New.uniformizer v) ^ (a.1.1.val : ℤ)) 1 a.1.2.out.1

lemma elliptic_F_sc_comm (v : New.FinPlace F)
    (c : (New.LocField v)ˣ) (g : GL (Fin 2) (New.LocField v)) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c * g =
      g * Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp_rw [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma elliptic_F_mat_conj (v : New.FinPlace F)
    (k₁ : GL (Fin 2) (New.LocField v)) (hk₁ : k₁ ∈ New.localIntGL (Fin 2) v)
    (M : GL (Fin 2) (New.LocField v))
    (hM : ∀ i j : Fin 2, Valued.v (M.1 i j) ≤ 1) :
    ∀ i j : Fin 2, Valued.v ((k₁⁻¹ * M * k₁).1 i j) ≤ 1 := by
  let K_v := New.localIntGL (Fin 2) v
  have hk_int := ((mem_localIntGL_iff_det v k₁).mp hk₁).1
  have hki_int := ((mem_localIntGL_iff_det v k₁⁻¹).mp (K_v.inv_mem hk₁)).1
  intro i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
  refine Valuation.map_sum_le Valued.v fun a _ ↦ ?_
  rw [map_mul, Matrix.mul_apply]
  refine mul_le_one' (Valuation.map_sum_le Valued.v fun b _ ↦ ?_) (hk_int a j)
  rw [map_mul]
  exact mul_le_one' (hki_int i b) (hM b a)

lemma elliptic_F_ball_iff (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (m : ℤ) (x : New.LocField v) :
    (∀ i j : Fin 2, Valued.v (((glUpperBot v ((New.uniformizer v) ^ m) 1 x)⁻¹ * δ₀ *
      glUpperBot v ((New.uniformizer v) ^ m) 1 x).1 i j) ≤ 1) ↔
    ∃ m_nat : ℕ, m = (m_nat : ℤ) ∧ m_nat ≤ d_Δ ∧
      Valued.v x ≤ WithZero.exp (-(((m_nat + 1) / 2 : ℕ) : ℤ)) := by
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  rw [elliptic_F_conj_δ₀ v δ₀ hδ₀ m x]
  constructor
  · intro h
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0
    change Valued.v (t - x) ≤ 1 at h00
    change Valued.v ((ϖ : New.LocField v) ^ (-m) * (Δ - x ^ 2)) ≤ 1 at h01
    change Valued.v ((ϖ : New.LocField v) ^ m) ≤ 1 at h10
    rw [map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
      show m • (-1 : ℤ) = -m by simp, WithZero.exp_le_one_iff] at h10
    have hm_nn : 0 ≤ m := by omega
    let m_nat : ℕ := m.toNat
    have hm_eq : m = (m_nat : ℤ) := by dsimp only [m_nat]; omega
    have hx_le1 : Valued.v x ≤ 1 := by
      rw [show x = t - (t - x) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le ht_le (by rw [Valuation.map_neg]; exact h00))
    rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
      show (-m) • (-1 : ℤ) = m by simp] at h01
    have hdiff_le : Valued.v (Δ - x ^ 2) ≤ WithZero.exp (-m) := by
      have this := mul_le_mul_of_nonneg_left h01 (WithZero.exp_pos (a := -m)).le
      rwa [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul, mul_one] at this
    have hΔ_le : Valued.v Δ ≤ WithZero.exp (-m) :=
      (val_sq_sub_nonsquare_ge v h2v hΔ_ne hΔ_ns x).trans (by rwa [Valuation.map_sub_swap] at hdiff_le)
    rw [hΔ_v, hm_eq, WithZero.exp_le_exp] at hΔ_le
    have hx2_le : Valued.v (x ^ 2) ≤ WithZero.exp (-(m_nat : ℤ)) := by
      rw [show x ^ 2 = Δ - (Δ - x ^ 2) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le (by rw [hΔ_v]; exact WithZero.exp_le_exp.mpr hΔ_le)
        (by rw [Valuation.map_neg, ← hm_eq]; exact hdiff_le))
    have hx_le : Valued.v x ≤ WithZero.exp (-(((m_nat + 1) / 2 : ℕ) : ℤ)) := by
      by_contra! hgt
      have hlt2 : WithZero.exp (-(m_nat : ℤ)) < Valued.v (x ^ 2) := by
        by_cases hx0 : x = 0
        · simp [hx0] at hgt
        · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
          rw [← hr, WithZero.exp, WithZero.coe_lt_coe] at hgt
          have hlog := Multiplicative.toAdd_lt.mpr hgt
          simp only [toAdd_ofAdd] at hlog
          rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe]
          have hgt2 : -(((m_nat + 1) / 2 : ℕ) : ℤ) < Multiplicative.toAdd r := hlog
          have h2 : -(m_nat : ℤ) < 2 * Multiplicative.toAdd r := by omega
          refine Multiplicative.toAdd_lt.mp ?_
          simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul]
          exact h2
      exact not_lt_of_ge hx2_le hlt2
    exact ⟨m_nat, hm_eq, by omega, hx_le⟩
  · rintro ⟨m_nat, rfl, hm_le, hx_le⟩
    have hx1 : Valued.v x ≤ 1 := hx_le.trans (WithZero.exp_le_one_iff.mpr (by omega))
    have h00 : Valued.v (t - x) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le ht_le (by rw [Valuation.map_neg]; exact hx1))
    have h11 : Valued.v (t + x) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le ht_le hx1)
    have h10 : Valued.v ((ϖ : New.LocField v) ^ (m_nat : ℤ)) ≤ 1 := by
      rw [map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul]
      exact WithZero.exp_le_one_iff.mpr (by simp)
    have h01 : Valued.v ((ϖ : New.LocField v) ^ (-(m_nat : ℤ)) * (Δ - x ^ 2)) ≤ 1 := by
      have hx2 : Valued.v (x ^ 2) ≤ WithZero.exp (-(m_nat : ℤ)) := by
        rw [map_pow]
        calc Valued.v x ^ 2 ≤ (WithZero.exp (-(((m_nat + 1) / 2 : ℕ) : ℤ))) ^ 2 :=
              pow_le_pow_left' hx_le 2
          _ = WithZero.exp (2 • (-(((m_nat + 1) / 2 : ℕ) : ℤ))) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow]; rfl
          _ ≤ WithZero.exp (-(m_nat : ℤ)) := WithZero.exp_le_exp.mpr (by simp; omega)
      have hdiff : Valued.v (Δ - x ^ 2) ≤ WithZero.exp (-(m_nat : ℤ)) := by
        rw [sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le (by rw [hΔ_v]; exact WithZero.exp_le_exp.mpr (by omega))
          (by rw [Valuation.map_neg]; exact hx2))
      rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
        show (-(m_nat : ℤ)) • (-1 : ℤ) = (m_nat : ℤ) by simp]
      calc WithZero.exp (m_nat : ℤ) * Valued.v (Δ - x ^ 2)
          ≤ WithZero.exp (m_nat : ℤ) * WithZero.exp (-(m_nat : ℤ)) :=
            mul_le_mul_of_nonneg_left hdiff WithZero.exp_pos.le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

lemma elliptic_F_canon (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (g : GL (Fin 2) (New.LocField v))
    (hg : ∀ i j : Fin 2, Valued.v ((g⁻¹ * δ₀ * g).1 i j) ≤ 1) :
    ∃ a : ellipticFAlpha v d_Δ, ∃ c : (New.LocField v)ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) v,
      g = Matrix.GeneralLinearGroup.scalar (Fin 2) c * ellipticFRep v d_Δ a * k₁ := by
  let K_v := New.localIntGL (Fin 2) v
  let B₀ := locIntBallSubgroup v 0
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  obtain ⟨m, x, c, k₁, rfl⟩ := elliptic_F_vertex_decomp v g
  have hconj_b : ∀ i j : Fin 2, Valued.v (((glUpperBot v (ϖ ^ m) 1 x)⁻¹ * δ₀ *
      glUpperBot v (ϖ ^ m) 1 x).1 i j) ≤ 1 := by
    let b := glUpperBot v (ϖ ^ m) 1 x
    have heq : b⁻¹ * δ₀ * b = (k₁.1⁻¹)⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * b * k₁.1)⁻¹ *
        δ₀ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * b * k₁.1)) * k₁.1⁻¹ := by
      have hsc := elliptic_F_sc_comm v c δ₀
      calc b⁻¹ * δ₀ * b
          = b⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ * (δ₀ *
              Matrix.GeneralLinearGroup.scalar (Fin 2) c)) * b := by
                rw [← hsc]; group
        _ = (k₁.1⁻¹)⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * b * k₁.1)⁻¹ * δ₀ *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) c * b * k₁.1)) * k₁.1⁻¹ := by group
    rw [heq]
    exact elliptic_F_mat_conj v k₁.1⁻¹ (K_v.inv_mem k₁.2) _ hg
  obtain ⟨m_nat, rfl, hm_le, hx_le⟩ :=
    (elliptic_F_ball_iff v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ m x).mp hconj_b
  let m_fin : Fin (d_Δ + 1) := ⟨m_nat, by omega⟩
  let hx0 : Valued.v x ≤ 1 := hx_le.trans (WithZero.exp_le_one_iff.mpr (by omega))
  let qx : B₀ ⧸ (locIntBallSubgroup v (m_nat : ℤ)).addSubgroupOf B₀ :=
    QuotientAddGroup.mk ⟨x, (mem_locIntBallSubgroup_zero v).mpr hx0⟩
  have hq_diff : Valued.v (-x + qx.out.1) ≤ WithZero.exp (-(m_nat : ℤ)) := by
    have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' qx)
    rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at h1
    rw [show -x + qx.out.1 = -((-qx.out + ⟨x, (mem_locIntBallSubgroup_zero v).mpr hx0⟩ : B₀).1) by
        simp [AddSubgroup.coe_add], Valuation.map_neg]
    exact h1
  have hq_out_le : Valued.v qx.out.1 ≤ WithZero.exp (-(((m_nat + 1) / 2 : ℕ) : ℤ)) := by
    rw [show qx.out.1 = x + (-x + qx.out.1) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hx_le
      (hq_diff.trans (WithZero.exp_le_exp.mpr (by omega))))
  let a : ellipticFAlpha v d_Δ := ⟨⟨m_fin, qx⟩, hq_out_le⟩
  have hrep_eq : glUpperBot v (ϖ ^ (m_nat : ℤ)) 1 x =
      ellipticFRep v d_Δ a * glUpperOne v ((ϖ : New.LocField v) ^ (-(m_nat : ℤ)) * (x - qx.out.1)) := by
    apply Units.ext
    rw [Units.val_mul]
    have hup1 : (glUpperBot v (ϖ ^ (m_nat : ℤ)) 1 x).1 =
        !![(ϖ : New.LocField v) ^ (m_nat : ℤ), x; 0, 1] := by
      simp [glUpperBot]
    have hrep_val : (ellipticFRep v d_Δ a).1 =
        !![(ϖ : New.LocField v) ^ (m_nat : ℤ), qx.out.1; 0, 1] := by
      dsimp only [ellipticFRep, a, m_fin, ϖ]; simp [glUpperBot]
    have hu1 : (glUpperOne v ((ϖ : New.LocField v) ^ (-(m_nat : ℤ)) * (x - qx.out.1))).1 =
        !![1, (ϖ : New.LocField v) ^ (-(m_nat : ℤ)) * (x - qx.out.1); 0, 1] := rfl
    rw [hup1, hrep_val, hu1, ← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨(by simp [Matrix.mul_apply, Fin.sum_univ_two]),
        (by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue, mul_one, ← mul_assoc, ← zpow_add₀ ϖ.ne_zero]
          simp)⟩,
      ⟨(by simp [Matrix.mul_apply, Fin.sum_univ_two]),
        (by simp [Matrix.mul_apply, Fin.sum_univ_two])⟩⟩
  have hu_K : glUpperOne v ((ϖ : New.LocField v) ^ (-(m_nat : ℤ)) * (x - qx.out.1)) ∈ K_v := by
    refine glUpperOne_mem v ?_
    rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
      show (-(m_nat : ℤ)) • (-1 : ℤ) = (m_nat : ℤ) by simp,
      show x - qx.out.1 = -(-x + qx.out.1) by ring, Valuation.map_neg]
    calc WithZero.exp (m_nat : ℤ) * Valued.v (-x + qx.out.1)
        ≤ WithZero.exp (m_nat : ℤ) * WithZero.exp (-(m_nat : ℤ)) :=
          mul_le_mul_of_nonneg_left hq_diff WithZero.exp_pos.le
      _ = 1 := by rw [← WithZero.exp_add]; simp
  exact ⟨a, c, _, K_v.mul_mem hu_K k₁.2, by rw [hrep_eq]; group⟩

lemma elliptic_F_uniq (v : New.FinPlace F) (d_Δ : ℕ) {a b : ellipticFAlpha v d_Δ}
    {c : (New.LocField v)ˣ} {k₁ : GL (Fin 2) (New.LocField v)}
    (hk₁ : k₁ ∈ New.localIntGL (Fin 2) v)
    (heq : ellipticFRep v d_Δ a =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c * ellipticFRep v d_Δ b * k₁) :
    a = b := by
  rcases a with ⟨⟨m₁, x₁⟩, hx₁⟩
  rcases b with ⟨⟨m₂, x₂⟩, hx₂⟩
  obtain ⟨_, hm, hdiff⟩ := elliptic_F_vertex_unique v m₁.val m₂.val x₁.out.1 x₂.out.1 c k₁ hk₁ heq
  have hm_fin : m₁ = m₂ := Fin.ext (by omega)
  subst hm_fin
  have hq_eq : x₁ = x₂ := by
    rw [← Quotient.out_eq' x₁, ← Quotient.out_eq' x₂]
    refine QuotientAddGroup.eq.mpr ?_
    rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    rw [show -(x₁.out.1) + x₂.out.1 = -(x₁.out.1 - x₂.out.1) by ring, Valuation.map_neg]
    exact hdiff
  subst hq_eq
  rfl

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
