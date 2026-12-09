module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP17
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP21
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP20
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

def diagγ₁ (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀} (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    GL (Fin 2) (New.LocField v₀) :=
  Matrix.GeneralLinearGroup.mk'' !![r₁, 0; 0, r₂] (by simp [Matrix.det_fin_two, hr₁0, hr₂0])

def diagZ (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀} (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  Subgroup.centralizer {diagγ₁ v₀ hr₁0 hr₂0}

omit [IsTotallyReal F] in
lemma diagZ_mem_iff (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) (z : GL (Fin 2) (New.LocField v₀)) :
    z ∈ diagZ v₀ hr₁0 hr₂0 ↔ z.1 0 1 = 0 ∧ z.1 1 0 = 0 := by
  simp only [diagZ, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hz
    have hc := congrArg Units.val hz
    rw [Units.val_mul, Units.val_mul] at hc
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (New.LocField v₀) ↦ M 0 1) hc
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (New.LocField v₀) ↦ M 1 0) hc
    simp only [diagγ₁, gl_mk''_val, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_mul, zero_add] at h01 h10
    have hsub1 : (r₂ - r₁) * z.1 0 1 = 0 := by linear_combination -h01
    have hsub2 : (r₁ - r₂) * z.1 1 0 = 0 := by linear_combination -h10
    exact ⟨(mul_eq_zero.mp hsub1).resolve_left (sub_ne_zero.mpr hne.symm),
      (mul_eq_zero.mp hsub2).resolve_left (sub_ne_zero.mpr hne)⟩
  · rintro ⟨h01, h10⟩
    apply Units.ext; rw [Units.val_mul, Units.val_mul]
    refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp only [diagγ₁, gl_mk''_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h01, h10, mul_zero, zero_mul, add_zero, zero_add, mul_comm]

def diagUr (v₀ : New.FinPlace F) (r : ℕ) : GL (Fin 2) (New.LocField v₀) :=
  Matrix.GeneralLinearGroup.mk'' !![1, (New.uniformizer v₀ : New.LocField v₀) ^ (-(r : ℤ)); 0, 1]
    (by simp [Matrix.det_fin_two])

omit [IsTotallyReal F] in
lemma diagUr_inv_gl (v₀ : New.FinPlace F) (r : ℕ) :
    (diagUr v₀ r)⁻¹ =
      Matrix.GeneralLinearGroup.mk'' !![1, -((New.uniformizer v₀ : New.LocField v₀) ^ (-(r : ℤ))); 0, 1]
        (by simp [Matrix.det_fin_two]) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul]
  refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp [diagUr, Matrix.mul_apply, Fin.sum_univ_two]

omit [IsTotallyReal F] in
lemma diagUr_inv (v₀ : New.FinPlace F) (r : ℕ) :
    (diagUr v₀ r)⁻¹.1 = !![1, -((New.uniformizer v₀ : New.LocField v₀) ^ (-(r : ℤ))); 0, 1] := by
  rw [diagUr_inv_gl v₀ r]; rfl

omit [IsTotallyReal F] in
lemma diagUr_inj (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    Function.Injective (fun r : ℕ ↦ DoubleCoset.mk (diagZ v₀ hr₁0 hr₂0) (K_tree v₀) (diagUr v₀ r)) := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  let Z := diagZ v₀ hr₁0 hr₂0
  intro r s hrs
  rw [DoubleCoset.eq] at hrs
  obtain ⟨z, hz, kt, hkt, hzs⟩ := hrs
  obtain ⟨c, hc_mem⟩ := (K_tree_mem_iff v₀ kt).mp hkt
  let k := Matrix.GeneralLinearGroup.scalar (Fin 2) c * kt
  have hk_mem : k ∈ New.localIntGL (Fin 2) v₀ := hc_mem
  have hzs' : Matrix.GeneralLinearGroup.scalar (Fin 2) c * diagUr v₀ s = z * diagUr v₀ r * k := by
    rw [hzs]
    calc Matrix.GeneralLinearGroup.scalar (Fin 2) c * (z * diagUr v₀ r * kt)
        = (Matrix.GeneralLinearGroup.scalar (Fin 2) c * z) * diagUr v₀ r * kt := by
            simp only [mul_assoc]
      _ = (z * Matrix.GeneralLinearGroup.scalar (Fin 2) c) * diagUr v₀ r * kt := by
          rw [Subgroup.mem_center_iff.mp ((gl2_center_iff _).mpr ⟨c, rfl⟩) z]
      _ = z * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * diagUr v₀ r) * kt := by
          simp only [mul_assoc]
      _ = z * diagUr v₀ r * k := by
          rw [← Subgroup.mem_center_iff.mp ((gl2_center_iff _).mpr ⟨c, rfl⟩) (diagUr v₀ r)]
          simp only [k, mul_assoc]
  have hzm := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 z).mp hz
  have hmat_zs := congrArg Units.val hzs'
  rw [scalar_gl_mul_eq, Units.val_mul, Units.val_mul] at hmat_zs
  simp only [diagUr, gl_mk''_val] at hmat_zs
  have h10 : k.1 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hmat_zs
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hzm.2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, zero_add, mul_one] at h
    have hz11 : z.1 1 1 ≠ 0 := right_ne_zero_of_mul (by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
    exact (mul_eq_zero.mp h.symm).resolve_left hz11
  have hdetk : Valued.v (k.det : K) = 1 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).2
  have hk00_le : Valued.v (k.1 0 0) ≤ 1 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 0
  have hk11_le : Valued.v (k.1 1 1) ≤ 1 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 1 1
  have hk01_le : Valued.v (k.1 0 1) ≤ 1 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 1
  have hk00_1 : Valued.v (k.1 0 0) = 1 := by
    have hd : Valued.v (k.1 0 0) * Valued.v (k.1 1 1) = 1 := by
      rw [← map_mul]; simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10] using hdetk
    exact le_antisymm hk00_le (hd ▸ mul_le_of_le_one_right zero_le hk11_le)
  have hk11_1 : Valued.v (k.1 1 1) = 1 := by
    have hd : Valued.v (k.1 0 0) * Valued.v (k.1 1 1) = 1 := by
      rw [← map_mul]; simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10] using hdetk
    rw [hk00_1, one_mul] at hd; exact hd
  have h00 : c.1 = z.1 0 0 * k.1 0 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hmat_zs
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hzm.1, h10] using h
  have hvc : Valued.v (z.1 0 0 / c.1) = 1 := by
    have hz00 : z.1 0 0 ≠ 0 := left_ne_zero_of_mul (by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
    rw [h00, div_mul_cancel_left₀ hz00, map_inv₀, hk00_1, inv_one]
  have h01 : c.1 * ϖ ^ (-(s : ℤ)) =
      z.1 0 0 * (k.1 0 1 + ϖ ^ (-(r : ℤ)) * k.1 1 1) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hmat_zs
    rw [mul_add, ← mul_assoc]
    simpa [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hzm.1] using h
  have heq_v : Valued.v (ϖ ^ (-(s : ℤ))) =
      Valued.v (k.1 0 1 + ϖ ^ (-(r : ℤ)) * k.1 1 1) := by
    have hdiv : ϖ ^ (-(s : ℤ)) =
        (z.1 0 0 / c.1) * (k.1 0 1 + ϖ ^ (-(r : ℤ)) * k.1 1 1) := by
      field_simp [c.ne_zero]; linear_combination h01
    rw [hdiv, map_mul, hvc, one_mul]
  rw [v_varpi_zpow, neg_neg] at heq_v
  by_contra hne_rs
  rcases lt_trichotomy r s with hlt | heq | hgt
  · have hle : WithZero.exp (s : ℤ) ≤ WithZero.exp (r : ℤ) := by
      rw [heq_v]
      refine (Valuation.map_add _ _ _).trans (max_le (hk01_le.trans (by simp)) ?_)
      rw [map_mul, v_varpi_zpow, neg_neg, hk11_1, mul_one]
    rw [WithZero.exp_le_exp] at hle; omega
  · exact hne_rs heq
  · have hle : WithZero.exp (r : ℤ) ≤ WithZero.exp (s : ℤ) := by
      have hv1 : Valued.v (ϖ ^ (-(r : ℤ)) * k.1 1 1) = WithZero.exp (r : ℤ) := by
        rw [map_mul, v_varpi_zpow, neg_neg, hk11_1, mul_one]
      have hlt1 : Valued.v (k.1 0 1) < Valued.v (ϖ ^ (-(r : ℤ)) * k.1 1 1) := by
        rw [hv1]
        exact hk01_le.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
      have hadd := v_add_eq_right_of_lt hlt1
      rw [hadd, hv1] at heq_v
      rw [heq_v]
    rw [WithZero.exp_le_exp] at hle; omega

omit [IsTotallyReal F] in
lemma diagUr_surj (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    ∀ q : DoubleCoset.Quotient (diagZ v₀ hr₁0 hr₂0 : Set (GL (Fin 2) (New.LocField v₀)))
        (K_tree v₀ : Set (GL (Fin 2) (New.LocField v₀))),
      ∃ r : ℕ, DoubleCoset.mk (diagZ v₀ hr₁0 hr₂0) (K_tree v₀) (diagUr v₀ r) = q := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  let Z := diagZ v₀ hr₁0 hr₂0
  intro q
  induction q using Quotient.inductionOn' with | _ g =>
  obtain ⟨u, k, hu10, hk_mem, rfl⟩ := iwasawa_GL2_upper v₀ g
  have hu00 : u.1 0 0 ≠ 0 := left_ne_zero_of_mul (by
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hu10] using u.det.ne_zero)
  have hu11 : u.1 1 1 ≠ 0 := right_ne_zero_of_mul (by
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hu10] using u.det.ne_zero)
  let z0 : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![u.1 0 0, 0; 0, u.1 1 1]
    (by simp [Matrix.det_fin_two, hu00, hu11])
  have hz0 : z0 ∈ Z := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 z0).mpr ⟨rfl, rfl⟩
  let c := u.1 0 1 / u.1 0 0
  have hdecomp : u * k = z0 * Matrix.GeneralLinearGroup.mk'' !![1, c; 0, 1] (by simp [Matrix.det_fin_two]) * k := by
    apply Units.ext; rw [Units.val_mul, Units.val_mul, Units.val_mul]
    congr 1
    refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp only [z0, c, gl_mk''_val, hu10,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, mul_div_cancel₀ _ hu00]
  by_cases hc : Valued.v c ≤ 1
  · refine ⟨0, ?_⟩
    let k0 : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![1, c - 1; 0, 1] (by simp [Matrix.det_fin_two])
    have hk0_eq : Matrix.GeneralLinearGroup.mk'' !![1, c; 0, 1] (by simp [Matrix.det_fin_two]) =
        diagUr v₀ 0 * k0 := by
      apply Units.ext; rw [Units.val_mul]
      refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp only [diagUr, k0, gl_mk''_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, Nat.cast_zero, neg_zero, zpow_zero]
      ring
    have hk0_mem : k0 ∈ New.localIntGL (Fin 2) v₀ :=
      mem_localIntGL_of_entries v₀ (by simp [k0])
        (by simp only [k0, gl_mk''_val, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
            exact (Valuation.map_sub _ _ _).trans (max_le hc (map_one Valued.v).le))
        (by simp [k0]) (by simp [k0]) (by simp [k0, Matrix.det_fin_two])
    exact DoubleCoset.eq.mpr ⟨z0, hz0, k0 * k,
      Subgroup.mem_sup_right ((New.localIntGL (Fin 2) v₀).mul_mem hk0_mem hk_mem),
      by rw [hdecomp, hk0_eq]; group⟩
  · have hlt : 1 < Valued.v c := lt_of_not_ge hc
    have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, Valuation.map_zero] at hlt; exact not_lt_of_ge zero_le hlt
    obtain ⟨e, w, hcw⟩ := v_factor_varpi_unit v₀ hc0
    have he_neg : e < 0 := by
      rw [hcw, map_mul, v_varpi_zpow, v_unit_eq_one v₀ w, mul_one, ← WithZero.exp_zero,
        WithZero.exp_lt_exp] at hlt; omega
    let r : ℕ := (-e).toNat
    have her : -(r : ℤ) = e := by omega
    refine ⟨r, ?_⟩
    let zw : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![(w.1 : K), 0; 0, 1]
      (by simp [Matrix.det_fin_two, w.ne_zero])
    let kw : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![(w⁻¹.1 : K), 0; 0, 1]
      (by simp [Matrix.det_fin_two, w⁻¹.ne_zero])
    have hzw : zw ∈ Z := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 zw).mpr ⟨rfl, rfl⟩
    have hkw : kw ∈ New.localIntGL (Fin 2) v₀ :=
      mem_localIntGL_of_entries v₀ (New.mem_LocInt.mp w⁻¹.1.2) (by simp [kw]) (by simp [kw]) (by simp [kw])
        (by simp [kw, Matrix.det_fin_two, v_unit_eq_one v₀ w⁻¹])
    have hconj_c : Matrix.GeneralLinearGroup.mk'' !![1, c; 0, 1] (by simp [Matrix.det_fin_two]) =
        zw * diagUr v₀ r * kw := by
      apply Units.ext; rw [Units.val_mul, Units.val_mul]
      refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp only [zw, diagUr, kw, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul]
      · have hww : ((w : R) : K) * (((w⁻¹ : Rˣ) : R) : K) = 1 := by
          change ((w * w⁻¹ : Rˣ) : K) = 1
          rw [mul_inv_cancel, Units.val_one, Subring.coe_one]
        exact hww.symm
      · rw [hcw, her]; ring
    exact DoubleCoset.eq.mpr ⟨z0 * zw, Z.mul_mem hz0 hzw, kw * k,
      Subgroup.mem_sup_right ((New.localIntGL (Fin 2) v₀).mul_mem hkw hk_mem),
      by rw [hdecomp, hconj_c]; group⟩

def diagENat (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    ℕ ≃ DoubleCoset.Quotient (diagZ v₀ hr₁0 hr₂0 : Set (GL (Fin 2) (New.LocField v₀)))
        (K_tree v₀ : Set (GL (Fin 2) (New.LocField v₀))) :=
  Equiv.ofBijective (fun r : ℕ ↦ DoubleCoset.mk (diagZ v₀ hr₁0 hr₂0) (K_tree v₀) (diagUr v₀ r))
    ⟨diagUr_inj v₀ hne hr₁0 hr₂0, diagUr_surj v₀ hne hr₁0 hr₂0⟩

def diagH0 (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀} (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  diagZ v₀ hr₁0 hr₂0 ⊓ K_tree v₀

def diagHConj (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀} (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0)
    (g : GL (Fin 2) (New.LocField v₀)) : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  diagZ v₀ hr₁0 hr₂0 ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom

omit [IsTotallyReal F] in
lemma diagH0_eq_HConj_zero (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    diagH0 v₀ hr₁0 hr₂0 = diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ 0) := by
  have hur0 : diagUr v₀ 0 ∈ K_tree v₀ := Subgroup.mem_sup_right <|
    mem_localIntGL_of_entries v₀ (by simp [diagUr]) (by simp [diagUr]) (by simp [diagUr]) (by simp [diagUr])
      (by simp [diagUr, Matrix.det_fin_two])
  have hmap : (K_tree v₀).map (MulAut.conj (diagUr v₀ 0)).toMonoidHom = K_tree v₀ := by
    ext t; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ (K_tree v₀).mul_mem ((K_tree v₀).mul_mem hur0 ha)
      ((K_tree v₀).inv_mem hur0), fun ht ↦ ⟨(diagUr v₀ 0)⁻¹ * t * diagUr v₀ 0, (K_tree v₀).mul_mem
      ((K_tree v₀).mul_mem ((K_tree v₀).inv_mem hur0) ht) hur0, by group⟩⟩
  simp only [diagH0, diagHConj, hmap]

omit [IsTotallyReal F] in
lemma diagγ₁_not_scalar (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    ¬ ∃ c : (New.LocField v₀)ˣ, diagγ₁ v₀ hr₁0 hr₂0 = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  rintro ⟨c, hc⟩
  have hc' := congrArg Units.val hc
  have h00 := congrFun (congrFun hc' 0) 0
  have h11 := congrFun (congrFun hc' 1) 1
  simp [diagγ₁, Matrix.GeneralLinearGroup.scalar] at h00 h11
  exact hne (h00.trans h11.symm)

omit [IsTotallyReal F] in
lemma diagH_dc (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ)
    (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) {r₁ r₂ : New.LocField v₀}
    (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0)
    (q : DoubleCoset.Quotient (diagZ v₀ hr₁0 hr₂0 : Set (GL (Fin 2) (New.LocField v₀)))
        (K_tree v₀ : Set (GL (Fin 2) (New.LocField v₀))))
    (r : ℕ) (hq : q = diagENat v₀ hne hr₁0 hr₂0 r) :
    diagHConj v₀ hr₁0 hr₂0 q.out = diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ r) ∧
    fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * q.out) =
      fGL2 v₀ m hm ω u hu c₀ ((diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r) := by
  obtain ⟨z, hz, kt, hkt, hq_eq⟩ := DoubleCoset.eq.mp
    ((DoubleCoset.out_eq' q).trans (by rw [hq]; rfl)).symm
  have hns_γ1 := diagγ₁_not_scalar v₀ hne hr₁0 hr₂0
  refine ⟨?_, ?_⟩
  · ext x
    simp only [diagHConj, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨hxZ, t, ht, htx⟩
      refine ⟨hxZ, kt * t * kt⁻¹, (K_tree v₀).mul_mem ((K_tree v₀).mul_mem hkt ht)
        ((K_tree v₀).inv_mem hkt), ?_⟩
      have hcomm : z * x = x * z := centralizer_comm_of_non_scalar (diagγ₁ v₀ hr₁0 hr₂0) hns_γ1 hz hxZ
      calc (diagUr v₀ r) * (kt * t * kt⁻¹) * (diagUr v₀ r)⁻¹
          = z⁻¹ * ((z * diagUr v₀ r * kt) * t * (z * diagUr v₀ r * kt)⁻¹) * z := by group
        _ = z⁻¹ * x * z := by rw [← hq_eq, htx]
        _ = z⁻¹ * (x * z) := by rw [mul_assoc]
        _ = z⁻¹ * (z * x) := by rw [← hcomm]
        _ = x := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    · rintro ⟨hxZ, t, ht, htx⟩
      refine ⟨hxZ, kt⁻¹ * t * kt, (K_tree v₀).mul_mem ((K_tree v₀).mul_mem
        ((K_tree v₀).inv_mem hkt) ht) hkt, ?_⟩
      have hcomm : z * x = x * z := centralizer_comm_of_non_scalar (diagγ₁ v₀ hr₁0 hr₂0) hns_γ1 hz hxZ
      calc q.out * (kt⁻¹ * t * kt) * q.out⁻¹
          = z * (diagUr v₀ r * t * (diagUr v₀ r)⁻¹) * z⁻¹ := by rw [hq_eq]; group
        _ = z * x * z⁻¹ := by rw [htx]
        _ = (x * z) * z⁻¹ := by rw [hcomm]
        _ = x := by rw [mul_assoc, mul_inv_cancel, mul_one]
  · have hz_comm : z⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * z = diagγ₁ v₀ hr₁0 hr₂0 := by
      have h := Subgroup.mem_centralizer_iff.mp hz (diagγ₁ v₀ hr₁0 hr₂0) rfl
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
    have heq_m : q.out⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * q.out =
        kt⁻¹ * ((diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r) * kt := by
      rw [hq_eq]
      calc (z * diagUr v₀ r * kt)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * (z * diagUr v₀ r * kt)
          = kt⁻¹ * ((diagUr v₀ r)⁻¹ * (z⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * z) * diagUr v₀ r) * kt := by group
        _ = kt⁻¹ * ((diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r) * kt := by rw [hz_comm]
    rw [heq_m, fGL2_conj_K_tree v₀ m hm ω u hu c₀ hkt]

end OrbitalMatching

end Lib.HilbertGalois.LDM
