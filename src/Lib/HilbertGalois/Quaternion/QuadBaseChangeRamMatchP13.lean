module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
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

section IwahoriAlgebra
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

noncomputable def repRes {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) : New.LocInt v :=
  (IsLocalRing.residue_surjective c).choose

lemma residue_repRes {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) : IsLocalRing.residue (New.LocInt v) (repRes v c) = c :=
  (IsLocalRing.residue_surjective c).choose_spec

lemma val_le_exp_neg_one_of_lt_one {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {x : New.LocField v} (hx : Valued.v x < 1) : Valued.v x ≤ WithZero.exp (-1) := by
  obtain h0 | hne := eq_or_ne (Valued.v x) 0
  · rw [h0]; exact zero_le
  · obtain ⟨γ, hγ⟩ := WithZero.ne_zero_iff_exists.mp hne
    rw [← hγ, WithZero.coe_lt_one] at hx
    rw [← hγ, WithZero.exp, WithZero.coe_le_coe]
    change Multiplicative.toAdd γ ≤ -1
    have : Multiplicative.toAdd γ < 0 := hx
    omega

lemma v_repRes_eq_one {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {c : New.ResField v} (hc : c ≠ 0) :
    Valued.v ((repRes v c : New.LocInt v) : New.LocField v) = 1 := by
  by_contra hne
  have hlt : Valued.v ((repRes v c : New.LocInt v) : New.LocField v) < 1 :=
    lt_of_le_of_ne (repRes v c).2 hne
  have hmax : repRes v c ∈ IsLocalRing.maximalIdeal (New.LocInt v) :=
    (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt
  exact hc (by rw [← residue_repRes v c]; exact (IsLocalRing.residue_eq_zero_iff (repRes v c)).mpr hmax)

lemma v_sub_lt_one_iff_residue_eq {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (x y : New.LocInt v) :
    Valued.v ((x : New.LocField v) - (y : New.LocField v)) < 1 ↔
      IsLocalRing.residue (New.LocInt v) x = IsLocalRing.residue (New.LocInt v) y := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact ⟨fun h ↦ (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr h,
    fun h ↦ (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp h⟩

noncomputable def resQuadChar {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (c : New.ResField (w.below F)) : ℂ :=
  if c = 0 then 0 else localQuadCharVal F d w hwσ ((repRes (w.below F) c : New.LocInt (w.below F)) :
    New.LocField (w.below F))

lemma resQuadChar_eq_of_val_le {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {x : New.LocField (w.below F)} (hx : Valued.v x ≤ 1) :
    (if Valued.v x = 1 then localQuadCharVal F d w hwσ x else 0) =
      resQuadChar w hwσ (IsLocalRing.residue (New.LocInt (w.below F)) ⟨x, hx⟩) := by
  let v := w.below F
  let x₀ : New.LocInt v := ⟨x, hx⟩
  by_cases h1 : Valued.v x = 1
  · have hc0 : IsLocalRing.residue (New.LocInt v) x₀ ≠ 0 := by
      rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
      intro hmax
      exact not_lt_of_ge h1.ge ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp hmax)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, resQuadChar,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc0]
    have hrep_v : Valued.v ((repRes v (IsLocalRing.residue (New.LocInt v) x₀) : New.LocInt v) :
        New.LocField v) = 1 := v_repRes_eq_one v hc0
    have hlt : Valued.v (x - ((repRes v (IsLocalRing.residue (New.LocInt v) x₀) : New.LocInt v) :
        New.LocField v) * 1) < 1 := by
      rw [mul_one, show x = (x₀ : New.LocField v) from rfl, v_sub_lt_one_iff_residue_eq,
        residue_repRes]
    have h1_val : localQuadCharVal F d w hwσ (1 : New.LocField v) = 1 := by
      simp only [localQuadCharVal, one_ne_zero, ↓reduceDIte, localQuadChar]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨1, by simp⟩ h
    rw [localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram hrep_v
      (by simp : Valued.v (1 : New.LocField v) = 1) hlt, h1_val, mul_one]
  · have hlt : Valued.v x < 1 := lt_of_le_of_ne hx h1
    have hc0 : IsLocalRing.residue (New.LocInt v) x₀ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]
      exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, resQuadChar, hc0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

lemma resQuadChar_mul {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (a b : New.ResField (w.below F)) :
    resQuadChar w hwσ (a * b) = resQuadChar w hwσ a * resQuadChar w hwσ b := by
  let v := w.below F
  by_cases ha : a = 0
  · subst ha; simp [resQuadChar]
  · by_cases hb : b = 0
    · subst hb; simp [resQuadChar]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      let xa := ((repRes v a : New.LocInt v) : New.LocField v)
      let xb := ((repRes v b : New.LocInt v) : New.LocField v)
      let xab := ((repRes v (a * b) : New.LocInt v) : New.LocField v)
      have hva : Valued.v xa = 1 := v_repRes_eq_one v ha
      have hvb : Valued.v xb = 1 := v_repRes_eq_one v hb
      have hlt : Valued.v (xab - xa * xb) < 1 := by
        have hres : IsLocalRing.residue (New.LocInt v) (repRes v (a * b)) =
            IsLocalRing.residue (New.LocInt v) (repRes v a * repRes v b) := by
          rw [map_mul, residue_repRes, residue_repRes, residue_repRes]
        exact (v_sub_lt_one_iff_residue_eq v _ _).mpr hres
      simp only [resQuadChar, hab, ha, hb, ↓reduceIte]
      exact localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram hva hvb hlt

lemma sum_resQuadChar_affine {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (a b : New.ResField (w.below F)) (hb : b ≠ 0) :
    let v := w.below F
    let _ : Fintype (New.ResField v) := Fintype.ofFinite (New.ResField v)
    ∑ c : New.ResField v, resQuadChar w hwσ (a - c * b) = 0 := by
  intro v _
  let e_aff : New.ResField v ≃ New.ResField v :=
    { toFun := fun c ↦ a - c * b
      invFun := fun y ↦ (a - y) * b⁻¹
      left_inv := fun c ↦ by simp [mul_assoc, mul_inv_cancel₀ hb]
      right_inv := fun y ↦ by simp [mul_assoc, inv_mul_cancel₀ hb] }
  have hshift_aff : ∑ c : New.ResField v, resQuadChar w hwσ (a - c * b) =
      ∑ x : New.ResField v, resQuadChar w hwσ x :=
    Equiv.sum_comp e_aff (resQuadChar w hwσ)
  rw [hshift_aff]
  obtain ⟨u_ns, hu_v, hu_neg⟩ := localQuadChar_ne_one_exists hd hd8 hσ w hwσ hram
  let u₀ : New.LocInt v := ⟨u_ns.1, hu_v.le⟩
  let ur : New.ResField v := IsLocalRing.residue (New.LocInt v) u₀
  have hur_ne : ur ≠ 0 := by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
    intro hmax
    exact not_lt_of_ge hu_v.ge ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp hmax)
  have hur_char : resQuadChar w hwσ ur = -1 := by
    rw [← resQuadChar_eq_of_val_le hd hd8 hσ w hwσ hram hu_v.le, ite_eq_left_iff.mpr fun h ↦ absurd hu_v h]
    simp [localQuadCharVal, u_ns.ne_zero, hu_neg]
  let e_mul : New.ResField v ≃ New.ResField v :=
    { toFun := fun x ↦ ur * x
      invFun := fun x ↦ ur⁻¹ * x
      left_inv := fun x ↦ by simp [← mul_assoc, inv_mul_cancel₀ hur_ne]
      right_inv := fun x ↦ by simp [← mul_assoc, mul_inv_cancel₀ hur_ne] }
  let S := ∑ x : New.ResField v, resQuadChar w hwσ x
  have hS : S = -S := by
    calc S = ∑ x : New.ResField v, resQuadChar w hwσ (ur * x) :=
          (Equiv.sum_comp e_mul (resQuadChar w hwσ)).symm
      _ = ∑ x : New.ResField v, -(resQuadChar w hwσ x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [resQuadChar_mul hd hd8 hσ w hwσ hram, hur_char, neg_one_mul]
      _ = -S := by rw [Finset.sum_neg_distrib]
  linear_combination hS / 2

noncomputable def iwahoriR1 {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) : GL (Fin 2) (New.LocField v) :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.of ![![(New.uniformizer v : New.LocField v), ((repRes v c : New.LocInt v) : New.LocField v)],
      ![0, 1]])
    (by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      exact (New.uniformizer v).isUnit)

noncomputable def iwahoriR2 {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) : GL (Fin 2) (New.LocField v) :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.of ![![1, 0],
      ![(New.uniformizer v : New.LocField v) * ((repRes v c : New.LocInt v) : New.LocField v),
        (New.uniformizer v : New.LocField v)]])
    (by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, sub_zero]
      exact (New.uniformizer v).isUnit)

lemma mem_dc_d1_iff {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    let d₁ : GL (Fin 2) (New.LocField v) :=
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
        (by simp [Matrix.det_diagonal])
    g ∈ DoubleCoset.doubleCoset d₁ (localIwahori v) (localIwahori v) ↔
      (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
      Valued.v (g.det : New.LocField v) = WithZero.exp (-1) ∧
      Valued.v (g.1 1 0) < 1 ∧ Valued.v (g.1 1 1) = 1 := by
  intro d₁
  let I_v := localIwahori v
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  have hd1_int : ∀ i j : Fin 2, Valued.v (d₁.1 i j) ≤ 1 := fun i j ↦ by
    match i, j with
    | 0, 0 =>
      change Valued.v (ϖ : New.LocField v) ≤ 1
      rw [New.v_uniformizer v]; exact WithZero.exp_le_one_iff.mpr (by omega)
    | 0, 1 => change Valued.v (0 : New.LocField v) ≤ 1; simp
    | 1, 0 => change Valued.v (0 : New.LocField v) ≤ 1; simp
    | 1, 1 => change Valued.v (1 : New.LocField v) ≤ 1; simp
  constructor
  · intro hg
    rcases DoubleCoset.mem_doubleCoset.mp hg with ⟨a, ha, b, hb, rfl⟩
    have haI := localIwahori_diag_v_eq_one ha
    have hbI := localIwahori_diag_v_eq_one hb
    have ha_int := ((mem_localIntGL_iff_det v a).mp (localIwahori_le_localIntGL v ha)).1
    have hb_int := ((mem_localIntGL_iff_det v b).mp (localIwahori_le_localIntGL v hb)).1
    have ha_det := ((mem_localIntGL_iff_det v a).mp (localIwahori_le_localIntGL v ha)).2
    have hb_det := ((mem_localIntGL_iff_det v b).mp (localIwahori_le_localIntGL v hb)).2
    have hd1_det : Valued.v (d₁.det : New.LocField v) = WithZero.exp (-1) := by
      rw [show (d₁.det : New.LocField v) = d₁.1.det from rfl, Matrix.det_fin_two]
      simp [d₁, New.v_uniformizer v]
    have hϖ_lt : Valued.v (ϖ : New.LocField v) < 1 := by
      rw [New.v_uniformizer v]; exact WithZero.exp_lt_one_iff.mpr (by omega)
    refine ⟨fun i j ↦ v_mat_mul_le v (v_mat_mul_le v ha_int hd1_int) hb_int i j, ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
        ha_det, hd1_det, hb_det, one_mul, mul_one]
    · have hmul : (a * d₁ * b).1 1 0 = a.1 1 0 * (ϖ : New.LocField v) * b.1 0 0 + a.1 1 1 * b.1 1 0 := by
        simp [d₁, ϖ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul, map_mul, hbI.1, mul_one]
        calc Valued.v (a.1 1 0) * Valued.v (ϖ : New.LocField v)
            ≤ 1 * Valued.v (ϖ : New.LocField v) := mul_le_mul_of_nonneg_right haI.2.2.1.le zero_le
          _ = Valued.v (ϖ : New.LocField v) := one_mul _
          _ < 1 := hϖ_lt
      · rw [map_mul, haI.2.1, one_mul]; exact hbI.2.2.1
    · have hmul : (a * d₁ * b).1 1 1 = a.1 1 0 * (ϖ : New.LocField v) * b.1 0 1 + a.1 1 1 * b.1 1 1 := by
        simp [d₁, ϖ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      have ht1 : Valued.v (a.1 1 0 * (ϖ : New.LocField v) * b.1 0 1) < 1 := by
        rw [map_mul, map_mul]
        calc Valued.v (a.1 1 0) * Valued.v (ϖ : New.LocField v) * Valued.v (b.1 0 1)
            ≤ 1 * Valued.v (ϖ : New.LocField v) * 1 :=
              mul_le_mul' (mul_le_mul_of_nonneg_right haI.2.2.1.le zero_le) (hbI.2.2.2 0 1)
          _ = Valued.v (ϖ : New.LocField v) := by rw [one_mul, mul_one]
          _ < 1 := hϖ_lt
      have ht2 : Valued.v (a.1 1 1 * b.1 1 1) = 1 := by rw [map_mul, haI.2.1, hbI.2.1, mul_one]
      rw [hmul, Valued.v.map_add_of_distinct_val (by rw [ht2]; exact ht1.ne), ht2]
      exact max_eq_right ht1.le
  · rintro ⟨hint, hdet, h10, h11⟩
    have hdiv_le : Valued.v (g.1 0 1 / g.1 1 1) ≤ 1 := by
      rw [map_div₀, h11, div_one]; exact hint 0 1
    let c := IsLocalRing.residue (New.LocInt v) ⟨g.1 0 1 / g.1 1 1, hdiv_le⟩
    let r := iwahoriR1 v c
    have hr_dc : r ∈ DoubleCoset.doubleCoset d₁ I_v I_v := by
      let u : GL (Fin 2) (New.LocField v) :=
        Matrix.GeneralLinearGroup.mk''
          (Matrix.of ![![1, ((repRes v c : New.LocInt v) : New.LocField v)], ![0, 1]])
          (by rw [Matrix.det_fin_two]; simp)
      have hu_I : u ∈ I_v := by
        rw [mem_localIwahori_iff, mem_localIntGL_iff_det]
        refine ⟨⟨fun i j ↦ ?_, ?_⟩, ?_⟩
        · match i, j with
          | 0, 0 => change Valued.v (1 : New.LocField v) ≤ 1; simp
          | 0, 1 => exact (repRes v c).2
          | 1, 0 => change Valued.v (0 : New.LocField v) ≤ 1; simp
          | 1, 1 => change Valued.v (1 : New.LocField v) ≤ 1; simp
        · rw [show (u.det : New.LocField v) = u.1.det from rfl, Matrix.det_fin_two]
          simp [u]
        · change Valued.v (0 : New.LocField v) < 1; simp
      have hr_eq : r = u * d₁ * 1 := by
        apply Units.ext
        ext i j
        rw [Units.val_mul, Units.val_mul, Units.val_one, Matrix.mul_one, Matrix.mul_apply,
          Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [r, iwahoriR1, u, d₁]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨u, hu_I, 1, I_v.one_mem, hr_eq⟩
    have hrdet : (r.det : New.LocField v) = ϖ := by
      rw [show (r.det : New.LocField v) = r.1.det from rfl, Matrix.det_fin_two]
      simp [r, iwahoriR1, ϖ]
    have hrinv00 : r⁻¹.1 0 0 = (ϖ : New.LocField v)⁻¹ := by
      rw [gl_fin_two_inv_entries]
      change (1 : New.LocField v) / (r.det : New.LocField v) = (ϖ : New.LocField v)⁻¹
      rw [hrdet, one_div]
    have hrinv01 : r⁻¹.1 0 1 = -(ϖ : New.LocField v)⁻¹ * ((repRes v c : New.LocInt v) : New.LocField v) := by
      rw [gl_fin_two_inv_entries]
      change -((repRes v c : New.LocInt v) : New.LocField v) / (r.det : New.LocField v) = _
      rw [hrdet]; ring
    have hrinv10 : r⁻¹.1 1 0 = 0 := by
      rw [gl_fin_two_inv_entries]
      change -(0 : New.LocField v) / (r.det : New.LocField v) = 0
      simp
    have hrinv11 : r⁻¹.1 1 1 = 1 := by
      rw [gl_fin_two_inv_entries]
      change (ϖ : New.LocField v) / (r.det : New.LocField v) = 1
      rw [hrdet, div_self ϖ.ne_zero]
    have hmul_I : r⁻¹ * g ∈ I_v := by
      have hm00 : (r⁻¹ * g).1 0 0 =
          (ϖ : New.LocField v)⁻¹ * (g.1 0 0 - (repRes v c : New.LocInt v) * g.1 1 0) := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hrinv00, hrinv01]; ring
      have hm01 : (r⁻¹ * g).1 0 1 =
          (ϖ : New.LocField v)⁻¹ * (g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1) := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hrinv00, hrinv01]; ring
      have hm10 : (r⁻¹ * g).1 1 0 = g.1 1 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hrinv10, hrinv11]; ring
      have hm11 : (r⁻¹ * g).1 1 1 = g.1 1 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hrinv10, hrinv11]; ring
      have h01_lt : Valued.v (g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1) < 1 := by
        have hg11_ne : g.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h11]; exact one_ne_zero)
        have hsub : Valued.v (g.1 0 1 / g.1 1 1 - (repRes v c : New.LocInt v)) < 1 := by
          change Valued.v (((⟨g.1 0 1 / g.1 1 1, hdiv_le⟩ : New.LocInt v) : New.LocField v) -
            (repRes v c : New.LocInt v)) < 1
          rw [v_sub_lt_one_iff_residue_eq, residue_repRes]
        rw [show g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1 =
            (g.1 0 1 / g.1 1 1 - (repRes v c : New.LocInt v)) * g.1 1 1 by
            field_simp [hg11_ne], map_mul, h11, mul_one]
        exact hsub
      have h01_le_varpi : Valued.v (g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1) ≤
          WithZero.exp (-1) := val_le_exp_neg_one_of_lt_one v h01_lt
      have hm01_le : Valued.v ((r⁻¹ * g).1 0 1) ≤ 1 := by
        rw [hm01, map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v _ ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left h01_le_varpi zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      have h00_val : Valued.v (g.1 0 0 - (repRes v c : New.LocInt v) * g.1 1 0) =
          WithZero.exp (-1) := by
        have hrel : g.1 1 1 * (g.1 0 0 - (repRes v c : New.LocInt v) * g.1 1 0) =
            (g.det : New.LocField v) +
            (g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1) * g.1 1 0 := by
          rw [show (g.det : New.LocField v) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 from
              Matrix.det_fin_two g.1]
          ring
        have h10_le_varpi : Valued.v (g.1 1 0) ≤ WithZero.exp (-1) :=
          val_le_exp_neg_one_of_lt_one v h10
        have ht2_lt : Valued.v ((g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1) * g.1 1 0) <
            WithZero.exp (-1) := by
          rw [map_mul]
          calc Valued.v _ * Valued.v (g.1 1 0) ≤ WithZero.exp (-1) * WithZero.exp (-1) :=
                mul_le_mul' h01_le_varpi h10_le_varpi
            _ < WithZero.exp (-1) := by
                rw [← WithZero.exp_add]; exact WithZero.exp_lt_exp.mpr (by omega)
        have hprod := congrArg Valued.v hrel
        rw [map_mul, h11, one_mul, Valued.v.map_add_of_distinct_val (by rw [hdet]; exact ht2_lt.ne'),
          hdet, max_eq_left ht2_lt.le] at hprod
        exact hprod
      have hm00_le : Valued.v ((r⁻¹ * g).1 0 0) ≤ 1 := by
        rw [hm00, map_mul, map_inv₀, New.v_uniformizer v, h00_val,
          inv_mul_cancel₀ WithZero.exp_ne_zero]
      have hmdet : Valued.v ((r⁻¹ * g).det : New.LocField v) = 1 := by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
          hrdet, New.v_uniformizer v, hdet, inv_mul_cancel₀ WithZero.exp_ne_zero]
      rw [mem_localIwahori_iff, mem_localIntGL_iff_det]
      refine ⟨⟨fun i j ↦ ?_, hmdet⟩, by rw [hm10]; exact h10⟩
      match i, j with
      | 0, 0 => exact hm00_le
      | 0, 1 => exact hm01_le
      | 1, 0 => rw [hm10]; exact h10.le
      | 1, 1 => rw [hm11, h11]
    rcases DoubleCoset.mem_doubleCoset.mp hr_dc with ⟨a, ha, b, hb, hr_eq⟩
    exact DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * (r⁻¹ * g), I_v.mul_mem hb hmul_I, by
      calc g = r * (r⁻¹ * g) := by group
        _ = a * d₁ * b * (r⁻¹ * g) := by rw [hr_eq]
        _ = a * d₁ * (b * (r⁻¹ * g)) := by group⟩

lemma iwahoriR1_det {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) : ((iwahoriR1 v c).det : New.LocField v) = (New.uniformizer v : New.LocField v) := by
  rw [show ((iwahoriR1 v c).det : New.LocField v) = (iwahoriR1 v c).1.det from rfl, Matrix.det_fin_two]
  simp [iwahoriR1]

lemma iwahoriR1_inv_entries {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) :
    (iwahoriR1 v c)⁻¹.1 0 0 = (New.uniformizer v : New.LocField v)⁻¹ ∧
    (iwahoriR1 v c)⁻¹.1 0 1 = -(New.uniformizer v : New.LocField v)⁻¹ *
      ((repRes v c : New.LocInt v) : New.LocField v) ∧
    (iwahoriR1 v c)⁻¹.1 1 0 = 0 ∧
    (iwahoriR1 v c)⁻¹.1 1 1 = 1 := by
  have hdet := iwahoriR1_det v c
  rw [gl_fin_two_inv_entries]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : New.LocField v) / ((iwahoriR1 v c).det : New.LocField v) = _
    rw [hdet, one_div]
  · change -((repRes v c : New.LocInt v) : New.LocField v) / ((iwahoriR1 v c).det : New.LocField v) = _
    rw [hdet]; ring
  · change -(0 : New.LocField v) / ((iwahoriR1 v c).det : New.LocField v) = 0; simp
  · change (New.uniformizer v : New.LocField v) / ((iwahoriR1 v c).det : New.LocField v) = 1
    rw [hdet, div_self (New.uniformizer v).ne_zero]

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
