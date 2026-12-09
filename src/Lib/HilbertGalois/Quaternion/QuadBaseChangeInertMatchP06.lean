module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section HeckeAlgebraReduction

lemma rLift_inv_mul_entries {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (u : New.ResField v) (g : GL (Fin 2) (New.LocField v)) :
    let u_int : New.LocInt v := (IsLocalRing.residue_surjective u).choose
    ((rLift v u)⁻¹ * g) 0 0 = (New.uniformizer v : New.LocField v)⁻¹ * (g 0 0 - (u_int : New.LocField v) * g 1 0) ∧
      ((rLift v u)⁻¹ * g) 0 1 = (New.uniformizer v : New.LocField v)⁻¹ * (g 0 1 - (u_int : New.LocField v) * g 1 1) ∧
      ((rLift v u)⁻¹ * g) 1 0 = g 1 0 ∧
      ((rLift v u)⁻¹ * g) 1 1 = g 1 1 := by
  intro u_int
  have hinv_gl : (rLift v u)⁻¹ =
      Matrix.GeneralLinearGroup.mk''
        !![(New.uniformizer v : New.LocField v)⁻¹,
           -(New.uniformizer v : New.LocField v)⁻¹ * (u_int : New.LocField v); 0, 1]
        (by simp [Matrix.det_fin_two]) := by
    let invM := Matrix.GeneralLinearGroup.mk''
      !![(New.uniformizer v : New.LocField v)⁻¹,
         -(New.uniformizer v : New.LocField v)⁻¹ * (u_int : New.LocField v); 0, 1]
      (by simp [Matrix.det_fin_two])
    have hmul : rLift v u * invM = 1 := by
      apply Units.ext; exact Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [rLift, invM, Matrix.mul_apply, Fin.sum_univ_two]
        ring
    calc (rLift v u)⁻¹ = (rLift v u)⁻¹ * 1 := (mul_one _).symm
      _ = (rLift v u)⁻¹ * (rLift v u * invM) := by rw [hmul]
      _ = ((rLift v u)⁻¹ * rLift v u) * invM := (mul_assoc _ _ _).symm
      _ = invM := by simp
  have hinv : ((rLift v u)⁻¹).1 =
      !![(New.uniformizer v : New.LocField v)⁻¹,
         -(New.uniformizer v : New.LocField v)⁻¹ * (u_int : New.LocField v); 0, 1] :=
    congrArg Units.val hinv_gl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

lemma rInf_mem_T {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    localSphericalHeckeT v (rInf v) = 1 := by
  let d_v : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  let w0 : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])
  have hw0 : w0 ∈ New.localIntGL (Fin 2) v := by
    rw [mem_intGL_iff_det_fin2]
    refine ⟨fun i j ↦ ?_, by simp [w0, Matrix.det_fin_two]⟩
    fin_cases i <;> fin_cases j <;> simp [w0]
  have heq : rInf v = w0 * d_v * w0 := by
    have hr : (rInf v).1 = Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)] := rfl
    have hw : w0.1 = !![0, 1; 1, 0] := rfl
    have hd : d_v.1 = Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1] := rfl
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    rw [Units.val_mul, Units.val_mul, hr, hw, hd]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, zero_ne_one,
        ↓reduceIte] <;> ring
  have hmem : rInf v ∈ DoubleCoset.doubleCoset d_v (New.localIntGL (Fin 2) v) (New.localIntGL (Fin 2) v) :=
    DoubleCoset.mem_doubleCoset.mpr ⟨w0, hw0, w0, hw0, heq⟩
  dsimp only [localSphericalHeckeT]
  split_ifs with h
  · rfl
  · exact absurd hmem h

lemma rLift_mem_T {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (u : New.ResField v) : localSphericalHeckeT v (rLift v u) = 1 := by
  let d_v : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  let u_int : New.LocInt v := (IsLocalRing.residue_surjective u).choose
  let k : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' !![1, (u_int : New.LocField v); 0, 1]
      (by simp [Matrix.det_fin_two])
  have hk : k ∈ New.localIntGL (Fin 2) v := by
    rw [mem_intGL_iff_det_fin2]
    refine ⟨fun i j ↦ ?_, by simp [k, Matrix.det_fin_two]⟩
    fin_cases i <;> fin_cases j <;> simp [k]
    exact u_int.2
  have heq : rLift v u = k * d_v * 1 := by
    apply Units.ext; exact Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [rLift, u_int, d_v, k, Matrix.mul_apply, Fin.sum_univ_two]
  have hmem : rLift v u ∈ DoubleCoset.doubleCoset d_v (New.localIntGL (Fin 2) v) (New.localIntGL (Fin 2) v) :=
    DoubleCoset.mem_doubleCoset.mpr ⟨k, hk, 1, (New.localIntGL (Fin 2) v).one_mem, heq⟩
  dsimp only [localSphericalHeckeT]
  split_ifs with h
  · rfl
  · exact absurd hmem h

lemma heckeT_coset_cover_and_eq_I_fn {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) :
    (∀ g, localSphericalHeckeT v g = I_fn v 1 g) ∧
    (∀ g, (∀ i j : Fin 2, Valued.v (g i j) ≤ 1) ∧ Valued.v g.1.det = WithZero.exp (-1) →
      (∃ k ∈ New.localIntGL (Fin 2) v, g = rInf v * k) ∨
        (∃ u : New.ResField v, ∃ k ∈ New.localIntGL (Fin 2) v, g = rLift v u * k)) := by
  let K_v := New.localIntGL (Fin 2) v
  have h_cov : ∀ g : GL (Fin 2) (New.LocField v),
      (∀ i j : Fin 2, Valued.v (g i j) ≤ 1) → Valued.v g.1.det = WithZero.exp (-1) →
      (∃ k ∈ K_v, g = rInf v * k) ∨ (∃ u : New.ResField v, ∃ k ∈ K_v, g = rLift v u * k) := by
    intro g hg_int hg_det
    by_cases hbot : Valued.v (g 1 0) ≤ WithZero.exp (-1) ∧ Valued.v (g 1 1) ≤ WithZero.exp (-1)
    · left
      refine ⟨(rInf v)⁻¹ * g, ?_, by group⟩
      rw [mem_intGL_iff_det_fin2]
      obtain ⟨h00, h01, h10, h11⟩ := rInf_inv_mul_entries v g
      refine ⟨fun i j ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j
        · exact (by rw [h00]; exact hg_int 0 0 : Valued.v (((rInf v)⁻¹ * g) 0 0) ≤ 1)
        · exact (by rw [h01]; exact hg_int 0 1 : Valued.v (((rInf v)⁻¹ * g) 0 1) ≤ 1)
        · exact (by rw [h10]; exact (v_exp_inv_mul_le_one_iff v _).mpr hbot.1 :
            Valued.v (((rInf v)⁻¹ * g) 1 0) ≤ 1)
        · exact (by rw [h11]; exact (v_exp_inv_mul_le_one_iff v _).mpr hbot.2 :
            Valued.v (((rInf v)⁻¹ * g) 1 1) ≤ 1)
      · have hr_det : (rInf v).1.det = (New.uniformizer v : New.LocField v) := by
          simp [rInf_entries, Matrix.det_diagonal]
        rw [Units.val_mul, Matrix.det_mul, map_mul, det_val_inv_GL, map_inv₀, hr_det,
          New.v_uniformizer, hg_det, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add]
        simp
    · right
      have h_res_ne : New.residueOrZero (g 1 0) ≠ 0 ∨ New.residueOrZero (g 1 1) ≠ 0 := by
        rw [not_and_or] at hbot
        rcases hbot with h10 | h11
        · left; exact fun h ↦ h10 (v_lt_one_iff_le_exp_neg_one.mp
            ((New.residueOrZero_eq_zero_iff_lt (hg_int 1 0)).mp h))
        · right; exact fun h ↦ h11 (v_lt_one_iff_le_exp_neg_one.mp
            ((New.residueOrZero_eq_zero_iff_lt (hg_int 1 1)).mp h))
      have hdet_res : New.residueOrZero (g 0 0) * New.residueOrZero (g 1 1) -
          New.residueOrZero (g 0 1) * New.residueOrZero (g 1 0) = 0 := by
        rw [← residueOrZero_mul_of_le (hg_int 0 0) (hg_int 1 1),
          ← residueOrZero_mul_of_le (hg_int 0 1) (hg_int 1 0),
          ← residueOrZero_sub_of_le
            (by rw [map_mul]; exact mul_le_one' (hg_int 0 0) (hg_int 1 1))
            (by rw [map_mul]; exact mul_le_one' (hg_int 0 1) (hg_int 1 0))]
        have h_det_eq : g 0 0 * g 1 1 - g 0 1 * g 1 0 = g.1.det := by simp [Matrix.det_fin_two]
        rw [h_det_eq, New.residueOrZero_eq_zero_iff_lt (by rw [hg_det]; exact WithZero.exp_le_exp.mpr (by omega))]
        rw [hg_det, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      let u : New.ResField v :=
        if New.residueOrZero (g 1 0) ≠ 0
        then New.residueOrZero (g 0 0) / New.residueOrZero (g 1 0)
        else New.residueOrZero (g 0 1) / New.residueOrZero (g 1 1)
      let u_int : New.LocInt v := (IsLocalRing.residue_surjective u).choose
      have hu_res : New.residueOrZero (u_int : New.LocField v) = u := by
        rw [New.residueOrZero_coe]
        exact (IsLocalRing.residue_surjective u).choose_spec
      have h_res0 : New.residueOrZero (g 0 0 - (u_int : New.LocField v) * g 1 0) = 0 := by
        rw [residueOrZero_sub_of_le (hg_int 0 0) (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 0)),
          residueOrZero_mul_of_le u_int.2 (hg_int 1 0), hu_res]
        dsimp only [u]
        split_ifs with hc
        · rw [div_mul_cancel₀ _ hc, sub_self]
        · have hd : New.residueOrZero (g 1 1) ≠ 0 := h_res_ne.resolve_left hc
          have hc0 : New.residueOrZero (g 1 0) = 0 := not_not.mp hc
          have ha0 : New.residueOrZero (g 0 0) = 0 := by
            rw [hc0, mul_zero, sub_zero] at hdet_res
            exact (mul_eq_zero.mp hdet_res).resolve_right hd
          rw [ha0, hc0, mul_zero, sub_self]
      have h_res1 : New.residueOrZero (g 0 1 - (u_int : New.LocField v) * g 1 1) = 0 := by
        rw [residueOrZero_sub_of_le (hg_int 0 1) (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 1)),
          residueOrZero_mul_of_le u_int.2 (hg_int 1 1), hu_res]
        dsimp only [u]
        split_ifs with hc
        · have hb : New.residueOrZero (g 0 0) * New.residueOrZero (g 1 1) =
              New.residueOrZero (g 0 1) * New.residueOrZero (g 1 0) := sub_eq_zero.mp hdet_res
          rw [div_mul_eq_mul_div, hb, mul_div_cancel_right₀ _ hc, sub_self]
        · have hd : New.residueOrZero (g 1 1) ≠ 0 := h_res_ne.resolve_left hc
          rw [div_mul_cancel₀ _ hd, sub_self]
      refine ⟨u, (rLift v u)⁻¹ * g, ?_, by group⟩
      rw [mem_intGL_iff_det_fin2]
      obtain ⟨h00, h01, h10, h11⟩ := rLift_inv_mul_entries v u g
      refine ⟨fun i j ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j
        · exact (by rw [h00]; exact (v_exp_inv_mul_le_one_iff v _).mpr <| v_lt_one_iff_le_exp_neg_one.mp <|
            (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le (hg_int 0 0)
              (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 0)))).mp h_res0 :
            Valued.v (((rLift v u)⁻¹ * g) 0 0) ≤ 1)
        · exact (by rw [h01]; exact (v_exp_inv_mul_le_one_iff v _).mpr <| v_lt_one_iff_le_exp_neg_one.mp <|
            (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le (hg_int 0 1)
              (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 1)))).mp h_res1 :
            Valued.v (((rLift v u)⁻¹ * g) 0 1) ≤ 1)
        · exact (by rw [h10]; exact hg_int 1 0 : Valued.v (((rLift v u)⁻¹ * g) 1 0) ≤ 1)
        · exact (by rw [h11]; exact hg_int 1 1 : Valued.v (((rLift v u)⁻¹ * g) 1 1) ≤ 1)
      · have hr_det : (rLift v u).1.det = (New.uniformizer v : New.LocField v) := by
          simp [rLift, Matrix.det_fin_two]
        rw [Units.val_mul, Matrix.det_mul, map_mul, det_val_inv_GL, map_inv₀, hr_det,
          New.v_uniformizer, hg_det, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add]
        simp
  refine ⟨fun g ↦ ?_, fun g ⟨hg_int, hg_det⟩ ↦ h_cov g hg_int hg_det⟩
  let d_v : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  by_cases hg : g ∈ DoubleCoset.doubleCoset d_v K_v K_v
  · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    have hk₁_int := ((mem_intGL_iff_det_fin2 v k₁).mp hk₁).1
    have hk₂_int := ((mem_intGL_iff_det_fin2 v k₂).mp hk₂).1
    have hk₁_det := ((mem_intGL_iff_det_fin2 v k₁).mp hk₁).2
    have hk₂_det := ((mem_intGL_iff_det_fin2 v k₂).mp hk₂).2
    have hd_int : ∀ i j : Fin 2, Valued.v (d_v i j) ≤ 1 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [d_v, New.v_uniformizer]
    have hd_det : Valued.v d_v.1.det = WithZero.exp (-1) := by
      simp [d_v, Matrix.det_diagonal, New.v_uniformizer]
    have hg_int : ∀ i j : Fin 2, Valued.v ((k₁ * d_v * k₂) i j) ≤ 1 :=
      fun i j ↦ v_matrix_mul_le (v_matrix_mul_le hk₁_int hd_int) hk₂_int i j
    have hg_det : Valued.v (k₁ * d_v * k₂).1.det = WithZero.exp (-1) := by
      simp [Units.val_mul, Matrix.det_mul, map_mul, hk₁_det, hk₂_det, hd_det]
    have hI : I_fn v 1 (k₁ * d_v * k₂) = 1 := by
      dsimp only [I_fn]
      split_ifs with h
      · rfl
      · exact absurd ⟨hg_int, hg_det⟩ h
    have hT : localSphericalHeckeT v (k₁ * d_v * k₂) = 1 := by
      dsimp only [localSphericalHeckeT]
      split_ifs with h
      · rfl
      · exact absurd hg h
    exact hT.trans hI.symm
  · have hT : localSphericalHeckeT v g = 0 := by
      dsimp only [localSphericalHeckeT]
      split_ifs with h
      · exact absurd h hg
      · rfl
    have hnot : ¬ ((∀ i j : Fin 2, Valued.v (g i j) ≤ 1) ∧
        Valued.v g.1.det = WithZero.exp (-(1 : ℤ))) := by
      rintro ⟨hg_int, hg_det⟩
      rcases h_cov g hg_int (by simpa using hg_det) with ⟨k, hk, rfl⟩ | ⟨u, k, hk, rfl⟩
      · have hmem : rInf v * k ∈ DoubleCoset.doubleCoset d_v K_v K_v := by
          have h1 : localSphericalHeckeT v (rInf v) = 1 := rInf_mem_T v
          have h2 : rInf v ∈ DoubleCoset.doubleCoset d_v K_v K_v := by
            dsimp only [localSphericalHeckeT] at h1
            split_ifs at h1 with h'
            · exact h'
            · norm_num at h1
          obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp h2
          exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * k, K_v.mul_mem hk₂ hk, by rw [heq]; group⟩
        exact hg hmem
      · have hmem : rLift v u * k ∈ DoubleCoset.doubleCoset d_v K_v K_v := by
          have h1 : localSphericalHeckeT v (rLift v u) = 1 := rLift_mem_T v u
          have h2 : rLift v u ∈ DoubleCoset.doubleCoset d_v K_v K_v := by
            dsimp only [localSphericalHeckeT] at h1
            split_ifs at h1 with h'
            · exact h'
            · norm_num at h1
          obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp h2
          exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * k, K_v.mul_mem hk₂ hk, by rw [heq]; group⟩
        exact hg hmem
    rw [hT]; dsimp only [I_fn]; split_ifs with h; exact absurd h hnot; rfl

lemma localConv_heckeT {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (φ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ : ∀ k ∈ New.localIntGL (Fin 2) v, ∀ g, φ (k * g) = φ g)
    (g : GL (Fin 2) (New.LocField v)) :
    let _ : Fintype (New.ResField v) := Fintype.ofFinite _
    localConv v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) φ g =
      φ ((rInf v)⁻¹ * g) + ∑ u : New.ResField v, φ ((rLift v u)⁻¹ * g) := by
  let _ : Fintype (New.ResField v) := Fintype.ofFinite _
  let K_v := New.localIntGL (Fin 2) v
  let reps : Option (New.ResField v) → GL (Fin 2) (New.LocField v)
    | none => rInf v
    | some u => rLift v u
  have h_right : ∀ x, ∀ k ∈ K_v, localSphericalHeckeT v (x * k) = localSphericalHeckeT v x := by
    intro x k hk
    rw [(heckeT_coset_cover_and_eq_I_fn v).1, (heckeT_coset_cover_and_eq_I_fn v).1]
    exact I_fn_mul_right v 1 hk x
  have h_inj : Function.Injective fun i : Option (New.ResField v) ↦
      (reps i : GL (Fin 2) (New.LocField v) ⧸ K_v) := by
    intro i j hij
    have hmem : (reps i)⁻¹ * reps j ∈ K_v := QuotientGroup.eq.mp hij
    have h_int := ((mem_intGL_iff_det_fin2 v _).mp hmem).1
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some u =>
        exfalso
        have h11 : Valued.v (((rInf v)⁻¹ * rLift v u) 1 1) ≤ 1 := h_int 1 1
        have h_eq : ((rInf v)⁻¹ * rLift v u) 1 1 = (New.uniformizer v : New.LocField v)⁻¹ := by
          obtain ⟨-, -, -, h11'⟩ := rInf_inv_mul_entries v (rLift v u)
          rw [h11']
          change _ * (!![(New.uniformizer v : New.LocField v), _; 0, 1] 1 1) = _
          simp
        rw [h_eq, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg,
          ← WithZero.exp_zero, WithZero.exp_le_exp] at h11
        omega
    | some u₁ =>
      cases j with
      | none =>
        exfalso
        have hmem' : (rInf v)⁻¹ * rLift v u₁ ∈ K_v := K_v.inv_mem hmem |> fun hk ↦ by simpa using hk
        have h11 : Valued.v (((rInf v)⁻¹ * rLift v u₁) 1 1) ≤ 1 :=
          ((mem_intGL_iff_det_fin2 v _).mp hmem').1 1 1
        have h_eq : ((rInf v)⁻¹ * rLift v u₁) 1 1 = (New.uniformizer v : New.LocField v)⁻¹ := by
          obtain ⟨-, -, -, h11'⟩ := rInf_inv_mul_entries v (rLift v u₁)
          rw [h11']
          change _ * (!![(New.uniformizer v : New.LocField v), _; 0, 1] 1 1) = _
          simp
        rw [h_eq, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg,
          ← WithZero.exp_zero, WithZero.exp_le_exp] at h11
        omega
      | some u₂ =>
        congr 1
        have h01 : Valued.v (((rLift v u₁)⁻¹ * rLift v u₂) 0 1) ≤ 1 := h_int 0 1
        obtain ⟨-, h01', -, -⟩ := rLift_inv_mul_entries v u₁ (rLift v u₂)
        let u1_int : New.LocInt v := (IsLocalRing.residue_surjective u₁).choose
        let u2_int : New.LocInt v := (IsLocalRing.residue_surjective u₂).choose
        have h01_eq : ((rLift v u₁)⁻¹ * rLift v u₂) 0 1 =
            (New.uniformizer v : New.LocField v)⁻¹ * ((u2_int : New.LocField v) - u1_int) := by
          rw [h01']
          change (New.uniformizer v : New.LocField v)⁻¹ *
            (!![(New.uniformizer v : New.LocField v), (u2_int : New.LocField v); 0, 1] 0 1 -
             (u1_int : New.LocField v) *
             !![(New.uniformizer v : New.LocField v), (u2_int : New.LocField v); 0, 1] 1 1) = _
          simp
        rw [h01_eq, v_exp_inv_mul_le_one_iff] at h01
        have h_lt : Valued.v ((u2_int : New.LocField v) - (u1_int : New.LocField v)) < 1 :=
          v_lt_one_iff_le_exp_neg_one.mpr h01
        have hres : New.residueOrZero ((u2_int : New.LocField v) - (u1_int : New.LocField v)) = 0 :=
          (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le u2_int.2 u1_int.2)).mpr h_lt
        rw [residueOrZero_sub_of_le u2_int.2 u1_int.2, New.residueOrZero_coe,
          New.residueOrZero_coe] at hres
        have hu1 : IsLocalRing.residue (New.LocInt v) u1_int = u₁ :=
          (IsLocalRing.residue_surjective u₁).choose_spec
        have hu2 : IsLocalRing.residue (New.LocInt v) u2_int = u₂ :=
          (IsLocalRing.residue_surjective u₂).choose_spec
        rw [hu1, hu2, sub_eq_zero] at hres
        exact hres.symm
  have h_cov : ∀ g : GL (Fin 2) (New.LocField v), localSphericalHeckeT v g ≠ 0 →
      ∃ i : Option (New.ResField v), (reps i : GL (Fin 2) (New.LocField v) ⧸ K_v) = g := by
    intro g hg
    rw [(heckeT_coset_cover_and_eq_I_fn v).1, I_fn] at hg
    have h_cond : (∀ i j : Fin 2, Valued.v (g i j) ≤ 1) ∧
        Valued.v g.1.det = WithZero.exp (-(1 : ℤ)) := by
      split_ifs at hg with h'
      · exact h'
      · exact absurd rfl hg
    rcases (heckeT_coset_cover_and_eq_I_fn v).2 g (by simpa using h_cond) with
      ⟨k, hk, hgk⟩ | ⟨u, k, hk, hgk⟩
    · refine ⟨none, QuotientGroup.eq.mpr ?_⟩
      have heq : (rInf v)⁻¹ * g = k := by rw [hgk]; group
      rw [heq]; exact hk
    · refine ⟨some u, QuotientGroup.eq.mpr ?_⟩
      have heq : (rLift v u)⁻¹ * g = k := by rw [hgk]; group
      rw [heq]; exact hk
  rw [localConv_eq_sum_coset v (localSphericalHeckeT v) φ h_right hφ reps h_inj h_cov g]
  rw [Fintype.sum_option]
  simp only [reps, rInf_mem_T, rLift_mem_T, one_mul]

end HeckeAlgebraReduction

end Lib.HilbertGalois.QBCI
