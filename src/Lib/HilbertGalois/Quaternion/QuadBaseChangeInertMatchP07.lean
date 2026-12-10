module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP06
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section HeckeAlgebraReduction

lemma heckeT_mul_I_fn {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m : ℕ) (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) (I_fn v m) g =
      I_fn v (m + 1) g +
        if m = 0 then 0 else (v.q : ℂ) * localConv v (New.localIntGL (Fin 2) v) (S_fn v) (I_fn v (m - 1)) g := by
  classical
  let _ : Fintype (New.ResField v) := Fintype.ofFinite _
  let K_v := New.localIntGL (Fin 2) v
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  rw [localConv_heckeT v (I_fn v m) (fun k hk x ↦ I_fn_mul_left v m hk x) g]
  have hS : ∀ k, localConv v K_v (S_fn v) (I_fn v k) g = I_fn v k (s_v⁻¹ * g) := fun k ↦
    localConv_S_fn v (I_fn v k) (fun u hu x ↦ I_fn_mul_left v k hu x) g
  by_cases hg : (∀ i j : Fin 2, Valued.v (g i j) ≤ 1) ∧
      Valued.v g.1.det = WithZero.exp (-((m + 1 : ℕ) : ℤ))
  · rcases hg with ⟨hg_int, hg_det⟩
    have hI_succ : I_fn v (m + 1) g = 1 := by
      dsimp only [I_fn]; split_ifs with h; rfl; exact absurd ⟨hg_int, hg_det⟩ h
    have h_det_inf : Valued.v ((rInf v)⁻¹ * g).1.det = WithZero.exp (-(m : ℤ)) := by
      have hr_det : (rInf v).1.det = (New.uniformizer v : New.LocField v) := by
        simp [rInf_entries, Matrix.det_diagonal]
      rw [Units.val_mul, Matrix.det_mul, map_mul, det_val_inv_GL, map_inv₀, hr_det,
        New.v_uniformizer, hg_det, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add]
      congr 1; omega
    have h_det_lift (u : New.ResField v) :
        Valued.v ((rLift v u)⁻¹ * g).1.det = WithZero.exp (-(m : ℤ)) := by
      have hr_det : (rLift v u).1.det = (New.uniformizer v : New.LocField v) := by
        simp [rLift, Matrix.det_fin_two]
      rw [Units.val_mul, Matrix.det_mul, map_mul, det_val_inv_GL, map_inv₀, hr_det,
        New.v_uniformizer, hg_det, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add]
      congr 1; omega
    have h_inf_iff : (∀ i j : Fin 2, Valued.v (((rInf v)⁻¹ * g) i j) ≤ 1) ↔
        New.residueOrZero (g 1 0) = 0 ∧ New.residueOrZero (g 1 1) = 0 := by
      obtain ⟨h00, h01, h10, h11⟩ := rInf_inv_mul_entries v g
      constructor
      · intro h
        exact ⟨(New.residueOrZero_eq_zero_iff_lt (hg_int 1 0)).mpr <|
            v_lt_one_iff_le_exp_neg_one.mpr <| (v_exp_inv_mul_le_one_iff v _).mp (h10 ▸ h 1 0),
          (New.residueOrZero_eq_zero_iff_lt (hg_int 1 1)).mpr <|
            v_lt_one_iff_le_exp_neg_one.mpr <| (v_exp_inv_mul_le_one_iff v _).mp (h11 ▸ h 1 1)⟩
      · rintro ⟨hc, hd⟩ i j
        fin_cases i <;> fin_cases j
        · exact (by rw [h00]; exact hg_int 0 0 : Valued.v (((rInf v)⁻¹ * g) 0 0) ≤ 1)
        · exact (by rw [h01]; exact hg_int 0 1 : Valued.v (((rInf v)⁻¹ * g) 0 1) ≤ 1)
        · exact (by rw [h10]; exact (v_exp_inv_mul_le_one_iff v _).mpr <| v_lt_one_iff_le_exp_neg_one.mp <|
            (New.residueOrZero_eq_zero_iff_lt (hg_int 1 0)).mp hc :
            Valued.v (((rInf v)⁻¹ * g) 1 0) ≤ 1)
        · exact (by rw [h11]; exact (v_exp_inv_mul_le_one_iff v _).mpr <| v_lt_one_iff_le_exp_neg_one.mp <|
            (New.residueOrZero_eq_zero_iff_lt (hg_int 1 1)).mp hd :
            Valued.v (((rInf v)⁻¹ * g) 1 1) ≤ 1)
    have h_lift_iff (u : New.ResField v) :
        (∀ i j : Fin 2, Valued.v (((rLift v u)⁻¹ * g) i j) ≤ 1) ↔
          New.residueOrZero (g 0 0) = u * New.residueOrZero (g 1 0) ∧
          New.residueOrZero (g 0 1) = u * New.residueOrZero (g 1 1) := by
      obtain ⟨h00, h01, h10, h11⟩ := rLift_inv_mul_entries v u g
      let u_int : New.LocInt v := (IsLocalRing.residue_surjective u).choose
      have hu_res : New.residueOrZero (u_int : New.LocField v) = u := by
        rw [New.residueOrZero_coe]
        exact (IsLocalRing.residue_surjective u).choose_spec
      have hsub0 : New.residueOrZero (g 0 0 - (u_int : New.LocField v) * g 1 0) =
          New.residueOrZero (g 0 0) - u * New.residueOrZero (g 1 0) := by
        rw [residueOrZero_sub_of_le (hg_int 0 0) (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 0)),
          residueOrZero_mul_of_le u_int.2 (hg_int 1 0), hu_res]
      have hsub1 : New.residueOrZero (g 0 1 - (u_int : New.LocField v) * g 1 1) =
          New.residueOrZero (g 0 1) - u * New.residueOrZero (g 1 1) := by
        rw [residueOrZero_sub_of_le (hg_int 0 1) (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 1)),
          residueOrZero_mul_of_le u_int.2 (hg_int 1 1), hu_res]
      constructor
      · intro h
        have h0 : New.residueOrZero (g 0 0 - (u_int : New.LocField v) * g 1 0) = 0 :=
          (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le (hg_int 0 0)
            (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 0)))).mpr <|
            v_lt_one_iff_le_exp_neg_one.mpr <| (v_exp_inv_mul_le_one_iff v _).mp (h00 ▸ h 0 0)
        have h1 : New.residueOrZero (g 0 1 - (u_int : New.LocField v) * g 1 1) = 0 :=
          (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le (hg_int 0 1)
            (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 1)))).mpr <|
            v_lt_one_iff_le_exp_neg_one.mpr <| (v_exp_inv_mul_le_one_iff v _).mp (h01 ▸ h 0 1)
        exact ⟨sub_eq_zero.mp (hsub0 ▸ h0), sub_eq_zero.mp (hsub1 ▸ h1)⟩
      · rintro ⟨e0, e1⟩ i j
        have hh00 : Valued.v (((rLift v u)⁻¹ * g) 0 0) ≤ 1 := by
          rw [h00]
          exact (v_exp_inv_mul_le_one_iff v _).mpr <| v_lt_one_iff_le_exp_neg_one.mp <|
            (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le (hg_int 0 0)
              (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 0)))).mp
              (by rw [hsub0, e0, sub_self])
        have hh01 : Valued.v (((rLift v u)⁻¹ * g) 0 1) ≤ 1 := by
          rw [h01]
          exact (v_exp_inv_mul_le_one_iff v _).mpr <| v_lt_one_iff_le_exp_neg_one.mp <|
            (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le (hg_int 0 1)
              (by rw [map_mul]; exact mul_le_one' u_int.2 (hg_int 1 1)))).mp
              (by rw [hsub1, e1, sub_self])
        have hh10 : Valued.v (((rLift v u)⁻¹ * g) 1 0) ≤ 1 := by rw [h10]; exact hg_int 1 0
        have hh11 : Valued.v (((rLift v u)⁻¹ * g) 1 1) ≤ 1 := by rw [h11]; exact hg_int 1 1
        fin_cases i <;> fin_cases j
        · exact hh00
        · exact hh01
        · exact hh10
        · exact hh11
    have hdet_res : New.residueOrZero (g 0 0) * New.residueOrZero (g 1 1) =
        New.residueOrZero (g 0 1) * New.residueOrZero (g 1 0) := by
      apply sub_eq_zero.mp
      rw [← residueOrZero_mul_of_le (hg_int 0 0) (hg_int 1 1),
        ← residueOrZero_mul_of_le (hg_int 0 1) (hg_int 1 0),
        ← residueOrZero_sub_of_le
          (by rw [map_mul]; exact mul_le_one' (hg_int 0 0) (hg_int 1 1))
          (by rw [map_mul]; exact mul_le_one' (hg_int 0 1) (hg_int 1 0))]
      have h_det_eq : g 0 0 * g 1 1 - g 0 1 * g 1 0 = g.1.det := by simp [Matrix.det_fin_two]
      rw [h_det_eq, New.residueOrZero_eq_zero_iff_lt
        (by rw [hg_det]; exact WithZero.exp_le_exp.mpr (by omega))]
      rw [hg_det, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    by_cases h_all_zero : ∀ i j : Fin 2, New.residueOrZero (g i j) = 0
    · have h_all_exp : ∀ i j : Fin 2, Valued.v (g i j) ≤ WithZero.exp (-1) := fun i j ↦
        v_lt_one_iff_le_exp_neg_one.mp ((New.residueOrZero_eq_zero_iff_lt (hg_int i j)).mp (h_all_zero i j))
      have hm_ne : m ≠ 0 := by
        rintro rfl
        have hdet_le : Valued.v g.1.det ≤ WithZero.exp (-2) := by
          have h_det_eq : g.1.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by simp [Matrix.det_fin_two]
          rw [h_det_eq]
          have h1 : Valued.v (g 0 0 * g 1 1) ≤ WithZero.exp (-2) := by
            rw [map_mul, show (-2 : ℤ) = (-1) + (-1) from rfl, WithZero.exp_add]
            exact mul_le_mul' (h_all_exp 0 0) (h_all_exp 1 1)
          have h2 : Valued.v (g 0 1 * g 1 0) ≤ WithZero.exp (-2) := by
            rw [map_mul, show (-2 : ℤ) = (-1) + (-1) from rfl, WithZero.exp_add]
            exact mul_le_mul' (h_all_exp 0 1) (h_all_exp 1 0)
          exact Valued.v.map_sub_le h1 h2
        rw [hg_det, WithZero.exp_le_exp] at hdet_le
        omega
      have h_inf_one : I_fn v m ((rInf v)⁻¹ * g) = 1 := by
        dsimp only [I_fn]; split_ifs with hc; rfl
        exact absurd ⟨h_inf_iff.mpr ⟨h_all_zero 1 0, h_all_zero 1 1⟩, h_det_inf⟩ hc
      have h_lift_one (u : New.ResField v) : I_fn v m ((rLift v u)⁻¹ * g) = 1 := by
        dsimp only [I_fn]; split_ifs with hc; rfl
        exact absurd ⟨(h_lift_iff u).mpr ⟨by simp [h_all_zero], by simp [h_all_zero]⟩, h_det_lift u⟩ hc
      have hs_inv : s_v⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)⁻¹ :=
        (map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) _).symm
      have h_S_one : I_fn v (m - 1) (s_v⁻¹ * g) = 1 := by
        simp only [I_fn]
        split_ifs with hs
        · rfl
        · exfalso; apply hs; refine ⟨fun i j ↦ ?_, ?_⟩
          · rw [hs_inv, scalar_GL2_mul_apply, Units.val_inv_eq_inv_val]
            exact (v_exp_inv_mul_le_one_iff v _).mpr (h_all_exp i j)
          · have hs_det : (s_v⁻¹).1.det = ((New.uniformizer v : New.LocField v)⁻¹) ^ 2 := by
              rw [hs_inv, scalar_GL2_det, Units.val_inv_eq_inv_val, inv_pow]
            rw [Units.val_mul, Matrix.det_mul, map_mul, hs_det, map_pow, map_inv₀,
              New.v_uniformizer, hg_det, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul,
              nsmul_eq_mul, ← WithZero.exp_add]
            congr 1; omega
      rw [h_inf_one, hI_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm hm_ne, hS (m - 1), h_S_one, mul_one]
      simp [h_lift_one, ← Nat.card_eq_fintype_card, New.card_ResField]
    · have hs_inv : s_v⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)⁻¹ :=
        (map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) _).symm
      have hS_zero : ∀ k, I_fn v k (s_v⁻¹ * g) = 0 := fun k ↦ by
        simp only [I_fn]
        split_ifs with hs
        · exfalso; apply h_all_zero
          intro i j
          have hij := hs.1 i j
          rw [hs_inv, scalar_GL2_mul_apply, Units.val_inv_eq_inv_val, v_exp_inv_mul_le_one_iff] at hij
          exact (New.residueOrZero_eq_zero_iff_lt (hg_int i j)).mpr (v_lt_one_iff_le_exp_neg_one.mpr hij)
        · rfl
      have h_rhs : I_fn v (m + 1) g +
          (if m = 0 then 0 else (v.q : ℂ) * localConv v K_v (S_fn v) (I_fn v (m - 1)) g) = 1 := by
        rw [hI_succ]
        split_ifs <;> simp [hS, hS_zero]
      rw [h_rhs]
      by_cases hbot : New.residueOrZero (g 1 0) = 0 ∧ New.residueOrZero (g 1 1) = 0
      · have h_inf_one : I_fn v m ((rInf v)⁻¹ * g) = 1 := by
          dsimp only [I_fn]; split_ifs with hc; rfl
          exact absurd ⟨h_inf_iff.mpr hbot, h_det_inf⟩ hc
        have h_lift_zero (u : New.ResField v) : I_fn v m ((rLift v u)⁻¹ * g) = 0 := by
          simp only [I_fn]
          split_ifs with hu_c
          · exfalso
            have hu := (h_lift_iff u).mp hu_c.1
            rw [hbot.1, mul_zero] at hu
            rw [hbot.2, mul_zero] at hu
            apply h_all_zero
            intro i j; fin_cases i <;> fin_cases j <;> simp [hu.1, hu.2, hbot.1, hbot.2]
          · rfl
        simp [h_inf_one, h_lift_zero]
      · have h_inf_zero : I_fn v m ((rInf v)⁻¹ * g) = 0 := by
          simp only [I_fn]
          split_ifs with hc
          · exact absurd (h_inf_iff.mp hc.1) hbot
          · rfl
        let u₀ : New.ResField v :=
          if New.residueOrZero (g 1 0) ≠ 0
          then New.residueOrZero (g 0 0) / New.residueOrZero (g 1 0)
          else New.residueOrZero (g 0 1) / New.residueOrZero (g 1 1)
        have hu₀_eq (u : New.ResField v) :
            (New.residueOrZero (g 0 0) = u * New.residueOrZero (g 1 0) ∧
             New.residueOrZero (g 0 1) = u * New.residueOrZero (g 1 1)) ↔ u = u₀ := by
          dsimp only [u₀]
          split_ifs with hc
          · constructor
            · rintro ⟨h1, -⟩
              exact (eq_div_iff hc).mpr h1.symm
            · rintro rfl
              refine ⟨(div_mul_cancel₀ _ hc).symm, ?_⟩
              rw [div_mul_eq_mul_div, hdet_res, mul_div_cancel_right₀ _ hc]
          · have hd : New.residueOrZero (g 1 1) ≠ 0 := fun hd0 ↦ hbot ⟨not_not.mp hc, hd0⟩
            have hc0 : New.residueOrZero (g 1 0) = 0 := not_not.mp hc
            have ha0 : New.residueOrZero (g 0 0) = 0 := by
              rw [hc0, mul_zero] at hdet_res
              exact (mul_eq_zero.mp hdet_res).resolve_right hd
            constructor
            · rintro ⟨-, h2⟩
              exact (eq_div_iff hd).mpr h2.symm
            · rintro rfl
              exact ⟨by rw [ha0, hc0, mul_zero], (div_mul_cancel₀ _ hd).symm⟩
        have h_lift_eq (u : New.ResField v) :
            I_fn v m ((rLift v u)⁻¹ * g) = if u = u₀ then 1 else 0 := by
          simp only [I_fn, h_det_lift u, and_true, h_lift_iff u, hu₀_eq u]
        simp [h_inf_zero, h_lift_eq]
  · have hI_succ : I_fn v (m + 1) g = 0 := by
      dsimp only [I_fn]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hg
    have h_inf_zero : I_fn v m ((rInf v)⁻¹ * g) = 0 := by
      dsimp only [I_fn]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨h_int, h_det⟩
      exfalso; apply hg
      refine ⟨fun i j ↦ ?_, ?_⟩
      · have h_eq : g = rInf v * ((rInf v)⁻¹ * g) := by group
        rw [h_eq]
        refine v_matrix_mul_le (fun a b ↦ ?_) h_int i j
        fin_cases a <;> fin_cases b <;> simp [rInf_entries, New.v_uniformizer]
      · have hr_det : (rInf v).1.det = (New.uniformizer v : New.LocField v) := by
          simp [rInf_entries, Matrix.det_diagonal]
        have h_eq : g = rInf v * ((rInf v)⁻¹ * g) := by group
        rw [h_eq, Units.val_mul, Matrix.det_mul, map_mul, hr_det, New.v_uniformizer, h_det,
          ← WithZero.exp_add]
        congr 1; omega
    have h_lift_zero (u : New.ResField v) : I_fn v m ((rLift v u)⁻¹ * g) = 0 := by
      dsimp only [I_fn]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨h_int, h_det⟩
      exfalso; apply hg
      refine ⟨fun i j ↦ ?_, ?_⟩
      · have h_eq : g = rLift v u * ((rLift v u)⁻¹ * g) := by group
        rw [h_eq]
        refine v_matrix_mul_le (fun a b ↦ ?_) h_int i j
        fin_cases a <;> fin_cases b <;> simp [rLift, New.v_uniformizer]
        exact (IsLocalRing.residue_surjective u).choose.2
      · have hr_det : (rLift v u).1.det = (New.uniformizer v : New.LocField v) := by
          simp [rLift, Matrix.det_fin_two]
        have h_eq : g = rLift v u * ((rLift v u)⁻¹ * g) := by group
        rw [h_eq, Units.val_mul, Matrix.det_mul, map_mul, hr_det, New.v_uniformizer, h_det,
          ← WithZero.exp_add]
        congr 1; omega
    have hS_zero : m ≠ 0 → I_fn v (m - 1) (s_v⁻¹ * g) = 0 := by
      intro hm
      dsimp only [I_fn]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨h_int, h_det⟩
      exfalso; apply hg
      refine ⟨fun i j ↦ ?_, ?_⟩
      · have h_eq : g = s_v * (s_v⁻¹ * g) := by group
        rw [h_eq, scalar_GL2_mul_apply]
        rw [map_mul, New.v_uniformizer]
        exact mul_le_one' (WithZero.exp_le_exp.mpr (by omega)) (h_int i j)
      · have hs_det : (s_v : GL (Fin 2) (New.LocField v)).1.det =
            (New.uniformizer v : New.LocField v) ^ 2 := scalar_GL2_det _
        have h_eq : g = s_v * (s_v⁻¹ * g) := by group
        rw [h_eq, Units.val_mul, Matrix.det_mul, map_mul, hs_det, map_pow, New.v_uniformizer,
          h_det, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
        congr 1; omega
    rw [h_inf_zero, hI_succ, zero_add, Finset.sum_eq_zero (fun u _ ↦ h_lift_zero u), zero_add]
    split_ifs with hm
    · rfl
    · rw [hS (m - 1), hS_zero hm, mul_zero]

lemma localConv_I_fn_finite_cosets {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (m : ℕ) :
    {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | I_fn v m r.out ≠ 0}.Finite := by
  classical
  let K_v := New.localIntGL (Fin 2) v
  let _ : Fintype (New.ResField v) := Fintype.ofFinite _
  induction m with
  | zero =>
    refine Set.Finite.subset
      (Set.finite_singleton ((1 : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v)) ?_
    rintro r hr
    rw [Set.mem_ofPred_eq, I_fn_zero_eq] at hr
    have hmem : r.out ∈ K_v := by
      split_ifs at hr with h'; exact h'; exact absurd rfl hr
    exact Set.mem_singleton_iff.mpr ((Quotient.out_eq r).symm.trans
      (QuotientGroup.eq.mpr (by simpa using K_v.inv_mem hmem)).symm)
  | succ m ih =>
    let reps : Finset (GL (Fin 2) (New.LocField v)) :=
      insert (rInf v) (Finset.image (rLift v) Finset.univ)
    refine Set.Finite.subset
      (reps.finite_toSet.biUnion fun a _ ↦
        ih.image fun q : GL (Fin 2) (New.LocField v) ⧸ K_v ↦
          ((a * q.out : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v)) ?_
    intro r hr
    rw [Set.mem_ofPred_eq, I_fn] at hr
    have h_cond : (∀ i j : Fin 2, Valued.v (r.out i j) ≤ 1) ∧
        Valued.v r.out.1.det = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
      split_ifs at hr with h'; exact h'; exact absurd rfl hr
    have hT := heckeT_mul_I_fn v m r.out
    rw [show I_fn v (m + 1) r.out = 1 from ite_eq_left_iff.mpr fun h ↦ absurd h_cond h] at hT
    have h_ex : ∃ a ∈ reps, I_fn v m (a⁻¹ * r.out) ≠ 0 := by
      rw [localConv_heckeT v (I_fn v m) (fun k hk x ↦ I_fn_mul_left v m hk x)] at hT
      by_contra h_none
      push Not at h_none
      have h_inf0 : I_fn v m ((rInf v)⁻¹ * r.out) = 0 := h_none (rInf v) (Finset.mem_insert_self _ _)
      have h_lift0 (u : New.ResField v) : I_fn v m ((rLift v u)⁻¹ * r.out) = 0 :=
        h_none (rLift v u) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rw [h_inf0, Finset.sum_eq_zero (fun u _ ↦ h_lift0 u), add_zero] at hT
      have h_re := congrArg Complex.re hT
      have h_nonneg : ∀ x, 0 ≤ (I_fn v (m - 1) x).re := fun x ↦ by
        simp only [I_fn]; split_ifs <;> norm_num
      have h_pos : (0 : ℝ) < (1 + (if m = 0 then (0 : ℂ) else (v.q : ℂ) *
          localConv v K_v (S_fn v) (I_fn v (m - 1)) r.out)).re := by
        split_ifs
        · norm_num
        · rw [localConv_S_fn v (I_fn v (m - 1)) (fun k hk x ↦ I_fn_mul_left v (m - 1) hk x)]
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
            Complex.natCast_im, zero_mul, sub_zero]
          have hq0 : (0 : ℝ) ≤ (v.q : ℝ) := Nat.cast_nonneg _
          linarith [mul_nonneg hq0 (h_nonneg ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ * r.out))]
      rw [← h_re] at h_pos
      simp at h_pos
    obtain ⟨a, ha, ha_ne⟩ := h_ex
    refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    let q : GL (Fin 2) (New.LocField v) ⧸ K_v := (a⁻¹ * r.out : GL (Fin 2) (New.LocField v))
    refine ⟨q, ?_, ?_⟩
    · have hk : (a⁻¹ * r.out)⁻¹ * q.out ∈ K_v := QuotientGroup.eq.mp (Quotient.out_eq q).symm
      have hq_eq : q.out = (a⁻¹ * r.out) * ((a⁻¹ * r.out)⁻¹ * q.out) := by group
      rw [Set.mem_ofPred_eq, hq_eq, I_fn_mul_right v m hk]
      exact ha_ne
    · have hk : (a⁻¹ * r.out)⁻¹ * q.out ∈ K_v := QuotientGroup.eq.mp (Quotient.out_eq q).symm
      have hmem : (a * q.out)⁻¹ * r.out ∈ K_v := by
        have heq : (a * q.out)⁻¹ * r.out = ((a⁻¹ * r.out)⁻¹ * q.out)⁻¹ := by group
        rw [heq]; exact K_v.inv_mem hk
      exact (QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq r)

lemma localConv_shift_apply {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (u : (New.LocField v)ˣ) (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) φ₁
        (fun x ↦ φ₂ (Matrix.GeneralLinearGroup.scalar (Fin 2) u * x)) g =
      localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂
        (Matrix.GeneralLinearGroup.scalar (Fin 2) u * g) := by
  refine tsum_congr fun r ↦ ?_
  congr 1
  apply congrArg φ₂
  calc Matrix.GeneralLinearGroup.scalar (Fin 2) u * (r.out⁻¹ * g)
      = (Matrix.GeneralLinearGroup.scalar (Fin 2) u * r.out⁻¹) * g := by group
    _ = (r.out⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) u) * g := by
          rw [scalar_GL2_mul_comm u r.out⁻¹]
    _ = r.out⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) u * g) := by group

end HeckeAlgebraReduction

end Lib.HilbertGalois.QBCI
