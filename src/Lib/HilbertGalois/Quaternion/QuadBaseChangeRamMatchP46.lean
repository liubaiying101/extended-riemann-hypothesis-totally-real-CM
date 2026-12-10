module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_maxCompactSubgroup_eq {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (hd8 : d % 8 = 1) (hd : 0 < d)
    {t Δ : New.LocField (w.below F)} (hΔ_ns : ¬ IsSquare Δ)
    {d_Δ : ℕ} (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F)))
    (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀) :
    let v := w.below F
    let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
    let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map ι
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ := Subgroup.centralizer {δ₀}
    let Z_γ := twistedCentralizer w hwσ γ₀
    let T_r := glDiagUnit v ((New.uniformizer v) ^ (d_Δ / 2)) 1
    let M₀ := Z_δ ⊓ K_v.map (MulAut.conj T_r).toMonoidHom
    (∀ z : GL (Fin 2) (New.LocField v), z ∈ M₀ ↔ z ∈ Z_δ ∧ Valued.v (z.det : New.LocField v) = 1) ∧
    maxCompactSubgroup Z_δ = M₀ ∧
    maxCompactSubgroup Z_γ = M₀.map ι_loc ∧
    (∀ z₁ z₂ : GL (Fin 2) (New.LocField v), z₁ ∈ Z_δ → z₂ ∈ Z_δ → z₁ * z₂ = z₂ * z₁) := by
  intro v ι ι_loc K_v Z_δ Z_γ T_r M₀
  let K_w := New.localIntGL (Fin 2) w
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hreg₀ : δ₀.1.trace ^ 2 ≠ 4 * δ₀.1.det := by
    rw [hδ₀, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    intro h0
    have h4Δ : 4 * Δ = 0 := by linear_combination h0
    have h4 : (4 : New.LocField v) ≠ 0 := by norm_num
    exact hΔ_ne ((mul_eq_zero.mp h4Δ).resolve_left h4)
  have hZ_comm : ∀ z₁ z₂ : GL (Fin 2) (New.LocField v), z₁ ∈ Z_δ → z₂ ∈ Z_δ → z₁ * z₂ = z₂ * z₁ := by
    intro z₁ z₂ hz₁ hz₂
    have hc₁ : z₁.1 * δ₀.1 = δ₀.1 * z₁.1 := congrArg Units.val (hz₁ δ₀ rfl).symm
    have hc₂ : z₂.1 * δ₀.1 = δ₀.1 * z₂.1 := congrArg Units.val (hz₂ δ₀ rfl).symm
    exact Units.ext (mat_comm_comm hreg₀ hc₁ hc₂)
  have hT_conj (z : GL (Fin 2) (New.LocField v)) (hz : z ∈ Z_δ) :
      (T_r⁻¹ * z * T_r).1 =
        !![z.1 0 0, ((New.uniformizer v : New.LocField v) ^ (-((d_Δ / 2 : ℕ) : ℤ))) * (Δ * z.1 1 0);
           ((New.uniformizer v : New.LocField v) ^ (((d_Δ / 2 : ℕ) : ℤ))) * z.1 1 0, z.1 0 0] := by
    obtain ⟨h11, h01⟩ := (elliptic_centralizer_mem_iff hδ₀ z).mp hz
    let ϖ : (New.LocField v)ˣ := New.uniformizer v
    let r : ℕ := d_Δ / 2
    have hT_val : T_r.1 = !![(ϖ : New.LocField v) ^ r, 0; 0, 1] := by
      simp [T_r, glDiagUnit, ϖ, r]
    have hT_inv : (T_r⁻¹).1 = !![(ϖ : New.LocField v) ^ (-(r : ℤ)), 0; 0, 1] := by
      have hmul : T_r.1 * !![(ϖ : New.LocField v) ^ (-(r : ℤ)), 0; 0, 1] = 1 := by
        rw [hT_val, ← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨(by
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Matrix.one_apply_eq]
            rw [mul_zero, add_zero, ← zpow_natCast, ← zpow_add₀ ϖ.ne_zero]; simp),
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])⟩,
          ⟨(by simp [Matrix.mul_apply, Fin.sum_univ_two]),
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])⟩⟩
      calc (T_r⁻¹).1 = (T_r⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = (T_r⁻¹).1 * (T_r.1 * !![(ϖ : New.LocField v) ^ (-(r : ℤ)), 0; 0, 1]) := by rw [hmul]
        _ = (T_r⁻¹ * T_r).1 * !![(ϖ : New.LocField v) ^ (-(r : ℤ)), 0; 0, 1] := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = !![(ϖ : New.LocField v) ^ (-(r : ℤ)), 0; 0, 1] := by
            rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [Units.val_mul, Units.val_mul, hT_inv, hT_val]
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨(by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        rw [mul_zero, add_zero, zero_mul, add_zero, mul_comm _ (z.1 0 0), mul_assoc,
          ← zpow_natCast, ← zpow_add₀ ϖ.ne_zero]; simp),
      (by
        dsimp only [r, ϖ]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, h01, zpow_natCast]; ring)⟩,
      ⟨(by
        dsimp only [r, ϖ]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zpow_natCast]; ring),
      (by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, h11]; ring)⟩⟩
  have hM₀_iff (z : GL (Fin 2) (New.LocField v)) :
      z ∈ M₀ ↔ z ∈ Z_δ ∧ Valued.v (z.det : New.LocField v) = 1 := by
    constructor
    · rintro ⟨hzZ, k, hkK, hzk⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hzk
      refine ⟨hzZ, ?_⟩
      have hdet : (z.det : New.LocField v) = (k.det : New.LocField v) := by
        rw [← hzk]; exact conj_det_eq T_r k
      rw [hdet]
      exact ((mem_localIntGL_iff_det v k).mp hkK).2
    · rintro ⟨hzZ, hdet⟩
      refine ⟨hzZ, T_r⁻¹ * z * T_r, ?_, by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
      have hdet_conj : Valued.v ((T_r⁻¹ * z * T_r).det : New.LocField v) = 1 := by
        rw [det_conj_eq T_r z]; exact hdet
      refine (mem_localIntGL_iff_det v _).mpr ⟨fun i j ↦ ?_, hdet_conj⟩
      obtain ⟨h11, h01⟩ := (elliptic_centralizer_mem_iff hδ₀ z).mp hzZ
      have hdet_eq : Valued.v (z.det : New.LocField v) =
          max (Valued.v (z.1 0 0) ^ 2) (Valued.v Δ * Valued.v (z.1 1 0) ^ 2) := by
        change Valued.v z.1.det = _
        rw [Matrix.det_fin_two, h11, h01, show z.1 0 0 * z.1 0 0 - Δ * z.1 1 0 * z.1 1 0 =
          z.1 0 0 ^ 2 - Δ * z.1 1 0 ^ 2 by ring]
        exact elliptic_det_val_eq_max v h2v hΔ_ne hΔ_ns (z.1 0 0) (z.1 1 0)
      rw [hdet] at hdet_eq
      have h00_le : Valued.v (z.1 0 0) ≤ 1 := by
        have hsq : Valued.v (z.1 0 0) ^ 2 ≤ 1 := hdet_eq ▸ le_max_left _ _
        simpa using val_sq_le_exp (u := v) (N := 0) (by simpa [map_pow] using hsq)
      have h10_sq : Valued.v Δ * Valued.v (z.1 1 0) ^ 2 ≤ 1 := hdet_eq ▸ le_max_right _ _
      have h10_le : Valued.v (z.1 1 0) ≤ WithZero.exp ((d_Δ / 2 : ℕ) : ℤ) := by
        by_cases h10 : z.1 1 0 = 0
        · simp [h10, WithZero.exp_pos.le]
        · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr h10)
          rw [hΔ_v, ← hk, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_one,
            WithZero.coe_le_coe] at h10_sq
          have hlog := Multiplicative.toAdd_le.mpr h10_sq
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, toAdd_one] at hlog
          rw [← hk, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      rw [hT_conj z hzZ]
      revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      refine ⟨⟨h00_le, ?_⟩, ⟨?_, h00_le⟩⟩
      · change Valued.v ((New.uniformizer v : New.LocField v) ^ (-((d_Δ / 2 : ℕ) : ℤ)) * (Δ * z.1 1 0)) ≤ 1
        rw [map_mul, map_mul, map_zpow₀, New.v_uniformizer v, hΔ_v, ← WithZero.exp_zsmul,
          show (-((d_Δ / 2 : ℕ) : ℤ)) • (-1 : ℤ) = ((d_Δ / 2 : ℕ) : ℤ) by simp]
        calc WithZero.exp ((d_Δ / 2 : ℕ) : ℤ) * (WithZero.exp (-(d_Δ : ℤ)) * Valued.v (z.1 1 0))
            ≤ WithZero.exp ((d_Δ / 2 : ℕ) : ℤ) * (WithZero.exp (-(d_Δ : ℤ)) *
                WithZero.exp ((d_Δ / 2 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10_le zero_le) zero_le
          _ = WithZero.exp ((d_Δ / 2 : ℕ) + (-(d_Δ : ℤ) + (d_Δ / 2 : ℕ))) := by
              rw [← WithZero.exp_add, ← WithZero.exp_add]
          _ ≤ 1 := WithZero.exp_le_one_iff.mpr (by omega)
      · change Valued.v ((New.uniformizer v : New.LocField v) ^ (((d_Δ / 2 : ℕ) : ℤ)) * z.1 1 0) ≤ 1
        rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
          show (((d_Δ / 2 : ℕ) : ℤ)) • (-1 : ℤ) = -((d_Δ / 2 : ℕ) : ℤ) by simp]
        calc WithZero.exp (-(d_Δ / 2 : ℕ) : ℤ) * Valued.v (z.1 1 0)
            ≤ WithZero.exp (-(d_Δ / 2 : ℕ) : ℤ) * WithZero.exp ((d_Δ / 2 : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_left h10_le zero_le
          _ = 1 := by rw [← WithZero.exp_add]; simp
  have hpow_det_one {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
      (U : Subgroup (GL (Fin 2) (New.LocField u)))
      (hUc : IsCompact (U : Set (GL (Fin 2) (New.LocField u))))
      (g : GL (Fin 2) (New.LocField u)) (hgU : g ∈ U) :
      Valued.v (g.det : New.LocField u) = 1 := by
    obtain ⟨N, hN⟩ := compact_entry_bound u hUc
    have hdet_pow (a : GL (Fin 2) (New.LocField u)) (haU : a ∈ U) :
        Valued.v (a.det : New.LocField u) ≤ 1 := by
      by_contra! hgt
      have hge1 : WithZero.exp (1 : ℤ) ≤ Valued.v (a.det : New.LocField u) := by
        obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp
          (Valued.v.zero_iff.not.mpr a.det.ne_zero)
        rw [← hk, WithZero.exp, WithZero.coe_le_coe]
        rw [← hk, ← WithZero.coe_one, WithZero.coe_lt_coe] at hgt
        have hlog := Multiplicative.toAdd_lt.mpr hgt
        have hpos : 0 < Multiplicative.toAdd k := hlog
        exact Multiplicative.toAdd_le.mp (by simp; omega)
      have hpow_ge : WithZero.exp ((2 * N + 1 : ℕ) : ℤ) ≤
          Valued.v (((a ^ (2 * N + 1)).det : New.LocField u)) := by
        rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
        calc WithZero.exp ((2 * N + 1 : ℕ) : ℤ) = WithZero.exp (1 : ℤ) ^ (2 * N + 1) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_inj]
              exact Multiplicative.toAdd.injective (by simp)
          _ ≤ Valued.v (a.det : New.LocField u) ^ (2 * N + 1) := pow_le_pow_left' hge1 _
      have hpow_le : Valued.v (((a ^ (2 * N + 1)).det : New.LocField u)) ≤
          WithZero.exp ((2 * N : ℕ) : ℤ) := by
        have hmem := U.pow_mem haU (2 * N + 1)
        have hb := (hN _ hmem).1
        have hmul_le (i₁ j₁ i₂ j₂ : Fin 2) :
            Valued.v ((a ^ (2 * N + 1)).1 i₁ j₁ * (a ^ (2 * N + 1)).1 i₂ j₂) ≤
              WithZero.exp ((2 * N : ℕ) : ℤ) := by
          rw [map_mul, show ((2 * N : ℕ) : ℤ) = (N : ℤ) + (N : ℤ) by omega, WithZero.exp_add]
          exact mul_le_mul' (hb i₁ j₁) (hb i₂ j₂)
        change Valued.v ((a ^ (2 * N + 1)).1.det) ≤ _
        rw [Matrix.det_fin_two, sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le (hmul_le 0 0 1 1)
          (by rw [Valuation.map_neg]; exact hmul_le 0 1 1 0))
      have hbad := hpow_ge.trans hpow_le
      rw [WithZero.exp_le_exp] at hbad; omega
    refine le_antisymm (hdet_pow g hgU) ?_
    have hinv_le := hdet_pow g⁻¹ (U.inv_mem hgU)
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀] at hinv_le
    exact (inv_le_one_iff₀.mp hinv_le).resolve_left
      (not_le_of_gt (pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr g.det.ne_zero)))
  have hmax_δ : maxCompactSubgroup Z_δ = M₀ := by
    refine le_antisymm (iSup₂_le fun U hUZ ↦ iSup_le fun hUc ↦ fun g hgU ↦
        (hM₀_iff g).mpr ⟨hUZ hgU, hpow_det_one v U hUc g hgU⟩) ?_
    have hKc : IsCompact (M₀ : Set (GL (Fin 2) (New.LocField v))) := by
      have hconj_c : IsCompact (Set.image (fun k ↦ T_r * k * T_r⁻¹)
          (K_v : Set (GL (Fin 2) (New.LocField v)))) :=
        (New.isCompact_localIntGL v).image (by fun_prop)
      have hset : (M₀ : Set (GL (Fin 2) (New.LocField v))) =
          (Set.image (fun k ↦ T_r * k * T_r⁻¹) (K_v : Set (GL (Fin 2) (New.LocField v)))) ∩
            (Z_δ : Set (GL (Fin 2) (New.LocField v))) := by
        ext x
        simp only [M₀, Subgroup.mem_inf, Set.mem_inter_iff, SetLike.mem_coe, Subgroup.mem_map,
          MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_image]
        exact and_comm
      rw [hset]
      exact hconj_c.inter_right (isClosed_centralizer_singleton δ₀)
    exact le_iSup_of_le M₀ (le_iSup_of_le inf_le_left (le_iSup_of_le hKc le_rfl))
  have hZγ_eq : Z_γ = Z_δ.map ι_loc :=
    Z_γ_eq_map_Z_δ hd hσ w hwσ hram hd8 γ₀ δ₀ hreg₀ hnorm₀
  have hmax_γ : maxCompactSubgroup Z_γ = M₀.map ι_loc := by
    have hMγ_eq : M₀.map ι_loc = Z_γ ⊓ K_w.map (MulAut.conj (ι_loc T_r)).toMonoidHom := by
      ext y
      constructor
      · rintro ⟨z, hzM, rfl⟩
        have hzZ : z ∈ Z_δ := hzM.1
        obtain ⟨_, k, hkK, hzk⟩ := hzM
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hzk
        refine ⟨hZγ_eq ▸ ⟨z, hzZ, rfl⟩, ι_loc k, ?_, ?_⟩
        · change ι_loc k ∈ K_w
          rw [mem_localIntGL_iff_det w]
          have hk_int := (mem_localIntGL_iff_det v k).mp hkK
          refine ⟨fun i j ↦ ?_, ?_⟩
          · change Valued.v (ι (k.1 i j)) ≤ 1
            rw [v_locMap_ram_eq_sq w hram]
            exact pow_le_one₀ zero_le (hk_int.1 i j)
          · change Valued.v ((ι_loc k).1.det) = 1
            have hdt : (ι_loc k).1.det = ι k.1.det := by
              simp [ι_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
            rw [hdt, v_locMap_ram_eq_sq w hram, show Valued.v k.1.det = 1 from hk_int.2, one_pow]
        · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_mul, ← map_inv, hzk]
      · rintro ⟨hyZ, k, hkK, hyk⟩
        rw [hZγ_eq] at hyZ
        obtain ⟨z, hzZ, rfl⟩ := hyZ
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyk
        have hdet_w : Valued.v ((ι_loc z).det : New.LocField w) = 1 := by
          rw [← hyk, conj_det_eq]
          exact ((mem_localIntGL_iff_det w k).mp hkK).2
        have hdet_v : Valued.v (z.det : New.LocField v) = 1 := by
          have hdt : ((ι_loc z).det : New.LocField w) = ι (z.det : New.LocField v) := by
            simp [ι_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
          rw [hdt, v_locMap_ram_eq_sq w hram] at hdet_w
          by_contra! hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · exact (pow_lt_one₀ zero_le hlt two_ne_zero).ne hdet_w
          · exact (one_lt_pow₀ hgt two_ne_zero).ne' hdet_w
        exact ⟨z, (hM₀_iff z).mpr ⟨hzZ, hdet_v⟩, rfl⟩
    refine le_antisymm (iSup₂_le fun U hUZ ↦ iSup_le fun hUc ↦ fun g hgU ↦ ?_) ?_
    · have hgZ := hUZ hgU
      rw [hZγ_eq] at hgZ
      obtain ⟨z, hzZ, rfl⟩ := hgZ
      have hdet_w : Valued.v ((ι_loc z).det : New.LocField w) = 1 := hpow_det_one w U hUc _ hgU
      have hdet_v : Valued.v (z.det : New.LocField v) = 1 := by
        have hdt : ((ι_loc z).det : New.LocField w) = ι (z.det : New.LocField v) := by
          simp [ι_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
        rw [hdt, v_locMap_ram_eq_sq w hram] at hdet_w
        by_contra! hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact (pow_lt_one₀ zero_le hlt two_ne_zero).ne hdet_w
        · exact (one_lt_pow₀ hgt two_ne_zero).ne' hdet_w
      exact ⟨z, (hM₀_iff z).mpr ⟨hzZ, hdet_v⟩, rfl⟩
    · have hKc : IsCompact ((M₀.map ι_loc) : Set (GL (Fin 2) (New.LocField w))) := by
        rw [hMγ_eq]
        have hconj_c : IsCompact (Set.image (fun k ↦ ι_loc T_r * k * (ι_loc T_r)⁻¹)
            (K_w : Set (GL (Fin 2) (New.LocField w)))) :=
          (New.isCompact_localIntGL w).image (by fun_prop)
        have hset : ((Z_γ ⊓ K_w.map (MulAut.conj (ι_loc T_r)).toMonoidHom : Subgroup _) :
              Set (GL (Fin 2) (New.LocField w))) =
            (Set.image (fun k ↦ ι_loc T_r * k * (ι_loc T_r)⁻¹)
              (K_w : Set (GL (Fin 2) (New.LocField w)))) ∩ (Z_γ : Set (GL (Fin 2) (New.LocField w))) := by
          ext x
          simp only [Subgroup.mem_inf, Set.mem_inter_iff, SetLike.mem_coe, Subgroup.mem_map,
            MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_image]
          exact and_comm
        rw [hset]
        have hZγ_cl : IsClosed (Z_γ : Set (GL (Fin 2) (New.LocField w))) := by
          let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
          have heq : (Z_γ : Set (GL (Fin 2) (New.LocField w))) =
              ⋂ i : Fin 2, ⋂ j : Fin 2,
                (fun g : GL (Fin 2) (New.LocField w) ↦
                  ((g.1 * γ₀.1) i j, (γ₀.1 * (g.1.map σ)) i j)) ⁻¹'
                  Set.diagonal (New.LocField w) := by
            ext x
            simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_diagonal_iff]
            change x * γ₀ * (Matrix.GeneralLinearGroup.map σ x)⁻¹ = γ₀ ↔
              ∀ i j : Fin 2, (x.1 * γ₀.1) i j = (γ₀.1 * (x.1.map σ)) i j
            rw [mul_inv_eq_iff_eq_mul, Units.ext_iff, Matrix.ext_iff]
            rfl
          rw [heq]
          refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
            isClosed_diagonal.preimage (Continuous.prodMk ?_ ?_)
          · simp only [Matrix.mul_apply, Fin.sum_univ_two]
            have h1 : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.1 i 0 := by fun_prop
            have h2 : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.1 i 1 := by fun_prop
            fun_prop
          · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
            have hσc : Continuous σ := New.continuous_locMap _ hwσ
            have h1 : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.1 0 j := by fun_prop
            have h2 : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.1 1 j := by fun_prop
            fun_prop
        exact hconj_c.inter_right hZγ_cl
      exact le_iSup_of_le (M₀.map ι_loc) (le_iSup_of_le (by
        rintro _ ⟨z, hzM, rfl⟩; exact hZγ_eq ▸ ⟨z, hzM.1, rfl⟩) (le_iSup_of_le hKc le_rfl))
  exact ⟨hM₀_iff, hmax_δ, hmax_γ, hZ_comm⟩

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
