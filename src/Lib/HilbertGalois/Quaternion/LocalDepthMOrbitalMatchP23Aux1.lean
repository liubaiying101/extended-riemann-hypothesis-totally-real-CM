module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP17
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP22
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

def parabγ₂ (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0) :
    GL (Fin 2) (New.LocField v₀) :=
  Matrix.GeneralLinearGroup.mk'' !![r, r; 0, r] (by simp [Matrix.det_fin_two, hr0])

def parabZ (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0) :
    Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  Subgroup.centralizer {parabγ₂ v₀ hr0}

omit [IsTotallyReal F] in
lemma parabZ_mem_iff (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0)
    (z : GL (Fin 2) (New.LocField v₀)) :
    z ∈ parabZ v₀ hr0 ↔ z.1 1 0 = 0 ∧ z.1 0 0 = z.1 1 1 := by
  simp only [parabZ, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hz
    have hc := congrArg Units.val hz
    rw [Units.val_mul, Units.val_mul] at hc
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (New.LocField v₀) ↦ M 0 0) hc
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (New.LocField v₀) ↦ M 0 1) hc
    simp only [parabγ₂, gl_mk''_val, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero] at h00 h01
    have h10_mul : r * z.1 1 0 = 0 := by linear_combination h00
    have h10 : z.1 1 0 = 0 := (mul_eq_zero.mp h10_mul).resolve_left hr0
    have hdiag_mul : r * (z.1 0 0 - z.1 1 1) = 0 := by linear_combination -h01
    exact ⟨h10, sub_eq_zero.mp ((mul_eq_zero.mp hdiag_mul).resolve_left hr0)⟩
  · rintro ⟨h10, hdiag⟩
    apply Units.ext; rw [Units.val_mul, Units.val_mul]
    refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp only [parabγ₂, gl_mk''_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h10, hdiag, mul_zero, zero_mul, add_zero, zero_add] <;> ring

def parabDs (v₀ : New.FinPlace F) (s : ℤ) : GL (Fin 2) (New.LocField v₀) :=
  Matrix.GeneralLinearGroup.mk'' !![(New.uniformizer v₀ : New.LocField v₀) ^ s, 0; 0, 1]
    (by
      have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
        Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
      rw [Matrix.det_fin_two]; simpa using (zpow_ne_zero s hϖ_ne).isUnit)

omit [IsTotallyReal F] in
lemma parabDs_inv_gl (v₀ : New.FinPlace F) (s : ℤ) :
    (parabDs v₀ s)⁻¹ =
      Matrix.GeneralLinearGroup.mk'' !![(New.uniformizer v₀ : New.LocField v₀) ^ (-s), 0; 0, 1]
        (by
          have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
            Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
          rw [Matrix.det_fin_two]; simpa using (zpow_ne_zero (-s) hϖ_ne).isUnit) := by
  have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul]
  refine mat_fin2_ext ?_ ?_ ?_ ?_
  · simp only [parabDs, gl_mk''_val, Units.val_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero]
    rw [← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero]; rfl
  · simp [parabDs, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [parabDs, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [parabDs, Matrix.mul_apply, Fin.sum_univ_two]

omit [IsTotallyReal F] in
lemma parabDs_inv (v₀ : New.FinPlace F) (s : ℤ) :
    (parabDs v₀ s)⁻¹.1 = !![(New.uniformizer v₀ : New.LocField v₀) ^ (-s), 0; 0, 1] := by
  rw [parabDs_inv_gl v₀ s]; rfl

omit [IsTotallyReal F] in
lemma parabDs_inj (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0) :
    Function.Injective (fun s : ℤ ↦ DoubleCoset.mk (parabZ v₀ hr0) (K_tree v₀) (parabDs v₀ s)) := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  intro s t hst
  rw [DoubleCoset.eq] at hst
  obtain ⟨z, hz, kt, hkt, hzt⟩ := hst
  obtain ⟨c, hc_mem⟩ := (K_tree_mem_iff v₀ kt).mp hkt
  let k := Matrix.GeneralLinearGroup.scalar (Fin 2) c * kt
  have hk_mem : k ∈ New.localIntGL (Fin 2) v₀ := hc_mem
  have hzt' : Matrix.GeneralLinearGroup.scalar (Fin 2) c * parabDs v₀ t = z * parabDs v₀ s * k := by
    rw [hzt]
    calc Matrix.GeneralLinearGroup.scalar (Fin 2) c * (z * parabDs v₀ s * kt)
        = (Matrix.GeneralLinearGroup.scalar (Fin 2) c * z) * parabDs v₀ s * kt := by simp only [mul_assoc]
      _ = (z * Matrix.GeneralLinearGroup.scalar (Fin 2) c) * parabDs v₀ s * kt := by
          rw [Subgroup.mem_center_iff.mp ((gl2_center_iff _).mpr ⟨c, rfl⟩) z]
      _ = z * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * parabDs v₀ s) * kt := by simp only [mul_assoc]
      _ = z * parabDs v₀ s * k := by
          rw [← Subgroup.mem_center_iff.mp ((gl2_center_iff _).mpr ⟨c, rfl⟩) (parabDs v₀ s)]
          simp only [k, mul_assoc]
  have hzm := (parabZ_mem_iff v₀ hr0 z).mp hz
  have hmat_zt := congrArg Units.val hzt'
  rw [scalar_gl_mul_eq, Units.val_mul, Units.val_mul] at hmat_zt
  simp only [parabDs, gl_mk''_val] at hmat_zt
  have hk10 : k.1 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hmat_zt
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hzm.1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, zero_add, mul_one] at h
    have hz11 : z.1 1 1 ≠ 0 := right_ne_zero_of_mul (by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
    exact (mul_eq_zero.mp h.symm).resolve_left hz11
  have hdetk : Valued.v (k.det : K) = 1 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).2
  have hk00_le : Valued.v (k.1 0 0) ≤ 1 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 0
  have hk11_le : Valued.v (k.1 1 1) ≤ 1 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 1 1
  have hk00_1 : Valued.v (k.1 0 0) = 1 := by
    have hd : Valued.v (k.1 0 0) * Valued.v (k.1 1 1) = 1 := by
      rw [← map_mul]; simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hk10] using hdetk
    exact le_antisymm hk00_le (hd ▸ mul_le_of_le_one_right zero_le hk11_le)
  have hk11_1 : Valued.v (k.1 1 1) = 1 := by
    have hd : Valued.v (k.1 0 0) * Valued.v (k.1 1 1) = 1 := by
      rw [← map_mul]; simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hk10] using hdetk
    rw [hk00_1, one_mul] at hd; exact hd
  have h11 : c.1 = z.1 1 1 * k.1 1 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) hmat_zt
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hzm.1, hk10] using h
  have h00 : c.1 * ϖ ^ t = z.1 0 0 * ϖ ^ s * k.1 0 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hmat_zt
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hk10] using h
  have hv_eq := congrArg Valued.v h00
  rw [map_mul, map_mul, map_mul, h11, hzm.2, map_mul, hk11_1, mul_one, hk00_1, mul_one,
    v_varpi_zpow, v_varpi_zpow] at hv_eq
  have hz11 : z.1 1 1 ≠ 0 := right_ne_zero_of_mul (by
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
  have hz11_ne : Valued.v (z.1 1 1) ≠ 0 := Valued.v.zero_iff.not.mpr hz11
  have hpow := mul_left_cancel₀ hz11_ne hv_eq
  rw [WithZero.exp_inj] at hpow
  omega

omit [IsTotallyReal F] in
lemma parabDs_surj (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0) :
    ∀ q : DoubleCoset.Quotient (parabZ v₀ hr0 : Set (GL (Fin 2) (New.LocField v₀)))
        (K_tree v₀ : Set (GL (Fin 2) (New.LocField v₀))),
      ∃ s : ℤ, DoubleCoset.mk (parabZ v₀ hr0) (K_tree v₀) (parabDs v₀ s) = q := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  intro q
  induction q using Quotient.inductionOn' with | _ g =>
  obtain ⟨u, k, hu10, hk_mem, rfl⟩ := iwasawa_GL2_upper v₀ g
  have hu_det_mul : u.1 0 0 * u.1 1 1 ≠ 0 := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hu10] using u.det.ne_zero
  have hu00 : u.1 0 0 ≠ 0 := left_ne_zero_of_mul hu_det_mul
  have hu11 : u.1 1 1 ≠ 0 := right_ne_zero_of_mul hu_det_mul
  let z0 : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![u.1 1 1, u.1 0 1; 0, u.1 1 1]
    (by simp [Matrix.det_fin_two, hu11])
  have hz0 : z0 ∈ parabZ v₀ hr0 := (parabZ_mem_iff v₀ hr0 z0).mpr ⟨rfl, rfl⟩
  obtain ⟨s, w, hsw⟩ := v_factor_varpi_unit v₀ (div_ne_zero hu00 hu11)
  let kw : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![(w.1 : K), 0; 0, 1]
    (by simp [Matrix.det_fin_two, w.ne_zero])
  have hkw : kw ∈ New.localIntGL (Fin 2) v₀ :=
    mem_localIntGL_of_entries v₀ (New.mem_LocInt.mp w.1.2) (by simp [kw]) (by simp [kw]) (by simp [kw])
      (by simp [kw, Matrix.det_fin_two, v_unit_eq_one v₀ w])
  have hdecomp : u * k = z0 * parabDs v₀ s * (kw * k) := by
    have hmul : u = z0 * parabDs v₀ s * kw := by
      apply Units.ext; rw [Units.val_mul, Units.val_mul]
      refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp only [z0, parabDs, kw, Matrix.mul_apply, Fin.sum_univ_two, gl_mk''_val,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, mul_one]
      · calc u.1 0 0 = u.1 1 1 * (u.1 0 0 / u.1 1 1) := (mul_div_cancel₀ _ hu11).symm
          _ = u.1 1 1 * (ϖ ^ s * (w.1 : K)) := by rw [hsw]
          _ = u.1 1 1 * ϖ ^ s * (w.1 : K) := (mul_assoc _ _ _).symm
      · exact hu10
    rw [hmul, mul_assoc]
  refine ⟨s, ?_⟩
  exact DoubleCoset.eq.mpr ⟨z0, hz0, kw * k,
    Subgroup.mem_sup_right ((New.localIntGL (Fin 2) v₀).mul_mem hkw hk_mem),
    by rw [← hdecomp]⟩

def parabEInt (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0) :
    ℤ ≃ DoubleCoset.Quotient (parabZ v₀ hr0 : Set (GL (Fin 2) (New.LocField v₀)))
        (K_tree v₀ : Set (GL (Fin 2) (New.LocField v₀))) :=
  Equiv.ofBijective (fun s : ℤ ↦ DoubleCoset.mk (parabZ v₀ hr0) (K_tree v₀) (parabDs v₀ s))
    ⟨parabDs_inj v₀ hr0, parabDs_surj v₀ hr0⟩

def parabH0 (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0) :
    Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  parabZ v₀ hr0 ⊓ K_tree v₀

def parabHConj (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0)
    (g : GL (Fin 2) (New.LocField v₀)) : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  parabZ v₀ hr0 ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom

omit [IsTotallyReal F] in
lemma parabγ₂_not_scalar (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0) :
    ¬ ∃ c : (New.LocField v₀)ˣ, parabγ₂ v₀ hr0 = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  rintro ⟨c, hc⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (New.LocField v₀) ↦ M 0 1) (congrArg Units.val hc)
  simp [parabγ₂, Matrix.GeneralLinearGroup.scalar] at h01
  exact hr0 h01

omit [IsTotallyReal F] in
lemma parabH_dc (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ)
    (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) {r : New.LocField v₀} (hr0 : r ≠ 0)
    (q : DoubleCoset.Quotient (parabZ v₀ hr0 : Set (GL (Fin 2) (New.LocField v₀)))
        (K_tree v₀ : Set (GL (Fin 2) (New.LocField v₀))))
    (s : ℤ) (hq : q = parabEInt v₀ hr0 s) :
    parabHConj v₀ hr0 q.out = parabHConj v₀ hr0 (parabDs v₀ s) ∧
    fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * parabγ₂ v₀ hr0 * q.out) =
      fGL2 v₀ m hm ω u hu c₀ ((parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s) := by
  obtain ⟨z, hz, kt, hkt, hq_eq⟩ := DoubleCoset.eq.mp
    ((DoubleCoset.out_eq' q).trans (by rw [hq]; rfl)).symm
  have hns_γ2 := parabγ₂_not_scalar v₀ hr0
  refine ⟨?_, ?_⟩
  · ext x
    simp only [parabHConj, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨hxZ, t, ht, htx⟩
      refine ⟨hxZ, kt * t * kt⁻¹, (K_tree v₀).mul_mem ((K_tree v₀).mul_mem hkt ht)
        ((K_tree v₀).inv_mem hkt), ?_⟩
      have hcomm : z * x = x * z := centralizer_comm_of_non_scalar (parabγ₂ v₀ hr0) hns_γ2 hz hxZ
      calc (parabDs v₀ s) * (kt * t * kt⁻¹) * (parabDs v₀ s)⁻¹
          = z⁻¹ * ((z * parabDs v₀ s * kt) * t * (z * parabDs v₀ s * kt)⁻¹) * z := by group
        _ = z⁻¹ * x * z := by rw [← hq_eq, htx]
        _ = z⁻¹ * (x * z) := by rw [mul_assoc]
        _ = z⁻¹ * (z * x) := by rw [← hcomm]
        _ = x := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    · rintro ⟨hxZ, t, ht, htx⟩
      refine ⟨hxZ, kt⁻¹ * t * kt, (K_tree v₀).mul_mem ((K_tree v₀).mul_mem
        ((K_tree v₀).inv_mem hkt) ht) hkt, ?_⟩
      have hcomm : z * x = x * z := centralizer_comm_of_non_scalar (parabγ₂ v₀ hr0) hns_γ2 hz hxZ
      calc q.out * (kt⁻¹ * t * kt) * q.out⁻¹
          = z * (parabDs v₀ s * t * (parabDs v₀ s)⁻¹) * z⁻¹ := by rw [hq_eq]; group
        _ = z * x * z⁻¹ := by rw [htx]
        _ = (x * z) * z⁻¹ := by rw [hcomm]
        _ = x := by rw [mul_assoc, mul_inv_cancel, mul_one]
  · have hz_comm : z⁻¹ * parabγ₂ v₀ hr0 * z = parabγ₂ v₀ hr0 := by
      have h := Subgroup.mem_centralizer_iff.mp hz (parabγ₂ v₀ hr0) rfl
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
    have heq_m : q.out⁻¹ * parabγ₂ v₀ hr0 * q.out =
        kt⁻¹ * ((parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s) * kt := by
      rw [hq_eq]
      calc (z * parabDs v₀ s * kt)⁻¹ * parabγ₂ v₀ hr0 * (z * parabDs v₀ s * kt)
          = kt⁻¹ * ((parabDs v₀ s)⁻¹ * (z⁻¹ * parabγ₂ v₀ hr0 * z) * parabDs v₀ s) * kt := by group
        _ = kt⁻¹ * ((parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s) * kt := by rw [hz_comm]
    rw [heq_m, fGL2_conj_K_tree v₀ m hm ω u hu c₀ hkt]

omit [IsTotallyReal F] in
lemma parabHConj_mem_iff (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0)
    (s : ℤ) (z : GL (Fin 2) (New.LocField v₀)) :
    z ∈ parabHConj v₀ hr0 (parabDs v₀ s) ↔
      z ∈ parabZ v₀ hr0 ∧ Valued.v (z.1 0 1 / z.1 0 0) ≤ WithZero.exp (-s) := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  simp only [parabHConj, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨hzZ, t, htK, htz⟩
    have hzm := (parabZ_mem_iff v₀ hr0 z).mp hzZ
    have hz00 : z.1 0 0 ≠ 0 := left_ne_zero_of_mul (by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
    have ht_eq : t = (parabDs v₀ s)⁻¹ * z * parabDs v₀ s := by rw [← htz]; group
    rw [ht_eq] at htK
    obtain ⟨c, hc⟩ := (K_tree_mem_iff v₀ _).mp htK
    let k := Matrix.GeneralLinearGroup.scalar (Fin 2) c * ((parabDs v₀ s)⁻¹ * z * parabDs v₀ s)
    have hk_mem : k ∈ New.localIntGL (Fin 2) v₀ := hc
    have hk_mat : k.1 = !![c.1 * z.1 0 0, c.1 * z.1 0 1 * ϖ ^ (-s); 0, c.1 * z.1 0 0] := by
      rw [scalar_gl_mul_eq, Units.val_mul, Units.val_mul, parabDs_inv v₀ s]
      refine mat_fin2_ext ?_ ?_ ?_ ?_
      · simp only [Matrix.smul_apply, smul_eq_mul, parabDs, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero]
        calc c.1 * (ϖ ^ (-s) * z.1 0 0 * ϖ ^ s)
            = c.1 * z.1 0 0 * (ϖ ^ (-s) * ϖ ^ s) := by ring
          _ = c.1 * z.1 0 0 := by rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero, mul_one]
      · simp only [Matrix.smul_apply, smul_eq_mul, parabDs, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
          add_zero, zero_add, mul_one]; ring
      · simp only [Matrix.smul_apply, smul_eq_mul, parabDs, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hzm.1, mul_zero, zero_mul,
          add_zero, zero_add, one_mul]
      · simp only [Matrix.smul_apply, smul_eq_mul, parabDs, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hzm.1, mul_zero, zero_mul,
          zero_add, mul_one, one_mul]
        rw [hzm.2]
    have hdetk := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).2
    have hk00 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 0
    have hk01 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 1
    rw [Matrix.GeneralLinearGroup.val_det_apply, hk_mat] at hdetk
    rw [hk_mat] at hk00 hk01
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero] at hdetk hk00 hk01
    rw [map_mul] at hdetk
    have hcz : Valued.v (c.1 * z.1 0 0) = 1 :=
      le_antisymm hk00 (hdetk ▸ mul_le_of_le_one_right zero_le hk00)
    refine ⟨hzZ, ?_⟩
    have heq01 : z.1 0 1 / z.1 0 0 = ϖ ^ s * (c.1 * z.1 0 1 * ϖ ^ (-s)) / (c.1 * z.1 0 0) := by
      field_simp [c.ne_zero, hz00, zpow_ne_zero s hϖ_ne]
      rw [mul_assoc, ← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero, mul_one]
    rw [heq01, map_div₀, map_mul, hcz, div_one, v_varpi_zpow]
    exact mul_le_of_le_one_right zero_le hk01
  · rintro ⟨hzZ, hv_le⟩
    have hzm := (parabZ_mem_iff v₀ hr0 z).mp hzZ
    have hz00 : z.1 0 0 ≠ 0 := left_ne_zero_of_mul (by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
    let c := (Units.mk0 (z.1 0 0) hz00)⁻¹
    have hvc : Valued.v c.1 * Valued.v (z.1 0 0) = 1 := by
      rw [← map_mul]; change Valued.v ((z.1 0 0)⁻¹ * z.1 0 0) = 1; simp [hz00]
    refine ⟨hzZ, (parabDs v₀ s)⁻¹ * z * parabDs v₀ s, (K_tree_mem_iff v₀ _).mpr ⟨c, ?_⟩, by group⟩
    let k := Matrix.GeneralLinearGroup.scalar (Fin 2) c * ((parabDs v₀ s)⁻¹ * z * parabDs v₀ s)
    have hk_mat : k.1 = !![c.1 * z.1 0 0, c.1 * z.1 0 1 * ϖ ^ (-s); 0, c.1 * z.1 0 0] := by
      rw [scalar_gl_mul_eq, Units.val_mul, Units.val_mul, parabDs_inv v₀ s]
      refine mat_fin2_ext ?_ ?_ ?_ ?_
      · simp only [Matrix.smul_apply, smul_eq_mul, parabDs, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero]
        calc c.1 * (ϖ ^ (-s) * z.1 0 0 * ϖ ^ s)
            = c.1 * z.1 0 0 * (ϖ ^ (-s) * ϖ ^ s) := by ring
          _ = c.1 * z.1 0 0 := by rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero, mul_one]
      · simp only [Matrix.smul_apply, smul_eq_mul, parabDs, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
          add_zero, zero_add, mul_one]; ring
      · simp only [Matrix.smul_apply, smul_eq_mul, parabDs, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hzm.1, mul_zero, zero_mul,
          add_zero, zero_add, one_mul]
      · simp only [Matrix.smul_apply, smul_eq_mul, parabDs, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hzm.1, mul_zero, zero_mul,
          zero_add, mul_one, one_mul]
        rw [hzm.2]
    refine mem_localIntGL_of_entries v₀ ?_ ?_ ?_ ?_ ?_
    · rw [hk_mat]; simp [map_mul, hvc]
    · rw [hk_mat]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [show c.1 * z.1 0 1 * ϖ ^ (-s) = (z.1 0 1 / z.1 0 0) * ϖ ^ (-s) by
        change (z.1 0 0)⁻¹ * z.1 0 1 * ϖ ^ (-s) = _; ring]
      rw [map_mul, v_varpi_zpow, neg_neg]
      calc Valued.v (z.1 0 1 / z.1 0 0) * WithZero.exp s
          ≤ WithZero.exp (-s) * WithZero.exp s := mul_le_mul_of_nonneg_right hv_le zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · rw [hk_mat]; simp
    · rw [hk_mat]; simp [map_mul, hvc]
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hk_mat, Matrix.det_fin_two]; simp [map_mul, hvc]

omit [IsTotallyReal F] in
lemma parab_conj_val (v₀ : New.FinPlace F) {r : New.LocField v₀} (hr0 : r ≠ 0) (s : ℤ) :
    ((parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s).1 =
      !![r, r * (New.uniformizer v₀ : New.LocField v₀) ^ (-s); 0, r] := by
  have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  rw [Units.val_mul, Units.val_mul, parabDs_inv v₀ s]
  refine mat_fin2_ext ?_ ?_ ?_ ?_
  · simp only [parabDs, parabγ₂, gl_mk''_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero]
    rw [mul_comm ((New.uniformizer v₀ : New.LocField v₀) ^ (-s)) r, mul_assoc,
      ← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero, mul_one]
  · simp only [parabDs, parabγ₂, gl_mk''_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
    rw [mul_comm ((New.uniformizer v₀ : New.LocField v₀) ^ (-s)) r]
  · simp [parabDs, parabγ₂, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [parabDs, parabγ₂, Matrix.mul_apply, Fin.sum_univ_two]

end OrbitalMatching

end Lib.HilbertGalois.LDM
