module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.QuatGlobalNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Lib.HilbertGalois.BaseChange.V0OrderLevelSetupAux
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Auxiliary regularity and double-coset lemmas for `V0OrbitalTestFn`
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Matrix.GeneralLinearGroup
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0TestFnAux

lemma baseChangeQuat_isDefiniteQuat {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
    (D : QuatAlg F) (hD : D.IsDefiniteQuat) : (baseChangeQuat D L).IsDefiniteQuat := by
  intro τ ⟨e⟩
  let ψ : F →+* ℝ := (Lib.HilbertModularForms.realEmb τ).comp (algebraMap F L)
  obtain ⟨ha, hb⟩ := map_a_b_neg_of_isDefiniteQuat D hD ψ
  let x : (baseChangeQuat D L).atInfPlace τ := e.symm !![(1 : ℝ), 0; 0, 0]
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h1 := congrArg e h
    simp only [x, e.apply_symm_apply, map_zero] at h1
    exact one_ne_zero (congrFun (congrFun h1 0) 0)
  have hn0 : quatNrd x = 0 := by
    have hdet := (testFnAux_algEquiv_trace_det_quat e x).2
    have heq : e x = !![(1 : ℝ), 0; 0, 0] := e.apply_symm_apply _
    rw [heq, Matrix.det_fin_two] at hdet
    norm_num at hdet
    exact hdet.symm
  have h1 : 0 ≤ x.re ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (-ψ D.a) * x.imI ^ 2 := mul_nonneg (neg_pos.mpr ha).le (sq_nonneg _)
  have h3 : 0 ≤ (-ψ D.b) * x.imJ ^ 2 := mul_nonneg (neg_pos.mpr hb).le (sq_nonneg _)
  have h4 : 0 ≤ (-ψ D.a) * (-ψ D.b) * x.imK ^ 2 :=
    mul_nonneg (mul_nonneg (neg_pos.mpr ha).le (neg_pos.mpr hb).le) (sq_nonneg _)
  have hsum : x.re ^ 2 + (-ψ D.a) * x.imI ^ 2 + (-ψ D.b) * x.imJ ^ 2 +
      (-ψ D.a) * (-ψ D.b) * x.imK ^ 2 = 0 := by
    have hn' := testFnAux_quatNrd_re_im x
    change quatNrd x = x.re ^ 2 - ψ D.a * x.imI ^ 2 - ψ D.b * x.imJ ^ 2 +
      ψ D.a * ψ D.b * x.imK ^ 2 at hn'
    linarith
  have hre : x.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hI : x.imI = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (neg_pos.mpr ha).ne')
  have hJ : x.imJ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (neg_pos.mpr hb).ne')
  have hK : x.imK = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left
      (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)).ne')
  exact hx_ne (QuaternionAlgebra.ext hre hI hJ hK)

lemma scalar_not_mem_locMaxCompact_diag_doubleCoset {E : Type} [Field E] [NumberField E]
    {u : New.FinPlace E} {M : ℕ} (hM : 1 ≤ M) {ϖ : (New.LocField u)ˣ}
    (hϖ : Valued.v ϖ.val = WithZero.exp (-1)) (s : (New.LocField u)ˣ) :
    scalar (Fin 2) s ∉ (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) *
      {TauCeti.diagGL ![ϖ ^ M, 1]} * (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) := by
  intro hmem
  obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp hmem
  have hdet := congrArg (fun m : GL (Fin 2) (New.LocField u) ↦ Valued.v m.val.det) heq
  have hdet_lhs : Valued.v (scalar (Fin 2) s).val.det = Valued.v s.val ^ 2 := by
    simp [coe_scalar, sq]
  have hdet_rhs : Valued.v (k₁ * TauCeti.diagGL ![ϖ ^ M, 1] * k₂).val.det =
      WithZero.exp (-(M : ℤ)) := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Valuation.map_mul,
      Valuation.map_mul, (entries_of_mem_locMaxCompact hk₁).2, (entries_of_mem_locMaxCompact hk₂).2,
      one_mul, mul_one, TauCeti.diagGL_coe, Matrix.det_diagonal, Fin.prod_univ_two]
    simp [hϖ, ← WithZero.exp_nsmul]
  rw [hdet_lhs, hdet_rhs] at hdet
  have heq' : scalar (Fin 2) s * (k₁⁻¹ * k₂⁻¹) = TauCeti.diagGL ![ϖ ^ M, 1] := by
    calc scalar (Fin 2) s * (k₁⁻¹ * k₂⁻¹) = (scalar (Fin 2) s * k₁⁻¹) * k₂⁻¹ := (mul_assoc _ _ _).symm
      _ = (k₁⁻¹ * scalar (Fin 2) s) * k₂⁻¹ := by rw [scalar_commute]
      _ = k₁⁻¹ * (k₁ * TauCeti.diagGL ![ϖ ^ M, 1] * k₂) * k₂⁻¹ := by rw [heq]
      _ = TauCeti.diagGL ![ϖ ^ M, 1] := by
        simp [mul_assoc]
  have hk' : k₁⁻¹ * k₂⁻¹ ∈ locMaxCompact u := mul_mem (inv_mem hk₁) (inv_mem hk₂)
  have hk11 : Valued.v ((k₁⁻¹ * k₂⁻¹).val 1 1) ≤ 1 := (entries_of_mem_locMaxCompact hk').1 1 1
  have h11 : (scalar (Fin 2) s * (k₁⁻¹ * k₂⁻¹)).val 1 1 = (TauCeti.diagGL ![ϖ ^ M, 1]).val 1 1 := by
    rw [heq']
  have hmul11 : s.val * (k₁⁻¹ * k₂⁻¹).val 1 1 = 1 := by
    simpa [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_scalar] using h11
  have hv11 : Valued.v s.val * Valued.v ((k₁⁻¹ * k₂⁻¹).val 1 1) = 1 := by
    rw [← Valuation.map_mul, hmul11, Valuation.map_one]
  have hs_ge : 1 ≤ Valued.v s.val := by
    by_contra hlt; rw [not_le] at hlt
    exact (mul_lt_one_of_lt_of_le hlt hk11).ne hv11
  have hsq_ge : 1 ≤ Valued.v s.val ^ 2 := one_le_pow₀ hs_ge
  have hlt1 : WithZero.exp (-(M : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  exact hlt1.not_ge (hdet ▸ hsq_ge)

private lemma mul_entry_le_one {E : Type} [Field E] [NumberField E] {w : New.FinPlace E}
    {B C : Matrix (Fin 2) (Fin 2) (New.LocField w)}
    (hB : ∀ i j, Valued.v (B i j) ≤ 1) (hC : ∀ i j, Valued.v (C i j) ≤ 1)
    (i j : Fin 2) : Valued.v ((B * C) i j) ≤ 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact (Valuation.map_add _ _ _).trans (max_le
    ((Valuation.map_mul Valued.v (B i 0) (C 0 j)).trans_le (mul_le_one' (hB i 0) (hC 0 j)))
    ((Valuation.map_mul Valued.v (B i 1) (C 1 j)).trans_le (mul_le_one' (hB i 1) (hC 1 j))))

private lemma mul_upperMod_left {E : Type} [Field E] [NumberField E] {w : New.FinPlace E}
    {B C : Matrix (Fin 2) (Fin 2) (New.LocField w)}
    (hB : (∀ i j, Valued.v (B i j) ≤ 1) ∧ Valued.v (B 1 0) ≤ WithZero.exp (-1) ∧
      Valued.v (B 1 1 - 1) ≤ WithZero.exp (-1))
    (hC : (∀ i j, Valued.v (C i j) ≤ 1) ∧ Valued.v (C 0 0) ≤ WithZero.exp (-1) ∧
      Valued.v (C 1 0) ≤ WithZero.exp (-1) ∧ Valued.v (C 1 1 - 1) ≤ WithZero.exp (-1)) :
    (∀ i j, Valued.v ((B * C) i j) ≤ 1) ∧ Valued.v ((B * C) 0 0) ≤ WithZero.exp (-1) ∧
      Valued.v ((B * C) 1 0) ≤ WithZero.exp (-1) ∧ Valued.v ((B * C) 1 1 - 1) ≤ WithZero.exp (-1) := by
  refine ⟨mul_entry_le_one hB.1 hC.1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_left' (hB.1 0 0)).trans hC.2.1))
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_left' (hB.1 0 1)).trans hC.2.2.1)))
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_left' (hB.1 1 0)).trans hC.2.1))
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_left' (hB.1 1 1)).trans hC.2.2.1)))
  · have hsub : (B * C) 1 1 - 1 = B 1 0 * C 0 1 + (B 1 1 - 1) * C 1 1 + (C 1 1 - 1) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hsub]
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_right' (hC.1 0 1)).trans hB.2.1))
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_right' (hC.1 1 1)).trans hB.2.2)))) hC.2.2.2)

private lemma mul_upperMod_right {E : Type} [Field E] [NumberField E] {w : New.FinPlace E}
    {B C : Matrix (Fin 2) (Fin 2) (New.LocField w)}
    (hB : (∀ i j, Valued.v (B i j) ≤ 1) ∧ Valued.v (B 0 0) ≤ WithZero.exp (-1) ∧
      Valued.v (B 1 0) ≤ WithZero.exp (-1) ∧ Valued.v (B 1 1 - 1) ≤ WithZero.exp (-1))
    (hC : (∀ i j, Valued.v (C i j) ≤ 1) ∧ Valued.v (C 1 0) ≤ WithZero.exp (-1) ∧
      Valued.v (C 1 1 - 1) ≤ WithZero.exp (-1)) :
    (∀ i j, Valued.v ((B * C) i j) ≤ 1) ∧ Valued.v ((B * C) 0 0) ≤ WithZero.exp (-1) ∧
      Valued.v ((B * C) 1 0) ≤ WithZero.exp (-1) ∧ Valued.v ((B * C) 1 1 - 1) ≤ WithZero.exp (-1) := by
  refine ⟨mul_entry_le_one hB.1 hC.1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_right' (hC.1 0 0)).trans hB.2.1))
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_left' (hB.1 0 1)).trans hC.2.1)))
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_right' (hC.1 0 0)).trans hB.2.2.1))
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_left' (hB.1 1 1)).trans hC.2.1)))
  · have hsub : (B * C) 1 1 - 1 = B 1 0 * C 0 1 + (B 1 1 - 1) * C 1 1 + (C 1 1 - 1) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hsub]
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_right' (hC.1 0 1)).trans hB.2.2.1))
      ((Valuation.map_mul Valued.v _ _).trans_le ((mul_le_of_le_one_right' (hC.1 1 1)).trans hB.2.2.2)))) hC.2.2)

lemma isUpperMod_locTwistedNorm_trace_ne_zero {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} (σ_loc : New.LocField w →+* New.LocField w)
    (hσ_v : ∀ z : New.LocField w, Valued.v (σ_loc z) = Valued.v z)
    {r M p : ℕ} (hr : 1 ≤ r) (hM : r ≤ M) (hp : 1 ≤ p)
    {x : (New.LocField w)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {A : GL (Fin 2) (New.LocField w)}
    (hA : A ∈ (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
      {TauCeti.diagGL ![x ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w)))) :
    (locTwistedNorm σ_loc p A).val.trace ≠ 0 := by
  have hK1_up {k : GL (Fin 2) (New.LocField w)} (hk : k ∈ locK1 w r) :
      (∀ i j, Valued.v (k.val i j) ≤ 1) ∧ Valued.v (k.val 1 0) ≤ WithZero.exp (-1) ∧
        Valued.v (k.val 1 1 - 1) ≤ WithZero.exp (-1) := by
    have hle : WithZero.exp (-(r : ℤ)) ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)
    obtain ⟨_, _, hk10⟩ := hk.1
    exact ⟨(entries_of_mem_locMaxCompact (locK1_le_locMaxCompact_v0 w r hk)).1,
      hk10.trans hle, hk.2.trans hle⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp hA
  have hM1 : Valued.v (x.val ^ M) ≤ WithZero.exp (-1) := by
    rw [Valuation.map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    exact WithZero.exp_le_exp.mpr (by nlinarith)
  have hMle1 : Valued.v (x.val ^ M) ≤ 1 :=
    hM1.trans ((WithZero.exp_le_exp.mpr (by omega)).trans_eq WithZero.exp_zero)
  have hdiag_up : (∀ i j, Valued.v ((TauCeti.diagGL ![x ^ M, 1]).val i j) ≤ 1) ∧
      Valued.v ((TauCeti.diagGL ![x ^ M, 1]).val 0 0) ≤ WithZero.exp (-1) ∧
      Valued.v ((TauCeti.diagGL ![x ^ M, 1]).val 1 0) ≤ WithZero.exp (-1) ∧
      Valued.v ((TauCeti.diagGL ![x ^ M, 1]).val 1 1 - 1) ≤ WithZero.exp (-1) :=
    ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simpa [Valuation.map_pow] using hMle1
      · simp
      · simp
      · simp,
      by simpa using hM1, by simp, by simp⟩
  have hA_up : (∀ i j, Valued.v (A.val i j) ≤ 1) ∧ Valued.v (A.val 0 0) ≤ WithZero.exp (-1) ∧
      Valued.v (A.val 1 0) ≤ WithZero.exp (-1) ∧ Valued.v (A.val 1 1 - 1) ≤ WithZero.exp (-1) := by
    rw [heq, Units.val_mul, Units.val_mul]
    exact mul_upperMod_right (mul_upperMod_left (hK1_up hk₁) hdiag_up) (hK1_up hk₂)
  have hnorm_up : ∀ n : ℕ, 1 ≤ n →
      (∀ i j, Valued.v ((locTwistedNorm σ_loc n A).val i j) ≤ 1) ∧
      Valued.v ((locTwistedNorm σ_loc n A).val 0 0) ≤ WithZero.exp (-1) ∧
      Valued.v ((locTwistedNorm σ_loc n A).val 1 0) ≤ WithZero.exp (-1) ∧
      Valued.v ((locTwistedNorm σ_loc n A).val 1 1 - 1) ≤ WithZero.exp (-1) := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa [locTwistedNorm] using hA_up
      · have ih' := ih hm
        rw [locTwistedNorm, Units.val_mul]
        exact mul_upperMod_left ⟨hA_up.1, hA_up.2.2⟩ ⟨fun i j ↦ by
          change Valued.v (σ_loc ((locTwistedNorm σ_loc m A).val i j)) ≤ 1
          rw [hσ_v]; exact ih'.1 i j, by
          change Valued.v (σ_loc ((locTwistedNorm σ_loc m A).val 0 0)) ≤ WithZero.exp (-1)
          rw [hσ_v]; exact ih'.2.1, by
          change Valued.v (σ_loc ((locTwistedNorm σ_loc m A).val 1 0)) ≤ WithZero.exp (-1)
          rw [hσ_v]; exact ih'.2.2.1, by
          change Valued.v (σ_loc ((locTwistedNorm σ_loc m A).val 1 1) - 1) ≤ WithZero.exp (-1)
          rw [← map_one σ_loc, ← map_sub, hσ_v]; exact ih'.2.2.2⟩
  obtain ⟨_, h00, _, h11⟩ := hnorm_up p hp
  have htr_sub : Valued.v ((locTwistedNorm σ_loc p A).val.trace - 1) ≤ WithZero.exp (-1) := by
    rw [Matrix.trace_fin_two, show (locTwistedNorm σ_loc p A).val 0 0 +
      (locTwistedNorm σ_loc p A).val 1 1 - 1 = (locTwistedNorm σ_loc p A).val 0 0 +
      ((locTwistedNorm σ_loc p A).val 1 1 - 1) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le h00 h11)
  have hlt1 : Valued.v ((locTwistedNorm σ_loc p A).val.trace - 1) < 1 :=
    htr_sub.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  intro htr0
  rw [htr0, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt1
  exact lt_irrefl 1 hlt1

lemma map_symm_locMaxCompact_of_bijective {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (e : New.LocField u ≃+* New.LocField w)
    (he : ∀ t, e t = New.locMap (algebraMap F L) hw t)
    {g : GL (Fin 2) (New.LocField w)} (hg : g ∈ locMaxCompact w) :
    Matrix.GeneralLinearGroup.map e.symm.toRingHom g ∈ locMaxCompact u := by
  have hbij : Function.Bijective (New.locMap (algebraMap F L) hw) := by
    rw [show New.locMap (algebraMap F L) hw = e.toRingHom from RingHom.ext fun t ↦ (he t).symm]
    exact e.bijective
  have hv_symm (z : New.LocField w) : Valued.v (e.symm z) = Valued.v z := by
    conv_rhs => rw [← e.apply_symm_apply z, he]
    exact (testFnAux_v_locMap_of_bijective hw hw hbij (e.symm z)).symm
  obtain ⟨hent, hdet⟩ := entries_of_mem_locMaxCompact hg
  refine mem_locMaxCompact_of_entries _ (fun i j ↦ ?_) ?_
  · change Valued.v (e.symm (g.val i j)) ≤ 1; rw [hv_symm]; exact hent i j
  · have hd : (Matrix.GeneralLinearGroup.map e.symm.toRingHom g).val.det = e.symm g.val.det := by
      change (e.symm.toRingHom.mapMatrix g.val).det = _; exact (RingHom.map_det e.symm.toRingHom g.val).symm
    rw [hd, hv_symm, hdet]

lemma list_prod_telescope {G : Type*} [Group G] {p : ℕ} (hp : 0 < p)
    (Y B : Fin p → G) (n : ℕ) (hn : n ≤ p) :
    (List.ofFn fun i : Fin n ↦ (Y ⟨i.1, lt_of_lt_of_le i.2 hn⟩)⁻¹ *
        B ⟨i.1, lt_of_lt_of_le i.2 hn⟩ * Y ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩).prod =
      (Y ⟨0, hp⟩)⁻¹ * (List.ofFn fun i : Fin n ↦ B ⟨i.1, lt_of_lt_of_le i.2 hn⟩).prod *
        Y ⟨n % p, Nat.mod_lt _ hp⟩ := by
  induction n with
  | zero => simp [Nat.zero_mod]
  | succ m ih =>
    have hm : m ≤ p := Nat.le_of_succ_le hn
    have hmod : (⟨m % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) hn⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.lt_succ_self m) hn))
    rw [List.ofFn_succ', List.prod_concat,
      List.ofFn_succ' (f := fun i : Fin (m + 1) ↦ B ⟨i.1, lt_of_lt_of_le i.2 hn⟩),
      List.prod_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih hm, hmod]
    group

end V0TestFnAux
end Lib.HilbertGalois.BaseChange