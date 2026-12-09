module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section GL2DepthMTestFn

omit [IsTotallyReal F] in
lemma v_mat_mul_le {v₀ : New.FinPlace F} {A B : Matrix (Fin 2) (Fin 2) (New.LocField v₀)}
    {r₁ r₂ : WithZero (Multiplicative ℤ)}
    (hA : ∀ i j, Valued.v (A i j) ≤ r₁) (hB : ∀ i j, Valued.v (B i j) ≤ r₂) (i j : Fin 2) :
    Valued.v ((A * B) i j) ≤ r₁ * r₂ := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le Valued.v fun k _ ↦ ?_
  rw [map_mul]
  exact mul_le_mul' (hA i k) (hB k j)

omit [IsTotallyReal F] in
lemma localCongruence_conj_mem (v₀ : New.FinPlace F) (n : ℕ)
    {h : GL (Fin 2) (New.LocField v₀)} (hh : h ∈ New.localIntGL (Fin 2) v₀)
    {k : GL (Fin 2) (New.LocField v₀)} (hk : k ∈ New.localCongruence (Fin 2) v₀ n) :
    h⁻¹ * k * h ∈ New.localCongruence (Fin 2) v₀ n := by
  refine ⟨(New.localIntGL (Fin 2) v₀).mul_mem
    ((New.localIntGL (Fin 2) v₀).mul_mem ((New.localIntGL (Fin 2) v₀).inv_mem hh) hk.1) hh, ?_⟩
  have hsub : (h⁻¹ * k * h).val - 1 = h.inv * (k.val - 1) * h.val := by
    simp only [Units.val_mul]
    calc h.inv * k.val * h.val - 1
        = h.inv * (k.val - 1) * h.val + (h.inv * h.val - 1) := by noncomm_ring
      _ = h.inv * (k.val - 1) * h.val := by rw [h.inv_val, sub_self, add_zero]
  rw [hsub]
  have hh' := (mem_localIntGL_iff v₀ h).mp hh
  intro i j
  have h1 := v_mat_mul_le (A := h.inv) (B := k.val - 1) hh'.2 hk.2
  have h2 := v_mat_mul_le (A := h.inv * (k.val - 1)) (B := h.val) h1 hh'.1 i j
  simpa using h2

omit [IsTotallyReal F] in
lemma H_GL2_conj_mem (v₀ : New.FinPlace F) (m : ℕ)
    {h : GL (Fin 2) (New.LocField v₀)} (hh : h ∈ New.localIntGL (Fin 2) v₀)
    {g : GL (Fin 2) (New.LocField v₀)} (hg : g ∈ H_GL2 v₀ m) :
    h⁻¹ * g * h ∈ H_GL2 v₀ m := by
  obtain ⟨z, k, rfl⟩ := (mem_H_GL2_iff v₀ m g).mp hg
  refine (mem_H_GL2_iff v₀ m _).mpr ⟨z, ⟨h⁻¹ * k.1 * h, localCongruence_conj_mem v₀ (m - 1) hh k.2⟩, ?_⟩
  calc h⁻¹ * (scalarIntGL v₀ z * k.1) * h
      = h⁻¹ * (k.1 * scalarIntGL v₀ z) * h := by rw [scalarIntGL_mem_center]
    _ = h⁻¹ * (k.1 * (scalarIntGL v₀ z * h)) := by simp only [mul_assoc]
    _ = h⁻¹ * (k.1 * (h * scalarIntGL v₀ z)) := by rw [scalarIntGL_mem_center]
    _ = (h⁻¹ * k.1 * h) * scalarIntGL v₀ z := by simp only [mul_assoc]
    _ = scalarIntGL v₀ z * (h⁻¹ * k.1 * h) := by rw [(scalarIntGL_mem_center v₀ z _).symm]

def localIntGLToMat (v₀ : New.FinPlace F) {h : GL (Fin 2) (New.LocField v₀)}
    (hh : h ∈ New.localIntGL (Fin 2) v₀) : GL (Fin 2) (New.LocInt v₀) :=
  let hh' := (mem_localIntGL_iff v₀ h).mp hh
  ⟨Matrix.of fun i j ↦ ⟨h.val i j, New.mem_LocInt.mpr (hh'.1 i j)⟩,
   Matrix.of fun i j ↦ ⟨h.inv i j, New.mem_LocInt.mpr (hh'.2 i j)⟩,
   Matrix.ext fun i j ↦ Subtype.ext (by
     have hij := congrFun (congrFun h.val_inv i) j
     change ∑ k, h.val i k * h.inv k j = ((1 : Matrix (Fin 2) (Fin 2) (New.LocInt v₀)) i j : New.LocField v₀)
     rw [← Matrix.mul_apply]; exact hij.trans (by by_cases h : i = j <;> simp [Matrix.one_apply, h])),
   Matrix.ext fun i j ↦ Subtype.ext (by
     have hij := congrFun (congrFun h.inv_val i) j
     change ∑ k, h.inv i k * h.val k j = ((1 : Matrix (Fin 2) (Fin 2) (New.LocInt v₀)) i j : New.LocField v₀)
     rw [← Matrix.mul_apply]; exact hij.trans (by by_cases h : i = j <;> simp [Matrix.one_apply, h]))⟩

def localIntGLRes (v₀ : New.FinPlace F) {h : GL (Fin 2) (New.LocField v₀)}
    (hh : h ∈ New.localIntGL (Fin 2) v₀) : GL (Fin 2) (New.ResField v₀) :=
  Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v₀)) (localIntGLToMat v₀ hh)

omit [IsTotallyReal F] in
lemma localIntGLRes_mul (v₀ : New.FinPlace F) {h₁ h₂ : GL (Fin 2) (New.LocField v₀)}
    (hh₁ : h₁ ∈ New.localIntGL (Fin 2) v₀) (hh₂ : h₂ ∈ New.localIntGL (Fin 2) v₀) :
    localIntGLRes v₀ ((New.localIntGL (Fin 2) v₀).mul_mem hh₁ hh₂) =
      localIntGLRes v₀ hh₁ * localIntGLRes v₀ hh₂ := by
  ext i j
  simp only [localIntGLRes, localIntGLToMat, Matrix.GeneralLinearGroup.map, Units.val_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  change IsLocalRing.residue (New.LocInt v₀) ⟨h₁.val i 0 * h₂.val 0 j + h₁.val i 1 * h₂.val 1 j, _⟩ =
    IsLocalRing.residue (New.LocInt v₀) ⟨h₁.val i 0, _⟩ * IsLocalRing.residue (New.LocInt v₀) ⟨h₂.val 0 j, _⟩ +
    IsLocalRing.residue (New.LocInt v₀) ⟨h₁.val i 1, _⟩ * IsLocalRing.residue (New.LocInt v₀) ⟨h₂.val 1 j, _⟩
  rw [← map_mul, ← map_mul, ← map_add]; rfl

omit [IsTotallyReal F] in
lemma localIntGLRes_inv (v₀ : New.FinPlace F) {h : GL (Fin 2) (New.LocField v₀)}
    (hh : h ∈ New.localIntGL (Fin 2) v₀) :
    localIntGLRes v₀ ((New.localIntGL (Fin 2) v₀).inv_mem hh) = (localIntGLRes v₀ hh)⁻¹ := by
  ext i j; rfl

omit [IsTotallyReal F] in
lemma localIntGLRes_surj (v₀ : New.FinPlace F) (M : GL (Fin 2) (New.ResField v₀)) :
    ∃ (h : GL (Fin 2) (New.LocField v₀)) (hh : h ∈ New.localIntGL (Fin 2) v₀),
      localIntGLRes v₀ hh = M := by
  let M' : Matrix (Fin 2) (Fin 2) (New.LocInt v₀) :=
    Matrix.of fun i j ↦ (IsLocalRing.residue_surjective (M.val i j)).choose
  have hM' : M'.map (IsLocalRing.residue (New.LocInt v₀)) = M.val :=
    Matrix.ext fun i j ↦ (IsLocalRing.residue_surjective (M.val i j)).choose_spec
  have hdet_res : IsLocalRing.residue (New.LocInt v₀) M'.det = M.val.det := by
    rw [← hM']; exact (RingHom.map_det (IsLocalRing.residue (New.LocInt v₀)) M').symm
  have hdet_ne0 : IsLocalRing.residue (New.LocInt v₀) M'.det ≠ 0 := by
    rw [hdet_res]; exact Units.ne_zero (Matrix.GeneralLinearGroup.det M)
  have hdet1 : Valued.v (M'.det : New.LocField v₀) = 1 :=
    le_antisymm (New.mem_LocInt.mp M'.det.property)
      (not_lt.mp fun hlt ↦ hdet_ne0 ((residue_eq_zero_iff_v_lt_one M'.det).mpr hlt))
  have hdet_ne : (M'.det : New.LocField v₀) ≠ 0 := Valued.v.ne_zero_iff.mp (hdet1 ▸ one_ne_zero)
  let MK : Matrix (Fin 2) (Fin 2) (New.LocField v₀) :=
    M'.map (algebraMap (New.LocInt v₀) (New.LocField v₀))
  have hMK_det : MK.det = (M'.det : New.LocField v₀) := by
    simpa [MK] using (RingHom.map_det (algebraMap (New.LocInt v₀) (New.LocField v₀)) M').symm
  let h : GL (Fin 2) (New.LocField v₀) :=
    Matrix.GeneralLinearGroup.mk'' MK (isUnit_iff_ne_zero.mpr (hMK_det ▸ hdet_ne))
  have hh : h ∈ New.localIntGL (Fin 2) v₀ := by
    rw [mem_localIntGL_iff]
    refine ⟨fun i j ↦ New.mem_LocInt.mp (M' i j).property, fun i j ↦ ?_⟩
    have hinv : h.inv = MK.det⁻¹ • MK.adjugate := by
      change MK⁻¹ = _; exact Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hMK_det ▸ hdet_ne), one_smul])
    rw [hinv, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hMK_det, hdet1, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, MK] <;>
      exact New.mem_LocInt.mp (M' _ _).property
  refine ⟨h, hh, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  change IsLocalRing.residue (New.LocInt v₀) ⟨MK i j, _⟩ = M.val i j
  have heq : (⟨MK i j, New.mem_LocInt.mp ((mem_localIntGL_iff v₀ h).mp hh |>.1 i j)⟩ : New.LocInt v₀) = M' i j :=
    Subtype.ext rfl
  rw [heq]
  exact congrFun (congrFun hM' i) j

def congrShiftMat (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (k : New.localCongruence (Fin 2) v₀ (m - 1)) : Matrix (Fin 2) (Fin 2) (New.LocInt v₀) :=
  Matrix.of fun i j ↦ ⟨((k.1.val - 1) i j) / (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ), by
    rw [New.mem_LocInt, map_div₀, v_varpi_zpow, div_le_one₀ WithZero.exp_pos]
    have hk := k.2.2 i j
    rwa [show ((m - 1).succ : ℤ) = (m : ℤ) by omega] at hk⟩

def resMatOfCongr (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (k : New.localCongruence (Fin 2) v₀ (m - 1)) : Matrix (Fin 2) (Fin 2) (New.ResField v₀) :=
  (congrShiftMat v₀ m hm k).map (IsLocalRing.residue (New.LocInt v₀))

omit [IsTotallyReal F] in
lemma resMatOfCongr_one (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m) :
    resMatOfCongr v₀ m hm 1 = 0 := by
  ext i j
  change IsLocalRing.residue (New.LocInt v₀) (congrShiftMat v₀ m hm 1 i j) = 0
  have h0 : congrShiftMat v₀ m hm 1 i j = 0 := Subtype.ext (by simp [congrShiftMat])
  rw [h0, map_zero]

omit [IsTotallyReal F] in
lemma resMatOfCongr_mul (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (k₁ k₂ : New.localCongruence (Fin 2) v₀ (m - 1)) :
    resMatOfCongr v₀ m hm (k₁ * k₂) = resMatOfCongr v₀ m hm k₁ + resMatOfCongr v₀ m hm k₂ := by
  ext i j
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖm : ϖ ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  let err : New.LocInt v₀ :=
    ⟨(((k₁.1.val - 1) * (k₂.1.val - 1)) i j) / ϖ ^ (m : ℤ), by
      rw [New.mem_LocInt, map_div₀, v_varpi_zpow, div_le_one₀ WithZero.exp_pos]
      have h1 : ∀ a b, Valued.v ((k₁.1.val - 1) a b) ≤ WithZero.exp (-(m : ℤ)) := fun a b ↦ by
        have := k₁.2.2 a b; rwa [show ((m - 1).succ : ℤ) = (m : ℤ) by omega] at this
      have h2 : ∀ a b, Valued.v ((k₂.1.val - 1) a b) ≤ WithZero.exp (-(m : ℤ)) := fun a b ↦ by
        have := k₂.2.2 a b; rwa [show ((m - 1).succ : ℤ) = (m : ℤ) by omega] at this
      exact (v_mat_mul_le h1 h2 i j).trans (by
        rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega)⟩
  have herr0 : IsLocalRing.residue (New.LocInt v₀) err = 0 := by
    rw [residue_eq_zero_iff_v_lt_one]
    change Valued.v ((((k₁.1.val - 1) * (k₂.1.val - 1)) i j) / ϖ ^ (m : ℤ)) < 1
    rw [map_div₀, v_varpi_zpow]
    have h1 : ∀ a b, Valued.v ((k₁.1.val - 1) a b) ≤ WithZero.exp (-(m : ℤ)) := fun a b ↦ by
      have := k₁.2.2 a b; rwa [show ((m - 1).succ : ℤ) = (m : ℤ) by omega] at this
    have h2 : ∀ a b, Valued.v ((k₂.1.val - 1) a b) ≤ WithZero.exp (-(m : ℤ)) := fun a b ↦ by
      have := k₂.2.2 a b; rwa [show ((m - 1).succ : ℤ) = (m : ℤ) by omega] at this
    have hm2 := v_mat_mul_le h1 h2 i j
    calc Valued.v (((k₁.1.val - 1) * (k₂.1.val - 1)) i j) / WithZero.exp (-(m : ℤ))
        ≤ (WithZero.exp (-(m : ℤ)) * WithZero.exp (-(m : ℤ))) / WithZero.exp (-(m : ℤ)) :=
          div_le_div_of_nonneg_right hm2 zero_le
      _ = WithZero.exp (-(m : ℤ)) := mul_div_cancel_right₀ _ (WithZero.exp_pos).ne'
      _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
  have hsum : congrShiftMat v₀ m hm (k₁ * k₂) i j =
      congrShiftMat v₀ m hm k₁ i j + congrShiftMat v₀ m hm k₂ i j + err := by
    ext1
    change (((k₁.1.val * k₂.1.val - 1) i j) / ϖ ^ (m : ℤ)) =
      ((k₁.1.val - 1) i j) / ϖ ^ (m : ℤ) + ((k₂.1.val - 1) i j) / ϖ ^ (m : ℤ) +
        (((k₁.1.val - 1) * (k₂.1.val - 1)) i j) / ϖ ^ (m : ℤ)
    have hmat : k₁.1.val * k₂.1.val - 1 =
        (k₁.1.val - 1) + (k₂.1.val - 1) + (k₁.1.val - 1) * (k₂.1.val - 1) := by noncomm_ring
    rw [hmat, Matrix.add_apply, Matrix.add_apply]
    field_simp [hϖm]
  simp only [resMatOfCongr, Matrix.map_apply, Matrix.add_apply, hsum, map_add, herr0, add_zero]

omit [IsTotallyReal F] in
lemma resMatOfCongr_conj (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    {h : GL (Fin 2) (New.LocField v₀)} (hh : h ∈ New.localIntGL (Fin 2) v₀)
    (k : New.localCongruence (Fin 2) v₀ (m - 1)) :
    resMatOfCongr v₀ m hm ⟨h⁻¹ * k.1 * h, localCongruence_conj_mem v₀ (m - 1) hh k.2⟩ =
      (localIntGLRes v₀ hh)⁻¹.val * resMatOfCongr v₀ m hm k * (localIntGLRes v₀ hh).val := by
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖm : ϖ ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  have hmat : congrShiftMat v₀ m hm ⟨h⁻¹ * k.1 * h, localCongruence_conj_mem v₀ (m - 1) hh k.2⟩ =
      (localIntGLToMat v₀ hh).inv * congrShiftMat v₀ m hm k * (localIntGLToMat v₀ hh).val := by
    refine Matrix.ext fun i j ↦ Subtype.ext ?_
    have hsub : (h⁻¹ * k.1 * h).val - 1 = h.inv * (k.1.val - 1) * h.val := by
      simp only [Units.val_mul]
      calc h.inv * k.1.val * h.val - 1
          = h.inv * (k.1.val - 1) * h.val + (h.inv * h.val - 1) := by noncomm_ring
        _ = h.inv * (k.1.val - 1) * h.val := by rw [h.inv_val, sub_self, add_zero]
    have hlhs : ((congrShiftMat v₀ m hm ⟨h⁻¹ * k.1 * h, localCongruence_conj_mem v₀ (m - 1) hh k.2⟩ i j : New.LocInt v₀) :
        New.LocField v₀) = ((h⁻¹ * k.1 * h).val - 1) i j / ϖ ^ (m : ℤ) := rfl
    have hrhs : (((((localIntGLToMat v₀ hh).inv * congrShiftMat v₀ m hm k *
        (localIntGLToMat v₀ hh).val) i j : New.LocInt v₀) : New.LocField v₀)) =
        ∑ a, (∑ b, h.inv i b * (((k.1.val - 1) b a) / ϖ ^ (m : ℤ))) * h.val a j := by
      simp only [congrShiftMat, localIntGLToMat, Matrix.mul_apply, Matrix.of_apply]
      push_cast; rfl
    rw [hlhs, hrhs, hsub, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_div, Finset.sum_mul, mul_div_assoc', mul_assoc]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [resMatOfCongr, hmat, Matrix.map_mul, Matrix.map_mul]
  rfl

omit [IsTotallyReal F] in
lemma localCongruence_antitone (v₀ : New.FinPlace F) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    New.localCongruence (Fin 2) v₀ n₂ ≤ New.localCongruence (Fin 2) v₀ n₁ := fun _ hg ↦
  ⟨hg.1, fun a b ↦ (hg.2 a b).trans (WithZero.exp_le_exp.mpr (by omega))⟩

omit [IsTotallyReal F] in
lemma resMatOfCongr_eq_zero_of_succ (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (k : New.localCongruence (Fin 2) v₀ m) :
    resMatOfCongr v₀ m hm ⟨k.1, localCongruence_antitone v₀ (by omega : m - 1 ≤ m) k.2⟩ = 0 := by
  ext i j
  simp only [resMatOfCongr, Matrix.map_apply, Matrix.zero_apply]
  rw [residue_eq_zero_iff_v_lt_one]
  change Valued.v (((k.1.val - 1) i j) / (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ)) < 1
  rw [map_div₀, v_varpi_zpow]
  have hk := k.2.2 i j
  calc Valued.v ((k.1.val - 1) i j) / WithZero.exp (-(m : ℤ))
      ≤ WithZero.exp (-((m.succ : ℕ) : ℤ)) / WithZero.exp (-(m : ℤ)) :=
        div_le_div_of_nonneg_right hk zero_le
    _ = WithZero.exp (-1) := by
        rw [div_eq_mul_inv, WithZero.inv_exp, ← WithZero.exp_add]; congr 1; omega
    _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)

omit [IsTotallyReal F] in
lemma resMatOfCongr_surj (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (X : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) :
    ∃ k : New.localCongruence (Fin 2) v₀ (m - 1), resMatOfCongr v₀ m hm k = X := by
  obtain ⟨X', hX'⟩ : ∃ X' : Matrix (Fin 2) (Fin 2) (New.LocInt v₀),
      X'.map (IsLocalRing.residue (New.LocInt v₀)) = X :=
    ⟨Matrix.of fun i j ↦ (IsLocalRing.residue_surjective (X i j)).choose,
      Matrix.ext fun i j ↦ (IsLocalRing.residue_surjective (X i j)).choose_spec⟩
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖm : ϖ ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  let M : Matrix (Fin 2) (Fin 2) (New.LocField v₀) :=
    1 + ϖ ^ (m : ℤ) • X'.map (algebraMap (New.LocInt v₀) (New.LocField v₀))
  have hM_sub (i j : Fin 2) : Valued.v ((M - 1) i j) ≤ WithZero.exp (-(m : ℤ)) := by
    have hsub : (M - 1) i j = ϖ ^ (m : ℤ) * ((X' i j : New.LocInt v₀) : New.LocField v₀) := by
      change (1 + ϖ ^ (m : ℤ) • X'.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) - 1) i j = _
      rw [add_sub_cancel_left]; simp
    rw [hsub, map_mul, v_varpi_zpow]
    exact mul_le_of_le_one_right zero_le (New.mem_LocInt.mp (X' i j).property)
  have hM_int (i j : Fin 2) : Valued.v (M i j) ≤ 1 := by
    rw [show M i j = (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) i j + (M - 1) i j by simp]
    refine Valued.v.map_add_le ?_ ((hM_sub i j).trans (WithZero.exp_le_one_iff.mpr (by omega)))
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hdet_lt : Valued.v (M.det - 1) < 1 := by
    have hdet_eq : M.det - 1 = (M 0 0 - 1) + (M 1 1 - 1) + (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 := by
      rw [Matrix.det_fin_two]; ring
    rw [hdet_eq]
    have hlt : WithZero.exp (-(m : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
    have hlt2 : WithZero.exp (-(m : ℤ)) * WithZero.exp (-(m : ℤ)) < 1 :=
      (mul_le_of_le_one_right zero_le hlt.le).trans_lt hlt
    refine Valued.v.map_sub_lt (Valued.v.map_add_lt (Valued.v.map_add_lt ?_ ?_) ?_) ?_
    · exact (hM_sub 0 0).trans_lt hlt
    · exact (hM_sub 1 1).trans_lt hlt
    · rw [map_mul]; exact (mul_le_mul' (hM_sub 0 0) (hM_sub 1 1)).trans_lt hlt2
    · rw [map_mul]
      have h01 : Valued.v (M 0 1) ≤ WithZero.exp (-(m : ℤ)) := by simpa using hM_sub 0 1
      have h10 : Valued.v (M 1 0) ≤ WithZero.exp (-(m : ℤ)) := by simpa using hM_sub 1 0
      exact (mul_le_mul' h01 h10).trans_lt hlt2
  have hdet1 : Valued.v M.det = 1 := v_eq_one_of_v_sub_one_lt_one hdet_lt
  have hdet0 : M.det ≠ 0 := Valued.v.ne_zero_iff.mp (hdet1 ▸ one_ne_zero)
  let g : GL (Fin 2) (New.LocField v₀) := Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hdet0)
  have hg_inv (i j : Fin 2) : Valued.v (g.inv i j) ≤ 1 := by
    have hginv : g.inv = M.det⁻¹ • M.adjugate := by
      change M⁻¹ = _; exact Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet0, one_smul])
    rw [hginv, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hdet1, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> exact hM_int _ _
  have hg_mem : g ∈ New.localCongruence (Fin 2) v₀ (m - 1) := by
    refine ⟨(mem_localIntGL_iff v₀ g).mpr ⟨hM_int, hg_inv⟩, fun i j ↦ ?_⟩
    rw [show ((m - 1).succ : ℤ) = (m : ℤ) by omega]
    exact hM_sub i j
  refine ⟨⟨g, hg_mem⟩, ?_⟩
  rw [← hX']
  refine Matrix.ext fun i j ↦ ?_
  change IsLocalRing.residue (New.LocInt v₀) (congrShiftMat v₀ m hm ⟨g, hg_mem⟩ i j) =
    IsLocalRing.residue (New.LocInt v₀) (X' i j)
  congr 1; apply Subtype.ext
  change ((M - 1) i j) / ϖ ^ (m : ℤ) = ((X' i j : New.LocInt v₀) : New.LocField v₀)
  have hsub : (M - 1) i j = ϖ ^ (m : ℤ) * ((X' i j : New.LocInt v₀) : New.LocField v₀) := by
    change (1 + ϖ ^ (m : ℤ) • X'.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) - 1) i j = _
    rw [add_sub_cancel_left]; simp
  rw [hsub, mul_div_cancel_left₀ _ hϖm]

omit [IsTotallyReal F] in
lemma psiGL2_wellDef (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀)} (hB : B.trace = 1)
    {z₁ z₂ : (New.LocInt v₀)ˣ} {k₁ k₂ : New.localCongruence (Fin 2) v₀ (m - 1)}
    (heq : scalarIntGL v₀ z₁ * k₁.1 = scalarIntGL v₀ z₂ * k₂.1) :
    ω z₁ * (u (B * resMatOfCongr v₀ m hm k₁).trace).toMul =
      ω z₂ * (u (B * resMatOfCongr v₀ m hm k₂).trace).toMul := by
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖm : ϖ ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  let z : (New.LocInt v₀)ˣ := z₂⁻¹ * z₁
  have hzk : scalarIntGL v₀ z = k₂.1 * k₁.1⁻¹ := by
    rw [show z = z₂⁻¹ * z₁ from rfl, map_mul, map_inv]
    calc (scalarIntGL v₀ z₂)⁻¹ * scalarIntGL v₀ z₁
        = (scalarIntGL v₀ z₂)⁻¹ * (scalarIntGL v₀ z₁ * k₁.1) * k₁.1⁻¹ := by group
      _ = (scalarIntGL v₀ z₂)⁻¹ * (scalarIntGL v₀ z₂ * k₂.1) * k₁.1⁻¹ := by rw [heq]
      _ = k₂.1 * k₁.1⁻¹ := by group
  have hzk_mem : scalarIntGL v₀ z ∈ New.localCongruence (Fin 2) v₀ (m - 1) := by
    rw [hzk]; exact (New.localCongruence (Fin 2) v₀ (m - 1)).mul_mem k₂.2 ((New.localCongruence (Fin 2) v₀ (m - 1)).inv_mem k₁.2)
  have hz_val : Valued.v ((z : New.LocField v₀) - 1) ≤ WithZero.exp (-(m : ℤ)) := by
    have h00 := hzk_mem.2 0 0
    rwa [show ((m - 1).succ : ℤ) = (m : ℤ) by omega] at h00
  let t : New.LocInt v₀ := ⟨((z : New.LocField v₀) - 1) / ϖ ^ (m : ℤ), by
    rw [New.mem_LocInt, map_div₀, v_varpi_zpow, div_le_one₀ WithZero.exp_pos]
    exact hz_val⟩
  have hzt : (z : New.LocField v₀) = 1 + ϖ ^ (m : ℤ) * t := by
    change (z : New.LocField v₀) = 1 + ϖ ^ (m : ℤ) * (((z : New.LocField v₀) - 1) / ϖ ^ (m : ℤ))
    field_simp [hϖm]; ring
  have hωz : ω z = (u (IsLocalRing.residue (New.LocInt v₀) t)).toMul := (hu t z hzt).symm
  have hres_z : resMatOfCongr v₀ m hm ⟨scalarIntGL v₀ z, hzk_mem⟩ =
      (IsLocalRing.residue (New.LocInt v₀) t) • 1 := by
    ext i j
    simp only [resMatOfCongr, congrShiftMat, Matrix.map_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hsub : ((scalarIntGL v₀ z).val - 1) i i = ϖ ^ (m : ℤ) * t := by
        simp [scalarIntGL, locIntToFieldHom, Matrix.GeneralLinearGroup.coe_scalar, hzt]
      simp only [↓reduceIte, mul_one]
      congr 1; apply Subtype.ext
      change ((scalarIntGL v₀ z).val - 1) i i / ϖ ^ (m : ℤ) = (t : New.LocField v₀)
      rw [hsub, mul_div_cancel_left₀ _ hϖm]
    · have hsub : ((scalarIntGL v₀ z).val - 1) i j = 0 := by
        simp [scalarIntGL, locIntToFieldHom, Matrix.GeneralLinearGroup.coe_scalar, hij]
      have h0 : (⟨((scalarIntGL v₀ z).val - 1) i j / ϖ ^ (m : ℤ), by
          rw [New.mem_LocInt, map_div₀, v_varpi_zpow, div_le_one₀ WithZero.exp_pos]
          have hmem := hzk_mem.2 i j
          rwa [show ((m - 1).succ : ℤ) = (m : ℤ) by omega] at hmem⟩ : New.LocInt v₀) = 0 := by
        apply Subtype.ext; simp [hsub]
      rw [h0, map_zero, ite_eq_right (fun h ↦ absurd h hij), mul_zero]
  have hk2_eq : k₂ = ⟨scalarIntGL v₀ z, hzk_mem⟩ * k₁ := by
    apply Subtype.ext; change k₂.1 = scalarIntGL v₀ z * k₁.1; rw [hzk]; group
  have hres2 : resMatOfCongr v₀ m hm k₂ =
      (IsLocalRing.residue (New.LocInt v₀) t) • 1 + resMatOfCongr v₀ m hm k₁ := by
    rw [hk2_eq, resMatOfCongr_mul, hres_z]
  have htr : (B * resMatOfCongr v₀ m hm k₂).trace =
      IsLocalRing.residue (New.LocInt v₀) t + (B * resMatOfCongr v₀ m hm k₁).trace := by
    rw [hres2, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, hB, smul_eq_mul, mul_one]
  have hz12 : z₁ = z₂ * z := by simp [z]
  rw [hz12, map_mul, hωz, htr, map_add, toMul_add]
  group

end GL2DepthMTestFn

end Lib.HilbertGalois.LDM
