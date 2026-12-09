module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Centralizer commutativity and global `MulEquiv` for matching elements

Provides:
- `quat_comm_eq_lin_comb`, `mat_comm_eq_lin_comb`, `quat_lin_comb_unique`, `mat_lin_comb_unique`,
- `elemCentralizerCommGroup`, `matCentralizerCommGroup`, `localQuatCentralizerCommGroup`,
- `quatCentralizerIso`, `quatCentralizerIso_apply_lin`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F]

/-- Any quaternion commuting with a non-central `δ` over a field `K` (`CharZero K`) is a `K`-linear
combination `a • 1 + b • δ`. -/
lemma quat_comm_eq_lin_comb {K : Type*} [Field K] [CharZero K] {c₁ c₂ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {δ x : ℍ[K, c₁, c₂]}
    (hnc : δ.imI ≠ 0 ∨ δ.imJ ≠ 0 ∨ δ.imK ≠ 0) (hcomm : x * δ = δ * x) :
    ∃ a b : K, x = a • (1 : ℍ[K, c₁, c₂]) + b • δ := by
  let δ₀ : ℍ[K, c₁, c₂] := δ - δ.re • 1
  let x₀ : ℍ[K, c₁, c₂] := x - x.re • 1
  have hcm : x₀ * δ₀ = δ₀ * x₀ := by
    simp only [x₀, δ₀, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, smul_sub, smul_smul, hcomm]
    simp only [mul_comm δ.re x.re]; abel
  have hci := congrArg QuaternionAlgebra.imI hcm
  have hcj := congrArg QuaternionAlgebra.imJ hcm
  have hck := congrArg QuaternionAlgebra.imK hcm
  simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hci hcj hck
  rw [show δ₀.re = 0 by simp [δ₀], show x₀.re = 0 by simp [x₀]] at hci hcj hck
  have hij : x₀.imI * δ₀.imJ = x₀.imJ * δ₀.imI := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination hck : (2 : K) * (x₀.imI * δ₀.imJ - x₀.imJ * δ₀.imI) = 0)).resolve_left two_ne_zero)
  have hik : x₀.imI * δ₀.imK = x₀.imK * δ₀.imI := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination hcj : (2 : K) * c₁ * (x₀.imI * δ₀.imK - x₀.imK * δ₀.imI) = 0)).resolve_left
    (mul_ne_zero two_ne_zero hc₁))
  have hjk : x₀.imJ * δ₀.imK = x₀.imK * δ₀.imJ := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -hci : (2 : K) * c₂ * (x₀.imJ * δ₀.imK - x₀.imK * δ₀.imJ) = 0)).resolve_left
    (mul_ne_zero two_ne_zero hc₂))
  have hne : δ₀.imI ≠ 0 ∨ δ₀.imJ ≠ 0 ∨ δ₀.imK ≠ 0 := by simpa [δ₀] using hnc
  have hex : ∃ b : K, x₀ = b • δ₀ := by
    rcases hne with hi | hj | hk
    · exact ⟨x₀.imI / δ₀.imI, QuaternionAlgebra.ext (by simp [x₀, δ₀]) (by simp [div_mul_cancel₀ _ hi])
        (by simp; field_simp [hi]; exact hij.symm) (by simp; field_simp [hi]; exact hik.symm)⟩
    · exact ⟨x₀.imJ / δ₀.imJ, QuaternionAlgebra.ext (by simp [x₀, δ₀]) (by simp; field_simp [hj]; exact hij)
        (by simp [div_mul_cancel₀ _ hj]) (by simp; field_simp [hj]; exact hjk.symm)⟩
    · exact ⟨x₀.imK / δ₀.imK, QuaternionAlgebra.ext (by simp [x₀, δ₀]) (by simp; field_simp [hk]; exact hik)
        (by simp; field_simp [hk]; exact hjk) (by simp [div_mul_cancel₀ _ hk])⟩
  obtain ⟨b, hb⟩ := hex
  refine ⟨x.re - b * δ.re, b, ?_⟩
  rw [show x = x.re • 1 + x₀ by ext <;> simp [x₀], hb]
  ext <;> simp [δ₀]

/-- Any `2 × 2` matrix commuting with a non-scalar matrix `M` over a field `K` is `a • 1 + b • M`. -/
lemma mat_comm_eq_lin_comb {K : Type*} [Field K] {M X : Matrix (Fin 2) (Fin 2) K}
    (hnc : ¬ ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K)) (hcomm : X * M = M * X) :
    ∃ a b : K, X = a • (1 : Matrix (Fin 2) (Fin 2) K) + b • M := by
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  have h10 := congrFun (congrFun hcomm 1) 0
  have h11 := congrFun (congrFun hcomm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hm01 : M 0 1 ≠ 0
  · refine ⟨X 0 0 - (X 0 1 / M 0 1) * M 0 0, X 0 1 / M 0 1, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      mul_one, mul_zero, zero_add]
    · ring
    · field_simp [hm01]
    · field_simp [hm01]; linear_combination -h00
    · field_simp [hm01]; linear_combination -h01
  · push Not at hm01
    by_cases hm10 : M 1 0 ≠ 0
    · refine ⟨X 0 0 - (X 1 0 / M 1 0) * M 0 0, X 1 0 / M 1 0, Matrix.ext fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        mul_one, mul_zero, zero_add]
      · ring
      · field_simp [hm10]; linear_combination h00
      · field_simp [hm10]
      · field_simp [hm10]; linear_combination h10
    · push Not at hm10
      have hdiag : M 0 0 ≠ M 1 1 := fun heq ↦ hnc ⟨M 0 0, Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [hm01, hm10, heq]⟩
      have hsub : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr hdiag
      have hx01 : X 0 1 = 0 := (mul_eq_zero.mp (by rw [hm01] at h01; linear_combination -h01 :
        X 0 1 * (M 0 0 - M 1 1) = 0)).resolve_right hsub
      have hx10 : X 1 0 = 0 := (mul_eq_zero.mp (by rw [hm10] at h10; linear_combination h10 :
        X 1 0 * (M 0 0 - M 1 1) = 0)).resolve_right hsub
      refine ⟨X 0 0 - ((X 0 0 - X 1 1) / (M 0 0 - M 1 1)) * M 0 0,
        (X 0 0 - X 1 1) / (M 0 0 - M 1 1), Matrix.ext fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        mul_one, mul_zero, zero_add, hm01, hm10, hx01, hx10]
      · ring
      · field_simp [hsub]; ring

lemma quat_not_center_im_ne {D : QuatAlg F} {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits) :
    δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0 := by
  by_contra! h
  exact hnc ⟨Units.mk0 δ.val.re fun hr ↦ δ.ne_zero (QuaternionAlgebra.ext hr h.1 h.2.1 h.2.2),
    Units.ext (QuaternionAlgebra.ext rfl h.1.symm h.2.1.symm h.2.2.symm)⟩

lemma quat_lin_comb_unique {K : Type*} [Field K] {c₁ c₂ : K} {δ : ℍ[K, c₁, c₂]}
    (hnc : δ.imI ≠ 0 ∨ δ.imJ ≠ 0 ∨ δ.imK ≠ 0) {a₁ b₁ a₂ b₂ : K}
    (h : a₁ • (1 : ℍ[K, c₁, c₂]) + b₁ • δ = a₂ • (1 : ℍ[K, c₁, c₂]) + b₂ • δ) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    rcases hnc with hi | hj | hk
    · exact mul_right_cancel₀ hi (by simpa using congrArg QuaternionAlgebra.imI h)
    · exact mul_right_cancel₀ hj (by simpa using congrArg QuaternionAlgebra.imJ h)
    · exact mul_right_cancel₀ hk (by simpa using congrArg QuaternionAlgebra.imK h)
  have ha : a₁ = a₂ := by
    have hre := congrArg QuaternionAlgebra.re h
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one,
      smul_eq_mul, mul_one, hb] at hre
    exact add_right_cancel hre
  exact ⟨ha, hb⟩

lemma mat_lin_comb_unique {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (hnc : ¬ ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K)) {a₁ b₁ a₂ b₂ : K}
    (h : a₁ • (1 : Matrix (Fin 2) (Fin 2) K) + b₁ • M = a₂ • (1 : Matrix (Fin 2) (Fin 2) K) + b₂ • M) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsub : (b₁ - b₂) • M = (a₂ - a₁) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j; have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linear_combination hij
  have hb : b₁ = b₂ := by
    by_contra hne
    have hne' : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    refine hnc ⟨(a₂ - a₁) / (b₁ - b₂), ?_⟩
    calc M = (b₁ - b₂)⁻¹ • ((b₁ - b₂) • M) := by rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
      _ = ((a₂ - a₁) / (b₁ - b₂)) • 1 := by rw [hsub, smul_smul, div_eq_inv_mul]
  have ha : a₁ = a₂ := by
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hb] at h00
    exact add_right_cancel h00
  exact ⟨ha, hb⟩

private lemma lin_comb_mul_comm {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (a₁ b₁ a₂ b₂ : K) (δ : A) :
    (a₁ • (1 : A) + b₁ • δ) * (a₂ • (1 : A) + b₂ • δ) =
      (a₂ • (1 : A) + b₂ • δ) * (a₁ • (1 : A) + b₁ • δ) := by
  simp only [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
    mul_one, smul_smul]
  rw [mul_comm a₁ a₂, mul_comm a₁ b₂, mul_comm b₁ a₂, mul_comm b₁ b₂]; abel

/-- Commutative group instance on `elemCentralizer δ` for non-central `δ : D.Carrierˣ`. -/
@[instance_reducible]
def elemCentralizerCommGroup [CharZero F] {D : QuatAlg F} {δ : D.Carrierˣ}
    (hnc : δ ∉ D.centerUnits) : CommGroup (elemCentralizer δ) where
  mul_comm x y := Subtype.ext <| Units.ext <| by
    obtain ⟨a₁, b₁, hx⟩ := quat_comm_eq_lin_comb D.ha D.hb (quat_not_center_im_ne hnc) (congrArg Units.val x.2)
    obtain ⟨a₂, b₂, hy⟩ := quat_comm_eq_lin_comb D.ha D.hb (quat_not_center_im_ne hnc) (congrArg Units.val y.2)
    change x.1.1 * y.1.1 = y.1.1 * x.1.1
    rw [hx, hy]; exact lin_comb_mul_comm a₁ b₁ a₂ b₂ δ.1

/-- Commutative group instance on `Subgroup.centralizer {γ}` for non-scalar `γ : GL (Fin 2) K`. -/
@[instance_reducible]
def matCentralizerCommGroup {K : Type*} [Field K] {γ : GL (Fin 2) K}
    (hnc : ¬ ∃ c : K, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    CommGroup (Subgroup.centralizer ({γ} : Set (GL (Fin 2) K))) where
  mul_comm x y := Subtype.ext <| Units.ext <| by
    obtain ⟨a₁, b₁, hx⟩ := mat_comm_eq_lin_comb hnc
      (congrArg Units.val ((Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm))
    obtain ⟨a₂, b₂, hy⟩ := mat_comm_eq_lin_comb hnc
      (congrArg Units.val ((Subgroup.mem_centralizer_iff.mp y.2 γ rfl).symm))
    change x.1.val * y.1.val = y.1.val * x.1.val
    rw [hx, hy]; exact lin_comb_mul_comm a₁ b₁ a₂ b₂ γ.val

/-- Commutative group instance on `Subgroup.centralizer {δ}` in `(D.atFinPlace v)ˣ` for non-central `δ`. -/
@[instance_reducible]
def localQuatCentralizerCommGroup [NumberField F] {D : QuatAlg F} {v : New.FinPlace F}
    {δ : (D.atFinPlace v)ˣ} (hnc : δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0) :
    CommGroup (Subgroup.centralizer ({δ} : Set (D.atFinPlace v)ˣ)) where
  mul_comm x y := Subtype.ext <| Units.ext <| by
    have ha : algebraMap F (New.LocField v) D.a ≠ 0 := (map_ne_zero _).mpr D.ha
    have hb : algebraMap F (New.LocField v) D.b ≠ 0 := (map_ne_zero _).mpr D.hb
    obtain ⟨a₁, b₁, hx⟩ := quat_comm_eq_lin_comb ha hb hnc
      (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 δ rfl).symm)
    obtain ⟨a₂, b₂, hy⟩ := quat_comm_eq_lin_comb ha hb hnc
      (congrArg Units.val (Subgroup.mem_centralizer_iff.mp y.2 δ rfl).symm)
    change x.1.val * y.1.val = y.1.val * x.1.val
    rw [hx, hy]; exact lin_comb_mul_comm a₁ b₁ a₂ b₂ δ.val

lemma quat_sq_eq {K : Type*} [Field K] {c₁ c₂ : K} (q : ℍ[K, c₁, c₂]) :
    q * q = quatTrd q • q - quatNrd q • (1 : ℍ[K, c₁, c₂]) := by
  ext <;> simp [quatTrd, quatNrd] <;> ring

lemma mat_sq_eq {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) :
    M * M = Matrix.trace M • M - M.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- Canonical `MulEquiv` `elemCentralizer δ₁ ≃* elemCentralizer δ₂` sending `a • 1 + b • δ₁ ↦ a • 1 + b • δ₂`. -/
def quatCentralizerIso [CharZero F] {D₁ D₂ : QuatAlg F} {δ₁ : D₁.Carrierˣ} {δ₂ : D₂.Carrierˣ}
    (hnc₁ : δ₁ ∉ D₁.centerUnits) (hnc₂ : δ₂ ∉ D₂.centerUnits)
    (htr : D₁.trd δ₁.val = D₂.trd δ₂.val) (hnrd : D₁.nrd δ₁.val = D₂.nrd δ₂.val) :
    elemCentralizer δ₁ ≃* elemCentralizer δ₂ := by
  have him₁ := quat_not_center_im_ne hnc₁
  have him₂ := quat_not_center_im_ne hnc₂
  have hmul_ab {D : QuatAlg F} {δ : D.Carrierˣ} (a₁ b₁ a₂ b₂ : F) :
      (a₁ • (1 : D.Carrier) + b₁ • δ.val) * (a₂ • (1 : D.Carrier) + b₂ • δ.val) =
        (a₁ * a₂ - b₁ * b₂ * D.nrd δ.val) • (1 : D.Carrier) +
        (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * D.trd δ.val) • δ.val := by
    have hsq : δ.val * δ.val = D.trd δ.val • δ.val - D.nrd δ.val • (1 : D.Carrier) := quat_sq_eq δ.val
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
      hsq, smul_sub, smul_smul]
    ext <;> simp <;> ring
  have hcomm_ab {D : QuatAlg F} {δ : D.Carrierˣ} (a b : F) :
      (a • (1 : D.Carrier) + b • δ.val) * δ.val = δ.val * (a • (1 : D.Carrier) + b • δ.val) := by
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
  let mkUnit {D₁ D₂ : QuatAlg F} {δ₁ : D₁.Carrierˣ} {δ₂ : D₂.Carrierˣ}
      (hi₁ : δ₁.val.imI ≠ 0 ∨ δ₁.val.imJ ≠ 0 ∨ δ₁.val.imK ≠ 0)
      (ht : D₁.trd δ₁.val = D₂.trd δ₂.val) (hn : D₁.nrd δ₁.val = D₂.nrd δ₂.val)
      (x : elemCentralizer δ₁) : elemCentralizer δ₂ :=
    let hx := quat_comm_eq_lin_comb D₁.ha D₁.hb hi₁ (congrArg Units.val x.2)
    let hxi := quat_comm_eq_lin_comb D₁.ha D₁.hb hi₁ (congrArg Units.val ((elemCentralizer δ₁).inv_mem x.2))
    let a := hx.choose; let b := hx.choose_spec.choose
    let c := hxi.choose; let d := hxi.choose_spec.choose
    have h1 : a • (1 : D₁.Carrier) + b • δ₁.val = x.1.val := hx.choose_spec.choose_spec.symm
    have h2 : c • (1 : D₁.Carrier) + d • δ₁.val = x.1.inv := hxi.choose_spec.choose_spec.symm
    have h12 : (a * c - b * d * D₁.nrd δ₁.val) = 1 ∧ (a * d + b * c + b * d * D₁.trd δ₁.val) = 0 :=
      quat_lin_comb_unique hi₁ (by rw [← hmul_ab, h1, h2, x.1.val_inv]; simp)
    have h21 : (c * a - d * b * D₁.nrd δ₁.val) = 1 ∧ (c * b + d * a + d * b * D₁.trd δ₁.val) = 0 :=
      quat_lin_comb_unique hi₁ (by rw [← hmul_ab, h2, h1, x.1.inv_val]; simp)
    ⟨⟨a • 1 + b • δ₂.val, c • 1 + d • δ₂.val,
      by rw [hmul_ab, ← ht, ← hn, h12.1, h12.2]; simp,
      by rw [hmul_ab, ← ht, ← hn, h21.1, h21.2]; simp⟩,
     Units.ext (hcomm_ab a b)⟩
  have hmk_val {D₁ D₂ : QuatAlg F} {δ₁ : D₁.Carrierˣ} {δ₂ : D₂.Carrierˣ}
      (hi₁ : δ₁.val.imI ≠ 0 ∨ δ₁.val.imJ ≠ 0 ∨ δ₁.val.imK ≠ 0)
      (ht : D₁.trd δ₁.val = D₂.trd δ₂.val) (hn : D₁.nrd δ₁.val = D₂.nrd δ₂.val)
      (x : elemCentralizer δ₁) {a b : F} (h : x.1.val = a • 1 + b • δ₁.val) :
      (mkUnit hi₁ ht hn x).1.val = a • 1 + b • δ₂.val := by
    let hx := quat_comm_eq_lin_comb D₁.ha D₁.hb hi₁ (congrArg Units.val x.2)
    obtain ⟨ha, hb⟩ := quat_lin_comb_unique hi₁ (hx.choose_spec.choose_spec.symm.trans h)
    change hx.choose • 1 + hx.choose_spec.choose • δ₂.val = a • 1 + b • δ₂.val
    rw [hb, ha]
  refine
    { toFun := mkUnit him₁ htr hnrd
      invFun := mkUnit him₂ htr.symm hnrd.symm
      left_inv := fun x ↦ Subtype.ext <| Units.ext <| by
        obtain ⟨a, b, hab⟩ := quat_comm_eq_lin_comb D₁.ha D₁.hb him₁ (congrArg Units.val x.2)
        rw [hmk_val him₂ htr.symm hnrd.symm _ (hmk_val him₁ htr hnrd x hab), hab]
      right_inv := fun y ↦ Subtype.ext <| Units.ext <| by
        obtain ⟨a, b, hab⟩ := quat_comm_eq_lin_comb D₂.ha D₂.hb him₂ (congrArg Units.val y.2)
        rw [hmk_val him₁ htr hnrd _ (hmk_val him₂ htr.symm hnrd.symm y hab), hab]
      map_mul' := fun x y ↦ Subtype.ext <| Units.ext <| by
        obtain ⟨a₁, b₁, hx⟩ := quat_comm_eq_lin_comb D₁.ha D₁.hb him₁ (congrArg Units.val x.2)
        obtain ⟨a₂, b₂, hy⟩ := quat_comm_eq_lin_comb D₁.ha D₁.hb him₁ (congrArg Units.val y.2)
        have hxy : (x * y).1.val = (a₁ * a₂ - b₁ * b₂ * D₁.nrd δ₁.val) • 1 +
            (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * D₁.trd δ₁.val) • δ₁.val := by
          change x.1.val * y.1.val = _; rw [hx, hy, hmul_ab]
        rw [hmk_val him₁ htr hnrd (x * y) hxy]
        change _ = (mkUnit him₁ htr hnrd x).1.val * (mkUnit him₁ htr hnrd y).1.val
        rw [hmk_val him₁ htr hnrd x hx, hmk_val him₁ htr hnrd y hy, hmul_ab, htr, hnrd] }

lemma quatCentralizerIso_apply_lin [CharZero F] {D₁ D₂ : QuatAlg F} {δ₁ : D₁.Carrierˣ} {δ₂ : D₂.Carrierˣ}
    (hnc₁ : δ₁ ∉ D₁.centerUnits) (hnc₂ : δ₂ ∉ D₂.centerUnits)
    (htr : D₁.trd δ₁.val = D₂.trd δ₂.val) (hnrd : D₁.nrd δ₁.val = D₂.nrd δ₂.val)
    (x : elemCentralizer δ₁) {a b : F} (h : x.1.val = a • 1 + b • δ₁.val) :
    (quatCentralizerIso hnc₁ hnc₂ htr hnrd x).1.val = a • 1 + b • δ₂.val := by
  have him₁ := quat_not_center_im_ne hnc₁
  let hx := quat_comm_eq_lin_comb D₁.ha D₁.hb him₁ (congrArg Units.val x.2)
  obtain ⟨ha, hb⟩ := quat_lin_comb_unique him₁ (hx.choose_spec.choose_spec.symm.trans h)
  change hx.choose • 1 + hx.choose_spec.choose • δ₂.val = a • 1 + b • δ₂.val
  rw [hb, ha]

end Lib.HilbertGalois.SJL
