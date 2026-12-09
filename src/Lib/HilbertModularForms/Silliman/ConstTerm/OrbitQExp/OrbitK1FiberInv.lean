module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpLift
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleFiber
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# `E12` and Unit-Square Fiber Invariance (`OrbitK1FiberInv`)

1. `e12Shift_fiber_invariance`: left `E12 m`-shift (`m ∈ (2 * orbitMOdd M c) • periodIdeal P c`)
   fixes `(M.X c).ηU` and `rmTorsionComplexPt`.
2. `exists_unitSq_fiber_invariance`: for any `γ ∈ GL2Plus F`, produces `0 < C_unit` such that
   `γ * diagGLF (u ^ 2) 1` fixes `(M.X c).ηU` and `rmTorsionComplexPt` for all `u ≡ 1 mod C_unit`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section FiberInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [NumberField.IsTotallyReal F] in
/-- Membership in `(k) * L` for `k ≠ 0`. -/
lemma mem_spanSingleton_mul_iff {k : F} (hk : k ≠ 0) {L : FractionalIdeal (𝓞 F)⁰ F} {x : F} :
    x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ k * L ↔ ∃ y ∈ L, x = k * y := by
  constructor
  · intro hx
    have hinv : k⁻¹ * x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ k⁻¹ * (FractionalIdeal.spanSingleton (𝓞 F)⁰ k * L) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ k⁻¹) hx
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul] at hinv
    exact ⟨k⁻¹ * x, hinv, (mul_inv_cancel_left₀ hk x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ k) hy

/-- Left `E12 m`-shift with `m ∈ (2 * orbitMOdd M c) • periodIdeal P c` fixes `(M.X c).ηU` and
`rmTorsionComplexPt` on the nose. -/
theorem e12Shift_fiber_invariance (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {m : F}
    (hm : m ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M c : ℕ) : F) *
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) :
    (M.X c).ηU (E12 m • τ) = (M.X c).ηU τ ∧
    ∀ t : MuTorsIdx P 𝔫 c,
      rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) (E12 m • τ) =
        rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) τ := by
  have hm_span : ∀ k : ℕ, k ∣ 2 * orbitMOdd M c →
      m ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (k : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    rintro k ⟨q, hq⟩
    have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M c : ℕ) : F) ≤
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (k : F) := by
      intro x hx; rw [FractionalIdeal.mem_spanSingleton] at hx ⊢
      obtain ⟨r, rfl⟩ := hx; refine ⟨r * (q : 𝓞 F), ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, hq, Nat.cast_mul]; ring
    exact mul_le_mul_of_nonneg_right hle zero_le hm
  have hm_per : m ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := hm_span 1 (one_dvd _)
    simpa only [Nat.cast_one, map_one, one_mul] using h1
  have hm_2 : ∃ β', m = 2 * β' ∧ β' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : m ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa only [Nat.cast_ofNat] using hm_span 2 (dvd_mul_right 2 _)
    obtain ⟨β', hβ', heq⟩ := (mem_spanSingleton_mul_iff two_ne_zero).mp h1
    exact ⟨β', heq, hβ'⟩
  have hm_M : ∃ β₁, m = ((orbitMOdd M c : ℕ) : F) * β₁ ∧ β₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨β₁, hβ₁, heq⟩ := (mem_spanSingleton_mul_iff (Nat.cast_ne_zero.mpr (orbitMOdd_ne_zero M c))).mp
      (hm_span _ (dvd_mul_left _ _))
    exact ⟨β₁, heq, hβ₁⟩
  have h1 := rm_fiber_invariance_of_orbitScaleGamma M 𝔫 c 1 (γ := E12 m) (α := 1) (ε := 1)
    (Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply, E12_coe]; simp))
    (by rw [E12_coe]; simp) (by rw [E12_coe]; simp)
    (by rw [E12_coe]; simpa using hm_per) (by rw [E12_coe]; exact Submodule.zero_mem _)
    (by rw [E12_coe]; simpa using hm_2) (by rw [E12_coe]; exact ⟨0, by simp, Submodule.zero_mem _⟩)
    (by simp) (by simp)
    (by rw [E12_coe]; simpa using hm_M) (by rw [E12_coe]; exact ⟨0, by simp, Submodule.zero_mem _⟩)
    (by rw [E12_coe]; exact Submodule.zero_mem _)
    (by simpa [map_one] using 𝔫.1.neg_mem (crtRep_one_sub_mem p 𝔫)) τ
  refine ⟨h1.1, fun t ↦ ?_⟩
  have ht := (h1.2 t).symm
  rw [map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) t, muTorsAct_one] at ht
  exact ht

/-- For any fixed `γ ∈ GL2Plus F`, there exists `0 < C_unit` such that for every `u : (𝓞 F)ˣ` with
`(u : 𝓞 F) - 1 ∈ Ideal.span {(C_unit : 𝓞 F)}`, `γ • (diagGLF (u ^ 2) 1 • τ)` has the SAME image
as `γ • τ` under `(M.X c).ηU` and `rmTorsionComplexPt`. -/
theorem exists_unitSq_fiber_invariance (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {γ : GL (Fin 2) F} (_hγ : γ ∈ GL2Plus F) :
    ∃ C_unit : ℕ, 0 < C_unit ∧ ∀ (u : (𝓞 F)ˣ),
      (u : 𝓞 F) - 1 ∈ Ideal.span {(C_unit : 𝓞 F)} → ∀ τ : HilbertHalfSpace F,
        let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
        (M.X c).ηU ((γ * diagGLF (uF ^ 2) 1) • τ) = (M.X c).ηU (γ • τ) ∧
        ∀ t : MuTorsIdx P 𝔫 c,
          rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) ((γ * diagGLF (uF ^ 2) 1) • τ) =
            rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) (γ • τ) := by
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let cc := (γ : Matrix (Fin 2) (Fin 2) F) 1 0; let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ : F := (γ.det : F)
  have hΔ : Δ ≠ 0 := γ.det.ne_zero
  let K : ℕ := 2 * orbitMOdd M c * torsNorm 𝔫
  have hK0 : K ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (orbitMOdd_ne_zero M c)) (torsNorm_ne_zero 𝔫)
  let IK : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    toPrincipalIdeal (𝓞 F) F (Units.mk0 (K : F) (Nat.cast_ne_zero.mpr hK0))
  obtain ⟨N₁, hN₁, h1⟩ := exists_pos_nat_mul_mem IK (Δ⁻¹ * (a * d))
  obtain ⟨N₂, hN₂, h2⟩ := exists_pos_nat_mul_mem IK (Δ⁻¹ * (b * cc))
  obtain ⟨N₃, hN₃, h3⟩ := exists_pos_nat_mul_mem (IK * periodIdeal P c) (Δ⁻¹ * (a * b))
  obtain ⟨N₄, hN₄, h4⟩ := exists_pos_nat_mul_mem (IK * (periodIdeal P c)⁻¹) (Δ⁻¹ * (cc * d))
  let C_unit : ℕ := N₁ * N₂ * N₃ * N₄
  have hCpos : 0 < C_unit := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN₁ hN₂) hN₃) hN₄
  refine ⟨C_unit, hCpos, fun u hu τ ↦ ?_⟩
  intro uF
  obtain ⟨r_u, hr_u⟩ := Ideal.mem_span_singleton.mp hu
  have hu_sub : (uF : F) - 1 = (C_unit : F) * algebraMap (𝓞 F) F r_u := by
    have := congrArg (algebraMap (𝓞 F) F) hr_u
    simpa [uF, map_sub, map_one, map_mul, map_natCast] using this
  let δ : GL (Fin 2) F := γ * diagGLF uF uF⁻¹ * γ⁻¹
  have hδ_det : δ.det = 1 := by
    dsimp only [δ]; rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    exact Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGLF])
  have hγinv : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = Δ⁻¹ • !![d, -b; -cc, a] := by
    have hdet : a * d - b * cc = Δ := by
      dsimp only [a, b, cc, d, Δ]; rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
    have hmul : (γ : Matrix (Fin 2) (Fin 2) F) * (Δ⁻¹ • !![d, -b; -cc, a]) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, cc, d]
      · field_simp [hΔ]; linear_combination hdet
      · ring
      · ring
      · field_simp [hΔ]; linear_combination hdet
    have h1 := congrArg (((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * ·) hmul
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  have hδ_mat : (δ : Matrix (Fin 2) (Fin 2) F) =
      !![1 + ((uF : F) - 1) * (Δ⁻¹ * (a * d) + (Δ⁻¹ * (b * cc)) * ((uF⁻¹ : Fˣ) : F)),
         ((uF : F) - 1) * (-(Δ⁻¹ * (a * b)) * (1 + ((uF⁻¹ : Fˣ) : F)));
         ((uF : F) - 1) * ((Δ⁻¹ * (cc * d)) * (1 + ((uF⁻¹ : Fˣ) : F))),
         1 + ((uF : F) - 1) * (-(Δ⁻¹ * (a * d)) * ((uF⁻¹ : Fˣ) : F) - Δ⁻¹ * (b * cc))] := by
    have hdet : a * d - b * cc = Δ := by
      dsimp only [a, b, cc, d, Δ]; rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
    have hu_inv : (uF : F) * ((uF⁻¹ : Fˣ) : F) = 1 := Units.mul_inv uF
    have hδ_mul : (δ : Matrix (Fin 2) (Fin 2) F) =
        (γ : Matrix (Fin 2) (Fin 2) F) * (diagGLF uF uF⁻¹ : Matrix (Fin 2) (Fin 2) F) *
          ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
      dsimp only [δ]; rw [Units.val_mul, Units.val_mul]
    rw [hδ_mul, hγinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, diagGLF] <;>
      (field_simp [hΔ, uF.ne_zero]; (try rw [← hdet]); dsimp only [a, b, cc, d]; ring)
  have hsmul_mul (N_i : ℕ) (hdiv : N_i ∣ C_unit) {L : FractionalIdeal (𝓞 F)⁰ F} {x : F}
      (hx : (N_i : F) * x ∈ L) : ((uF : F) - 1) * x ∈ L := by
    obtain ⟨q, hq⟩ := hdiv
    rw [hu_sub, hq, Nat.cast_mul, show (N_i : F) * (q : F) * algebraMap (𝓞 F) F r_u * x =
        ((q : 𝓞 F) * r_u) • ((N_i : F) * x) by rw [Algebra.smul_def, map_mul, map_natCast]; ring]
    exact Submodule.smul_mem _ _ hx
  have h1' := hsmul_mul N₁ ⟨N₂ * N₃ * N₄, by dsimp only [C_unit]; ring⟩ h1
  have h2' := hsmul_mul N₂ ⟨N₁ * N₃ * N₄, by dsimp only [C_unit]; ring⟩ h2
  have h3' := hsmul_mul N₃ ⟨N₁ * N₂ * N₄, by dsimp only [C_unit]; ring⟩ h3
  have h4' := hsmul_mul N₄ ⟨N₁ * N₂ * N₃, by dsimp only [C_unit]; ring⟩ h4
  have hinvO : ((uF⁻¹ : Fˣ) : F) = algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) := by
    change ((Units.map (algebraMap (𝓞 F) F).toMonoidHom u)⁻¹ : Fˣ).1 = _; rw [← map_inv]; rfl
  have h00_K : (δ : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 ∈ (IK : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hδ_mat]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, add_sub_cancel_left, mul_add]
    rw [show ((uF : F) - 1) * (Δ⁻¹ * (b * cc) * ((uF⁻¹ : Fˣ) : F)) =
        (u⁻¹ : (𝓞 F)ˣ).1 • (((uF : F) - 1) * (Δ⁻¹ * (b * cc))) by rw [Algebra.smul_def, ← hinvO]; ring]
    exact Submodule.add_mem _ h1' (Submodule.smul_mem _ _ h2')
  have h11_K : (δ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈ (IK : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hδ_mat]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_sub_cancel_left, mul_sub]
    rw [show ((uF : F) - 1) * (-(Δ⁻¹ * (a * d)) * ((uF⁻¹ : Fˣ) : F)) =
        -((u⁻¹ : (𝓞 F)ˣ).1 • (((uF : F) - 1) * (Δ⁻¹ * (a * d)))) by rw [Algebra.smul_def, ← hinvO]; ring]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ h1')) h2'
  have h01_K : (δ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ ((IK * periodIdeal P c : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hδ_mat]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((uF : F) - 1) * (-(Δ⁻¹ * (a * b)) * (1 + ((uF⁻¹ : Fˣ) : F))) =
        -((1 + (u⁻¹ : (𝓞 F)ˣ).1) • (((uF : F) - 1) * (Δ⁻¹ * (a * b)))) by
      rw [Algebra.smul_def, map_add, map_one, ← hinvO]; ring]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ h3')
  have h10_K : (δ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((IK * (periodIdeal P c)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hδ_mat]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((uF : F) - 1) * (Δ⁻¹ * (cc * d) * (1 + ((uF⁻¹ : Fˣ) : F))) =
        (1 + (u⁻¹ : (𝓞 F)ˣ).1) • (((uF : F) - 1) * (Δ⁻¹ * (cc * d))) by
      rw [Algebra.smul_def, map_add, map_one, ← hinvO]; ring]
    exact Submodule.smul_mem _ _ h4'
  have h10_K' : (δ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      (IK : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val] using h10_K
  have hIK_le (k : ℕ) (hd : k ∣ K) : (IK : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ (k : F) := by
    obtain ⟨q, hq⟩ := hd; intro x hx
    dsimp only [IK] at hx; rw [coe_toPrincipalIdeal, Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hx
    rw [FractionalIdeal.mem_spanSingleton]
    obtain ⟨r, rfl⟩ := hx; refine ⟨r * (q : 𝓞 F), ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, hq, Nat.cast_mul]; ring
  have hIK_one : (IK : FractionalIdeal (𝓞 F)⁰ F) ≤ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa only [Nat.cast_one, map_one] using hIK_le 1 (one_dvd _)
  obtain ⟨α', hα'⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (Submodule.add_mem _ (hIK_one h00_K) (FractionalIdeal.one_mem_one _))
  obtain ⟨ε', hε'⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (Submodule.add_mem _ (hIK_one h11_K) (FractionalIdeal.one_mem_one _))
  have hα'_eq : (δ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α' := by
    have h := hα'.symm; linear_combination h
  have hε'_eq : (δ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε' := by
    have h := hε'.symm; linear_combination h
  have hsub_span {z : 𝓞 F} (hz : algebraMap (𝓞 F) F z - 1 ∈ (IK : FractionalIdeal (𝓞 F)⁰ F))
      (k : ℕ) (hd : k ∣ K) : z - 1 ∈ Ideal.span {(k : 𝓞 F)} := by
    have hsp := hIK_le k hd hz; rw [FractionalIdeal.mem_spanSingleton] at hsp
    obtain ⟨r, hr⟩ := hsp
    refine Ideal.mem_span_singleton.mpr ⟨r, (FaithfulSMul.algebraMap_injective (𝓞 F) F) ?_⟩
    rw [map_sub, map_one, map_mul, map_natCast, mul_comm]; simpa [Algebra.smul_def] using hr.symm
  have htors_mem : (torsNorm 𝔫 : 𝓞 F) ∈ 𝔫.1 := Ideal.absNorm_mem 𝔫.1
  have hα_n : α' - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 1) ∈ 𝔫.1 := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hsub_span (hα'_eq ▸ h00_K) (torsNorm 𝔫) (dvd_mul_left _ _))
    have hα1 : α' - 1 ∈ 𝔫.1 := by rw [hq]; exact 𝔫.1.mul_mem_right q htors_mem
    have hcr : 1 - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 1) ∈ 𝔫.1 := by
      simpa [map_one] using 𝔫.1.neg_mem (crtRep_one_sub_mem p 𝔫)
    simpa only [sub_add_sub_cancel] using 𝔫.1.add_mem hα1 hcr
  have h10_n : (δ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ (torsNorm 𝔫 : F) ≤ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      intro x hx; rw [FractionalIdeal.mem_spanSingleton] at hx; obtain ⟨r, rfl⟩ := hx
      rw [Algebra.smul_def, ← map_natCast (algebraMap (𝓞 F) F), ← map_mul]
      exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨_, 𝔫.1.mul_mem_left r htors_mem, rfl⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hIK_le (torsNorm 𝔫) (dvd_mul_left _ _)).trans hle) zero_le h10_K'
  have hmul_ex {k : ℕ} (hk0 : k ≠ 0) (hd : k ∣ K) {L : FractionalIdeal (𝓞 F)⁰ F} {x : F}
      (hx : x ∈ (IK : FractionalIdeal (𝓞 F)⁰ F) * L) : ∃ y, x = (k : F) * y ∧ y ∈ L := by
    obtain ⟨y, hy, heq⟩ := (mem_spanSingleton_mul_iff (Nat.cast_ne_zero.mpr hk0)).mp
      (mul_le_mul_of_nonneg_right (hIK_le k hd) zero_le hx)
    exact ⟨y, heq, hy⟩
  have hinv := rm_fiber_invariance_of_orbitScaleGamma M 𝔫 c 1 (γ := δ) (α := α') (ε := ε')
    hδ_det hα'_eq hε'_eq
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hIK_one zero_le h01_K)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hIK_one zero_le h10_K')
    (by simpa using hmul_ex two_ne_zero (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) h01_K)
    (by simpa using hmul_ex two_ne_zero (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) h10_K')
    (hsub_span (hα'_eq ▸ h00_K) (orbitMOdd M c) (dvd_mul_of_dvd_left (dvd_mul_left _ 2) _))
    (hsub_span (hε'_eq ▸ h11_K) (orbitMOdd M c) (dvd_mul_of_dvd_left (dvd_mul_left _ 2) _))
    (hmul_ex (orbitMOdd_ne_zero M c) (dvd_mul_of_dvd_left (dvd_mul_left _ 2) _) h01_K)
    (hmul_ex (orbitMOdd_ne_zero M c) (dvd_mul_of_dvd_left (dvd_mul_left _ 2) _) h10_K')
    h10_n hα_n (γ • τ)
  have hact_eq : (γ * diagGLF (uF ^ 2) 1) • τ = δ • (γ • τ) := by
    have hsc_pos : diagGLF uF uF ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]; intro w hw
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      simp only [diagGLF, diagGL_apply, Fin.isValue, ite_true,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, map_mul]
      exact mul_self_pos.mpr (by simp [uF.ne_zero])
    have hδ_pos : δ ∈ GL2Plus F := by rw [mem_GL2Plus_iff, hδ_det]; exact NumberField.isTotallyPositive_one
    have hmat_eq : γ * diagGLF (uF ^ 2) 1 = δ * (γ * diagGLF uF uF) := by
      calc γ * diagGLF (uF ^ 2) 1 = γ * (diagGLF uF uF⁻¹ * diagGLF uF uF) := by
            congr 1; exact Units.ext <| Matrix.ext fun i j ↦ by
              fin_cases i <;> fin_cases j <;> simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two, sq]
        _ = δ * (γ * diagGLF uF uF) := by dsimp only [δ]; group
    have hsm : (γ * diagGLF uF uF) • τ = γ • τ := by
      rw [gl2_mul_smul γ (diagGLF uF uF) τ]
      congr 1; funext w; apply UpperHalfPlane.ext
      rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hsc_pos w)]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, diagGLF,
        Matrix.GeneralLinearGroup.map_apply, diagGL_apply, Fin.isValue,
        ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, Complex.ofReal_zero, zero_mul,
        add_zero, zero_add]
      have huw : (realEmb w (uF : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simp [uF.ne_zero])
      exact mul_div_cancel_left₀ _ huw
    rw [hmat_eq, gl2_mul_smul δ (γ * diagGLF uF uF) τ, hsm]
  rw [hact_eq]; refine ⟨hinv.1, fun t ↦ ?_⟩
  have ht := (hinv.2 t).symm
  rw [map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) t, muTorsAct_one] at ht
  exact ht

end FiberInvariance

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
