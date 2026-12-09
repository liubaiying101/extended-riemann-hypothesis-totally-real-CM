module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabCusp
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabTwoAdicAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Adelic Congruence Helpers for Cusp-Stabilizer Splitting (`SplitStabArithAux`)

Proves `unit_sub_one_mem_principal_of_conj`, `unit_sub_one_mem_level_of_conj`,
`conj_diag_mem_rm_stab`, and `Gamma_le_GammaPrincipal_one` used in `SplitStabArithmetic`.
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section SplitArithAux

variable {F : Type} [Field F] [NumberField F]

lemma valued_le_of_mem_completedIdeal {I : (Ideal (𝓞 F))⁰} {x : integralAdeles (𝓞 F) F}
    (hx : x ∈ completedIdeal F I.1) (𝔮 : HeightOneSpectrum (𝓞 F)) :
    Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) 𝔮) ≤ WithZero.exp (-((narrowRayModulus I).exponent 𝔮 : ℤ)) := by
  have hI0 : I.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero I.2
  have hfa := (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hI0 x).mpr hx
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F I)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles] at hfa
  have hq := hfa 𝔮
  rw [FiniteAdeleRing.mul_apply, mem_adicCompletionIntegers, map_mul, valued_coe_units_inv_apply] at hq
  have hord : adicOrd t 𝔮 = ((narrowRayModulus I).exponent 𝔮 : ℤ) := by
    rw [← count_coe_toFractionalIdeal t 𝔮, ht, FractionalIdeal.coe_mk0, count_coeIdeal_eq_exponent]
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) 𝔮) = WithZero.exp (-((narrowRayModulus I).exponent 𝔮 : ℤ)) := by
    rw [← hord, adicOrd_def, neg_neg, WithZero.exp_log (valued_coe_units_apply_ne_zero t 𝔮)]
  rw [htv, ← WithZero.exp_neg, neg_neg] at hq
  calc Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) 𝔮)
      = WithZero.exp (-((narrowRayModulus I).exponent 𝔮 : ℤ)) *
          (WithZero.exp ((narrowRayModulus I).exponent 𝔮 : ℤ) * Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) 𝔮)) := by
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
    _ ≤ WithZero.exp (-((narrowRayModulus I).exponent 𝔮 : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left hq zero_le
    _ = _ := mul_one _

lemma valued_le_one_of_int {x : 𝔸ᶠ[𝓞 F, F]} (hx : x ∈ integralAdeles (𝓞 F) F)
    (𝔮 : HeightOneSpectrum (𝓞 F)) : Valued.v (x 𝔮) ≤ 1 := by
  have h := mem_integralAdeles.mp hx 𝔮
  rwa [mem_adicCompletionIntegers] at h

lemma unit_sub_one_mem_principal_of_conj {P : PolarizationData F} {p : ℕ}
    {𝔫 𝔨 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F} {h γ₁ : GL (Fin 2) F}
    (hpu : IsPUnramCuspMat P p 𝔫 c h) {u : (𝓞 F)ˣ}
    (h00 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F u)
    (hgp : h * γ₁ * h⁻¹ ∈ GammaPrincipal P 𝔨 c) :
    algebraMap (𝓞 F) F u - 1 ∈ (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h𝔨0 : 𝔨.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔨.2
  obtain ⟨-, M, x₁, x₂, hfac, hMint, hMdet, -⟩ := hpu
  have hMinv := inv_entries_mem_integralAdeles hMint hMdet
  obtain ⟨-, w, hw, hw_eq⟩ := hgp
  obtain ⟨hwint, -, hwcong⟩ := mem_principalLevel_iff.mp hw
  let D := diagGL x₁ x₂
  have hconj : D * diagEmb γ₁ * D⁻¹ = M⁻¹ * w * M := by
    have h1 : diagEmb h * diagEmb γ₁ * (diagEmb h)⁻¹ = componentRep P c * w * (componentRep P c)⁻¹ := by
      simpa [MulAut.conj_apply, map_mul, map_inv] using hw_eq.symm
    rw [hfac] at h1
    have h2 := congrArg (fun z ↦ M⁻¹ * (componentRep P c)⁻¹ * z * componentRep P c * M) h1
    dsimp only [D]; group at h2 ⊢; exact h2
  have hmat_sub :
      ((M⁻¹ * w * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) - 1 =
        ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
          ((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) - 1) *
          (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul (M⁻¹) M,
      inv_mul_cancel, Units.val_one, Units.val_mul, Units.val_mul]
  have h00_eq : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((u : 𝓞 F) - 1) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (⟨_, hMinv 0 i⟩ : integralAdeles (𝓞 F) F) *
          ((⟨_, hwint i j⟩ : integralAdeles (𝓞 F) F) - (1 : Matrix (Fin 2) (Fin 2) _) i j) *
          ⟨_, hMint j 0⟩ := by
    apply Subtype.ext
    have hL : ((D * diagEmb γ₁ * D⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
        algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F u) := by
      dsimp only [D, diagGL]; rw [TauCeti.diagGL_mul_mul_inv_apply_self]
      change algebraMap F 𝔸ᶠ[𝓞 F, F] _ = _; rw [h00]
    have hR := congrFun (congrFun hmat_sub 0) 0
    rw [← hconj] at hR
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, hL] at hR
    change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) - 1) = _
    rw [map_sub, map_one, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], hR]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
    change _ = ((⟨_, hMinv 0 0⟩ * (⟨_, hwint 0 0⟩ - 1) * ⟨_, hMint 0 0⟩ +
      ⟨_, hMinv 0 0⟩ * (⟨_, hwint 0 1⟩ - 0) * ⟨_, hMint 1 0⟩ +
      (⟨_, hMinv 0 1⟩ * (⟨_, hwint 1 0⟩ - 0) * ⟨_, hMint 0 0⟩ +
        ⟨_, hMinv 0 1⟩ * (⟨_, hwint 1 1⟩ - 1) * ⟨_, hMint 1 0⟩) : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F])
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one,
      Subalgebra.coe_zero, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
      Matrix.one_apply_ne one_ne_zero]
    ring
  have hmem_c : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((u : 𝓞 F) - 1) ∈ completedIdeal F 𝔨.1 := by
    rw [h00_eq]
    exact sum_mem fun i _ ↦ sum_mem fun j _ ↦
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hwcong i j))
  rw [mem_coeIdeal]
  exact ⟨(u : 𝓞 F) - 1, (algebraMap_mem_completedIdeal_iff h𝔨0).mp hmem_c, by simp⟩

lemma unit_sub_one_mem_level_of_conj {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {c : NarrowClassGroup F} {h γ₁ : GL (Fin 2) F}
    (hpu : IsPUnramCuspMat P p 𝔫 c h) {u : (𝓞 F)ˣ}
    (h00 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F u)
    (h10 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (h11 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ))
    (hgam : h * γ₁ * h⁻¹ ∈ Gamma P 𝔫 c) :
    algebraMap (𝓞 F) F u - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
  let uF := algebraMap (𝓞 F) F u; let uiF := algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ)
  have huu : uF * uiF = 1 := by
    dsimp only [uF, uiF]; rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hgam_iff := (mem_Gamma_iff P 𝔫 c).mp hgam
  obtain ⟨-, M, x₁, x₂, hfac, hMint, hMdet, _, hM10c⟩ := hpu
  have hMinv := inv_entries_mem_integralAdeles hMint hMdet
  obtain ⟨-, w, hw, hw_eq⟩ := hgam
  obtain ⟨hwint, -, hw10c, hw11c⟩ := mem_level1_iff.mp hw
  let D := diagGL x₁ x₂
  let G := D * diagEmb γ₁ * D⁻¹
  have hG_eq : G = M⁻¹ * w * M := by
    have h1 : diagEmb h * diagEmb γ₁ * (diagEmb h)⁻¹ = componentRep P c * w * (componentRep P c)⁻¹ := by
      simpa [MulAut.conj_apply, map_mul, map_inv] using hw_eq.symm
    rw [hfac] at h1
    have h2 := congrArg (fun z ↦ M⁻¹ * (componentRep P c)⁻¹ * z * componentRep P c * M) h1
    dsimp only [G, D]; group at h2 ⊢; exact h2
  have hMG : M * G = w * M := by rw [hG_eq]; group
  have hG01_int : (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 ∈ integralAdeles (𝓞 F) F := by
    rw [hG_eq, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (add_mem (mul_mem (hMinv 0 0) (hwint 0 0))
        (mul_mem (hMinv 0 1) (hwint 1 0))) (hMint 0 1))
      (mul_mem (add_mem (mul_mem (hMinv 0 0) (hwint 0 1))
        (mul_mem (hMinv 0 1) (hwint 1 1))) (hMint 1 1))
  have hG11 : (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = algebraMap F 𝔸ᶠ[𝓞 F, F] uiF := by
    dsimp only [G, D, diagGL]; rw [TauCeti.diagGL_mul_mul_inv_apply_self]
    change algebraMap F 𝔸ᶠ[𝓞 F, F] _ = _; rw [h11]
  have h11_rel : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 *
      algebraMap F 𝔸ᶠ[𝓞 F, F] (uiF - 1) =
      (w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 +
      ((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 := by
    have hmat : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        (w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      simpa only [Units.val_mul] using congrArg Units.val hMG
    have hm := congrFun (congrFun hmat 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hG11] at hm
    rw [map_sub, map_one]; linear_combination hm
  have hsq_mem : (uF - 1) ^ 2 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨-, ha, hb, hc, -, hd, -⟩ := hgam_iff
    let β := h * γ₁ * h⁻¹
    have hdet1 : (β : Matrix (Fin 2) (Fin 2) F) 0 0 * (β : Matrix (Fin 2) (Fin 2) F) 1 1 -
        (β : Matrix (Fin 2) (Fin 2) F) 0 1 * (β : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
      rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
      change ((h * γ₁ * h⁻¹).det : F) = 1
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h10, h11, mul_zero, sub_zero, huu]
    have htr : (β : Matrix (Fin 2) (Fin 2) F) 0 0 + (β : Matrix (Fin 2) (Fin 2) F) 1 1 = uF + uiF := by
      rw [← Matrix.trace_fin_two]; dsimp only [β]
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.trace_fin_two, h00, h11]
    have ha_sub : (β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 =
        -(β : Matrix (Fin 2) (Fin 2) F) 0 0 * ((β : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) +
          (β : Matrix (Fin 2) (Fin 2) F) 0 1 * (β : Matrix (Fin 2) (Fin 2) F) 1 0 by linear_combination hdet1]
      have h1 := FractionalIdeal.mul_mem_mul ((1 : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem ha) hd; rw [one_mul] at h1
      have h2 := FractionalIdeal.mul_mem_mul hb hc; rw [mul_inv_cancel_left₀ (periodIdeal P c).ne_zero] at h2
      exact ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h1 h2
    have htr_sub := ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ha_sub hd
    have hu_mem : uF ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (mem_one_iff (𝓞 F)⁰).mpr ⟨u, rfl⟩
    have hmul := FractionalIdeal.mul_mem_mul hu_mem htr_sub; rw [one_mul] at hmul
    have hid : uF * (((β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1) +
        ((β : Matrix (Fin 2) (Fin 2) F) 1 1 - 1)) = (uF - 1) ^ 2 := by
      linear_combination uF * htr + huu
    rwa [hid] at hmul
  change uF - 1 ∈ (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F)
  rw [mem_fracIdeal_iff_forall_valuation_le]
  intro 𝔮
  rw [FractionalIdeal.coe_mk0, count_coeIdeal_eq_exponent]
  set m := (narrowRayModulus 𝔫).exponent 𝔮
  by_cases hm0 : m = 0
  · rw [hm0, Nat.cast_zero, neg_zero, WithZero.exp_zero]
    exact (𝔮.valuation F).map_sub_le (𝔮.valuation_le_one u) (by rw [map_one])
  · by_cases h𝔮p : (p : 𝓞 F) ∈ 𝔮.asIdeal
    · have hexp_lt : WithZero.exp (-(m : ℤ)) < 1 := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have hM10_v : Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) ≤ WithZero.exp (-(m : ℤ)) := by
        simpa only [count_pPartIdeal_of_mem 𝔫 h𝔮p, m] using valued_le_of_mem_completedIdeal hM10c 𝔮
      have hw10_v : Valued.v ((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) ≤ WithZero.exp (-(m : ℤ)) :=
        valued_le_of_mem_completedIdeal hw10c 𝔮
      have hw11_v : Valued.v (((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) 𝔮) ≤ WithZero.exp (-(m : ℤ)) :=
        valued_le_of_mem_completedIdeal hw11c 𝔮
      have hdet_v : Valued.v ((M.det : 𝔸ᶠ[𝓞 F, F]) 𝔮) = 1 := by
        obtain ⟨hd1, hd2⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hMdet
        have h1 := valued_le_one_of_int hd1 𝔮
        have h2 := valued_le_one_of_int hd2 𝔮
        have hm : Valued.v ((M.det : 𝔸ᶠ[𝓞 F, F]) 𝔮) *
            Valued.v (((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔮) = 1 := by
          rw [← map_mul, ← FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, FiniteAdeleRing.one_apply, map_one]
        exact le_antisymm h1 (not_lt.mp fun hlt ↦
          (lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2) hlt).ne hm)
      have hM11_v : Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔮) = 1 := by
        have hdet_id : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
            (M.det : 𝔸ᶠ[𝓞 F, F]) + (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; ring
        have h0110_lt : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 *
            (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) 𝔮) < Valued.v ((M.det : 𝔸ᶠ[𝓞 F, F]) 𝔮) := by
          rw [hdet_v, FiniteAdeleRing.mul_apply, map_mul]
          exact lt_of_le_of_lt ((mul_le_of_le_one_left zero_le (valued_le_one_of_int (hMint 0 1) 𝔮)).trans hM10_v) hexp_lt
        have hp1 : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 *
            (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) 𝔮) = 1 := by
          rw [hdet_id, FiniteAdeleRing.add_apply, Valued.v.map_add_eq_of_lt_left h0110_lt, hdet_v]
        rw [FiniteAdeleRing.mul_apply, map_mul] at hp1
        exact le_antisymm (valued_le_one_of_int (hMint 1 1) 𝔮) (not_lt.mp fun hlt ↦
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valued_le_one_of_int (hMint 0 0) 𝔮)) hlt).ne hp1)
      have hrhs : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 *
          algebraMap F 𝔸ᶠ[𝓞 F, F] (uiF - 1)) 𝔮) ≤ WithZero.exp (-(m : ℤ)) := by
        rw [h11_rel, FiniteAdeleRing.sub_apply, FiniteAdeleRing.add_apply,
          FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply]
        refine Valued.v.map_sub_le (Valued.v.map_add_le ?_ ?_) ?_
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (valued_le_one_of_int (hMint 0 1) 𝔮)).trans hw10_v
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (valued_le_one_of_int (hMint 1 1) 𝔮)).trans hw11_v
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (valued_le_one_of_int hG01_int 𝔮)).trans hM10_v
      rw [FiniteAdeleRing.mul_apply, map_mul, hM11_v, one_mul, valued_finiteAdele_algebraMap_apply] at hrhs
      rw [show uF - 1 = -uF * (uiF - 1) by linear_combination huu, map_mul, (𝔮.valuation F).map_neg]
      exact (mul_le_of_le_one_left zero_le (𝔮.valuation_le_one u)).trans hrhs
    · have hm1 : m = 1 := le_antisymm (hsqf 𝔮 h𝔮p) (Nat.pos_of_ne_zero hm0)
      have hsq_v : 𝔮.valuation F ((uF - 1) ^ 2) ≤ WithZero.exp (-(1 : ℤ)) := by
        have h := valuation_le_of_mem_fracIdeal (coeIdeal_nz_ne_zero 𝔫) hsq_mem 𝔮
        rwa [count_coeIdeal_eq_exponent, show (narrowRayModulus 𝔫).exponent 𝔮 = 1 from hm1, Nat.cast_one] at h
      rw [hm1, Nat.cast_one]
      by_cases hu1 : uF - 1 = 0
      · simp [hu1]
      · have hv0 : 𝔮.valuation F (uF - 1) ≠ 0 := (_root_.map_ne_zero _).mpr hu1
        rw [map_pow, ← WithZero.exp_log hv0, ← WithZero.exp_nsmul, WithZero.exp_le_exp, two_nsmul] at hsq_v
        rw [← WithZero.exp_log hv0, WithZero.exp_le_exp]; omega

lemma conj_diag_mem_rm_stab [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 𝔨 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {h : GL (Fin 2) F} (hpu : IsPUnramCuspMat P p 𝔫 c h)
    {u : (𝓞 F)ˣ}
    (hu𝔨 : algebraMap (𝓞 F) F u - 1 ∈ (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F))
    (hu𝔫 : algebraMap (𝓞 F) F u - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
    (hu2 : algebraMap (𝓞 F) F u - algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    let Du := diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹)
    let β := h * Du * h⁻¹
    (β.det : F) = 1 ∧ β ∈ GammaPrincipal P 𝔨 c ∧ β ∈ Gamma P 𝔫 c ∧
    (β : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ∧
    (β : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  intro Du β
  let uF := algebraMap (𝓞 F) F u; let uiF := algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ)
  have huu : uF * uiF = 1 := by
    dsimp only [uF, uiF]; rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hui_1 : uiF ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (mem_one_iff (𝓞 F)⁰).mpr ⟨(u⁻¹ : (𝓞 F)ˣ), rfl⟩
  let α := (h : Matrix (Fin 2) (Fin 2) F) 0 0; let β₀ := (h : Matrix (Fin 2) (Fin 2) F) 0 1
  let g₀ := (h : Matrix (Fin 2) (Fin 2) F) 1 0; let δ₀ := (h : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ := (h.det : F); have hΔ : Δ ≠ 0 := h.det.ne_zero
  have hΔ_eq : α * δ₀ - β₀ * g₀ = Δ := by
    rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply h).symm
  obtain ⟨hbgP, hαβ, hgδP⟩ := isPUnramCuspMat_ratios hpu
  have hbg1 : β₀ * g₀ / Δ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := coeIdeal_le_one hbgP
  have hαδ1 : α * δ₀ / Δ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show α * δ₀ / Δ = 1 + β₀ * g₀ / Δ by field_simp [hΔ]; linear_combination hΔ_eq]
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem (one_mem_one _) hbg1
  have hgδ : g₀ * δ₀ / Δ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have hle : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ((pPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * 1 := by gcongr; exact coeIdeal_le_one
    rw [mul_one] at hle; exact hle hgδP
  have hDu_coe : (Du : Matrix (Fin 2) (Fin 2) F) = !![uF, 0; 0, uiF] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Du, diagGLF, uF, uiF]
  have hhinv : ((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = Δ⁻¹ • !![δ₀, -β₀; -g₀, α] := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
      Ring.inverse_unit, Units.val_inv_eq_inv_val, Matrix.adjugate_fin_two]
  have hβ_coe : (β : Matrix (Fin 2) (Fin 2) F) =
      Δ⁻¹ • ((h : Matrix (Fin 2) (Fin 2) F) * !![uF, 0; 0, uiF] * !![δ₀, -β₀; -g₀, α]) := by
    dsimp only [β]; rw [Units.val_mul, Units.val_mul, hDu_coe, hhinv, Matrix.mul_smul]
  have hβ00 : (β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 = (α * δ₀ / Δ) * (uF - 1) - (β₀ * g₀ / Δ) * (uiF - 1) := by
    rw [hβ_coe]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    change Δ⁻¹ * (α * uF * δ₀ + β₀ * uiF * -g₀) - 1 = _; field_simp [hΔ]; linear_combination hΔ_eq
  have hβ11 : (β : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 = (α * δ₀ / Δ) * (uiF - 1) - (β₀ * g₀ / Δ) * (uF - 1) := by
    rw [hβ_coe]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    change Δ⁻¹ * (g₀ * uF * -β₀ + δ₀ * uiF * α) - 1 = _; field_simp [hΔ]; linear_combination hΔ_eq
  have hβ01 : (β : Matrix (Fin 2) (Fin 2) F) 0 1 = -(α * β₀ / Δ) * (uF - uiF) := by
    rw [hβ_coe]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    change Δ⁻¹ * (α * uF * -β₀ + β₀ * uiF * α) = _; field_simp [hΔ]; ring
  have hβ10 : (β : Matrix (Fin 2) (Fin 2) F) 1 0 = (g₀ * δ₀ / Δ) * (uF - uiF) := by
    rw [hβ_coe]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    change Δ⁻¹ * (g₀ * uF * δ₀ + δ₀ * uiF * -g₀) = _; field_simp [hΔ]; ring
  have hdet : (β.det : F) = 1 := by
    change ((h * Du * h⁻¹).det : F) = 1
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
      Matrix.GeneralLinearGroup.val_det_apply, hDu_coe, Matrix.det_fin_two_of, mul_zero, sub_zero, huu]
  have hmem_I (I : (Ideal (𝓞 F))⁰) (huI : uF - 1 ∈ (I.1 : FractionalIdeal (𝓞 F)⁰ F)) :
      β ∈ GammaPrincipal P I c := by
    have huiI : uiF - 1 ∈ (I.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show uiF - 1 = -uiF * (uF - 1) by linear_combination huu]
      have h := FractionalIdeal.mul_mem_mul ((1 : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem hui_1) huI; rwa [one_mul] at h
    have hdiffI : uF - uiF ∈ (I.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show uF - uiF = (uF - 1) - (uiF - 1) by ring]
      exact ((I.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem huI huiI
    have h00I : (β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 ∈ (I.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hβ00]
      have h1 := FractionalIdeal.mul_mem_mul hαδ1 huI; rw [one_mul] at h1
      have h2 := FractionalIdeal.mul_mem_mul hbg1 huiI; rw [one_mul] at h2
      exact ((I.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem h1 h2
    have h11I : (β : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈ (I.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hβ11]
      have h1 := FractionalIdeal.mul_mem_mul hαδ1 huiI; rw [one_mul] at h1
      have h2 := FractionalIdeal.mul_mem_mul hbg1 huI; rw [one_mul] at h2
      exact ((I.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem h1 h2
    have h00_1 : (β : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (β : Matrix (Fin 2) (Fin 2) F) 0 0 = ((β : Matrix (Fin 2) (Fin 2) F) 0 0 - 1) + 1 by ring]
      exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem (coeIdeal_le_one h00I) (one_mem_one _)
    have h11_1 : (β : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (β : Matrix (Fin 2) (Fin 2) F) 1 1 = ((β : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) + 1 by ring]
      exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem (coeIdeal_le_one h11I) (one_mem_one _)
    exact (mem_GammaPrincipal_iff P I c).mpr ⟨det_one_mem_GL2Plus hdet, h00_1, h00I,
      by rw [hβ01]; exact FractionalIdeal.mul_mem_mul ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem hαβ) hdiffI,
      by rw [hβ10]; exact FractionalIdeal.mul_mem_mul hgδ hdiffI,
      h11_1, h11I, ⟨1, Units.ext (by change (1 : F) = (β.det : F); exact hdet.symm)⟩⟩
  have hgp_𝔫 := hmem_I 𝔫 hu𝔫
  obtain ⟨hpos, ha1, -, hb𝔫, hc𝔫, hd1, hd𝔫, hdetu⟩ := (mem_GammaPrincipal_iff P 𝔫 c).mp hgp_𝔫
  have hb_per : (β : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * 1 := by gcongr; exact coeIdeal_le_one
    rw [mul_one] at hle; exact hle hb𝔫
  obtain ⟨q, hq1, hq_eq⟩ := mem_singleton_mul.mp hu2
  refine ⟨hdet, hmem_I 𝔨 hu𝔨,
    (mem_Gamma_iff P 𝔫 c).mpr ⟨hpos, ha1, hb_per, hc𝔫, hd1, hd𝔫, hdetu⟩,
    mem_singleton_mul.mpr ⟨-(α * β₀ / Δ) * q, by
      have h := FractionalIdeal.mul_mem_mul ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem hαβ) hq1; rwa [mul_one] at h,
      by rw [hβ01, show uF - uiF = 2 * q from hq_eq]; ring⟩,
    mem_singleton_mul.mpr ⟨(g₀ * δ₀ / Δ) * q, by
      have h := FractionalIdeal.mul_mem_mul hgδ hq1; rwa [mul_one] at h,
      by rw [hβ10, show uF - uiF = 2 * q from hq_eq]; ring⟩⟩

lemma Gamma_le_GammaPrincipal_one (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Gamma P 𝔫 c ≤ GammaPrincipal P 1 c := by
  intro δ hδ
  obtain ⟨hpos, ha, hb, hc, hd, -, hdet⟩ := (mem_Gamma_iff P 𝔫 c).mp hδ
  have h1 : (((1 : (Ideal (𝓞 F))⁰).1 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top]
  have hc' : (δ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have hle : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * 1 := by gcongr; exact coeIdeal_le_one
    rw [mul_one] at hle; exact hle hc
  exact (mem_GammaPrincipal_iff P 1 c).mpr ⟨hpos, ha,
    by rw [h1]; exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem ha (one_mem_one _),
    by rw [h1, mul_one]; exact hb, by rw [h1, mul_one]; exact hc', hd,
    by rw [h1]; exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hd (one_mem_one _), hdet⟩

end SplitArithAux

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
