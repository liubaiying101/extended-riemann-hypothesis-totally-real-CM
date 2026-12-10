module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Congruence Unit Subgroups and Shift Stabilizers (`M2b`)

Provides the finite-index congruence unit subgroup infrastructure for the higher-level theta-null
Norm-Division system:
1. `congUnitSubgroup C` (`{v ∈ (𝓞 F)ˣ | v ≡ 1 mod C}`) and `sqCongUnitSubgroup_eq_map`.
2. `congUnitSubgroup_finiteIndex` and `sqCongUnitSubgroup_finiteIndex`.
3. `congUnitSubgroup_sq_inj`: squaring `v ↦ v²` is injective on `congUnitSubgroup C` for odd `C ≥ 3`.
4. `shiftElem M₁ a := a / (M₁ · N(a))`, `shiftUnitStab C_odd M₁ a`, and `shiftUnitStab_finiteIndex`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section CongUnits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Principal congruence subgroup `{v ∈ (𝓞 F)ˣ | v ≡ 1 (mod C)}`. -/
def congUnitSubgroup (C : ℕ) : Subgroup (𝓞 F)ˣ where
  carrier := {v : (𝓞 F)ˣ | (v : 𝓞 F) - 1 ∈ Ideal.span {(C : 𝓞 F)}}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    show (a : 𝓞 F) * b - 1 ∈ Ideal.span {(C : 𝓞 F)}
    rw [show (a : 𝓞 F) * b - 1 = a * ((b : 𝓞 F) - 1) + ((a : 𝓞 F) - 1) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) ha
  inv_mem' {a} ha := by
    show ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ Ideal.span {(C : 𝓞 F)}
    rw [show ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 =
      -(((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((a : 𝓞 F) - 1)) by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring]
    exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ ha)

omit [NumberField F] [NumberField.IsTotallyReal F] in
theorem sqCongUnitSubgroup_eq_map (C : ℕ) :
    sqCongUnitSubgroup (F := F) C = (congUnitSubgroup (F := F) C).map (powMonoidHom 2) := rfl

omit [NumberField.IsTotallyReal F] in
theorem congUnitSubgroup_finiteIndex {C : ℕ} (hC : C ≠ 0) :
    (congUnitSubgroup (F := F) C).FiniteIndex := by
  let I : Ideal (𝓞 F) := Ideal.span {(C : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    intro hbot
    have hmem : (C : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
    exact hC (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp hmem))
  have _ : Finite (𝓞 F ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  let redU : (𝓞 F)ˣ →* (𝓞 F ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hker : redU.ker = congUnitSubgroup (F := F) C := by
    ext v
    change redU v = 1 ↔ (v : 𝓞 F) - 1 ∈ I
    rw [Units.ext_iff]
    change Ideal.Quotient.mk I (v : 𝓞 F) = Ideal.Quotient.mk I 1 ↔ _
    rw [Ideal.Quotient.eq]
  have _ : Finite ((𝓞 F)ˣ ⧸ redU.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective redU)
  rw [← hker]
  exact Subgroup.finiteIndex_of_finite_quotient

omit [NumberField.IsTotallyReal F] in
theorem sqCongUnitSubgroup_finiteIndex {C : ℕ} (hC : C ≠ 0) :
    (sqCongUnitSubgroup (F := F) C).FiniteIndex := by
  have _ : (congUnitSubgroup (F := F) C).FiniteIndex := congUnitSubgroup_finiteIndex hC
  have _ : Finite ((𝓞 F)ˣ ⧸ congUnitSubgroup (F := F) C) :=
    Subgroup.finite_quotient_of_finiteIndex
  let sqHom : (𝓞 F)ˣ →* (𝓞 F)ˣ := powMonoidHom 2
  have _ : Finite ((𝓞 F)ˣ ⧸ sqHom.range) := finite_units_quot_sq F
  have _ : Finite (sqHom.range ⧸ (sqCongUnitSubgroup (F := F) C).subgroupOf sqHom.range) :=
    Finite.of_surjective
      (QuotientGroup.lift (congUnitSubgroup (F := F) C)
        ((QuotientGroup.mk' ((sqCongUnitSubgroup (F := F) C).subgroupOf sqHom.range)).comp
          sqHom.rangeRestrict)
        fun u hu ↦ (QuotientGroup.eq_one_iff _).mpr ⟨u, hu, rfl⟩)
      fun q ↦ by
        obtain ⟨⟨_, u, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk u, rfl⟩
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index (show sqCongUnitSubgroup (F := F) C ≤ sqHom.range from
    fun _ ⟨u, _, h⟩ ↦ ⟨u, h⟩)]
  exact mul_ne_zero
    (Subgroup.finiteIndex_of_finite_quotient
      (H := (sqCongUnitSubgroup (F := F) C).subgroupOf sqHom.range)).index_ne_zero
    (Subgroup.finiteIndex_of_finite_quotient (H := sqHom.range)).index_ne_zero

omit [NumberField.IsTotallyReal F] in
theorem congUnitSubgroup_sq_inj {C : ℕ} (hC_odd : Odd C) (hC3 : 3 ≤ C)
    {v₁ v₂ : (𝓞 F)ˣ} (hv₁ : v₁ ∈ congUnitSubgroup (F := F) C)
    (hv₂ : v₂ ∈ congUnitSubgroup (F := F) C) (hsq : v₁ ^ 2 = v₂ ^ 2) : v₁ = v₂ := by
  have hvF : ((v₁ : 𝓞 F) : F) ^ 2 = ((v₂ : 𝓞 F) : F) ^ 2 := by
    have := congrArg (fun u : (𝓞 F)ˣ ↦ ((u : 𝓞 F) : F)) hsq
    simpa [Units.val_pow_eq_pow_val] using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hvF with h | h
  · exact Units.ext (NumberField.RingOfIntegers.ext h)
  · exfalso
    have hneg : (v₁ : 𝓞 F) + (v₂ : 𝓞 F) = 0 :=
      NumberField.RingOfIntegers.ext (by simp [h])
    obtain ⟨w₁, hw₁⟩ := Ideal.mem_span_singleton.mp hv₁
    obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton.mp hv₂
    have h2 : (2 : 𝓞 F) = (C : 𝓞 F) * (-(w₁ + w₂)) := by
      have hsub : ((v₁ : 𝓞 F) - 1) + ((v₂ : 𝓞 F) - 1) = (C : 𝓞 F) * (w₁ + w₂) := by
        rw [hw₁, hw₂]; ring
      linear_combination hneg - hsub
    have h2dvd : (C : ℤ) ^ Module.finrank ℚ F ∣ (2 : ℤ) ^ Module.finrank ℚ F := by
      have hnorm := congrArg (Algebra.norm ℤ) h2
      rw [map_mul, show (2 : 𝓞 F) = algebraMap ℤ (𝓞 F) 2 by simp,
        show (C : 𝓞 F) = algebraMap ℤ (𝓞 F) C by simp,
        Algebra.norm_algebraMap, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank] at hnorm
      exact ⟨Algebra.norm ℤ (-(w₁ + w₂)), hnorm⟩
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    have hCdvd : C ∣ 2 ^ Module.finrank ℚ F := by
      have h1 : (C : ℤ) ∣ (2 : ℤ) ^ Module.finrank ℚ F :=
        dvd_trans (dvd_pow_self (C : ℤ) hpos.ne') h2dvd
      exact_mod_cast h1
    have hC2 : Nat.Coprime C (2 ^ Module.finrank ℚ F) :=
      (Nat.coprime_two_right.mpr hC_odd).pow_right _
    have hC1 : C = 1 := Nat.eq_one_of_dvd_one (hC2.dvd_of_dvd_mul_left (by simpa using hCdvd))
    omega

/-- Shifted rational coordinate `s_a := a / (M₁ · N(a))`. -/
def shiftElem (M₁ : ℕ) (a : 𝓞 F) : F :=
  (a : F) / ((M₁ : F) * (Algebra.norm ℤ a : F))

/-- Stabilizer `V_a ≤ congUnitSubgroup C_odd` fixing `shiftElem M₁ a mod 𝓞_F`. -/
def shiftUnitStab (C_odd M₁ : ℕ) (a : 𝓞 F) : Subgroup (congUnitSubgroup (F := F) C_odd) where
  carrier := {v | (((v.1 : 𝓞 F) : F) - 1) * shiftElem M₁ a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    show ((((u * v).1 : 𝓞 F) : F) - 1) * shiftElem M₁ a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : ((((u * v).1 : 𝓞 F) : F) - 1) * shiftElem M₁ a =
        ((u.1 : 𝓞 F) : F) * ((((v.1 : 𝓞 F) : F) - 1) * shiftElem M₁ a) +
        (((u.1 : 𝓞 F) : F) - 1) * shiftElem M₁ a := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]; ring
    rw [h1]
    exact Submodule.add_mem _ (by
      simpa [Algebra.smul_def] using
        Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (u.1 : 𝓞 F) hv) hu
  inv_mem' {u} hu := by
    show ((((u⁻¹).1 : 𝓞 F) : F) - 1) * shiftElem M₁ a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : ((((u⁻¹).1 : 𝓞 F) : F) - 1) * shiftElem M₁ a =
        -((((u⁻¹).1 : 𝓞 F) : F) * ((((u.1 : 𝓞 F) : F) - 1) * shiftElem M₁ a)) := by
      have hmul : (((u⁻¹).1 : 𝓞 F) : F) * ((u.1 : 𝓞 F) : F) = 1 := by
        rw [← map_mul, Subgroup.coe_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      linear_combination shiftElem M₁ a * hmul
    rw [h1]
    exact Submodule.neg_mem _ (by
      simpa [Algebra.smul_def] using
        Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ((u⁻¹).1 : 𝓞 F) hu)

omit [NumberField.IsTotallyReal F] in
theorem shiftUnitStab_finiteIndex {C_odd M₁ : ℕ} (hM₁ : M₁ ≠ 0)
    (a : 𝓞 F) (ha : Algebra.norm ℤ a ≠ 0) :
    (shiftUnitStab (F := F) C_odd M₁ a).FiniteIndex := by
  let N_a : ℕ := M₁ * (Algebra.norm ℤ a).natAbs
  have hNa0 : N_a ≠ 0 := mul_ne_zero hM₁ (Int.natAbs_ne_zero.mpr ha)
  have _ : (congUnitSubgroup (F := F) N_a).FiniteIndex := congUnitSubgroup_finiteIndex hNa0
  refine Subgroup.finiteIndex_of_le (H := (congUnitSubgroup (F := F) N_a).subgroupOf _) ?_
  intro v hv
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hv
  have hzF : ((v.1 : 𝓞 F) : F) - 1 = (M₁ : F) * ((Algebra.norm ℤ a).natAbs : F) * (z : F) := by
    have := congrArg (algebraMap (𝓞 F) F) hz
    simpa [N_a, map_sub, map_one, map_mul, map_natCast] using this
  have hM₁F : (M₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr hM₁
  have hNaF : (Algebra.norm ℤ a : F) ≠ 0 := Int.cast_ne_zero.mpr ha
  rcases Int.natAbs_eq (Algebra.norm ℤ a) with hpos | hneg
  · have hcast : ((Algebra.norm ℤ a).natAbs : F) = (Algebra.norm ℤ a : F) := by
      rw [← Int.cast_natCast, ← hpos]
    refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨z * a, ?_⟩
    change (z : F) * (a : F) = _
    rw [hzF, hcast, shiftElem]; field_simp [hM₁F, hNaF]
  · have hcast : ((Algebra.norm ℤ a).natAbs : F) = -(Algebra.norm ℤ a : F) := by
      rw [← Int.cast_natCast, show ((Algebra.norm ℤ a).natAbs : ℤ) = -Algebra.norm ℤ a by omega,
        Int.cast_neg]
    refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨-(z * a), ?_⟩
    change -((z : F) * (a : F)) = _
    rw [hzF, hcast, shiftElem]; field_simp [hM₁F, hNaF]

end CongUnits

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
