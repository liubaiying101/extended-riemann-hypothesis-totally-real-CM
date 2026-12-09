module

public import Lib.HilbertModularForms.Analytic.Adelic
public import Lib.HilbertModularForms.Analytic.HalfSpace
public import TauCeti.NumberTheory.HilbertModular.AdelicStabilizer
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
import Mathlib.Tactic.TypeStar

/-!
# Polarization data and arithmetic subgroups `Γ_λ(𝔫)`

This file packages Dasgupta–Kakde's choice of narrow ideal class representatives `t_λ` together
with finite idele generators `ϖ_λ` of `(t_λ 𝔡)⁻¹ = polarizationCoordinateIdeal t_λ`.

Choosing the component representative `g_λ = diag(ϖ_λ, 1)` matches:
1. DK's arithmetic subgroup `Γ_λ(𝔫) = GL₂⁺(F) ∩ g_λ K₁(𝔫) g_λ⁻¹` (`mem_Gamma_iff`, DK §7.2.1),
2. Tau Ceti's `adelicPolarizationStabilizer (t_λ)` (`Gamma_le_GammaPol`), and
3. Independence of `F(·, g_λ)` from the choice of `ϖ_λ`, because `diag(u, 1) ∈ K₁(𝔫)` for every
   `u ∈ Ôˣ` (`diagGL_mem_K1_of_mem_integralUnits`).

## Main definitions

* `Lib.HilbertModularForms.PolarizationData`: narrow class representatives `t` and ideles `ϖ`.
* `Lib.HilbertModularForms.componentRep`: `g_λ = diag(ϖ_λ, 1)`.
* `Lib.HilbertModularForms.periodIdeal`: `(t_λ 𝔡)⁻¹ = polarizationCoordinateIdeal (t_λ)`.
* `Lib.HilbertModularForms.Gamma`: `Γ_λ(𝔫) = GL₂⁺(F) ∩ (g_λ K₁(𝔫) g_λ⁻¹)`.
* `Lib.HilbertModularForms.GammaPol`: `Γ_λ(1)` via Tau Ceti's `adelicPolarizationStabilizer`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Fixed representatives `t_c` of the narrow class group `Cl⁺(F)` (DK §7.2.1), together with
finite idele generators `ϖ_c` of the period ideal `polarizationCoordinateIdeal (t_c) = (t_c 𝔡)⁻¹`. -/
structure PolarizationData (F : Type*) [Field F] [NumberField F] where
  /-- Representative fractional ideal `t_c` for each narrow ideal class `c ∈ Cl⁺(F)`. -/
  t : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  /-- Each `t_c` represents the class `c`. -/
  mk_t : ∀ c, NarrowClassGroup.mk (t c) = c
  /-- Finite idele generating `(t_c 𝔡)⁻¹`. -/
  ϖ : NarrowClassGroup F → 𝔸ᶠ[𝓞 F, F]ˣ
  /-- `ϖ_c` generates `polarizationCoordinateIdeal (t_c) = (t_c 𝔡)⁻¹`. -/
  toFractionalIdeal_ϖ : ∀ c,
    toFractionalIdeal (ϖ c) = polarizationCoordinateIdeal (t c)

/-- Component representative `g_c = diag(ϖ_c, 1) ∈ GL₂(𝔸ᶠ)`. -/
def componentRep (P : PolarizationData F) (c : NarrowClassGroup F) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  diagGL (P.ϖ c) 1

/-- The period ideal `(t_c 𝔡)⁻¹` for the `c`-component, reusing Tau Ceti's
`polarizationCoordinateIdeal`. -/
def periodIdeal (P : PolarizationData F) (c : NarrowClassGroup F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  polarizationCoordinateIdeal (P.t c)

/-- Dasgupta–Kakde's arithmetic subgroup `Γ_c(𝔫) = GL₂⁺(F) ∩ g_c K₁(𝔫) g_c⁻¹` (DK §7.2.1). -/
def Gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Subgroup (GL (Fin 2) F) :=
  GL2Plus F ⊓ ((K1 𝔫).map (MulAut.conj (componentRep P c)).toMonoidHom).comap diagEmb

/-- The full polarization stabilizer `Γ_c(1)` via Tau Ceti's `adelicPolarizationStabilizer`. -/
def GammaPol (P : PolarizationData F) (c : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) :=
  GL2Plus F ⊓ (adelicPolarizationStabilizer (P.t c)).comap diagEmb

/-! ### Convention-pinning and structural theorems -/

/-- Convention-pinning theorem (DK §7.2.1): `γ = [[a, b], [c, d]] ∈ Γ_λ(𝔫)` iff `γ ∈ GL₂⁺(F)`,
`a, d ∈ 𝓞_F`, `b ∈ (t_λ 𝔡)⁻¹`, `c ∈ t_λ 𝔡 𝔫`, `d - 1 ∈ 𝔫`, and `det γ ∈ (𝓞_F)ˣ`. -/
theorem mem_Gamma_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} :
    γ ∈ Gamma P 𝔫 cl ↔
      γ ∈ GL2Plus F ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
          ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
            (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        γ.det ∈ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  let I𝔫 : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F 𝔫
  have hI𝔫_iff : ∀ x : 𝔸ᶠ[𝓞 F, F],
      x ∈ finiteAdelicIdeal I𝔫 ↔
        ∃ hx : x ∈ integralAdeles (𝓞 F) F, (⟨x, hx⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨hx, hxc⟩ ↦
      (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0 ⟨x, hx⟩).mpr hxc⟩
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I𝔫
    have ht_int : (t : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
      rw [← toFractionalIdeal_le_one_iff, ht]
      exact FractionalIdeal.coeIdeal_le_one
    have hx_int : x ∈ integralAdeles (𝓞 F) F := by
      have htx := (mem_finiteAdelicIdeal_iff t ht).mp hx
      simpa [← mul_assoc] using mul_mem ht_int htx
    exact ⟨hx_int, (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0 ⟨x, hx_int⟩).mp hx⟩
  let d : Fin 2 → 𝔸ᶠ[𝓞 F, F]ˣ := ![(P.ϖ cl)⁻¹, 1]
  have hcomp_inv : (componentRep P cl)⁻¹ = TauCeti.diagGL d := by
    apply inv_eq_of_mul_eq_one_right
    change diagGL (P.ϖ cl) 1 * TauCeti.diagGL d = 1
    rw [diagGL, ← map_mul]
    convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
    ext i; fin_cases i <;> simp [d]
  let g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := TauCeti.diagGL d * diagEmb γ * (TauCeti.diagGL d)⁻¹
  have hg_conj : diagEmb γ ∈ (K1 𝔫).map (MulAut.conj (componentRep P cl)).toMonoidHom ↔ g ∈ K1 𝔫 := by
    have hg_eq : g = (componentRep P cl)⁻¹ * diagEmb γ * componentRep P cl := by
      simp [g, ← hcomp_inv]
    rw [hg_eq]
    refine ⟨?_, fun h ↦ ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
    rintro ⟨k, hk, hk_eq⟩
    have hk_eq' : componentRep P cl * k * (componentRep P cl)⁻¹ = diagEmb γ := hk_eq
    simpa [← hk_eq', mul_assoc] using hk
  have hg00 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) := by
    rw [TauCeti.diagGL_mul_mul_inv_apply_self]
    rfl
  have hg11 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) := by
    rw [TauCeti.diagGL_mul_mul_inv_apply_self]
    rfl
  have hg01 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 =
      ((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) := by
    rw [TauCeti.diagGL_mul_mul_inv_apply]
    simp [d, diagEmb]
  have hg10 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) := by
    rw [TauCeti.diagGL_mul_mul_inv_apply]
    simp [d, diagEmb, mul_comm]
  have h00_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 ∈ integralAdeles (𝓞 F) F ↔
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hg00, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff, RingHom.mem_range]
  have h11_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 ∈ integralAdeles (𝓞 F) F ↔
      (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hg11, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff, RingHom.mem_range]
  have h01_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 ∈ integralAdeles (𝓞 F) F ↔
      (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hg01, ← mem_finiteAdelicIdeal_iff (P.ϖ cl) (P.toFractionalIdeal_ϖ cl),
      algebraMap_mem_finiteAdelicIdeal_iff]
    rfl
  have h10_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ finiteAdelicIdeal I𝔫 ↔
      (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I𝔫
    have hpt : toFractionalIdeal ((P.ϖ cl)⁻¹ * t) = (periodIdeal P cl)⁻¹ * I𝔫 := by
      rw [map_mul, map_inv, P.toFractionalIdeal_ϖ cl, ht]; rfl
    rw [hg10, mem_finiteAdelicIdeal_iff t ht, ← mul_assoc]
    have hmul : (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (P.ϖ cl : 𝔸ᶠ[𝓞 F, F])) =
        ((((P.ϖ cl)⁻¹ * t)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
      simp [mul_inv_rev]
    rw [hmul, ← mem_finiteAdelicIdeal_iff ((P.ϖ cl)⁻¹ * t) hpt, algebraMap_mem_finiteAdelicIdeal_iff]
    simp [I𝔫]
  have hdet_iff : Matrix.GeneralLinearGroup.det g ∈ integralUnits (𝓞 F) F ↔
      γ.det ∈ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := by
    have hg_det : Matrix.GeneralLinearGroup.det g =
        Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom γ.det := by
      simp only [g, map_mul, map_inv, diagEmb, Matrix.GeneralLinearGroup.map_det]
      rw [mul_right_comm, mul_inv_cancel, one_mul]
      rfl
    rw [hg_det, mem_integralUnits_iff_val_mem_and_inv_mem]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_inv,
      algebraMap_mem_integralAdeles_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hab : a * b = 1 := IsFractionRing.injective (𝓞 F) F
        (by rw [map_mul, ha, hb, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one])
      exact ⟨Units.mk a b hab (mul_comm a b ▸ hab), Units.ext ha⟩
    · rintro ⟨u, hu⟩
      refine ⟨⟨u, by simp [← hu]⟩, ⟨(u⁻¹ : (𝓞 F)ˣ), by simp [← hu]⟩⟩
  rw [Gamma, Subgroup.mem_inf, Subgroup.mem_comap, hg_conj]
  constructor
  · rintro ⟨hGL, hgK1⟩
    have hdet : Matrix.GeneralLinearGroup.det g ∈ integralUnits (𝓞 F) F := by
      rw [← det_K1 𝔫]
      exact Subgroup.mem_map_of_mem _ hgK1
    obtain ⟨hg, _, hc, hd⟩ := mem_level1_iff.mp hgK1
    have h10 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ finiteAdelicIdeal I𝔫 :=
      (hI𝔫_iff _).mpr ⟨hg 1 0, hc⟩
    have h11_val : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      h11_iff.mp (hg 1 1)
    have h11_ex := h11_val
    rw [FractionalIdeal.mem_one_iff] at h11_ex
    obtain ⟨d1, hd1⟩ := h11_ex
    have h11_sub : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hd1_int : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (d1 - 1) ∈ completedIdeal F 𝔫.1 := by
        convert hd using 1
        refine Subtype.ext ?_
        simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, OneMemClass.coe_one, hg11,
          ← hd1, map_sub, map_one]
        exact congrArg (· - 1) (IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] d1)
      rw [algebraMap_mem_completedIdeal_iff h𝔫0] at hd1_int
      rw [FractionalIdeal.mem_coeIdeal]
      exact ⟨d1 - 1, hd1_int, by simp [hd1]⟩
    exact ⟨hGL, h00_iff.mp (hg 0 0), h01_iff.mp (hg 0 1), h10_iff.mp h10, h11_val, h11_sub,
      hdet_iff.mp hdet⟩
  · rintro ⟨hGL, h00, h01, h10, h11, h11_sub, hdet⟩
    have hg00_int := h00_iff.mpr h00
    have hg01_int := h01_iff.mpr h01
    have hg10_fin := h10_iff.mpr h10
    have ⟨hg10_int, hc⟩ := (hI𝔫_iff _).mp hg10_fin
    have hg11_int := h11_iff.mpr h11
    have hg_int : ∀ i j, (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
      intro i j; fin_cases i <;> fin_cases j <;> assumption
    have hg_det : Matrix.GeneralLinearGroup.det g ∈ integralUnits (𝓞 F) F := hdet_iff.mpr hdet
    have hg_inv_int : ∀ i j, (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
      have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
          (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : 𝔸ᶠ[𝓞 F, F]) •
            (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).adjugate := by
        rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
          Ring.inverse_unit]
      have hdet_inv := (mem_integralUnits_iff_val_mem_and_inv_mem.mp hg_det).2
      intro i j
      rw [hinv, Matrix.smul_apply, smul_eq_mul]
      refine mul_mem hdet_inv ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, hg_int]
    have h11_ex := h11
    rw [FractionalIdeal.mem_one_iff] at h11_ex
    obtain ⟨d1, hd1⟩ := h11_ex
    rw [FractionalIdeal.mem_coeIdeal] at h11_sub
    obtain ⟨r, hr, hdr⟩ := h11_sub
    have hd1_sub : d1 - 1 = r := IsFractionRing.injective (𝓞 F) F (by simpa [hd1] using hdr.symm)
    have hd : (⟨_, hg11_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
      have hr' := algebraMap_mem_completedIdeal (K := F) hr
      convert hr' using 1
      refine Subtype.ext ?_
      simp only [Subalgebra.coe_sub, OneMemClass.coe_one, Subalgebra.coe_algebraMap, hg11, ← hd1,
        ← hd1_sub, map_sub, map_one]
      exact congrArg (· - 1) (IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] d1).symm
    exact ⟨hGL, mem_level1_iff.mpr ⟨hg_int, hg_inv_int, hc, hd⟩⟩

theorem Gamma_le_GammaPol (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) :
    Gamma P 𝔫 cl ≤ GammaPol P cl := by
  intro γ hγ
  obtain ⟨hGL, h00, h01, h10, h11, _, hdet⟩ := (mem_Gamma_iff P 𝔫 cl).mp hγ
  refine ⟨hGL, ?_⟩
  change diagEmb γ ∈ adelicPolarizationStabilizer (P.t cl)
  rw [adelicPolarizationStabilizer, TauCeti.mem_finiteAdelicRowStabilizer_iff_entries]
  have h10' : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa using mul_le_mul_right (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1))
        ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
    exact hle h10
  have hdet_int : Matrix.GeneralLinearGroup.det (diagEmb γ) ∈ integralUnits (𝓞 F) F := by
    obtain ⟨u, hu⟩ := hdet
    have hu' : Matrix.GeneralLinearGroup.det (diagEmb γ) =
        Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom u := by
      ext
      simp only [diagEmb, Matrix.GeneralLinearGroup.map_det, Units.coe_map,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← hu]
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    rw [hu', mem_integralUnits_iff_val_mem_and_inv_mem]
    exact ⟨(integralAdeles (𝓞 F) F).algebraMap_mem _, (integralAdeles (𝓞 F) F).algebraMap_mem _⟩
  refine ⟨?_, ?_, ?_, ?_, hdet_int⟩
  · simpa [diagEmb, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff] using h00
  · simpa [diagEmb, algebraMap_mem_finiteAdelicIdeal_iff, periodIdeal] using h01
  · simpa [diagEmb, algebraMap_mem_finiteAdelicIdeal_iff, periodIdeal] using h10'
  · simpa [diagEmb, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff] using h11

theorem Gamma_mono (P : PolarizationData F) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (h : 𝔫₁.1 ≤ 𝔫₂.1) (cl : NarrowClassGroup F) :
    Gamma P 𝔫₁ cl ≤ Gamma P 𝔫₂ cl :=
  inf_le_inf_left _ (Subgroup.comap_mono (Subgroup.map_mono (level1_mono F h)))

theorem unipotentAdd_mem_Gamma_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) (β : F) :
    unipotentAdd (Multiplicative.ofAdd β) ∈ Gamma P 𝔫 cl ↔
      β ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [mem_Gamma_iff]
  simp [unipotentAdd, mem_GL2Plus_iff]
  exact fun _ ↦ ⟨FractionalIdeal.zero_mem _, 1, Units.ext <| by simp⟩

theorem diag_unit_mem_Gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) {ε : (𝓞 F)ˣ}
    (hε : ε ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 ∈ Gamma P 𝔫 cl := by
  rw [mem_Gamma_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_GL2Plus_iff]
    simpa [diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two] using
      NumberField.mem_totallyPositiveIntegerUnits.mp hε
  · simp [diagGLF]
  · simpa [diagGLF] using FractionalIdeal.zero_mem _
  · simpa [diagGLF] using FractionalIdeal.zero_mem _
  · simp [diagGLF]
  · simp [diagGLF]
  · exact ⟨ε, by simp [diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two]⟩

theorem dual_periodIdeal (P : PolarizationData F) (cl : NarrowClassGroup F) :
    FractionalIdeal.dual ℤ ℚ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [periodIdeal, coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
    mul_inv, inv_inv, mul_left_comm,
    mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one]

instance nonempty_polarizationData : Nonempty (PolarizationData F) := by
  choose t ht using fun c : NarrowClassGroup F ↦ NarrowClassGroup.mk_surjective c
  choose ϖ hϖ using fun c : NarrowClassGroup F ↦
    toFractionalIdeal_surjective (polarizationCoordinateIdeal (t c))
  exact ⟨⟨t, ht, ϖ, hϖ⟩⟩

end Lib.HilbertModularForms
