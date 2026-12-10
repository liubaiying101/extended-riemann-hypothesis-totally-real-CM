module

public import Lib.HilbertModularForms.Analytic.PolarizationData
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
import Lib.HilbertModularForms.Analytic.Components
import Mathlib.Tactic.Lemma

/-!
# Diamond-Orbit Arithmetic Subgroup `Γ_dia(c₀)` and Surjection to `D₀`

For any polarization datum `P`, nonzero ideal `𝔫` (even or odd), and narrow class `c₀ ∈ Cl⁺(F)`:
1. `sqClass 𝔫 : NarrowRayClassGroup 𝔫 →* NarrowClassGroup F` (`d ↦ (narrowRayToNarrowClass 𝔫 d)⁻¹ ^ 2`)
   and its kernel `diamondStab 𝔫 := (sqClass 𝔫).ker`.
2. `diamondOrbitSubgroup P 𝔫 c₀ ≤ GL₂⁺(F)`, `diamondOrbitIdeal`, and the surjective homomorphism
   `diamondOrbitProj P 𝔫 c₀ : diamondOrbitSubgroup P 𝔫 c₀ →* diamondStab 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section DiamondOrbitGroup

variable {F : Type} [Field F] [NumberField F]

/-- Forgetful surjection `NarrowRayClassGroup 𝔫 →* NarrowClassGroup F`. -/
def narrowRayToNarrowClass (𝔫 : (Ideal (𝓞 F))⁰) :
    NarrowRayClassGroup 𝔫 →* NarrowClassGroup F :=
  narrowEquivNarrowClassGroup.toMonoidHom.comp
    (classMap ((Modulus.dvd_iff (K := F) (𝔪 := narrowModulus F) (𝔫 := narrowRayModulus 𝔫)).mpr
      ⟨by rw [narrowModulus_finitePart, narrowRayModulus_finitePart]; exact Ideal.dvd_iff_le.mpr le_top,
        Finset.Subset.refl _⟩))

@[simp]
theorem narrowRayToNarrowClass_rayClassMk (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    narrowRayToNarrowClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) =
      NarrowClassGroup.mk (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by
  dsimp only [narrowRayToNarrowClass, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [classMap_rayClassMk, narrowEquivNarrowClassGroup_rayClassMk,
    TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion]

/-- Square-class homomorphism `d ↦ (narrowRayToNarrowClass 𝔫 d)⁻¹ ^ 2` giving the `D`-action on
`NarrowClassGroup F` induced by `diamond 𝔫 𝔞`. -/
def sqClass (𝔫 : (Ideal (𝓞 F))⁰) : NarrowRayClassGroup 𝔫 →* NarrowClassGroup F where
  toFun d := (narrowRayToNarrowClass 𝔫 d)⁻¹ ^ 2
  map_one' := by simp
  map_mul' a b := by rw [map_mul, mul_inv, mul_pow]

/-- Stabilizer `D₀ := ker (sqClass 𝔫) ≤ NarrowRayClassGroup 𝔫` of every narrow class under the
diamond action. -/
def diamondStab (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (NarrowRayClassGroup 𝔫) :=
  (sqClass 𝔫).ker

lemma scalarGL_comm (x : 𝔸ᶠ[𝓞 F, F]ˣ) (M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    M * scalarGL x = scalarGL x * M := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarGL, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma scalarGL_mem_K1_of_idele_one (𝔫 : (Ideal (𝓞 F))⁰) {x : 𝔸ᶠ[𝓞 F, F]ˣ}
    (hx_id : toFractionalIdeal x = 1)
    (hx_v : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (x : 𝔸ᶠ[𝓞 F, F]) v = 1) :
    scalarGL x ∈ K1 𝔫 := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hx_int : x ∈ integralUnits (𝓞 F) F :=
    (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).le hx_id
  have hx_O : (x : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralUnits_iff_val_mem_and_inv_mem.mp hx_int).1
  refine scalarGL_mem_K1_of_sub_one_mem 𝔫 hx_int ?_
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v
  rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v.asIdeal ∣ 𝔫.1
  · simp [hx_v v hv, zero_mem]
  · have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
      (mem_integralAdeles.mp (sub_mem hx_O (one_mem _)) v)

/-- Double-coset decomposition of `componentRep P c * scalarGL (primeToIdele 𝔫 𝔞)` pins down the
target narrow class as `sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) * c`. -/
theorem exists_decomp_componentRep_mul_scalarGL (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    ∃ γ ∈ GL2Plus F, ∃ u ∈ K1 𝔫,
      componentRep P c * scalarGL (primeToIdele 𝔫 𝔞) =
        diagEmb γ * componentRep P (sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) * c) * u := by
  let g := componentRep P c * scalarGL (primeToIdele 𝔫 𝔞)
  obtain ⟨c', ⟨γ, hγ, u, hu, hg⟩, -⟩ := exists_eq_mul_componentRep_mul P 𝔫 g
  have hdet : toFractionalIdeal g.det =
      toFractionalIdeal (P.ϖ c) * (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2 := by
    have h1 : g.det = P.ϖ c * (primeToIdele 𝔫 𝔞) ^ 2 := by
      simp only [g, map_mul, componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, scalarGL,
        Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    rw [h1, map_mul, map_pow, toFractionalIdeal_primeToIdele]
  have hdet2 : toFractionalIdeal g.det =
      toPrincipalIdeal (𝓞 F) F γ.det * toFractionalIdeal (P.ϖ c') := by
    have h1 : g.det = unitEmbedding (𝓞 F) F γ.det * P.ϖ c' * u.det := by
      rw [hg]; simp [map_mul, diagEmb, Matrix.GeneralLinearGroup.map_det, componentRep, diagGL,
        TauCeti.det_diagGL, Fin.prod_univ_two, unitEmbedding]
    have hu1 : toFractionalIdeal u.det = 1 :=
      (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge
        (det_K1 𝔫 ▸ Subgroup.mem_map_of_mem _ hu)
    rw [h1, map_mul, map_mul, toFractionalIdeal_unitEmbedding, hu1, mul_one]
  have hc'_eq : c' = sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) * c := by
    let diffInv : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
      (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), mem_nonZeroDivisors_of_ne_zero (by
        simpa [Ideal.zero_eq_bot] using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))⟩)⁻¹
    have hpol (x : NarrowClassGroup F) :
        toFractionalIdeal (P.ϖ x) = (P.t x)⁻¹ * diffInv := by
      rw [P.toFractionalIdeal_ϖ x]; apply Units.ext
      rw [coe_polarizationCoordinateIdeal, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0,
        coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F), inv_inv]
    have hrel := hdet.symm.trans hdet2
    rw [hpol c, hpol c'] at hrel
    have hrel2 : (P.t c)⁻¹ * (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2 =
        toPrincipalIdeal (𝓞 F) F γ.det * (P.t c')⁻¹ := by
      have h' : ((P.t c)⁻¹ * (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2) * diffInv =
          (toPrincipalIdeal (𝓞 F) F γ.det * (P.t c')⁻¹) * diffInv := by
        rw [mul_right_comm, mul_assoc (toPrincipalIdeal (𝓞 F) F γ.det)]
        exact hrel
      exact mul_right_cancel h'
    have hrel3 : P.t c' = toPrincipalIdeal (𝓞 F) F γ.det *
        (((𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹) ^ 2 * P.t c) := by
      have h1 := congrArg (fun x ↦ P.t c' * ((𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹) ^ 2 * P.t c * x) hrel2
      have hL : P.t c' * ((𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹) ^ 2 * P.t c *
          ((P.t c)⁻¹ * (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2) = P.t c' := by
        rw [mul_assoc _ (P.t c), ← mul_assoc (P.t c), mul_inv_cancel, one_mul,
          mul_assoc (P.t c'), ← mul_pow, inv_mul_cancel, one_pow, mul_one]
      have hR : P.t c' * ((𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹) ^ 2 * P.t c *
          (toPrincipalIdeal (𝓞 F) F γ.det * (P.t c')⁻¹) =
          toPrincipalIdeal (𝓞 F) F γ.det * (((𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹) ^ 2 * P.t c) := by
        rw [mul_comm (toPrincipalIdeal (𝓞 F) F γ.det), ← mul_assoc, mul_comm _ (P.t c')⁻¹,
          ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_comm]
      rw [hL, hR] at h1
      exact h1
    have hmk := congrArg NarrowClassGroup.mk hrel3
    rw [P.mk_t c', map_mul, map_mul, map_pow, map_inv, P.mk_t c,
      NarrowClassGroup.mk_eq_one_iff.mpr (mem_narrowPrincipalSubgroup.mpr ⟨γ.det, mem_GL2Plus_iff.mp hγ, rfl⟩),
      one_mul] at hmk
    simpa [sqClass] using hmk
  exact ⟨γ, hγ, u, hu, hc'_eq ▸ hg⟩

private lemma primeToIdele_mul_err_mem_K1 (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)) :
    let err : 𝔸ᶠ[𝓞 F, F]ˣ :=
      (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))⁻¹ * (primeToIdele 𝔫 𝔞₂ * primeToIdele 𝔫 𝔞₁)
    scalarGL err⁻¹ ∈ K1 𝔫 := by
  intro err
  refine scalarGL_mem_K1_of_idele_one 𝔫 ?_ fun v hv ↦ ?_
  · rw [map_inv, map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele,
      toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, Subgroup.coe_mul,
      mul_inv_rev, inv_inv, mul_inv_rev, mul_comm (𝔞₁.1)⁻¹, ← mul_assoc,
      mul_assoc (𝔞₂.1)⁻¹, inv_mul_cancel, mul_one, inv_mul_cancel]
  · rw [coe_units_inv_apply, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
      Units.val_mul, FiniteAdeleRing.mul_apply, primeToIdele_apply_eq_one 𝔫 (𝔞₁ * 𝔞₂) hv,
      primeToIdele_apply_eq_one 𝔫 𝔞₂ hv, primeToIdele_apply_eq_one 𝔫 𝔞₁ hv]
    simp

/-- Arithmetic diamond-orbit group `Γ_dia(c₀) ≤ GL₂⁺(F)`: matrices realizing a diamond translate on
component `c₀` (with `γ⁻¹` convention matching left `Aut`-action `σ₀(g) : τ ↦ γ • τ`). -/
def diamondOrbitSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) where
  carrier := {γ | γ ∈ GL2Plus F ∧ ∃ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫), ∃ u ∈ K1 𝔫,
    componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb γ⁻¹ * componentRep P c₀ * u}
  one_mem' := ⟨one_mem _, 1, scalarGL (primeToIdele 𝔫 1),
    scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv), by simp⟩
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    rcases h₁ with ⟨h1p, 𝔞₁, u₁, hu₁, heq₁⟩; rcases h₂ with ⟨h2p, 𝔞₂, u₂, hu₂, heq₂⟩
    let err : 𝔸ᶠ[𝓞 F, F]ˣ := (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))⁻¹ * (primeToIdele 𝔫 𝔞₂ * primeToIdele 𝔫 𝔞₁)
    refine ⟨mul_mem h1p h2p, 𝔞₁ * 𝔞₂, u₁ * u₂ * scalarGL err⁻¹,
      mul_mem (mul_mem hu₁ hu₂) (primeToIdele_mul_err_mem_K1 𝔫 𝔞₁ 𝔞₂), ?_⟩
    have hprod : scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂)) =
        scalarGL (primeToIdele 𝔫 𝔞₂) * scalarGL (primeToIdele 𝔫 𝔞₁) * scalarGL err⁻¹ := by
      rw [← map_mul, ← map_mul]; congr 1
      dsimp only [err]; rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    calc componentRep P c₀ * scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))
        = (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞₂)) *
            scalarGL (primeToIdele 𝔫 𝔞₁) * scalarGL err⁻¹ := by rw [hprod]; simp only [mul_assoc]
      _ = diagEmb γ₂⁻¹ * (componentRep P c₀ * (u₂ * scalarGL (primeToIdele 𝔫 𝔞₁))) *
            scalarGL err⁻¹ := by rw [heq₂]; simp only [mul_assoc]
      _ = diagEmb γ₂⁻¹ * ((componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞₁)) * u₂) *
            scalarGL err⁻¹ := by rw [scalarGL_comm _ u₂]; simp only [mul_assoc]
      _ = diagEmb (γ₁ * γ₂)⁻¹ * componentRep P c₀ * (u₁ * u₂ * scalarGL err⁻¹) := by
            rw [heq₁]; simp only [← mul_assoc]; rw [← map_mul diagEmb, ← mul_inv_rev]
  inv_mem' {γ} hγ := by
    rcases hγ with ⟨hp, 𝔞, u, hu, heq⟩
    let err : 𝔸ᶠ[𝓞 F, F]ˣ := (primeToIdele 𝔫 𝔞⁻¹)⁻¹ * (primeToIdele 𝔫 𝔞)⁻¹
    have herr_K1 : scalarGL err⁻¹ ∈ K1 𝔫 := scalarGL_mem_K1_of_idele_one 𝔫
      (by rw [map_inv, map_mul, map_inv, map_inv, toFractionalIdeal_primeToIdele,
            toFractionalIdeal_primeToIdele, Subgroup.coe_inv, inv_inv, mul_inv_cancel, inv_one])
      (fun v hv ↦ by
        rw [coe_units_inv_apply, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
          coe_units_inv_apply, primeToIdele_apply_eq_one 𝔫 𝔞⁻¹ hv,
          primeToIdele_apply_eq_one 𝔫 𝔞 hv]
        simp)
    refine ⟨inv_mem hp, 𝔞⁻¹, u⁻¹ * scalarGL err⁻¹, mul_mem (inv_mem hu) herr_K1, ?_⟩
    have hprod : scalarGL (primeToIdele 𝔫 𝔞⁻¹) = (scalarGL (primeToIdele 𝔫 𝔞))⁻¹ * scalarGL err⁻¹ := by
      rw [← map_inv, ← map_mul]; congr 1; simp [err]
    have h2 : componentRep P c₀ * (scalarGL (primeToIdele 𝔫 𝔞))⁻¹ =
        diagEmb γ * componentRep P c₀ * u⁻¹ := by
      have h1 := congrArg (fun z ↦ diagEmb γ * z * (scalarGL (primeToIdele 𝔫 𝔞))⁻¹ * u⁻¹) heq
      have hL : diagEmb γ * (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞)) *
          (scalarGL (primeToIdele 𝔫 𝔞))⁻¹ * u⁻¹ = diagEmb γ * componentRep P c₀ * u⁻¹ := by
        simp [mul_assoc]
      have hR : diagEmb γ * (diagEmb γ⁻¹ * componentRep P c₀ * u) *
          (scalarGL (primeToIdele 𝔫 𝔞))⁻¹ * u⁻¹ =
          componentRep P c₀ * (scalarGL (primeToIdele 𝔫 𝔞))⁻¹ := by
        calc diagEmb γ * (diagEmb γ⁻¹ * componentRep P c₀ * u) *
              (scalarGL (primeToIdele 𝔫 𝔞))⁻¹ * u⁻¹
            = (diagEmb γ * diagEmb γ⁻¹) * componentRep P c₀ *
                (u * scalarGL (primeToIdele 𝔫 𝔞)⁻¹ * u⁻¹) := by
              rw [← map_inv scalarGL]; simp only [mul_assoc]
          _ = componentRep P c₀ * (scalarGL (primeToIdele 𝔫 𝔞)⁻¹ * u * u⁻¹) := by
              rw [← map_mul, mul_inv_cancel, map_one, one_mul, scalarGL_comm]
          _ = componentRep P c₀ * (scalarGL (primeToIdele 𝔫 𝔞))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel, mul_one, map_inv]
      exact hR.symm.trans (h1.symm.trans hL)
    rw [inv_inv, hprod, ← mul_assoc, h2, mul_assoc]

lemma diamondOrbit_ideal_unique (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {γ : GL (Fin 2) F}
    {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)} {u₁ u₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu₁ : u₁ ∈ K1 𝔫) (hu₂ : u₂ ∈ K1 𝔫)
    (h₁ : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞₁) = diagEmb γ⁻¹ * componentRep P c₀ * u₁)
    (h₂ : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞₂) = diagEmb γ⁻¹ * componentRep P c₀ * u₂) :
    𝔞₁ = 𝔞₂ := by
  have h3 : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞₁) * u₁⁻¹ =
      componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞₂) * u₂⁻¹ := by
    rw [h₁, h₂]; simp [mul_assoc]
  have h4 := congrArg (fun z ↦ (componentRep P c₀)⁻¹ * z) h3
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at h4
  have h5 := congrArg (fun z ↦ (scalarGL (primeToIdele 𝔫 𝔞₂))⁻¹ * z * u₁) h4
  have hsc : scalarGL ((primeToIdele 𝔫 𝔞₂)⁻¹ * primeToIdele 𝔫 𝔞₁) = u₂⁻¹ * u₁ := by
    rw [map_mul, map_inv]
    have hL : (scalarGL (primeToIdele 𝔫 𝔞₂))⁻¹ * (scalarGL (primeToIdele 𝔫 𝔞₁) * u₁⁻¹) * u₁ =
        (scalarGL (primeToIdele 𝔫 𝔞₂))⁻¹ * scalarGL (primeToIdele 𝔫 𝔞₁) := by
      simp [mul_assoc]
    have hR : (scalarGL (primeToIdele 𝔫 𝔞₂))⁻¹ * (scalarGL (primeToIdele 𝔫 𝔞₂) * u₂⁻¹) * u₁ =
        u₂⁻¹ * u₁ := by
      simp [← mul_assoc]
    rw [← hL, h5, hR]
  have hK : scalarGL ((primeToIdele 𝔫 𝔞₂)⁻¹ * primeToIdele 𝔫 𝔞₁) ∈ K1 𝔫 :=
    hsc ▸ mul_mem (inv_mem hu₂) hu₁
  rw [K1, mem_level1_iff] at hK
  have hint : (primeToIdele 𝔫 𝔞₂)⁻¹ * primeToIdele 𝔫 𝔞₁ ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem]
    refine ⟨?_, ?_⟩
    · simpa [scalarGL, Matrix.GeneralLinearGroup.scalar] using hK.1 0 0
    · have h0 := hK.2.1 0 0
      rw [← map_inv (scalarGL (F := F))] at h0
      simpa [scalarGL, Matrix.GeneralLinearGroup.scalar] using h0
  have hfid : toFractionalIdeal ((primeToIdele 𝔫 𝔞₂)⁻¹ * primeToIdele 𝔫 𝔞₁) = 1 :=
    (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge hint
  rw [map_mul, map_inv, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele,
    inv_mul_eq_one] at hfid
  exact Subtype.ext hfid.symm

/-- Unique prime-to-`𝔫` fractional ideal associated to `γ ∈ diamondOrbitSubgroup P 𝔫 c₀`. -/
def diamondOrbitIdeal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    diamondOrbitSubgroup P 𝔫 c₀ →* idealsPrimeTo (narrowRayModulus 𝔫) where
  toFun γ := Classical.choose γ.2.2
  map_one' := by
    obtain ⟨u, hu, heq⟩ := Classical.choose_spec (1 : diamondOrbitSubgroup P 𝔫 c₀).2.2
    exact diamondOrbit_ideal_unique P 𝔫 c₀ hu
      (scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
        (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv)) heq (by simp)
  map_mul' γ₁ γ₂ := by
    obtain ⟨u₁₂, hu₁₂, heq₁₂⟩ := Classical.choose_spec (γ₁ * γ₂).2.2
    obtain ⟨u₁, hu₁, heq₁⟩ := Classical.choose_spec γ₁.2.2
    obtain ⟨u₂, hu₂, heq₂⟩ := Classical.choose_spec γ₂.2.2
    let 𝔞₁ := Classical.choose γ₁.2.2; let 𝔞₂ := Classical.choose γ₂.2.2
    let err : 𝔸ᶠ[𝓞 F, F]ˣ := (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))⁻¹ * (primeToIdele 𝔫 𝔞₂ * primeToIdele 𝔫 𝔞₁)
    have heq_prod : componentRep P c₀ * scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂)) =
        diagEmb (γ₁ * γ₂ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * (u₁ * u₂ * scalarGL err⁻¹) := by
      have hprod : scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂)) =
          scalarGL (primeToIdele 𝔫 𝔞₂) * scalarGL (primeToIdele 𝔫 𝔞₁) * scalarGL err⁻¹ := by
        rw [← map_mul, ← map_mul]; congr 1
        dsimp only [err]; rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      calc componentRep P c₀ * scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))
          = (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞₂)) *
              scalarGL (primeToIdele 𝔫 𝔞₁) * scalarGL err⁻¹ := by rw [hprod]; simp only [mul_assoc]
        _ = diagEmb (γ₂ : GL (Fin 2) F)⁻¹ * (componentRep P c₀ * (u₂ * scalarGL (primeToIdele 𝔫 𝔞₁))) *
              scalarGL err⁻¹ := by rw [heq₂]; simp only [mul_assoc]
        _ = diagEmb (γ₂ : GL (Fin 2) F)⁻¹ * ((componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞₁)) * u₂) *
              scalarGL err⁻¹ := by rw [scalarGL_comm _ u₂]; simp only [mul_assoc]
        _ = diagEmb (γ₁ * γ₂ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * (u₁ * u₂ * scalarGL err⁻¹) := by
              rw [heq₁]; simp only [← mul_assoc]; rw [← map_mul diagEmb, ← mul_inv_rev]
    exact diamondOrbit_ideal_unique P 𝔫 c₀ hu₁₂
      (mul_mem (mul_mem hu₁ hu₂) (primeToIdele_mul_err_mem_K1 𝔫 𝔞₁ 𝔞₂)) heq₁₂ heq_prod

lemma diamondOrbitIdeal_eq {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} (γ : diamondOrbitSubgroup P 𝔫 c₀)
    {𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫)
    (heq : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb (γ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * u) :
    diamondOrbitIdeal P 𝔫 c₀ γ = 𝔞 := by
  obtain ⟨u₀, hu₀, heq₀⟩ := Classical.choose_spec γ.2.2
  exact diamondOrbit_ideal_unique P 𝔫 c₀ hu₀ hu heq₀ heq

/-- Surjective projection `diamondOrbitSubgroup P 𝔫 c₀ →* diamondStab 𝔫`. -/
def diamondOrbitProj (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    diamondOrbitSubgroup P 𝔫 c₀ →* diamondStab 𝔫 :=
  MonoidHom.codRestrict ((rayClassMk (narrowRayModulus 𝔫)).comp (diamondOrbitIdeal P 𝔫 c₀))
    (diamondStab 𝔫) fun γ ↦ by
      obtain ⟨u, hu, heq⟩ := Classical.choose_spec γ.2.2
      let 𝔞 := Classical.choose γ.2.2
      obtain ⟨γ', hγ', u', hu', heq'⟩ := exists_decomp_componentRep_mul_scalarGL P 𝔫 c₀ 𝔞
      obtain ⟨c', -, hc'_uniq⟩ := exists_eq_mul_componentRep_mul P 𝔫
        (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞))
      have hc1 : c₀ = c' := hc'_uniq c₀ ⟨(γ : GL (Fin 2) F)⁻¹, inv_mem γ.2.1, u, hu, heq⟩
      have hc2 : sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) * c₀ = c' :=
        hc'_uniq _ ⟨γ', hγ', u', hu', heq'⟩
      have hmul : sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) * c₀ = 1 * c₀ := by
        rw [one_mul, hc2, ← hc1]
      exact mul_right_cancel hmul

theorem diamondOrbitProj_surjective (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    Function.Surjective (diamondOrbitProj P 𝔫 c₀) := by
  rintro ⟨d, hd⟩
  obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d
  obtain ⟨γ, hγ, u, hu, heq⟩ := exists_decomp_componentRep_mul_scalarGL P 𝔫 c₀ 𝔞
  rw [show sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) = 1 from hd, one_mul] at heq
  let γ' : diamondOrbitSubgroup P 𝔫 c₀ := ⟨γ⁻¹, inv_mem hγ, 𝔞, u, hu, by simpa using heq⟩
  refine ⟨γ', Subtype.ext ?_⟩
  change rayClassMk (narrowRayModulus 𝔫) (diamondOrbitIdeal P 𝔫 c₀ γ') = _
  rw [diamondOrbitIdeal_eq γ' hu (by simpa [γ'] using heq)]

end DiamondOrbitGroup

end Lib.HilbertModularForms.Silliman.ConstTerm
