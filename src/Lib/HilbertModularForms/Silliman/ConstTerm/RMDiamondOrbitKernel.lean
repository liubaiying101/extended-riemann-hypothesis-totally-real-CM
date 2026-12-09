module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitGroup
import Mathlib.Tactic.Lemma

/-!
# Kernel Decomposition of `diamondOrbitProj : Γ_dia(c₀) ↠ D₀`

Defines `posCongrScalarSubgroup 𝔫` (totally positive scalar matrices congruent to `1` modulo `𝔫`)
and proves `mem_ker_diamondOrbitProj_iff`:
`ker (diamondOrbitProj P 𝔫 c₀) = posCongrScalarSubgroup 𝔫 · Gamma P 𝔫 c₀`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section DiamondOrbitKernel

variable {F : Type} [Field F] [NumberField F]

/-- Totally positive scalar matrices congruent to `1` modulo `𝔫`. -/
def posCongrScalarSubgroup (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) F) :=
  ((Matrix.GeneralLinearGroup.scalar (Fin 2)).comp
    (congruenceSubgroup (narrowRayModulus 𝔫)).subtype).range

lemma scalarGL_unitEmbedding_mul_primeToIdele_mem_K1 (𝔫 : (Ideal (𝓞 F))⁰)
    (a : congruenceSubgroup (narrowRayModulus 𝔫)) :
    let a_ad : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
    scalarGL (a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) ∈ K1 𝔫 := by
  intro a_ad
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hfid : toFractionalIdeal (a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) = 1 := by
    rw [map_mul, toFractionalIdeal_unitEmbedding, toFractionalIdeal_primeToIdele, coe_rayHom,
      Subgroup.coe_inv, map_inv, mul_inv_cancel]
  have hint : a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹) ∈ integralUnits (𝓞 F) F :=
    (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).le hfid
  refine scalarGL_mem_K1_of_sub_one_mem 𝔫 hint ?_
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v
  rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v.asIdeal ∣ 𝔫.1
  · have hv_one := primeToIdele_apply_eq_one 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹) hv
    have hval_sub : ((a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹) : 𝔸ᶠ[𝓞 F, F]ˣ) :
        𝔸ᶠ[𝓞 F, F]) v - 1 = algebraMap F (v.adicCompletion F) (((a : Fˣ) : F) - 1) := by
      rw [Units.val_mul, FiniteAdeleRing.mul_apply, hv_one, mul_one, map_sub, map_one]
      rfl
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, Subalgebra.coe_sub, Subalgebra.coe_one,
      FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, hval_sub]
    have hval_a : Valued.v (algebraMap F (v.adicCompletion F) (((a : Fˣ) : F) - 1)) =
        v.valuation F (((a : Fˣ) : F) - 1) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (((a : Fˣ) : F) - 1)
    rw [hval_a]
    have hord : adicOrd t v = ((narrowRayModulus 𝔫).exponent v : ℤ) := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0,
        FractionalIdeal.count_coeIdeal (K := F) v (nonZeroDivisors.ne_zero 𝔫.2),
        Modulus.exponent_def, narrowRayModulus_finitePart]
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) =
        WithZero.exp ((narrowRayModulus 𝔫).exponent v : ℤ) := by
      rw [valued_coe_units_inv_apply]
      have hlog : WithZero.log (Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v)) =
          -((narrowRayModulus 𝔫).exponent v : ℤ) := by
        rw [← neg_eq_iff_eq_neg, ← adicOrd_def, hord]
      have hexp := WithZero.exp_log (valued_coe_units_apply_ne_zero t v)
      rw [hlog] at hexp
      rw [← hexp, ← WithZero.exp_neg, neg_neg]
    rw [htv]
    calc WithZero.exp ((narrowRayModulus 𝔫).exponent v : ℤ) * v.valuation F (((a : Fˣ) : F) - 1)
        ≤ WithZero.exp ((narrowRayModulus 𝔫).exponent v : ℤ) *
            WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) :=
          mul_le_mul_of_nonneg_left ((mem_congruenceSubgroup.mp a.2).valuation_sub_one_le hv)
            zero_le
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
      (mem_integralAdeles.mp (sub_mem (mem_integralUnits_iff_val_mem_and_inv_mem.mp hint).1
        (one_mem _)) v)

private lemma diagEmb_scalar_inv (a : Fˣ) :
    diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a)⁻¹ =
      scalarGL (unitEmbedding (𝓞 F) F a)⁻¹ := by
  rw [map_inv, map_inv]; congr 1
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diagEmb, scalarGL, unitEmbedding, Matrix.GeneralLinearGroup.scalar]

lemma posCongrScalarSubgroup_le_diamondOrbitSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    posCongrScalarSubgroup 𝔫 ≤ diamondOrbitSubgroup P 𝔫 c₀ := by
  rintro _ ⟨a, rfl⟩
  let s : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
  let a_ad : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
  have hs_pos : s ∈ GL2Plus F := by
    have hdet : (s.det : F) = ((a : Fˣ) : F) ^ 2 := by
      simp [s, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    rw [mem_GL2Plus_iff, hdet, NumberField.isTotallyPositive_iff]; intro w _
    simp [sq]
  refine ⟨hs_pos, rayHom (narrowRayModulus 𝔫) a⁻¹,
    scalarGL (a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)),
    scalarGL_unitEmbedding_mul_primeToIdele_mem_K1 𝔫 a, ?_⟩
  change componentRep P c₀ * scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) =
    diagEmb s⁻¹ * componentRep P c₀ * scalarGL (a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹))
  rw [diagEmb_scalar_inv, ← scalarGL_comm, mul_assoc, ← map_mul, inv_mul_cancel_left]

lemma Gamma_le_diamondOrbitSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    Gamma P 𝔫 c₀ ≤ diamondOrbitSubgroup P 𝔫 c₀ := by
  intro γ hγ
  obtain ⟨hγp, k, hk, hgk⟩ := hγ
  have h1K : scalarGL (primeToIdele 𝔫 1) ∈ K1 𝔫 :=
    scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv)
  refine ⟨hγp, 1, k * scalarGL (primeToIdele 𝔫 1), mul_mem hk h1K, ?_⟩
  have hinv : diagEmb γ⁻¹ = componentRep P c₀ * k⁻¹ * (componentRep P c₀)⁻¹ := by
    have hgk' : diagEmb γ = componentRep P c₀ * k * (componentRep P c₀)⁻¹ := by
      simpa [MulAut.conj_apply] using hgk.symm
    rw [map_inv, hgk']; simp [mul_assoc]
  rw [hinv]; simp [mul_assoc]

theorem mem_ker_diamondOrbitProj_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (γ : diamondOrbitSubgroup P 𝔫 c₀) :
    γ ∈ (diamondOrbitProj P 𝔫 c₀).ker ↔
      ∃ s ∈ posCongrScalarSubgroup 𝔫, ∃ γ₁ ∈ Gamma P 𝔫 c₀, (γ : GL (Fin 2) F) = s * γ₁ := by
  constructor
  · intro hker
    have hray : diamondOrbitIdeal P 𝔫 c₀ γ ∈ ray (narrowRayModulus 𝔫) :=
      rayClassMk_eq_one_iff.mp (congrArg Subtype.val hker)
    obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hray
    let a : congruenceSubgroup (narrowRayModulus 𝔫) := ⟨x⁻¹, inv_mem (mem_congruenceSubgroup.mpr hx)⟩
    let s : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
    have hs_mem : s ∈ posCongrScalarSubgroup 𝔫 := ⟨a, rfl⟩
    let s_sub : diamondOrbitSubgroup P 𝔫 c₀ :=
      ⟨s, posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs_mem⟩
    have ha_id : rayHom (narrowRayModulus 𝔫) a⁻¹ = diamondOrbitIdeal P 𝔫 c₀ γ := by
      apply Subtype.ext; apply Units.ext; simpa [a] using hxI
    have hs_id : diamondOrbitIdeal P 𝔫 c₀ s_sub = diamondOrbitIdeal P 𝔫 c₀ γ := by
      let a_ad : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
      rw [← ha_id]
      exact diamondOrbitIdeal_eq s_sub (scalarGL_unitEmbedding_mul_primeToIdele_mem_K1 𝔫 a)
        (by change componentRep P c₀ * scalarGL (primeToIdele 𝔫 (rayHom _ a⁻¹)) =
              diagEmb s⁻¹ * componentRep P c₀ * scalarGL (a_ad * primeToIdele 𝔫 (rayHom _ a⁻¹))
            rw [diagEmb_scalar_inv, ← scalarGL_comm, mul_assoc, ← map_mul, inv_mul_cancel_left])
    let γ₁ : diamondOrbitSubgroup P 𝔫 c₀ := s_sub⁻¹ * γ
    have hγ₁_id : diamondOrbitIdeal P 𝔫 c₀ γ₁ = 1 := by simp [γ₁, hs_id]
    obtain ⟨u, hu, heq⟩ := Classical.choose_spec γ₁.2.2
    have h1 : diamondOrbitIdeal P 𝔫 c₀ γ₁ = Classical.choose γ₁.2.2 := rfl
    rw [← h1, hγ₁_id] at heq
    have h1K : scalarGL (primeToIdele 𝔫 1) ∈ K1 𝔫 :=
      scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
        (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv)
    have hγ₁_Gamma : (γ₁ : GL (Fin 2) F) ∈ Gamma P 𝔫 c₀ := by
      refine ⟨γ₁.2.1, u * (scalarGL (primeToIdele 𝔫 1))⁻¹, mul_mem hu (inv_mem h1K), ?_⟩
      change componentRep P c₀ * (u * (scalarGL (primeToIdele 𝔫 1))⁻¹) * (componentRep P c₀)⁻¹ =
        diagEmb (γ₁ : GL (Fin 2) F)
      have hinv := congrArg (fun z ↦ z * (scalarGL (primeToIdele 𝔫 1))⁻¹ * (componentRep P c₀)⁻¹) heq.symm
      have hL : diagEmb (γ₁ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * u *
          (scalarGL (primeToIdele 𝔫 1))⁻¹ * (componentRep P c₀)⁻¹ =
          diagEmb (γ₁ : GL (Fin 2) F)⁻¹ *
            (componentRep P c₀ * (u * (scalarGL (primeToIdele 𝔫 1))⁻¹) * (componentRep P c₀)⁻¹) := by
        simp [mul_assoc]
      have hR : componentRep P c₀ * scalarGL (primeToIdele 𝔫 1) *
          (scalarGL (primeToIdele 𝔫 1))⁻¹ * (componentRep P c₀)⁻¹ = 1 := by
        simp [mul_assoc]
      rw [hL, hR] at hinv
      have := congrArg (fun z ↦ diagEmb (γ₁ : GL (Fin 2) F) * z) hinv
      simpa [← mul_assoc, ← map_mul] using this
    exact ⟨s, hs_mem, γ₁, hγ₁_Gamma, by simp [γ₁, s_sub]⟩
  · rintro ⟨_, ⟨a, rfl⟩, γ₁, hγ₁, hEq⟩
    let s : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
    let s_sub : diamondOrbitSubgroup P 𝔫 c₀ :=
      ⟨s, posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ ⟨a, rfl⟩⟩
    let γ₁_sub : diamondOrbitSubgroup P 𝔫 c₀ :=
      ⟨γ₁, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hγ₁⟩
    have hsub_eq : γ = s_sub * γ₁_sub := Subtype.ext hEq
    rw [hsub_eq, MonoidHom.mem_ker, map_mul]
    have hs_ker : diamondOrbitProj P 𝔫 c₀ s_sub = 1 := by
      apply Subtype.ext; change rayClassMk (narrowRayModulus 𝔫) (diamondOrbitIdeal P 𝔫 c₀ s_sub) = 1
      let a_ad : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
      rw [diamondOrbitIdeal_eq s_sub (scalarGL_unitEmbedding_mul_primeToIdele_mem_K1 𝔫 a)
        (by change componentRep P c₀ * scalarGL (primeToIdele 𝔫 (rayHom _ a⁻¹)) =
              diagEmb s⁻¹ * componentRep P c₀ * scalarGL (a_ad * primeToIdele 𝔫 (rayHom _ a⁻¹))
            rw [diagEmb_scalar_inv, ← scalarGL_comm, mul_assoc, ← map_mul, inv_mul_cancel_left])]
      exact rayClassMk_eq_one_iff.mpr (mem_ray_iff.mpr ⟨(a⁻¹ : congruenceSubgroup (narrowRayModulus 𝔫)),
        mem_congruenceSubgroup.mp (a⁻¹).2, by rw [coe_rayHom]⟩)
    have hγ₁_ker : diamondOrbitProj P 𝔫 c₀ γ₁_sub = 1 := by
      apply Subtype.ext; change rayClassMk (narrowRayModulus 𝔫) (diamondOrbitIdeal P 𝔫 c₀ γ₁_sub) = 1
      obtain ⟨_, k, hk, hgk⟩ := hγ₁
      have h1K : scalarGL (primeToIdele 𝔫 1) ∈ K1 𝔫 :=
        scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
          (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv)
      rw [diamondOrbitIdeal_eq γ₁_sub (mul_mem hk h1K) (by
        have hinv : diagEmb γ₁⁻¹ = componentRep P c₀ * k⁻¹ * (componentRep P c₀)⁻¹ := by
          have hgk' : diagEmb γ₁ = componentRep P c₀ * k * (componentRep P c₀)⁻¹ := by
            simpa [MulAut.conj_apply] using hgk.symm
          rw [map_inv, hgk']; simp [mul_assoc]
        change componentRep P c₀ * scalarGL (primeToIdele 𝔫 1) =
          diagEmb γ₁⁻¹ * componentRep P c₀ * (k * scalarGL (primeToIdele 𝔫 1))
        rw [hinv]; simp [mul_assoc]), map_one]
    rw [hs_ker, hγ₁_ker, mul_one]

end DiamondOrbitKernel

end Lib.HilbertModularForms.Silliman.ConstTerm
