module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry

/-!
# Level Structure of `GammaPrincipal P 𝔪 cl` inside `GammaPrincipal P 1 cl`

For the full lattice stabiliser `GammaPrincipal P 1 cl` on the component `cl`:

1. `gammaPrincipal_le_one`: `GammaPrincipal P 𝔪 cl ≤ GammaPrincipal P 1 cl`.
2. `conj_mem_gammaPrincipal`: `GammaPrincipal P 1 cl` normalises `GammaPrincipal P 𝔪 cl`
   (the principal level is the image of the kernel of reduction on `GL₂(Ô)`).
3. `finiteIndex_gammaPrincipal_in_one`: `GammaPrincipal P 𝔪 cl` has finite index in
   `GammaPrincipal P 1 cl` (finite coset cover of `GL₂(Ô)` modulo `K(𝔪)`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification TauCeti
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Unfolded membership in `GammaPrincipal P 𝔪 cl`. -/
theorem mem_gammaPrincipal_iff_exists_conj (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} :
    γ ∈ GammaPrincipal P 𝔪 cl ↔ γ ∈ GL2Plus F ∧ ∃ k ∈ principalLevel F (Fin 2) 𝔪.1,
      componentRep P cl * k * (componentRep P cl)⁻¹ = diagEmb γ :=
  Iff.rfl

omit [NumberField F] [NumberField.IsTotallyReal F] in
theorem one_coe_eq_top : ((1 : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) = ⊤ := by
  rw [Submonoid.coe_one, Ideal.one_eq_top]

omit [NumberField.IsTotallyReal F] in
/-- Every principal congruence subgroup lies in the full lattice stabiliser. -/
theorem gammaPrincipal_le_one (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) : GammaPrincipal P 𝔪 cl ≤ GammaPrincipal P 1 cl :=
  inf_le_inf_left _ (Subgroup.comap_mono (Subgroup.map_mono
    (principalLevel_mono F (Fin 2) (by rw [one_coe_eq_top]; exact le_top))))

omit [NumberField.IsTotallyReal F] in
/-- The full lattice stabiliser `GammaPrincipal P 1 cl` normalises `GammaPrincipal P 𝔪 cl`. -/
theorem conj_mem_gammaPrincipal (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) {g γ : GL (Fin 2) F} (hg : g ∈ GammaPrincipal P 1 cl)
    (hγ : γ ∈ GammaPrincipal P 𝔪 cl) : g * γ * g⁻¹ ∈ GammaPrincipal P 𝔪 cl := by
  obtain ⟨hg_pos, kg, hkg, hg_eq⟩ := (mem_gammaPrincipal_iff_exists_conj P 1 cl).mp hg
  obtain ⟨hγ_pos, kγ, hkγ, hγ_eq⟩ := (mem_gammaPrincipal_iff_exists_conj P 𝔪 cl).mp hγ
  rw [one_coe_eq_top, principalLevel_top] at hkg
  obtain ⟨u, rfl⟩ := hkg
  rw [principalLevel_eq_map_ker] at hkγ
  obtain ⟨v, hv, rfl⟩ := hkγ
  refine (mem_gammaPrincipal_iff_exists_conj P 𝔪 cl).mpr
    ⟨mul_mem (mul_mem hg_pos hγ_pos) (inv_mem hg_pos), integralGL F (Fin 2) (u * v * u⁻¹), ?_, ?_⟩
  · rw [principalLevel_eq_map_ker]
    exact Subgroup.mem_map_of_mem _ ((MonoidHom.normal_ker _).conj_mem v hv u)
  · rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, ← hg_eq, ← hγ_eq]
    group

/-- `GammaPrincipal P 𝔪 cl` has finite index in the full lattice stabiliser
`GammaPrincipal P 1 cl`. -/
theorem finiteIndex_gammaPrincipal_in_one (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) :
    ((GammaPrincipal P 𝔪 cl).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex := by
  classical
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  obtain ⟨U, hU⟩ := exists_finset_integralGL_cover (F := F) 𝔪.1 h𝔪0
  have hex (g : GammaPrincipal P 1 cl) : ∃ u : GL (Fin 2) (integralAdeles (𝓞 F) F),
      componentRep P cl * integralGL F (Fin 2) u * (componentRep P cl)⁻¹ =
        diagEmb (g : GL (Fin 2) F) := by
    obtain ⟨-, k, hk, hk_eq⟩ := (mem_gammaPrincipal_iff_exists_conj P 1 cl).mp g.2
    rw [one_coe_eq_top, principalLevel_top] at hk
    obtain ⟨u, rfl⟩ := hk
    exact ⟨u, hk_eq⟩
  choose ug hug using hex
  choose u₀ hu₀U hu₀ using fun g : GammaPrincipal P 1 cl ↦ hU (ug g)
  let f : GammaPrincipal P 1 cl → {x // x ∈ U} := fun g ↦ ⟨u₀ g, hu₀U g⟩
  have hf (a b : GammaPrincipal P 1 cl) (hab : f a = f b) :
      a⁻¹ * b ∈ (GammaPrincipal P 𝔪 cl).subgroupOf (GammaPrincipal P 1 cl) := by
    have hu₀_eq : u₀ a = u₀ b := congrArg Subtype.val hab
    have hk : integralGL F (Fin 2) ((ug a)⁻¹ * ug b) ∈ principalLevel F (Fin 2) 𝔪.1 := by
      have h1 := hu₀ a
      have h2 := hu₀ b
      rw [hu₀_eq] at h1
      have h3 := mul_mem (inv_mem h1) h2
      rwa [← map_inv, ← map_mul, show ((u₀ b)⁻¹ * ug a)⁻¹ * ((u₀ b)⁻¹ * ug b) =
        (ug a)⁻¹ * ug b by group] at h3
    refine Subgroup.mem_subgroupOf.mpr ((mem_gammaPrincipal_iff_exists_conj P 𝔪 cl).mpr
      ⟨(a⁻¹ * b).2.1, _, hk, ?_⟩)
    have hd : diagEmb ((a⁻¹ * b : GammaPrincipal P 1 cl) : GL (Fin 2) F) =
        (diagEmb (a : GL (Fin 2) F))⁻¹ * diagEmb (b : GL (Fin 2) F) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    rw [hd, ← hug a, ← hug b, map_mul, map_inv]
    group
  have hinj : Function.Injective fun q : GammaPrincipal P 1 cl ⧸
      (GammaPrincipal P 𝔪 cl).subgroupOf (GammaPrincipal P 1 cl) ↦ f (Quotient.out q) :=
    fun q q' hqq' ↦ by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact QuotientGroup.eq.mpr (hf _ _ hqq')
  have : Finite (GammaPrincipal P 1 cl ⧸
      (GammaPrincipal P 𝔪 cl).subgroupOf (GammaPrincipal P 1 cl)) := Finite.of_injective _ hinj
  exact Subgroup.finiteIndex_of_finite_quotient

end Lib.HilbertModularForms.Silliman.Rationality
