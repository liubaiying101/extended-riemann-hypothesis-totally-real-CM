module

public import Lib.HilbertGalois.Quaternion.LevelIsotypic
import Lib.HilbertGalois.Quaternion.HilbertIdentityThm
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Finite-dimensionality of `M_k(quadRamCore)` and `S_k(quadRamBaseSubgroup)`

Proves `finiteDimensional_modularFormsIso` by squaring/multiplying a fixed nonzero component
function into `ModularForms (k + k) (K1 (quadRamModulus F d 𝔫))` and applying the identity
theorem (`IsHolomorphic.eq_zero_of_mul_eq_zero`), and deduces:
* `finiteDimensional_modularForms_quadRamCore`
* `finiteDimensional_cuspForms_quadRamCore`
* `finiteDimensional_cuspForms_quadRamBase`
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma component_mulFn (P : PolarizationData F) (c : NarrowClassGroup F)
    (f g : AdelicFn F) :
    component P c (mulFn f g) = fun z ↦ component P c f z * component P c g z :=
  rfl

private lemma mulFn_mem_modularForms_K1_of_iso {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : QuadRamChar F d 𝔫} {f g : AdelicFn F}
    (hf : f ∈ ModularFormsIso F k d 𝔫 ψ) (hg : g ∈ ModularFormsIso F k d 𝔫 ψ) :
    mulFn f g ∈ ModularForms (k + k) (K1 (quadRamModulus F d 𝔫)) := by
  have hmem := mulFn_mem_ModularForms hf.1 hg.1
  refine ⟨⟨⟨hmem.1.1.1, mem_invariantSubmodule_iff.mpr fun u hu z h ↦ ?_⟩, hmem.1.2⟩, hmem.2⟩
  have hfu := congr_fun (congr_fun (((mem_modularFormsIso_iff F).mp hf).2 ⟨u, hu⟩) z) h
  have hgu := congr_fun (congr_fun (((mem_modularFormsIso_iff F).mp hg).2 ⟨u, hu⟩) z) h
  change f z (h * u) = evalQuadRamChar F ψ ⟨u, hu⟩ * f z h at hfu
  change g z (h * u) = evalQuadRamChar F ψ ⟨u, hu⟩ * g z h at hgu
  simp only [mulFn, hfu, hgu]
  have hsq : evalQuadRamChar F ψ ⟨u, hu⟩ ^ 2 = 1 :=
    quadRamChar_sq_eq_one F ψ (QuotientGroup.mk ⟨u, hu⟩)
  linear_combination (f z h * g z h) * hsq

private lemma finiteDimensional_component_range {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) (P : PolarizationData F) (c : NarrowClassGroup F) :
    FiniteDimensional ℂ
      (LinearMap.range ((component P c).domRestrict (ModularFormsIso F k d 𝔫 ψ))) := by
  set R := LinearMap.range ((component P c).domRestrict (ModularFormsIso F k d 𝔫 ψ))
  by_cases hbot : R = ⊥
  · rw [hbot]; infer_instance
  · obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨f₀, hf₀_eq⟩ := LinearMap.mem_range.mp hh₀_mem
    have hf₀_ne : component P c f₀.1 ≠ 0 := fun h0 ↦ hh₀_ne (by rw [← hf₀_eq]; exact h0)
    have hz₀ : ∃ z₀ : HilbertHalfSpace F, component P c f₀.1 z₀ ≠ 0 := by
      by_contra! hall; exact hf₀_ne (funext hall)
    obtain ⟨z₀, hz₀⟩ := hz₀
    let M : R →ₗ[ℂ] (HilbertHalfSpace F → ℂ) :=
      { toFun := fun h z ↦ component P c f₀.1 z * h.1 z
        map_add' := fun h₁ h₂ ↦ funext fun z ↦ by simp [mul_add]
        map_smul' := fun a h ↦ funext fun z ↦ by simp; ring }
    have hM_inj : Function.Injective M := by
      rw [injective_iff_map_eq_zero]
      intro h hM0
      apply Subtype.ext
      ext z
      obtain ⟨g, hg_eq⟩ := LinearMap.mem_range.mp h.2
      have hfg : ∀ w, component P c f₀.1 w * g.1 w (componentRep P c) = 0 := fun w ↦ by
        have := congr_fun hM0 w
        change component P c f₀.1 w * h.1 w = 0 at this
        simpa [← hg_eq, component] using this
      have hg_hol : IsHolomorphic (fun w ↦ g.1 w (componentRep P c)) :=
        component_isHolomorphic P c g.2.1
      have hf_hol : IsHolomorphic (component P c f₀.1) :=
        component_isHolomorphic P c f₀.2.1
      have := IsHolomorphic.eq_zero_of_mul_eq_zero hf_hol hg_hol hfg hz₀ z
      simpa [← hg_eq, component] using this
    let T : Submodule ℂ (HilbertHalfSpace F → ℂ) :=
      LinearMap.range ((component P c).domRestrict (ModularForms (k + k) (K1 (quadRamModulus F d 𝔫))))
    have hfin_K1 : FiniteDimensional ℂ (ModularForms (k + k) (K1 (quadRamModulus F d 𝔫))) :=
      finiteDimensional_modularForms (k + k) (quadRamModulus F d 𝔫)
    have hfin_T : FiniteDimensional ℂ T := LinearMap.finiteDimensional_range _
    have hle : LinearMap.range M ≤ T := by
      rintro _ ⟨h, rfl⟩
      obtain ⟨g, hg_eq⟩ := LinearMap.mem_range.mp h.2
      refine ⟨⟨mulFn f₀.1 g.1, mulFn_mem_modularForms_K1_of_iso F f₀.2 g.2⟩, ?_⟩
      ext z
      change component P c (mulFn f₀.1 g.1) z = component P c f₀.1 z * h.1 z
      rw [component_mulFn, ← hg_eq]
      rfl
    have hfin_range : FiniteDimensional ℂ (LinearMap.range M) :=
      Submodule.finiteDimensional_of_le hle
    exact FiniteDimensional.of_injective M.rangeRestrict
      (fun _ _ h ↦ hM_inj (congrArg Subtype.val h))

theorem finiteDimensional_modularFormsIso (k : ℤ) (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : QuadRamChar F d 𝔫) :
    FiniteDimensional ℂ (ModularFormsIso F k d 𝔫 ψ) := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  let V := ∀ c : NarrowClassGroup F,
    LinearMap.range ((component P c).domRestrict (ModularFormsIso F k d 𝔫 ψ))
  have hfin_c (c : NarrowClassGroup F) :
      FiniteDimensional ℂ
        (LinearMap.range ((component P c).domRestrict (ModularFormsIso F k d 𝔫 ψ))) :=
    finiteDimensional_component_range F ψ P c
  have : FiniteDimensional ℂ V := inferInstance
  let ev : ModularFormsIso F k d 𝔫 ψ →ₗ[ℂ] V :=
    { toFun := fun f c ↦ ⟨component P c f.1, LinearMap.mem_range.mpr ⟨f, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    ext z g
    obtain ⟨c, ⟨γ, hγ, u, hu, rfl⟩, -⟩ :=
      exists_eq_mul_componentRep_mul P (quadRamModulus F d 𝔫) g
    have hfu := congr_fun (congr_fun (((mem_modularFormsIso_iff F).mp f.2).2 ⟨u, hu⟩) z)
      (diagEmb γ * componentRep P c)
    change f.1 z (diagEmb γ * componentRep P c * u) =
      evalQuadRamChar F ψ ⟨u, hu⟩ * f.1 z (diagEmb γ * componentRep P c) at hfu
    have hc0 : component P c f.1 = 0 := congrArg Subtype.val (congr_fun hf c)
    have haut := congr_fun (mem_automorphicSubmodule_iff.mp f.2.1.1.1.1 γ⁻¹ (inv_mem hγ)
      (diagEmb γ * componentRep P c)) z
    have hcomp : (fun w ↦ f.1 w (diagEmb γ⁻¹ * (diagEmb γ * componentRep P c))) =
        component P c f.1 := by
      ext w
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      rfl
    rw [hcomp, hc0, show slash k γ⁻¹ 0 = 0 from (slashLinear k γ⁻¹).map_zero] at haut
    simp [hfu, ← haut]
  exact FiniteDimensional.of_injective ev hev

theorem finiteDimensional_modularForms_quadRamCore (d : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (ModularForms (F := F) k (quadRamCore F d 𝔫)) := by
  have hfin_iso (ψ : QuadRamChar F d 𝔫) : FiniteDimensional ℂ (ModularFormsIso F k d 𝔫 ψ) :=
    finiteDimensional_modularFormsIso F k d 𝔫 ψ
  have : FiniteDimensional ℂ (∀ ψ : QuadRamChar F d 𝔫, ModularFormsIso F k d 𝔫 ψ) := inferInstance
  let I : ModularForms (F := F) k (quadRamCore F d 𝔫) →ₗ[ℂ]
      ∀ ψ : QuadRamChar F d 𝔫, ModularFormsIso F k d 𝔫 ψ :=
    { toFun := fun f ψ ↦ ⟨quadRamProj F d 𝔫 ψ f.1, quadRamProj_mem_modularFormsIso F ψ f.2⟩
      map_add' := fun f₁ f₂ ↦ funext fun ψ ↦ Subtype.ext ((quadRamProj F d 𝔫 ψ).map_add f₁.1 f₂.1)
      map_smul' := fun a f ↦ funext fun ψ ↦ Subtype.ext ((quadRamProj F d 𝔫 ψ).map_smul a f.1) }
  have hI : Function.Injective I := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    rw [← sum_quadRamProj_eq_self F f.2]
    exact Finset.sum_eq_zero fun ψ _ ↦ congrArg Subtype.val (congr_fun hf ψ)
  exact FiniteDimensional.of_injective I hI

theorem finiteDimensional_cuspForms_quadRamCore (d : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (CuspForms (F := F) k (quadRamCore F d 𝔫)) :=
  haveI := finiteDimensional_modularForms_quadRamCore F d k 𝔫
  Submodule.finiteDimensional_of_le (CuspForms_le_ModularForms k (quadRamCore F d 𝔫))

/-- `CuspForms k (quadRamBaseSubgroup F d 𝔫)` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_cuspForms_quadRamBase (d : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (CuspForms (F := F) k (quadRamBaseSubgroup F d 𝔫)) :=
  haveI := finiteDimensional_modularForms_quadRamCore F d k 𝔫
  Submodule.finiteDimensional_of_le
    ((CuspForms_le_ModularForms k (quadRamBaseSubgroup F d 𝔫)).trans
      (ModularForms_antitone k (quadRamCore_le F d 𝔫)))

end Lib.HilbertGalois
