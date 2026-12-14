module

public import Lib.BrumerStark.DyadicRW.ConeDef
import Mathlib.Tactic.TypeStar

/-!
# Generic Linear-Algebra Helpers for the Cone Comparison

* `repHomAsLinear_comp`, `repHomAsLinear_injective`, `repHomAsLinear_surjective`,
  `repHomAsLinear_exact`: transport of composition, monomorphisms, epimorphisms and exactness from
  `Rep ℤ G` to `ℤ[G]`-linear maps on `asModule`.
* `kerAsModuleEquiv`: the categorical kernel of `f : A ⟶ B` in `Rep ℤ G` is `ℤ[G]`-linearly
  equivalent to the kernel of `repHomAsLinear f`.
* `injective_and_range_eq_of_compat`: a four-lemma for a morphism between two extensions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Lib.BrumerStark.RitterWeiss

namespace Lib.BrumerStark.DyadicRW

section RepLinear

variable {G : Type} [Group G]

theorem repHomAsLinear_apply' {A B : Rep ℤ G} (f : A ⟶ B) (x : A.ρ.asModule) :
    repHomAsLinear f x = B.ρ.asModuleEquiv.symm (f.hom (A.ρ.asModuleEquiv x)) := rfl

theorem repHomAsLinear_comp {A B C : Rep ℤ G} (f : A ⟶ B) (g : B ⟶ C) :
    repHomAsLinear (f ≫ g) = (repHomAsLinear g).comp (repHomAsLinear f) := by
  ext x; rfl

theorem repHomAsLinear_comp_apply {A B C : Rep ℤ G} (f : A ⟶ B) (g : B ⟶ C)
    (x : A.ρ.asModule) :
    repHomAsLinear (f ≫ g) x = repHomAsLinear g (repHomAsLinear f x) := rfl

theorem repHomAsLinear_injective {A B : Rep ℤ G} (f : A ⟶ B) [Mono f] :
    Function.Injective (repHomAsLinear f) := by
  intro x y h
  exact A.ρ.asModuleEquiv.injective ((Rep.mono_iff_injective f).1 inferInstance
    (B.ρ.asModuleEquiv.symm.injective h))

theorem repHomAsLinear_surjective {A B : Rep ℤ G} (f : A ⟶ B) [Epi f] :
    Function.Surjective (repHomAsLinear f) := by
  intro y
  obtain ⟨x, hx⟩ := (Rep.epi_iff_surjective f).1 inferInstance (B.ρ.asModuleEquiv y)
  exact ⟨A.ρ.asModuleEquiv.symm x, by
    rw [repHomAsLinear_apply', LinearEquiv.apply_symm_apply, hx, LinearEquiv.symm_apply_apply]⟩

theorem repHomAsLinear_exact {A B C : Rep ℤ G} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).Exact) :
    Function.Exact (repHomAsLinear f) (repHomAsLinear g) := by
  have h' := (Rep.exact_iff_function_exact _).1 h
  intro y
  refine (h' (B.ρ.asModuleEquiv y)).trans ?_
  constructor
  · rintro ⟨x, hx⟩; exact ⟨A.ρ.asModuleEquiv.symm x, by
      rw [repHomAsLinear_apply', LinearEquiv.apply_symm_apply]; exact congrArg _ hx⟩
  · rintro ⟨x, hx⟩; exact ⟨A.ρ.asModuleEquiv x, by
      rw [← hx]; rfl⟩

/-- The categorical kernel of `f` in `Rep ℤ G` is `ℤ[G]`-linearly equivalent to the kernel of
`repHomAsLinear f`. -/
def kerAsModuleEquiv {A B : Rep ℤ G} (f : A ⟶ B) :
    (kernel f).ρ.asModule ≃ₗ[MonoidAlgebra ℤ G] LinearMap.ker (repHomAsLinear f) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (repHomAsLinear (kernel.ι f)) fun x ↦ by
      rw [LinearMap.mem_ker, ← repHomAsLinear_comp_apply, kernel.condition]; rfl)
    ⟨fun x y h ↦ repHomAsLinear_injective (kernel.ι f) (congrArg Subtype.val h), fun y ↦ by
      have hex := (Rep.exact_iff_function_exact _).1 (ShortComplex.exact_of_f_is_kernel
        (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) (kernelIsKernel f))
      obtain ⟨k, hk⟩ := (hex (A.ρ.asModuleEquiv y.1)).1 (by
        have := y.2; rw [LinearMap.mem_ker] at this
        exact congrArg B.ρ.asModuleEquiv this)
      exact ⟨(kernel f).ρ.asModuleEquiv.symm k, Subtype.ext (by
        rw [LinearMap.codRestrict_apply, repHomAsLinear_apply', LinearEquiv.apply_symm_apply]
        exact hk)⟩⟩

theorem kerAsModuleEquiv_apply_coe {A B : Rep ℤ G} (f : A ⟶ B) (x : (kernel f).ρ.asModule) :
    ((kerAsModuleEquiv f x : LinearMap.ker (repHomAsLinear f)) : A.ρ.asModule) =
      repHomAsLinear (kernel.ι f) x := rfl

theorem kerAsModuleEquiv_symm_eq {A B : Rep ℤ G} (f : A ⟶ B) (y : LinearMap.ker (repHomAsLinear f))
    (x : (kernel f).ρ.asModule) (h : repHomAsLinear (kernel.ι f) x = y.1) :
    (kerAsModuleEquiv f).symm y = x := by
  rw [LinearEquiv.symm_apply_eq]; exact Subtype.ext h.symm

end RepLinear

section FourLemma

variable {R : Type*} [Ring R] {Cl Cone N X₁ X₂ : Type*} [AddCommGroup Cl] [AddCommGroup Cone]
  [AddCommGroup N] [AddCommGroup X₁] [AddCommGroup X₂] [Module R Cl] [Module R Cone] [Module R N]
  [Module R X₁] [Module R X₂]

/-- Four-lemma for a morphism of extensions `Cl → Cone → X₁` and `Cl → N → X₂` over an injection
`X₁ → X₂`: the middle map is injective with range the preimage of `X₁`. -/
theorem injective_and_range_eq_of_compat (c₁ : Cl →ₗ[R] Cone) (p₁ : Cone →ₗ[R] X₁)
    (c₂ : Cl →ₗ[R] N) (p₂ : N →ₗ[R] X₂) (j : X₁ →ₗ[R] X₂) (ι : Cone →ₗ[R] N)
    (hex₁ : Function.Exact c₁ p₁) (hp₁ : Function.Surjective p₁)
    (hex₂ : Function.Exact c₂ p₂) (hc₂ : Function.Injective c₂) (hj : Function.Injective j)
    (hc : ∀ c, ι (c₁ c) = c₂ c) (hp : ∀ z, p₂ (ι z) = j (p₁ z)) :
    Function.Injective ι ∧ ∀ n, n ∈ LinearMap.range ι ↔ p₂ n ∈ LinearMap.range j := by
  refine ⟨fun a b hab ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [← sub_eq_zero] at hab ⊢
    rw [← map_sub] at hab
    set z := a - b
    have hz : p₁ z = 0 := hj (by rw [← hp, hab, map_zero, map_zero])
    obtain ⟨c, hc'⟩ := (hex₁ z).1 hz
    have : c₂ c = 0 := by rw [← hc, hc', hab]
    have hc0 : c = 0 := hc₂ (by rw [this, map_zero])
    rw [← hc', hc0, map_zero]
  · rintro ⟨z, rfl⟩; exact ⟨p₁ z, (hp z).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := hp₁ x
    obtain ⟨c, hc'⟩ := (hex₂ (n - ι z)).1 (by rw [map_sub, hp, hx, sub_self])
    exact ⟨z + c₁ c, by rw [map_add, hc, hc', add_sub_cancel]⟩

end FourLemma

end Lib.BrumerStark.DyadicRW
