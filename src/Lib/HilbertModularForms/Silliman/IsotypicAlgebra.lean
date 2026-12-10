module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Flat.Basic

/-!
# Algebraic `ψ`-Isotypic Submodules, Splittings, and Faithfully Flat / Completion Descent

Pure commutative algebra layer for Silliman's equivariant surjectivity (`Sil24 Prop 8.2`)
without inverting `|G|` or `2`:

- `isotypicSubmodule G ψ ρ`: `M^ψ = {m ∈ M | ∀ g, ρ g m = ψ g • m}` as `ker (isotypicDefect)`.
- `surjective_isotypicMap_of_split`: a `G`-equivariant section yields surjectivity on `ψ`-isotypic
  submodules with zero `|G|` inversion.
- `equivariant_split_tensor`: tensor products of `G`-equivariantly split maps remain split.
- `isotypicBaseChangeEquiv`: flat base change commutes with `isotypicSubmodule` for finite `G`.
- `surjective_isotypicMap_of_faithfullyFlat`, `surjective_isotypicMap_of_adicCompletion`,
  `surjective_isotypicMap_of_adicCompletion_split`, and
  `surjective_isotypicMap_of_localCompletion_split`: faithfully flat and adic-completion descent.
-/

@[expose] public section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman

section Basic

variable {A : Type*} [CommRing A] {G : Type*} [Monoid G]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- A linear map `f : M →ₗ[A] N` is `G`-equivariant with respect to actions `ρM, ρN`. -/
def IsEquivariant (ρM : G →* Module.End A M) (ρN : G →* Module.End A N) (f : M →ₗ[A] N) : Prop :=
  ∀ g : G, f ∘ₗ ρM g = ρN g ∘ₗ f

/-- The defect map `m ↦ (g ↦ ρ g m - ψ g • m)` whose kernel is the `ψ`-isotypic submodule. -/
noncomputable def isotypicDefect (G : Type*) [Monoid G] (ψ : G →* Aˣ)
    (ρ : G →* Module.End A M) : M →ₗ[A] (G → M) :=
  LinearMap.pi fun g ↦ ρ g - (ψ g : A) • LinearMap.id

/-- The `ψ`-isotypic submodule `M^ψ = {m ∈ M | ∀ g, ρ g m = ψ g • m}`. -/
noncomputable def isotypicSubmodule (G : Type*) [Monoid G] (ψ : G →* Aˣ)
    (ρ : G →* Module.End A M) : Submodule A M :=
  LinearMap.ker (isotypicDefect G ψ ρ)

lemma mem_isotypicSubmodule_iff (ψ : G →* Aˣ) (ρ : G →* Module.End A M) {m : M} :
    m ∈ isotypicSubmodule G ψ ρ ↔ ∀ g : G, ρ g m = (ψ g : A) • m := by
  simp [isotypicSubmodule, isotypicDefect, LinearMap.mem_ker, funext_iff, sub_eq_zero]

/-- A `G`-equivariant linear map restricts to the `ψ`-isotypic submodules. -/
noncomputable def isotypicMap (ψ : G →* Aˣ) {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f) :
    isotypicSubmodule G ψ ρM →ₗ[A] isotypicSubmodule G ψ ρN :=
  f.restrict fun m hm ↦ by
    rw [mem_isotypicSubmodule_iff] at hm ⊢
    intro g
    have h := LinearMap.congr_fun (hf g) m
    simp only [LinearMap.comp_apply] at h
    rw [← h, hm g, map_smul]

@[simp]
lemma isotypicMap_coe (ψ : G →* Aˣ) {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f) (m : isotypicSubmodule G ψ ρM) :
    (isotypicMap ψ hf m : N) = f m :=
  rfl

/-- A `G`-equivariant linear equivalence induces a linear equivalence on `ψ`-isotypic submodules. -/
noncomputable def isotypicEquiv (ψ : G →* Aˣ) {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    (e : M ≃ₗ[A] N) (he : IsEquivariant ρM ρN e.toLinearMap) :
    isotypicSubmodule G ψ ρM ≃ₗ[A] isotypicSubmodule G ψ ρN :=
  LinearEquiv.ofLinearMap (isotypicMap ψ he)
    (isotypicMap ψ (f := e.symm.toLinearMap) fun g ↦ by
      ext y
      apply e.injective
      have h := LinearMap.congr_fun (he g) (e.symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
      exact h.symm)
    (by ext y; exact e.apply_symm_apply y.1) (by ext x; exact e.symm_apply_apply x.1)

/-- **Splitting implies `ψ`-isotypic surjectivity** (without inverting `|G|` or `2`). -/
theorem surjective_isotypicMap_of_split (ψ : G →* Aˣ) {ρM : G →* Module.End A M}
    {ρN : G →* Module.End A N} {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f)
    {s : N →ₗ[A] M} (hs : IsEquivariant ρN ρM s) (hfs : f ∘ₗ s = LinearMap.id) :
    Function.Surjective (isotypicMap ψ hf) := fun y ↦
  ⟨isotypicMap ψ hs y, Subtype.ext (LinearMap.congr_fun hfs y.1)⟩

/-- **Restricted-scalar splitting (`SA-1`) implies `ψ`-isotypic surjectivity**: a `G`-equivariant
section `s : N →+ M` that is only `R`-linear along `σ : R →+* A` suffices for surjectivity on
`(σ ∘ ψ)`-isotypic submodules (needed when `N` is torsion at a cusp while `M` is torsion-free). -/
theorem surjective_isotypicMap_of_restricted_split {R : Type*} [CommRing R] (σ : R →+* A)
    (ψ : G →* Rˣ) {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f) {s : N →+ M}
    (hs_smul : ∀ (r : R) (y : N), s (σ r • y) = σ r • s y)
    (hs_eq : ∀ (g : G) (y : N), s (ρN g y) = ρM g (s y)) (hfs : ∀ y : N, f (s y) = y) :
    Function.Surjective (isotypicMap ((Units.map σ.toMonoidHom).comp ψ) hf) := by
  intro ⟨y, hy⟩
  have hsy : s y ∈ isotypicSubmodule G ((Units.map σ.toMonoidHom).comp ψ) ρM := by
    rw [mem_isotypicSubmodule_iff] at hy ⊢
    intro g
    rw [← hs_eq g y, hy g]
    exact hs_smul (ψ g : R) y
  exact ⟨⟨s y, hsy⟩, Subtype.ext (hfs y)⟩

/-- Diagonal `G`-action on a tensor product of `A`-modules. -/
noncomputable def tensorAction {P : Type*} [AddCommGroup P] [Module A P]
    (ρM : G →* Module.End A M) (ρP : G →* Module.End A P) : G →* Module.End A (M ⊗[A] P) where
  toFun g := TensorProduct.map (ρM g) (ρP g)
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul]
    apply TensorProduct.ext'
    intro m p
    rfl

/-- Tensor product of `G`-equivariant split maps is `G`-equivariantly split. -/
theorem equivariant_split_tensor {M₁ N₁ M₂ N₂ : Type*}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup N₁] [Module A N₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup N₂] [Module A N₂]
    {ρM₁ : G →* Module.End A M₁} {ρN₁ : G →* Module.End A N₁}
    {ρM₂ : G →* Module.End A M₂} {ρN₂ : G →* Module.End A N₂}
    {f₁ : M₁ →ₗ[A] N₁} {s₁ : N₁ →ₗ[A] M₁} {f₂ : M₂ →ₗ[A] N₂} {s₂ : N₂ →ₗ[A] M₂}
    (hs₁ : IsEquivariant ρN₁ ρM₁ s₁) (hs₂ : IsEquivariant ρN₂ ρM₂ s₂)
    (h₁ : f₁ ∘ₗ s₁ = LinearMap.id) (h₂ : f₂ ∘ₗ s₂ = LinearMap.id) :
    IsEquivariant (tensorAction ρN₁ ρN₂) (tensorAction ρM₁ ρM₂) (TensorProduct.map s₁ s₂) ∧
      TensorProduct.map f₁ f₂ ∘ₗ TensorProduct.map s₁ s₂ = LinearMap.id := by
  refine ⟨fun g ↦ TensorProduct.ext' fun x y ↦ ?_, TensorProduct.ext' fun x y ↦ ?_⟩
  · have h1 : s₁ (ρN₁ g x) = ρM₁ g (s₁ x) := LinearMap.congr_fun (hs₁ g) x
    have h2 : s₂ (ρN₂ g y) = ρM₂ g (s₂ y) := LinearMap.congr_fun (hs₂ g) y
    change TensorProduct.map s₁ s₂ (TensorProduct.map (ρN₁ g) (ρN₂ g) (x ⊗ₜ y)) =
      TensorProduct.map (ρM₁ g) (ρM₂ g) (TensorProduct.map s₁ s₂ (x ⊗ₜ y))
    simp only [TensorProduct.map_tmul, h1, h2]
  · have h1 : f₁ (s₁ x) = x := LinearMap.congr_fun h₁ x
    have h2 : f₂ (s₂ y) = y := LinearMap.congr_fun h₂ y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, h1, h2]

end Basic

section BaseChange

variable {A : Type*} [CommRing A] (B : Type*) [CommRing B] [Algebra A B]
variable {G : Type*} [Monoid G]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Base change of a `G`-action along an `A`-algebra `B`. -/
noncomputable def baseChangeAction (ρ : G →* Module.End A M) : G →* Module.End B (B ⊗[A] M) where
  toFun g := LinearMap.baseChange B (ρ g)
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul]
    apply TensorProduct.AlgebraTensorModule.ext
    intro b m
    rfl

lemma baseChange_isEquivariant {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f) :
    IsEquivariant (baseChangeAction B ρM) (baseChangeAction B ρN) (f.baseChange B) := fun g ↦ by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b m
  have h : f (ρM g m) = ρN g (f m) := LinearMap.congr_fun (hf g) m
  change f.baseChange B ((ρM g).baseChange B (b ⊗ₜ m)) =
    (ρN g).baseChange B (f.baseChange B (b ⊗ₜ m))
  simp only [LinearMap.baseChange_tmul, h]

/-- **Flat base change commutes with `ψ`-isotypic submodules** for finite `G`. -/
noncomputable def isotypicBaseChangeEquiv [Finite G] [Module.Flat A B]
    (ψ : G →* Aˣ) (ρ : G →* Module.End A M) :
    B ⊗[A] isotypicSubmodule G ψ ρ ≃ₗ[B]
      isotypicSubmodule G ((Units.map (algebraMap A B : A →* B)).comp ψ)
        (baseChangeAction B ρ) := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  let ePi : B ⊗[A] (G → M) ≃ₗ[B] (G → B ⊗[A] M) := TensorProduct.piRight A B B (fun _ : G ↦ M)
  have hcomp : ePi.toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.lTensor B B (isotypicDefect G ψ ρ) =
      isotypicDefect G ((Units.map (algebraMap A B : A →* B)).comp ψ) (baseChangeAction B ρ) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b m
    funext g
    simp [ePi, isotypicDefect, baseChangeAction, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def]
  have hker : LinearMap.ker
      (TensorProduct.AlgebraTensorModule.lTensor B B (isotypicDefect G ψ ρ)) =
      isotypicSubmodule G ((Units.map (algebraMap A B : A →* B)).comp ψ)
        (baseChangeAction B ρ) := by
    rw [isotypicSubmodule, ← hcomp, LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker ePi)]
  exact (LinearMap.tensorKerEquiv B B (isotypicDefect G ψ ρ)).trans (LinearEquiv.ofEq _ _ hker)

@[simp]
lemma isotypicBaseChangeEquiv_tmul [Finite G] [Module.Flat A B]
    (ψ : G →* Aˣ) (ρ : G →* Module.End A M) (b : B) (m : isotypicSubmodule G ψ ρ) :
    (isotypicBaseChangeEquiv B ψ ρ (b ⊗ₜ[A] m) : B ⊗[A] M) = b ⊗ₜ[A] (m : M) :=
  rfl

/-- **Faithfully flat descent of `ψ`-isotypic surjectivity** for finite `G`. -/
theorem surjective_isotypicMap_of_faithfullyFlat [Finite G] [Module.FaithfullyFlat A B]
    (ψ : G →* Aˣ) {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f)
    (hB : Function.Surjective (isotypicMap ((Units.map (algebraMap A B : A →* B)).comp ψ)
      (baseChange_isEquivariant B hf))) :
    Function.Surjective (isotypicMap ψ hf) := by
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective A B]
  intro y
  obtain ⟨x, hx⟩ := hB (isotypicBaseChangeEquiv B ψ ρN y)
  refine ⟨(isotypicBaseChangeEquiv B ψ ρM).symm x, (isotypicBaseChangeEquiv B ψ ρN).injective ?_⟩
  have hnat : ∀ z : B ⊗[A] isotypicSubmodule G ψ ρM,
      isotypicBaseChangeEquiv B ψ ρN ((isotypicMap ψ hf).lTensor B z) =
        isotypicMap ((Units.map (algebraMap A B : A →* B)).comp ψ)
          (baseChange_isEquivariant B hf) (isotypicBaseChangeEquiv B ψ ρM z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul b m => apply Subtype.ext; rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hnat, LinearEquiv.apply_symm_apply, hx]

end BaseChange

section AdicCompletion

universe u

variable {A M N : Type u} [CommRing A] (J : Ideal A) {G : Type*} [Monoid G]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Induced `G`-action on the `J`-adic completion of an `A`-module `M`. -/
noncomputable def adicCompletionAction (ρ : G →* Module.End A M) :
    G →* Module.End (AdicCompletion J A) (AdicCompletion J M) where
  toFun g := AdicCompletion.map J (ρ g)
  map_one' := by
    rw [map_one]
    exact AdicCompletion.map_id J M
  map_mul' g h := by
    rw [map_mul]
    exact (AdicCompletion.map_comp J (ρ h) (ρ g)).symm

lemma adicCompletion_isEquivariant {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f) :
    IsEquivariant (adicCompletionAction J ρM) (adicCompletionAction J ρN)
      (AdicCompletion.map J f) := fun g ↦ by
  change AdicCompletion.map J f ∘ₗ AdicCompletion.map J (ρM g) =
    AdicCompletion.map J (ρN g) ∘ₗ AdicCompletion.map J f
  rw [AdicCompletion.map_comp, AdicCompletion.map_comp, hf g]

private lemma ofTensorProduct_baseChange_comm [IsNoetherianRing A]
    [Module.Finite A M] [Module.Finite A N] (f : M →ₗ[A] N) :
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian J N).toLinearMap ∘ₗ
        f.baseChange (AdicCompletion J A) =
      AdicCompletion.map J f ∘ₗ
        (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian J M).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r m
  have h := LinearMap.congr_fun (AdicCompletion.ofTensorProduct_naturality J f) (r ⊗ₜ m)
  exact h.symm

/-- **Adic completion descent of `ψ`-isotypic surjectivity** over a Noetherian ring `A` along any
ideal `J ≤ Ring.jacobson A` (in particular, any Noetherian local ring with `J = 𝔪_A`). -/
theorem surjective_isotypicMap_of_adicCompletion [Finite G] [IsNoetherianRing A]
    [Module.Finite A M] [Module.Finite A N] (hJ : J ≤ Ring.jacobson A)
    (ψ : G →* Aˣ) {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f)
    (hcomp : Function.Surjective
      (isotypicMap ((Units.map (algebraMap A (AdicCompletion J A) : A →* AdicCompletion J A)).comp ψ)
        (adicCompletion_isEquivariant J hf))) :
    Function.Surjective (isotypicMap ψ hf) := by
  have : Module.FaithfullyFlat A (AdicCompletion J A) :=
    AdicCompletion.faithfullyFlat_of_le_jacobson hJ
  refine surjective_isotypicMap_of_faithfullyFlat (AdicCompletion J A) ψ hf ?_
  let eM := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian J M
  let eN := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian J N
  let ψ' := (Units.map (algebraMap A (AdicCompletion J A) : A →* AdicCompletion J A)).comp ψ
  have heM : IsEquivariant (baseChangeAction (AdicCompletion J A) ρM)
      (adicCompletionAction J ρM) eM.toLinearMap := fun g ↦ ofTensorProduct_baseChange_comm J (ρM g)
  have heN : IsEquivariant (baseChangeAction (AdicCompletion J A) ρN)
      (adicCompletionAction J ρN) eN.toLinearMap := fun g ↦ ofTensorProduct_baseChange_comm J (ρN g)
  intro y
  obtain ⟨x, hx⟩ := hcomp (isotypicEquiv ψ' eN heN y)
  refine ⟨(isotypicEquiv ψ' eM heM).symm x, (isotypicEquiv ψ' eN heN).injective ?_⟩
  apply Subtype.ext
  have hnat := LinearMap.congr_fun (ofTensorProduct_baseChange_comm J f)
    ((isotypicEquiv ψ' eM heM).symm x : AdicCompletion J A ⊗[A] M)
  have h1 : eM ((isotypicEquiv ψ' eM heM).symm x : AdicCompletion J A ⊗[A] M) = x.1 :=
    congrArg Subtype.val ((isotypicEquiv ψ' eM heM).apply_symm_apply x)
  exact hnat.trans ((congrArg (AdicCompletion.map J f) h1).trans (congrArg Subtype.val hx))

/-- If `AdicCompletion.map J f` admits a `G`-equivariant section, then `f^ψ : M^ψ → N^ψ` is
surjective (without inverting `|G|` or `2`). -/
theorem surjective_isotypicMap_of_adicCompletion_split [Finite G] [IsNoetherianRing A]
    [Module.Finite A M] [Module.Finite A N] (hJ : J ≤ Ring.jacobson A)
    (ψ : G →* Aˣ) {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f)
    {s : AdicCompletion J N →ₗ[AdicCompletion J A] AdicCompletion J M}
    (hs : IsEquivariant (adicCompletionAction J ρN) (adicCompletionAction J ρM) s)
    (hfs : AdicCompletion.map J f ∘ₗ s = LinearMap.id) :
    Function.Surjective (isotypicMap ψ hf) :=
  surjective_isotypicMap_of_adicCompletion J hJ ψ hf
    (surjective_isotypicMap_of_split _ (adicCompletion_isEquivariant J hf) hs hfs)

/-- Local-ring specialization of `surjective_isotypicMap_of_adicCompletion_split`. -/
theorem surjective_isotypicMap_of_localCompletion_split [Finite G] [IsNoetherianRing A]
    [IsLocalRing A] [Module.Finite A M] [Module.Finite A N]
    (ψ : G →* Aˣ) {ρM : G →* Module.End A M} {ρN : G →* Module.End A N}
    {f : M →ₗ[A] N} (hf : IsEquivariant ρM ρN f)
    {s : AdicCompletion (IsLocalRing.maximalIdeal A) N →ₗ[
      AdicCompletion (IsLocalRing.maximalIdeal A) A]
      AdicCompletion (IsLocalRing.maximalIdeal A) M}
    (hs : IsEquivariant (adicCompletionAction (IsLocalRing.maximalIdeal A) ρN)
      (adicCompletionAction (IsLocalRing.maximalIdeal A) ρM) s)
    (hfs : AdicCompletion.map (IsLocalRing.maximalIdeal A) f ∘ₗ s = LinearMap.id) :
    Function.Surjective (isotypicMap ψ hf) :=
  surjective_isotypicMap_of_adicCompletion_split (IsLocalRing.maximalIdeal A)
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ψ hf hs hfs

end AdicCompletion

end Lib.HilbertModularForms.Silliman
