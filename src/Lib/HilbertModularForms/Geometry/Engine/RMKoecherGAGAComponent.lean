module

public import Lib.HilbertModularForms.Analytic.Components
public import Lib.HilbertModularForms.Geometry.Compactification.SheetedCoverLagrange
public import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
public import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NCover
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import Lib.HilbertModularForms.Geometry.Engine.RMComponentGAGAHelpers
import Mathlib.Tactic.TypeStar

/-!
# Component-wise Koecher + GAGA Equivalence and Level-`K₁(𝔫)` Decomposition

1. Defines `ClassicalLevelOneForms P k 𝔫 c` and proves
   `modularFormsEquivClassicalComponents : ModularForms k (K1 𝔫) ≃ₗ[ℂ] ∀ c, ClassicalLevelOneForms P k 𝔫 c`
   as well as finite-index invariant descent `classicalLevelOneEquivPrincipalInvariants` from
   `ClassicalPrincipalForms P k 𝔪 c` (`𝔪 ≤ 𝔫`).
2. Packages `HartogsExtension` across codimension-`≥ 2` boundaries (`classicalPrincipalOfOpenHartogs`)
   with `RMKoecherPrinciple.koecher_mem_classicalPrincipalForms` (`[F : ℚ] ≥ 2`).
3. Packages `RMComponentGAGAHelpers.mkComponentGAGAData_of_rational_criterion` +
   `GAGASheetBridge.exists_lagrangeSturmGAGA_equiv` (`componentGAGAEquiv_of_rational_criterion`)
   and `RMLevel2NCover.galois_invariants_globalSections_equiv` (`componentGAGA_coverDescent`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Asymptotics CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing NumberField Polynomial TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification
open scoped Matrix nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

local instance instIsDomainHolomorphicHalfSpaceRing : IsDomain (HolomorphicHalfSpaceRing F) :=
  isDomain_holomorphicHalfSpaceRing

/-- Classical holomorphic Hilbert modular forms `M_k(Γ_c(𝔫), ℂ)` on a single connected
component `c : Cl⁺(F)` for level `K₁(𝔫)`. -/
def ClassicalLevelOneForms (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Submodule ℂ (HilbertHalfSpace F → ℂ) :=
  (⨅ γ ∈ Gamma P 𝔫 c, LinearMap.ker (slashLinear k γ - LinearMap.id)) ⊓
    { carrier := {φ | IsHolomorphic φ}
      zero_mem' := isHolomorphic_zero
      add_mem' := fun h₁ h₂ ↦ h₁.add h₂
      smul_mem' := fun a _ h ↦ h.smul a } ⊓
    { carrier := {φ | ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ)}
      zero_mem' := fun γ _ ↦ by
        have h0 : slash k γ (0 : HilbertHalfSpace F → ℂ) = 0 := by ext z; simp [slash]
        rw [h0]; exact isBigO_zero _ _
      add_mem' := fun {φ₁ φ₂} h₁ h₂ γ hγ ↦ by
        have hadd : slash k γ (φ₁ + φ₂) = slash k γ φ₁ + slash k γ φ₂ :=
          (slashLinear k γ).map_add φ₁ φ₂
        rw [hadd]; exact (h₁ γ hγ).add (h₂ γ hγ)
      smul_mem' := fun a {φ} h γ hγ ↦ by
        have hsm : slash k γ (a • φ) = a • slash k γ φ := (slashLinear k γ).map_smul a φ
        rw [hsm]; exact (h γ hγ).const_smul_left a }

/-- Automatic `ClassicalLevelOneForms` membership via Koecher's principle when `2 ≤ [F : ℚ]`. -/
theorem koecher_mem_classicalLevelOneForms (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ Gamma P 𝔫 c, slash k γ φ = φ) :
    φ ∈ ClassicalLevelOneForms P k 𝔫 c := by
  refine ⟨⟨?_, hhol⟩, koecher_isBigO_slash_of_Gamma hF P hhol hinv⟩
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, slashLinear_apply, sub_eq_zero]
  exact hinv

theorem component_slash_isBigO (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (c : NarrowClassGroup F) :
    ∀ γ ∈ GL2Plus F, slash k γ (component P c f) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  intro γ hγ
  have haut := mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (diagEmb γ⁻¹ * componentRep P c)
  have heq : (fun w ↦ f w (diagEmb γ * (diagEmb γ⁻¹ * componentRep P c))) = component P c f := by
    ext w
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rfl
  rw [heq] at haut
  rw [haut]
  exact hf.2 (diagEmb γ⁻¹ * componentRep P c)

theorem classicalLevelOne_slash_eq {P : PolarizationData F} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} (φ : ClassicalLevelOneForms P k 𝔫 c)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c) :
    slash k γ φ.1 = φ.1 := by
  have h := φ.2.1.1
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, slashLinear_apply, sub_eq_zero] at h
  exact h γ hγ

/-- Component decomposition `M_k(K₁(𝔫)) ≃ₗ[ℂ] ∀ c : Cl⁺(F), M_k(Γ_c(𝔫), ℂ)`. -/
def modularFormsEquivClassicalComponents (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    ModularForms (F := F) k (K1 𝔫) ≃ₗ[ℂ]
      ∀ c : NarrowClassGroup F, ClassicalLevelOneForms P k 𝔫 c where
  toFun f c :=
    ⟨component P c f.1,
      ⟨⟨by
          simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
            LinearMap.id_apply, slashLinear_apply, sub_eq_zero]
          exact fun γ hγ ↦ component_slash_eq P f.2 hγ,
        component_isHolomorphic P c f.2⟩,
       component_slash_isBigO P f.2 c⟩⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext rfl
  map_smul' _ _ := funext fun _ ↦ Subtype.ext rfl
  invFun φ :=
    ⟨ofComponents P k 𝔫 (fun c ↦ (φ c).1),
      ofComponents_mem_ModularForms P
        (fun c _ hγ ↦ classicalLevelOne_slash_eq (φ c) hγ)
        (fun c ↦ (φ c).2.1.2)
        (fun c ↦ (φ c).2.2)⟩
  left_inv f := Subtype.ext (ofComponents_component P f.2)
  right_inv φ := funext fun c ↦ Subtype.ext <| component_ofComponents P
    (fun c' _ hγ ↦ classicalLevelOne_slash_eq (φ c') hγ) c

@[simp]
theorem modularFormsEquivClassicalComponents_apply (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (f : ModularForms (F := F) k (K1 𝔫)) (c : NarrowClassGroup F) :
    (modularFormsEquivClassicalComponents P k 𝔫 f c).1 = component P c f.1 := rfl

/-- The `Gamma P 𝔫 c`-invariant `ℂ`-submodule of `ClassicalPrincipalForms P k 𝔪 c`. -/
def principalLevelOneInvariants (P : PolarizationData F) (k : ℤ) (𝔪 𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Submodule ℂ (ClassicalPrincipalForms P k 𝔪 c) where
  carrier := {φ | ∀ γ ∈ Gamma P 𝔫 c, slash k γ φ.1 = φ.1}
  zero_mem' γ _ := by ext z; simp [slash]
  add_mem' {φ₁ φ₂} h₁ h₂ γ hγ := by
    change slash k γ (φ₁.1 + φ₂.1) = φ₁.1 + φ₂.1
    have hadd : slash k γ (φ₁.1 + φ₂.1) = slash k γ φ₁.1 + slash k γ φ₂.1 :=
      (slashLinear k γ).map_add φ₁.1 φ₂.1
    rw [hadd, h₁ γ hγ, h₂ γ hγ]
  smul_mem' a {φ} h γ hγ := by
    change slash k γ (a • φ.1) = a • φ.1
    have hsm : slash k γ (a • φ.1) = a • slash k γ φ.1 := (slashLinear k γ).map_smul a φ.1
    rw [hsm, h γ hγ]

/-- When `𝔪 ≤ 𝔫`, `ClassicalLevelOneForms P k 𝔫 c` identifies with the `Gamma P 𝔫 c`-invariant
subspace of `ClassicalPrincipalForms P k 𝔪 c`. -/
def classicalLevelOneEquivPrincipalInvariants (P : PolarizationData F) (k : ℤ)
    {𝔪 𝔫 : (Ideal (𝓞 F))⁰} (hmn : 𝔪.1 ≤ 𝔫.1) (c : NarrowClassGroup F) :
    ClassicalLevelOneForms P k 𝔫 c ≃ₗ[ℂ] principalLevelOneInvariants P k 𝔪 𝔫 c where
  toFun φ :=
    ⟨⟨φ.1, ⟨⟨by
        simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
          LinearMap.id_apply, slashLinear_apply, sub_eq_zero]
        intro γ hγ
        exact classicalLevelOne_slash_eq φ (GammaPrincipal_le_Gamma P hmn c hγ),
      φ.2.1.2⟩, φ.2.2⟩⟩,
      fun _ hγ ↦ classicalLevelOne_slash_eq φ hγ⟩
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)
  invFun φ :=
    ⟨φ.1.1, ⟨⟨by
        simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
          LinearMap.id_apply, slashLinear_apply, sub_eq_zero]
        exact φ.2,
      φ.1.2.1.2⟩, φ.1.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Extend holomorphic `GammaPrincipal P 𝔪 c`-invariant sections from an open locus `U ⊆ Y`
across a codimension-`≥ 2` boundary (`HartogsExtension`) and upgrade them automatically to
`ClassicalPrincipalForms P k 𝔪 c` via Koecher's principle (`[F : ℚ] ≥ 2`). -/
def classicalPrincipalOfOpenHartogs (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {Y : Scheme} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (ℒ : InvertibleSheaf Y) [Module ℂ Γ(ℒ.obj, ⊤)]
    (U : Y.Opens) [Module ℂ Γ(ℒ.obj, U)]
    (hres : ∀ (a : ℂ) (s : Γ(ℒ.obj, ⊤)),
      ℒ.obj.presheaf.map (TopologicalSpace.Opens.leTop U).op (a • s) =
        a • ℒ.obj.presheaf.map (TopologicalSpace.Opens.leTop U).op s)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (anU : Γ(ℒ.obj, U) →ₗ[ℂ] (HilbertHalfSpace F → ℂ))
    (hhol : ∀ u : Γ(ℒ.obj, U), IsHolomorphic (anU u))
    (hinv : ∀ u : Γ(ℒ.obj, U), ∀ γ ∈ GammaPrincipal P 𝔪 c, slash k γ (anU u) = anU u) :
    {an : Γ(ℒ.obj, ⊤) →ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c //
      (∀ s : Γ(ℒ.obj, ⊤), (an s).1 = anU (ℒ.obj.presheaf.map (TopologicalSpace.Opens.leTop U).op s)) ∧
      (Function.Injective anU → Function.Injective an)} :=
  let res := ℒ.obj.presheaf.map (TopologicalSpace.Opens.leTop U).op
  let hbij := hartogs_sections_bijective_of_isInvertible ℒ U hcodim
  let an : Γ(ℒ.obj, ⊤) →ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c :=
    { toFun := fun s ↦
        ⟨anU (res s), koecher_mem_classicalPrincipalForms hF P k 𝔪 c (hhol (res s)) (hinv (res s))⟩
      map_add' := fun s₁ s₂ ↦ Subtype.ext <| by
        change anU (res (s₁ + s₂)) = anU (res s₁) + anU (res s₂)
        rw [map_add, map_add]
      map_smul' := fun a s ↦ Subtype.ext <| by
        change anU (res (a • s)) = a • anU (res s)
        rw [hres a s, map_smul] }
  ⟨an, fun _ ↦ rfl, fun hinj s₁ s₂ hs ↦
    hbij.1 (hinj (congrArg Subtype.val hs))⟩

/-- Bundled component GAGA equivalence `Γ(ℒ, ⊤) ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c` from
`RMComponentGAGAHelpers.mkComponentGAGAData_of_rational_criterion` and `GAGASheetBridge`. -/
theorem componentGAGAEquiv_of_rational_criterion
    {P : PolarizationData F} {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    {Y : Scheme} [AlgebraicGeometry.IsIntegral Y] (ℒ : InvertibleSheaf Y)
    [Module ℂ Γ(ℒ.obj, ⊤)]
    (an : Γ(ℒ.obj, ⊤) →ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c)
    (an_injective : Function.Injective an)
    (w : ℕ) (hw : 0 < w)
    (f₀ : HolomorphicHalfSpaceRing F)
    (hf₀_mem : f₀ ∈ classicalPrincipalSubmodule P w 𝔪 c)
    (hf₀_ne : f₀ ≠ 0)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    (hf_basis_mem : ∀ i, f_basis i ∈ classicalPrincipalSubmodule P w 𝔪 c)
    (exists_shift : ∃ (r : ℕ) (h : HolomorphicHalfSpaceRing F),
      0 < r ∧ h ∈ classicalPrincipalSubmodule P ((r * w : ℕ) - k) 𝔪 c ∧ h ≠ 0)
    {U₀ : Y.Opens} (e₀ : SheafOfModules.free PUnit.{1} ≅ SheafOfModules.over ℒ.obj U₀)
    (hU₀ : Dense (U₀ : Set Y))
    {ι : Type*} (U : ι → Y.Opens) (hU_cover : ⨆ i, U i = ⊤)
    (t : ∀ i, SheafOfModules.free PUnit.{1} ≅ SheafOfModules.over ℒ.obj (U i))
    (hNoeth : ∀ i, IsNoetherianRing Γ(Y, U i))
    (hIC : ∀ i, IsIntegrallyClosed Γ(Y, U i))
    {e : ℕ}
    (extract : ∀ (f : ClassicalPrincipalForms P k 𝔪 c) (r : ℕ) (h : HolomorphicHalfSpaceRing F),
      0 < r → h ∈ classicalPrincipalSubmodule P ((r * w : ℕ) - k) 𝔪 c → h ≠ 0 →
        (∃ Q : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X], Q ≠ 0 ∧
          Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
            (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
                (FractionRing (HolomorphicHalfSpaceRing F)) (f_basis i) /
              algebraMap (HolomorphicHalfSpaceRing F)
                (FractionRing (HolomorphicHalfSpaceRing F)) f₀))
            (algebraMap (HolomorphicHalfSpaceRing F)
                (FractionRing (HolomorphicHalfSpaceRing F)) (⟨f.1, f.2.1.2⟩ * h) /
              algebraMap (HolomorphicHalfSpaceRing F)
                (FractionRing (HolomorphicHalfSpaceRing F)) (f₀ ^ r)) = 0) →
        ∃ D : SheetedCoverData (Fintype.card (InfinitePlace F)) e,
          ∀ (Q₀ : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
            (A : Fin e → MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ),
            Q₀ ≠ 0 →
            (∀ x : Fin (Fintype.card (InfinitePlace F)) → ℂ,
              MvPolynomial.eval x D.P ≠ 0 →
                MvPolynomial.eval x Q₀ ≠ 0 ∧
                ∀ j : Fin e, MvPolynomial.eval x Q₀ * D.h x j =
                  ∑ m : Fin e, MvPolynomial.eval x (A m) * D.α x j ^ (m : ℕ)) →
            ∃ q : Y.functionField,
              (∀ s : Γ(ℒ.obj, ⊤), ℒ.obj.rationalFunction e₀ hU₀ ⊤ s = q → an s = f) ∧
              ∀ (i : ι) [Nonempty (U i)], ∃ a b : Γ(Y, U i),
                b ≠ 0 ∧
                (Y.germToFunctionField (U i)) b * q =
                  (Y.germToFunctionField (U i)) a *
                    ℒ.obj.rationalFunction e₀ hU₀ (U i) (ℒ.obj.trivializationGenerator (t i)) ∧
                ∀ (P' : Ideal Γ(Y, U i)) [P'.IsPrime], P'.height = 1 → b ∈ P' →
                  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R)
                    (φ : Localization.AtPrime P' →+* R),
                    (∀ z ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P'), ¬ IsUnit (φ z)) ∧
                    (∃ p ∈ P', φ (algebraMap Γ(Y, U i) (Localization.AtPrime P') p) ≠ 0) ∧
                    φ (algebraMap Γ(Y, U i) (Localization.AtPrime P') b) ∣
                      φ (algebraMap Γ(Y, U i) (Localization.AtPrime P') a)) :
    ∃ eqv : Γ(ℒ.obj, ⊤) ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c, ∀ s, eqv s = an s := by
  let data : ComponentGAGAData F P k 𝔪 c :=
    mkComponentGAGAData_of_rational_criterion ℒ an an_injective w hw f₀ hf₀_mem hf₀_ne
      f_basis hf_basis_mem exists_shift e₀ hU₀ U hU_cover t hNoeth hIC extract
  exact exists_lagrangeSturmGAGA_equiv data

/-- Cover-descent GAGA equivalence: if `π : Y' ⟶ Y` is a finite dominant `G`-cover of a normal
integral `ℂ`-scheme `Y` equipped with a component GAGA equivalence `Γ(ℒ, ⊤) ≃ₗ[ℂ] ClassicalPrincipalForms`,
then the `G`-invariant pullback sections on `Y'` are linearly equivalent to
`ClassicalPrincipalForms P k 𝔪 c`. -/
def componentGAGA_coverDescent {P : PolarizationData F} {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {Y' Y : Scheme} [AlgebraicGeometry.IsIntegral Y']
    [AlgebraicGeometry.IsIntegral Y] [IsNormalScheme Y] (π : Y' ⟶ Y) [IsFinite π]
    [IsDominant π] (sY : Y ⟶ Spec (.of ℂ)) {G : Type*} (σ : G → (Y' ⟶ Y'))
    [∀ g, IsDominant (σ g)] (hσ : ∀ g, σ g ≫ π = π)
    (hgal : ∀ z : Y'.functionField,
      (∀ g, (σ g).functionFieldMap z = z) → ∃ w : Y.functionField, π.functionFieldMap w = z)
    (ℒ : InvertibleSheaf Y)
    (eqv :
      letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      letI : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤
      Γ(ℒ.obj, ⊤) ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c) :
    pullbackGlobalInvariants π sY σ hσ ℒ ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c :=
  letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
  letI : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤
  (galois_invariants_globalSections_equiv π sY σ hσ hgal ℒ).symm.trans eqv

end Lib.HilbertModularForms.Geometry.Engine
