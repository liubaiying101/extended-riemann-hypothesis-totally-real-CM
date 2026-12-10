module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspLift

/-!
# Generic Finite-Cover Cusp Lift into `FormalRingQ0Lat` (`M2b`)

1. `finiteCoverSectionHom`: for any finite morphism `toZ : Y ⟶ Z` from an integral scheme `Y` over
   a domain `O`, an affine open `V₀ ⊆ Z` with chart `φ_Z : Γ(Z, V₀) →+* FormalRingQ0Lat ... O`, and
   a compatible `qExpK : K(Y) →+* FractionRing (FormalRingQ0Lat ... O)` (when `FormalRingQ0Lat` is
   integrally closed), constructs the injective section hom `Γ(Y, toZ ⁻¹ᵁ V₀) →+* FormalRingQ0Lat`.
2. `affineChartCuspPoint` and `affineChartCuspStalkHom`: for ANY chart hom
   `φ : Γ(Y, W) →+* FormalRingQ0Lat ... O` on an affine open `W ⊆ Y` over a local ring `O`,
   produces the cusp point `c_Y ∈ W` and local stalk hom `ψ_Y : 𝒪_{Y, c_Y} →+* FormalRingQ0Lat`,
   with injectivity and base compatibility `hϖ_compat`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section FiniteCoverLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Section-level cusp lift on `toZ ⁻¹ᵁ V₀` for any finite morphism `toZ : Y ⟶ Z` from an integral
scheme `Y` into `FormalRingQ0Lat ... O` (when `FormalRingQ0Lat ... O` is integrally closed). -/
def finiteCoverSectionHom
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)]
    {Z Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (toZ : Y ⟶ Z) [IsFinite toZ]
    {V₀ : Z.Opens} (hV₀ : IsAffineOpen V₀) (hW₀_ne : Nonempty (toZ ⁻¹ᵁ V₀))
    (φ_Z : Γ(Z, V₀) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (qExpK : Y.functionField →+* FractionRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O))
    (hqExpK : ∀ b : Γ(Z, V₀),
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ V₀) (toZ.app V₀ b)) =
        algebraMap _ _ (φ_Z b)) :
    Γ(Y, toZ ⁻¹ᵁ V₀) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O :=
  let _ : Algebra Γ(Z, V₀) Γ(Y, toZ ⁻¹ᵁ V₀) := (toZ.app V₀).hom.toAlgebra
  have hint : (toZ.app V₀).hom.IsIntegral := (toZ.finite_app V₀ hV₀).to_isIntegral
  have _ : IsDomain (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isDomain_formalRingQ0Lat
  let toInt : Γ(Y, toZ ⁻¹ᵁ V₀) →+* integralClosure Γ(Z, V₀) Γ(Y, toZ ⁻¹ᵁ V₀) :=
    { toFun a := ⟨a, hint a⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
  (liftIntegralClosureHom φ_Z (qExpK.comp (Y.germToFunctionField (toZ ⁻¹ᵁ V₀)).hom)
    hqExpK).comp toInt

theorem finiteCoverSectionHom_spec
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)]
    {Z Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (toZ : Y ⟶ Z) [IsFinite toZ]
    {V₀ : Z.Opens} (hV₀ : IsAffineOpen V₀) (hW₀_ne : Nonempty (toZ ⁻¹ᵁ V₀))
    (φ_Z : Γ(Z, V₀) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (qExpK : Y.functionField →+* FractionRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O))
    (hqExpK : ∀ b : Γ(Z, V₀),
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ V₀) (toZ.app V₀ b)) =
        algebraMap _ _ (φ_Z b))
    (a : Γ(Y, toZ ⁻¹ᵁ V₀)) :
    algebraMap _ (FractionRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O))
        (finiteCoverSectionHom toZ hV₀ hW₀_ne φ_Z qExpK hqExpK a) =
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ V₀) a) := by
  let _ : Algebra Γ(Z, V₀) Γ(Y, toZ ⁻¹ᵁ V₀) := (toZ.app V₀).hom.toAlgebra
  have _ : IsDomain (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isDomain_formalRingQ0Lat
  exact liftIntegralClosureHom_spec φ_Z (qExpK.comp (Y.germToFunctionField (toZ ⁻¹ᵁ V₀)).hom)
    hqExpK _

theorem finiteCoverSectionHom_comp
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)]
    {Z Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (toZ : Y ⟶ Z) [IsFinite toZ]
    {V₀ : Z.Opens} (hV₀ : IsAffineOpen V₀) (hW₀_ne : Nonempty (toZ ⁻¹ᵁ V₀))
    (φ_Z : Γ(Z, V₀) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (qExpK : Y.functionField →+* FractionRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O))
    (hqExpK : ∀ b : Γ(Z, V₀),
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ V₀) (toZ.app V₀ b)) =
        algebraMap _ _ (φ_Z b))
    (b : Γ(Z, V₀)) :
    finiteCoverSectionHom toZ hV₀ hW₀_ne φ_Z qExpK hqExpK (toZ.app V₀ b) = φ_Z b := by
  have _ : IsDomain (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isDomain_formalRingQ0Lat
  exact IsFractionRing.injective _ _
    ((finiteCoverSectionHom_spec toZ hV₀ hW₀_ne φ_Z qExpK hqExpK (toZ.app V₀ b)).trans (hqExpK b))

theorem finiteCoverSectionHom_injective
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)]
    {Z Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (toZ : Y ⟶ Z) [IsFinite toZ]
    {V₀ : Z.Opens} (hV₀ : IsAffineOpen V₀) (hW₀_ne : Nonempty (toZ ⁻¹ᵁ V₀))
    (φ_Z : Γ(Z, V₀) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (qExpK : Y.functionField →+* FractionRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O))
    (hqExpK : ∀ b : Γ(Z, V₀),
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ V₀) (toZ.app V₀ b)) =
        algebraMap _ _ (φ_Z b)) :
    Function.Injective (finiteCoverSectionHom toZ hV₀ hW₀_ne φ_Z qExpK hqExpK) := by
  have _ : IsDomain (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isDomain_formalRingQ0Lat
  intro x y hxy
  have h1 := finiteCoverSectionHom_spec toZ hV₀ hW₀_ne φ_Z qExpK hqExpK x
  have h2 := finiteCoverSectionHom_spec toZ hV₀ hW₀_ne φ_Z qExpK hqExpK y
  have h3 := congrArg (algebraMap _ (FractionRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O))) hxy
  exact Y.germToFunctionField_injective (toZ ⁻¹ᵁ V₀) (qExpK.injective (h1.symm.trans (h3.trans h2)))

/-- Given ANY chart hom `φ : Γ(Y, W) →+* FormalRingQ0Lat ... O` on an affine open `W` of a scheme
`Y` over a local ring `O`, produces the cusp point `c_Y : Y` in `W`. -/
def affineChartCuspPoint
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W)
    (φ : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) : Y :=
  let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isLocalRing_formalRingQ0Lat
  hW.fromSpec ⟨Ideal.comap φ (maximalIdeal _), inferInstance⟩

theorem affineChartCuspPoint_mem
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W)
    (φ : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :
    affineChartCuspPoint hW φ ∈ W := by
  let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isLocalRing_formalRingQ0Lat
  change hW.fromSpec _ ∈ (W : Set Y)
  rw [← hW.range_fromSpec]
  exact ⟨_, rfl⟩

/-- Local stalk hom `𝒪_{Y, c_Y} →+* FormalRingQ0Lat ... O` induced by `φ : Γ(Y, W) →+* ...`. -/
def affineChartCuspStalkHom
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W)
    (φ : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :
    Y.presheaf.stalk (affineChartCuspPoint hW φ) →+*
      FormalRingQ0Lat L M_hi hL_hi U hU hUL O := by
  let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isLocalRing_formalRingQ0Lat
  let p_Y : PrimeSpectrum Γ(Y, W) := ⟨Ideal.comap φ (maximalIdeal _), inferInstance⟩
  let x := affineChartCuspPoint hW φ
  have hx : x ∈ W := affineChartCuspPoint_mem hW φ
  let _ : Algebra Γ(Y, W) (Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨x, hx⟩
  have _ : IsLocalization p_Y.asIdeal.primeCompl (Y.presheaf.stalk x) :=
    hW.isLocalization_stalk' p_Y hx
  exact IsLocalization.lift (M := p_Y.asIdeal.primeCompl) (S := Y.presheaf.stalk x) (g := φ)
    fun s ↦ notMem_maximalIdeal.mp s.2

theorem affineChartCuspStalkHom_germ
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W)
    (φ : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) (a : Γ(Y, W)) :
    affineChartCuspStalkHom hW φ (Y.presheaf.germ W (affineChartCuspPoint hW φ)
        (affineChartCuspPoint_mem hW φ) a) = φ a := by
  let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isLocalRing_formalRingQ0Lat
  let p_Y : PrimeSpectrum Γ(Y, W) := ⟨Ideal.comap φ (maximalIdeal _), inferInstance⟩
  let x := affineChartCuspPoint hW φ
  have hx : x ∈ W := affineChartCuspPoint_mem hW φ
  let _ : Algebra Γ(Y, W) (Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨x, hx⟩
  have _ : IsLocalization p_Y.asIdeal.primeCompl (Y.presheaf.stalk x) :=
    hW.isLocalization_stalk' p_Y hx
  exact IsLocalization.lift_eq (M := p_Y.asIdeal.primeCompl) (S := Y.presheaf.stalk x) _ a

instance isLocalHom_affineChartCuspStalkHom
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W)
    (φ : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :
    let _ := isLocalRing_formalRingQ0Lat (F := F) (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) (R := O)
    IsLocalHom (affineChartCuspStalkHom hW φ) := by
  intro _
  let p_Y : PrimeSpectrum Γ(Y, W) := ⟨Ideal.comap φ (maximalIdeal _), inferInstance⟩
  let x := affineChartCuspPoint hW φ
  have hx : x ∈ W := affineChartCuspPoint_mem hW φ
  let _ : Algebra Γ(Y, W) (Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨x, hx⟩
  have _ : IsLocalization p_Y.asIdeal.primeCompl (Y.presheaf.stalk x) :=
    hW.isLocalization_stalk' p_Y hx
  constructor
  intro z hz
  obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective p_Y.asIdeal.primeCompl z
  dsimp only at hmk
  have hsp : z * algebraMap _ (Y.presheaf.stalk x) s.1 = algebraMap _ _ a := by
    have := IsLocalization.mk'_spec (S := Y.presheaf.stalk x) a s
    rwa [hmk] at this
  have ha : a ∉ p_Y.asIdeal := fun hap ↦ by
    have hm := congrArg (affineChartCuspStalkHom hW φ) hsp
    have hfa : affineChartCuspStalkHom hW φ (algebraMap _ (Y.presheaf.stalk x) a) = φ a :=
      IsLocalization.lift_eq (M := p_Y.asIdeal.primeCompl) (S := Y.presheaf.stalk x) _ a
    have hfs : affineChartCuspStalkHom hW φ (algebraMap _ (Y.presheaf.stalk x) s.1) = φ s.1 :=
      IsLocalization.lift_eq (M := p_Y.asIdeal.primeCompl) (S := Y.presheaf.stalk x) _ s.1
    rw [map_mul, hfa, hfs] at hm
    have hprod : affineChartCuspStalkHom hW φ z * φ s.1 ∈ maximalIdeal _ := hm ▸ hap
    exact (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).mp hprod |>.elim
      (fun hzm ↦ notMem_maximalIdeal.mpr hz hzm) fun hsm ↦ s.2 hsm
  have hu_a : IsUnit (algebraMap Γ(Y, W) (Y.presheaf.stalk x) a) :=
    IsLocalization.map_units (Y.presheaf.stalk x) (⟨a, ha⟩ : p_Y.asIdeal.primeCompl)
  exact (IsUnit.mul_iff.mp (hsp.symm ▸ hu_a)).1

theorem affineChartCuspStalkHom_injective
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W)
    (φ : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hφ : Function.Injective φ) :
    Function.Injective (affineChartCuspStalkHom hW φ) := by
  let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := isLocalRing_formalRingQ0Lat
  let p_Y : PrimeSpectrum Γ(Y, W) := ⟨Ideal.comap φ (maximalIdeal _), inferInstance⟩
  let x := affineChartCuspPoint hW φ
  have hx : x ∈ W := affineChartCuspPoint_mem hW φ
  let _ : Algebra Γ(Y, W) (Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨x, hx⟩
  have _ : IsLocalization p_Y.asIdeal.primeCompl (Y.presheaf.stalk x) :=
    hW.isLocalization_stalk' p_Y hx
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective p_Y.asIdeal.primeCompl z
  dsimp only at hmk
  have hsp : z * algebraMap _ (Y.presheaf.stalk x) s.1 = algebraMap _ _ a := by
    have := IsLocalization.mk'_spec (S := Y.presheaf.stalk x) a s
    rwa [hmk] at this
  have hfa : φ a = 0 := by
    have hm := congrArg (affineChartCuspStalkHom hW φ) hsp
    have hlift : affineChartCuspStalkHom hW φ (algebraMap _ (Y.presheaf.stalk x) a) = φ a :=
      IsLocalization.lift_eq (M := p_Y.asIdeal.primeCompl) (S := Y.presheaf.stalk x) _ a
    rw [map_mul, hz, zero_mul, hlift] at hm
    exact hm.symm
  have ha0 : a = 0 := hφ (hfa.trans (map_zero _).symm)
  rw [← hmk, ha0, IsLocalization.mk'_zero]

theorem affineChartCuspStalkHom_germ_base
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O))
    {W : Y.Opens} (hW : IsAffineOpen W)
    (φ : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hbase : ∀ o : O, φ (toBase.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv o)) =
      FormalRingQ0Lat.constHom O o) (o : O) :
    affineChartCuspStalkHom hW φ (Y.presheaf.germ ⊤ (affineChartCuspPoint hW φ) trivial
        (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o))) =
      FormalRingQ0Lat.constHom O o := by
  rw [← Y.presheaf.germ_res (homOfLE le_top) (affineChartCuspPoint hW φ)
      (affineChartCuspPoint_mem hW φ)]
  change affineChartCuspStalkHom hW φ (Y.presheaf.germ W (affineChartCuspPoint hW φ)
      (affineChartCuspPoint_mem hW φ)
      (toBase.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv o))) = _
  rw [affineChartCuspStalkHom_germ, hbase]

end FiniteCoverLift

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
