module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.OpenHolomorphic
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
import Mathlib.Tactic.Lemma

/-!
# Complex Uniformisation Data, Analytic Chart Evaluation (`evChart`), & Global Hartogs Evaluation

Given a normal integral locally Noetherian `ℂ`-scheme `Y` over `Spec (.of ℂ)`, an open locus
`U : Y.Opens` with codimension-`≥ 2` complement (`∀ x ∉ U, 2 ≤ Order.coheight x`), and a
holomorphic uniformisation `η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U.toScheme)` with dense
image:

1. `ComplexUniformisationData F Y U sY`: bundles `η`, structure-morphism compatibility,
   `HolomorphicAt`, `IsHolomorphicImmersionAt`, and `Dense (Set.range ...)`.
2. `chartOpen D W`: the open subset `η⁻¹(W ∩ U) ⊆ halfSpaceSet F` for any open `W : Y.Opens`.
3. `evChartOpen D W`: the `ℂ`-algebra homomorphism
   `Γ(Y, W) →ₐ[ℂ] HolomorphicOnOpen F (chartOpen D W)`.
4. `hevChartOpen_injective`: injectivity of `evChartOpen D W` from `IsIntegral Y` and `D.h_dense`.
5. `evGlobalOfCodimTwo` / `evOpenGlobal`: global `ℂ`-algebra homomorphism
   `Γ(Y, U) →ₐ[ℂ] HolomorphicHalfSpaceRing F` and `Γ(Y, ⊤) →ₐ[ℂ] HolomorphicHalfSpaceRing F`
   via Hartogs extension across `Y \ U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Opposite Order TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine New New.PointFn
  TauCeti TauCeti.AlgebraicGeometry
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section UniformisationData

/-- Holomorphic uniformisation data on an open abelian locus `U ⊆ Y` of a `ℂ`-scheme `Y`. -/
structure ComplexUniformisationData (F : Type) [Field F] [NumberField F]
    (Y : Scheme.{0}) (U : Y.Opens) (sY : Y ⟶ Spec (.of ℂ)) : Type 1 where
  η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U.toScheme)
  h_over : ∀ τ : HilbertHalfSpace F, (η τ ≫ U.ι) ≫ sY = 𝟙 (Spec (.of ℂ))
  h_hol : ∀ z₀ ∈ halfSpaceSet F,
    New.HolomorphicAt (fun z : InfinitePlace F → ℂ ↦
      η (fun p ↦ UpperHalfPlane.ofComplex (z p)) ≫ U.ι) z₀
  h_imm : ∀ z₀ ∈ halfSpaceSet F,
    New.IsHolomorphicImmersionAt (fun z : InfinitePlace F → ℂ ↦
      η (fun p ↦ UpperHalfPlane.ofComplex (z p)) ≫ U.ι) z₀
  h_dense : Dense (Set.range fun τ : HilbertHalfSpace F ↦
    (η τ ≫ U.ι) (IsLocalRing.closedPoint ℂ))

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}} {U : Y.Opens}
  {sY : Y ⟶ Spec (.of ℂ)}

/-- Family of `Spec ℂ`-points of `Y` parametrized by `InfinitePlace F → ℂ` (via `ofComplex`). -/
def ComplexUniformisationData.family (D : ComplexUniformisationData F Y U sY)
    (z : InfinitePlace F → ℂ) : Spec (.of ℂ) ⟶ Y :=
  D.η (fun p ↦ UpperHalfPlane.ofComplex (z p)) ≫ U.ι

lemma ComplexUniformisationData.family_of_halfSpace (D : ComplexUniformisationData F Y U sY)
    (τ : HilbertHalfSpace F) :
    D.family (fun p ↦ (τ p : ℂ)) = D.η τ ≫ U.ι := by
  have heq : (fun p ↦ UpperHalfPlane.ofComplex ((τ p : ℂ))) = τ :=
    funext fun p ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ p).im_pos
  dsimp [ComplexUniformisationData.family]
  rw [heq]

/-- Preimage of an open subset `W : Y.Opens` inside `halfSpaceSet F` along `D.family`. -/
def chartOpen (D : ComplexUniformisationData F Y U sY) (W : Y.Opens) :
    Set (InfinitePlace F → ℂ) :=
  {z | ∃ _hz : z ∈ halfSpaceSet F, New.LandsIn (D.family z) W}

theorem chartOpen_subset_halfSpaceSet (D : ComplexUniformisationData F Y U sY) (W : Y.Opens) :
    chartOpen D W ⊆ halfSpaceSet F := fun _ h ↦ h.1

theorem isOpen_chartOpen (D : ComplexUniformisationData F Y U sY) (W : Y.Opens) :
    IsOpen (chartOpen D W) := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ ⟨hz₀, hW₀⟩
  have hnear : ∀ᶠ z in 𝓝 z₀, New.LandsIn (D.family z) W :=
    (D.h_hol z₀ hz₀ (PointFn.isRegularOn_ofSection (0 : Γ(Y, W))) hW₀).1
  filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₀, hnear] with z hz hWz
  exact ⟨hz, hWz⟩

theorem chartOpen_top (D : ComplexUniformisationData F Y U sY) :
    chartOpen D ⊤ = halfSpaceSet F := by
  ext z
  exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, landsIn_top⟩⟩

lemma ComplexUniformisationData.algebraMap_eval (D : ComplexUniformisationData F Y U sY)
    (W : Y.Opens) (c : ℂ) {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen D W) :
    letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
    letI : Algebra ℂ Γ(Y, W) := ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom.toAlgebra
    ofSection (algebraMap ℂ Γ(Y, W) c) (.of ℂ) (D.family z) = c := by
  let _ : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
  change ofSection (((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom c) (.of ℂ)
    (D.family z) = c
  have h_app : ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom c =
      sY.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    rfl
  rw [h_app, ofSection_appLE sY le_top _ hz.2]
  have hover : D.family z ≫ sY = Spec.map (𝟙 (CommRingCat.of ℂ)) := by
    rw [Spec.map_id]
    exact D.h_over _
  rw [hover]
  exact ofSection_ΓSpecIso_inv (𝟙 (CommRingCat.of ℂ)) c

/-- `RingHom` evaluating sections `Γ(Y, W)` on `chartOpen D W` along `D.family`. -/
def evChartOpenRing (D : ComplexUniformisationData F Y U sY) (W : Y.Opens) :
    Γ(Y, W) →+* HolomorphicOnOpen F (chartOpen D W) where
  toFun s := ⟨fun z ↦ ofSection s (.of ℂ) (D.family z.1), by
      intro z hz
      have han := (D.h_hol z hz.1 (PointFn.isRegularOn_ofSection s) hz.2).2
      have hnear : ∀ᶠ w in 𝓝 z, w ∈ chartOpen D W :=
        (isOpen_chartOpen D W).mem_nhds hz
      have hdiff : DifferentiableAt ℂ
          (extendZero F (chartOpen D W) (fun u ↦ ofSection s (.of ℂ) (D.family u.1))) z := by
        refine (han.differentiableAt.congr_of_eventuallyEq ?_)
        filter_upwards [hnear] with w hw
        exact extendZero_apply_of_mem (chartOpen D W) hw
      exact hdiff.differentiableWithinAt⟩
  map_one' := by
    ext z hz
    change ofSection (1 : Γ(Y, W)) (.of ℂ) (D.family z) = 1
    rw [ofSection_eq hz.2, map_one]
  map_mul' a b := by
    ext z hz
    change ofSection (a * b) (.of ℂ) (D.family z) =
      ofSection a (.of ℂ) (D.family z) * ofSection b (.of ℂ) (D.family z)
    rw [ofSection_eq hz.2, ofSection_eq hz.2, ofSection_eq hz.2, map_mul]
  map_zero' := by
    ext z hz
    change ofSection (0 : Γ(Y, W)) (.of ℂ) (D.family z) = 0
    rw [ofSection_eq hz.2, map_zero]
  map_add' a b := by
    ext z hz
    change ofSection (a + b) (.of ℂ) (D.family z) =
      ofSection a (.of ℂ) (D.family z) + ofSection b (.of ℂ) (D.family z)
    rw [ofSection_eq hz.2, ofSection_eq hz.2, ofSection_eq hz.2, map_add]

/-- `ℂ`-algebra homomorphism evaluating sections `Γ(Y, W)` on `chartOpen D W` along `D.family`,
for any `ℂ`-algebra structure compatible with `baseRingToStructurePresheaf ℂ`. -/
def evChartOpen (D : ComplexUniformisationData F Y U sY) (W : Y.Opens)
    [Algebra ℂ Γ(Y, W)]
    (hAlg : letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      ∀ c : ℂ, algebraMap ℂ Γ(Y, W) c = ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom c) :
    Γ(Y, W) →ₐ[ℂ] HolomorphicOnOpen F (chartOpen D W) :=
  { evChartOpenRing D W with
    commutes' c := by
      ext z hz
      change ofSection (algebraMap ℂ Γ(Y, W) c) (.of ℂ) (D.family z) = c
      rw [hAlg c]
      exact D.algebraMap_eval W c hz }

@[simp]
theorem evChartOpen_eval (D : ComplexUniformisationData F Y U sY) (W : Y.Opens)
    [Algebra ℂ Γ(Y, W)]
    (hAlg : letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      ∀ c : ℂ, algebraMap ℂ Γ(Y, W) c = ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom c)
    (s : Γ(Y, W)) {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen D W) :
    (evChartOpen D W hAlg s).eval hz = ofSection s (.of ℂ) (D.family z) := rfl

theorem hevChartOpenRing_injective [AlgebraicGeometry.IsIntegral Y]
    (D : ComplexUniformisationData F Y U sY) (W : Y.Opens) :
    Function.Injective (evChartOpenRing D W) := by
  refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_
  by_cases hW : Nonempty W
  · have : Nonempty W := hW
    obtain ⟨⟨w₀, hw₀⟩⟩ := hW
    by_contra hs_ne
    have hgen_mem : genericPoint Y ∈ W :=
      (genericPoint_specializes w₀).mem_open W.isOpen hw₀
    have hgerm_ne : Y.presheaf.germ W (genericPoint Y) hgen_mem s ≠ 0 := fun h0 ↦
      hs_ne (Y.germToFunctionField_injective W (by
        rw [← Y.algebraMap_germ_eq_germToFunctionField hgen_mem s, h0, map_zero, map_zero]))
    have hgen_basic : genericPoint Y ∈ Y.basicOpen s :=
      (Y.mem_basicOpen s (genericPoint Y) hgen_mem).mpr (Ne.isUnit hgerm_ne)
    obtain ⟨_, hτ_mem, τ, rfl⟩ := D.h_dense.inter_open_nonempty (Y.basicOpen s)
      (Y.basicOpen s).isOpen ⟨genericPoint Y, hgen_basic⟩
    let z : InfinitePlace F → ℂ := fun p ↦ (τ p : ℂ)
    have hτW : LandsIn (D.η τ ≫ U.ι) W :=
      landsIn_iff_mem.mpr (Y.basicOpen_le s hτ_mem)
    have hz : z ∈ chartOpen D W := ⟨fun p ↦ (τ p).im_pos, by
      rw [D.family_of_halfSpace τ]; exact hτW⟩
    have hunit : IsUnit ((evChartOpenRing D W s).eval hz) := by
      change IsUnit (ofSection s (.of ℂ) (D.family z))
      rw [D.family_of_halfSpace τ]
      exact (landsIn_basicOpen hτW s).1 (landsIn_iff_mem.mpr hτ_mem)
    have h0 : (evChartOpenRing D W s).eval hz = 0 := by
      have h_eq := congrArg (fun f : HolomorphicOnOpen F (chartOpen D W) ↦ f.eval hz) hs
      simpa using h_eq
    exact hunit.ne_zero h0
  · exact Y.IsSheaf.section_ext fun x hx ↦
      (hW ⟨⟨x, hx⟩⟩).elim

theorem hevChartOpen_injective [AlgebraicGeometry.IsIntegral Y]
    (D : ComplexUniformisationData F Y U sY) (W : Y.Opens) [Algebra ℂ Γ(Y, W)]
    (hAlg : letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      ∀ c : ℂ, algebraMap ℂ Γ(Y, W) c = ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom c) :
    Function.Injective (evChartOpen D W hAlg) :=
  hevChartOpenRing_injective D W

/-- Global analytic evaluation `Γ(Y, ⊤) →+* HolomorphicHalfSpaceRing F`. -/
def evGlobalRing (D : ComplexUniformisationData F Y U sY) :
    Γ(Y, ⊤) →+* HolomorphicHalfSpaceRing F where
  toFun s := ⟨fun τ ↦ ofSection s (.of ℂ) (D.η τ ≫ U.ι), by
      intro z hz
      have han := (D.h_hol z hz (PointFn.isRegularOn_ofSection s) landsIn_top).2
      exact han.differentiableAt.differentiableWithinAt⟩
  map_one' := by
    ext τ
    change ofSection (1 : Γ(Y, ⊤)) (.of ℂ) (D.η τ ≫ U.ι) = 1
    rw [ofSection_eq landsIn_top, map_one]
  map_mul' a b := by
    ext τ
    change ofSection (a * b) (.of ℂ) (D.η τ ≫ U.ι) =
      ofSection a (.of ℂ) (D.η τ ≫ U.ι) * ofSection b (.of ℂ) (D.η τ ≫ U.ι)
    rw [ofSection_eq landsIn_top, ofSection_eq landsIn_top, ofSection_eq landsIn_top, map_mul]
  map_zero' := by
    ext τ
    change ofSection (0 : Γ(Y, ⊤)) (.of ℂ) (D.η τ ≫ U.ι) = 0
    rw [ofSection_eq landsIn_top, map_zero]
  map_add' a b := by
    ext τ
    change ofSection (a + b) (.of ℂ) (D.η τ ≫ U.ι) =
      ofSection a (.of ℂ) (D.η τ ≫ U.ι) + ofSection b (.of ℂ) (D.η τ ≫ U.ι)
    rw [ofSection_eq landsIn_top, ofSection_eq landsIn_top, ofSection_eq landsIn_top, map_add]

/-- Global `ℂ`-algebra evaluation `Γ(Y, ⊤) →ₐ[ℂ] HolomorphicHalfSpaceRing F`. -/
def evGlobal (D : ComplexUniformisationData F Y U sY) [Algebra ℂ Γ(Y, ⊤)]
    (hAlg : letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      ∀ c : ℂ, algebraMap ℂ Γ(Y, ⊤) c = ((Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c) :
    Γ(Y, ⊤) →ₐ[ℂ] HolomorphicHalfSpaceRing F :=
  { evGlobalRing D with
    commutes' c := by
      ext τ
      have hz : (fun p ↦ (τ p : ℂ)) ∈ chartOpen D ⊤ := by
        rw [chartOpen_top]; exact fun p ↦ (τ p).im_pos
      have h := D.algebraMap_eval ⊤ c hz
      rw [D.family_of_halfSpace τ] at h
      change ofSection (algebraMap ℂ Γ(Y, ⊤) c) (.of ℂ) (D.η τ ≫ U.ι) = c
      rw [hAlg c]
      exact h }

@[simp]
theorem evGlobal_apply (D : ComplexUniformisationData F Y U sY) [Algebra ℂ Γ(Y, ⊤)]
    (hAlg : letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      ∀ c : ℂ, algebraMap ℂ Γ(Y, ⊤) c = ((Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c)
    (s : Γ(Y, ⊤)) (τ : HilbertHalfSpace F) :
    (evGlobal D hAlg s).1 τ = ofSection s (.of ℂ) (D.η τ ≫ U.ι) := rfl

theorem hevGlobal_injective [AlgebraicGeometry.IsIntegral Y]
    (D : ComplexUniformisationData F Y U sY) [Algebra ℂ Γ(Y, ⊤)]
    (hAlg : letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      ∀ c : ℂ, algebraMap ℂ Γ(Y, ⊤) c = ((Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c) :
    Function.Injective (evGlobal D hAlg) := by
  intro s₁ s₂ h
  apply hevChartOpenRing_injective D ⊤
  ext z hz
  exact congrArg (fun f : HolomorphicHalfSpaceRing F ↦
    f.1 (fun p ↦ UpperHalfPlane.ofComplex (z p))) h

/-- Algebraic Hartogs ring equivalence `Γ(Y, ⊤) ≃+* Γ(Y, U)` across a codimension-`≥ 2`
boundary `Y \ U`. -/
def hartogsRingEquivOfCodimTwo [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U : Y.Opens) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) :
    Γ(Y, ⊤) ≃+* Γ(Y, U) :=
  let hbij : Function.Bijective (Y.presheaf.map U.leTop.op) :=
    Scheme.Modules.presheaf_map_leTop_bijective_of_two_le_depth
      (_root_.SheafOfModules.unit Y.ringCatSheaf) U
      fun _ hx ↦ two_le_stalkDepth_unit_of_isNormalScheme (hcodim _ hx)
  RingEquiv.ofBijective (Y.presheaf.map U.leTop.op).hom hbij

/-- Analytic evaluation `Γ(Y, U) →+* HolomorphicHalfSpaceRing F` obtained by Hartogs extension
across the codimension-`≥ 2` boundary `Y \ U` followed by `evGlobalRing D`. -/
def evOpenGlobalRing [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (D : ComplexUniformisationData F Y U sY) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) :
    Γ(Y, U) →+* HolomorphicHalfSpaceRing F :=
  (evGlobalRing D).comp (hartogsRingEquivOfCodimTwo U hcodim).symm.toRingHom

theorem hevOpenGlobalRing_injective [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (D : ComplexUniformisationData F Y U sY)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) :
    Function.Injective (evOpenGlobalRing D hcodim) := by
  intro s₁ s₂ h
  apply (hartogsRingEquivOfCodimTwo U hcodim).symm.injective
  apply hevChartOpenRing_injective D ⊤
  ext z hz
  exact congrArg (fun f : HolomorphicHalfSpaceRing F ↦
    f.1 (fun p ↦ UpperHalfPlane.ofComplex (z p))) h

end UniformisationData

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
