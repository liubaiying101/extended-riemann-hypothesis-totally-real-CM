module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspFrobMod2
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspFrobMod2Strict
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalFunctionsIdempotent
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactGRing
public import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugNullChart
public import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugNullQSeries
import Lib.HilbertModularForms.Geometry.Engine.GRingSurjective
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Completed Cusp-Chart Isomorphisms on `rmMinCompactAug`

1. `rmAugFormalRingUnramEquiv`: canonical identification of the true-lattice `FormalRingQ0Lat`
   for `rmThetaDualLat P e n r` with `FormalRingQ0 (rmThetaTwoBaseDual ...)` whenever
   `frobMod2Sq F` is surjective (in particular whenever `2 ∤ discr F`).
2. `rmMinCompactAug_stalk_isDomain_isIntegrallyClosed` and
   `rmMinCompactAug_stalk_isGRing_of_isGRing_base`: normal-domain and G-ring properties of every
   stalk of `rmMinCompactAug X C_aug`.
3. `rmMinCompactAug_cuspChartIsoLat_of_isGRing`,
   `rmMinCompactAug_cuspChartIso_of_not_two_dvd_discr`, and
   `rmMinCompactAug_specialFiber_cuspChart_of_not_two_dvd_discr`: completed cusp-chart
   isomorphisms on `rmMinCompactAug` and its special fiber over complete DVRs `O`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section AugMinCompactS5Bridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical identification of `FormalRingQ0Lat (rmThetaDualLat P e n r)` with
`FormalRingQ0 (rmThetaTwoBaseDual ...)` when `frobMod2Sq F` is surjective (`2 ∤ d_F`). -/
def rmAugFormalRingUnramEquiv (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hsurj : Function.Surjective (frobMod2Sq F)) (R : Type*) [CommRing R] :
    FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) R ≃+*
      FormalRingQ0
        (rmThetaTwoBaseDual P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R := by
  let hd0 := (odd_polDegree_of_isOddPolChoice he).pos.ne'
  let M₁ := rmThetaTwoBaseDual P hn.pos.ne' hr.pos.ne' hd0
  let M₂ := rmThetaCongDualLat P hn.pos.ne' hr.pos.ne' hd0
  let U := rmAugCuspUnitSubgroup P e n r
  let hU := rmAugCuspUnitSubgroup_le_totPos P e n r
  have heq_sub : rmThetaDualLat P e n r =
      ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ :=
    rmThetaDualLat_eq_twoBaseDual_of_frobMod2Sq_surjective P he hn hr hsurj
  have h12 : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂ := by
    intro ν hν
    have hν' : ν ∈ rmThetaDualLat P e n r := heq_sub ▸ hν
    exact rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne' hd0 hν'
  let L_ring := FormalRingQ0Lat (rmThetaDualLat P e n r) M₂
    (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne') U hU
    (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) R
  let incl : FormalRingQ0 M₁ U hU R →+* L_ring :=
    (formalRingQ0OfLe h12 U hU R).codRestrict L_ring fun g ν hν ↦ by
      classical
      change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
        g.1.coeff ⟨ν.1, h, ν.2.2⟩ else 0) = 0
      split_ifs with h
      · exact absurd (heq_sub ▸ h) hν
      · rfl
  have hinj : Function.Injective incl := fun g₁ g₂ hg ↦
    Subtype.ext <| FormalQSeries.ext <| funext fun ν ↦ by
      classical
      have hc := congrArg (fun f : L_ring ↦ f.1.1.coeff ⟨ν.1, h12 ν.2.1, ν.2.2⟩) hg
      simpa [incl, formalRingQ0OfLe, formalQSeriesOfLe, ν.2.1] using hc
  have hsurj_incl : Function.Surjective incl := fun f ↦ by
    classical
    let g₀ : FormalQSeries F M₁ R := ⟨fun ν ↦ f.1.1.coeff ⟨ν.1, h12 ν.2.1, ν.2.2⟩⟩
    have hg₀ : g₀ ∈ FormalRingQ0 M₁ U hU R := fun u ↦ by
      ext ν
      exact congrArg (fun s : FormalQSeries F M₂ R ↦
        s.coeff ⟨ν.1, h12 ν.2.1, ν.2.2⟩) (f.1.2 u)
    refine ⟨⟨g₀, hg₀⟩, Subtype.ext <| Subtype.ext <| FormalQSeries.ext <| funext fun ν ↦ ?_⟩
    by_cases h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
    · simp [incl, formalRingQ0OfLe, formalQSeriesOfLe, g₀, h]
    · have hnot : ν.1 ∉ rmThetaDualLat P e n r := fun hmem ↦ h (by rw [heq_sub] at hmem; exact hmem)
      simp [incl, formalRingQ0OfLe, formalQSeriesOfLe, h, (f.2 ν hnot).symm]
  exact (RingEquiv.ofBijective incl ⟨hinj, hsurj_incl⟩).symm

/-- Every stalk of `rmMinCompactAug X C_aug` is an integrally closed domain. -/
theorem rmMinCompactAug_stalk_isDomain_isIntegrallyClosed
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (x : rmMinCompactAug X C_aug) :
    IsDomain ((rmMinCompactAug X C_aug).presheaf.stalk x) ∧
      IsIntegrallyClosed ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
  have := isNormalScheme_rmMinCompactAug X C_aug
  isNormalScheme_iff_forall_stalk.mp inferInstance x

/-- Every stalk of `rmMinCompactAug X C_aug` over a G-ring base `O` with
`∀ m, IsGRing (MvPolynomial (Fin m) O)` (e.g. a complete DVR `O`) is a G-ring. -/
theorem rmMinCompactAug_stalk_isGRing_of_isGRing_base
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsGRing O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
    (hpoly : ∀ m : ℕ, IsGRing (MvPolynomial (Fin m) O)) {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) (x : rmMinCompactAug X C_aug) :
    IsGRing ((rmMinCompactAug X C_aug).presheaf.stalk x) := by
  have : IsProper (rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  let f : rmMinCompactAug X C_aug ⟶ Spec (.of O) :=
    rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom
  have : LocallyOfFiniteType f := inferInstance
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : (rmMinCompactAug X C_aug).Opens))
      (TopologicalSpace.Opens.mem_top x)
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of O ⟶ Γ(rmMinCompactAug X C_aug, U),
      Spec.map φ = hU.fromSpec ≫ f := Spec.map_surjective _
  have h_lft : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have hφ_ft : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp h_lft
  let : Algebra O Γ(rmMinCompactAug X C_aug, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType O Γ(rmMinCompactAug X C_aug, U) :=
    RingHom.finiteType_algebraMap.mp hφ_ft
  have : IsGRing Γ(rmMinCompactAug X C_aug, U) := isGRing_of_finiteType_of_mvPolynomial hpoly
  let := (rmMinCompactAug X C_aug).presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  exact IsGRing.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl

/-- Completed cusp-chart isomorphism at a cusp `x : rmMinCompactAug X C_aug` into the true
dual lattice ring `FormalRingQ0Lat (rmThetaDualLat P e n r)` over a complete DVR `O`. -/
def rmMinCompactAug_cuspChartIsoLat_of_isGRing
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [TauCeti.Ring.IsUniversallyJapanese O]
    (hpoly : ∀ m : ℕ, IsGRing (MvPolynomial (Fin m) O)) {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) (x : rmMinCompactAug X C_aug)
    (ψ : (rmMinCompactAug X C_aug).presheaf.stalk x →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O)
    [IsLocalHom ψ]
    (hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ))
    (hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral)
    (hfrac : ∀ s, ∃ a b : AdicCompletion
        (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
        ((rmMinCompactAug X C_aug).presheaf.stalk x),
      b ≠ 0 ∧ formalRingQ0LatAdicLiftHom ψ b * s = formalRingQ0LatAdicLiftHom ψ a) :
    AdicCompletion (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
      ((rmMinCompactAug X C_aug).presheaf.stalk x) ≃+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O :=
  have := isGRing_of_isCompleteDVR O
  have ⟨_hdom, _hic⟩ := rmMinCompactAug_stalk_isDomain_isIntegrallyClosed X C_aug x
  have := rmMinCompactAug_stalk_isGRing_of_isGRing_base hpoly X C_aug hA3 x
  cuspChartIsoLat_of_isGRing ψ hinj hint hfrac

/-- Unramified `2 ∤ discr F` specialization: produces an explicit isomorphism into the
fractional-ideal ring `FormalRingQ0 (rmThetaTwoBaseDual ...)`, plus the induced special-fiber
cusp chart isomorphism over `ResidueField O`. -/
def rmMinCompactAug_cuspChartIso_of_not_two_dvd_discr
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (hdiscr : ¬ (2 : ℤ) ∣ NumberField.discr F)
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [TauCeti.Ring.IsUniversallyJapanese O]
    (hpoly : ∀ m : ℕ, IsGRing (MvPolynomial (Fin m) O)) {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) (x : rmMinCompactAug X C_aug)
    (ψ : (rmMinCompactAug X C_aug).presheaf.stalk x →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O)
    [IsLocalHom ψ]
    (hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ))
    (hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral)
    (hfrac : ∀ s, ∃ a b : AdicCompletion
        (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
        ((rmMinCompactAug X C_aug).presheaf.stalk x),
      b ≠ 0 ∧ formalRingQ0LatAdicLiftHom ψ b * s = formalRingQ0LatAdicLiftHom ψ a) :
    AdicCompletion (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
      ((rmMinCompactAug X C_aug).presheaf.stalk x) ≃+*
      FormalRingQ0
        (rmThetaTwoBaseDual P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) O :=
  (rmMinCompactAug_cuspChartIsoLat_of_isGRing he hn hr hpoly X C_aug hA3 x ψ hinj hint hfrac).trans
    (rmAugFormalRingUnramEquiv P he hn hr (frobMod2Sq_surjective_of_not_two_dvd_discr hdiscr) O)

/-- Unramified `2 ∤ discr F` special-fiber cusp chart isomorphism over `ResidueField O`
matching the `hcusp` interface of `RMFormalFunctionsIdempotent`. -/
theorem rmMinCompactAug_specialFiber_cuspChart_of_not_two_dvd_discr
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (hdiscr : ¬ (2 : ℤ) ∣ NumberField.discr F)
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [TauCeti.Ring.IsUniversallyJapanese O]
    (ϖ : O) (hϖ : Irreducible ϖ)
    (hpoly : ∀ m : ℕ, IsGRing (MvPolynomial (Fin m) O)) {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    (x_k : (specialFiber O (rmMinCompactAugBase X C_aug)).left)
    (ψ : (rmMinCompactAug X C_aug).presheaf.stalk
        (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O)
    [IsLocalHom ψ]
    (hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ))
    (hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral)
    (hfrac : ∀ s, ∃ a b : AdicCompletion
        (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k)))
        ((rmMinCompactAug X C_aug).presheaf.stalk
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k)),
      b ≠ 0 ∧ formalRingQ0LatAdicLiftHom ψ b * s = formalRingQ0LatAdicLiftHom ψ a)
    (hϖ_hat : (rmMinCompactAug_cuspChartIso_of_not_two_dvd_discr he hn hr hdiscr hpoly X C_aug
        hA3 (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) ψ hinj hint hfrac)
        (AdicCompletion.of _ _ ((rmMinCompactAug X C_aug).presheaf.germ ⊤
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) trivial
          ((rmMinCompactAugBase X C_aug).appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ)))) =
      formalRingQ0Const _ _ _ ϖ) :
    Nonempty (AdicCompletion (maximalIdeal ((specialFiber O
        (rmMinCompactAugBase X C_aug)).left.presheaf.stalk x_k))
      ((specialFiber O (rmMinCompactAugBase X C_aug)).left.presheaf.stalk x_k) ≃+*
      FormalRingQ0
        (rmThetaTwoBaseDual P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (ResidueField O)) :=
  have := isGRing_of_isCompleteDVR O
  have : IsLocallyNoetherian (rmMinCompactAug X C_aug) := by
    have := (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
    exact LocallyOfFiniteType.isLocallyNoetherian
      (rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom)
  nonempty_ringEquiv_adicCompletion_specialFiber_stalk_of_ringEquiv_formalRingQ0
    ϖ hϖ (IsLocalRing.residue O) Ideal.Quotient.mk_surjective
    (by rw [IsLocalRing.ker_residue]; exact hϖ.maximalIdeal_eq)
    (rmMinCompactAugBase X C_aug) x_k
    (rmMinCompactAug_cuspChartIso_of_not_two_dvd_discr he hn hr hdiscr hpoly X C_aug hA3
      (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) ψ hinj hint hfrac)
    hϖ_hat

end AugMinCompactS5Bridge

end Lib.HilbertModularForms.Geometry.Engine
