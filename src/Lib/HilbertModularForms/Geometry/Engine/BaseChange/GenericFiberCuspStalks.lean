module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspStalks
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Mathlib.RingTheory.AdicCompletion.Noetherian
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SerreNormalityGlue
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyPadic
import Lib.HilbertModularForms.Geometry.Engine.GRingSurjective
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Generic-Fiber Completed Cusp Stalks over `K_unr := FractionRing S.OUnr`

Exports the generic-fiber counterpart of `CuspStalks`:
1. `cuspChartIsoLat_of_isGRing_of_field`: completed cusp-chart isomorphism
   `AdicCompletion (maximalIdeal R) R ≃+* FormalRingQ0Lat ... K` for any normal local G-ring `R`
   and field `K`.
2. `isNormalScheme_genericFiber_baseChange` and `isGRing_stalk_genericFiber_baseChange`:
   `Y_{K_unr} := Y_{O_unr} ×_{Spec O_unr} Spec K_unr` is a normal scheme with G-ring stalks.
3. `GenericCuspChartData` and `genericFiberCuspStalkEquivFormalRingQ0Lat`:
   `Ô_{Y_{K_unr}, c} ≃+* FormalRingQ0Lat ... (FractionRing S.OUnr)` at every cusp
   `c : Y_{K_unr}` equipped with `(ψ, hinj, hint, hfrac)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli New New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

section FieldCuspIso

private lemma maximalIdeal_eq_bot_of_field (K : Type*) [Field K] :
    maximalIdeal K = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ by_contra fun hx0 ↦
    IsLocalRing.notMem_maximalIdeal.mpr (Ne.isUnit hx0) hx

lemma isAdicComplete_maximalIdeal_of_field (K : Type*) [Field K] :
    IsAdicComplete (maximalIdeal K) K where
  haus' x hx := by
    have h1 : x ∈ (maximalIdeal K ^ 1 • (⊤ : Submodule K K)) :=
      (SModEq.zero.mp (hx 1))
    rw [pow_one, smul_eq_mul, Ideal.mul_top, maximalIdeal_eq_bot_of_field] at h1
    exact Ideal.mem_bot.mp h1
  prec' {u} hu := by
    refine ⟨u 1, fun n ↦ ?_⟩
    cases n with
    | zero =>
      rw [SModEq.sub_mem, pow_zero, Ideal.one_eq_top, smul_eq_mul, Ideal.mul_top]
      exact Submodule.mem_top
    | succ m =>
      have h1 : u 1 - u (m + 1) ∈ (maximalIdeal K ^ 1 • (⊤ : Submodule K K)) :=
        SModEq.sub_mem.mp (hu (Nat.le_add_left 1 m))
      rw [pow_one, smul_eq_mul, Ideal.mul_top, maximalIdeal_eq_bot_of_field,
        Ideal.mem_bot, sub_eq_zero] at h1
      rw [← h1]
      exact SModEq.refl _

/-- Field variant of `formalRingQ0LatAdicLiftHom` (automatically supplies adic completeness of
`maximalIdeal K = ⊥`). -/
def formalRingQ0LatAdicLiftHomOfField
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R K : Type} [CommRing R] [IsLocalRing R] [Field K]
    (ψ : R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL K) [IsLocalHom ψ] :
    AdicCompletion (maximalIdeal R) R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL K :=
  letI := isAdicComplete_maximalIdeal_of_field K
  formalRingQ0LatAdicLiftHom ψ

/-- Field variant of `FormalRingQ0LatIso.cuspChartIsoLat_of_isGRing`:
`AdicCompletion (maximalIdeal R) R ≃+* FormalRingQ0Lat ... K` for any normal local G-ring `R`
and any field `K`. -/
def cuspChartIsoLat_of_isGRing_of_field
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R K : Type} [CommRing R] [IsLocalRing R] [IsDomain R] [IsIntegrallyClosed R] [IsGRing R]
    [Field K]
    (ψ : R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL K) [IsLocalHom ψ]
    (hinj : Function.Injective (formalRingQ0LatAdicLiftHomOfField ψ))
    (hint : (formalRingQ0LatAdicLiftHomOfField ψ).IsIntegral)
    (hfrac : ∀ s : FormalRingQ0Lat L M_hi hL_hi U hU hUL K,
      ∃ a b : AdicCompletion (maximalIdeal R) R,
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHomOfField ψ b * s = formalRingQ0LatAdicLiftHomOfField ψ a) :
    AdicCompletion (maximalIdeal R) R ≃+* FormalRingQ0Lat L M_hi hL_hi U hU hUL K :=
  let _ := isAdicComplete_maximalIdeal_of_field K
  let _ := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R).1
  let _ := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R).2
  let _ := isDomain_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
    (U := U) (hU := hU) (hUL := hUL) (R := K)
  ringEquiv_of_injective_isIntegral_normal_domain_of_frac_surj
    (formalRingQ0LatAdicLiftHomOfField ψ) hinj hint hfrac

end FieldCuspIso

section GenericFiberCuspStalks

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}

/-- Generic fiber `Y_{K_unr} := Y_{O_unr} ×_{Spec O_unr} Spec (FractionRing S.OUnr)`. -/
abbrev GenericFiberBaseChange
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) : Scheme.{0} :=
  pullback pkg.toBase_unr (Spec.map (CommRingCat.ofHom (algebraMap S.OUnr (FractionRing S.OUnr))))

theorem isNormalScheme_genericFiber_baseChange
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    IsNormalScheme (GenericFiberBaseChange pkg) := by
  have : IsProper pkg.toBase_unr := pkg.h_proper
  have : LocallyOfFiniteType pkg.toBase_unr := inferInstance
  have : IsNormalScheme pkg.Y_unr := pkg.h_normal
  exact isNormalScheme_pullback_localization S.OUnr⁰ pkg.toBase_unr

theorem isGRing_stalk_genericFiber_baseChange
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (x : GenericFiberBaseChange pkg) :
    IsGRing ((GenericFiberBaseChange pkg).presheaf.stalk x) := by
  let _ : Algebra ℤ_[p] S.OUnr := S.algebraPadicInt
  have : Module.Finite ℤ_[p] S.OUnr := S.moduleFinite_padicInt
  have : IsProper pkg.toBase_unr := pkg.h_proper
  have : LocallyOfFiniteType pkg.toBase_unr := inferInstance
  let toK := pullback.snd pkg.toBase_unr
    (Spec.map (CommRingCat.ofHom (algebraMap S.OUnr (FractionRing S.OUnr))))
  have : LocallyOfFiniteType toK := inferInstance
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : (GenericFiberBaseChange pkg).Opens))
      (TopologicalSpace.Opens.mem_top x)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of (FractionRing S.OUnr) ⟶ Γ(GenericFiberBaseChange pkg, U),
      Spec.map ψ = hU.fromSpec ≫ toK := Spec.map_surjective _
  have h_lft : LocallyOfFiniteType (Spec.map ψ) := by rw [hψ]; infer_instance
  have hψ_ft : ψ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := ψ)).mp h_lft
  have hpolyK : ∀ k : ℕ, IsGRing (MvPolynomial (Fin k) (FractionRing S.OUnr)) := fun k ↦ by
    let _ := MvPolynomial.algebraMvPolynomial (σ := Fin k) (R := S.OUnr) (S := FractionRing S.OUnr)
    let M' : Submonoid (MvPolynomial (Fin k) S.OUnr) := S.OUnr⁰.map MvPolynomial.C
    have : IsGRing (MvPolynomial (Fin k) S.OUnr) :=
      isGRing_mvPolynomial_of_finite_padicInt p S.OUnr k
    have : IsLocalization M' (MvPolynomial (Fin k) (FractionRing S.OUnr)) :=
      MvPolynomial.isLocalization S.OUnr⁰ (FractionRing S.OUnr)
    exact IsGRing.of_isLocalization M'
  have : IsGRing Γ(GenericFiberBaseChange pkg, U) := by
    let _ : Algebra (FractionRing S.OUnr) Γ(GenericFiberBaseChange pkg, U) := ψ.hom.toAlgebra
    have : Algebra.FiniteType (FractionRing S.OUnr) Γ(GenericFiberBaseChange pkg, U) :=
      RingHom.finiteType_algebraMap.mp hψ_ft
    exact isGRing_of_finiteType_of_mvPolynomial hpolyK
  let _ := (GenericFiberBaseChange pkg).presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  exact IsGRing.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl

/-- Field-level cusp-chart data into `FormalRingQ0Lat ... K` at `c : Y_K`. -/
structure FieldCuspChartData {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (K : Type) [Field K] (Y_K : Scheme.{0}) (c : Y_K) : Type 1 where
  L : Submodule ℤ F
  M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  U_sub : Subgroup (𝓞 F)ˣ
  hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L
  ψ : Y_K.presheaf.stalk c →+* FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL K
  [instLocal : IsLocalHom ψ]
  hinj : Function.Injective (formalRingQ0LatAdicLiftHomOfField ψ)
  hint : (formalRingQ0LatAdicLiftHomOfField ψ).IsIntegral
  hfrac : ∀ s : FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL K,
    ∃ a b : AdicCompletion (maximalIdeal (Y_K.presheaf.stalk c)) (Y_K.presheaf.stalk c),
      b ≠ 0 ∧ formalRingQ0LatAdicLiftHomOfField ψ b * s = formalRingQ0LatAdicLiftHomOfField ψ a

attribute [instance] FieldCuspChartData.instLocal

/-- Generic-fiber cusp-chart data into `FormalRingQ0Lat ... (FractionRing S.OUnr)` at
`c : GenericFiberBaseChange pkg`. -/
abbrev GenericCuspChartData (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (c : GenericFiberBaseChange pkg) : Type 1 :=
  FieldCuspChartData (F := F) (FractionRing S.OUnr) (GenericFiberBaseChange pkg) c

/-- Generic-fiber completed cusp-stalk isomorphism
`Ô_{Y_{K_unr}, c} ≃+* FormalRingQ0Lat ... (FractionRing S.OUnr)` (needed by `S7`). -/
def genericFiberCuspStalkEquivFormalRingQ0Lat
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (c : GenericFiberBaseChange pkg) (hc : GenericCuspChartData pkg c) :
    AdicCompletion (maximalIdeal ((GenericFiberBaseChange pkg).presheaf.stalk c))
        ((GenericFiberBaseChange pkg).presheaf.stalk c) ≃+*
      FormalRingQ0Lat hc.L hc.M_hi hc.hL_hi hc.U_sub hc.hU hc.hUL (FractionRing S.OUnr) :=
  have hnorm := isNormalScheme_genericFiber_baseChange pkg
  have : IsDomain ((GenericFiberBaseChange pkg).presheaf.stalk c) :=
    (isNormalScheme_iff_forall_stalk.mp hnorm c).1
  have : IsIntegrallyClosed ((GenericFiberBaseChange pkg).presheaf.stalk c) :=
    (isNormalScheme_iff_forall_stalk.mp hnorm c).2
  have : IsGRing ((GenericFiberBaseChange pkg).presheaf.stalk c) :=
    isGRing_stalk_genericFiber_baseChange pkg c
  cuspChartIsoLat_of_isGRing_of_field hc.ψ hc.hinj hc.hint hc.hfrac

end GenericFiberCuspStalks

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
