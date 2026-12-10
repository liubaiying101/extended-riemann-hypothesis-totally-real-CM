module

public import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.PkgAugIdealPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.UnramCuspTate
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext

/-!
# Formal Completion Uniqueness and `O`-Section Separation

Proves:
1. `completion_eval_eq_of_augIdeal_le_prime`: on a normal local G-ring `R`, if `Φ₁ : R̂ →+* T₁` is
   injective and integral over `O`, and every prime `Q` of `T₁` lying over `ker ev₂` contains
   `FormalRingQ0Lat.augIdeal O`, then `ev₂ = (FormalRingQ0Lat.constCoeffHom O).comp Φ₁`.
2. `section_eq_of_augIdeal_le_prime` & `closedPoint_ne_of_section_ne`: any `O`-section `sec₂` on
   a normal locally Noetherian G-ring `O`-scheme `Y` meeting `D₁.section_` at `D₁.c` (`closedPoint O`)
   and satisfying the `augIdeal ≤ Q` prime containment condition must satisfy `sec₂ = D₁.section_`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Excellence Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section CompletionEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- On a normal local G-ring `R`, if `Φ₁ : R̂ →+* T₁` is injective and integral and every prime `Q`
of `T₁` lying over `ker ev₂` contains `augIdeal T₁`, then `ev₂ = constCoeffHom.comp Φ₁`. -/
theorem completion_eval_eq_of_augIdeal_le_prime
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O]
    {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R] [IsIntegrallyClosed R] [IsGRing R]
    (α₀ : O →+* AdicCompletion (maximalIdeal R) R)
    (Φ₁ : AdicCompletion (maximalIdeal R) R →+* FormalRingQ0Lat L M_hi hL U hU hUL O)
    (hinj : Function.Injective Φ₁) (hint : Φ₁.IsIntegral)
    (hΦ₁_base : ∀ o : O, Φ₁ (α₀ o) = FormalRingQ0Lat.constHom O o)
    (ev₂ : AdicCompletion (maximalIdeal R) R →+* O)
    (hev₂_base : ∀ o : O, ev₂ (α₀ o) = o)
    (haug : ∀ Q : Ideal (FormalRingQ0Lat L M_hi hL U hU hUL O), Q.IsPrime →
      Q.comap Φ₁ = RingHom.ker ev₂ → FormalRingQ0Lat.augIdeal O ≤ Q) :
    ev₂ = (FormalRingQ0Lat.constCoeffHom O).comp Φ₁ := by
  have ⟨_, _⟩ := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R)
  let P : Ideal (AdicCompletion (maximalIdeal R) R) := RingHom.ker ev₂
  have hP_prime : P.IsPrime := RingHom.ker_isPrime ev₂
  let _ : Algebra (AdicCompletion (maximalIdeal R) R) (FormalRingQ0Lat L M_hi hL U hU hUL O) :=
    Φ₁.toAlgebra
  have _ : Algebra.IsIntegral (AdicCompletion (maximalIdeal R) R)
      (FormalRingQ0Lat L M_hi hL U hU hUL O) := ⟨hint⟩
  have hbot : (⊥ : Ideal (FormalRingQ0Lat L M_hi hL U hU hUL O)).comap Φ₁ ≤ P := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot Φ₁).mp hinj]
    exact bot_le
  obtain ⟨Q, -, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P
      (⊥ : Ideal (FormalRingQ0Lat L M_hi hL U hU hUL O)) hbot
  have haug_Q : FormalRingQ0Lat.augIdeal (F := F) (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) O ≤ Q := haug Q hQ_prime hQ_over
  ext x
  let o : O := FormalRingQ0Lat.constCoeffHom O (Φ₁ x)
  have hmem_aug : Φ₁ (x - α₀ o) ∈ FormalRingQ0Lat.augIdeal (F := F) (L := L) (M_hi := M_hi)
      (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL) O := by
    change FormalRingQ0Lat.constCoeffHom O (Φ₁ (x - α₀ o)) = 0
    rw [map_sub, hΦ₁_base o, map_sub]
    have hc : FormalRingQ0Lat.constCoeffHom O
        (FormalRingQ0Lat.constHom O o : FormalRingQ0Lat L M_hi hL U hU hUL O) = o := by
      change (if PosSupport.zero M_hi = PosSupport.zero M_hi then o else 0) = o
      simp
    rw [hc, sub_self]
  have hmem_ker : x - α₀ o ∈ RingHom.ker ev₂ := by
    change x - α₀ o ∈ P
    rw [← hQ_over]
    exact haug_Q hmem_aug
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, hev₂_base o] at hmem_ker
  exact hmem_ker

end CompletionEval

section SectionStalkEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {O : Type}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}

omit [IsAdicComplete (maximalIdeal O) O] in
/-- Any `O`-section `sec₂` on `Y` whose closed point lands in `D₁.W` has all of `Set.range sec₂` in `D₁.W`. -/
theorem range_section_subset_open_of_closedPoint_mem (W : Y.Opens)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) ∈ W) :
    Set.range sec₂.base ⊆ (W : Set Y) := by
  rintro _ ⟨q, rfl⟩
  have hspec : q ⤳ closedPoint O := by
    let q' : PrimeSpectrum O := q
    let cp : PrimeSpectrum O := closedPoint O
    change q' ⤳ cp
    rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
    exact IsLocalRing.le_maximalIdeal (PrimeSpectrum.isPrime q').ne_top
  exact Specializes.mem_open (hspec.map sec₂.continuous) W.isOpen hpt

/-- Factorization ring hom `Γ(Y, D₁.W) →+* O` of an `O`-section `sec₂` meeting `D₁.c` at `closedPoint O`. -/
def sectionOpenEvalHom (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c) :
    Γ(Y, D₁.W) →+* O :=
  let sec₂W : Spec (.of O) ⟶ D₁.W.toScheme :=
    IsOpenImmersion.lift D₁.W.ι sec₂ (by
      rw [Scheme.Opens.range_ι]
      exact range_section_subset_open_of_closedPoint_mem D₁.W sec₂ (hpt ▸ D₁.hc_mem))
  (Spec.preimage (sec₂W ≫ D₁.hW.isoSpec.hom)).hom

theorem specMap_sectionOpenEvalHom (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c) :
    Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D₁ sec₂ hpt)) ≫ D₁.hW.fromSpec = sec₂ := by
  dsimp only [sectionOpenEvalHom]
  have hspec : Spec.map (Spec.preimage (IsOpenImmersion.lift D₁.W.ι sec₂ (by
      rw [Scheme.Opens.range_ι]
      exact range_section_subset_open_of_closedPoint_mem D₁.W sec₂ (hpt ▸ D₁.hc_mem)) ≫
      D₁.hW.isoSpec.hom)) =
      IsOpenImmersion.lift D₁.W.ι sec₂ _ ≫ D₁.hW.isoSpec.hom :=
    Spec.map_preimage _
  rw [show CommRingCat.ofHom (Spec.preimage _).hom = Spec.preimage _ from rfl, hspec,
    Category.assoc, D₁.hW.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]

theorem sectionOpenEvalHom_base (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hsec₂_over : sec₂ ≫ toBase = 𝟙 (Spec (.of O)))
    (hpt : sec₂ (closedPoint O) = D₁.c) (o : O) :
    sectionOpenEvalHom D₁ sec₂ hpt (openBaseRingHom toBase D₁.W o) = o := by
  have hmap : Spec.map (CommRingCat.ofHom ((sectionOpenEvalHom D₁ sec₂ hpt).comp
      (openBaseRingHom toBase D₁.W))) = Spec.map (CommRingCat.ofHom (RingHom.id O)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp,
      show CommRingCat.ofHom (RingHom.id O) = 𝟙 (CommRingCat.of O) from rfl, Spec.map_id,
      specMap_openBaseRingHom toBase D₁.hW, ← Category.assoc,
      specMap_sectionOpenEvalHom, hsec₂_over]
  have hcomp : (sectionOpenEvalHom D₁ sec₂ hpt).comp (openBaseRingHom toBase D₁.W) =
      RingHom.id O := CommRingCat.hom_ext_iff.mp (Spec.map_injective hmap)
  exact RingHom.congr_fun hcomp o

theorem comap_sectionOpenEvalHom (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c) :
    Ideal.comap (sectionOpenEvalHom D₁ sec₂ hpt) (maximalIdeal O) =
      (D₁.hW.primeIdealOf ⟨D₁.c, D₁.hc_mem⟩).asIdeal := by
  let cp : Spec (.of O) := closedPoint O
  have h1 : D₁.hW.fromSpec (Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D₁ sec₂ hpt)) cp) =
      D₁.hW.fromSpec (D₁.hW.primeIdealOf ⟨D₁.c, D₁.hc_mem⟩) := by
    rw [← Scheme.Hom.comp_apply, specMap_sectionOpenEvalHom, hpt,
      D₁.hW.fromSpec_primeIdealOf]
  have hinj : Function.Injective D₁.hW.fromSpec := D₁.hW.isOpenImmersion_fromSpec.base_open.injective
  exact congrArg PrimeSpectrum.asIdeal (hinj h1)

/-- Local stalk evaluation `Y.presheaf.stalk D₁.c →+* O` induced by `sec₂`. -/
def sectionStalkEvalHom (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c) :
    Y.presheaf.stalk D₁.c →+* O :=
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨D₁.c, D₁.hc_mem⟩
  let _ := D₁.hW.isLocalization_stalk ⟨D₁.c, D₁.hc_mem⟩
  IsLocalization.lift (S := Y.presheaf.stalk D₁.c) (g := sectionOpenEvalHom D₁ sec₂ hpt)
    fun s : (D₁.hW.primeIdealOf ⟨D₁.c, D₁.hc_mem⟩).asIdeal.primeCompl ↦ by
      by_contra hnu
      have hmem : sectionOpenEvalHom D₁ sec₂ hpt s.1 ∈ maximalIdeal O :=
        (mem_maximalIdeal _).mpr hnu
      rw [← Ideal.mem_comap, comap_sectionOpenEvalHom] at hmem
      exact s.2 hmem

theorem sectionStalkEvalHom_germ (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c) (a : Γ(Y, D₁.W)) :
    sectionStalkEvalHom D₁ sec₂ hpt (Y.presheaf.germ D₁.W D₁.c D₁.hc_mem a) =
      sectionOpenEvalHom D₁ sec₂ hpt a := by
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨D₁.c, D₁.hc_mem⟩
  let _ := D₁.hW.isLocalization_stalk ⟨D₁.c, D₁.hc_mem⟩
  have hg : algebraMap Γ(Y, D₁.W) ↥(Y.presheaf.stalk D₁.c) =
      (Y.presheaf.germ D₁.W D₁.c D₁.hc_mem).hom :=
    TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨D₁.c, D₁.hc_mem⟩
  change sectionStalkEvalHom D₁ sec₂ hpt ((Y.presheaf.germ D₁.W D₁.c D₁.hc_mem).hom a) = _
  rw [← hg]
  exact IsLocalization.lift_eq _ a

theorem isLocalHom_sectionStalkEvalHom (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c) :
    IsLocalHom (sectionStalkEvalHom D₁ sec₂ hpt) := ⟨fun r hr ↦ by
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨D₁.c, D₁.hc_mem⟩
  let _ := D₁.hW.isLocalization_stalk ⟨D₁.c, D₁.hc_mem⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (D₁.hW.primeIdealOf ⟨D₁.c, D₁.hc_mem⟩).asIdeal.primeCompl r
  have hsp := IsLocalization.mk'_spec (S := Y.presheaf.stalk D₁.c) a s
  have hsa : IsUnit (sectionOpenEvalHom D₁ sec₂ hpt a) := by
    have hmul : sectionStalkEvalHom D₁ sec₂ hpt (IsLocalization.mk' (Y.presheaf.stalk D₁.c) a s) *
        sectionOpenEvalHom D₁ sec₂ hpt s.1 = sectionOpenEvalHom D₁ sec₂ hpt a := by
      have hs_eq : sectionStalkEvalHom D₁ sec₂ hpt (algebraMap Γ(Y, D₁.W) _ s.1) =
          sectionOpenEvalHom D₁ sec₂ hpt s.1 := by
        rw [TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨D₁.c, D₁.hc_mem⟩,
          sectionStalkEvalHom_germ]
      have ha_eq : sectionStalkEvalHom D₁ sec₂ hpt (algebraMap Γ(Y, D₁.W) _ a) =
          sectionOpenEvalHom D₁ sec₂ hpt a := by
        rw [TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨D₁.c, D₁.hc_mem⟩,
          sectionStalkEvalHom_germ]
      rw [← hs_eq, ← ha_eq, ← map_mul (sectionStalkEvalHom D₁ sec₂ hpt), hsp]
    refine hmul ▸ hr.mul ?_
    by_contra hnu
    have hm : sectionOpenEvalHom D₁ sec₂ hpt s.1 ∈ maximalIdeal O := (mem_maximalIdeal _).mpr hnu
    rw [← Ideal.mem_comap, comap_sectionOpenEvalHom] at hm
    exact s.2 hm
  have ha_not : a ∉ (D₁.hW.primeIdealOf ⟨D₁.c, D₁.hc_mem⟩).asIdeal := fun hm ↦ by
    rw [← comap_sectionOpenEvalHom D₁ sec₂ hpt, Ideal.mem_comap] at hm
    exact (mem_maximalIdeal _).mp hm hsa
  have hu : IsUnit (IsLocalization.mk' (Y.presheaf.stalk D₁.c) a s *
      algebraMap Γ(Y, D₁.W) (Y.presheaf.stalk D₁.c) s.1) := by
    rw [hsp]
    exact IsLocalization.map_units (Y.presheaf.stalk D₁.c)
      (⟨a, ha_not⟩ : (D₁.hW.primeIdealOf ⟨D₁.c, D₁.hc_mem⟩).asIdeal.primeCompl)
  exact isUnit_of_mul_isUnit_left hu⟩

theorem sectionStalkEvalHom_map_maxIdeal (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c) :
    (maximalIdeal (Y.presheaf.stalk D₁.c)).map (sectionStalkEvalHom D₁ sec₂ hpt) ≤
      maximalIdeal O :=
  let _ := isLocalHom_sectionStalkEvalHom D₁ sec₂ hpt
  Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦
    (mem_maximalIdeal _).mp hx (isUnit_of_map_unit (sectionStalkEvalHom D₁ sec₂ hpt) x hu)

/-- Completed-stalk evaluation `AdicCompletion (maximalIdeal (stalk D₁.c)) (stalk D₁.c) →+* O`
induced by `sec₂`. -/
def sectionCompletedEvalHom (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D₁.c)) (Y.presheaf.stalk D₁.c) →+* O :=
  let eO : AdicCompletion (maximalIdeal O) O →+* O :=
    { toFun := (AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm
      map_one' := (AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm_apply_eq.mpr
        (map_one (algebraMap O (AdicCompletion (maximalIdeal O) O))).symm
      map_mul' := fun x y ↦ (AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm_apply_eq.mpr
        (by
          have hx : algebraMap O (AdicCompletion (maximalIdeal O) O)
              ((AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm x) = x :=
            AdicCompletion.of_ofLinearEquiv_symm (I := maximalIdeal O) x
          have hy : algebraMap O (AdicCompletion (maximalIdeal O) O)
              ((AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm y) = y :=
            AdicCompletion.of_ofLinearEquiv_symm (I := maximalIdeal O) y
          change _ = algebraMap O (AdicCompletion (maximalIdeal O) O)
            ((AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm x *
              (AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm y)
          rw [map_mul, hx, hy])
      map_zero' := map_zero _
      map_add' := map_add _ }
  eO.comp (adicCompletionLiftQuotHom (maximalIdeal (Y.presheaf.stalk D₁.c)) (maximalIdeal O)
    (sectionStalkEvalHom D₁ sec₂ hpt) (sectionStalkEvalHom_map_maxIdeal D₁ sec₂ hpt))

theorem sectionCompletedEvalHom_of (D₁ : FormalCuspChartData (F := F) O toBase)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = D₁.c)
    (r : Y.presheaf.stalk D₁.c) :
    sectionCompletedEvalHom D₁ sec₂ hpt
      (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D₁.c)) (Y.presheaf.stalk D₁.c) r) =
      sectionStalkEvalHom D₁ sec₂ hpt r := by
  dsimp only [sectionCompletedEvalHom, RingHom.comp_apply]
  have hval : adicCompletionLiftQuotHom (maximalIdeal (Y.presheaf.stalk D₁.c)) (maximalIdeal O)
      (sectionStalkEvalHom D₁ sec₂ hpt) (sectionStalkEvalHom_map_maxIdeal D₁ sec₂ hpt)
      (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D₁.c)) (Y.presheaf.stalk D₁.c) r) =
      AdicCompletion.of (maximalIdeal O) O (sectionStalkEvalHom D₁ sec₂ hpt r) :=
    AdicCompletion.ext fun k ↦ adicCompletionLiftQuotHom_val _ _ _ _ _ k r rfl
  rw [hval]
  exact AdicCompletion.ofLinearEquiv_symm_of (I := maximalIdeal O) (sectionStalkEvalHom D₁ sec₂ hpt r)

/-- Any `O`-section `sec₂` on a normal locally Noetherian G-ring `O`-scheme `Y` meeting `D₁.c` at
`closedPoint O` and satisfying `augIdeal ≤ Q` for every prime `Q` over `ker (sectionCompletedEvalHom ...)`
must equal `D₁.section_`. -/
theorem section_eq_of_augIdeal_le_prime
    (D₁ : FormalCuspChartData (F := F) O toBase)
    [IsDomain (Y.presheaf.stalk D₁.c)] [IsIntegrallyClosed (Y.presheaf.stalk D₁.c)]
    [IsGRing (Y.presheaf.stalk D₁.c)]
    (sec₂ : Spec (.of O) ⟶ Y) (hsec₂_over : sec₂ ≫ toBase = 𝟙 (Spec (.of O)))
    (hpt : sec₂ (closedPoint O) = D₁.c)
    (haug : ∀ Q : Ideal D₁.T, Q.IsPrime →
      Q.comap (formalRingQ0LatAdicLiftHom D₁.ψ) =
        RingHom.ker (sectionCompletedEvalHom D₁ sec₂ hpt) →
      FormalRingQ0Lat.augIdeal O ≤ Q) :
    sec₂ = D₁.section_ := by
  let gO : O →+* Y.presheaf.stalk D₁.c :=
    (Y.presheaf.germ D₁.W D₁.c D₁.hc_mem).hom.comp (openBaseRingHom toBase D₁.W)
  let α₀ : O →+* AdicCompletion (maximalIdeal (Y.presheaf.stalk D₁.c)) (Y.presheaf.stalk D₁.c) :=
    (algebraMap (Y.presheaf.stalk D₁.c) _).comp gO
  have hΦ₁_base : ∀ o : O, formalRingQ0LatAdicLiftHom D₁.ψ (α₀ o) = FormalRingQ0Lat.constHom O o :=
    fun o ↦ by
      change formalRingQ0LatAdicLiftHom D₁.ψ
        (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D₁.c)) (Y.presheaf.stalk D₁.c) (gO o)) = _
      rw [formalRingQ0LatAdicLiftHom_of]
      dsimp only [gO, RingHom.comp_apply]
      rw [D₁.hψ_germ, D₁.hφ_base]
  have hev₂_base : ∀ o : O, sectionCompletedEvalHom D₁ sec₂ hpt (α₀ o) = o := fun o ↦ by
    change sectionCompletedEvalHom D₁ sec₂ hpt
      (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D₁.c)) (Y.presheaf.stalk D₁.c) (gO o)) = o
    rw [sectionCompletedEvalHom_of]
    dsimp only [gO, RingHom.comp_apply]
    rw [sectionStalkEvalHom_germ, sectionOpenEvalHom_base D₁ sec₂ hsec₂_over hpt o]
  have heq := completion_eval_eq_of_augIdeal_le_prime α₀ (formalRingQ0LatAdicLiftHom D₁.ψ)
    D₁.hinj D₁.hint hΦ₁_base (sectionCompletedEvalHom D₁ sec₂ hpt) hev₂_base haug
  have hev_open : sectionOpenEvalHom D₁ sec₂ hpt = D₁.evalHom := by
    ext a
    rw [← sectionStalkEvalHom_germ D₁ sec₂ hpt a, ← sectionCompletedEvalHom_of D₁ sec₂ hpt, heq]
    change FormalRingQ0Lat.constCoeffHom O (formalRingQ0LatAdicLiftHom D₁.ψ
      (AdicCompletion.of _ _ (Y.presheaf.germ D₁.W D₁.c D₁.hc_mem a))) = _
    rw [formalRingQ0LatAdicLiftHom_of, D₁.hψ_germ]; rfl
  rw [← specMap_sectionOpenEvalHom D₁ sec₂ hpt, hev_open]
  rfl

/-- Contrapositive: distinct `O`-sections (`sec₂ ≠ D₁.section_`) satisfying `augIdeal ≤ Q` at `D₁.c`
have distinct closed points (`sec₂ (closedPoint O) ≠ D₁.c`). -/
theorem closedPoint_ne_of_section_ne
    (D₁ : FormalCuspChartData (F := F) O toBase)
    [IsDomain (Y.presheaf.stalk D₁.c)] [IsIntegrallyClosed (Y.presheaf.stalk D₁.c)]
    [IsGRing (Y.presheaf.stalk D₁.c)]
    (sec₂ : Spec (.of O) ⟶ Y) (hsec₂_over : sec₂ ≫ toBase = 𝟙 (Spec (.of O)))
    (hne : sec₂ ≠ D₁.section_)
    (haug : ∀ (hpt : sec₂ (closedPoint O) = D₁.c) (Q : Ideal D₁.T), Q.IsPrime →
      Q.comap (formalRingQ0LatAdicLiftHom D₁.ψ) =
        RingHom.ker (sectionCompletedEvalHom D₁ sec₂ hpt) →
      FormalRingQ0Lat.augIdeal O ≤ Q) :
    sec₂ (closedPoint O) ≠ D₁.c :=
  fun hpt ↦ hne (section_eq_of_augIdeal_le_prime D₁ sec₂ hsec₂_over hpt (haug hpt))

end SectionStalkEval

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
