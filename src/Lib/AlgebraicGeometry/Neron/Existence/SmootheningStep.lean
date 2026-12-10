module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronDefect
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import Lib.AlgebraicGeometry.Neron.Existence.GlobalDilatation
import Lib.AlgebraicGeometry.Neron.Existence.SmootheningStepAffine
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Global Smoothening Step via Dilatations (BLR §3.3)

Globalizes the affine Fitting-ideal defect drop (`SmootheningStepAffine.lean`) to flat schemes of
finite type over a discrete valuation ring `R` (with arbitrary, possibly imperfect residue field `k`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-- A `k`-algebra whose `k`-valued points have trivial common kernel is geometrically reduced over
`k` (without assuming `k` is perfect). -/
theorem isReduced_tensorProduct_of_dense_algHom {k B L : Type u} [Field k] [CommRing B]
    [Algebra k B] [Field L] [Algebra k L]
    (hdense : ∀ b : B, (∀ ψ : B →ₐ[k] k, ψ b = 0) → b = 0) :
    IsReduced (B ⊗[k] L) := by
  classical
  refine ⟨fun x hx ↦ ?_⟩
  let b := Module.Basis.ofVectorSpace k L; let bB := b.baseChange B
  suffices ∀ i, bB.repr x i = 0 from bB.repr.injective (Finsupp.ext this)
  refine fun i ↦ hdense _ fun ψ ↦ ?_
  let Φ : B ⊗[k] L →ₐ[k] L := Algebra.TensorProduct.lift ((Algebra.ofId k L).comp ψ) (AlgHom.id k L) (fun _ _ ↦ Commute.all _ _)
  have hrepr : x = ∑ j ∈ (bB.repr x).support, bB.repr x j ⊗ₜ[k] b j := by
    conv_lhs => rw [← bB.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [bB, Algebra.smul_def]
  have hsum : ∑ j ∈ (bB.repr x).support, ψ (bB.repr x j) • b j = 0 := by
    have h1 := congrArg Φ hrepr; rw [IsNilpotent.eq_zero (hx.map Φ), map_sum] at h1; exact (Finset.sum_congr rfl fun j _ ↦ by simp [Φ, Algebra.smul_def]).trans h1.symm
  by_cases hi : i ∈ (bB.repr x).support
  · exact linearIndependent_iff'.mp b.linearIndependent _ _ hsum i hi
  · simp [Finsupp.notMem_support_iff.mp hi]

private lemma specialFiberι_ker_le_vanishingIdeal {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (Y : Closeds X) (hYs : ∀ x ∈ Y, f x = closedPoint R) :
    (TauCeti.specialFiberι R f).ker ≤ Scheme.IdealSheafData.vanishingIdeal Y := by
  rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]; intro y hy; have := TauCeti.isClosedImmersion_specialFiberι R f; change y ∈ ((TauCeti.specialFiberι R f).ker.support : Set X)
  rw [Scheme.Hom.support_ker, (TauCeti.specialFiberι R f).isClosedEmbedding.isClosed_range.closure_eq, TauCeti.range_specialFiberι R f]; exact hYs y hy

private lemma finiteType_sections_appLE {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] (U : X.affineOpens) :
    @Algebra.FiniteType R Γ(X, U) _ _ (((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra) := by
  have hft : (((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom).FiniteType := by
    let alg₀ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (Opposite.op U.1)).hom.toAlgebra; rw [← Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact (@RingHom.finiteType_algebraMap R Γ(X, U) _ _ alg₀).mp (TauCeti.AlgebraicGeometry.finiteType_sections_of_locallyOfFiniteType R X U)
  exact (@RingHom.finiteType_algebraMap R Γ(X, U) _ _ (((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra)).mpr hft

private lemma appLE_hom_section_alg {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (U : X.affineOpens) (a : Spec (.of R) ⟶ X)
    (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) (haU : a (closedPoint R) ∈ U.1) :
    letI : Algebra R Γ(X, U) := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
    ∃ ψ : Γ(X, U) →ₐ[R] R, (∀ f : Γ(X, U), ψ f = (Scheme.ΓSpecIso (.of R)).hom (a.appLE U.1 ⊤ (fun z _ ↦ ((specializes_closedPoint z).map a.continuous).mem_open U.1.isOpen haU) f)) ∧
      (U.property.primeIdealOf ⟨a (closedPoint R), haU⟩).asIdeal = RingHom.ker ((residue R).comp ψ.toRingHom) := by
  have hU : IsAffineOpen U.1 := U.property; let : Algebra R Γ(X, U) := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
  have hmem : (⊤ : (Spec (.of R)).Opens) ≤ a ⁻¹ᵁ U.1 := fun z _ ↦ ((specializes_closedPoint z).map a.continuous).mem_open U.1.isOpen haU
  let φ : Γ(X, U) ⟶ CommRingCat.of R := a.appLE U.1 ⊤ hmem ≫ (Scheme.ΓSpecIso (.of R)).hom
  have hcomp : ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top) ≫ φ = 𝟙 (CommRingCat.of R) := by
    have happ : (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top ≫ a.appLE U.1 ⊤ hmem = (a ≫ (X ↘ Spec (.of R))).appLE ⊤ ⊤ (by simp) := Scheme.Hom.appLE_comp_appLE a _ ⊤ U.1 ⊤ le_top hmem
    rw [Category.assoc]; erw [← Category.assoc ((X ↘ Spec (.of R)).appLE ⊤ U.1 le_top), happ]; rw [ha]; simp [Scheme.Hom.appLE]
  let ψ : Γ(X, U) →ₐ[R] R := ⟨φ.hom, fun r ↦ ConcreteCategory.congr_hom hcomp r⟩; refine ⟨ψ, fun _ ↦ rfl, ?_⟩
  have ha_fac : Spec.map φ ≫ hU.fromSpec = a := by rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec a hU (isAffineOpen_top _) hmem, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hp : hU.primeIdealOf ⟨a (closedPoint R), haU⟩ = Spec.map φ (closedPoint R) := hU.fromSpec.isOpenEmbedding.injective (by rw [hU.fromSpec_primeIdealOf]; exact ((Scheme.Hom.comp_apply _ _ _).trans (congrArg (· (closedPoint R)) ha_fac)).symm)
  rw [hp]; ext f; exact (residue_eq_zero_iff (ψ f)).symm

private lemma vanishingIdeal_le_primeIdealOf {X : Scheme.{u}} (Y : Closeds X) (U : X.affineOpens) {x : X} (hxU : x ∈ U.1) (hxY : x ∈ Y) :
    (Scheme.IdealSheafData.vanishingIdeal Y).ideal U ≤ (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal := fun _ hy ↦ by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hy; exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hy _ (by erw [Set.mem_preimage, IsAffineOpen.fromSpec_primeIdealOf]; exact hxY)

private lemma mem_vanishingIdeal_of_dvd_appLE {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (Y : Closeds X)
    (E : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }) (hEY : (Y : Set X) = closure ((fun a : E ↦ a.val.val (closedPoint R)) '' Set.univ)) {π : R} (hπ : Irreducible π) (U : X.affineOpens) (f : Γ(X, U))
    (hf : ∀ a ∈ E, ∀ haU : a.val (closedPoint R) ∈ U.1, π ∣ (Scheme.ΓSpecIso (.of R)).hom (a.val.appLE U.1 ⊤ (fun z _ ↦ ((specializes_closedPoint z).map a.val.continuous).mem_open U.1.isOpen haU) f)) :
    f ∈ (Scheme.IdealSheafData.vanishingIdeal Y).ideal U := by
  have hU : IsAffineOpen U.1 := U.property; rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]; let : Algebra R Γ(X, U) := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
  have hsub : hU.fromSpec ⁻¹' (Y : Set X) ⊆ PrimeSpectrum.zeroLocus ({f} : Set Γ(X, U)) := by
    rw [hEY, hU.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage hU.fromSpec.continuous]; refine (PrimeSpectrum.isClosed_zeroLocus _).closure_subset_iff.mpr ?_; rintro p ⟨a, -, hp⟩
    have haU : a.val.val (closedPoint R) ∈ U.1 := hU.range_fromSpec.subset ⟨p, hp.symm⟩; obtain ⟨ψ, hψ, hker⟩ := appLE_hom_section_alg U a.val.val a.val.property haU
    have hp_eq : p = hU.primeIdealOf ⟨a.val.val (closedPoint R), haU⟩ := hU.fromSpec.isOpenEmbedding.injective (by rw [hU.fromSpec_primeIdealOf]; exact hp.symm)
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe, hp_eq, hker, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton, hψ]; exact hf a.val a.property haU
  exact fun p hp ↦ (PrimeSpectrum.mem_zeroLocus _ _).mp (hsub hp) rfl

private def quotientAwayEquiv {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A'] (I : Ideal A) (g : A) [IsLocalization.Away g A'] :
    (A' ⧸ I.map (algebraMap A A')) ≃ₐ[A] Localization.Away (Ideal.Quotient.mk I g) := by
  let B := A ⧸ I; let B' := Localization.Away (Ideal.Quotient.mk I g)
  let f₁₀ := IsLocalization.Away.lift (S := A') g (show IsUnit (algebraMap A B' g) from IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I g))
  let f₁ : A' →ₐ[A] B' := ⟨f₁₀, fun r ↦ IsLocalization.Away.lift_eq (S := A') _ _ _⟩
  have hf₁ : I.map (algebraMap A A') ≤ RingHom.ker f₁.toRingHom := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
    change f₁₀ (algebraMap A A' x) = 0; rw [IsLocalization.Away.lift_eq]; change algebraMap B B' (Ideal.Quotient.mk I x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let toF : (A' ⧸ I.map (algebraMap A A')) →ₐ[A] B' := Ideal.Quotient.liftₐ _ f₁ hf₁
  let gB : B →ₐ[A] (A' ⧸ I.map (algebraMap A A')) := Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ A _).comp (Algebra.ofId A A')) fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let : Algebra B (A' ⧸ I.map (algebraMap A A')) := gB.toRingHom.toAlgebra; have : IsScalarTower A B (A' ⧸ I.map (algebraMap A A')) := IsScalarTower.of_algebraMap_eq fun r ↦ (gB.commutes r).symm
  let invF₀ := IsLocalization.Away.lift (S := B') (Ideal.Quotient.mk I g) (show IsUnit (gB (Ideal.Quotient.mk I g)) from IsUnit.map (Ideal.Quotient.mk (I.map (algebraMap A A'))).toMonoidHom (IsLocalization.Away.algebraMap_isUnit (S := A') g))
  let invF : B' →ₐ[A] (A' ⧸ I.map (algebraMap A A')) := ⟨invF₀, fun _ ↦ (IsLocalization.Away.lift_eq (S := B') _ _ _).trans rfl⟩
  refine AlgEquiv.ofAlgHom toF invF
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk I g)) <| Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by
      change toF (invF₀ (algebraMap B B' (Ideal.Quotient.mk I x))) = algebraMap B B' (Ideal.Quotient.mk I x); rw [IsLocalization.Away.lift_eq (S := B')]
      change f₁₀ (algebraMap A A' x) = algebraMap A B' x; exact IsLocalization.Away.lift_eq (S := A') _ _ _)
    (AlgHom.toRingHom_injective <| Ideal.Quotient.ringHom_ext <| IsLocalization.ringHom_ext (Submonoid.powers g) <| RingHom.ext fun x ↦ by
      change invF₀ (f₁₀ (algebraMap A A' x)) = Ideal.Quotient.mk _ (algebraMap A A' x); rw [IsLocalization.Away.lift_eq (S := A')]
      change invF₀ (algebraMap B B' (Ideal.Quotient.mk I x)) = gB (Ideal.Quotient.mk I x); exact IsLocalization.Away.lift_eq (S := B') _ _ _)

private lemma fittingIdeal_kaehler_subst {R A : Type u} [CommRing R] [CommRing A] (φ₁ φ₂ : R →+* A) (hφ : φ₁ = φ₂) (ψ : A →+* R) (hFT₁ : @Algebra.FiniteType R A _ _ φ₁.toAlgebra) (hFT₂ : @Algebra.FiniteType R A _ _ φ₂.toAlgebra) (d : ℕ) :
    (letI := φ₁.toAlgebra; letI := ψ.toAlgebra; haveI : Algebra.FiniteType R A := hFT₁; TauCeti.fittingIdeal R (R ⊗[A] Ω[A⁄R]) d) =
    (letI := φ₂.toAlgebra; letI := ψ.toAlgebra; haveI : Algebra.FiniteType R A := hFT₂; TauCeti.fittingIdeal R (R ⊗[A] Ω[A⁄R]) d) := by subst hφ; rfl

private lemma neronDefectIdeal_eq_fittingIdeal_kaehler {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))]
    (d : ℕ) (U : X.affineOpens) (a : Spec (.of R) ⟶ X) (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) (haU : a (closedPoint R) ∈ U.1)
    (ψa : @AlgHom R Γ(X, U) R _ _ _ (((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra) _)
    (hψa : ∀ f : Γ(X, U), ψa f = (Scheme.ΓSpecIso (.of R)).hom (a.appLE U.1 ⊤ (fun z _ ↦ ((specializes_closedPoint z).map a.continuous).mem_open U.1.isOpen haU) f)) :
    letI : Algebra R Γ(X, U) := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra; letI : Algebra Γ(X, U) R := ψa.toRingHom.toAlgebra
    haveI : Algebra.FiniteType R Γ(X, U) := finiteType_sections_appLE U; haveI : Module.Finite Γ(X, U) Ω[Γ(X, U)⁄R] := inferInstance; haveI : Module.Finite R (R ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R]) := inferInstance
    neronDefectIdeal R X d a = TauCeti.fittingIdeal R (R ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R]) d := by
  let : Algebra R Γ(X, U) := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra; have h1 := neronDefectIdeal_eq_fittingIdeal_baseChange d a ha haU
  have hR_eq : ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom = ((X.baseRingToStructurePresheaf R).app (Opposite.op U.1)).hom := congrArg CommRingCat.Hom.hom (Scheme.baseRingToStructurePresheaf_app_eq_appLE R X U.1).symm
  have hsub := fittingIdeal_kaehler_subst _ _ hR_eq ψa.toRingHom (finiteType_sections_appLE U) (TauCeti.AlgebraicGeometry.finiteType_sections_of_locallyOfFiniteType R X U) d
  have hmap_eq : ((a.appLE U.1 ⊤ (fun z _ ↦ ((specializes_closedPoint z).map a.continuous).mem_open U.1.isOpen haU) ≫ (Scheme.ΓSpecIso (.of R)).hom).hom) = ψa.toRingHom := RingHom.ext fun f ↦ (hψa f).symm
  dsimp only at hsub; rw [hmap_eq] at h1; erw [← hsub] at h1; exact h1

private lemma finrank_baseChange_eq_of_alg {R A B k : Type u} [CommRing R] [CommRing A] [CommRing B] [Field k] [Algebra A R] [Algebra R k] [Algebra A k] [IsScalarTower A R k] [Algebra A B] [Algebra B k] [IsScalarTower A B k]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Free B (B ⊗[A] M)] : Module.finrank k (k ⊗[R] (R ⊗[A] M)) = Module.finrank B (B ⊗[A] M) := by
  have : Nontrivial B := RingHom.domain_nontrivial (algebraMap B k); rw [((TensorProduct.AlgebraTensorModule.cancelBaseChange A R k k M).trans (TensorProduct.AlgebraTensorModule.cancelBaseChange A B k k M).symm).finrank_eq, Module.finrank_baseChange]

private lemma lt_finrank_of_neronDefect_pos {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))]
    (d : ℕ) (Y : Closeds X) (U : X.affineOpens) (a : Spec (.of R) ⟶ X) (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) (haU : a (closedPoint R) ∈ U.1) (haY : a (closedPoint R) ∈ Y) (hpos : 0 < neronDefect R X d a) :
    letI A := Γ(X, U); letI I := (Scheme.IdealSheafData.vanishingIdeal Y).ideal U; haveI : Algebra R A := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
    Module.Free (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) → d < Module.finrank (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) := by
  intro hfree_B; let A := Γ(X, U); let I := (Scheme.IdealSheafData.vanishingIdeal Y).ideal U; let B := A ⧸ I; let : Algebra R A := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
  have hdef_le : neronDefectIdeal R X d a ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal ((neronDefect_eq_zero_iff d a).not.mp (ne_of_gt hpos))
  obtain ⟨ψa, hψa, hker⟩ := appLE_hom_section_alg U a ha haU; let : Algebra A R := ψa.toRingHom.toAlgebra; have : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r ↦ (ψa.commutes r).symm; have : Algebra.FiniteType R A := finiteType_sections_appLE U
  have hfit_bot : (TauCeti.fittingIdeal R (R ⊗[A] Ω[A⁄R]) d).map (algebraMap R (ResidueField R)) = ⊥ := eq_bot_iff.mpr <| Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (residue_eq_zero_iff x).mpr (hdef_le ((neronDefectIdeal_eq_fittingIdeal_kaehler d U a ha haU ψa hψa) ▸ hx))
  rw [TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank (ResidueField R) d] at hfit_bot; let ψk₀ : A →+* ResidueField R := (residue R).comp ψa.toRingHom
  let ψB0 : B →+* ResidueField R := Ideal.Quotient.lift I ψk₀ fun x hx ↦ by change ψk₀ x = 0; rw [← RingHom.mem_ker, ← hker]; exact vanishingIdeal_le_primeIdealOf Y U haU haY hx
  let algAR : Algebra A R := ψa.toRingHom.toAlgebra; let algAk : Algebra A (ResidueField R) := ψk₀.toAlgebra; let algBk : Algebra B (ResidueField R) := ψB0.toAlgebra
  have hstARk : @IsScalarTower A R (ResidueField R) algAR.toSMul inferInstance algAk.toSMul := @IsScalarTower.of_algebraMap_eq A R (ResidueField R) _ _ _ algAR inferInstance algAk fun _ ↦ rfl
  have hstABk : @IsScalarTower A B (ResidueField R) inferInstance algBk.toSMul algAk.toSMul := @IsScalarTower.of_algebraMap_eq A B (ResidueField R) _ _ _ inferInstance algBk algAk fun _ ↦ rfl
  rwa [← @finrank_baseChange_eq_of_alg R A B (ResidueField R) _ _ _ _ algAR inferInstance algAk hstARk inferInstance algBk hstABk Ω[A⁄R] inferInstance inferInstance hfree_B]

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- On a flat locally of finite type `R`-scheme `X`, if a nonempty closed subset `Y ⊆ X_s` is the
closure of the special-fibre images of a family `E` of `R`-sections with positive `d`-defect,
then there is an affine open `U ⊆ X` meeting `Y` on which `Y ∩ U` is smooth over `ResidueField R`,
`Ω_{X/R}|_{Y ∩ U}` is free of rank `> d`, and sections in `E` landing in `U` cut out `Y ∩ U`. -/
theorem exists_affine_smooth_and_free_kaehler_of_dense_sections
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))]
    (d : ℕ) (Y : Closeds X) (hYne : (Y : Set X).Nonempty) (hYs : ∀ x ∈ Y, (X ↘ Spec (.of R)) x = closedPoint R)
    (E : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }) (hEY : (Y : Set X) = closure ((fun a : E ↦ a.val.val (closedPoint R)) '' Set.univ)) (hEpos : ∀ a ∈ E, 0 < neronDefect R X d a.val) :
    ∃ U : X.affineOpens, ((U : Set X) ∩ Y).Nonempty ∧
      letI A := Γ(X, U); letI I := (Scheme.IdealSheafData.vanishingIdeal Y).ideal U; haveI : Algebra R A := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
      ∃ (_ : Algebra (ResidueField R) (A ⧸ I)) (_ : IsScalarTower R (ResidueField R) (A ⧸ I)),
        Algebra.Smooth (ResidueField R) (A ⧸ I) ∧ Module.Free (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) ∧ d < Module.finrank (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) ∧
        ∀ π : R, Irreducible π → ∀ f : A, (∀ a ∈ E, ∀ haU : a.val (closedPoint R) ∈ U.1, π ∣ (Scheme.ΓSpecIso (.of R)).hom (a.val.appLE U.1 ⊤ (fun z _ ↦ ((specializes_closedPoint z).map a.val.continuous).mem_open U.1.isOpen haU) f)) → f ∈ I := by
  classical
  obtain ⟨y₀, hy₀⟩ := hYne; obtain ⟨U₀_op, hU₀, hy₀U₀, -⟩ := exists_isAffineOpen_mem_and_subset (x := y₀) (U := ⊤) trivial
  let U₀ : X.affineOpens := ⟨U₀_op, hU₀⟩; let A₀ := Γ(X, U₀); let I₀ := (Scheme.IdealSheafData.vanishingIdeal Y).ideal U₀; let B₀ := A₀ ⧸ I₀; let k := ResidueField R
  let : Algebra R A₀ := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U₀.1 le_top).hom.toAlgebra; obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπI₀ : algebraMap R A₀ π ∈ I₀ := uniformizer_mem_ideal_of_specialFiber_le (X ↘ Spec (.of R)) _ (specialFiberι_ker_le_vanishingIdeal (X ↘ Spec (.of R)) Y hYs) hU₀ hπ
  let : Algebra k B₀ := (Ideal.Quotient.lift (maximalIdeal R) (algebraMap R B₀) fun r hr ↦ by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hr); change Ideal.Quotient.mk I₀ (algebraMap R A₀ (π * c)) = 0; rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact Ideal.mul_mem_right _ _ hπI₀).toAlgebra
  have : IsScalarTower R k B₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; have hY_mem : ∀ a ∈ E, a.val (closedPoint R) ∈ Y := fun a ha ↦ by change a.val (closedPoint R) ∈ (Y : Set X); rw [hEY]; exact subset_closure ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩
  have hdenseB₀ : ∀ b : B₀, (∀ ψ : B₀ →ₐ[k] k, ψ b = 0) → b = 0 := fun b hb ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b; rw [Ideal.Quotient.eq_zero_iff_mem]; refine mem_vanishingIdeal_of_dvd_appLE Y E hEY hπ U₀ f fun a ha haU ↦ ?_
    obtain ⟨ψa, hψa, hker⟩ := appLE_hom_section_alg U₀ a.val a.property haU; let ψk : A₀ →ₐ[R] k := (IsScalarTower.toAlgHom R R k).comp ψa
    let ψB : B₀ →ₐ[k] k := { (Ideal.Quotient.liftₐ I₀ ψk fun x hx ↦ by change ((residue R).comp ψa.toRingHom) x = 0; rw [← RingHom.mem_ker, ← hker]; exact vanishingIdeal_le_primeIdealOf Y U₀ haU (hY_mem a ha) hx).toRingHom with
      commutes' := fun c ↦ by obtain ⟨r, rfl⟩ := residue_surjective c; exact (ψk.commutes r).trans rfl }
    have h0 := hb ψB; change residue R (ψa f) = 0 at h0; rwa [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton, hψa] at h0
  have : Algebra.FiniteType R A₀ := finiteType_sections_appLE U₀; have : Algebra.FiniteType R B₀ := Algebra.FiniteType.trans (S := A₀) inferInstance inferInstance; have : Algebra.FiniteType k B₀ := Algebra.FiniteType.of_restrictScalars_finiteType R k B₀; have : Algebra.FinitePresentation k B₀ := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let f₀ : Spec (.of B₀) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k B₀)); have : LocallyOfFinitePresentation f₀ := (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have : GeometricallyReduced f₀ := by rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]; intro L _ _; have : _root_.IsReduced (B₀ ⊗[k] L) := isReduced_tensorProduct_of_dense_algHom hdenseB₀; exact isReduced_of_isOpenImmersion (pullbackSpecIso k B₀ L).hom
  have : _root_.IsReduced B₀ := ⟨fun b ⟨n, hn⟩ ↦ hdenseB₀ b fun ψ ↦ eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, hn, map_zero])⟩
  have : Nontrivial B₀ := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    have hmem : y₀ ∈ (Scheme.IdealSheafData.vanishingIdeal Y).support := by change y₀ ∈ ((Scheme.IdealSheafData.vanishingIdeal Y).support : Set X); rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U₀) hy₀U₀, show (Scheme.IdealSheafData.vanishingIdeal Y).ideal U₀ = ⊤ from htop, Scheme.mem_zeroLocus_iff] at hmem; exact hmem 1 trivial (by simpa using hy₀U₀)
  have : IsNoetherianRing B₀ := Algebra.FiniteType.isNoetherianRing k B₀; obtain ⟨𝔪, _⟩ := Ideal.exists_maximal B₀; obtain ⟨𝔭, h𝔭, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B₀) ≤ 𝔪); let hfin := minimalPrimes.finite_of_isNoetherianRing (R := B₀)
  obtain ⟨h₀, hh₀p, hh₀q⟩ : ∃ h₀ ∉ 𝔭, ∀ q : Ideal B₀, q.IsPrime → h₀ ∉ q → 𝔭 ≤ q := by
    obtain ⟨g, hg, hgp⟩ : ∃ g ∈ (hfin.toFinset.erase 𝔭).inf id, g ∉ 𝔭 := by by_contra! hle; obtain ⟨Q, hQ, hQP⟩ := h𝔭.1.1.inf_le'.mp hle; rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ; exact hQ.1 (le_antisymm hQP (h𝔭.2 hQ.2.1 hQP))
    refine ⟨g, hgp, fun q _ hgq ↦ ?_⟩; obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ q); rcases eq_or_ne Q 𝔭 with rfl | hne
    · exact hQq
    · exact absurd (hQq ((Finset.inf_le (s := hfin.toFinset.erase 𝔭) (f := id) (by simpa using ⟨hne, hQ⟩)) hg)) hgq
  obtain ⟨q, hqh₀, hqsm⟩ := f₀.dense_smoothLocus_of_geometricallyReduced.inter_open_nonempty _ (PrimeSpectrum.basicOpen h₀).isOpen ⟨⟨𝔭, h𝔭.1.1⟩, hh₀p⟩
  obtain ⟨_, ⟨g₁', rfl⟩, hqg₁', hg₁'_le⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqsm f₀.smoothLocus.isOpen
  let g₁ := h₀ * g₁'; have hg₁p : g₁ ∉ 𝔭 := fun hmem ↦ (by rw [PrimeSpectrum.basicOpen_mul]; exact ⟨hqh₀, hqg₁'⟩ : q ∈ PrimeSpectrum.basicOpen g₁) ((hh₀q q.asIdeal q.isPrime hqh₀) hmem); let B₁ := Localization.Away g₁
  have kill_of_mem : ∀ z ∈ 𝔭, g₁ * z = 0 := fun z hz ↦ by
    have hzg : g₁ * z ∈ sInf (minimalPrimes B₀) := Submodule.mem_sInf.mpr fun Q hQ ↦ if hg₁Q : g₁ ∈ Q then Ideal.mul_mem_right z Q hg₁Q else Ideal.mul_mem_left Q g₁ (hh₀q Q hQ.1.1 (fun h ↦ hg₁Q (Ideal.mul_mem_right _ _ h)) hz)
    rwa [minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hzg
  have : Nontrivial B₁ := ⟨⟨0, 1, fun h ↦ by obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.mk'_eq_zero_iff (M := Submonoid.powers g₁) (S := B₁) (1 : B₀) 1).mp (by simpa [IsLocalization.mk'_one] using h.symm); change g₁ ^ n * 1 = 0 at hn; rw [mul_one] at hn; exact hg₁p (h𝔭.1.1.mem_of_pow_mem n (hn ▸ Ideal.zero_mem 𝔭))⟩⟩
  have : NoZeroDivisors B₁ := ⟨fun {x y} hxy ↦ by
    obtain ⟨a, ⟨_, m, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g₁) x; obtain ⟨b, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g₁) y; rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hxy; obtain ⟨⟨_, l, rfl⟩, hl⟩ := hxy; change g₁ ^ l * (a * b) = 0 at hl
    have hab : a * b ∈ 𝔭 := (h𝔭.1.1.mem_or_mem (hl ▸ Ideal.zero_mem 𝔭)).resolve_left fun hm ↦ hg₁p (h𝔭.1.1.mem_of_pow_mem l hm)
    exact (h𝔭.1.1.mem_or_mem hab).elim (fun ha ↦ Or.inl ((IsLocalization.mk'_eq_zero_iff (M := Submonoid.powers g₁) (S := B₁) _ _).mpr ⟨⟨g₁, 1, pow_one g₁⟩, by simpa [mul_comm] using kill_of_mem a ha⟩)) (fun hb ↦ Or.inr ((IsLocalization.mk'_eq_zero_iff (M := Submonoid.powers g₁) (S := B₁) _ _).mpr ⟨⟨g₁, 1, pow_one g₁⟩, by simpa [mul_comm] using kill_of_mem b hb⟩))⟩
  have : IsDomain B₁ := NoZeroDivisors.to_isDomain B₁; have : IsNoetherianRing B₁ := IsLocalization.isNoetherianRing (.powers g₁) B₁ inferInstance; have : Module.Finite A₀ Ω[A₀⁄R] := inferInstance; let M₁ := B₁ ⊗[B₀] (B₀ ⊗[A₀] Ω[A₀⁄R])
  have : Module.FinitePresentation B₁ M₁ := Module.finitePresentation_of_finite B₁ M₁; have : Module.Free (FractionRing B₁) (FractionRing B₁ ⊗[B₁] M₁) := Module.Free.of_divisionRing _ _
  obtain ⟨g₂, hg₂_mem, hfree_loc, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers (nonZeroDivisors B₁) (TensorProduct.mk B₁ (FractionRing B₁) M₁ 1) (FractionRing B₁)
  have hg₂ : g₂ ≠ 0 := nonZeroDivisors.ne_zero hg₂_mem; have hfree : Module.Free (Localization.Away g₂) (Localization.Away g₂ ⊗[B₁] M₁) := Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers g₂) M₁)
  obtain ⟨b₂, ⟨_, m, rfl⟩, hg₂_eq⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g₁) g₂; have hb₂p : b₂ ∉ 𝔭 := fun hb₂ ↦ hg₂ <| by rw [← hg₂_eq, IsLocalization.mk'_eq_zero_iff]; exact ⟨⟨g₁, 1, pow_one g₁⟩, by simpa [mul_comm] using kill_of_mem b₂ hb₂⟩
  obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective g₁; obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective b₂; let g := a₁ * a₂; let U := X.affineBasicOpen g; have hU_le : U.1 ≤ U₀.1 := X.basicOpen_le g
  have hUY_ne : ((U : Set X) ∩ Y).Nonempty := by
    let q₀ : PrimeSpectrum A₀ := ⟨𝔭.comap (Ideal.Quotient.mk I₀), h𝔭.1.1.comap _⟩; have hq₀g : q₀ ∈ PrimeSpectrum.basicOpen g := by change g ∉ 𝔭.comap (Ideal.Quotient.mk I₀); rw [Ideal.mem_comap, map_mul, ha₁, ha₂]; exact fun h ↦ (h𝔭.1.1.mem_or_mem h).elim hg₁p hb₂p
    have h1 : (Scheme.IdealSheafData.vanishingIdeal Y).ideal U₀ ≤ q₀.asIdeal := fun x hx ↦ by change Ideal.Quotient.mk I₀ x ∈ 𝔭; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact 𝔭.zero_mem
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at h1; refine ⟨hU₀.fromSpec q₀, ?_, (Y.isClosed.preimage hU₀.fromSpec.continuous).closure_subset ((PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).subset ((PrimeSpectrum.mem_zeroLocus _ _).mpr h1))⟩
    change hU₀.fromSpec q₀ ∈ X.basicOpen g; rw [← hU₀.fromSpec_image_basicOpen]; exact ⟨q₀, hq₀g, rfl⟩
  refine ⟨U, hUY_ne, ?_⟩
  · let A := Γ(X, U); let I := (Scheme.IdealSheafData.vanishingIdeal Y).ideal U; let : Algebra R A := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra; let : Algebra A₀ A := (X.presheaf.map (homOfLE hU_le).op).hom.toAlgebra
    have : IsScalarTower R A₀ A := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom r = (X.presheaf.map (homOfLE hU_le).op).hom (((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U₀.1 le_top).hom r)
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Category.assoc]; erw [Scheme.Hom.appLE_map]
    have : IsLocalization.Away g A := hU₀.isLocalization_of_eq_basicOpen _ _ rfl; have hI_eq : I = I₀.map (algebraMap A₀ A) := ((Scheme.IdealSheafData.vanishingIdeal Y).map_ideal_basicOpen U₀ g).symm
    let B := A ⧸ I; let B₂ := Localization.Away g₂; let e₁ : B ≃ₐ[A₀] Localization.Away (Ideal.Quotient.mk I₀ g) := (Ideal.quotientEquivAlgOfEq A₀ hI_eq).trans (quotientAwayEquiv I₀ g)
    have hassoc : Associated (algebraMap B₀ B₁ b₂) g₂ := by have hm := (IsLocalization.mk'_spec' B₁ b₂ (⟨g₁ ^ m, m, rfl⟩ : Submonoid.powers g₁)).symm; rw [hg₂_eq, mul_comm, map_pow] at hm; exact Associated.symm ⟨((IsLocalization.Away.algebraMap_isUnit g₁).pow m).unit, hm.symm⟩
    have hloc_g₂ : IsLocalization.Away (Ideal.Quotient.mk I₀ g) B₂ := by have h1 : IsLocalization.Away (g₁ * b₂) B₂ := IsLocalization.Away.mul_of_associated g₁ b₂ g₂ hassoc; simpa [g, map_mul, ha₁, ha₂] using h1
    let eB : B ≃ₐ[A₀] B₂ := e₁.trans ((IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I₀ g)) _ B₂).restrictScalars A₀)
    let : Algebra k B := (Ideal.Quotient.lift (maximalIdeal R) (algebraMap R B) fun r hr ↦ by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hr); change Ideal.Quotient.mk I (algebraMap R A (π * c)) = 0; rw [Ideal.Quotient.eq_zero_iff_mem, IsScalarTower.algebraMap_apply R A₀ A, map_mul (algebraMap R A₀), map_mul (algebraMap A₀ A), hI_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hπI₀)).toAlgebra
    have : IsScalarTower R k B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hsm_B : Algebra.Smooth k B := by
      let B_loc := Localization.Away (Ideal.Quotient.mk I₀ g); let qLoc : Spec (.of B_loc) ⟶ Spec (.of B₀) := Spec.map (CommRingCat.ofHom (algebraMap B₀ B_loc)); have : IsOpenImmersion qLoc := AlgebraicGeometry.IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk I₀ g)
      have hqLoc_le : Set.range qLoc ⊆ Set.range f₀.smoothLocus.ι := by
        rw [Scheme.Opens.range_ι]; intro p hp; have hp' : p ∈ Set.range (PrimeSpectrum.comap (algebraMap B₀ B_loc)) := hp; rw [PrimeSpectrum.localization_away_comap_range B_loc (Ideal.Quotient.mk I₀ g)] at hp'; apply hg₁'_le
        change Ideal.Quotient.mk I₀ g ∉ p.asIdeal at hp'; rw [map_mul, ha₁, ha₂] at hp'; exact fun h ↦ hp' (Ideal.mul_mem_right b₂ p.asIdeal (Ideal.mul_mem_left p.asIdeal h₀ h))
      have hsm_comp : Smooth (qLoc ≫ f₀) := by rw [← IsOpenImmersion.lift_fac f₀.smoothLocus.ι qLoc hqLoc_le, Category.assoc]; have := f₀.smooth_smoothLocus_ι_comp; infer_instance
      rw [show qLoc ≫ f₀ = Spec.map (CommRingCat.ofHom (algebraMap k B_loc)) from by rw [← Spec.map_comp]; congr 1] at hsm_comp
      have hsm_loc : Algebra.Smooth k B_loc := by rw [← RingHom.smooth_algebraMap]; exact (RingHom.Smooth.respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine (CommRingCat.ofHom (algebraMap k B_loc)))).mpr (HasRingHomProperty.appTop @Smooth (Spec.map (CommRingCat.ofHom (algebraMap k B_loc))) hsm_comp)
      exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := e₁.symm.toRingEquiv) fun c ↦ by obtain ⟨r, rfl⟩ := residue_surjective c; change e₁.symm (algebraMap B₀ B_loc (algebraMap R B₀ r)) = algebraMap R B r; rw [IsScalarTower.algebraMap_apply R A₀ B₀, ← IsScalarTower.algebraMap_apply A₀ B₀ B_loc, e₁.symm.commutes, IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R A₀ A, ← IsScalarTower.algebraMap_apply A₀ A B])
    have hfree_B : Module.Free B (B ⊗[A] Ω[A⁄R]) := by
      have : Algebra.Etale A₀ A := Algebra.Etale.of_isLocalizationAway g
      let eq1 : (B ⊗[A] Ω[A⁄R]) ≃ₗ[B] (B ⊗[A₀] Ω[A₀⁄R]) := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A₀ A).symm).trans (TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ A B B Ω[A₀⁄R])
      have : Module.Free B₂ (B₂ ⊗[A₀] Ω[A₀⁄R]) := Module.Free.of_equiv ((TensorProduct.AlgebraTensorModule.cancelBaseChange B₀ B₁ B₂ B₂ (B₀ ⊗[A₀] Ω[A₀⁄R])).trans (TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ B₀ B₂ B₂ Ω[A₀⁄R]))
      let eq3₀ := TensorProduct.AlgebraTensorModule.congr eB.symm.toLinearEquiv (LinearEquiv.refl A₀ Ω[A₀⁄R]); have : RingHomInvPair (eB.symm : B₂ →+* B) (eB : B →+* B₂) := ⟨RingHom.ext eB.apply_symm_apply, RingHom.ext eB.symm_apply_apply⟩; have : RingHomInvPair (eB : B →+* B₂) (eB.symm : B₂ →+* B) := ⟨RingHom.ext eB.symm_apply_apply, RingHom.ext eB.apply_symm_apply⟩
      let eq3 : (B₂ ⊗[A₀] Ω[A₀⁄R]) ≃ₛₗ[(eB.symm : B₂ →+* B)] (B ⊗[A₀] Ω[A₀⁄R]) := { eq3₀.toAddEquiv with
        map_smul' := fun r x ↦ by
          induction x with
          | tmul s ω => change eq3₀ ((r • s) ⊗ₜ[A₀] ω) = _; rw [smul_eq_mul, TensorProduct.AlgebraTensorModule.congr_tmul]; change eB.symm (r * s) ⊗ₜ[A₀] ω = eB.symm r • (eB.symm s ⊗ₜ[A₀] ω); rw [map_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul']
          | add x y hx hy => change eq3₀ (r • (x + y)) = eB.symm r • eq3₀ (x + y); rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy }
      have : Module.Free B (B ⊗[A₀] Ω[A₀⁄R]) := Module.Free.of_equiv eq3; exact Module.Free.of_equiv eq1.symm
    have hrank_B : d < Module.finrank B (B ⊗[A] Ω[A⁄R]) := by obtain ⟨x, hxU, hxY⟩ := hUY_ne; rw [hEY] at hxY; obtain ⟨_, haU, a, -, rfl⟩ := mem_closure_iff.mp hxY U.1 U.1.isOpen hxU; exact lt_finrank_of_neronDefect_pos d Y U a.val.val a.val.property haU (hY_mem a.val a.property) (hEpos a.val a.property) hfree_B
    refine ⟨‹Algebra k B›, ‹IsScalarTower R k B›, hsm_B, hfree_B, hrank_B, fun _ hπ' f hf ↦ mem_vanishingIdeal_of_dvd_appLE Y E hEY hπ' U f hf⟩

private lemma lfp_of_lft {R : Type u} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of R)) [LocallyOfFiniteType g] : LocallyOfFinitePresentation g := by
  rw [locallyOfFinitePresentation_iff]; intro U hU V hV e; have htop := Scheme.Hom.finiteType_appLE (𝟙 (Spec (.of R))) (isAffineOpen_top _) hU le_top; let : Algebra R Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom.toAlgebra
  have hFT1 : Algebra.FiniteType R Γ(Spec (.of R), ⊤) := Algebra.FiniteType.equiv inferInstance { (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv with commutes' := fun _ ↦ rfl }
  let : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of R), U) := (Scheme.Hom.appLE (𝟙 (Spec (.of R))) ⊤ U le_top).hom.toAlgebra; let : Algebra R Γ(Spec (.of R), U) := ((Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Hom.appLE (𝟙 (Spec (.of R))) ⊤ U le_top).hom.toAlgebra
  have : IsScalarTower R Γ(Spec (.of R), ⊤) Γ(Spec (.of R), U) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; have : Algebra.FiniteType R Γ(Spec (.of R), U) := Algebra.FiniteType.trans hFT1 (RingHom.finiteType_algebraMap.mpr htop); have : IsNoetherianRing Γ(Spec (.of R), U) := Algebra.FiniteType.isNoetherianRing R Γ(Spec (.of R), U)
  let : Algebra Γ(Spec (.of R), U) Γ(Z, V) := (g.appLE U V e).hom.toAlgebra; have : Algebra.FiniteType Γ(Spec (.of R), U) Γ(Z, V) := RingHom.finiteType_algebraMap.mpr (g.finiteType_appLE hU hV e); exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp inferInstance)

private lemma neronDefectIdeal_Spec_map_algHom {R A' : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing A'] [Algebra R A'] [Algebra.FiniteType R A'] [(Spec (.of A')).Over (Spec (.of R))] [LocallyOfFinitePresentation (Spec (.of A') ↘ Spec (.of R))]
    (hOver_eq : (Spec (.of A') ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap R A'))) (d : ℕ) (φ' : A' →ₐ[R] R) :
    let a' : Spec (.of R) ⟶ Spec (.of A') := Spec.map (CommRingCat.ofHom φ'.toRingHom)
    neronDefectIdeal R (Spec (.of A')) d a' = (letI : Algebra A' R := φ'.toRingHom.toAlgebra; haveI : Module.Finite A' Ω[A'⁄R] := inferInstance; haveI : Module.Finite R (R ⊗[A'] Ω[A'⁄R]) := inferInstance; TauCeti.fittingIdeal R (R ⊗[A'] Ω[A'⁄R]) d) := by
  intro a'; let T := Spec (.of A'); let Utop : T.affineOpens := ⟨⊤, isAffineOpen_top T⟩
  have ha'_eq : a' ≫ (T ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) := by rw [hOver_eq]; change Spec.map (CommRingCat.ofHom φ'.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A')) = 𝟙 _; have hcomp : φ'.toRingHom.comp (algebraMap R A') = RingHom.id R := RingHom.ext φ'.commutes; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp, CommRingCat.ofHom_id, Spec.map_id]
  have h1 := neronDefectIdeal_eq_map_affine d a' (U := Utop) (Set.mem_univ (a' (closedPoint R))); rw [diffFittingIdeal_ideal_eq_fittingIdeal_kaehler] at h1; let algT : Algebra R Γ(T, Utop) := ((T.baseRingToStructurePresheaf R).app (Opposite.op Utop.1)).hom.toAlgebra
  have hR_eq : (T.baseRingToStructurePresheaf R).app (Opposite.op Utop.1) = CommRingCat.ofHom (algebraMap R A') ≫ (Scheme.ΓSpecIso (.of A')).inv := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; have h : ∀ {g : T ⟶ Spec (.of R)}, g = Spec.map (CommRingCat.ofHom (algebraMap R A')) → ∀ h1, g.appLE ⊤ Utop.1 h1 = (Spec.map (CommRingCat.ofHom (algebraMap R A'))).appTop := by rintro g rfl h1; rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; congr 1
    exact (congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) (h hOver_eq _)).trans (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A'))).symm
  let eT : A' ≃ₐ[R] Γ(T, Utop) := { (Scheme.ΓSpecIso (.of A')).symm.commRingCatIsoToRingEquiv with commutes' := fun r ↦ (ConcreteCategory.congr_hom hR_eq r).symm }
  have : Module.Finite Γ(T, Utop) Ω[Γ(T, Utop)⁄R] := let : Algebra.FiniteType R Γ(T, Utop) := Algebra.FiniteType.equiv inferInstance eT; inferInstance
  rw [TauCeti.fittingIdeal_kaehlerDifferential_eq_map_algEquiv eT d] at h1; change neronDefectIdeal R T d a' = Ideal.map _ (Ideal.map eT.toRingHom (TauCeti.fittingIdeal A' Ω[A'⁄R] d)) at h1; rw [Ideal.map_map] at h1
  let : Algebra A' R := φ'.toRingHom.toAlgebra; have : Module.Finite A' Ω[A'⁄R] := inferInstance; have : Module.Finite R (R ⊗[A'] Ω[A'⁄R]) := inferInstance
  have hcomp_eq : (CommRingCat.Hom.hom (a'.appLE Utop.1 ⊤ (fun _ _ ↦ Set.mem_univ _) ≫ (Scheme.ΓSpecIso (.of R)).hom)).comp eT.toRingHom = φ'.toRingHom := by
    ext x; change (Scheme.ΓSpecIso (.of R)).hom (a'.appTop ((Scheme.ΓSpecIso (.of A')).inv x)) = φ' x; have hnat' := congrArg (· ≫ (Scheme.ΓSpecIso (.of R)).hom) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ'.toRingHom)); simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hnat'; exact (ConcreteCategory.congr_hom hnat' x).symm
  rw [h1, TauCeti.fittingIdeal_baseChange R (M := Ω[A'⁄R]) d]; exact congrArg (fun f : A' →+* R ↦ Ideal.map f (TauCeti.fittingIdeal A' Ω[A'⁄R] d)) hcomp_eq

private lemma neronDefect_comp_isOpenImmersion_over {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {U X : Scheme.{u}} (instU : U.Over (Spec (.of R))) (instX : X.Over (Spec (.of R)))
    (hU : @LocallyOfFinitePresentation _ _ instU.hom) (hX : @LocallyOfFinitePresentation _ _ instX.hom)
    (j : U ⟶ X) (hj : IsOpenImmersion j) (hj_over : j ≫ instX.hom = instU.hom) (d : ℕ) (a : Spec (.of R) ⟶ U) :
    (letI := instX; letI : LocallyOfFinitePresentation (X ↘ Spec (.of R)) := hX; neronDefect R X d (a ≫ j)) =
    (letI := instU; letI : LocallyOfFinitePresentation (U ↘ Spec (.of R)) := hU; neronDefect R U d a) :=
  letI := instX; letI := instU; haveI : LocallyOfFinitePresentation (X ↘ Spec (.of R)) := hX; haveI : LocallyOfFinitePresentation (U ↘ Spec (.of R)) := hU; haveI : j.IsOver (Spec (.of R)) := ⟨hj_over⟩; neronDefect_comp_isOpenImmersion j d a

/-- **Global dilatation smoothening step (BLR §3.3):** blowing up `Y.vanishingIdeal` and taking the
flat scheme-theoretic closure of the generic fibre produces a flat, locally of finite type
`R`-scheme `X'` with a proper morphism `b : X' ⟶ X` that is an isomorphism over `Y.compl`, such
that every section `a ∈ E` landing in the good open `U ∩ Y` with `0 < neronDefect d a < ⊤` lifts
to `a' : Spec R ⟶ X'` with strictly smaller defect `neronDefect d a' < neronDefect d a`. -/
theorem exists_flat_blowup_defect_lt
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))]
    (d : ℕ) (Y : Closeds X) (hYs : ∀ x ∈ Y, (X ↘ Spec (.of R)) x = closedPoint R) (U : X.affineOpens) (E : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }) (hEY : ∀ a ∈ E, a.val (closedPoint R) ∈ Y)
    (hU_good :
      letI A := Γ(X, U); letI I := (Scheme.IdealSheafData.vanishingIdeal Y).ideal U; haveI : Algebra R A := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
      ∃ (_ : Algebra (ResidueField R) (A ⧸ I)) (_ : IsScalarTower R (ResidueField R) (A ⧸ I)), Algebra.Smooth (ResidueField R) (A ⧸ I) ∧ Module.Free (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) ∧ d < Module.finrank (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) ∧
        ∀ π : R, Irreducible π → ∀ f : A, (∀ a ∈ E, ∀ haU : a.val (closedPoint R) ∈ U.1, π ∣ (Scheme.ΓSpecIso (.of R)).hom (a.val.appLE U.1 ⊤ (fun z _ ↦ ((specializes_closedPoint z).map a.val.continuous).mem_open U.1.isOpen haU) f)) → f ∈ I) :
    ∃ (X' : Scheme.{u}) (_ : X'.Over (Spec (.of R))) (_ : Flat (X' ↘ Spec (.of R))) (_ : LocallyOfFiniteType (X' ↘ Spec (.of R))) (b : X' ⟶ X),
      b ≫ (X ↘ Spec (.of R)) = (X' ↘ Spec (.of R)) ∧ IsProper b ∧ IsIso (b ∣_ (Y.compl : X.Opens)) ∧ ∀ a ∈ E, a.val (closedPoint R) ∈ U.1 → 0 < neronDefect R X d a.val → neronDefect R X d a.val ≠ ⊤ →
        ∃ a' : Spec (.of R) ⟶ X', a' ≫ b = a.val ∧ a' ≫ (X' ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) ∧ neronDefect R X' d a' < neronDefect R X d a.val := by
  classical
  let f := X ↘ Spec (.of R); let I := Scheme.IdealSheafData.vanishingIdeal Y; let p := I.blowupToBase; have hI_spec : (TauCeti.specialFiberι R f).ker ≤ I := specialFiberι_ker_le_vanishingIdeal f Y hYs
  let gK := TauCeti.genericFiberι R K (p ≫ f); let X' := gK.image; let ιX' := gK.imageι; let b := ιX' ≫ p; let instOver : X'.Over (Spec (.of R)) := ⟨b ≫ f⟩
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K; have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hRK; have : IsOpenImmersion gK := TauCeti.isOpenImmersion_genericFiberι R K (p ≫ f)
  have hFlat_X' : Flat (X' ↘ Spec (.of R)) := gK.flat_imageι_comp (p ≫ f) (TauCeti.genericFiber R K (p ≫ f)).hom (TauCeti.genericFiberι_toBase R K (p ≫ f))
  have hfg : ∀ V : X.affineOpens, (I.ideal V).FG := fun V ↦ by let : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (Opposite.op V.1)).hom.toAlgebra; have := TauCeti.AlgebraicGeometry.finiteType_sections_of_locallyOfFiniteType R X V; have := Algebra.FiniteType.isNoetherianRing R Γ(X, V); exact IsNoetherian.noetherian _
  have : IsProper p := I.isProper_blowupToBase hfg; have hProper_b : IsProper b := inferInstance; have hLFT_X' : LocallyOfFiniteType (X' ↘ Spec (.of R)) := inferInstanceAs (LocallyOfFiniteType (b ≫ f)); have hLFP_X' : LocallyOfFinitePresentation (X' ↘ Spec (.of R)) := lfp_of_lft (X' ↘ Spec (.of R))
  have hIso_compl : IsIso (b ∣_ (Y.compl : X.Opens)) := by
    let W : X.Opens := Y.compl; let UB : I.blowup.Opens := p ⁻¹ᵁ W; have hIso_p : IsIso (p ∣_ W) := I.isIso_blowupToBase_restrict_of_disjoint_support (by rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact disjoint_compl_left)
    have : Flat (UB.ι ≫ p ≫ f) := by rw [← Category.assoc UB.ι p f, ← morphismRestrict_ι, Category.assoc]; infer_instance
    let gK_UB := TauCeti.genericFiberι R K (UB.ι ≫ p ≫ f); have : IsSchemeTheoreticallyDominant gK_UB := TauCeti.isSchemeTheoreticallyDominant_genericFiberι R K hRK (UB.ι ≫ p ≫ f)
    let k_UB : (TauCeti.genericFiber R K (UB.ι ≫ p ≫ f)).left ⟶ (TauCeti.genericFiber R K (p ≫ f)).left := Limits.pullback.lift (gK_UB ≫ UB.ι) (TauCeti.genericFiber R K (UB.ι ≫ p ≫ f)).hom (by rw [Category.assoc]; exact TauCeti.genericFiberι_toBase R K (UB.ι ≫ p ≫ f))
    have hk_UB : (k_UB ≫ gK.toImage) ≫ ιX' = gK_UB ≫ UB.ι := by rw [Category.assoc, gK.toImage_imageι]; exact Limits.pullback.lift_fst _ _ _
    have hrange : Set.range (k_UB ≫ gK.toImage) ⊆ Set.range (ιX' ⁻¹ᵁ UB).ι := by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hk_UB, Scheme.Hom.comp_apply]; change UB.ι (gK_UB z) ∈ (UB : Set I.blowup); rw [← UB.range_ι]; exact Set.mem_range_self _
    let m := IsOpenImmersion.lift (ιX' ⁻¹ᵁ UB).ι (k_UB ≫ gK.toImage) hrange; have hm : m ≫ (ιX' ∣_ UB) = gK_UB := by rw [← cancel_mono UB.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, hk_UB]
    have : IsSchemeTheoreticallyDominant (ιX' ∣_ UB) := have : IsSchemeTheoreticallyDominant (m ≫ (ιX' ∣_ UB)) := (by rwa [hm]); IsSchemeTheoreticallyDominant.of_comp m (ιX' ∣_ UB)
    have : IsClosedImmersion (ιX' ∣_ UB) := inferInstance; have hIso_ι : IsIso (ιX' ∣_ UB) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (ιX' ∣_ UB).ker_eq_bot
    rw [show b ∣_ W = (ιX' ∣_ UB) ≫ (p ∣_ W) from morphismRestrict_comp ιX' p W]; exact @IsIso.comp_isIso _ _ _ _ _ (ιX' ∣_ UB) (p ∣_ W) hIso_ι hIso_p
  let D := dilatation f I; have : Flat (dilatationToBase f I ≫ f) := flat_dilatationToBase_comp f I; have hLFT_D : LocallyOfFiniteType (dilatationToBase f I) := locallyOfFiniteType_dilatationToBase f I hI_spec hfg
  let gK_D := TauCeti.genericFiberι R K (dilatationToBase f I ≫ f); have : IsSchemeTheoreticallyDominant gK_D := TauCeti.isSchemeTheoreticallyDominant_genericFiberι R K hRK (dilatationToBase f I ≫ f)
  let k_D : (TauCeti.genericFiber R K (dilatationToBase f I ≫ f)).left ⟶ (TauCeti.genericFiber R K (p ≫ f)).left := Limits.pullback.lift (gK_D ≫ dilatationι f I) (TauCeti.genericFiber R K (dilatationToBase f I ≫ f)).hom (by rw [Category.assoc]; exact TauCeti.genericFiberι_toBase R K (dilatationToBase f I ≫ f))
  have hk_D : gK_D ≫ dilatationι f I = (k_D ≫ gK.toImage) ≫ ιX' := by rw [Category.assoc, gK.toImage_imageι]; exact (Limits.pullback.lift_fst _ _ _).symm
  let j : D ⟶ X' := IsClosedImmersion.lift ιX' (dilatationι f I) (Scheme.Hom.ker_le_ker_of_comp_eq gK_D (dilatationι f I) (k_D ≫ gK.toImage) ιX' hk_D); have hj : j ≫ ιX' = dilatationι f I := IsClosedImmersion.lift_fac _ _ _
  have hj_open : IsOpenImmersion j := by
    let VD := dilatationOpen f I; have hrange : Set.range j ⊆ Set.range (ιX' ⁻¹ᵁ VD).ι := by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hj]; change (dilatationι f I) z ∈ (VD : Set I.blowup); rw [← VD.range_ι]; exact Set.mem_range_self z
    let j₀ := IsOpenImmersion.lift (ιX' ⁻¹ᵁ VD).ι j hrange; let r : ↑(ιX' ⁻¹ᵁ VD) ⟶ D := ιX' ∣_ VD
    have hj₀ : j₀ ≫ r = 𝟙 D := (cancel_mono (dilatationι f I)).mp (by calc (j₀ ≫ r) ≫ dilatationι f I = j₀ ≫ (ιX' ∣_ VD) ≫ VD.ι := rfl
      _ = (j₀ ≫ (ιX' ⁻¹ᵁ VD).ι) ≫ ιX' := by rw [morphismRestrict_ι, Category.assoc]
      _ = j ≫ ιX' := by rw [IsOpenImmersion.lift_fac]
      _ = dilatationι f I := hj
      _ = 𝟙 D ≫ dilatationι f I := (Category.id_comp _).symm)
    have : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion (ιX' ∣_ VD)); have : IsIso j₀ := ⟨r, hj₀, by rw [← cancel_mono r, Category.assoc, hj₀, Category.comp_id, Category.id_comp]⟩; rw [← IsOpenImmersion.lift_fac (ιX' ⁻¹ᵁ VD).ι j hrange]; infer_instance
  have hj_base : j ≫ (X' ↘ Spec (.of R)) = dilatationToBase f I ≫ f := by change j ≫ (ιX' ≫ p) ≫ f = (dilatationι f I ≫ p) ≫ f; simp only [← Category.assoc]; rw [hj]
  refine ⟨X', instOver, hFlat_X', hLFT_X', b, rfl, hProper_b, hIso_compl, fun a haE haU hpos hne ↦ ?_⟩
  obtain ⟨aD, haD, -⟩ := (existsUnique_section_lift_dilatation_vanishingIdeal_iff f Y (fun x hx ↦ by have := TauCeti.isClosedImmersion_specialFiberι R f; change x ∈ ((TauCeti.specialFiberι R f).ker.support : Set X); rw [Scheme.Hom.support_ker, (TauCeti.specialFiberι R f).isClosedEmbedding.isClosed_range.closure_eq, TauCeti.range_specialFiberι R f, Set.mem_preimage]; exact hYs x hx) a.val a.property).mpr (hEY a haE)
  refine ⟨aD ≫ j, by change aD ≫ j ≫ ιX' ≫ p = a.val; rw [← Category.assoc j ιX' p, hj]; exact haD, by rw [Category.assoc, hj_base, ← Category.assoc, haD, a.property], ?_⟩
  have : LocallyOfFiniteType (dilatationToBase f I ≫ f) := inferInstance; have hLFP_D : LocallyOfFinitePresentation (dilatationToBase f I ≫ f) := lfp_of_lft (dilatationToBase f I ≫ f)
  have hdef1 := neronDefect_comp_isOpenImmersion_over ⟨dilatationToBase f I ≫ f⟩ instOver hLFP_D hLFP_X' j hj_open hj_base d aD
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R; have hU : IsAffineOpen U.1 := U.property; let πU : Γ(X, U) := X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (f.appTop ((Scheme.ΓSpecIso (.of R)).inv π)); let A := Γ(X, U); let IU := I.ideal U; let A' := IU.affineBlowup πU (Localization.Away πU); let WD := dilatationToBase f I ⁻¹ᵁ U.1
  have hπI : πU ∈ IU := uniformizer_mem_ideal_of_specialFiber_le f I hI_spec hU hπ
  have he_range : Set.range (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away πU) hπI ≫ I.blowupChart hU) = Set.range (WD.ι ≫ dilatationι f I) := by
    rw [← Scheme.Hom.coe_opensRange, opensRange_affineBlowup_chart_eq_preimage_dilatationOpen f I hI_spec hU hπ]; ext x
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_range, Scheme.Hom.comp_apply]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨⟨⟨x, hx1⟩, hx2⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ ⟨z.1.2, z.2⟩⟩
  let e : Spec (.of A') ≅ WD.toScheme := IsOpenImmersion.isoOfRangeEq (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away πU) hπI ≫ I.blowupChart hU) (WD.ι ≫ dilatationι f I) he_range
  have hrange_aD : Set.range aD ⊆ Set.range WD.ι := by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, haD]; exact ((specializes_closedPoint z).map a.val.continuous).mem_open U.1.isOpen haU
  let aU : Spec (.of R) ⟶ WD.toScheme := IsOpenImmersion.lift WD.ι aD hrange_aD; have haU_fac : aU ≫ WD.ι = aD := IsOpenImmersion.lift_fac _ _ _
  let algR_A : Algebra R A := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U.1 le_top).hom.toAlgebra; have hπU_eq : πU = algebraMap R A π := rfl
  have he_comp : e.hom ≫ WD.ι ≫ dilatationToBase f I = Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ hU.fromSpec := by
    have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away πU) hπI ≫ I.blowupChart hU) (WD.ι ≫ dilatationι f I) he_range
    calc e.hom ≫ WD.ι ≫ dilatationToBase f I = (e.hom ≫ WD.ι ≫ dilatationι f I) ≫ p := by simp only [Category.assoc, dilatationToBase]; rfl
      _ = (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away πU) hπI ≫ I.blowupChart hU) ≫ p := by rw [hfac]
      _ = TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away πU) hπI ≫ (Proj.toSpecCoeff (reesAlgebra.grade IU) ≫ hU.fromSpec) := by rw [Category.assoc, I.blowupChart_blowupToBase hU]
      _ = Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ hU.fromSpec := by rw [← Category.assoc, TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra, TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
  have hfromSpec_f : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]; rfl
  have hOver_eq : e.hom ≫ WD.ι ≫ dilatationToBase f I ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A')) := by rw [← Category.assoc WD.ι, ← Category.assoc e.hom, he_comp, Category.assoc, hfromSpec_f, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hFT_A : Algebra.FiniteType R A := finiteType_sections_appLE U; have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A; have hFT_A' : Algebra.FiniteType R A' := Algebra.FiniteType.trans (S := A) hFT_A (finiteType_affineBlowup_of_fg IU _ (IsNoetherian.noetherian IU))
  have : Algebra.FinitePresentation R A' := Algebra.FinitePresentation.of_finiteType.mp inferInstance; have hLFP_WD : LocallyOfFinitePresentation (WD.ι ≫ (dilatationToBase f I ≫ f)) := inferInstance
  have hLFP_A' : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R A'))) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have hdef2 : (letI : D.Over (Spec (.of R)) := ⟨dilatationToBase f I ≫ f⟩; letI : LocallyOfFinitePresentation (D ↘ Spec (.of R)) := hLFP_D; neronDefect R D d aD) =
      (letI : (Spec (.of A')).Over (Spec (.of R)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap R A'))⟩; letI : LocallyOfFinitePresentation (Spec (.of A') ↘ Spec (.of R)) := hLFP_A'; neronDefect R (Spec (.of A')) d (aU ≫ e.inv)) := by
    have h2 := neronDefect_comp_isOpenImmersion_over ⟨WD.ι ≫ (dilatationToBase f I ≫ f)⟩ ⟨dilatationToBase f I ≫ f⟩ hLFP_WD hLFP_D WD.ι inferInstance rfl d aU
    have h3 := neronDefect_comp_isOpenImmersion_over ⟨Spec.map (CommRingCat.ofHom (algebraMap R A'))⟩ ⟨WD.ι ≫ (dilatationToBase f I ≫ f)⟩ hLFP_A' hLFP_WD e.hom inferInstance hOver_eq d (aU ≫ e.inv)
    rw [haU_fac] at h2; rw [Category.assoc, e.inv_hom_id, Category.comp_id] at h3; exact h2.trans h3
  obtain ⟨ψa, hψa, hker⟩ := appLE_hom_section_alg U a.val a.property haU; have hreg : IsLeftRegular (ψa πU) := by rw [hπU_eq, ψa.commutes]; exact mul_right_injective₀ hπ.ne_zero
  let : Algebra A R := ψa.toRingHom.toAlgebra; have : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r ↦ (ψa.commutes r).symm
  have hI_le_span : IU.map (algebraMap A R) ≤ Ideal.span {algebraMap A R πU} := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
    change ψa x ∈ Ideal.span {ψa πU}; rw [hπU_eq, ψa.commutes, Ideal.mem_span_singleton]
    have hx' : x ∈ RingHom.ker ((residue R).comp ψa.toRingHom) := hker ▸ vanishingIdeal_le_primeIdealOf Y U haU (hEY a haE) hx
    exact Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ (residue_eq_zero_iff (ψa x)).mp (by simpa using hx'))
  let φ' : A' →ₐ[A] R := IU.affineBlowupLift πU (Localization.Away πU) hI_le_span hreg; let φ'R : A' →ₐ[R] R := φ'.restrictScalars R
  have ha_Spec : a.val = Spec.map (CommRingCat.ofHom ψa.toRingHom) ≫ hU.fromSpec := by
    have hmem : (⊤ : (Spec (.of R)).Opens) ≤ a.val ⁻¹ᵁ U.1 := fun z _ ↦ ((specializes_closedPoint z).map a.val.continuous).mem_open U.1.isOpen haU
    rw [show CommRingCat.ofHom ψa.toRingHom = a.val.appLE U.1 ⊤ hmem ≫ (Scheme.ΓSpecIso (.of R)).hom from CommRingCat.hom_ext (RingHom.ext hψa), Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec a.val hU (isAffineOpen_top _) hmem, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  have haU_inv_fac : (aU ≫ e.inv) ≫ Spec.map (CommRingCat.ofHom (algebraMap A A')) = Spec.map (CommRingCat.ofHom ψa.toRingHom) := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, ← he_comp, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, haU_fac, haD, ha_Spec]
  let ψ' : A' →+* R := ((Scheme.ΓSpecIso (.of A')).inv ≫ (aU ≫ e.inv).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
  have hψ'_spec : Spec.map (CommRingCat.ofHom ψ') = aU ≫ e.inv := by rw [CommRingCat.ofHom_hom, Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_inv (.of A'), ← Scheme.isoSpec_Spec_hom (.of R), Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hψ'_ext : ∀ x : A, ψ' (algebraMap A A' x) = ψa x := fun x ↦ by
    have hspec : (Spec.map (CommRingCat.ofHom (algebraMap A A'))).appTop ≫ (aU ≫ e.inv).appTop = (Spec.map (CommRingCat.ofHom ψa.toRingHom)).appTop := by rw [← Scheme.Hom.comp_appTop, haU_inv_fac]
    have h1 := congrArg (fun k ↦ (Scheme.ΓSpecIso (.of A)).inv ≫ k ≫ (Scheme.ΓSpecIso (.of R)).hom) hspec; rw [← Category.assoc, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc, Category.assoc, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id] at h1; exact ConcreteCategory.congr_hom h1 x
  have hφ'_eq : aU ≫ e.inv = Spec.map (CommRingCat.ofHom φ'R.toRingHom) := by have halg : (⟨ψ', hψ'_ext⟩ : A' →ₐ[A] R) = φ' := Ideal.affineBlowup_algHom_ext hreg; rw [← hψ'_spec]; congr 2; exact congrArg AlgHom.toRingHom halg
  have hdef3 : (letI : (Spec (.of A')).Over (Spec (.of R)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap R A'))⟩; letI : LocallyOfFinitePresentation (Spec (.of A') ↘ Spec (.of R)) := hLFP_A'; neronDefect R (Spec (.of A')) d (aU ≫ e.inv)) =
      (letI : Algebra A' R := φ'R.toRingHom.toAlgebra; haveI : Module.Finite A' Ω[A'⁄R] := inferInstance; haveI : Module.Finite R (R ⊗[A'] Ω[A'⁄R]) := inferInstance; Module.length R (R ⧸ TauCeti.fittingIdeal R (R ⊗[A'] Ω[A'⁄R]) d)) := by
    rw [hφ'_eq]; exact congrArg (fun J : Ideal R ↦ Module.length R (R ⧸ J)) (@neronDefectIdeal_Spec_map_algHom R A' _ _ _ _ _ hFT_A' ⟨_⟩ hLFP_A' rfl d φ'R)
  obtain ⟨algkB, hstkB, hsm, hfree, hd_lt, hdense⟩ := hU_good; let := algkB; have := hstkB; have := hsm; have := hfree
  let E₀ : Set (A →ₐ[R] R) := { φ : A →ₐ[R] R | ∃ (b : E) (hbU : b.val.val (closedPoint R) ∈ U.1), ∀ f' : A, φ f' = (Scheme.ΓSpecIso (.of R)).hom (b.val.val.appLE U.1 ⊤ (fun z _ ↦ ((specializes_closedPoint z).map b.val.val.continuous).mem_open U.1.isOpen hbU) f') }
  have hE₀ : ∀ ψ ∈ E₀, ∀ x ∈ IU, π ∣ ψ x := by
    rintro ψ ⟨b, hbU, hψb⟩ x hx; obtain ⟨ψb, hψb', hkerb⟩ := appLE_hom_section_alg U b.val.val b.val.property hbU
    rw [show ψ = ψb from AlgHom.ext fun f' ↦ (hψb f').trans (hψb' f').symm]
    have hx' : x ∈ RingHom.ker ((residue R).comp ψb.toRingHom) := hkerb ▸ vanishingIdeal_le_primeIdealOf Y U hbU (hEY b.val b.property) hx
    exact Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ (residue_eq_zero_iff (ψb x)).mp (by simpa using hx'))
  have hdense₀ : ∀ a₀ : A, (∀ ψ ∈ E₀, π ∣ ψ a₀) → a₀ ∈ IU := fun a₀ ha₀ ↦ hdense π hπ a₀ fun b hbE hbU ↦ by obtain ⟨ψb, hψb, _⟩ := appLE_hom_section_alg U b.val b.property hbU; simpa only [← hψb a₀] using ha₀ ψb ⟨⟨b, hbE⟩, hbU, hψb⟩
  have hfitX := neronDefectIdeal_eq_fittingIdeal_kaehler d U a.val a.property haU ψa hψa
  have hlt := length_fittingIdeal_affineBlowup_lt hπ IU (hπU_eq ▸ hπI) d hd_lt E₀ hE₀ hdense₀ ψa ⟨⟨a, haE⟩, haU, hψa⟩ (by rwa [neronDefect, hfitX] at hpos) (by rwa [neronDefect, hfitX] at hne)
  exact lt_of_eq_of_lt (hdef1.trans (hdef2.trans hdef3)) (lt_of_lt_of_eq hlt (by rw [neronDefect, hfitX]))

end Lib.AlgebraicGeometry.Neron.Existence
