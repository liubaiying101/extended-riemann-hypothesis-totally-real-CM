module

public import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffFormMinHelpers
import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffFormMin
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.Reduced

/-! # Residue-Field Smoothness and Minimal-Order Open Isomorphisms (BLR §4.3) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace Order
open scoped CategoryTheory.MonObj

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence

private lemma exists_lift_of_isOpenImmersion {X Y Z : Scheme.{u}} (i : Z ⟶ Y) [IsOpenImmersion i] (f : X ⟶ Y) (hf : Set.range f ⊆ Set.range i) : ∃ g : X ⟶ Z, g ≫ i = f :=
  ⟨IsOpenImmersion.lift i f hf, IsOpenImmersion.lift_fac i f hf⟩

private lemma formallySmooth_of_essFiniteType_of_isGeometricallyReduced (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyReduced k K] : Algebra.FormallySmooth k K := by
  obtain ⟨s, hs, H⟩ := TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced k K
  have : Algebra.IsSeparable (↥(IntermediateField.adjoin k (Set.range ((↑) : s → K)))) K := by convert! H <;> simp
  exact .of_algebraicIndependent_of_isSeparable hs.1

private lemma essFiniteType_residueField_stalk {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] (z : X) (hz : (X ↘ Spec (.of R)) z = closedPoint R) :
    have : IsLocalHom (algebraMap R (X.presheaf.stalk z)) := isLocalHom_algebraMap_stalk_of_closedPoint hz
    let : Algebra (ResidueField R) (ResidueField (X.presheaf.stalk z)) := (ResidueField.map (algebraMap R (X.presheaf.stalk z))).toAlgebra
    Algebra.EssFiniteType (ResidueField R) (ResidueField (X.presheaf.stalk z)) := by
  have : IsLocalHom (algebraMap R (X.presheaf.stalk z)) := isLocalHom_algebraMap_stalk_of_closedPoint hz
  let : Algebra (ResidueField R) (ResidueField (X.presheaf.stalk z)) := (ResidueField.map (algebraMap R (X.presheaf.stalk z))).toAlgebra
  have htower : IsScalarTower R (ResidueField R) (ResidueField (X.presheaf.stalk z)) := IsScalarTower.of_algebraMap_eq fun r ↦ by change algebraMap (X.presheaf.stalk z) _ (algebraMap R (X.presheaf.stalk z) r) = ResidueField.map (algebraMap R (X.presheaf.stalk z)) (residue R r); rw [ResidueField.map_residue]; rfl
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial; let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (.op U)).hom.toAlgebra
  have : Algebra.FiniteType R Γ(X, U) := RingHom.finiteType_algebraMap.mp <| by show ((X.baseRingToStructurePresheaf R).app (.op U)).hom.FiniteType; rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; exact RingHom.finiteType_respectsIso.2 _ (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv ((X ↘ Spec (.of R)).finiteType_appLE (isAffineOpen_top _) hU le_top)
  let : Algebra Γ(X, U) (X.presheaf.stalk z) := TopCat.Presheaf.algebra_section_stalk _ ⟨z, hzU⟩; have : IsScalarTower R Γ(X, U) (X.presheaf.stalk z) := Scheme.isScalarTower_base_section_stalk R X ⟨z, hzU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk z) (hU.primeIdealOf ⟨z, hzU⟩).asIdeal := hU.isLocalization_stalk ⟨z, hzU⟩
  have : Algebra.EssFiniteType Γ(X, U) (X.presheaf.stalk z) := Algebra.EssFiniteType.of_isLocalization (X.presheaf.stalk z) (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl
  have : Algebra.EssFiniteType R (X.presheaf.stalk z) := Algebra.EssFiniteType.comp R Γ(X, U) _
  have : IsScalarTower R (X.presheaf.stalk z) (ResidueField (X.presheaf.stalk z)) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType R (ResidueField (X.presheaf.stalk z)) := Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom R (X.presheaf.stalk z) _) Ideal.Quotient.mk_surjective
  exact Algebra.EssFiniteType.of_comp R (ResidueField R) _

private lemma isGeometricallyReduced_stalk_of_smooth {k : Type u} [Field k]
    (Xs : Scheme.{u}) [Xs.Over (Spec (.of k))] [Smooth (Xs ↘ Spec (.of k))] (ηs : Xs) :
    Algebra.IsGeometricallyReduced k (Xs.presheaf.stalk ηs) := by
  obtain ⟨V, hV, hηsV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := ηs) trivial
  let : Algebra k Γ(Xs, V) := ((Xs.baseRingToStructurePresheaf k).app (.op V)).hom.toAlgebra
  have : Algebra.Smooth k Γ(Xs, V) := RingHom.smooth_algebraMap.mp <| by
    show ((Xs.baseRingToStructurePresheaf k).app (.op V)).hom.Smooth
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact RingHom.Smooth.respectsIso.2 _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
      ((Xs ↘ Spec (.of k)).smooth_appLE (isAffineOpen_top _) hV le_top)
  let : Algebra Γ(Xs, V) (Xs.presheaf.stalk ηs) := TopCat.Presheaf.algebra_section_stalk _ ⟨ηs, hηsV⟩
  have : IsScalarTower k Γ(Xs, V) (Xs.presheaf.stalk ηs) := Scheme.isScalarTower_base_section_stalk k Xs ⟨ηs, hηsV⟩
  have : IsLocalization.AtPrime (Xs.presheaf.stalk ηs) (hV.primeIdealOf ⟨ηs, hηsV⟩).asIdeal := hV.isLocalization_stalk ⟨ηs, hηsV⟩
  exact TauCeti.isGeometricallyReduced_of_isLocalization (hV.primeIdealOf ⟨ηs, hηsV⟩).asIdeal.primeCompl _

private lemma maximalIdeal_stalk_specialFiber_eq_bot {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
    {ηs : (TauCeti.specialFiber R (X ↘ Spec (.of R))).left}
    (hη₀ : IsGenericPointOfSpecialFiber (X ↘ Spec (.of R)) (TauCeti.specialFiberι R (X ↘ Spec (.of R)) ηs)) :
    maximalIdeal ((TauCeti.specialFiber R (X ↘ Spec (.of R))).left.presheaf.stalk ηs) = ⊥ := by
  let Xs := (TauCeti.specialFiber R (X ↘ Spec (.of R))).left
  let sf := TauCeti.specialFiberι R (X ↘ Spec (.of R))
  have : Smooth (TauCeti.specialFiber R (X ↘ Spec (.of R))).hom := by rw [TauCeti.specialFiber_hom]; infer_instance
  have : IsRegularLocalRing (Xs.presheaf.stalk ηs) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (TauCeti.specialFiber R (X ↘ Spec (.of R))).hom ηs
  obtain ⟨V, hV, hηsV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := ηs) trivial
  let : Algebra Γ(Xs, V) (Xs.presheaf.stalk ηs) := TopCat.Presheaf.algebra_section_stalk _ ⟨ηs, hηsV⟩
  have : IsLocalization.AtPrime (Xs.presheaf.stalk ηs) (hV.primeIdealOf ⟨ηs, hηsV⟩).asIdeal := hV.isLocalization_stalk ⟨ηs, hηsV⟩
  refine le_antisymm (fun x hx ↦ by_contra fun hx0 ↦ ?_) bot_le
  let p := hV.primeIdealOf ⟨ηs, hηsV⟩
  have : IsDomain (Xs.presheaf.stalk ηs) := inferInstance
  let qV : Spec Γ(Xs, V) := ⟨(⊥ : Ideal (Xs.presheaf.stalk ηs)).comap (Xs.presheaf.germ V ηs hηsV).hom, inferInstance⟩
  have hqV_le : qV.asIdeal ≤ p.asIdeal := fun r hr ↦ by_contra fun hrp ↦
    (IsLocalization.map_units (M := p.asIdeal.primeCompl) (Xs.presheaf.stalk ηs) ⟨r, hrp⟩).ne_zero (Ideal.mem_bot.mp hr)
  have hsp : hV.fromSpec qV ⤳ ηs :=
    (((PrimeSpectrum.le_iff_specializes qV p).mp hqV_le).map hV.fromSpec.continuous).trans
      (Specializes.of_eq (hV.fromSpec_primeIdealOf ⟨ηs, hηsV⟩))
  have heq : hV.fromSpec qV = ηs :=
    (TauCeti.isClosedImmersion_specialFiberι R _).isClosedEmbedding.injective
      (hη₀.2 _ (hsp.map sf.continuous) ((TauCeti.range_specialFiberι R _).le ⟨_, rfl⟩))
  have hqp : qV.asIdeal = p.asIdeal :=
    congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective (heq.trans (hV.fromSpec_primeIdealOf ⟨ηs, hηsV⟩).symm))
  have hbot_max : (⊥ : Ideal (Xs.presheaf.stalk ηs)) = maximalIdeal _ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal, ← hqp]
    exact le_antisymm bot_le (Ideal.map_le_iff_le_comap.mpr le_rfl)
  exact hx0 (Ideal.mem_bot.mp (hbot_max ▸ hx))

private lemma specialFiberι_stalkMap_algebraMap {R : Type u} [CommRing R] [IsLocalRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] (ηs : (TauCeti.specialFiber R (X ↘ Spec (.of R))).left) (r : R) :
    letI : (TauCeti.specialFiber R (X ↘ Spec (.of R))).left.Over (Spec (.of (ResidueField R))) :=
      ⟨(TauCeti.specialFiber R (X ↘ Spec (.of R))).hom⟩
    ((TauCeti.specialFiberι R (X ↘ Spec (.of R))).stalkMap ηs).hom
        (algebraMap R (X.presheaf.stalk (TauCeti.specialFiberι R (X ↘ Spec (.of R)) ηs)) r) =
      algebraMap (ResidueField R) ((TauCeti.specialFiber R (X ↘ Spec (.of R))).left.presheaf.stalk ηs) (residue R r) := by
  let Xs := (TauCeti.specialFiber R (X ↘ Spec (.of R))).left
  let sf := TauCeti.specialFiberι R (X ↘ Spec (.of R))
  let : Xs.Over (Spec (.of (ResidueField R))) := ⟨(TauCeti.specialFiber R (X ↘ Spec (.of R))).hom⟩
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk (sf ηs))) ≫ sf.stalkMap ηs) =
      Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)) ≫
        CommRingCat.ofHom (algebraMap (ResidueField R) (Xs.presheaf.stalk ηs))) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_comp_over (k := R) (X := X) (sf ηs),
      Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, TauCeti.specialFiberι_toBase R (X ↘ Spec (.of R)),
      ← Category.assoc (Xs.fromSpecStalk ηs), show (TauCeti.specialFiber R _).hom = Xs ↘ Spec (.of (ResidueField R)) from rfl,
      Scheme.fromSpecStalk_comp_over, ← Spec.map_comp]
  exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of (Xs.presheaf.stalk ηs) ↦ g.hom r) (Spec.map_inj.mp hspec)

private lemma isGeometricallyReduced_residueField_stalk_specialFiber {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] {η₀ : X} (hη₀ : IsGenericPointOfSpecialFiber (X ↘ Spec (.of R)) η₀)
    [Algebra (ResidueField R) (ResidueField (X.presheaf.stalk η₀))]
    (halg : ∀ r : R, algebraMap (ResidueField R) (ResidueField (X.presheaf.stalk η₀)) (residue R r) = residue _ (algebraMap R (X.presheaf.stalk η₀) r)) :
    Algebra.IsGeometricallyReduced (ResidueField R) (ResidueField (X.presheaf.stalk η₀)) := by
  let Xs := (TauCeti.specialFiber R (X ↘ Spec (.of R))).left
  let sf := TauCeti.specialFiberι R (X ↘ Spec (.of R))
  let : Xs.Over (Spec (.of (ResidueField R))) := ⟨(TauCeti.specialFiber R (X ↘ Spec (.of R))).hom⟩
  obtain ⟨ηs, rfl⟩ : η₀ ∈ Set.range sf := by rw [TauCeti.range_specialFiberι]; exact hη₀.1
  have : Smooth (Xs ↘ Spec (.of (ResidueField R))) := by change Smooth (TauCeti.specialFiber R _).hom; rw [TauCeti.specialFiber_hom]; infer_instance
  have : Algebra.IsGeometricallyReduced (ResidueField R) (Xs.presheaf.stalk ηs) := isGeometricallyReduced_stalk_of_smooth Xs ηs
  have hmax : maximalIdeal (Xs.presheaf.stalk ηs) = ⊥ := maximalIdeal_stalk_specialFiber_eq_bot X hη₀
  let φ₁ := (sf.stalkMap ηs).hom
  have : IsLocalHom φ₁ := inferInstance
  have hker₁ : maximalIdeal (X.presheaf.stalk (sf ηs)) ≤ RingHom.ker φ₁ := fun a ha ↦
    Ideal.mem_bot.mp <| hmax ▸ (mem_maximalIdeal (φ₁ a)).mpr fun hu ↦ (mem_maximalIdeal a).mp ha (isUnit_of_map_unit φ₁ a hu)
  let φ₁_res : ResidueField (X.presheaf.stalk (sf ηs)) →+* Xs.presheaf.stalk ηs := Ideal.Quotient.lift (maximalIdeal _) φ₁ hker₁
  let ψ₁ : ResidueField (X.presheaf.stalk (sf ηs)) →ₐ[ResidueField R] Xs.presheaf.stalk ηs :=
    { __ := φ₁_res
      commutes' := fun x ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective x
        rw [halg r]
        exact specialFiberι_stalkMap_algebraMap X ηs r }
  exact .of_injective ψ₁ (RingHom.injective ψ₁.toRingHom)

/-- **Theorem 2:** For `f : M₁.W ⟶ M₂.W` over `Spec R` and a generic point `η₁` of `M₁.W_s`, `κ(f η₁)` is formally smooth over `κ(R)` (without `PerfectField`). -/
theorem formallySmooth_residueField_of_smooth_map {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (M₁ M₂ : SmoothGenericModel R K A) (f : M₁.W ⟶ M₂.W) [hf_over : f.IsOver (Spec (.of R))] {η₁ : M₁.W} (hη₁ : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η₁) :
    have : IsLocalHom (algebraMap R (M₂.W.presheaf.stalk (f η₁))) := isLocalHom_algebraMap_stalk_of_closedPoint (by rw [← Scheme.Hom.comp_apply, hf_over.comp_over]; exact hη₁.1)
    letI : Algebra (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁))) := (ResidueField.map (algebraMap R (M₂.W.presheaf.stalk (f η₁)))).toAlgebra
    Algebra.FormallySmooth (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁))) := by
  have hz : (M₂.W ↘ Spec (.of R)) (f η₁) = closedPoint R := by rw [← Scheme.Hom.comp_apply, hf_over.comp_over]; exact hη₁.1
  have : IsLocalHom (algebraMap R (M₂.W.presheaf.stalk (f η₁))) := isLocalHom_algebraMap_stalk_of_closedPoint hz; have : IsLocalHom (algebraMap R (M₁.W.presheaf.stalk η₁)) := isLocalHom_algebraMap_stalk_of_closedPoint hη₁.1
  let : Algebra (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁))) := (ResidueField.map (algebraMap R (M₂.W.presheaf.stalk (f η₁)))).toAlgebra; let : Algebra (ResidueField R) (ResidueField (M₁.W.presheaf.stalk η₁)) := (ResidueField.map (algebraMap R (M₁.W.presheaf.stalk η₁))).toAlgebra
  have : Algebra.EssFiniteType (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁))) := essFiniteType_residueField_stalk M₂.W (f η₁) hz
  have : Algebra.IsGeometricallyReduced (ResidueField R) (ResidueField (M₁.W.presheaf.stalk η₁)) := isGeometricallyReduced_residueField_stalk_specialFiber M₁.W hη₁ fun r ↦ ResidueField.map_residue (algebraMap R _) r
  let ψ₂ : ResidueField (M₂.W.presheaf.stalk (f η₁)) →ₐ[ResidueField R] ResidueField (M₁.W.presheaf.stalk η₁) := { __ := ResidueField.map (f.stalkMap η₁).hom, commutes' := fun x ↦ by obtain ⟨r, rfl⟩ := residue_surjective x; change ResidueField.map (f.stalkMap η₁).hom (residue _ (algebraMap R _ r)) = residue _ (algebraMap R _ r); rw [ResidueField.map_residue, f.stalkMap_algebraMap R η₁] }
  have : Algebra.IsGeometricallyReduced (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁))) := .of_injective ψ₂ ψ₂.injective
  exact formallySmooth_of_essFiniteType_of_isGeometricallyReduced (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁)))

private lemma ringEquiv_of_isLocalHom_dvr {O₁ F₁ O₂ F₂ : Type*} [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁] [Field F₁] [Algebra O₁ F₁] [IsFractionRing O₁ F₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂] [Field F₂] [Algebra O₂ F₂] [IsFractionRing O₂ F₂] (φ : O₂ →+* O₁) [IsLocalHom φ] (eF : F₂ ≃+* F₁) (hcomm : ∀ a : O₂, eF (algebraMap O₂ F₂ a) = algebraMap O₁ F₁ (φ a)) : Function.Bijective φ := by
  refine ⟨fun a b hab ↦ IsFractionRing.injective O₂ F₂ (eF.injective (by rw [hcomm, hcomm, hab])), fun y ↦ ?_⟩; by_cases hy : y = 0; · exact ⟨0, hy ▸ map_zero φ⟩
  let x : F₂ := eF.symm (algebraMap O₁ F₁ y); rcases ValuationRing.isInteger_or_isInteger (R := O₂) x with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨a, IsFractionRing.injective O₁ F₁ (by rw [← hcomm, ha, eF.apply_symm_apply])⟩
  · have hxy : x ≠ 0 := fun hx0 ↦ hy (IsFractionRing.injective O₁ F₁ (by simpa [x, map_zero] using congrArg eF hx0))
    have hmul : φ b * y = 1 := IsFractionRing.injective O₁ F₁ (by rw [map_mul, map_one, ← hcomm, hb, ← eF.apply_symm_apply (algebraMap O₁ F₁ y), ← eF.map_mul, inv_mul_cancel₀ hxy, map_one])
    rcases isUnit_of_map_unit φ b (isUnit_iff_exists_inv.mpr ⟨y, hmul⟩) with ⟨u, rfl⟩; refine ⟨(u⁻¹ : O₂ˣ), IsFractionRing.injective O₁ F₁ ?_⟩
    rw [← hcomm, ← eF.apply_symm_apply (algebraMap O₁ F₁ y)]; congr 1; apply mul_left_cancel₀ (inv_ne_zero hxy); rw [inv_mul_cancel₀ hxy, ← hb, ← map_mul]; change algebraMap O₂ F₂ ↑(u * u⁻¹) = 1; rw [mul_inv_cancel, Units.val_one, map_one]

/-- **Theorem 3:** Minimal-order `R`-morphisms matching a translation generically send `η₁` to a special-fibre generic point and induce an isomorphism of open neighbourhoods `U ≅ V`. -/
theorem exists_openIso_at_genericPoint_of_diffFormOrder_le {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (M₁ M₂ : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (f : M₁.W ⟶ M₂.W) [hf_over : f.IsOver (Spec (.of R))] (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
    (hf : ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk (M₁.W ↘ Spec (.of R)) ⟶ Over.mk (M₂.W ↘ Spec (.of R)))).left ≫ M₂.genericIso.hom.left ≫ M₂.U.ι = M₁.genericIso.hom.left ≫ M₁.U.ι ≫ (TauCeti.leftTranslation a).hom.left)
    {η₁ : M₁.W} (hη₁ : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η₁) (k : ℤ) (hk : ∀ (η₂ : M₂.W) (hη₂ : IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) η₂), k ≤ diffFormOrder M₂ ω η₂ hη₂) (hle : diffFormOrder M₁ ω η₁ hη₁ ≤ k) :
    IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) (f η₁) ∧ ∃ (U : M₁.W.Opens) (V : M₂.W.Opens), η₁ ∈ U ∧ f η₁ ∈ V ∧ ∃ e : U.toScheme ≅ V.toScheme, e.hom ≫ V.ι = U.ι ≫ f := by
  have hdom : IsDominant f := isDominant_of_genericFiber_eq_leftTranslation M₁ M₂ f a hf; have hω := mapSemilinear_transportInvariantBasis_of_genericFiber_eq M₁ M₂ ω f a hf
  obtain ⟨hη₂, -⟩ := isGenericPointOfSpecialFiber_and_isUnit_det_of_diffFormOrder_le M₁ M₂ ω f hω hη₁ (M₁.stalkKaehlerBasis η₁) (M₂.stalkKaehlerBasis (f η₁)) k (fun η₂ hη₂ _ ↦ hk η₂ hη₂) hle (formallySmooth_residueField_of_smooth_map M₁ M₂ f hη₁)
  have : IsDiscreteValuationRing (M₁.W.presheaf.stalk η₁) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη₁; have : IsDiscreteValuationRing (M₂.W.presheaf.stalk (f η₁)) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη₂
  have : IsIso f.functionFieldMap := by
    have : IsOpenImmersion (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _; have : IsOpenImmersion (TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
    have : IsIntegral M₁.U.toScheme := M₁.isIntegral_U; have : IsIntegral M₂.U.toScheme := M₂.isIntegral_U
    have : IrreducibleSpace (TauCeti.genericFiber R K (M₁.W ↘ Spec (.of R))).left := M₁.genericIso.inv.left.homeomorph.irreducibleSpace_iff.mp (inferInstanceAs (IrreducibleSpace M₁.U.toScheme))
    have : IrreducibleSpace (TauCeti.genericFiber R K (M₂.W ↘ Spec (.of R))).left := M₂.genericIso.inv.left.homeomorph.irreducibleSpace_iff.mp (inferInstanceAs (IrreducibleSpace M₂.U.toScheme))
    let j₁ := M₁.genericIso.hom.left ≫ M₁.U.ι; let j₂ := M₂.genericIso.hom.left ≫ M₂.U.ι; have : IsDominant j₁ := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty j₁; have : IsDominant j₂ := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty j₂
    let fK : (TauCeti.genericFiber R K (M₁.W ↘ Spec (.of R))).left ⟶ (TauCeti.genericFiber R K (M₂.W ↘ Spec (.of R))).left := ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk (M₁.W ↘ Spec (.of R)) ⟶ Over.mk (M₂.W ↘ Spec (.of R)))).left
    have : IsDominant fK := ⟨by rw [DenseRange, dense_iff_inter_open]; intro O hO ⟨y₀, hy₀⟩; have hdom' : IsDominant (fK ≫ j₂) := hf ▸ inferInstance; obtain ⟨_, ⟨x, hxO, rfl⟩, z, hz⟩ := hdom'.denseRange.inter_open_nonempty _ (j₂.isOpenEmbedding.isOpenMap _ hO) ⟨j₂ y₀, y₀, hy₀, rfl⟩; exact ⟨x, hxO, z, j₂.isOpenEmbedding.injective ((Scheme.Hom.comp_apply _ j₂ z).symm.trans hz)⟩⟩
    have hff₁ : j₂.functionFieldMap ≫ fK.functionFieldMap = (TauCeti.leftTranslation a).hom.left.functionFieldMap ≫ j₁.functionFieldMap := by rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; exact functionFieldMap_congr hf
    have hff₂ : (TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R))).functionFieldMap ≫ fK.functionFieldMap = f.functionFieldMap ≫ (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap := by rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; exact functionFieldMap_congr (pullback.lift_fst ..)
    have : IsIso fK.functionFieldMap := by have : IsIso (j₂.functionFieldMap ≫ fK.functionFieldMap) := hff₁ ▸ inferInstance; exact IsIso.of_isIso_comp_left j₂.functionFieldMap fK.functionFieldMap
    have : IsIso (f.functionFieldMap ≫ (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap) := hff₂ ▸ inferInstance; exact IsIso.of_isIso_comp_right f.functionFieldMap (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap
  have : IsIso (f.stalkMap η₁) := (ConcreteCategory.isIso_iff_bijective (f.stalkMap η₁)).mpr <| ringEquiv_of_isLocalHom_dvr (f.stalkMap η₁).hom (asIso f.functionFieldMap).commRingCatIsoToRingEquiv (fun x ↦ f.functionFieldMap_algebraMap_stalk η₁ x)
  have : LocallyOfFiniteType (f ≫ (M₂.W ↘ Spec (.of R))) := hf_over.comp_over.symm ▸ inferInstance; have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (M₂.W ↘ Spec (.of R))
  let φ : Spec (M₂.W.presheaf.stalk (f η₁)) ⟶ M₁.W := Spec.map (inv (f.stalkMap η₁)) ≫ M₁.W.fromSpecStalk η₁
  have hφ : φ ≫ f = M₂.W.fromSpecStalk (f η₁) ≫ 𝟙 M₂.W := by rw [Category.comp_id, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  obtain ⟨V₀, hV₀, g₀, hg₀_sp, hg₀_f⟩ := spread_out_of_isGermInjective' (𝟙 M₂.W) f φ hφ; rw [Category.comp_id] at hg₀_f; let U₀ : M₁.W.Opens := f ⁻¹ᵁ V₀; have hU₀ : η₁ ∈ U₀ := hV₀; let f₀ : U₀.toScheme ⟶ V₀.toScheme := f ∣_ V₀; let x₀ : U₀.toScheme := ⟨η₁, hU₀⟩
  have hfg_sp : U₀.toScheme.fromSpecStalk x₀ ≫ (f₀ ≫ g₀) = U₀.toScheme.fromSpecStalk x₀ ≫ U₀.ι := by
    have hsp : U₀.fromSpecStalkOfMem η₁ hU₀ ≫ f₀ = Spec.map (f.stalkMap η₁) ≫ V₀.fromSpecStalkOfMem (f η₁) hV₀ := by rw [← cancel_mono V₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have hsp2 : U₀.fromSpecStalkOfMem η₁ hU₀ ≫ f₀ ≫ g₀ = U₀.fromSpecStalkOfMem η₁ hU₀ ≫ U₀.ι := by rw [← Category.assoc, hsp, Category.assoc, ← hg₀_sp]; dsimp only [φ]; rw [← Spec.map_comp_assoc, IsIso.inv_hom_id, Spec.map_id, Category.id_comp, Scheme.Opens.fromSpecStalkOfMem_ι]
    let hU₀' : U₀.ι x₀ ∈ U₀ := hU₀
    have hsp3 : U₀.fromSpecStalkOfMem (U₀.ι x₀) hU₀' ≫ f₀ ≫ g₀ = U₀.fromSpecStalkOfMem (U₀.ι x₀) hU₀' ≫ U₀.ι := hsp2
    have hfrom : U₀.toScheme.fromSpecStalk x₀ = Spec.map (U₀.ι.stalkMap x₀) ≫ U₀.fromSpecStalkOfMem (U₀.ι x₀) hU₀' := by rw [← cancel_mono U₀.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, ← Scheme.SpecMap_stalkMap_fromSpecStalk]
    rw [hfrom, Category.assoc (Spec.map (U₀.ι.stalkMap x₀)), Category.assoc (Spec.map (U₀.ι.stalkMap x₀)), hsp3]
  have : IsLocallyNoetherian U₀.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U₀.ι ≫ (M₁.W ↘ Spec (.of R))); have : U₀.toScheme.IsGermInjectiveAt x₀ := (isGermInjectiveAt_iff_of_isOpenImmersion (f := U₀.ι)).mp inferInstance
  obtain ⟨U₁, hU₁, hU₁_eq⟩ := spread_out_unique_of_isGermInjective' (f₀ ≫ g₀) U₀.ι hfg_sp; let U : M₁.W.Opens := U₀.ι ''ᵁ U₁; let V' : V₀.toScheme.Opens := g₀ ⁻¹ᵁ U; let V : M₂.W.Opens := V₀.ι ''ᵁ V'
  have : IsLocalHom (inv (f.stalkMap η₁)).hom := ⟨fun a ha ↦ by have h := ha.map (f.stalkMap η₁).hom; rwa [show (f.stalkMap η₁).hom ((inv (f.stalkMap η₁)).hom a) = a from congrArg (fun g : M₁.W.presheaf.stalk η₁ ⟶ M₁.W.presheaf.stalk η₁ ↦ g.hom a) (IsIso.inv_hom_id (f.stalkMap η₁))] at h⟩
  have hg₀_pt : g₀ ⟨f η₁, hV₀⟩ = η₁ := by
    let c : Spec (M₂.W.presheaf.stalk (f η₁)) := closedPoint _
    have hptV : V₀.fromSpecStalkOfMem (f η₁) hV₀ c = ⟨f η₁, hV₀⟩ := V₀.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply _ _ c, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]; rfl)
    have h := congrArg (· c) hg₀_sp; dsimp only [φ] at h
    rw [Scheme.Hom.comp_apply _ _ c, Scheme.Hom.comp_apply _ _ c, hptV, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint] at h; exact h.symm
  obtain ⟨u, hu⟩ := exists_lift_of_isOpenImmersion V.ι (U.ι ≫ f) fun _ ⟨x, hx⟩ ↦ by
    rw [← hx, Scheme.Opens.range_ι]; obtain ⟨x₀', hx₁, hx₀⟩ := x.2; let xu₁ : U₁.toScheme := ⟨x₀', hx₁⟩
    have h1 : g₀ (f₀ x₀') = U₀.ι x₀' := by have h := congrArg (· xu₁) hU₁_eq; rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h; exact h
    have h2 : (U.ι ≫ f) x = V₀.ι (f₀ x₀') := by have hx' : U.ι x = U₀.ι x₀' := hx₀.symm; rw [Scheme.Hom.comp_apply, hx', ← Scheme.Hom.comp_apply U₀.ι f x₀', ← morphismRestrict_ι f V₀, Scheme.Hom.comp_apply]
    exact ⟨f₀ x₀', ⟨x₀', hx₁, h1.symm⟩, h2.symm⟩
  obtain ⟨v, hv⟩ := exists_lift_of_isOpenImmersion U.ι ((V₀.ι.isoImage V').inv ≫ V'.ι ≫ g₀) fun _ ⟨y, hy⟩ ↦ by rw [← hy, Scheme.Opens.range_ι]; exact ((V₀.ι.isoImage V').inv y).2
  refine ⟨hη₂, U, V, ⟨x₀, hU₁, rfl⟩, ⟨⟨f η₁, hV₀⟩, ⟨x₀, hU₁, by change U₀.ι x₀ = g₀ ⟨f η₁, hV₀⟩; exact hg₀_pt.symm⟩, rfl⟩, ⟨u, v, ?_, ?_⟩, hu⟩
  · rw [← cancel_mono U.ι, Category.assoc, hv, Category.id_comp]; have hu_V' : u ≫ (V₀.ι.isoImage V').inv ≫ V'.ι = (U₀.ι.isoImage U₁).inv ≫ U₁.ι ≫ f₀ := by rw [← cancel_mono V₀.ι, Category.assoc, Category.assoc, Scheme.Hom.isoImage_inv_ι, hu, Category.assoc, Category.assoc U₁.ι, morphismRestrict_ι, Scheme.Hom.isoImage_inv_ι_assoc]
    calc u ≫ (V₀.ι.isoImage V').inv ≫ V'.ι ≫ g₀ = (U₀.ι.isoImage U₁).inv ≫ U₁.ι ≫ f₀ ≫ g₀ := by simpa only [Category.assoc] using congrArg (· ≫ g₀) hu_V'
      _ = (U₀.ι.isoImage U₁).inv ≫ U₁.ι ≫ U₀.ι := by rw [hU₁_eq]
      _ = U.ι := Scheme.Hom.isoImage_inv_ι U₀.ι U₁
  · rw [← cancel_mono V.ι, Category.assoc, hu, Category.id_comp, ← Category.assoc v, hv, Category.assoc, Category.assoc, hg₀_f]; exact Scheme.Hom.isoImage_inv_ι V₀.ι V'

end Lib.AlgebraicGeometry.Neron.Existence
