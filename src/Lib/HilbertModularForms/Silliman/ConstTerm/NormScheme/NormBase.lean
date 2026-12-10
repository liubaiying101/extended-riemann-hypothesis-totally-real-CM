module

public import Lib.HilbertModularForms.Geometry.Engine.NormalizationCompact
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitNormalCover
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Finite
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.RingTheory.UniversallyJapanese
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Generic Relative Normalization in a Finite Extension of the Function Field (`NormBase`)

For ANY integral scheme `Z : Scheme.{0}` and ANY finite field extension `L` of `Z.functionField`:
1. `normSrc Z L : Spec (.of L) ⟶ Z`, `normScheme Z L : Scheme.{0}`, and
   `normToBase Z L : normScheme Z L ⟶ Z`.
2. Unconditional `IsNormalScheme`, `AlgebraicGeometry.IsIntegral`, `IsReduced`, `IsDominant`,
   `IsIntegralHom`, `IsFinite` (over any universally Japanese base), `IsLocallyNoetherian`,
   `IsProper`, and `Flat` (over any Dedekind domain).
3. Canonical `Z.functionField`-algebra equivalence
   `normFunctionFieldEquiv Z L : (normScheme Z L).functionField ≃ₐ[Z.functionField] L`
   compatible with `toNormalization`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme

section GenericNormalization

variable (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z]
  (L : Type) [Field L] [Algebra Z.functionField L]

/-- Generic-point morphism `Spec L ⟶ Spec K(Z) ⟶ Z`. -/
abbrev normSrc : Spec (.of L) ⟶ Z :=
  Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫ Z.fromSpecStalk (genericPoint Z)

instance isAffineHom_normSrc : IsAffineHom (normSrc Z L) := by
  have : IsAffineHom (Z.fromSpecStalk (genericPoint Z)) :=
    isAffineHom_fromSpecStalk_genericPoint Z
  dsimp only [normSrc]
  infer_instance

instance isDominant_normSrc : IsDominant (normSrc Z L) := by
  have h1 : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by simp [(RingHom.injective_iff_ker_eq_bot _).mp (algebraMap Z.functionField L).injective])⟩
  have h2 : IsDominant (Z.fromSpecStalk (genericPoint Z)) := isDominant_fromSpecStalk_genericPoint
  dsimp only [normSrc]
  exact (IsDominant.comp_iff _ _).mpr inferInstance

/-- Relative normalization of `Z` in the finite field extension `L / K(Z)`. -/
abbrev normScheme : Scheme.{0} :=
  (normSrc Z L).normalization

/-- Canonical normalization morphism `normScheme Z L ⟶ Z`. -/
abbrev normToBase : normScheme Z L ⟶ Z :=
  (normSrc Z L).fromNormalization

instance isNormalScheme_normScheme : IsNormalScheme (normScheme Z L) := by
  have : IsNormalScheme (Spec (.of L)) := isNormalScheme_Spec_of_field L
  exact Scheme.Hom.isNormalScheme_normalization (normSrc Z L)

instance isIntegral_normScheme : AlgebraicGeometry.IsIntegral (normScheme Z L) :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral (normSrc Z L).normalization)

instance isReduced_normScheme : IsReduced (normScheme Z L) :=
  IsNormalScheme.isReduced (normScheme Z L)

instance isDominant_normToBase : IsDominant (normToBase Z L) :=
  Scheme.Hom.isDominant_fromNormalization (normSrc Z L)

instance isIntegralHom_normToBase : IsIntegralHom (normToBase Z L) :=
  inferInstanceAs (IsIntegralHom (normSrc Z L).fromNormalization)

theorem isFinite_normToBase [FiniteDimensional Z.functionField L]
    {O : Type} [CommRing O] [TauCeti.Ring.IsUniversallyJapanese O]
    (sZ : Z ⟶ Spec (.of O)) [LocallyOfFiniteType sZ] :
    IsFinite (normToBase Z L) :=
  isFinite_fromNormalization_of_locallyOfFiniteType sZ L

theorem isLocallyNoetherian_normScheme [IsLocallyNoetherian Z] [IsFinite (normToBase Z L)] :
    IsLocallyNoetherian (normScheme Z L) :=
  LocallyOfFiniteType.isLocallyNoetherian (normToBase Z L)

theorem isProper_normBase {S : Scheme.{0}} (sZ : Z ⟶ S) [IsProper sZ] [IsFinite (normToBase Z L)] :
    IsProper (normToBase Z L ≫ sZ) :=
  MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

end GenericNormalization

section FlatOverDedekind

private theorem stalk_Spec_dedekind_isDomain_and_valuationRing (O : Type) [CommRing O]
    [IsDedekindDomain O] (y : Spec (.of O)) :
    IsDomain ((Spec (.of O)).presheaf.stalk y) ∧ ValuationRing ((Spec (.of O)).presheaf.stalk y) := by
  let U : (Spec (.of O)).Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top (Spec (.of O))
  have hy : y ∈ U := trivial
  have _ := hU.isLocalization_stalk ⟨y, hy⟩
  let R := Γ(Spec (.of O), U)
  let p := (hU.primeIdealOf ⟨y, hy⟩).asIdeal
  let eO : O ≃+* R := (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv
  let pO : Ideal O := p.comap eO.toRingHom
  have _ : pO.IsPrime := Ideal.IsPrime.comap _
  have heq : pO.primeCompl.map eO.toRingHom = p.primeCompl := by
    ext x
    refine ⟨fun ⟨a, ha, hax⟩ hx ↦ ha (by show eO.toRingHom a ∈ p; rw [hax]; exact hx),
      fun hx ↦ ⟨eO.symm x, fun h ↦ hx (by simpa [pO] using h), eO.apply_symm_apply x⟩⟩
  let _ := (Spec (.of O)).presheaf.algebra_section_stalk ⟨y, hy⟩
  let e_loc : Localization.AtPrime pO ≃+* ((Spec (.of O)).presheaf.stalk y) :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime pO)
      ((Spec (.of O)).presheaf.stalk y) eO heq
  have _ : IsDomain (Localization.AtPrime pO) :=
    IsLocalization.isDomain_localization pO.primeCompl_le_nonZeroDivisors
  have hval_loc : ValuationRing (Localization.AtPrime pO) := by
    by_cases hp0 : pO = ⊥
    · rw [ValuationRing.iff_dvd_total]
      refine ⟨fun a b ↦ ?_⟩
      by_cases ha : a = 0
      · exact Or.inr ⟨0, by simp [ha]⟩
      · rcases IsLocalization.mk'_surjective pO.primeCompl a with ⟨⟨r, s⟩, hsr⟩
        dsimp only at hsr
        have hr0 : r ≠ 0 := fun h0 ↦ ha (by rw [← hsr, h0, IsLocalization.mk'_zero])
        have hrp : r ∈ pO.primeCompl := fun hr ↦ hr0 (by simpa [hp0] using hr)
        have hu_r : IsUnit (algebraMap O (Localization.AtPrime pO) r) :=
          IsLocalization.map_units _ ⟨r, hrp⟩
        have hs_unit : IsUnit (IsLocalization.mk' (Localization.AtPrime pO) (1 : O) s) :=
          IsUnit.of_mul_eq_one (algebraMap O (Localization.AtPrime pO) s.1)
            ((IsLocalization.mk'_spec (Localization.AtPrime pO) (1 : O) s).trans (map_one _))
        have ha_unit : IsUnit a := by
          rw [← hsr, IsLocalization.mk'_eq_mul_mk'_one]
          exact hu_r.mul hs_unit
        exact Or.inl ha_unit.dvd
    · have : IsDiscreteValuationRing (Localization.AtPrime pO) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hp0 _
      exact inferInstance
  have hdom : IsDomain ((Spec (.of O)).presheaf.stalk y) :=
    e_loc.symm.toMulEquiv.isDomain (Localization.AtPrime pO)
  have hval : ValuationRing ((Spec (.of O)).presheaf.stalk y) := by
    rw [ValuationRing.iff_dvd_total]
    refine ⟨fun a b ↦ ?_⟩
    rcases (ValuationRing.iff_dvd_total.mp hval_loc).total (e_loc.symm a) (e_loc.symm b) with h | h
    · exact Or.inl (by simpa using map_dvd e_loc.toRingHom h)
    · exact Or.inr (by simpa using map_dvd e_loc.toRingHom h)
  exact ⟨hdom, hval⟩

/-- Any dominant morphism from an integral scheme to the spectrum of a Dedekind domain is flat. -/
theorem flat_of_isDominant_over_dedekind {O : Type} [CommRing O] [IsDedekindDomain O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (sY : Y ⟶ Spec (.of O)) [IsDominant sY] : Flat sY := by
  have _ : ∀ y : Spec (.of O), IsDomain ((Spec (.of O)).presheaf.stalk y) := fun y ↦
    (stalk_Spec_dedekind_isDomain_and_valuationRing O y).1
  have _ : ∀ y : Spec (.of O), ValuationRing ((Spec (.of O)).presheaf.stalk y) := fun y ↦
    (stalk_Spec_dedekind_isDomain_and_valuationRing O y).2
  exact AlgebraicGeometry.Scheme.Hom.flat_of_isDominant_of_valuationRing sY

end FlatOverDedekind

section FunctionFieldIdentification

variable (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z]
  (L : Type) [Field L] [Algebra Z.functionField L]

/-- Canonical ring map `(normScheme Z L).functionField ⟶ CommRingCat.of L` induced by
`toNormalization : Spec L ⟶ normScheme Z L`. -/
def normFunctionFieldHom : (normScheme Z L).functionField ⟶ CommRingCat.of L :=
  have hdom : IsDominant (normSrc Z L).toNormalization := inferInstance
  have hgen : (normSrc Z L).toNormalization (IsLocalRing.closedPoint L) =
      genericPoint (normScheme Z L) := by
    have hpt : (IsLocalRing.closedPoint L : Spec (.of L)) = genericPoint (Spec (.of L)) :=
      @Subsingleton.elim (PrimeSpectrum L) inferInstance _ _
    rw [hpt]; exact (normSrc Z L).toNormalization.genericPoint_eq_of_isDominant
  (normScheme Z L).presheaf.stalkSpecializes (specializes_of_eq hgen) ≫
    Scheme.stalkClosedPointTo (normSrc Z L).toNormalization

theorem specMap_normFunctionFieldHom_comp_fromSpecStalk :
    Spec.map (normFunctionFieldHom Z L) ≫
        (normScheme Z L).fromSpecStalk (genericPoint (normScheme Z L)) =
      (normSrc Z L).toNormalization := by
  have hgen : (normSrc Z L).toNormalization (IsLocalRing.closedPoint L) =
      genericPoint (normScheme Z L) := by
    have hpt : (IsLocalRing.closedPoint L : Spec (.of L)) = genericPoint (Spec (.of L)) :=
      @Subsingleton.elim (PrimeSpectrum L) inferInstance _ _
    rw [hpt]; exact (normSrc Z L).toNormalization.genericPoint_eq_of_isDominant
  dsimp only [normFunctionFieldHom, Scheme.stalkClosedPointTo]
  rw [Spec.map_comp_assoc, Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    show Spec.map ((normSrc Z L).toNormalization.stalkMap (IsLocalRing.closedPoint L)) ≫
        (normScheme Z L).fromSpecStalk ((normSrc Z L).toNormalization (IsLocalRing.closedPoint L)) =
      (Spec (.of L)).fromSpecStalk (IsLocalRing.closedPoint L) ≫ (normSrc Z L).toNormalization from
      Scheme.SpecMap_stalkMap_fromSpecStalk (normSrc Z L).toNormalization,
    ← Spec_stalkClosedPointIso, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp]

theorem normFunctionFieldHom_app_germ {W : Z.Opens} (hW : IsAffineOpen W)
    (hηW : genericPoint Z ∈ W) :
    let f := normSrc Z L
    let W_Y := normToBase Z L ⁻¹ᵁ W
    have hηY : genericPoint (normScheme Z L) ∈ W_Y := by
      change normToBase Z L (genericPoint (normScheme Z L)) ∈ W
      rwa [(normToBase Z L).genericPoint_eq_of_isDominant]
    letI : Nonempty W := ⟨⟨genericPoint Z, hηW⟩⟩
    letI : Nonempty W_Y := ⟨⟨genericPoint (normScheme Z L), hηY⟩⟩
    letI := (f.app W).hom.toAlgebra
    letI : Algebra Γ(Z, W) L :=
      ((algebraMap Z.functionField L).comp (Z.germToFunctionField W).hom).toAlgebra
    haveI : IsScalarTower Γ(Z, W) Z.functionField L := .of_algebraMap_eq' rfl
    ∀ s : Γ(normScheme Z L, W_Y),
      TauCeti.AlgebraicGeometry.Scheme.algEquivAppPreimageSpecExtension L (U := W)
        ((normFunctionFieldHom Z L).hom ((normScheme Z L).germToFunctionField W_Y s)) =
      ((f.normalizationObjIso hW).hom s).val := by
  intro f W_Y hηY s
  have _ : Nonempty W := ⟨⟨genericPoint Z, hηW⟩⟩
  have _ : Nonempty W_Y := ⟨⟨genericPoint (normScheme Z L), hηY⟩⟩
  let _ := (f.app W).hom.toAlgebra
  let _ : Algebra Γ(Z, W) L :=
    ((algebraMap Z.functionField L).comp (Z.germToFunctionField W).hom).toAlgebra
  have _ : IsScalarTower Γ(Z, W) Z.functionField L := .of_algebraMap_eq' rfl
  have hfac := specMap_normFunctionFieldHom_comp_fromSpecStalk Z L
  have hle : f ⁻¹ᵁ W ≤ f.toNormalization ⁻¹ᵁ W_Y := by
    change f ⁻¹ᵁ W ≤ f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ W
    rw [← Scheme.Hom.comp_preimage, f.toNormalization_fromNormalization]
  have happ : f.toNormalization.appLE W_Y (f ⁻¹ᵁ W) hle =
      (normScheme Z L).germToFunctionField W_Y ≫
        normFunctionFieldHom Z L ≫
        (Scheme.ΓSpecIso (.of L)).inv ≫
        (Spec (.of L)).presheaf.map (homOfLE (le_top : f ⁻¹ᵁ W ≤ ⊤)).op := by
    have hnat : (Scheme.ΓSpecIso (normScheme Z L).functionField).inv ≫
        (Spec.map (normFunctionFieldHom Z L)).app ⊤ =
        normFunctionFieldHom Z L ≫ (Scheme.ΓSpecIso (.of L)).inv :=
      (Scheme.ΓSpecIso_inv_naturality _).symm
    have htopY : (normScheme Z L).fromSpecStalk (genericPoint (normScheme Z L)) ⁻¹ᵁ W_Y = ⊤ :=
      Scheme.fromSpecStalk_preimage_eq_top hηY
    have hleL : f ⁻¹ᵁ W ≤ Spec.map (normFunctionFieldHom Z L) ⁻¹ᵁ ⊤ := by
      rw [Scheme.Hom.preimage_top]; exact le_top
    have hcongr : ∀ {a b : Spec (.of L) ⟶ normScheme Z L} (h : a = b) (hle' : f ⁻¹ᵁ W ≤ a ⁻¹ᵁ W_Y),
        a.appLE W_Y (f ⁻¹ᵁ W) hle' = b.appLE W_Y (f ⁻¹ᵁ W) (h ▸ hle') := by
      intro a b h hle'; subst h; rfl
    have h1 : f.toNormalization.appLE W_Y (f ⁻¹ᵁ W) hle =
        ((normScheme Z L).fromSpecStalk (genericPoint (normScheme Z L))).appLE W_Y ⊤ htopY.ge ≫
          (Spec.map (normFunctionFieldHom Z L)).appLE ⊤ (f ⁻¹ᵁ W) hleL := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact hcongr hfac.symm hle
    have h2 : ((normScheme Z L).fromSpecStalk (genericPoint (normScheme Z L))).appLE W_Y ⊤
          htopY.ge =
        (normScheme Z L).germToFunctionField W_Y ≫
          (Scheme.ΓSpecIso (normScheme Z L).functionField).inv := by
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hηY, Category.assoc, Category.assoc,
        ← CategoryTheory.Functor.map_comp]
      change (normScheme Z L).germToFunctionField W_Y ≫
          (Scheme.ΓSpecIso (normScheme Z L).functionField).inv ≫
          (Spec (normScheme Z L).functionField).presheaf.map (𝟙 (Opposite.op ⊤)) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [h1, h2]
    dsimp only [Scheme.Hom.appLE]
    rw [Category.assoc, reassoc_of% hnat]
    rfl
  have hval := f.normalizationObjIso_hom_val hW
  have hpt := ConcreteCategory.congr_hom (hval.trans happ) s
  rw [TauCeti.AlgebraicGeometry.Scheme.algEquivAppPreimageSpecExtension_apply]
  exact hpt.symm

theorem normFunctionFieldHom_commutes (z : Z.functionField) :
    (normFunctionFieldHom Z L).hom ((dominantFunctionFieldMap (normToBase Z L)).hom z) =
      algebraMap Z.functionField L z := by
  obtain ⟨W, hW, hηW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Z.Opens))
    (Set.mem_univ (genericPoint Z))
  have _ : Nonempty W := ⟨⟨genericPoint Z, hηW⟩⟩
  have hηY : genericPoint (normScheme Z L) ∈ normToBase Z L ⁻¹ᵁ W := by
    change normToBase Z L (genericPoint (normScheme Z L)) ∈ W
    rwa [(normToBase Z L).genericPoint_eq_of_isDominant]
  have _ : Nonempty (normToBase Z L ⁻¹ᵁ W : (normScheme Z L).Opens) := ⟨⟨_, hηY⟩⟩
  have _ : IsFractionRing Γ(Z, W) Z.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z W hW
  let f := normSrc Z L
  let _ := (f.app W).hom.toAlgebra
  let _ : Algebra Γ(Z, W) L :=
    ((algebraMap Z.functionField L).comp (Z.germToFunctionField W).hom).toAlgebra
  have _ : IsScalarTower Γ(Z, W) Z.functionField L := .of_algebraMap_eq' rfl
  let eL := TauCeti.AlgebraicGeometry.Scheme.algEquivAppPreimageSpecExtension L (U := W)
  have h_on_W (a : Γ(Z, W)) :
      (normFunctionFieldHom Z L).hom
          ((dominantFunctionFieldMap (normToBase Z L)).hom (Z.germToFunctionField W a)) =
        algebraMap Z.functionField L (Z.germToFunctionField W a) := by
    apply eL.injective
    have hgerm : (dominantFunctionFieldMap (normToBase Z L)).hom (Z.germToFunctionField W a) =
        (normScheme Z L).germToFunctionField (normToBase Z L ⁻¹ᵁ W) ((normToBase Z L).app W a) :=
      ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap (normToBase Z L) W) a
    rw [hgerm, normFunctionFieldHom_app_germ Z L hW hηW]
    change ((f.normalizationObjIso hW).hom ((f.fromNormalization.app W) a)).val = _
    rw [f.fromNormalization_app hW]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    have hinv : (f.normalizationObjIso hW).hom ((f.normalizationObjIso hW).inv
        (algebraMap Γ(Z, W) (integralClosure Γ(Z, W) Γ(Spec (.of L), f ⁻¹ᵁ W)) a)) =
        algebraMap Γ(Z, W) (integralClosure Γ(Z, W) Γ(Spec (.of L), f ⁻¹ᵁ W)) a :=
      ConcreteCategory.congr_hom (f.normalizationObjIso hW).inv_hom_id _
    rw [hinv]
    change algebraMap Γ(Z, W) Γ(Spec (.of L), f ⁻¹ᵁ W) a = eL (algebraMap Γ(Z, W) L a)
    exact (eL.commutes a).symm
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Z, W)) z
  rw [map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (h_on_W a) (h_on_W b)

/-- Canonical `Z.functionField`-algebra isomorphism
`(normScheme Z L).functionField ≃ₐ[Z.functionField] L` for any finite field extension
`L / Z.functionField`. -/
def normFunctionFieldEquiv [FiniteDimensional Z.functionField L] :
    letI : Algebra Z.functionField (normScheme Z L).functionField :=
      (dominantFunctionFieldMap (normToBase Z L)).hom.toAlgebra
    (normScheme Z L).functionField ≃ₐ[Z.functionField] L := by
  letI : Algebra Z.functionField (normScheme Z L).functionField :=
    (dominantFunctionFieldMap (normToBase Z L)).hom.toAlgebra
  refine AlgEquiv.ofBijective
    { toRingHom := (normFunctionFieldHom Z L).hom
      commutes' := fun z ↦ normFunctionFieldHom_commutes Z L z }
    ⟨(normFunctionFieldHom Z L).hom.injective, fun x ↦ ?_⟩
  obtain ⟨W, hW, hηW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Z.Opens))
    (Set.mem_univ (genericPoint Z))
  have _ : Nonempty W := ⟨⟨genericPoint Z, hηW⟩⟩
  have hηY : genericPoint (normScheme Z L) ∈ normToBase Z L ⁻¹ᵁ W := by
    change normToBase Z L (genericPoint (normScheme Z L)) ∈ W
    rwa [(normToBase Z L).genericPoint_eq_of_isDominant]
  have _ : Nonempty (normToBase Z L ⁻¹ᵁ W : (normScheme Z L).Opens) := ⟨⟨_, hηY⟩⟩
  have _ : IsFractionRing Γ(Z, W) Z.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z W hW
  let f := normSrc Z L
  let _ := (f.app W).hom.toAlgebra
  let _ : Algebra Γ(Z, W) L :=
    ((algebraMap Z.functionField L).comp (Z.germToFunctionField W).hom).toAlgebra
  have _ : IsScalarTower Γ(Z, W) Z.functionField L := .of_algebraMap_eq' rfl
  let eL := TauCeti.AlgebraicGeometry.Scheme.algEquivAppPreimageSpecExtension L (U := W)
  have _ : IsFractionRing (integralClosure Γ(Z, W) L) L :=
    integralClosure.isFractionRing_of_finite_extension Z.functionField L
  have hmem (b : integralClosure Γ(Z, W) L) :
      ∃ u : (normScheme Z L).functionField, (normFunctionFieldHom Z L).hom u = b.1 := by
    have hb_int : _root_.IsIntegral Γ(Z, W) (eL b.1) := b.2.map eL.toAlgHom
    let s : Γ(normScheme Z L, normToBase Z L ⁻¹ᵁ W) :=
      (f.normalizationObjIso hW).inv ⟨eL b.1, hb_int⟩
    refine ⟨(normScheme Z L).germToFunctionField (normToBase Z L ⁻¹ᵁ W) s, eL.injective ?_⟩
    rw [normFunctionFieldHom_app_germ Z L hW hηW s]
    have hinv : (f.normalizationObjIso hW).hom s = ⟨eL b.1, hb_int⟩ :=
      ConcreteCategory.congr_hom (f.normalizationObjIso hW).inv_hom_id _
    rw [hinv]
  obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure Γ(Z, W) L) x
  obtain ⟨ub, hub⟩ := hmem b
  obtain ⟨uc, huc⟩ := hmem c
  exact ⟨ub / uc, by change (normFunctionFieldHom Z L).hom (ub / uc) = _; rw [map_div₀, hub, huc]; rfl⟩

theorem normFunctionFieldEquiv_toRingHom [FiniteDimensional Z.functionField L] :
    letI : Algebra Z.functionField (normScheme Z L).functionField :=
      (dominantFunctionFieldMap (normToBase Z L)).hom.toAlgebra
    (normFunctionFieldEquiv Z L).toRingHom = (normFunctionFieldHom Z L).hom := rfl

end FunctionFieldIdentification

end Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
