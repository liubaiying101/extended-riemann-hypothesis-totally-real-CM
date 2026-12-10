module

public import Lib.AlgebraicGeometry.Neron.Existence.Setup
public import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutLimit
public import TauCeti.AlgebraicGeometry.Neron.MappingProperty
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Neron.BaseChange
import TauCeti.CategoryTheory.Monoidal.Grp.OfMap
public import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
import TauCeti.RingTheory.StrictHenselization.Henselian

/-!
# Helpers for Spreading Out Néron Models

Supplies localization-away-from-uniformizer `K`-algebra structures and pushout/pullback squares,
monoidal comparison helpers for `Over.pullback`, generic-fibre faithfulness on flat separated
schemes over a DVR, and uniqueness of the strict henselization up to choice of algebraically
closed target field.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing
open scoped MonObj Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. DVR localization-away-from-uniformizer and `FractionRing` lifts -/

section LocalizationAway

variable {V K : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]

/-- If a uniformizer `π` of a DVR `V` maps to a unit in `C`, every nonzerodivisor of `V` does. -/
theorem isUnit_algebraMap_of_isUnit_uniformizer {C : Type u} [CommRing C] [Algebra V C]
    {π : V} (hπ : Irreducible π) (hπC : IsUnit (algebraMap V C π)) :
    ∀ x : nonZeroDivisors V, IsUnit (algebraMap V C (x : V)) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hx) hπ
  rw [map_mul, map_pow]; exact (u.isUnit.map (algebraMap V C)).mul (hπC.pow n)

/-- Canonical ring homomorphism `K →+* C` when a uniformizer `π` of `V` becomes a unit in `C`. -/
def fractionRingLiftOfUnit {C : Type u} [CommRing C] [Algebra V C]
    {π : V} (hπ : Irreducible π) (hπC : IsUnit (algebraMap V C π)) : K →+* C :=
  IsLocalization.lift (M := nonZeroDivisors V) (S := K) (g := algebraMap V C)
    (isUnit_algebraMap_of_isUnit_uniformizer hπ hπC)

@[simp]
theorem fractionRingLiftOfUnit_algebraMap {C : Type u} [CommRing C] [Algebra V C]
    {π : V} (hπ : Irreducible π) (hπC : IsUnit (algebraMap V C π)) (v : V) :
    fractionRingLiftOfUnit (K := K) hπ hπC (algebraMap V K v) = algebraMap V C v :=
  IsLocalization.lift_eq _ v

/-- Canonical ring homomorphism `K →+* B[1/π]` for any `V`-algebra `B`. -/
def kToAway (B : Type u) [CommRing B] [Algebra V B] {π : V} (hπ : Irreducible π) :
    K →+* Localization.Away (algebraMap V B π) :=
  fractionRingLiftOfUnit (K := K) hπ <| by
    rw [IsScalarTower.algebraMap_apply V B (Localization.Away (algebraMap V B π))]
    exact IsLocalization.Away.algebraMap_isUnit _

theorem kToAway_natural {B C : Type u} [CommRing B] [CommRing C] [Algebra V B] [Algebra V C]
    (f : B →ₐ[V] C) {π : V} (hπ : Irreducible π) :
    (awayMapOfAlgHom f π).comp (kToAway (K := K) B hπ) = kToAway (K := K) C hπ := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors V); ext v
  simp only [kToAway, RingHom.comp_apply, fractionRingLiftOfUnit_algebraMap]
  have hB : algebraMap V (Localization.Away (algebraMap V B π)) v = algebraMap B _ (algebraMap V B v) :=
    IsScalarTower.algebraMap_apply V B _ v
  have hC : algebraMap V (Localization.Away (algebraMap V C π)) v = algebraMap C _ (algebraMap V C v) :=
    IsScalarTower.algebraMap_apply V C _ v
  rw [hB, hC]; exact (IsLocalization.map_eq _ (algebraMap V B v)).trans (congrArg (algebraMap C _) (f.commutes v))

/-- Pushout square in `CommRingCat` identifying `B[1/π]` with `B ⊗_V K`. -/
theorem isPushout_away (B : Type u) [CommRing B] [Algebra V B] {π : V} (hπ : Irreducible π) :
    IsPushout (CommRingCat.ofHom (algebraMap V K)) (CommRingCat.ofHom (algebraMap V B))
      (CommRingCat.ofHom (kToAway (K := K) B hπ))
      (CommRingCat.ofHom (algebraMap B (Localization.Away (algebraMap V B π)))) := by
  have hcomm : CommRingCat.ofHom (algebraMap V K) ≫ CommRingCat.ofHom (kToAway (K := K) B hπ) =
      CommRingCat.ofHom (algebraMap V B) ≫
        CommRingCat.ofHom (algebraMap B (Localization.Away (algebraMap V B π))) := by
    apply CommRingCat.hom_ext; ext v
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, kToAway,
      fractionRingLiftOfUnit_algebraMap]; exact IsScalarTower.algebraMap_apply V B _ v
  have hgπ (s : PushoutCocone (CommRingCat.ofHom (algebraMap V K)) (CommRingCat.ofHom (algebraMap V B))) :
      IsUnit (s.inr.hom (algebraMap V B π)) := by
    have h1 := ConcreteCategory.congr_hom s.condition π
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1; rw [← h1]
    exact (isUnit_iff_ne_zero.mpr fun h ↦
      hπ.ne_zero (IsFractionRing.injective V K (by simpa using h))).map s.inl.hom
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
    (fun s ↦ CommRingCat.ofHom (IsLocalization.Away.lift (algebraMap V B π) (hgπ s)))
    (fun s ↦ by
      apply CommRingCat.hom_ext; apply IsLocalization.ringHom_ext (nonZeroDivisors V); ext v
      have h1 := ConcreteCategory.congr_hom s.condition v
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, kToAway,
        fractionRingLiftOfUnit_algebraMap] at h1 ⊢
      rw [IsScalarTower.algebraMap_apply V B (Localization.Away (algebraMap V B π)) v,
        IsLocalization.Away.lift_eq, ← h1])
    (fun s ↦ by apply CommRingCat.hom_ext; ext b; exact IsLocalization.Away.lift_eq (algebraMap V B π) (hgπ s) b)
    (fun s m _ hm2 ↦ by
      apply CommRingCat.hom_ext; apply IsLocalization.ringHom_ext (.powers (algebraMap V B π)); ext b
      exact (ConcreteCategory.congr_hom hm2 b).trans (IsLocalization.Away.lift_eq (algebraMap V B π) (hgπ s) b).symm))

/-- Pullback square in `Scheme` identifying `Spec (B[1/π])` with `Spec B ×_{Spec V} Spec K`. -/
theorem isPullback_spec_away (B : Type u) [CommRing B] [Algebra V B] {π : V} (hπ : Irreducible π) :
    IsPullback (Spec.map (CommRingCat.ofHom (kToAway (K := K) B hπ)))
      (Spec.algebraMap B (Localization.Away (algebraMap V B π))) (Spec.algebraMap V K) (Spec.algebraMap V B) := by
  simpa only [Spec.algebraMap] using isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_away (K := K) B hπ)

section KshAway
variable (V Ω K_sh : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]
  [Field K_sh] [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
  [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]

/-- Ring isomorphism `V_sh[1/π] ≃+* K_sh` for the strict henselization of a DVR `V`. -/
def strictHenselizationAwayRingEquiv {π : V} (hπ : Irreducible π) :
    Localization.Away (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π) ≃+* K_sh :=
  let V_sh := TauCeti.StrictHenselization.algebra V Ω
  have : IsLocalization.Away (algebraMap V V_sh π) K_sh :=
    isLocalization_away_fractionRing_of_irreducible V_sh K_sh (TauCeti.StrictHenselization.irreducible_algebraMap V Ω hπ)
  (IsLocalization.algEquiv (.powers (algebraMap V V_sh π)) (Localization.Away (algebraMap V V_sh π)) K_sh).toRingEquiv

theorem strictHenselizationAwayRingEquiv_algebraMap {π : V} (hπ : Irreducible π)
    (x : TauCeti.StrictHenselization.algebra V Ω) :
    strictHenselizationAwayRingEquiv V Ω K_sh hπ (algebraMap _ _ x) =
      algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh x := by
  let V_sh := TauCeti.StrictHenselization.algebra V Ω
  have : IsLocalization.Away (algebraMap V V_sh π) K_sh :=
    isLocalization_away_fractionRing_of_irreducible V_sh K_sh (TauCeti.StrictHenselization.irreducible_algebraMap V Ω hπ)
  exact (IsLocalization.algEquiv (.powers (algebraMap V V_sh π)) (Localization.Away (algebraMap V V_sh π)) K_sh).commutes x

/-- Scheme isomorphism `Spec K_sh ≅ Spec (V_sh[1/π])`. -/
def specKshIsoSpecAway {π : V} (hπ : Irreducible π) :
    Spec (CommRingCat.of K_sh) ≅
      Spec (CommRingCat.of (Localization.Away (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π))) :=
  Scheme.Spec.mapIso (strictHenselizationAwayRingEquiv V Ω K_sh hπ).toCommRingCatIso.op

@[reassoc]
theorem specKshIsoSpecAway_hom_comp_specAlgebraMap {π : V} (hπ : Irreducible π) :
    (specKshIsoSpecAway V Ω K_sh hπ).hom ≫ Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω)
        (Localization.Away (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π)) =
      Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh := by
  dsimp [specKshIsoSpecAway]; rw [Spec.algebraMap, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext x; exact strictHenselizationAwayRingEquiv_algebraMap V Ω K_sh hπ x

@[reassoc]
theorem specKshIsoSpecAway_hom_comp_kToAway (K : Type u) [Field K] [Algebra V K] [IsFractionRing V K]
    [Algebra V K_sh] [Algebra K K_sh] [IsScalarTower V K K_sh]
    [IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) K_sh] {π : V} (hπ : Irreducible π) :
    (specKshIsoSpecAway V Ω K_sh hπ).hom ≫
        Spec.map (CommRingCat.ofHom (kToAway (K := K) (TauCeti.StrictHenselization.algebra V Ω) hπ)) =
      Spec.algebraMap K K_sh := by
  dsimp [specKshIsoSpecAway]; rw [Spec.algebraMap, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply IsLocalization.ringHom_ext (nonZeroDivisors V); ext v
  have hV := IsScalarTower.algebraMap_apply V (TauCeti.StrictHenselization.algebra V Ω)
    (Localization.Away (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π)) v
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, kToAway, fractionRingLiftOfUnit_algebraMap]
  rw [hV]; refine (strictHenselizationAwayRingEquiv_algebraMap V Ω K_sh hπ _).trans ?_
  rw [← IsScalarTower.algebraMap_apply V (TauCeti.StrictHenselization.algebra V Ω) K_sh, IsScalarTower.algebraMap_apply V K K_sh]
end KshAway
end LocalizationAway

/-! ### 2. Monoidal `Over.pullback` helpers and generic-fibre faithfulness -/

section MonoidalOver

/-- `Over.pullbackCompIsoOfEq` is a homomorphism of monoid objects. -/
theorem isMonHom_pullbackCompIsoOfEq_hom {S₁ S₂ S₃ : Scheme.{u}} {a : S₁ ⟶ S₂} {b : S₂ ⟶ S₃}
    {d : S₁ ⟶ S₃} (h : a ≫ b = d) (X : Over S₃) [MonObj X] :
    @IsMonHom (Over S₁) _ _ ((Over.pullback a).obj ((Over.pullback b).obj X))
      ((Over.pullback d).obj X) (Functor.monObjObj (F := Over.pullback a) ((Over.pullback b).obj X))
      (Functor.monObjObj (F := Over.pullback d) X) ((Over.pullbackCompIsoOfEq h).hom.app X) :=
  NatTrans.isMonHom_app (F := Over.pullback b ⋙ Over.pullback a) (G := Over.pullback d)
    (X := X) (hF := Functor.monObjObj (F := Over.pullback a) ((Over.pullback b).obj X))
    (one := η[X]) (mul := μ[X]) (Over.pullbackCompIsoOfEq h).hom
    (by simp) (by simp) (by simp) (by simp)

/-- `Over.pullbackId` is a homomorphism of monoid objects. -/
theorem isMonHom_pullbackId_hom {S : Scheme.{u}} (X : Over S) [MonObj X] :
    @IsMonHom (Over S) _ _ ((Over.pullback (𝟙 S)).obj X) X
      (Functor.monObjObj (F := Over.pullback (𝟙 S)) X) ‹MonObj X› (Over.pullbackId.hom.app X) :=
  NatTrans.isMonHom_app (F := Over.pullback (𝟙 S)) (G := 𝟭 (Over S)) (X := X) (hG := ‹_›)
    (one := η[X]) (mul := μ[X]) Over.pullbackId.hom rfl rfl rfl rfl

lemma pullbackComp_id_naturality {S₁ S₂ : Scheme.{u}} (a : S₁ ⟶ S₂) (b : S₂ ⟶ S₁)
    (hab : a ≫ b = 𝟙 S₁) {X Y : Over S₁} (f : X ⟶ Y) :
    (Over.pullback a).map ((Over.pullback b).map f) ≫
        ((Over.pullbackCompIsoOfEq hab).app Y ≪≫ Over.pullbackId.app Y).hom =
      ((Over.pullbackCompIsoOfEq hab).app X ≪≫ Over.pullbackId.app X).hom ≫ f := by
  change (Over.pullback b ⋙ Over.pullback a).map f ≫
    (Over.pullbackCompIsoOfEq hab).hom.app Y ≫ Over.pullbackId.hom.app Y =
    ((Over.pullbackCompIsoOfEq hab).hom.app X ≫ Over.pullbackId.hom.app X) ≫ f
  rw [(Over.pullbackCompIsoOfEq hab).hom.naturality_assoc, Over.pullbackId.hom.naturality]; rfl

/-- Pullback along an isomorphism reflects isomorphisms of monoid objects in `Over`. -/
def isoOfOverPullbackIsIso {S₁ S₂ : Scheme.{u}} (s : S₁ ⟶ S₂) [IsIso s]
    {X Z : Over S₂} [MonObj X] [MonObj Z]
    (α : (Over.pullback s).obj X ≅ (Over.pullback s).obj Z) (hα : IsMonHom α.hom) :
    { γ : X ≅ Z // IsMonHom γ.hom ∧ (Over.pullback s).map γ.hom = α.hom } := by
  let ε (W : Over S₂) : (Over.pullback (inv s)).obj ((Over.pullback s).obj W) ≅ W :=
    (Over.pullbackCompIsoOfEq (IsIso.inv_hom_id s)).app W ≪≫ Over.pullbackId.app W
  have hε (W : Over S₂) [MonObj W] : IsMonHom (ε W).hom :=
    letI : MonObj ((Over.pullback (𝟙 S₂)).obj W) := Functor.monObjObj (F := Over.pullback (𝟙 S₂)) W
    have := isMonHom_pullbackCompIsoOfEq_hom (IsIso.inv_hom_id s) W
    have := isMonHom_pullbackId_hom W
    instIsMonHomComp (M := (Over.pullback (inv s)).obj ((Over.pullback s).obj W))
      (N := (Over.pullback (𝟙 S₂)).obj W) (O := W)
      ((Over.pullbackCompIsoOfEq (IsIso.inv_hom_id s)).hom.app W) (Over.pullbackId.hom.app W)
  let γ : X ≅ Z := (ε X).symm ≪≫ (Over.pullback (inv s)).mapIso α ≪≫ ε Z
  have hγ : IsMonHom γ.hom := by have := hε X; have := hε Z; dsimp [γ]; infer_instance
  have hnat : (Over.pullback (inv s)).map ((Over.pullback s).map γ.hom) = (Over.pullback (inv s)).map α.hom := by
    rw [← cancel_mono (ε Z).hom]; dsimp only [ε]; rw [pullbackComp_id_naturality (inv s) s (IsIso.inv_hom_id s) γ.hom]
    change (ε X).hom ≫ (ε X).inv ≫ (Over.pullback (inv s)).map α.hom ≫ (ε Z).hom = _
    rw [Iso.hom_inv_id_assoc]
  have hfaithful : ∀ {A B : Over S₁} (u v : A ⟶ B),
      (Over.pullback (inv s)).map u = (Over.pullback (inv s)).map v → u = v := fun {A B} u v huv ↦ by
    let δ (W : Over S₁) : (Over.pullback s).obj ((Over.pullback (inv s)).obj W) ≅ W :=
      (Over.pullbackCompIsoOfEq (IsIso.hom_inv_id s)).app W ≪≫ Over.pullbackId.app W
    rw [← cancel_epi (δ A).hom]; dsimp only [δ]
    rw [← pullbackComp_id_naturality s (inv s) (IsIso.hom_inv_id s) u,
      ← pullbackComp_id_naturality s (inv s) (IsIso.hom_inv_id s) v, huv]
  exact ⟨γ, hγ, hfaithful _ _ hnat⟩

/-- Over a domain `R` with fraction field `E`, base change along `Spec.algebraMap R E` is
injective on morphisms `Y ⟶ 𝒜` whenever `Y` is flat over `R` and `𝒜` is separated over `R`. -/
theorem overPullback_map_injective_of_flat_of_isSeparated {R E : Type u} [CommRing R] [IsDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E] {Y 𝒜 : Over (Spec (.of R))}
    [Flat Y.hom] [IsSeparated 𝒜.hom] {f g : Y ⟶ 𝒜}
    (h : (Over.pullback (Spec.algebraMap R E)).map f = (Over.pullback (Spec.algebraMap R E)).map g) :
    f = g := by
  ext1
  refine TauCeti.ext_of_genericFiberι_eq R E (IsFractionRing.injective R E) Y.hom 𝒜.hom
    (by rw [Over.w f, Over.w g]) ?_
  simpa [TauCeti.genericFiberι, Over.pullback_map_left] using
    congrArg (fun k : (Over.pullback (Spec.algebraMap R E)).obj Y ⟶
      (Over.pullback (Spec.algebraMap R E)).obj 𝒜 ↦ k.left ≫ pullback.fst 𝒜.hom _) h

end MonoidalOver

/-! ### 3. Uniqueness of strict henselization and transport of `NeronMappingProperty` -/

section StrictHenselizationEquiv
open TauCeti.StrictHenselization

private theorem isSeparable_residueField_strictHenselization (V' Ω : Type u) [CommRing V']
    [IsLocalRing V'] [Field Ω] [Algebra V' Ω] [IsLocalHom (algebraMap V' Ω)] :
    letI : Algebra (ResidueField V') (ResidueField (algebra V' Ω)) :=
      (IsLocalRing.ResidueField.map (algebraMap V' (algebra V' Ω))).toAlgebra
    Algebra.IsSeparable (ResidueField V') (ResidueField (algebra V' Ω)) := by
  let S := algebra V' Ω
  let : Algebra (ResidueField V') (ResidueField S) := (IsLocalRing.ResidueField.map (algebraMap V' S)).toAlgebra
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective x; obtain ⟨B, b, rfl⟩ := exists_stage_eq V' Ω y
  let 𝔭 : Ideal B.obj.left := RingHom.ker B.point.toRingHom
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have h𝔭_lies : 𝔭.LiesOver (maximalIdeal V') := ⟨by
    ext r; simp only [𝔭, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h ↦ by_contra fun hne ↦ h (IsLocalHom.map_nonunit (f := algebraMap V' Ω) r
      (isUnit_iff_ne_zero.mpr hne)), fun h hu ↦ (hu.map (algebraMap V' Ω)).ne_zero h⟩⟩
  let : Algebra (Localization.AtPrime (maximalIdeal V')) (Localization.AtPrime 𝔭) :=
    Localization.AtPrime.algebraOfLiesOver (maximalIdeal V') 𝔭
  have : Algebra.IsUnramifiedAt V' 𝔭 := Algebra.FormallyUnramified.comp V' B.obj.left _
  let e_res := (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv V').symm
  let : Algebra (ResidueField V') (maximalIdeal V').ResidueField := e_res.toRingHom.toAlgebra
  let : Algebra (ResidueField V') 𝔭.ResidueField :=
    ((algebraMap (maximalIdeal V').ResidueField 𝔭.ResidueField).comp e_res.toRingHom).toAlgebra
  have : IsScalarTower (ResidueField V') (maximalIdeal V').ResidueField 𝔭.ResidueField := .of_algebraMap_eq' rfl
  have : IsScalarTower V' (ResidueField V') 𝔭.ResidueField := .of_algebraMap_eq fun r ↦ by
    change algebraMap V' 𝔭.ResidueField r = algebraMap _ 𝔭.ResidueField (e_res (residue V' r))
    rw [← ResidueField.algebraMap_eq, e_res.commutes, ← IsScalarTower.algebraMap_apply V' _ 𝔭.ResidueField]
  have : Algebra.IsSeparable (ResidueField V') 𝔭.ResidueField := ⟨fun z ↦ by
    let q := (minpoly (maximalIdeal V').ResidueField z).map e_res.symm.toRingHom
    have hq : q.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable (maximalIdeal V').ResidueField z)
    refine hq.of_dvd (minpoly.dvd (ResidueField V') z ?_)
    have hmap : q.map e_res.toRingHom = minpoly (maximalIdeal V').ResidueField z := by ext n; simp [q]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval z (q.map ((algebraMap _ 𝔭.ResidueField).comp e_res.toRingHom)) = 0
    rw [← Polynomial.map_map, hmap, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
  let g_res : B.obj.left →+* ResidueField S := (residue S).comp (stage V' Ω B).toRingHom
  have h1 : 𝔭 ≤ RingHom.ker g_res := fun z hz ↦ by
    change g_res z = 0
    rw [RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
      isUnit_iff_isUnit_toTarget, isUnit_iff_ne_zero, not_not]; simpa [𝔭, toTarget_stage_apply] using hz
  have h2 : 𝔭.primeCompl ≤ Submonoid.comap g_res (IsUnit.submonoid (ResidueField S)) := fun z hz ↦ by
    change IsUnit (g_res z)
    rw [RingHom.comp_apply, isUnit_iff_ne_zero, ne_eq, residue_eq_zero_iff, mem_maximalIdeal,
      mem_nonunits_iff, isUnit_iff_isUnit_toTarget, isUnit_iff_ne_zero]; simpa [𝔭, toTarget_stage_apply] using hz
  let f_res : 𝔭.ResidueField →ₐ[ResidueField V'] ResidueField S :=
    { Ideal.ResidueField.lift 𝔭 g_res h1 h2 with
      commutes' := fun k ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective k
        have hcomp : algebraMap (ResidueField V') 𝔭.ResidueField (residue V' r) =
            algebraMap B.obj.left 𝔭.ResidueField (algebraMap V' B.obj.left r) := by
          rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply V' (ResidueField V') 𝔭.ResidueField,
            IsScalarTower.algebraMap_apply V' B.obj.left 𝔭.ResidueField]
        change Ideal.ResidueField.lift 𝔭 g_res h1 h2 (algebraMap _ 𝔭.ResidueField (residue V' r)) = _
        rw [hcomp, Ideal.ResidueField.lift_algebraMap]
        change residue S (stage V' Ω B (algebraMap V' B.obj.left r)) = IsLocalRing.ResidueField.map _ (residue V' r)
        rw [AlgHom.commutes]; change residue S (algebraMap V' S r) = _; rw [IsLocalRing.ResidueField.map_residue] }
  have hfeq : f_res (algebraMap B.obj.left 𝔭.ResidueField b) = residue S (stage V' Ω B b) :=
    Ideal.ResidueField.lift_algebraMap 𝔭 g_res h1 h2 b
  rw [← hfeq]; exact (Algebra.IsSeparable.isSeparable (ResidueField V') _).map f_res f_res.toRingHom.injective

/-- Any two strict henselizations of a local ring `V'` (with respect to algebraically closed fields
receiving local homomorphisms from `V'`) are `V'`-isomorphic. -/
theorem strictHenselization_algEquiv_any {V' Ω₁ Ω₂ : Type u} [CommRing V'] [IsLocalRing V']
    [Field Ω₁] [IsAlgClosed Ω₁] [Algebra V' Ω₁] [IsLocalHom (algebraMap V' Ω₁)]
    [Field Ω₂] [IsAlgClosed Ω₂] [Algebra V' Ω₂] [IsLocalHom (algebraMap V' Ω₂)] :
    Nonempty (algebra V' Ω₁ ≃ₐ[V'] algebra V' Ω₂) := by
  let S₁ := algebra V' Ω₁; let S₂ := algebra V' Ω₂
  have := isStrictlyHenselianLocalRing_strictHenselization V' Ω₁
  have := isStrictlyHenselianLocalRing_strictHenselization V' Ω₂
  have : IsSepClosed (ResidueField S₁) := TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField
  have : IsSepClosed (ResidueField S₂) := TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField
  let : Algebra (ResidueField V') (ResidueField S₁) := (IsLocalRing.ResidueField.map (algebraMap V' S₁)).toAlgebra
  let : Algebra (ResidueField V') (ResidueField S₂) := (IsLocalRing.ResidueField.map (algebraMap V' S₂)).toAlgebra
  have := isSeparable_residueField_strictHenselization V' Ω₁
  have := isSeparable_residueField_strictHenselization V' Ω₂
  let ι₀ : ResidueField S₁ →ₐ[ResidueField V'] ResidueField S₂ := IsSepClosed.lift
  let : Algebra (ResidueField S₁) (ResidueField S₂) := ι₀.toRingHom.toAlgebra
  have : IsScalarTower (ResidueField V') (ResidueField S₁) (ResidueField S₂) := .of_algebraMap_eq fun x ↦ (ι₀.commutes x).symm
  have : Algebra.IsSeparable (ResidueField S₁) (ResidueField S₂) :=
    Algebra.isSeparable_tower_top_of_isSeparable (ResidueField V') (ResidueField S₁) (ResidueField S₂)
  let e_res : ResidueField S₁ ≃ₐ[ResidueField V'] ResidueField S₂ :=
    AlgEquiv.ofBijective ι₀ (IsSepClosed.algebraMap_bijective (ResidueField S₁) (ResidueField S₂))
  let e_resV : ResidueField S₁ ≃ₐ[V'] ResidueField S₂ :=
    { toRingEquiv := e_res.toRingEquiv
      commutes' := fun r ↦ by
        change e_res (residue S₁ (algebraMap V' S₁ r)) = residue S₂ (algebraMap V' S₂ r)
        have h1 : residue S₁ (algebraMap V' S₁ r) = algebraMap (ResidueField V') (ResidueField S₁) (residue V' r) := by
          simp [RingHom.algebraMap_toAlgebra, IsLocalRing.ResidueField.map_residue]
        have h2 : residue S₂ (algebraMap V' S₂ r) = algebraMap (ResidueField V') (ResidueField S₂) (residue V' r) := by
          simp [RingHom.algebraMap_toAlgebra, IsLocalRing.ResidueField.map_residue]
        rw [h1, h2, e_res.commutes] }
  let liftColim (Ωa Ωb : Type u) [Field Ωa] [IsAlgClosed Ωa] [Algebra V' Ωa]
      [IsLocalHom (algebraMap V' Ωa)] [Field Ωb] [IsAlgClosed Ωb] [Algebra V' Ωb] [IsLocalHom (algebraMap V' Ωb)]
      (φ : ResidueField (algebra V' Ωa) →ₐ[V'] ResidueField (algebra V' Ωb)) :
      { f : algebra V' Ωa →ₐ[V'] algebra V' Ωb // ∀ x, residue (algebra V' Ωb) (f x) = φ (residue (algebra V' Ωa) x) } := by
    let Sa := algebra V' Ωa; let Sb := algebra V' Ωb
    have := isStrictlyHenselianLocalRing_strictHenselization V' Ωb
    let resA := IsScalarTower.toAlgHom V' Sa (ResidueField Sa); let resB := IsScalarTower.toAlgHom V' Sb (ResidueField Sb)
    let stMap (B : Neighbourhood V' Ωa) : B.obj.left →ₐ[V'] Sb :=
      ((TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := V') (S := Sb) (A := B.obj.left)).2
        (φ.comp (resA.comp (stage V' Ωa B)))).choose
    have hstMap (B : Neighbourhood V' Ωa) : resB.comp (stMap B) = φ.comp (resA.comp (stage V' Ωa B)) :=
      ((TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := V') (S := Sb) (A := B.obj.left)).2 _).choose_spec
    refine ⟨descOfCompatible V' Ωa stMap (fun {B C} g ↦ by
      apply (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := V') (S := Sb) (A := B.obj.left)).1
      rw [← AlgHom.comp_assoc, hstMap C, AlgHom.comp_assoc, AlgHom.comp_assoc, stage_naturality V' Ωa g, hstMap B]), fun x ↦ ?_⟩
    obtain ⟨B, b, rfl⟩ := exists_stage_eq V' Ωa x; rw [descOfCompatible_stage_apply]; exact DFunLike.congr_fun (hstMap B) b
  obtain ⟨f, hf⟩ := liftColim Ω₁ Ω₂ e_resV.toAlgHom
  obtain ⟨g, hg⟩ := liftColim Ω₂ Ω₁ e_resV.symm.toAlgHom
  refine ⟨AlgEquiv.ofAlgHom f g (AlgHom.ext fun x ↦ ?_) (AlgHom.ext fun x ↦ ?_)⟩
  · exact DFunLike.congr_fun (hom_ext V' Ω₂ fun B ↦ by
      apply (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := V') (S := S₂) (A := B.obj.left)).1
      ext b; exact (hf _).trans ((congrArg e_resV (hg _)).trans (e_resV.apply_symm_apply _))) x
  · exact DFunLike.congr_fun (hom_ext V' Ω₁ fun B ↦ by
      apply (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := V') (S := S₁) (A := B.obj.left)).1
      ext b; exact (hg _).trans ((congrArg e_resV.symm (hf _)).trans (e_resV.symm_apply_apply _))) x

/-- Transport `NeronMappingProperty` along a `V'`-algebra isomorphism `V₁ ≃ₐ[V'] V₂` of DVRs. -/
theorem neronMappingProperty_of_algEquiv {V' V₁ V₂ K₁ K₂ : Type u} [CommRing V'] [CommRing V₁]
    [IsDomain V₁] [CommRing V₂] [IsDomain V₂] [Algebra V' V₁] [Algebra V' V₂]
    [Field K₁] [Algebra V₁ K₁] [IsFractionRing V₁ K₁] [Field K₂] [Algebra V₂ K₂] [IsFractionRing V₂ K₂]
    (e : V₁ ≃ₐ[V'] V₂) (𝒜 : Over (Spec (.of V')))
    (h₂ : TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap V₂ K₂)
      ((Over.pullback (Spec.algebraMap V' V₂)).obj 𝒜)) :
    TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap V₁ K₁)
      ((Over.pullback (Spec.algebraMap V' V₁)).obj 𝒜) := by
  let eK : K₂ ≃+* K₁ := IsFractionRing.ringEquivOfRingEquiv (K := K₂) (L := K₁) e.symm.toRingEquiv
  let g : Spec (.of V₁) ⟶ Spec (.of V₂) := Spec.map e.symm.toRingEquiv.toCommRingCatIso.hom
  let g' : Spec (.of K₁) ⟶ Spec (.of K₂) := Spec.map eK.toCommRingCatIso.hom
  have hsq : IsPullback (Spec.algebraMap V₁ K₁) g' g (Spec.algebraMap V₂ K₂) :=
    (IsPullback.of_horiz_isIso (fst := g') (snd := Spec.algebraMap V₁ K₁)
      (f := Spec.algebraMap V₂ K₂) (g := g) ⟨by
        rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext x
        exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K₂) (L := K₁) e.symm.toRingEquiv x⟩).flip
  have hcomm : g ≫ Spec.algebraMap V' V₂ = Spec.algebraMap V' V₁ := by
    rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext r; exact e.symm.commutes r
  exact (TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.pullback hsq h₂).of_iso
    ((Over.pullbackCompIsoOfEq hcomm).app 𝒜)
end StrictHenselizationEquiv
end Lib.AlgebraicGeometry.Neron.Existence
