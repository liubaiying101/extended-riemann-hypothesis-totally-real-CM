module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelStableOpen
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic
import Lib.HilbertModularForms.Geometry.Engine.EquivRelOrbitCover
import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientUniversal
import Lib.HilbertModularForms.Geometry.Engine.RMRigidifiedAutUnique
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Quotient, Tangent-Space Lower Bound, and Descent Helpers for `B / H`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Opposite TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section QuotientAndDim

lemma isCommMonObj_of_mono {S : Scheme.{u}} {H B : Over S} [GrpObj H] [MonObj B]
    [IsCommMonObj B] (i : H ⟶ B) [IsMonHom i] [Mono i] : IsCommMonObj H where
  mul_comm := (cancel_mono i).mp <| by
    rw [Category.assoc, IsMonHom.mul_hom i, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm, ← IsMonHom.mul_hom i]

lemma mono_over_of_mono_left {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [Mono f.left] : Mono f :=
  ⟨fun _ _ h ↦ Over.OverMorphism.ext ((cancel_mono f.left).mp (congrArg CommaMorphism.left h))⟩

def finiteFlatCommGroupSchemeOfClosedSubgroup (L : Type u) [Field L] (B : AbelianVariety L) (H : Over (Spec (.of L))) [GrpObj H]
    (i : H ⟶ B.toOver) [IsMonHom i] [IsClosedImmersion i.left] [IsFinite H.hom] : FiniteFlatCommGroupScheme (Spec (.of L)) :=
  have : Mono i := mono_over_of_mono_left i; have hcomm : IsCommMonObj H := isCommMonObj_of_mono i
  have : IsAffine H.left := isAffine_of_isAffineHom H.hom
  let φ : CommRingCat.of L ⟶ Γ(H.left, ⊤) := (Scheme.ΓSpecIso (.of L)).inv ≫ H.hom.appTop
  have he : H.left.isoSpec.hom ≫ Spec.map φ = H.hom := by
    rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, ← Scheme.isoSpec_Spec_inv, Iso.hom_inv_id, Category.comp_id]
  letI : Algebra L Γ(H.left, ⊤) := φ.hom.toAlgebra
  have hfin : φ.hom.Finite := (RingHom.finite_respectsIso.cancel_left_isIso _ _).mpr H.hom.finite_appTop
  have : Algebra.FinitePresentation L Γ(H.left, ⊤) := Algebra.FinitePresentation.of_finiteType.mp <|
    RingHom.finiteType_algebraMap.mp (by rw [RingHom.algebraMap_toAlgebra]; exact hfin.finiteType)
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance); have : LocallyOfFinitePresentation (Spec.map φ) := by rw [show Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap L Γ(H.left, ⊤))) from rfl]; infer_instance
  { carrier := H.left, structureMap := H.hom, grp := inferInstanceAs (GrpObj H), comm := hcomm, finite := inferInstance, flat := by rw [← he]; infer_instance, locallyOfFinitePresentation := by rw [← he]; infer_instance }

@[instance_reducible]
def subgroupActionModObj {S : Scheme.{u}} {G B : Over S} [GrpObj G] [GrpObj B] (i : G ⟶ B) [IsMonHom i] : ModObj G B where
  smul := (fst G B ≫ i) * snd G B
  one_smul := by
    change (η[G] ▷ B) ≫ ((fst G B ≫ i) * snd G B) = (λ_ B).hom
    rw [MonObj.comp_mul, ← Category.assoc, whiskerRight_fst, Category.assoc, IsMonHom.one_hom,
      toUnit_unique (fst (𝟙_ (Over S)) B) (toUnit _), ← Hom.one_def, whiskerRight_snd, ← leftUnitor_hom B, _root_.one_mul]
  mul_smul := by
    change (μ[G] ▷ B) ≫ ((fst G B ≫ i) * snd G B) = (α_ G G B).hom ≫ (G ◁ ((fst G B ≫ i) * snd G B)) ≫ ((fst G B ≫ i) * snd G B)
    have hmul : (i ⊗ₘ i) ≫ μ[B] = (fst G G ≫ i) * (snd G G ≫ i) := by
      rw [Hom.mul_def]; calc (i ⊗ₘ i) ≫ μ[B] = ((i ⊗ₘ i) ≫ lift (fst B B) (snd B B)) ≫ μ[B] := by rw [lift_fst_snd, Category.comp_id]
        _ = lift (fst G G ≫ i) (snd G G ≫ i) ≫ μ[B] := by congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [MonObj.comp_mul, ← Category.assoc, whiskerRight_fst, Category.assoc, IsMonHom.mul_hom, hmul, whiskerRight_snd, MonObj.comp_mul]
    simp only [MonObj.comp_mul, whiskerLeft_fst_assoc, whiskerLeft_snd, _root_.mul_assoc]
    have h1 : (fst (G ⊗ G) B ≫ fst G G) ≫ i = ((α_ G G B).hom ≫ fst G (G ⊗ B)) ≫ i := by congr 1; simp
    have h2 : (fst (G ⊗ G) B ≫ snd G G) ≫ i = ((α_ G G B).hom ≫ snd G (G ⊗ B) ≫ fst G B) ≫ i := by congr 1; simp
    have h3 : snd (G ⊗ G) B = (α_ G G B).hom ≫ snd G (G ⊗ B) ≫ snd G B := by simp
    simp only [Category.assoc] at h1 h2 ⊢; rw [← Category.assoc _ _ i] at h1 h2; rw [← h3, ← Category.assoc, ← Category.assoc, h1, h2]

lemma mono_leftSMul_subgroupAction {S : Scheme.{u}} {G B : Over S} [GrpObj G] [GrpObj B]
    (i : G ⟶ B) [IsMonHom i] [Mono i] : Mono (lift ((fst G B ≫ i) * snd G B) (snd G B)) := ⟨fun {T} f g hfg ↦ by
  have h1 := congrArg (· ≫ fst B B) hfg; have h2 := congrArg (· ≫ snd B B) hfg; simp only [Category.assoc, lift_fst, lift_snd] at h1 h2
  have hsmul (k : T ⟶ G ⊗ B) : k ≫ ((fst G B ≫ i) * snd G B) = ((k ≫ fst G B) ≫ i) * (k ≫ snd G B) := by rw [MonObj.comp_mul, Category.assoc]
  rw [hsmul, hsmul, h2] at h1; exact CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono i).mp (by simpa [Category.assoc] using mul_right_cancel h1)) h2⟩

private lemma nonempty_finset_inf_opens {X : Scheme.{u}} [IrreducibleSpace X] {κ : Type*} (V : κ → X.Opens) (hV : ∀ j, (V j : Set X).Nonempty)
    (s : Finset κ) : ((s.inf V : X.Opens) : Set X).Nonempty := by classical
  induction s using Finset.induction_on with | empty => simp | @insert j s _ ih => simpa only [Finset.inf_insert, TopologicalSpace.Opens.coe_inf] using nonempty_preirreducible_inter (V j).isOpen (s.inf V).isOpen (hV j) ih

theorem hasRelStableAffineCover_subgroupAction (L : Type u) [Field L] [IsAlgClosed L] (B : AbelianVariety L) (U₀ : B.toScheme.Opens)
    (hU₀ : IsAffineOpen U₀) (hne : Nonempty U₀) (G : FiniteFlatCommGroupScheme (Spec (.of L))) (i : G.toOver ⟶ B.toOver) [IsMonHom i] [Mono i] :
    let _ : ModObj G.toOver B.toOver := subgroupActionModObj i
    HasRelStableAffineCover (snd G.toOver B.toOver).left (ModObj.smul (M := G.toOver) (X := B.toOver)).left := by
  classical
  let _ : ModObj G.toOver B.toOver := subgroupActionModObj i
  have : Mono (ModObj.leftSMul G.toOver B.toOver) := mono_leftSMul_subgroupAction i
  have := isEquivalenceRelation_groupAction G B.toOver; have := isFinite_groupAction_snd G B.toOver
  have := flat_groupAction_snd G B.toOver; have := locallyOfFinitePresentation_groupAction_snd G B.toOver
  refine hasRelStableAffineCover_of_forall_orbit_in_affineOpen fun x ↦ ?_
  have hfin : ((ModObj.smul (M := G.toOver) (X := B.toOver)).left '' ((snd G.toOver B.toOver).left ⁻¹' {x})).Finite := finite_orbit_of_isFinite x
  have : JacobsonSpace B.toScheme := LocallyOfFiniteType.jacobsonSpace B.toOver.hom
  have hpick (y : hfin.toFinset) : ∃ w ∈ closure ({y.1} : Set B.toScheme), IsClosed ({w} : Set B.toScheme) :=
    let ⟨w, hw, hc⟩ := nonempty_inter_closedPoints ⟨y.1, subset_closure rfl⟩ isClosed_closure.isLocallyClosed; ⟨w, hw, mem_closedPoints_iff.mp hc⟩
  choose w hw_mem hw_closed using hpick
  let p (y : hfin.toFinset) : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver := Over.homMk (pointOfClosedPoint B.toOver.hom (w y) (hw_closed y))
    (by simpa only [Over.tensorUnit_hom] using pointOfClosedPoint_comp B.toOver.hom (w y) (hw_closed y))
  let f (y : hfin.toFinset) : B.toOver ⟶ B.toOver := (𝟙 B.toOver) * (toUnit B.toOver ≫ p y)
  let finv (y : hfin.toFinset) : B.toOver ⟶ B.toOver := (𝟙 B.toOver) * (toUnit B.toOver ≫ (p y)⁻¹)
  have hf_inv (y : hfin.toFinset) : finv y ≫ f y = 𝟙 B.toOver := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (finv y ≫ toUnit B.toOver) (toUnit B.toOver), _root_.mul_assoc, ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one]; exact _root_.mul_one _
  let V (y : hfin.toFinset) : B.toScheme.Opens := (f y).left ⁻¹ᵁ U₀
  have hV_ne (y : hfin.toFinset) : (V y : Set B.toScheme).Nonempty := let ⟨u₀, hu₀⟩ := hne; ⟨(finv y).left u₀, by change ((finv y).left ≫ (f y).left) u₀ ∈ U₀; rw [← Over.comp_left, hf_inv y, Over.id_left]; simpa using hu₀⟩
  obtain ⟨a_pt, ha_pt, ha_mem⟩ := IsLocallyClosed.exists_rationalPoint_mem (Finset.univ.inf V).isOpen.isLocallyClosed B.toOver.hom (nonempty_finset_inf_opens V hV_ne Finset.univ)
  let a : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver := Over.homMk a_pt (by simpa only [Over.tensorUnit_hom] using ha_pt)
  have : IsIso (leftTranslation a).hom.left := ((Over.forget (Spec (.of L))).mapIso (leftTranslation a)).isIso_hom
  refine ⟨(leftTranslation a).hom.left ⁻¹ᵁ U₀, hU₀.preimage_of_isIso _, fun y hy ↦ ?_⟩
  let ys : hfin.toFinset := ⟨y, hfin.mem_toFinset.mpr hy⟩
  have hcomm : p ys ≫ (leftTranslation a).hom = a ≫ f ys := by
    rw [comp_leftTranslation_hom]; dsimp [f]; rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (a ≫ toUnit B.toOver) (𝟙 _), Category.id_comp, toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp]
  have hw_hit : (leftTranslation a).hom.left (w ys) ∈ U₀ := by
    rw [← pointOfClosedPoint_apply B.toOver.hom (w ys) (hw_closed ys) (IsLocalRing.closedPoint L)]
    change ((p ys).left ≫ (leftTranslation a).hom.left) (IsLocalRing.closedPoint L) ∈ U₀; rw [← Over.comp_left, hcomm, Over.comp_left]; exact (Finset.inf_le (Finset.mem_univ ys) : Finset.univ.inf V ≤ V ys) ha_mem
  have hw_cl : (leftTranslation a).hom.left (w ys) ∈ closure ({(leftTranslation a).hom.left y} : Set B.toScheme) := by
    simpa [Set.image_singleton] using (image_closure_subset_closure_image (leftTranslation a).hom.left.continuous (s := ({y} : Set B.toScheme))) ⟨w ys, hw_mem ys, rfl⟩
  rcases mem_closure_iff.mp hw_cl U₀ U₀.isOpen hw_hit with ⟨_, hzU₀, hzeq⟩; rw [Set.mem_singleton_iff] at hzeq; change (leftTranslation a).hom.left y ∈ U₀; rwa [← hzeq]

private lemma surjective_specMap_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f] {U : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    Function.Surjective (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) := fun z ↦ by
  obtain ⟨x, hx⟩ := f.surjective (hU.fromSpec z)
  obtain ⟨w, hw⟩ := hV.range_fromSpec.ge (show x ∈ f ⁻¹ᵁ U by change f x ∈ (U : Set Y); rw [hx, ← hU.range_fromSpec]; exact Set.mem_range_self z)
  refine ⟨w, hU.fromSpec.isOpenEmbedding.injective ?_⟩; change (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl) ≫ hU.fromSpec) w = hU.fromSpec z
  rw [IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl, Scheme.Hom.comp_apply, hw, hx]

private lemma finite_and_flat_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] {U : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.Finite ∧ (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.Flat := by
  let _ : IsAffine U := hU; let _ : IsAffine (f ⁻¹ᵁ U) := hV
  have := MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_morphismRestrict f U).flip inferInstance
  have := MorphismProperty.of_isPullback (P := @Flat) (isPullback_morphismRestrict f U).flip inferInstance
  have hspec_iso : Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl) = hV.isoSpec.inv ≫ (f ∣_ U) ≫ hU.isoSpec.hom := by
    rw [← Category.assoc, ← (by rw [← cancel_mono U.ι, Category.assoc, Category.assoc, IsAffineOpen.isoSpec_inv_ι,
      IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl, morphismRestrict_ι, IsAffineOpen.isoSpec_inv_ι_assoc] :
      Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl) ≫ hU.isoSpec.inv = hV.isoSpec.inv ≫ (f ∣_ U)), Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨(IsFinite.SpecMap_iff _).mp (by rw [hspec_iso]; infer_instance), Flat.SpecMap_iff.mp (by rw [hspec_iso]; infer_instance)⟩

lemma locallyOfFiniteType_of_isFinite_surjective_flat {L : Type u} [Field L] {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of L)) (πY : Y ⟶ Spec (.of L))
    (hcomm : f ≫ πY = πX) [IsFinite f] [Surjective f] [Flat f] [LocallyOfFiniteType πX] : LocallyOfFiniteType πY := by
  rw [(HasRingHomProperty.HasAffineProperty @LocallyOfFiniteType).iff_of_isAffine]; intro U
  let V : X.Opens := f ⁻¹ᵁ U.1; have hV : IsAffineOpen V := U.2.preimage f; let φ := f.appLE U.1 V le_rfl
  obtain ⟨hfin, hflat⟩ := finite_and_flat_appLE f U.2 hV
  have hinj : Function.Injective φ.hom := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hflat, surjective_specMap_appLE f U.2 hV⟩).injective
  let ψX := (Scheme.ΓSpecIso (.of L)).inv ≫ πX.appLE ⊤ V (by simp); let ψY := (Scheme.ΓSpecIso (.of L)).inv ≫ πY.appLE ⊤ U.1 (by simp)
  have hψ : ψY ≫ φ = ψX := by rw [Category.assoc, Scheme.Hom.appLE_comp_appLE f πY ⊤ U.1 V (by simp) le_rfl]; exact congrArg ((Scheme.ΓSpecIso (.of L)).inv ≫ ·) (Scheme.Hom.congr_appLE _ hcomm _ _ _ _)
  let _ : Algebra L Γ(Y, U.1) := ψY.hom.toAlgebra; let _ : Algebra Γ(Y, U.1) Γ(X, V) := φ.hom.toAlgebra; let _ : Algebra L Γ(X, V) := ψX.hom.toAlgebra
  have : IsScalarTower L Γ(Y, U.1) Γ(X, V) := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hψ.symm)
  have hftX : (πX.appLE ⊤ V (by simp)).hom.FiniteType := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) πX inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (by simp)
  have hfgX : (⊤ : Subalgebra L Γ(X, V)).FG := (RingHom.finiteType_algebraMap.mp (by rw [RingHom.algebraMap_toAlgebra]; exact (RingHom.finiteType_respectsIso.cancel_left_isIso _ _).mpr hftX)).1
  have hψY : ψY.hom.FiniteType := by rw [← RingHom.algebraMap_toAlgebra ψY.hom, RingHom.finiteType_algebraMap]; exact ⟨fg_of_fg_of_fg L Γ(Y, U.1) Γ(X, V) hfgX ((RingHom.finite_algebraMap.mp hfin).fg_top) hinj⟩
  rw [show ψY = (Scheme.ΓSpecIso (.of L)).inv ≫ πY.appLE ⊤ U.1 (by simp) from rfl, CommRingCat.hom_comp] at hψY; exact (RingHom.finiteType_respectsIso.cancel_left_isIso _ _).mp hψY

private lemma topologicalKrullDim_isAffineOpen_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    topologicalKrullDim (U : Set X) = topologicalKrullDim (Spec Γ(X, U)) := by
  have := hU.isOpenImmersion_fromSpec; have hh := (hU.fromSpec.isOpenEmbedding.isEmbedding.homeomorphImage Set.univ).isHomeomorph.topologicalKrullDim_eq
  rw [Set.image_univ, hU.range_fromSpec] at hh; exact hh.symm.trans (Homeomorph.Set.univ (Spec Γ(X, U))).isHomeomorph.topologicalKrullDim_eq

lemma topologicalKrullDim_eq_of_isFinite_surjective_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Surjective f] [Flat f] : topologicalKrullDim Y = topologicalKrullDim X := by
  have hU (U : Y.affineOpens) : topologicalKrullDim (U.1 : Set Y) = topologicalKrullDim (f ⁻¹ᵁ U.1 : Set X) := by
    have hV : IsAffineOpen (f ⁻¹ᵁ U.1) := U.2.preimage f; let φ := f.appLE U.1 (f ⁻¹ᵁ U.1) le_rfl
    obtain ⟨hfin, hflat⟩ := finite_and_flat_appLE f U.2 hV
    have hff := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hflat, surjective_specMap_appLE f U.2 hV⟩
    let _ : Algebra Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := φ.hom.toAlgebra; have : Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := RingHom.finite_algebraMap.mp hfin
    have : Algebra.IsIntegral Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := Algebra.IsIntegral.of_finite _ _; have : FaithfulSMul Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hff.injective
    have hring : topologicalKrullDim (Spec Γ(Y, U.1)) = topologicalKrullDim (Spec Γ(X, f ⁻¹ᵁ U.1)) := by
      simpa only [topologicalKrullDim_Spec] using (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := Γ(Y, U.1)) (S := Γ(X, f ⁻¹ᵁ U.1))).symm
    exact (topologicalKrullDim_isAffineOpen_eq U.2).trans (hring.trans (topologicalKrullDim_isAffineOpen_eq hV).symm)
  rw [topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun U : Y.affineOpens ↦ U.1.ι) (fun U ↦ U.1.isOpenEmbedding)
      (fun y ↦ let ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y); ⟨⟨U, hU⟩, ⟨y, hy⟩, rfl⟩),
    topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun U : Y.affineOpens ↦ (f ⁻¹ᵁ U.1).ι) (fun U ↦ (f ⁻¹ᵁ U.1).isOpenEmbedding)
      (fun x ↦ let ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x)); ⟨⟨U, hU⟩, ⟨x, hx⟩, rfl⟩)]
  exact iSup_congr hU

theorem finrank_zariskiTangentSpace_quotient_ge (L : Type u) [Field L] (B : AbelianVariety L) (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom]
    (Q : Over (Spec (.of L))) (π : B.toOver ⟶ Q) [IsFinite π.left] [Flat π.left] [Surjective π.left] :
    let q₀sec : Spec (.of L) ⟶ Q.left := B.zeroSection ≫ π.left
    let q₀ : Q.left := q₀sec (IsLocalRing.closedPoint L)
    let hq₀sec : q₀sec ≫ Q.hom = 𝟙 (Spec (.of L)) := by rw [Category.assoc, Over.w π, B.zeroSection_comp_toOver_hom]
    letI : Module L (ZariskiTangentSpace Q.left q₀) := Module.compHom (ZariskiTangentSpace Q.left q₀) (residueFieldRingEquivOfSection hq₀sec).symm.toRingHom
    g ≤ Module.finrank L (ZariskiTangentSpace Q.left q₀) := by
  intro q₀sec q₀ hq₀sec
  let _ : Module L (ZariskiTangentSpace Q.left q₀) := Module.compHom (ZariskiTangentSpace Q.left q₀) (residueFieldRingEquivOfSection hq₀sec).symm.toRingHom
  have hltQ := locallyOfFiniteType_of_isFinite_surjective_flat π.left B.toOver.hom Q.hom (Over.w π)
  have : IrreducibleSpace Q.left := {
    isPreirreducible_univ := by simpa [π.left.surjective.range_eq] using
      ((IrreducibleSpace.isIrreducible_univ B.toScheme).image π.left π.left.continuous.continuousOn).isPreirreducible
    toNonempty := ⟨π.left (Classical.arbitrary B.toScheme)⟩ }
  have : IsProper π.left := inferInstance
  have hcl : IsClosed ({q₀} : Set Q.left) := by
    have hq₀ : q₀ = π.left B.zeroPoint := by change π.left (B.zeroSection (IsLocalRing.closedPoint L)) = π.left B.zeroPoint; rw [B.zeroPoint_def]
    rw [show ({q₀} : Set Q.left) = π.left '' {B.zeroPoint} by rw [hq₀, Set.image_singleton]]; exact π.left.isClosedMap _ B.isClosed_singleton_zeroPoint
  have hdimB : topologicalKrullDim B.toScheme = g := @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension L _ B.toScheme B.toOver.hom inferInstance g inferInstance
  have hstalk : ringKrullDim (Q.left.presheaf.stalk q₀) = (g : WithBot ℕ∞) := by
    rw [ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed Q.hom hcl, topologicalKrullDim_eq_of_isFinite_surjective_flat π.left, hdimB]
  have : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  have hle_nat : g ≤ Module.finrank (IsLocalRing.ResidueField (Q.left.presheaf.stalk q₀)) (ZariskiCotangentSpace Q.left q₀) := by
    simpa only [hstalk, Nat.cast_le] using (ringKrullDim_le_spanFinrank_maximalIdeal (Q.left.presheaf.stalk q₀)).trans_eq (congrArg Nat.cast (IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace _))
  have hrank : Module.finrank L (ZariskiTangentSpace Q.left q₀) = Module.finrank (IsLocalRing.ResidueField (Q.left.presheaf.stalk q₀)) (ZariskiTangentSpace Q.left q₀) := by
    simpa only [Cardinal.toNat_lift, Module.finrank] using congrArg Cardinal.toNat <|
      lift_rank_eq_of_equiv_equiv (residueFieldRingEquivOfSection hq₀sec).symm (AddEquiv.refl _) (residueFieldRingEquivOfSection hq₀sec).symm.bijective (fun _ _ ↦ rfl)
  exact hle_nat.trans_eq (Subspace.dual_finrank_eq.symm.trans hrank.symm)
end QuotientAndDim

section DescentHelpers
abbrev unitSec {L : Type u} [Field L] (B : AbelianVariety L) (T : Over (Spec (.of L))) : T.left ⟶ (T ⊗ B.toOver).left :=
  baseChangeSection B.toOver.hom η[B.toOver].left (η[B.toOver].w.trans Over.tensorUnit_hom) T

lemma injective_appTop_unitSec {L : Type u} [Field L] (B : AbelianVariety L) (T : Over (Spec (.of L))) : Function.Injective (unitSec B T).appTop.hom := by
  have : IsIso (pullback.fst T.hom B.toOver.hom).appTop := Scheme.Hom.isIso_app_pullback_fst_of_geometricallyReduced_of_geometricallyConnected B.toOver.hom T.hom ⊤
  exact injective_appTop_of_section_of_surjective (pullback.fst T.hom B.toOver.hom) _ (baseChangeSection_fst B.toOver.hom η[B.toOver].left (η[B.toOver].w.trans Over.tensorUnit_hom) T) (ConcreteCategory.bijective_of_isIso (pullback.fst T.hom B.toOver.hom).appTop).2

lemma unitSec_comp_whiskerRight {L : Type u} [Field L] (B : AbelianVariety L) {T' T : Over (Spec (.of L))} (g : T' ⟶ T) :
    unitSec B T' ≫ (g ▷ B.toOver).left = g.left ≫ unitSec B T := by
  have hmap : ((Over.pullback B.toOver.hom).map g).left = (g ▷ B.toOver).left := by apply pullback.hom_ext <;> simp
  rw [← hmap]; exact baseChangeSection_comp_pullback_map B.toOver.hom η[B.toOver].left (η[B.toOver].w.trans Over.tensorUnit_hom) g

lemma isPullback_whiskerRight {S : Scheme.{u}} {T' T B : Over S} (f : T' ⟶ T) : IsPullback (f ▷ B).left (fst T' B).left (fst T B).left f.left := by
  refine IsPullback.of_right ?_ (by simp only [← Over.comp_left, whiskerRight_fst]) (IsPullback.of_hasPullback T.hom B.hom).flip
  have h1 : (f ▷ B).left ≫ pullback.snd T.hom B.hom = pullback.snd T'.hom B.hom := by change (f ▷ B ≫ snd T B).left = (snd T' B).left; rw [whiskerRight_snd]
  rw [h1, Over.w f]; exact (IsPullback.of_hasPullback T'.hom B.hom).flip

def chosenPullbackTensor {S : Scheme.{u}} {B : Over S} {T₁ T₂ T₀ : Over S} (f₁ : T₁ ⟶ T₀) (f₂ : T₂ ⟶ T₀) : ChosenPullback (f₁ ▷ B).left (f₂ ▷ B).left :=
  let P := Over.mk (pullback.fst f₁.left f₂.left ≫ T₁.hom); let p₁ : P ⟶ T₁ := Over.homMk (pullback.fst f₁.left f₂.left) rfl
  let p₂ : P ⟶ T₂ := Over.homMk (pullback.snd f₁.left f₂.left) (by rw [← Over.w f₂, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w f₁]; rfl)
  have hw : (p₁ ▷ B).left ≫ (f₁ ▷ B).left = (p₂ ▷ B).left ≫ (f₂ ▷ B).left := by simp only [← Over.comp_left, ← MonoidalCategory.comp_whiskerRight]; congr 2; exact Over.OverMorphism.ext pullback.condition
  have hwf (X Y : Over S) (f : X ⟶ Y) : (f ▷ B).left ≫ pullback.fst Y.hom B.hom = pullback.fst X.hom B.hom ≫ f.left := by change (f ▷ B ≫ fst Y B).left = (fst X B).left ≫ f.left; rw [whiskerRight_fst]; rfl
  have hws (X Y : Over S) (f : X ⟶ Y) : (f ▷ B).left ≫ pullback.snd Y.hom B.hom = pullback.snd X.hom B.hom := by change (f ▷ B ≫ snd Y B).left = (snd X B).left; rw [whiskerRight_snd]
  { pullback := (P ⊗ B).left, p₁ := (p₁ ▷ B).left, p₂ := (p₂ ▷ B).left, condition := hw, p := (p₁ ▷ B).left ≫ (f₁ ▷ B).left, hp₁ := rfl
    isLimit := PullbackCone.IsLimit.mk hw
      (fun s ↦ pullback.lift (pullback.lift (s.fst ≫ pullback.fst T₁.hom B.hom) (s.snd ≫ pullback.fst T₂.hom B.hom) (by rw [Category.assoc, Category.assoc, ← hwf T₁ T₀ f₁, ← hwf T₂ T₀ f₂, reassoc_of% s.condition]))
        (s.fst ≫ pullback.snd T₁.hom B.hom) (by rw [Category.assoc, show P.hom = pullback.fst f₁.left f₂.left ≫ T₁.hom from rfl, pullback.lift_fst_assoc, Category.assoc, pullback.condition]))
      (fun s ↦ pullback.hom_ext (by rw [Category.assoc, hwf, pullback.lift_fst_assoc]; exact pullback.lift_fst _ _ _) (by rw [Category.assoc, hws, pullback.lift_snd]))
      (fun s ↦ pullback.hom_ext (by rw [Category.assoc, hwf, pullback.lift_fst_assoc]; exact pullback.lift_snd _ _ _) (by rw [Category.assoc, hws, pullback.lift_snd, ← hws T₁ T₀ f₁, ← Category.assoc, s.condition, Category.assoc, hws T₂ T₀ f₂]))
      (fun s m hm₁ hm₂ ↦ pullback.hom_ext (pullback.hom_ext (by rw [pullback.lift_fst, pullback.lift_fst, ← hm₁]; symm; rw [Category.assoc, hwf]; rfl) (by rw [pullback.lift_fst, pullback.lift_snd, ← hm₂]; symm; rw [Category.assoc, hwf]; rfl)) (by rw [pullback.lift_snd, ← hm₁, Category.assoc, hws])) }

def sqTensor {S : Scheme.{u}} {B T T' : Over S} (p : T' ⟶ T) : ∀ _ _ : PUnit.{u + 1}, ChosenPullback (p ▷ B).left (p ▷ B).left := fun _ _ ↦ chosenPullbackTensor p p

def sq₃Tensor {S : Scheme.{u}} {B T T' : Over S} (p : T' ⟶ T) :
    ∀ _ _ _ : PUnit.{u + 1}, ChosenPullback₃ (sqTensor (B := B) p PUnit.unit PUnit.unit)
        (sqTensor (B := B) p PUnit.unit PUnit.unit) (sqTensor (B := B) p PUnit.unit PUnit.unit) :=
  let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom); let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
  let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
  let c₃ := chosenPullbackTensor (B := B) q₂ q₁; let sq := sqTensor (B := B) p PUnit.unit PUnit.unit
  let P₃ := Over.mk (pullback.fst q₂.left q₁.left ≫ T₂.hom)
  let r₁ : P₃ ⟶ T₂ := Over.homMk (pullback.fst q₂.left q₁.left) rfl
  let r₂ : P₃ ⟶ T₂ := Over.homMk (pullback.snd q₂.left q₁.left) (by rw [← Over.w q₁, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w q₂]; rfl)
  let ℓ₁₃ : P₃ ⟶ T₂ := Over.homMk (pullback.lift (r₁ ≫ q₁).left (r₂ ≫ q₂).left (by
    have hp₁₂ : q₁.left ≫ p.left = q₂.left ≫ p.left := pullback.condition; have hr : r₁.left ≫ q₂.left = r₂.left ≫ q₁.left := pullback.condition
    rw [Over.comp_left, Over.comp_left, Category.assoc, hp₁₂, ← Category.assoc, hr, Category.assoc, hp₁₂, Category.assoc]))
    (by change (pullback.lift _ _ _ ≫ pullback.fst p.left p.left) ≫ T'.hom = r₁.left ≫ pullback.fst p.left p.left ≫ T'.hom; rw [pullback.lift_fst]; rfl)
  have hℓ₁ : (ℓ₁₃ ▷ B).left ≫ (q₁ ▷ B).left = c₃.p₁ ≫ sq.p₁ := by
    change (ℓ₁₃ ▷ B ≫ q₁ ▷ B).left = (r₁ ▷ B ≫ q₁ ▷ B).left; simp only [← MonoidalCategory.comp_whiskerRight]; congr 2; apply Over.OverMorphism.ext; simp [ℓ₁₃, q₁]
  have hℓ₂ : (ℓ₁₃ ▷ B).left ≫ (q₂ ▷ B).left = c₃.p₂ ≫ sq.p₂ := by
    change (ℓ₁₃ ▷ B ≫ q₂ ▷ B).left = (r₂ ▷ B ≫ q₂ ▷ B).left; simp only [← MonoidalCategory.comp_whiskerRight]; congr 2; apply Over.OverMorphism.ext; simp [ℓ₁₃, q₂]
  fun _ _ _ ↦
    { chosenPullback := c₃, p := c₃.p₁ ≫ sq.p, p₁ := c₃.p₁ ≫ sq.p₁, p₃ := c₃.p₂ ≫ sq.p₂, hp₁ := rfl, hp₃ := rfl
      l := { f := (ℓ₁₃ ▷ B).left, f_p₁ := hℓ₁, f_p₂ := hℓ₂, f_p := by
               have hℓ₁' : (ℓ₁₃ ▷ B).left ≫ sq.p₁ = c₃.p₁ ≫ sq.p₁ := hℓ₁
               rw [← sq.hp₁]; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (p ▷ B).left) hℓ₁').trans (Category.assoc _ _ _)) } }

lemma pullbackRigidification_congr {T Y T' Y' : Scheme.{u}} {s : T ⟶ Y} {s' : T' ⟶ Y'} {h₁ h₂ : Y' ⟶ Y} {g₁ g₂ : T' ⟶ T}
    (hh : h₁ = h₂) (hg : g₁ = g₂) (w₁ : s' ≫ h₁ = g₁ ≫ s) (w₂ : s' ≫ h₂ = g₂ ≫ s) (L : Y.Modules) (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackCongr hh).hom.app L) ≫ (RigidifiedLineBundle.pullbackRigidification w₂ L α).hom = (RigidifiedLineBundle.pullbackRigidification w₁ L α).hom := by subst hh hg; simp [Scheme.Modules.pullbackCongr]

lemma pullbackRigidification_congr_inv {T Y T' Y' : Scheme.{u}} {s : T ⟶ Y} {s' : T' ⟶ Y'} {h₁ h₂ : Y' ⟶ Y} {g₁ g₂ : T' ⟶ T}
    (hh : h₁ = h₂) (hg : g₁ = g₂) (w₁ : s' ≫ h₁ = g₁ ≫ s) (w₂ : s' ≫ h₂ = g₂ ≫ s) (L : Y.Modules) (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackCongr hh).inv.app L) ≫ (RigidifiedLineBundle.pullbackRigidification w₁ L α).hom = (RigidifiedLineBundle.pullbackRigidification w₂ L α).hom := by subst hh hg; simp [Scheme.Modules.pullbackCongr]

lemma pullbackRigidification_pullComp {T Y T' Y' T₁ X₁ T₂ X₂ : Scheme.{u}} {s : T ⟶ Y} {s' : T' ⟶ Y'} {g : Y' ⟶ Y} {g₀ : T' ⟶ T}
    (w : s' ≫ g = g₀ ≫ s) {s₁ : T₁ ⟶ X₁} {s₂ : T₂ ⟶ X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₀₁ : T ⟶ T₁} {f₀₂ : T ⟶ T₂}
    (w₁ : s ≫ f₁ = f₀₁ ≫ s₁) (w₂ : s ≫ f₂ = f₀₂ ≫ s₂) (w'₁ : s' ≫ g ≫ f₁ = (g₀ ≫ f₀₁) ≫ s₁) (w'₂ : s' ≫ g ≫ f₂ = (g₀ ≫ f₀₂) ≫ s₂)
    {M₁ : X₁.Modules} {M₂ : X₂.Modules} (α₁ : (Scheme.Modules.pullback s₁).obj M₁ ≅ 𝟙_ T₁.Modules)
    (α₂ : (Scheme.Modules.pullback s₂).obj M₂ ≅ 𝟙_ T₂.Modules) (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (hφ : (Scheme.Modules.pullback s).map φ ≫ (RigidifiedLineBundle.pullbackRigidification w₂ M₂ α₂).hom = (RigidifiedLineBundle.pullbackRigidification w₁ M₁ α₁).hom) :
    (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp g f₁).inv.app M₁ ≫ (Scheme.Modules.pullback g).map φ ≫ (Scheme.Modules.pullbackComp g f₂).hom.app M₂) ≫
        (RigidifiedLineBundle.pullbackRigidification w'₂ M₂ α₂).hom = (RigidifiedLineBundle.pullbackRigidification w'₁ M₁ α₁).hom := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, RigidifiedLineBundle.pullbackRigidification_comp w₂ w w'₂ M₂ α₂,
    RigidifiedLineBundle.pullbackRigidification_naturality w φ _ _ hφ, ← RigidifiedLineBundle.pullbackRigidification_comp w₁ w w'₁ M₁ α₁,
    ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

lemma pullbackRigidification_pullHom' {L : Type u} [Field L] (B : AbelianVariety L) {T T' : Over (Spec (.of L))} (p : T' ⟶ T) (L₁ L₂ : RigidifiedLineBundle (unitSec B T'))
    (φ : (Scheme.Modules.pullback (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).p₁).obj L₁.lineBundle.obj ⟶
      (Scheme.Modules.pullback (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).p₂).obj L₂.lineBundle.obj)
    (hφ : let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom)
      let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
      let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
      (Scheme.Modules.pullback (unitSec B T₂)).map φ ≫ (RigidifiedLineBundle.pullbackRigidification (unitSec_comp_whiskerRight B q₂) L₂.lineBundle.obj L₂.rigidification).hom =
        (RigidifiedLineBundle.pullbackRigidification (unitSec_comp_whiskerRight B q₁) L₁.lineBundle.obj L₁.rigidification).hom)
    {T₀ : Over (Spec (.of L))} (g₁ g₂ : T₀ ⟶ T') (hg : g₁ ≫ p = g₂ ≫ p) {f₁ f₂ : (T₀ ⊗ B.toOver).left ⟶ (T' ⊗ B.toOver).left}
    (hf₁ : (g₁ ▷ B.toOver).left = f₁) (hf₂ : (g₂ ▷ B.toOver).left = f₂) (w₁ : unitSec B T₀ ≫ f₁ = g₁.left ≫ unitSec B T') (w₂ : unitSec B T₀ ≫ f₂ = g₂.left ≫ unitSec B T') :
    let Dp : PUnit.{u + 1} → ((T' ⊗ B.toOver).left ⟶ (T ⊗ B.toOver).left) := fun _ ↦ (p ▷ B.toOver).left
    let M₁ : QuasicoherentSheaf (T' ⊗ B.toOver).left := ⟨L₁.lineBundle.obj, InvertibleSheaf.isQuasicoherent_obj L₁.lineBundle⟩
    let M₂ : QuasicoherentSheaf (T' ⊗ B.toOver).left := ⟨L₂.lineBundle.obj, InvertibleSheaf.isQuasicoherent_obj L₂.lineBundle⟩
    let dhom : ∀ i j : PUnit.{u + 1}, (Descent.qcohPseudofunctor.map (sqTensor (B := B.toOver) p i j).p₁.op.toLoc).toFunctor.obj M₁ ⟶
        (Descent.qcohPseudofunctor.map (sqTensor (B := B.toOver) p i j).p₂.op.toLoc).toFunctor.obj M₂ := fun _ _ ↦ ObjectProperty.homMk φ
    have hfw : f₁ ≫ Dp PUnit.unit = f₂ ≫ Dp PUnit.unit := by rw [← hf₁, ← hf₂]; simp only [Dp, ← Over.comp_left, ← MonoidalCategory.comp_whiskerRight, hg]
    (Scheme.Modules.pullback (unitSec B T₀)).map (Pseudofunctor.DescentData'.pullHom' (F := Descent.qcohPseudofunctor) (f := Dp) dhom (f₁ ≫ Dp PUnit.unit) (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ rfl hfw.symm).hom ≫
      (RigidifiedLineBundle.pullbackRigidification w₂ L₂.lineBundle.obj L₂.rigidification).hom = (RigidifiedLineBundle.pullbackRigidification w₁ L₁.lineBundle.obj L₁.rigidification).hom := by
  subst hf₁ hf₂; intro Dp M₁ M₂ dhom hfw
  let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom); let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
  let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
  let ℓ : T₀ ⟶ T₂ := Over.homMk (pullback.lift g₁.left g₂.left (by rw [← Over.comp_left, ← Over.comp_left, hg])) (by simp [T₂])
  have hℓ₁ : ℓ ≫ q₁ = g₁ := Over.OverMorphism.ext (by simp [ℓ, q₁]); have hℓ₂ : ℓ ≫ q₂ = g₂ := Over.OverMorphism.ext (by simp [ℓ, q₂])
  have h₁ : (ℓ ▷ B.toOver).left ≫ (q₁ ▷ B.toOver).left = (g₁ ▷ B.toOver).left := by simp only [← Over.comp_left, ← MonoidalCategory.comp_whiskerRight, hℓ₁]
  have h₂ : (ℓ ▷ B.toOver).left ≫ (q₂ ▷ B.toOver).left = (g₂ ▷ B.toOver).left := by simp only [← Over.comp_left, ← MonoidalCategory.comp_whiskerRight, hℓ₂]
  let g_lift := (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).isPullback.lift (g₁ ▷ B.toOver).left (g₂ ▷ B.toOver).left hfw
  have hlift : g_lift = (ℓ ▷ B.toOver).left := (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).isPullback.hom_ext ((IsPullback.lift_fst _ _ _ _).trans h₁.symm) ((IsPullback.lift_snd _ _ _ _).trans h₂.symm)
  have hw_lift : unitSec B T₀ ≫ g_lift = ℓ.left ≫ unitSec B T₂ := by rw [hlift]; exact unitSec_comp_whiskerRight B ℓ
  have hw₁ : unitSec B T₀ ≫ g_lift ≫ (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).p₁ = (ℓ.left ≫ q₁.left) ≫ unitSec B T' := by rw [IsPullback.lift_fst, show ℓ.left ≫ q₁.left = g₁.left from congrArg CommaMorphism.left hℓ₁]; exact w₁
  have hw₂ : unitSec B T₀ ≫ g_lift ≫ (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).p₂ = (ℓ.left ≫ q₂.left) ≫ unitSec B T' := by rw [IsPullback.lift_snd, show ℓ.left ≫ q₂.left = g₂.left from congrArg CommaMorphism.left hℓ₂]; exact w₂
  let hqph := Descent.qcohPseudofunctor_pullHom_hom (M₁ := M₁) (M₂ := M₂) (dhom PUnit.unit PUnit.unit) g_lift _ _ (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
  let hmpm := Descent.modulesPseudofunctor_pullHom (M₁ := L₁.lineBundle.obj) (M₂ := L₂.lineBundle.obj) (dhom PUnit.unit PUnit.unit).hom g_lift _ _ (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
  dsimp only [Pseudofunctor.DescentData'.pullHom']; rw [hqph.trans hmpm]
  change (Scheme.Modules.pullback (unitSec B T₀)).map ((Scheme.Modules.pullbackCongr (IsPullback.lift_fst _ _ _ _)).inv.app _ ≫ (Scheme.Modules.pullbackComp g_lift _).inv.app _ ≫ (Scheme.Modules.pullback g_lift).map φ ≫ (Scheme.Modules.pullbackComp g_lift _).hom.app _ ≫ (Scheme.Modules.pullbackCongr (IsPullback.lift_snd _ _ _ _)).hom.app _) ≫ _ = _
  have hpc := pullbackRigidification_pullComp hw_lift (unitSec_comp_whiskerRight B q₁) (unitSec_comp_whiskerRight B q₂) hw₁ hw₂ L₁.rigidification L₂.rigidification φ hφ
  simp only [Functor.map_comp, Category.assoc] at hpc
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  erw [pullbackRigidification_congr (IsPullback.lift_snd _ _ _ _) (congrArg CommaMorphism.left hℓ₂) hw₂ w₂ L₂.lineBundle.obj L₂.rigidification, hpc]
  exact pullbackRigidification_congr_inv (IsPullback.lift_fst _ _ _ _) (congrArg CommaMorphism.left hℓ₁) hw₁ w₁ L₁.lineBundle.obj L₁.rigidification

lemma module_free_of_sqZero {S R : Type u} [CommRing S] [CommRing R] (p : S →+* R) (σ : R →+* S) (hpσ : p.comp σ = RingHom.id R)
    (hsq : (RingHom.ker p) ^ 2 = ⊥) (M : Type u) [AddCommGroup M] [Module S M] [Module.Invertible S M]
    (hM : CommRing.Pic.mapRingHom p (CommRing.Pic.mk S M) = 1) : Module.Free S M := by
  algebraize [p]; rw [← RingHom.algebraMap_toAlgebra p, CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapAlgebra_apply] at hM
  let eBase := LinearEquiv.baseChange S R _ M (CommRing.Pic.mk.linearEquiv S M); have : Module.Invertible R (TensorProduct S R M) := Module.Invertible.congr eBase
  have hmk : CommRing.Pic.mk R (TensorProduct S R M) = 1 := by rw [← hM, CommRing.Pic.mk_eq_mk_iff]; exact ⟨eBase.symm⟩
  obtain ⟨e₀⟩ := (Module.Invertible.free_iff_linearEquiv (R := R) (M := TensorProduct S R M)).mp (CommRing.Pic.mk_eq_one_iff_free.mp hmk)
  let I := RingHom.ker p; let Q := M ⧸ (I • (⊤ : Submodule S M))
  have hs_ann {s : S} (hs : s ∈ I) {w : M} (hw : w ∈ I • (⊤ : Submodule S M)) : s • w = 0 := Submodule.smul_induction_on hw
    (fun a ha _ _ ↦ have hz : s * a = 0 := Ideal.mem_bot.mp (by rw [← hsq, pow_two]; exact Ideal.mul_mem_mul hs ha); by rw [smul_smul, hz, zero_smul]) (fun _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
  have hsmul_Q (s : S) (m : M) : s • (Submodule.Quotient.mk m : Q) = σ (p s) • Submodule.Quotient.mk m := by
    rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (by rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hpσ, RingHom.id_apply, sub_self]) trivial
  let qMap : TensorProduct S R M →ₗ[S] Q := TensorProduct.lift
    { toFun := fun r ↦ { toFun := fun m ↦ σ r • Submodule.Quotient.mk m, map_add' := fun _ _ ↦ by rw [Submodule.Quotient.mk_add, smul_add]
                         map_smul' := fun s m ↦ by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_comm (σ r) s, Submodule.Quotient.mk_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun m ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_smul, LinearMap.add_apply]
      map_smul' := fun s r ↦ LinearMap.ext fun m ↦ by change σ (p s * r) • (Submodule.Quotient.mk m : Q) = s • (σ r • Submodule.Quotient.mk m); rw [map_mul, mul_smul, smul_comm (σ (p s)) (σ r), ← hsmul_Q s m, smul_comm] }
  have htmul (s : S) (y : M) : (1 : R) ⊗ₜ[S] (s • y) = p s • ((1 : R) ⊗ₜ[S] y) := by rw [← TensorProduct.smul_tmul s (1 : R) y, Algebra.smul_def, _root_.mul_one, RingHom.algebraMap_toAlgebra, TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
  have hsurj : ∀ z : TensorProduct S R M, ∃ e : M, (1 : R) ⊗ₜ[S] e = z := fun z ↦ TensorProduct.inductionOn z
    (fun r m ↦ ⟨σ r • m, by rw [htmul, ← RingHom.comp_apply, hpσ, RingHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]⟩)
    (fun _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂, by rw [TensorProduct.tmul_add, hm₁, hm₂]⟩)
  obtain ⟨e, he⟩ := hsurj (e₀.symm 1); have he1 : e₀ ((1 : R) ⊗ₜ[S] e) = 1 := by rw [he, e₀.apply_symm_apply]
  have hsplit (m : M) : m - σ (e₀ ((1 : R) ⊗ₜ[S] m)) • e ∈ I • (⊤ : Submodule S M) :=
    have he0 : (1 : R) ⊗ₜ[S] (m - σ (e₀ ((1 : R) ⊗ₜ[S] m)) • e) = 0 := e₀.injective <| by
      rw [map_zero, TensorProduct.tmul_sub, map_sub, htmul, ← RingHom.comp_apply, hpσ, RingHom.id_apply, LinearEquiv.map_smul, he1, smul_eq_mul, _root_.mul_one, sub_self]
    (Submodule.Quotient.mk_eq_zero _).mp (by simpa only [qMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_smul, map_zero] using congrArg qMap he0)
  let φ : S →ₗ[S] M := LinearMap.toSpanSingleton S M e
  refine Module.Free.of_equiv (LinearEquiv.ofBijective φ (Module.Invertible.bijective_of_surjective fun m ↦ ?_))
  have hw : m - σ (e₀ ((1 : R) ⊗ₜ[S] m)) • e ∈ LinearMap.range φ :=
    Submodule.smul_induction_on (hsplit m)
      (fun a ha y _ ↦ ⟨a * σ (e₀ ((1 : R) ⊗ₜ[S] y)), eq_of_sub_eq_zero <| by rw [← neg_eq_zero, neg_sub, LinearMap.toSpanSingleton_apply, mul_smul, ← smul_sub, hs_ann ha (hsplit y)]⟩)
      (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  exact (Submodule.add_mem _ hw ⟨σ (e₀ ((1 : R) ⊗ₜ[S] m)), rfl⟩).imp fun x hx ↦ by dsimp only [φ] at hx ⊢; rw [hx, LinearMap.toSpanSingleton_apply, sub_add_cancel]

lemma subsingleton_lineBundleClass_of_sqZero {S R : Type u} [CommRing S] [Field R] (p : S →+* R) (σ : R →+* S) (hpσ : p.comp σ = RingHom.id R) (hsq : (RingHom.ker p) ^ 2 = ⊥) :
    Subsingleton (LineBundleClass (Spec (.of S))) := by
  suffices ∀ z : LineBundleClass (Spec (.of S)), z = 1 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro z; obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective z; rw [LineBundleClass.mk_eq_one_iff_free]
  exact module_free_of_sqZero p σ hpσ hsq _ (by rw [← LineBundleClass.specEquivPic_mk, ← LineBundleClass.specEquivPic_pullback]; exact Subsingleton.elim _ 1)
end DescentHelpers
end Lib.HilbertModularForms.Geometry.Crystalline