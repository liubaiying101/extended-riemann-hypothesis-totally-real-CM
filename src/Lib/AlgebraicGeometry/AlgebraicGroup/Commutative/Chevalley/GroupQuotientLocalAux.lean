module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientGlue
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Lib.HilbertModularForms.Geometry.Engine.EquivRelNormOpen
import Lib.HilbertModularForms.Geometry.Engine.EquivRelOrbitCover
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Auxiliary Lemmas for Local `H`-Torsor Quotient Existence (`GroupQuotientLocalAux`)

Provides pullback, finite-type descent, equivalence-relation, invariant-action, and cover-descent
lemmas used by `GroupQuotientLocal.exists_open_quotient_torsor`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

lemma hom_mul_comp {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {T M N : C} [MonObj M] [MonObj N] (a b : T ⟶ M) (f : M ⟶ N) [IsMonHom f] :
    (a * b) ≫ f = (a ≫ f) * (b ≫ f) :=
  map_mul (IsMonHom.monoidHom f T) a b

lemma hom_inv_comp {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {T G H : C} [GrpObj G] [GrpObj H] (a : T ⟶ G) (f : G ⟶ H) [IsMonHom f] :
    a⁻¹ ≫ f = (a ≫ f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← hom_mul_comp, inv_mul_cancel, Hom.one_def, Category.assoc, IsMonHom.one_hom]; rfl)

lemma tensorHom_mul {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {A B Y : C} [MonObj Y] (f : A ⟶ Y) (g : B ⟶ Y) :
    (f ⊗ₘ g) ≫ μ[Y] = (fst A B ≫ f) * (snd A B ≫ g) := by
  rw [Hom.mul_def]; congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp

universe u

lemma isPullback_id_tensor {S : Scheme.{u}} (Z : Over S) {X Y : Over S} (f : X ⟶ Y) :
    IsPullback (𝟙 Z ⊗ₘ f).left (snd Z X).left (snd Z Y).left f.left := by
  refine IsPullback.of_isLimit' ⟨by rw [← Over.comp_left, tensorHom_snd]; rfl⟩ <|
    PullbackCone.IsLimit.mk _
    (fun c ↦ pullback.lift (c.fst ≫ (fst Z Y).left) c.snd (by
      rw [Category.assoc, Over.w (fst Z Y), ← Over.w (snd Z Y), ← Category.assoc, c.condition,
        Category.assoc, Over.w f]))
    (fun c ↦ pullback.hom_ext
      (by rw [Category.assoc, ← Over.fst_left, ← Over.comp_left, tensorHom_fst]; simp)
      (by rw [Category.assoc, ← Over.snd_left, ← Over.comp_left, tensorHom_snd]
          simpa using c.condition.symm))
    (fun _ ↦ by simp)
    (fun c m hm₁ hm₂ ↦ pullback.hom_ext
      (by rw [pullback.lift_fst, ← hm₁, Category.assoc, ← Over.fst_left, ← Over.comp_left,
        tensorHom_fst, Over.comp_left, Over.id_left, Category.comp_id])
      (by simpa using hm₂))

lemma isPullback_tensor_left {S : Scheme.{u}} (A B : Over S) :
    IsPullback (fst A B).left (snd A B).left A.hom B.hom :=
  IsPullback.of_isLimit' ⟨pullback.condition⟩ <| PullbackCone.IsLimit.mk _
    (fun c ↦ (lift (Over.homMk c.fst (by simpa using c.condition) : Over.mk (c.snd ≫ B.hom) ⟶ A)
      (Over.homMk c.snd rfl : Over.mk (c.snd ≫ B.hom) ⟶ B)).left)
    (fun _ ↦ by simp) (fun _ ↦ by simp) fun c m hm₁ hm₂ ↦ by
      have hm : m ≫ (A ⊗ B).hom = c.snd ≫ B.hom := by
        rw [← Over.w (snd A B), ← Category.assoc, hm₂]
      exact congrArg CommaMorphism.left (show (Over.homMk m hm : Over.mk (c.snd ≫ B.hom) ⟶ A ⊗ B) =
          lift (Over.homMk c.fst (by simpa using c.condition)) (Over.homMk c.snd rfl) by
        ext1 <;> apply Over.OverMorphism.ext
        · simpa [Over.fst_left] using hm₁
        · simpa [Over.snd_left] using hm₂)

lemma isPullback_zero_slice {S : Scheme.{u}} (H : Over S) [GrpObj H]
    {X Y : Over S} (f : X ⟶ Y) :
    IsPullback (lift (toUnit X ≫ η[H]) (𝟙 X)).left f.left
      (𝟙 H ⊗ₘ f).left (lift (toUnit Y ≫ η[H]) (𝟙 Y)).left := by
  have hw : lift (toUnit X ≫ η[H]) (𝟙 X) ≫ (𝟙 H ⊗ₘ f) = f ≫ lift (toUnit Y ≫ η[H]) (𝟙 Y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [← Category.assoc]
  refine IsPullback.of_isLimit' ⟨congrArg Over.Hom.left hw⟩ <| PullbackCone.IsLimit.mk _
    (fun c ↦ c.fst ≫ (snd H X).left)
    (fun c ↦ pullback.hom_ext
      (by
        have h1 := congrArg (· ≫ (fst H Y).left) c.condition
        simp only [Category.assoc] at h1
        rw [← Over.comp_left, tensorHom_fst, Over.comp_left, Over.id_left, Category.comp_id,
          ← Over.comp_left, lift_fst, Over.comp_left, Over.toUnit_left] at h1
        simp only [Category.assoc]
        have hw1 : c.fst ≫ (snd H X).left ≫ X.hom = c.snd ≫ Y.hom := by
          rw [Over.w (snd H X), ← Over.w (𝟙 H ⊗ₘ f), ← Category.assoc, c.condition,
            Category.assoc, Over.w (lift (toUnit Y ≫ η[H]) (𝟙 Y))]
        rw [← Over.fst_left, ← Over.comp_left, lift_fst, Over.comp_left, Over.toUnit_left]
        exact (congrArg (· ≫ η[H].left) hw1).trans (by rw [Category.assoc, h1]))
      (by simp))
    (fun c ↦ by
      have h := congrArg (· ≫ (snd H Y).left) c.condition
      simpa [Category.assoc, ← Over.comp_left, tensorHom_snd] using h)
    (fun c m hm₁ _ ↦ by
      have := congrArg (· ≫ (snd H X).left) hm₁
      simpa [Category.assoc, ← Over.comp_left] using this)

lemma finiteType_of_comp_finite {K C A : Type u} [Field K] [CommRing C] [CommRing A]
    (f : K →+* C) (g : C →+* A) (hg_inj : Function.Injective g) (hg_fin : g.Finite)
    (hcomp : (g.comp f).FiniteType) : f.FiniteType := by
  classical
  algebraize [f, g, g.comp f]
  have : IsScalarTower K C A := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp hcomp
  have : Module.Finite C A := RingHom.finite_algebraMap.mp hg_fin
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := C) (M := A)
  choose c1 hc1 using (Submodule.mem_span_range_iff_exists_fun C).mp (hv.symm ▸ Submodule.mem_top : (1 : A) ∈ _)
  choose ca hca using fun a : s ↦
    (Submodule.mem_span_range_iff_exists_fun C).mp (hv.symm ▸ Submodule.mem_top : (a : A) ∈ _)
  choose cm hcm using fun i j : Fin n ↦
    (Submodule.mem_span_range_iff_exists_fun C).mp (hv.symm ▸ Submodule.mem_top : v i * v j ∈ _)
  let S₀ : Set C := Set.range c1 ∪ (⋃ a : s, Set.range (ca a)) ∪ (⋃ i, ⋃ j, Set.range (cm i j))
  have hS₀ : S₀.Finite :=
    ((Set.finite_range c1).union (Set.finite_iUnion fun a ↦ Set.finite_range (ca a))).union
      (Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ Set.finite_range (cm i j))
  let C₀ := Algebra.adjoin K S₀
  have : Algebra.FiniteType K C₀ := Algebra.FiniteType.adjoin_of_finite hS₀
  have : IsNoetherianRing C₀ := Algebra.FiniteType.isNoetherianRing K C₀
  let _ : Algebra C₀ A := (g.comp C₀.val.toRingHom).toAlgebra
  let M : Submodule C₀ A := Submodule.span C₀ (Set.range v)
  have h1M : (1 : A) ∈ M := by
    rw [← hc1]
    exact Submodule.sum_mem M fun i _ ↦ Submodule.smul_mem M
      (⟨c1 i, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))⟩ : C₀) (Submodule.subset_span ⟨i, rfl⟩)
  have hmulM {x y : A} (hx : x ∈ M) (hy : y ∈ M) : x * y ∈ M := by
    refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by simpa [add_mul] using M.add_mem ha hb)
      (fun c a _ ha ↦ by simpa [smul_mul_assoc] using M.smul_mem c ha) hx
    obtain ⟨i, rfl⟩ := ha
    refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by simpa [mul_add] using M.add_mem ha hb)
      (fun c b _ hb ↦ by simpa [mul_smul_comm] using M.smul_mem c hb) hy
    obtain ⟨j, rfl⟩ := hb
    rw [← hcm i j]
    exact Submodule.sum_mem M fun k _ ↦ Submodule.smul_mem M
      (⟨cm i j k, Algebra.subset_adjoin (Or.inr (Set.mem_iUnion₂.mpr ⟨i, j, ⟨k, rfl⟩⟩))⟩ : C₀)
      (Submodule.subset_span ⟨k, rfl⟩)
  let B : Subalgebra K A :=
    { carrier := M, mul_mem' := hmulM, one_mem' := h1M
      add_mem' := M.add_mem, zero_mem' := M.zero_mem
      algebraMap_mem' := fun k ↦ by
        have hka : algebraMap K A k = algebraMap C₀ A (algebraMap K C₀ k) * 1 := by
          rw [mul_one]; rfl
        rw [hka, ← Algebra.smul_def]
        exact M.smul_mem (algebraMap K C₀ k) h1M }
  have hB : B = ⊤ := eq_top_iff.mpr <| hs ▸ Algebra.adjoin_le fun a ha ↦ by
    have hxa : a = ∑ i, ca ⟨a, ha⟩ i • v i := (hca ⟨a, ha⟩).symm
    change a ∈ M; rw [hxa]
    exact Submodule.sum_mem M fun i _ ↦ Submodule.smul_mem M
      (⟨ca ⟨a, ha⟩ i, Algebra.subset_adjoin (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, ⟨i, rfl⟩⟩)))⟩ : C₀)
      (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite C₀ A := ⟨⟨Finset.univ.image v, Submodule.eq_top_iff'.mpr fun x ↦ by
    have hx : x ∈ B := hB.symm ▸ (by simp)
    change x ∈ M at hx
    simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ, M] using hx⟩⟩
  let g₀ : C →ₗ[C₀] A :=
    { toFun := g, map_add' := map_add g
      map_smul' := fun c x ↦ by rw [Algebra.smul_def, map_mul]; rfl }
  have : IsNoetherian C₀ C := isNoetherian_of_injective g₀ hg_inj
  have : Module.Finite C₀ C := ⟨IsNoetherian.noetherian ⊤⟩
  have : Algebra.FiniteType K C := Algebra.FiniteType.trans (S := C₀) inferInstance inferInstance
  exact RingHom.finiteType_algebraMap.mpr this

lemma hasRelStableAffineCover_of_open_isAffine {S' : Scheme.{u}} [IsAffine S']
    [IsLocallyNoetherian S'] (U_S : S'.Opens) {R'' : Scheme.{u}} {p₁ p₂ : R'' ⟶ U_S.toScheme}
    [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] [Flat p₁] [LocallyOfFinitePresentation p₁] :
    Lib.HilbertModularForms.Geometry.Engine.HasRelStableAffineCover p₁ p₂ := by
  refine Lib.HilbertModularForms.Geometry.Engine.hasRelStableAffineCover_of_forall_orbit_in_affineOpen fun x ↦ ?_
  have hfin := Lib.HilbertModularForms.Geometry.Engine.finite_orbit_of_isFinite (p₁ := p₁) (p₂ := p₂) x
  let orb := p₂ '' (p₁ ⁻¹' {x})
  have htop : IsAffineOpen (⊤ : S'.Opens) := isAffineOpen_top S'
  have hS₀_fin : (htop.fromSpec ⁻¹' (U_S.ι '' orb)).Finite :=
    (hfin.image U_S.ι).preimage htop.fromSpec.isOpenEmbedding.injective.injOn
  let S₀ : Finset (PrimeSpectrum Γ(S', ⊤)) := hS₀_fin.toFinset
  have hSV : (S₀ : Set (PrimeSpectrum Γ(S', ⊤))) ⊆ htop.fromSpec ⁻¹' (U_S : Set S') := by
    intro p hp
    obtain ⟨y, _, hy⟩ := hS₀_fin.mem_toFinset.mp hp
    change htop.fromSpec p ∈ U_S
    rw [← hy]; exact (U_S.opensRange_ι.le ⟨y, rfl⟩)
  obtain ⟨g, hgS, hgV⟩ := Lib.HilbertModularForms.Geometry.Engine.exists_basicOpen_containing_finset_le
    S₀ (U_S.isOpen.preimage htop.fromSpec.continuous) hSV
  let V' : S'.Opens := S'.basicOpen g
  have hV'_le : V' ≤ U_S := fun y hy ↦ by
    obtain ⟨p, rfl⟩ : y ∈ Set.range htop.fromSpec := htop.range_fromSpec.ge (Opens.mem_top y)
    have hp : p ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum Γ(S', ⊤))) := by
      rw [← htop.fromSpec_preimage_basicOpen g]; exact hy
    exact hgV hp
  let V : U_S.toScheme.Opens := U_S.ι ⁻¹ᵁ V'
  have hsurj : Surjective (U_S.ι ∣_ V') := ⟨fun y ↦ by
    have hyU : y.1 ∈ U_S := hV'_le y.2
    refine ⟨⟨⟨y.1, hyU⟩, y.2⟩, Subtype.ext ?_⟩
    exact morphismRestrict_base_coe U_S.ι V' ⟨⟨y.1, hyU⟩, y.2⟩⟩
  have hiso : IsIso (U_S.ι ∣_ V') := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
  have : IsAffine V.toScheme := .of_isIso (U_S.ι ∣_ V')
  refine ⟨V, ‹_›, fun y hy ↦ ?_⟩
  obtain ⟨p, hp_eq⟩ : U_S.ι y ∈ Set.range htop.fromSpec := htop.range_fromSpec.ge (Opens.mem_top _)
  have hp : p ∈ S₀ := hS₀_fin.mem_toFinset.mpr ⟨y, hy, hp_eq.symm⟩
  change U_S.ι y ∈ V'
  rw [← hp_eq, ← Scheme.Hom.mem_preimage, htop.fromSpec_preimage_basicOpen]
  exact hgS p hp

lemma locallyOfFiniteType_relQuotient_hom {K : Type u} [Field K]
    (S'' : Over (Spec (.of K))) [LocallyOfFiniteType S''.hom] {R'' : Scheme.{u}}
    {p₁ p₂ : R'' ⟶ S''.left} [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] [Flat p₁]
    [LocallyOfFinitePresentation p₁]
    (hcov : Lib.HilbertModularForms.Geometry.Engine.HasRelStableAffineCover p₁ p₂)
    (Q₀_hom : Lib.HilbertModularForms.Geometry.Engine.relQuotient p₁ p₂ ⟶ Spec (.of K))
    (hq : Lib.HilbertModularForms.Geometry.Engine.relQuotientπ hcov ≫ Q₀_hom = S''.hom) :
    LocallyOfFiniteType Q₀_hom := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FiniteType)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
    (Scheme.IsLocallyDirected.openCover (Lib.HilbertModularForms.Geometry.Engine.relChartDiagram p₁ p₂))).mpr
    fun U ↦ ?_
  let φ := Spec.preimage (Lib.HilbertModularForms.Geometry.Engine.relChartι p₁ p₂ U ≫ Q₀_hom)
  have hφ : Spec.map φ = Lib.HilbertModularForms.Geometry.Engine.relChartι p₁ p₂ U ≫ Q₀_hom :=
    Spec.map_preimage _
  change LocallyOfFiniteType (Lib.HilbertModularForms.Geometry.Engine.relChartι p₁ p₂ U ≫ Q₀_hom)
  rw [← hφ, LocallyOfFiniteType.SpecMap_iff]
  let g := (Lib.HilbertModularForms.Geometry.Engine.relInvariants p₁ p₂ U).subtype
  have hcomp_spec : Spec.map (φ ≫ CommRingCat.ofHom g) = U.property.1.fromSpec ≫ S''.hom := by
    rw [Spec.map_comp, hφ]
    change Lib.HilbertModularForms.Geometry.Engine.relAffineπ U ≫
      Lib.HilbertModularForms.Geometry.Engine.relChartι p₁ p₂ U ≫ Q₀_hom = _
    rw [← (Lib.HilbertModularForms.Geometry.Engine.isPullback_relQuotientπ_chartι hcov U).w_assoc, hq]
  have hcomp_lft : LocallyOfFiniteType (Spec.map (φ ≫ CommRingCat.ofHom g)) := by
    rw [hcomp_spec]; infer_instance
  have hcomp_ft : (g.comp φ.hom).FiniteType :=
    (LocallyOfFiniteType.SpecMap_iff _).mp hcomp_lft
  have hg_fin : g.Finite :=
    (IsFinite.SpecMap_iff _).mp (Lib.HilbertModularForms.Geometry.Engine.isFinite_relAffineπ U)
  exact finiteType_of_comp_finite φ.hom g Subtype.val_injective hg_fin hcomp_ft

lemma flat_surjective_quasiCompact_pullback_map {A B C : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ C) [Flat f] [Surjective f] [QuasiCompact f] :
    let p := pullback.map (f ≫ g) (f ≫ g) g g f f (𝟙 C) (by simp) (by simp)
    Flat p ∧ Surjective p ∧ QuasiCompact p := by
  let p := pullback.map (f ≫ g) (f ≫ g) g g f f (𝟙 C) (by simp) (by simp)
  let M := pullback (f ≫ g) g
  let p₁ : pullback (f ≫ g) (f ≫ g) ⟶ M :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f) (by simp [pullback.condition])
  let p₂ : M ⟶ pullback g g := pullback.map _ _ _ _ f (𝟙 B) (𝟙 C) (by simp) (by simp)
  have hpb1 : IsPullback p₁ (pullback.snd _ _) (pullback.snd (f ≫ g) g) f :=
    IsPullback.of_isLimit' ⟨by simp [p₁]⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift (c.fst ≫ pullback.fst _ _) c.snd (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, c.condition, Category.assoc]))
      (fun c ↦ pullback.hom_ext (by simp [p₁]) (by simpa [p₁] using c.condition.symm))
      (fun _ ↦ by simp)
      (fun c m hm₁ hm₂ ↦ pullback.hom_ext
        (by simpa [p₁] using congrArg (· ≫ pullback.fst _ _) hm₁) (by simpa using hm₂))
  have hpb2 : IsPullback p₂ (pullback.fst (f ≫ g) g) (pullback.fst g g) f :=
    IsPullback.of_isLimit' ⟨by simp [p₂]⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift c.snd (c.fst ≫ pullback.snd _ _) (by
        rw [← Category.assoc, ← c.condition, Category.assoc, Category.assoc, pullback.condition]))
      (fun c ↦ pullback.hom_ext (by simpa [p₂] using c.condition.symm) (by simp [p₂]))
      (fun _ ↦ by simp)
      (fun c m hm₁ hm₂ ↦ pullback.hom_ext (by simpa using hm₂)
        (by simpa [p₂] using congrArg (· ≫ pullback.snd _ _) hm₁))
  have hp_eq : p₁ ≫ p₂ = p := pullback.hom_ext (by simp [p₁, p₂, p]) (by simp [p₁, p₂, p])
  have : Flat p₁ := MorphismProperty.of_isPullback hpb1.flip inferInstance
  have : Surjective p₁ := MorphismProperty.of_isPullback hpb1.flip inferInstance
  have : QuasiCompact p₁ := MorphismProperty.of_isPullback hpb1.flip inferInstance
  have : Flat p₂ := MorphismProperty.of_isPullback hpb2.flip inferInstance
  have : Surjective p₂ := MorphismProperty.of_isPullback hpb2.flip inferInstance
  have : QuasiCompact p₂ := MorphismProperty.of_isPullback hpb2.flip inferInstance
  exact ⟨by change Flat p; rw [← hp_eq]; infer_instance,
    by change Surjective p; rw [← hp_eq]; infer_instance,
    by change QuasiCompact p; rw [← hp_eq]; infer_instance⟩

lemma smulW_action_assoc {K : Type} [Field K]
    {G H : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj H]
    (i : H ⟶ G) [IsMonHom i]
    (W : G.left.Opens)
    (smulW : H ⊗ Over.mk (W.ι ≫ G.hom) ⟶ Over.mk (W.ι ≫ G.hom))
    (hsmulW_ι : smulW ≫ openι W = (i ⊗ₘ openι W) ≫ μ[G])
    (S'' : Over (Spec (.of K))) (j : S'' ⟶ G)
    (μ'' : H ⊗ S'' ⟶ Over.mk (W.ι ≫ G.hom))
    (hμ''_mul : μ'' ≫ openι W = (fst H S'' ≫ i) * (snd H S'' ≫ j)) :
    (𝟙 H ⊗ₘ μ'') ≫ smulW = (α_ H H S'').inv ≫ (μ[H] ⊗ₘ 𝟙 S'') ≫ μ'' := by
  have hα1 : (α_ H H S'').inv ≫ fst (H ⊗ H) S'' ≫ fst H H = fst H (H ⊗ S'') :=
    Over.OverMorphism.ext (Over.associator_inv_left_fst_fst H H S'')
  have hα2 : (α_ H H S'').inv ≫ fst (H ⊗ H) S'' ≫ snd H H = snd H (H ⊗ S'') ≫ fst H S'' :=
    Over.OverMorphism.ext (Over.associator_inv_left_fst_snd H H S'')
  have hα3 : (α_ H H S'').inv ≫ snd (H ⊗ H) S'' = snd H (H ⊗ S'') ≫ snd H S'' :=
    Over.OverMorphism.ext (Over.associator_inv_left_snd H H S'')
  refine (cancel_mono (openι W)).1 ?_
  calc ((𝟙 H ⊗ₘ μ'') ≫ smulW) ≫ openι W
      = (𝟙 H ⊗ₘ μ'') ≫ (i ⊗ₘ openι W) ≫ μ[G] := by rw [Category.assoc, hsmulW_ι]
    _ = (i ⊗ₘ (μ'' ≫ openι W)) ≫ μ[G] := by
          rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    _ = (fst H (H ⊗ S'') ≫ i) * (snd H (H ⊗ S'') ≫ ((fst H S'' ≫ i) * (snd H S'' ≫ j))) := by
          rw [hμ''_mul, tensorHom_mul]
    _ = ((fst H (H ⊗ S'') ≫ i) * (snd H (H ⊗ S'') ≫ fst H S'' ≫ i)) *
          (snd H (H ⊗ S'') ≫ snd H S'' ≫ j) := by
          rw [MonObj.comp_mul, mul_assoc]
    _ = (((α_ H H S'').inv ≫ (μ[H] ⊗ₘ 𝟙 S'') ≫ fst H S'') ≫ i) *
          (((α_ H H S'').inv ≫ (μ[H] ⊗ₘ 𝟙 S'') ≫ snd H S'') ≫ j) := by
          have hμ_eq : μ[H] = fst H H * snd H H := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
          refine congrArg₂ (· * ·) ?_ ?_
          · rw [tensorHom_fst, hμ_eq, MonObj.comp_mul, MonObj.comp_mul, hom_mul_comp,
              hα1, hα2, Category.assoc]
          · rw [tensorHom_snd, Category.comp_id, hα3, Category.assoc]
    _ = ((α_ H H S'').inv ≫ (μ[H] ⊗ₘ 𝟙 S'') ≫ μ'') ≫ openι W := by
          rw [Category.assoc (α_ H H S'').inv ((μ[H] ⊗ₘ 𝟙 S'') ≫ μ'') (openι W),
            Category.assoc (μ[H] ⊗ₘ 𝟙 S'') μ'' (openι W), hμ''_mul,
            MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc _ _ i, ← Category.assoc _ _ j,
            ← Category.assoc (α_ H H S'').inv _ i, ← Category.assoc (α_ H H S'').inv _ j]

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
