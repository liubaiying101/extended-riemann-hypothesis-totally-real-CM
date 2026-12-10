module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelLocalization
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

/-!
# Glued Quotient Scheme `X / R` of a Finite Locally Free Equivalence Relation

Glues the affine coequalizers `Spec (relInvariants p₁ p₂ U)` over `U : RelStableAffineOpens p₁ p₂`
using `Scheme.IsLocallyDirected`, constructs `relQuotientπ : X ⟶ relQuotient p₁ p₂`, identifies it
over each chart with `relAffineπ U`, and proves it is finite, flat, surjective, and LFP.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
namespace Lib.HilbertModularForms.Geometry.Engine
universe u
variable {R X : Scheme.{u}} (p₁ p₂ : R ⟶ X)

/-- Diagram of affine invariant quotients `Spec (relInvariants p₁ p₂ U)` over stable affine opens. -/
@[reducible]
def relChartDiagram : RelStableAffineOpens p₁ p₂ ⥤ Scheme.{u} where
  obj U := Spec (.of (relInvariants p₁ p₂ U))
  map {V U} f := Spec.map (CommRingCat.ofHom (relInvariantsRes (leOfHom f)))
  map_id U := by
    rw [← Spec.map_id]; congr 1; ext a
    exact congr(($(X.presheaf.map_id (op U.val))).hom a.val)
  map_comp {W V U} f g := by
    rw [← Spec.map_comp]; congr 1; ext a
    exact congr(($(X.presheaf.map_comp (homOfLE (leOfHom g : V.val ≤ U.val)).op
      (homOfLE (leOfHom f : W.val ≤ V.val)).op)).hom a.val)

variable {p₁ p₂} [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] [Flat p₁]
  [LocallyOfFinitePresentation p₁]

omit [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] [Flat p₁] [LocallyOfFinitePresentation p₁] in
@[reassoc]
private lemma specMap_map_relAffineπ {U V : RelStableAffineOpens p₁ p₂} (f : V ⟶ U) :
    Spec.map (X.presheaf.map (homOfLE (leOfHom f)).op) ≫ relAffineπ U =
      relAffineπ V ≫ (relChartDiagram p₁ p₂).map f := by
  dsimp [relChartDiagram, relAffineπ]
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))

omit [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] [Flat p₁] [LocallyOfFinitePresentation p₁] in
private lemma relChartDiagram_map_relAffineπ_apply {U V : RelStableAffineOpens p₁ p₂} (f : V ⟶ U)
    (p : Spec Γ(X, V.val)) :
    (relChartDiagram p₁ p₂).map f (relAffineπ V p) =
      relAffineπ U (Spec.map (X.presheaf.map (homOfLE (leOfHom f)).op) p) :=
  congr($(specMap_map_relAffineπ f) p).symm

private lemma relChartDiagram_map_relAffineπ_eq_iff {T₁ T₂ V : RelStableAffineOpens p₁ p₂}
    (i : T₁ ⟶ V) (j : T₂ ⟶ V) (p : Spec Γ(X, T₁.val)) (q : Spec Γ(X, T₂.val)) :
    (relChartDiagram p₁ p₂).map i (relAffineπ T₁ p) =
        (relChartDiagram p₁ p₂).map j (relAffineπ T₂ q) ↔
      ∃ z : R, p₁ z = T₁.property.1.fromSpec p ∧ p₂ z = T₂.property.1.fromSpec q := by
  rw [relChartDiagram_map_relAffineπ_apply, relChartDiagram_map_relAffineπ_apply,
    relAffineπ_eq_iff_exists, V.property.1.map_fromSpec_apply T₁.property.1,
    V.property.1.map_fromSpec_apply T₂.property.1]

private lemma relChartDiagram_map_injective {U V : RelStableAffineOpens p₁ p₂} (f : V ⟶ U) :
    Function.Injective ((relChartDiagram p₁ p₂).map f) := by
  intro y₁ y₂ hy
  obtain ⟨p₁', rfl⟩ := (surjective_relAffineπ V).surj y₁
  obtain ⟨p₂', rfl⟩ := (surjective_relAffineπ V).surj y₂
  exact (relAffineπ_eq_iff_exists V p₁' p₂').mpr
    ((relChartDiagram_map_relAffineπ_eq_iff f f p₁' p₂').mp hy)

private lemma isOpenImmersion_relChartDiagram_map_of_eq_basicOpen
    {U V : RelStableAffineOpens p₁ p₂} (f : V ⟶ U) (r : relInvariants p₁ p₂ U)
    (hV : V.val = X.basicOpen r.val) :
    IsOpenImmersion ((relChartDiagram p₁ p₂).map f) := by
  let := (relInvariantsRes (leOfHom f)).toAlgebra
  have := isLocalization_relInvariants_basicOpen (leOfHom f) r hV
  exact IsOpenImmersion.of_isLocalization r

private lemma range_relChartDiagram_map_of_eq_basicOpen
    {U V : RelStableAffineOpens p₁ p₂} (f : V ⟶ U) (r : relInvariants p₁ p₂ U)
    (hV : V.val = X.basicOpen r.val) :
    Set.range ((relChartDiagram p₁ p₂).map f) =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (relInvariants p₁ p₂ U))) := by
  let := (relInvariantsRes (leOfHom f)).toAlgebra
  have := isLocalization_relInvariants_basicOpen (leOfHom f) r hV
  exact PrimeSpectrum.localization_away_comap_range _ r

theorem isOpenImmersion_relChartDiagram_map {U V : RelStableAffineOpens p₁ p₂} (f : V ⟶ U) :
    IsOpenImmersion ((relChartDiagram p₁ p₂).map f) := by
  refine IsOpenImmersion.of_forall_source_exists _ (relChartDiagram_map_injective f) fun y ↦ ?_
  obtain ⟨p, rfl⟩ := (surjective_relAffineπ V).surj y
  have hpV : V.property.1.fromSpec p ∈ V.val := V.property.1.range_fromSpec.le ⟨p, rfl⟩
  obtain ⟨r, hpr, hrV⟩ := exists_relInvariant_basicOpen_le U V.property.2 (leOfHom f hpV) hpV
  let fT : U.basicOpen r ⟶ V := homOfLE hrV
  have hT : (U.basicOpen r).val = X.basicOpen (relInvariantsRes (leOfHom f) r).val := by
    rw [coe_relInvariantsRes, Scheme.basicOpen_res]
    change X.basicOpen r.val = _
    rw [inf_eq_right.mpr hrV]
  refine ⟨_, (relChartDiagram p₁ p₂).map fT,
    isOpenImmersion_relChartDiagram_map_of_eq_basicOpen fT _ hT, ?_, ?_⟩
  · change _ ∈ Set.range _
    rw [range_relChartDiagram_map_of_eq_basicOpen fT _ hT]
    exact (relAffineπ_mem_basicOpen_iff V _ p).mpr (hT ▸ hpr)
  · rw [← Functor.map_comp]
    exact isOpenImmersion_relChartDiagram_map_of_eq_basicOpen _ r rfl

theorem isLocallyDirected_relChartDiagram :
    ((relChartDiagram p₁ p₂) ⋙ Scheme.forget).IsLocallyDirected := by
  refine ⟨fun {T₁ T₂ V} f₁ f₂ y₁ y₂ hy ↦ ?_⟩
  obtain ⟨p₁', rfl⟩ := (surjective_relAffineπ T₁).surj y₁
  obtain ⟨p₂', rfl⟩ := (surjective_relAffineπ T₂).surj y₂
  have hy : (relChartDiagram p₁ p₂).map f₁ (relAffineπ T₁ p₁') =
      (relChartDiagram p₁ p₂).map f₂ (relAffineπ T₂ p₂') := hy
  obtain ⟨z, hz₁, hz₂⟩ := (relChartDiagram_map_relAffineπ_eq_iff f₁ f₂ p₁' p₂').mp hy
  set x := T₁.property.1.fromSpec p₁'
  have hx₁ : x ∈ T₁.val := T₁.property.1.range_fromSpec.le ⟨p₁', rfl⟩
  have hx₂ : x ∈ T₂.val :=
    hz₁ ▸ (isRelStable_iff_mem.mp T₂.property.2 z).mpr
      (hz₂ ▸ T₂.property.1.range_fromSpec.le ⟨p₂', rfl⟩)
  obtain ⟨r, hxr, hrT⟩ := exists_relInvariant_basicOpen_le V (T₁.property.2.inf T₂.property.2)
    (leOfHom f₁ hx₁) ⟨hx₁, hx₂⟩
  let T := V.basicOpen r
  obtain ⟨p, hp⟩ : x ∈ Set.range T.property.1.fromSpec := T.property.1.range_fromSpec.ge hxr
  let i₁ : T ⟶ T₁ := homOfLE (hrT.trans inf_le_left)
  let i₂ : T ⟶ T₂ := homOfLE (hrT.trans inf_le_right)
  refine ⟨T, i₁, i₂, relAffineπ T p, ?_, ?_⟩
  · refine (relChartDiagram_map_relAffineπ_apply i₁ p).trans (congrArg _ ?_)
    exact T₁.property.1.fromSpec.isOpenEmbedding.injective
      ((T₁.property.1.map_fromSpec_apply T.property.1 _ p).trans hp)
  · refine (relChartDiagram_map_relAffineπ_apply i₂ p).trans
      ((relAffineπ_eq_iff_exists T₂ _ _).mpr ⟨z, ?_, hz₂⟩)
    exact hz₁.trans ((T₂.property.1.map_fromSpec_apply T.property.1 _ p).trans hp).symm

instance instIsOpenImmersion_relChartDiagram_map {U V : RelStableAffineOpens p₁ p₂} (f : V ⟶ U) :
    IsOpenImmersion ((relChartDiagram p₁ p₂).map f) := isOpenImmersion_relChartDiagram_map f
instance instIsLocallyDirected_relChartDiagram :
    ((relChartDiagram p₁ p₂) ⋙ Scheme.forget).IsLocallyDirected :=
  isLocallyDirected_relChartDiagram (p₁ := p₁) (p₂ := p₂)

variable (p₁ p₂) in
/-- Glued quotient scheme `X / R` of a finite locally free equivalence relation `p₁ p₂ : R ⇉ X`. -/
def relQuotient : Scheme.{u} := colimit (relChartDiagram p₁ p₂)
variable (p₁ p₂) in
/-- Open immersion chart `Spec (relInvariants p₁ p₂ U) ⟶ relQuotient p₁ p₂`. -/
def relChartι (U : RelStableAffineOpens p₁ p₂) :
    (relChartDiagram p₁ p₂).obj U ⟶ relQuotient p₁ p₂ := colimit.ι (relChartDiagram p₁ p₂) U
/-- Open cover of `X` by the spectra of `R`-stable affine opens. -/
def relStableAffineCover (hcov : HasRelStableAffineCover p₁ p₂) : X.OpenCover where
  I₀ := RelStableAffineOpens p₁ p₂
  X U := Spec Γ(X, U.val)
  f U := U.property.1.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨U, hU⟩ := hcov x; exact ⟨U, U.property.1.range_fromSpec.ge hU⟩
theorem relStableAffineCover_directed (hcov : HasRelStableAffineCover p₁ p₂)
    (U V : RelStableAffineOpens p₁ p₂)
    (x : (pullback U.property.1.fromSpec V.property.1.fromSpec : Scheme.{u})) :
    ∃ (T : RelStableAffineOpens p₁ p₂) (i : T ≤ U) (j : T ≤ V) (y : Spec Γ(X, T.val)),
      pullback.lift (Spec.map (X.presheaf.map (homOfLE i).op))
        (Spec.map (X.presheaf.map (homOfLE j).op))
        ((IsAffineOpen.map_fromSpec _ T.property.1 _).trans
          (IsAffineOpen.map_fromSpec _ T.property.1 _).symm) y = x := by
  let _ := hcov
  set z := (pullback.fst _ _ ≫ U.property.1.fromSpec) x
  have hzU : z ∈ U.val := U.property.1.range_fromSpec.le ⟨_, rfl⟩
  have hzV : z ∈ V.val := V.property.1.range_fromSpec.le
    ⟨pullback.snd U.property.1.fromSpec V.property.1.fromSpec x, by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition]⟩
  obtain ⟨r, hzr, hrV⟩ := exists_relInvariant_basicOpen_le U V.property.2 hzU hzV
  let T := U.basicOpen r
  obtain ⟨y, hy⟩ : z ∈ Set.range T.property.1.fromSpec := T.property.1.range_fromSpec.ge hzr
  refine ⟨T, X.basicOpen_le _, hrV, y, ?_⟩
  apply (pullback.fst _ _ ≫ U.property.1.fromSpec).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, Scheme.Hom.comp_apply,
    U.property.1.map_fromSpec_apply T.property.1, hy]
instance instPreorder_relStableAffineCover (hcov : HasRelStableAffineCover p₁ p₂) :
    Preorder (relStableAffineCover hcov).I₀ :=
  inferInstanceAs (Preorder (RelStableAffineOpens p₁ p₂))
instance instLocallyDirected_relStableAffineCover (hcov : HasRelStableAffineCover p₁ p₂) :
    (relStableAffineCover hcov).LocallyDirected where
  trans {V U} f := Spec.map (X.presheaf.map (homOfLE (leOfHom f : V.val ≤ U.val)).op)
  trans_id U := (congrArg Spec.map (X.presheaf.map_id (op U.val))).trans (Spec.map_id _)
  trans_comp {W V U} f g :=
    (congrArg Spec.map (X.presheaf.map_comp (homOfLE (leOfHom g : V.val ≤ U.val)).op
      (homOfLE (leOfHom f : W.val ≤ V.val)).op)).trans (Spec.map_comp _ _)
  w {V U} f := IsAffineOpen.map_fromSpec U.property.1 V.property.1 _
  directed {U V} x := by
    obtain ⟨T, i, j, y, hy⟩ := relStableAffineCover_directed hcov U V x
    exact ⟨T, homOfLE i, homOfLE j, y, hy⟩
  property_trans {V U} f :=
    IsAffineOpen.isOpenImmersion_SpecMap_presheaf_map U.property.1 V.property.1 _
theorem relStableAffineCover_trans_compat (hcov : HasRelStableAffineCover p₁ p₂)
    {V U : (relStableAffineCover hcov).I₀} (f : V ⟶ U) :
    (relStableAffineCover hcov).trans f ≫ relAffineπ U ≫ relChartι p₁ p₂ U =
      relAffineπ V ≫ relChartι p₁ p₂ V := by
  rw [show relChartι p₁ p₂ V = (relChartDiagram p₁ p₂).map f ≫ relChartι p₁ p₂ U from
    (colimit.w (relChartDiagram p₁ p₂) f).symm]
  exact specMap_map_relAffineπ_assoc f _
/-- Glued quotient projection `π : X ⟶ X / R`. -/
def relQuotientπ (hcov : HasRelStableAffineCover p₁ p₂) : X ⟶ relQuotient p₁ p₂ :=
  (relStableAffineCover hcov).glueMorphismsOfLocallyDirected
    (fun U ↦ relAffineπ U ≫ relChartι p₁ p₂ U) (relStableAffineCover_trans_compat hcov)

@[reassoc (attr := simp)]
private lemma fromSpec_relQuotientπ (hcov : HasRelStableAffineCover p₁ p₂)
    (U : RelStableAffineOpens p₁ p₂) :
    U.property.1.fromSpec ≫ relQuotientπ hcov = relAffineπ U ≫ relChartι p₁ p₂ U :=
  Scheme.OpenCover.map_glueMorphismsOfLocallyDirected (relStableAffineCover hcov) _
    (relStableAffineCover_trans_compat hcov) U

@[reassoc]
theorem relQuotientπ_condition (hcov : HasRelStableAffineCover p₁ p₂) :
    p₁ ≫ relQuotientπ hcov = p₂ ≫ relQuotientπ hcov := by
  refine Scheme.hom_ext_of_forall _ _ fun z ↦ ?_
  obtain ⟨U, hzU⟩ := hcov (p₁ z)
  refine ⟨p₁ ⁻¹ᵁ U.val, hzU, ?_⟩
  obtain ⟨e, he⟩ := exists_relAffineπ_iso_affineCoequalizer U
  have hπ : U.property.1.isoSpec.hom ≫ relAffineπ U =
      (relRestrict₁ U.property.2).affineCoequalizerπ (relRestrict₂ U.property.2) ≫ e.inv := by
    rw [← he, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← relRestrict₁_ι_assoc U.property.2, ← relRestrict₂_ι_assoc U.property.2,
    ← U.property.1.isoSpec_hom_fromSpec]
  simp only [Category.assoc, fromSpec_relQuotientπ, reassoc_of% hπ]
  rw [Scheme.Hom.affineCoequalizer_condition_assoc]

theorem isPullback_relQuotientπ_chartι (hcov : HasRelStableAffineCover p₁ p₂)
    (U : RelStableAffineOpens p₁ p₂) :
    IsPullback U.property.1.fromSpec (relAffineπ U) (relQuotientπ hcov) (relChartι p₁ p₂ U) := by
  have : IsOpenImmersion (relChartι p₁ p₂ U) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (relChartDiagram p₁ p₂) U))
  refine (IsOpenImmersion.isPullback _ _ _ _ (fromSpec_relQuotientπ hcov U) ?_).flip
  ext x
  rw [IsAffineOpen.opensRange_fromSpec]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨V, hxV⟩ := hcov x
    obtain ⟨q, rfl⟩ : x ∈ Set.range V.property.1.fromSpec := V.property.1.range_fromSpec.ge hxV
    have hq : relChartι p₁ p₂ U y = relChartι p₁ p₂ V (relAffineπ V q) :=
      hy.trans congr($(fromSpec_relQuotientπ hcov V) q)
    obtain ⟨T, i, j, t, -, ht⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (relChartDiagram p₁ p₂)).mp hq
    obtain ⟨t, rfl⟩ := (surjective_relAffineπ T).surj t
    obtain ⟨z, hz₁, hz₂⟩ := (relChartDiagram_map_relAffineπ_eq_iff j (𝟙 V) t q).mp
      (by rw [CategoryTheory.Functor.map_id]; exact ht)
    have hmem : T.property.1.fromSpec t ∈ U.val := leOfHom i (T.property.1.range_fromSpec.le ⟨t, rfl⟩)
    rw [← hz₂]
    exact (isRelStable_iff_mem.mp U.property.2 z).mp (hz₁ ▸ hmem)
  · obtain ⟨p, rfl⟩ : x ∈ Set.range U.property.1.fromSpec := U.property.1.range_fromSpec.ge hx
    exact ⟨relAffineπ U p, congr($(fromSpec_relQuotientπ hcov U) p).symm⟩

private lemma relQuotientπ_iff (hcov : HasRelStableAffineCover p₁ p₂)
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P] :
    P (relQuotientπ hcov) ↔ ∀ U : RelStableAffineOpens p₁ p₂, P (relAffineπ U) := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := P)
    (Scheme.IsLocallyDirected.openCover (relChartDiagram p₁ p₂))).trans (forall_congr' fun U ↦ ?_)
  have h := isPullback_relQuotientπ_chartι hcov U
  calc P (pullback.snd (relQuotientπ hcov) (relChartι p₁ p₂ U))
      ↔ P (h.isoPullback.hom ≫ pullback.snd _ _) := (P.cancel_left_of_respectsIso _ _).symm
    _ ↔ P (relAffineπ U) := by rw [h.isoPullback_hom_snd]

theorem isFinite_relQuotientπ (hcov : HasRelStableAffineCover p₁ p₂) :
    IsFinite (relQuotientπ hcov) := by
  let P : MorphismProperty Scheme.{u} := fun ⦃_ _⦄ f ↦ IsFinite f
  have : HasAffineProperty P (affineAnd RingHom.Finite) := by
    rw [HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
      RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan]
    simp [P, isFinite_iff]
  have := HasAffineProperty.instIsZariskiLocalAtTarget (P := P) (Q := affineAnd RingHom.Finite)
  exact (relQuotientπ_iff hcov (P := P)).mpr isFinite_relAffineπ

theorem flat_relQuotientπ (hcov : HasRelStableAffineCover p₁ p₂) : Flat (relQuotientπ hcov) := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := RingHom.Flat)
  exact (relQuotientπ_iff hcov (P := @Flat)).mpr flat_relAffineπ

theorem surjective_relQuotientπ (hcov : HasRelStableAffineCover p₁ p₂) :
    Surjective (relQuotientπ hcov) :=
  (relQuotientπ_iff hcov (P := @Surjective)).mpr surjective_relAffineπ

theorem locallyOfFinitePresentation_relQuotientπ (hcov : HasRelStableAffineCover p₁ p₂) :
    LocallyOfFinitePresentation (relQuotientπ hcov) := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
    (Q := RingHom.FinitePresentation)
  exact (relQuotientπ_iff hcov (P := @LocallyOfFinitePresentation)).mpr
    locallyOfFinitePresentation_relAffineπ
end Lib.HilbertModularForms.Geometry.Engine
