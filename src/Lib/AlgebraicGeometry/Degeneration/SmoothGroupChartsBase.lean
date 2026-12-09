module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Smooth Cover Refinements and Generic-to-Global Commutativity

Base geometric infrastructure for smooth group schemes over fields and flat separated group schemes
over domains:

* `Lib.AlgebraicGeometry.Degeneration.isCommMonObj_of_generic_comm`: a flat separated group scheme
  over a domain `V` whose generic fiber over `Frac(V)` is commutative is globally commutative.
* `Lib.AlgebraicGeometry.Degeneration.isStandardSmoothOfRelativeDimension_sectionsAlgebra`: the
  `K`-algebra `Γ(X, U)` on a standard-smooth affine chart is standard smooth of relative dimension
  `g`.
* `Lib.AlgebraicGeometry.Degeneration.exists_standardSmooth_affineOpen_le`: over a field `K`, any
  open neighborhood of a point in a scheme smooth of relative dimension `g` contains an affine open
  neighborhood on which `Γ(Spec K, ⊤) → Γ(X, U)` is standard smooth of relative dimension `g`.
* `Lib.AlgebraicGeometry.Degeneration.exists_finite_standardSmooth_cover_refining`: any open cover
  of a quasi-compact scheme smooth of relative dimension `g` over `K` admits a finite refinement by
  standard-smooth affine opens.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory

namespace Lib.AlgebraicGeometry.Degeneration

section GenericComm

/-- A flat, separated group scheme over a domain `V` whose generic fiber over `E = Frac(V)` is
commutative is globally commutative. -/
theorem isCommMonObj_of_generic_comm {V E : Type} [CommRing V] [IsDomain V] [Field E]
    [Algebra V E] [IsFractionRing V E] (𝒜 : Over (Spec (CommRingCat.of V)))
    [GrpObj 𝒜] [Flat 𝒜.hom] [IsSeparated 𝒜.hom]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)] :
    IsCommMonObj 𝒜 := by
  let s : Spec (.of E) ⟶ Spec (.of V) := Spec.algebraMap V E
  let F := Over.pullback s
  let f₁ : 𝒜 ⊗ 𝒜 ⟶ 𝒜 := (β_ 𝒜 𝒜).hom ≫ μ[𝒜]
  let f₂ : 𝒜 ⊗ 𝒜 ⟶ 𝒜 := μ[𝒜]
  have hF : F.map f₁ = F.map f₂ := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ F 𝒜 𝒜), Functor.map_comp,
      ← Category.assoc, Functor.Braided.braided, Category.assoc]
    exact IsCommMonObj.mul_comm (F.obj 𝒜)
  let π : (Over.map s).obj (F.obj (𝒜 ⊗ 𝒜)) ⟶ 𝒜 ⊗ 𝒜 :=
    ((Over.mapPullbackAdj s).homEquiv (F.obj (𝒜 ⊗ 𝒜)) (𝒜 ⊗ 𝒜)).symm (𝟙 _)
  have hπ : π ≫ f₁ = π ≫ f₂ := by
    apply ((Over.mapPullbackAdj s).homEquiv (F.obj (𝒜 ⊗ 𝒜)) 𝒜).injective
    simp only [Adjunction.homEquiv_naturality_right, π, Equiv.apply_symm_apply, Category.id_comp]
    exact hF
  let g : (Over.map s).obj (F.obj (𝒜 ⊗ 𝒜)) ⟶ equalizer f₁ f₂ := equalizer.lift π hπ
  have hg_left : g.left ≫ (equalizer.ι f₁ f₂).left = pullback.fst (𝒜 ⊗ 𝒜).hom s := by
    rw [← Over.comp_left, equalizer.lift_ι]
    rfl
  have hs_dom : IsSchemeTheoreticallyDominant s := by
    rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine]
    have hinj : Function.Injective s.appTop.hom := by
      have htop : s.appTop = (Scheme.ΓSpecIso (.of V)).hom ≫
          CommRingCat.ofHom (algebraMap V E) ≫ (Scheme.ΓSpecIso (.of E)).inv := by
        simp [s, Spec.algebraMap]
      rw [htop, CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.coe_comp, RingHom.coe_comp]
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of E)).inv).1.comp
        ((IsFractionRing.injective V E).comp
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of V)).hom).1)
    rw [RingHom.injective_iff_ker_eq_bot] at hinj
    ext U
    simp [hinj]
  have hqc : QuasiCompact s := ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
  have hflat : Flat (𝒜 ⊗ 𝒜).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have hfst_dom : IsSchemeTheoreticallyDominant (pullback.fst (𝒜 ⊗ 𝒜).hom s) := inferInstance
  have hker : (equalizer.ι f₁ f₂).left.ker = ⊥ :=
    le_bot_iff.mp <| (g.left.le_ker_comp (equalizer.ι f₁ f₂).left).trans <|
      by rw [hg_left, hfst_dom.ker_eq_bot]
  have hiso : IsIso (equalizer.ι f₁ f₂).left :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  have hleft : f₁.left = f₂.left := by
    rw [← cancel_epi (equalizer.ι f₁ f₂).left, ← Over.comp_left, ← Over.comp_left]
    exact congrArg Over.Hom.left (equalizer.condition f₁ f₂)
  exact ⟨Over.OverMorphism.ext hleft⟩

end GenericComm

section SmoothCovers

/-- An affine open `U` of `X` over `Spec K` with standard-smooth `appLE` of relative dimension `g`
carries `Algebra.IsStandardSmoothOfRelativeDimension g K Γ(X.left, U)` under `sectionsAlgebra`. -/
theorem isStandardSmoothOfRelativeDimension_sectionsAlgebra {g : ℕ} {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) (U : X.left.Opens)
    (hU : (X.hom.appLE ⊤ U le_top).hom.IsStandardSmoothOfRelativeDimension g) :
    letI := X.hom.sectionsAlgebra U
    Algebra.IsStandardSmoothOfRelativeDimension g K Γ(X.left, U) := by
  let := X.hom.sectionsAlgebra U
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap, X.hom.algebraMap_sections U,
    CommRingCat.hom_comp, ← add_zero g]
  have he : (Scheme.ΓSpecIso (.of K)).inv.hom.IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  exact hU.comp he

/-- Any open neighborhood `W` of a point `x` in a scheme `X` smooth of relative dimension `g` over
a field `K` contains an affine open neighborhood `U ∋ x` on which `Γ(Spec K, ⊤) → Γ(X, U)` is
standard smooth of relative dimension `g`. -/
theorem exists_standardSmooth_affineOpen_le {g : ℕ} {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) [SmoothOfRelativeDimension g X.hom]
    (W : X.left.Opens) {x : X.left} (hx : x ∈ W) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ U ≤ W ∧ x ∈ U ∧
      (X.hom.appLE ⊤ U le_top).hom.IsStandardSmoothOfRelativeDimension g := by
  obtain ⟨⟨V, hV⟩, hxV, hVsmooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top X.hom g x
  obtain ⟨f, hfW, hxf⟩ := hV.exists_basicOpen_le ⟨x, hx⟩ hxV
  have hloc : IsLocalization.Away f Γ(X.left, X.left.basicOpen f) := hV.isLocalization_basicOpen f
  let := (X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op).hom.toAlgebra
  have hres : (X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op).hom.IsStandardSmoothOfRelativeDimension 0 := by
    rw [RingHom.IsStandardSmoothOfRelativeDimension]
    exact Algebra.IsStandardSmoothOfRelativeDimension.localization_away f
  have hcomp : X.hom.appLE ⊤ (X.left.basicOpen f) le_top =
      X.hom.appLE ⊤ V le_top ≫ X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op :=
    (X.hom.appLE_map (U := ⊤) (fun _ _ ↦ trivial) (homOfLE (X.left.basicOpen_le f)).op).symm
  refine ⟨X.left.basicOpen f, hV.basicOpen f, hfW, hxf, ?_⟩
  rw [hcomp, CommRingCat.hom_comp, ← zero_add g]
  exact hres.comp hVsmooth

/-- Any open cover of a quasi-compact scheme `X` smooth of relative dimension `g` over a field `K`
admits a finite refinement by affine opens on which `Γ(Spec K, ⊤) → Γ(X, V k)` is standard smooth
of relative dimension `g`. -/
theorem exists_finite_standardSmooth_cover_refining {g : ℕ} {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) [SmoothOfRelativeDimension g X.hom]
    [QuasiCompact X.hom] {I : Type*} (W : I → X.left.Opens) (hW : ⨆ i, W i = ⊤) :
    ∃ (N : ℕ) (V : Fin N → X.left.Opens) (idx : Fin N → I),
      (⨆ k, V k = ⊤) ∧ (∀ k, IsAffineOpen (V k)) ∧ (∀ k, V k ≤ W (idx k)) ∧
        ∀ k, (X.hom.appLE ⊤ (V k) le_top).hom.IsStandardSmoothOfRelativeDimension g := by
  classical
  have hcpt : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hpt : ∀ x : X.left, ∃ (i : I) (U : X.left.Opens), IsAffineOpen U ∧ U ≤ W i ∧ x ∈ U ∧
      (X.hom.appLE ⊤ U le_top).hom.IsStandardSmoothOfRelativeDimension g := by
    intro x
    have hx : x ∈ ⨆ i, W i := hW ▸ Opens.mem_top x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨U, hU, hUW, hxU, hUsmooth⟩ := exists_standardSmooth_affineOpen_le (g := g) X (W i) hxi
    exact ⟨i, U, hU, hUW, hxU, hUsmooth⟩
  choose idx0 U0 hU0_aff hU0_le hxU0 hU0_smooth using hpt
  obtain ⟨s, hs⟩ := hcpt.isCompact_univ.elim_finite_subcover (fun x : X.left ↦ (U0 x : Set X.left))
    (fun x ↦ (U0 x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU0 x⟩)
  let e := s.equivFin
  refine ⟨s.card, fun k ↦ U0 (e.symm k).1, fun k ↦ idx0 (e.symm k).1, ?_,
    fun k ↦ hU0_aff _, fun k ↦ hU0_le _, fun k ↦ hU0_smooth _⟩
  apply le_antisymm le_top
  intro x _
  have hx' : x ∈ ⋃ y ∈ s, (U0 y : Set X.left) := hs (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx'
  obtain ⟨y, hy, hxy⟩ := hx'
  exact Opens.mem_iSup.mpr ⟨e ⟨y, hy⟩, by simpa using hxy⟩

end SmoothCovers

end Lib.AlgebraicGeometry.Degeneration
