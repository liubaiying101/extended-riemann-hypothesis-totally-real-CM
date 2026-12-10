module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import Mathlib.Tactic.Lemma

/-!
# Quotient of an Invariant Open Subscheme

For a finite group `G` acting on `X` via `σ : G →* Aut X` with `hσ : HasInvariantAffineCover σ`
and an invariant open `U : X.Opens`, restricts `σ` to `(U : Scheme)`, proves
`HasInvariantAffineCover (restrictAction σ hU)`, and proves that the descended morphism
`invariantOpenDesc : quotient (restrictAction σ hU) ⟶ quotient σ` is an open immersion whose
preimage in `X` is `U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.InvariantQuotient

namespace Lib.HilbertModularForms.Geometry.Engine

section OrbitFiber

universe u

variable {X : Scheme.{u}} {G : Type u} [Group G] (σ : G →* Aut X) [Finite G]

/-- Two points of `X` with the same image in `X/G` lie in the same `G`-orbit. -/
theorem exists_orbit_eq_of_projection_eq (hσ : HasInvariantAffineCover σ) {x₁ x₂ : X}
    (h : projection σ hσ x₁ = projection σ hσ x₂) :
    ∃ g : G, x₂ = (σ g).asIso.hom x₁ := by
  let V₁ : InvariantAffineOpens σ := (invariantAffineCover σ hσ).idx x₁
  let V₂ : InvariantAffineOpens σ := (invariantAffineCover σ hσ).idx x₂
  obtain ⟨p₁, hp₁⟩ := (invariantAffineCover σ hσ).covers x₁
  obtain ⟨p₂, hp₂⟩ := (invariantAffineCover σ hσ).covers x₂
  let := Scheme.sectionsMulSemiringAction σ V₁.property.2
  let := Scheme.sectionsMulSemiringAction σ V₂.property.2
  have h' : (V₁.property.1.fromSpec ≫ projection σ hσ) p₁ =
      (V₂.property.1.fromSpec ≫ projection σ hσ) p₂ := by
    change projection σ hσ ((invariantAffineCover σ hσ).f V₁ p₁) =
      projection σ hσ ((invariantAffineCover σ hσ).f V₂ p₂)
    rw [hp₁, hp₂, h]
  rw [fromSpec_projection, fromSpec_projection] at h'
  obtain ⟨T, i, j, t, ht₁, ht₂⟩ := chartι_eq_chartι_iff.mp h'
  let := Scheme.sectionsMulSemiringAction σ T.property.2
  obtain ⟨p, rfl⟩ := Surjective.surj (f := AffineInvariantQuotient.projection Γ(X, T.val) G) t
  have h1 := (chartDiagram_map_projection_apply i p).symm.trans ht₁
  have h2 := (chartDiagram_map_projection_apply j p).symm.trans ht₂
  obtain ⟨g₁, hg₁⟩ := (affineProjection_eq_iff_exists_fromSpec_eq V₁ _ p₁).mp h1
  obtain ⟨g₂, hg₂⟩ := (affineProjection_eq_iff_exists_fromSpec_eq V₂ _ p₂).mp h2
  rw [V₁.property.1.map_fromSpec_apply T.property.1] at hg₁
  rw [V₂.property.1.map_fromSpec_apply T.property.1] at hg₂
  have hx₁ : V₁.property.1.fromSpec p₁ = x₁ := hp₁
  have hx₂ : V₂.property.1.fromSpec p₂ = x₂ := hp₂
  have hg₁_inv : T.property.1.fromSpec p = (σ g₁⁻¹).asIso.hom x₁ := by
    have hstep := congrArg ((σ g₁⁻¹).asIso.hom) hg₁
    rw [← Scheme.Hom.comp_apply] at hstep
    have hm : (σ g₁).asIso.hom ≫ (σ g₁⁻¹).asIso.hom = (σ (g₁⁻¹ * g₁)).asIso.hom := by
      rw [map_mul, Aut.mul_asIso]; rfl
    rw [hm, inv_mul_cancel, map_one] at hstep
    have hid : ((1 : Aut X).asIso.hom) (T.property.1.fromSpec p) = T.property.1.fromSpec p := by
      simp [Aut.one_asIso]
    rw [hid] at hstep
    exact hstep.symm.trans (congrArg ((σ g₁⁻¹).asIso.hom) hx₁)
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [← hx₂, hg₂, hg₁_inv, ← Scheme.Hom.comp_apply]
  have hm : (σ g₁⁻¹).asIso.hom ≫ (σ g₂).asIso.hom = (σ (g₂ * g₁⁻¹)).asIso.hom := by
    rw [map_mul, Aut.mul_asIso]; rfl
  rw [hm]

end OrbitFiber

section OpenQuotient

universe u

variable {X : Scheme.{u}} {G : Type u} [Group G] (σ : G →* Aut X)

noncomputable def restrictHom {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    (U : Scheme) ⟶ (U : Scheme) :=
  IsOpenImmersion.lift U.ι (U.ι ≫ (σ g).asIso.hom) (by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.comp_apply]
    exact (hU.apply_mem_iff g).mpr u.2)

@[reassoc]
lemma restrictHom_ι {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    restrictHom σ hU g ≫ U.ι = U.ι ≫ (σ g).asIso.hom :=
  IsOpenImmersion.lift_fac _ _ _

/-- Restrict a `G`-action on `X` to an invariant open subscheme `U`. -/
noncomputable def restrictAction {U : X.Opens} (hU : U.IsInvariant σ) :
    G →* Aut (U : Scheme) where
  toFun g :=
    { asIso :=
        { hom := restrictHom σ hU g
          inv := restrictHom σ hU g⁻¹
          hom_inv_id := by
            rw [← cancel_mono U.ι, Category.assoc, restrictHom_ι, restrictHom_ι_assoc,
              Category.id_comp]
            have hm : (σ g).asIso.hom ≫ (σ g⁻¹).asIso.hom = (σ (g⁻¹ * g)).asIso.hom := by
              rw [map_mul, Aut.mul_asIso]; rfl
            rw [hm, inv_mul_cancel, map_one, Aut.one_asIso]; rfl
          inv_hom_id := by
            rw [← cancel_mono U.ι, Category.assoc, restrictHom_ι, restrictHom_ι_assoc,
              Category.id_comp]
            have hm : (σ g⁻¹).asIso.hom ≫ (σ g).asIso.hom = (σ (g * g⁻¹)).asIso.hom := by
              rw [map_mul, Aut.mul_asIso]; rfl
            rw [hm, mul_inv_cancel, map_one, Aut.one_asIso]; rfl } }
  map_one' := by
    ext1; apply Iso.ext
    change restrictHom σ hU 1 = 𝟙 _
    rw [← cancel_mono U.ι]
    simp [restrictHom_ι, Aut.one_asIso]
  map_mul' g h := by
    ext1; apply Iso.ext
    rw [Aut.mul_asIso]
    change restrictHom σ hU (g * h) = restrictHom σ hU h ≫ restrictHom σ hU g
    rw [← cancel_mono U.ι]
    simp [restrictHom_ι]

@[reassoc]
lemma restrictAction_hom_ι {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    (restrictAction σ hU g).asIso.hom ≫ U.ι = U.ι ≫ (σ g).asIso.hom :=
  restrictHom_ι σ hU g

variable [Finite G]

/-- Pull back an invariant affine open `T ≤ U` along `U.ι` to `(U : Scheme)`. -/
noncomputable def restrictInvariantOpen {U : X.Opens} (hU : U.IsInvariant σ)
    (T : InvariantAffineOpens σ) (hTU : T.val ≤ U) :
    InvariantAffineOpens (restrictAction σ hU) :=
  let hrange : Set.range T.property.1.fromSpec ⊆ Set.range U.ι := by
    rw [T.property.1.range_fromSpec, Scheme.Opens.range_ι]
    exact hTU
  let pU : Spec Γ(X, T.val) ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι T.property.1.fromSpec hrange
  have hpU_range : pU.opensRange = U.ι ⁻¹ᵁ T.val := by
    ext u
    change u ∈ Set.range pU ↔ U.ι u ∈ (T.val : Set X)
    rw [← T.property.1.range_fromSpec]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, (congrArg (fun f : Spec Γ(X, T.val) ⟶ X ↦ f q)
        (IsOpenImmersion.lift_fac U.ι T.property.1.fromSpec hrange)).symm⟩
    · rintro ⟨q, hq⟩
      refine ⟨q, U.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, hq]
  ⟨U.ι ⁻¹ᵁ T.val,
    by rw [← hpU_range]; exact isAffineOpen_opensRange pU,
    Scheme.Opens.isInvariant_iff.mpr fun g ↦ by
      rw [← Scheme.Hom.comp_preimage, restrictAction_hom_ι, Scheme.Hom.comp_preimage,
        (T.property.2.preimage_eq g)]⟩

private noncomputable def invariantOpenQuotientOpens (U : X.Opens) : (quotient σ).Opens :=
  ⨆ V : {V : InvariantAffineOpens σ // V.val ≤ U}, (chartι σ V.val).opensRange

private lemma preimage_invariantOpenQuotientOpens (hσ : HasInvariantAffineCover σ)
    {U : X.Opens} (hU : U.IsInvariant σ) :
    projection σ hσ ⁻¹ᵁ invariantOpenQuotientOpens σ U = U := by
  ext x
  change projection σ hσ x ∈ invariantOpenQuotientOpens σ U ↔ x ∈ U
  simp only [invariantOpenQuotientOpens, TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨⟨V, hVU⟩, y, hy⟩
    let := Scheme.sectionsMulSemiringAction σ V.property.2
    obtain ⟨q, rfl⟩ := (AffineInvariantQuotient.projection Γ(X, V.val) G).surjective y
    dsimp only at hy
    have hproj : projection σ hσ (V.property.1.fromSpec q) = projection σ hσ x := by
      rw [← Scheme.Hom.comp_apply, fromSpec_projection, Scheme.Hom.comp_apply, hy]
    obtain ⟨g, hg⟩ := exists_orbit_eq_of_projection_eq σ hσ hproj
    have hmem : V.property.1.fromSpec q ∈ V.val := V.property.1.range_fromSpec.le ⟨q, rfl⟩
    rw [hg]
    exact hVU ((V.property.2.apply_mem_iff g).mpr hmem)
  · intro hxU
    let V : InvariantAffineOpens σ := (invariantAffineCover σ hσ).idx x
    obtain ⟨p, hp⟩ := (invariantAffineCover σ hσ).covers x
    have hxV : x ∈ V.val := V.property.1.range_fromSpec.le ⟨p, hp⟩
    obtain ⟨r, hxr, hrU⟩ := exists_basicOpen_le V hU hxV hxU
    let T := V.basicOpen r
    let := Scheme.sectionsMulSemiringAction σ T.property.2
    have hTU : T.val ≤ U := by rw [InvariantAffineOpens.coe_basicOpen]; exact hrU
    rw [← InvariantAffineOpens.coe_basicOpen] at hxr
    obtain ⟨q, hq⟩ := T.property.1.range_fromSpec.ge hxr
    refine ⟨⟨T, hTU⟩, AffineInvariantQuotient.projection Γ(X, T.val) G q, ?_⟩
    change (AffineInvariantQuotient.projection Γ(X, T.val) G ≫ chartι σ T) q = projection σ hσ x
    rw [← fromSpec_projection, Scheme.Hom.comp_apply, hq]

/-- An invariant open of a scheme with an invariant affine cover also has an invariant affine
cover. -/
theorem hasInvariantAffineCover_restrict (hσ : HasInvariantAffineCover σ)
    {U : X.Opens} (hU : U.IsInvariant σ) :
    HasInvariantAffineCover (restrictAction σ hU) := by
  let W := invariantOpenQuotientOpens σ U
  have hpre := preimage_invariantOpenQuotientOpens σ hσ hU
  have hrange : Set.range (U.ι ≫ projection σ hσ) ⊆ Set.range W.ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.comp_apply]
    change U.ι u ∈ projection σ hσ ⁻¹ᵁ W
    rw [hpre]
    exact u.2
  let πU : (U : Scheme) ⟶ (W : Scheme) :=
    IsOpenImmersion.lift W.ι (U.ι ≫ projection σ hσ) hrange
  have hπU_ι : πU ≫ W.ι = U.ι ≫ projection σ hσ := IsOpenImmersion.lift_fac _ _ _
  have hrange_eq : Set.range U.ι = Set.range (projection σ hσ ⁻¹ᵁ W).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, hpre]
  let e : (U : Scheme) ≅ ((projection σ hσ ⁻¹ᵁ W : X.Opens) : Scheme) :=
    IsOpenImmersion.isoOfRangeEq U.ι (projection σ hσ ⁻¹ᵁ W).ι hrange_eq
  have he_fac : e.hom ≫ (projection σ hσ ∣_ W) = πU := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, hπU_ι, ← Category.assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
  have : IsAffineHom (projection σ hσ ∣_ W) := inferInstance
  have : IsAffineHom πU := by
    rw [← he_fac]
    infer_instance
  exact hasInvariantAffineCover_of_isAffineHom πU fun g ↦ by
    rw [← cancel_mono W.ι, Category.assoc, hπU_ι, restrictAction_hom_ι_assoc,
      asIso_hom_projection]

/-- The canonical morphism `U/G ⟶ X/G` for a `G`-invariant open `U ⊆ X`. -/
noncomputable def invariantOpenDesc (hσ : HasInvariantAffineCover σ)
    {U : X.Opens} (hU : U.IsInvariant σ) :
    quotient (restrictAction σ hU) ⟶ quotient σ :=
  desc (restrictAction σ hU) (U.ι ≫ projection σ hσ) fun g ↦ by
    rw [restrictAction_hom_ι_assoc, asIso_hom_projection]

@[reassoc (attr := simp)]
lemma projection_invariantOpenDesc (hσ : HasInvariantAffineCover σ)
    {U : X.Opens} (hU : U.IsInvariant σ) :
    projection (restrictAction σ hU) (hasInvariantAffineCover_restrict σ hσ hU) ≫
        invariantOpenDesc σ hσ hU =
      U.ι ≫ projection σ hσ :=
  projection_desc _ _ _

lemma invariantOpenDesc_injective (hσ : HasInvariantAffineCover σ)
    {U : X.Opens} (hU : U.IsInvariant σ) :
    Function.Injective (invariantOpenDesc σ hσ hU) := by
  have hσU := hasInvariantAffineCover_restrict σ hσ hU
  intro q₁ q₂ hq
  obtain ⟨u₁, rfl⟩ := (projection (restrictAction σ hU) hσU).surjective q₁
  obtain ⟨u₂, rfl⟩ := (projection (restrictAction σ hU) hσU).surjective q₂
  have hproj : projection σ hσ (U.ι u₁) = projection σ hσ (U.ι u₂) := by
    simpa only [← Scheme.Hom.comp_apply, projection_invariantOpenDesc] using hq
  obtain ⟨g, hg⟩ := exists_orbit_eq_of_projection_eq σ hσ hproj
  have hu : u₂ = (restrictAction σ hU g).asIso.hom u₁ := by
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, restrictAction_hom_ι, Scheme.Hom.comp_apply, hg]
  rw [hu, ← Scheme.Hom.comp_apply, asIso_hom_projection]

private lemma chartι_invariantOpenDesc_isOpenImmersion (hσ : HasInvariantAffineCover σ)
    {U : X.Opens} (hU : U.IsInvariant σ) (T : InvariantAffineOpens σ) (hTU : T.val ≤ U) :
    IsOpenImmersion
      (chartι (restrictAction σ hU) (restrictInvariantOpen σ hU T hTU) ≫
        invariantOpenDesc σ hσ hU) := by
  let TU := restrictInvariantOpen σ hU T hTU
  let := Scheme.sectionsMulSemiringAction (restrictAction σ hU) TU.property.2
  let := Scheme.sectionsMulSemiringAction σ T.property.2
  have hrange : Set.range T.property.1.fromSpec ⊆ Set.range U.ι := by
    rw [T.property.1.range_fromSpec, Scheme.Opens.range_ι]
    exact hTU
  let pU : Spec Γ(X, T.val) ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι T.property.1.fromSpec hrange
  have hpU_range : Set.range TU.property.1.fromSpec = Set.range pU := by
    rw [TU.property.1.range_fromSpec]
    ext u
    change U.ι u ∈ (T.val : Set X) ↔ u ∈ Set.range pU
    rw [← T.property.1.range_fromSpec]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, U.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, hq]
    · rintro ⟨q, rfl⟩
      exact ⟨q, (congrArg (fun f : Spec Γ(X, T.val) ⟶ X ↦ f q)
        (IsOpenImmersion.lift_fac U.ι T.property.1.fromSpec hrange)).symm⟩
  let eSpec : Spec Γ((U : Scheme), TU.val) ≅ Spec Γ(X, T.val) :=
    IsOpenImmersion.isoOfRangeEq TU.property.1.fromSpec pU hpU_range
  have he_from : eSpec.hom ≫ T.property.1.fromSpec = TU.property.1.fromSpec ≫ U.ι := by
    conv_lhs => rw [← IsOpenImmersion.lift_fac U.ι T.property.1.fromSpec hrange]
    rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
  have he_inv_from : (eSpec.inv ≫ TU.property.1.fromSpec) ≫ U.ι = T.property.1.fromSpec := by
    rw [Category.assoc, ← he_from, Iso.inv_hom_id_assoc]
  have hcomap_hom (g : G) :
      AffineInvariantQuotient.specComap Γ((U : Scheme), TU.val) G g ≫ eSpec.hom =
        eSpec.hom ≫ AffineInvariantQuotient.specComap Γ(X, T.val) G g := by
    rw [← cancel_mono T.property.1.fromSpec, Category.assoc, he_from, specComap_fromSpec_assoc,
      restrictAction_hom_ι, ← Category.assoc, ← he_from]
    simp only [Category.assoc, specComap_fromSpec]
  have hcomap_inv (g : G) :
      AffineInvariantQuotient.specComap Γ(X, T.val) G g ≫ eSpec.inv =
        eSpec.inv ≫ AffineInvariantQuotient.specComap Γ((U : Scheme), TU.val) G g := by
    rw [← cancel_mono (TU.property.1.fromSpec ≫ U.ι), Category.assoc, ← Category.assoc eSpec.inv,
      he_inv_from, specComap_fromSpec]
    rw [← he_inv_from]
    simp only [Category.assoc, specComap_fromSpec_assoc, restrictAction_hom_ι]
  let qHom : (chartDiagram (restrictAction σ hU)).obj TU ⟶ (chartDiagram σ).obj T :=
    AffineInvariantQuotient.descOfFinite
      (eSpec.hom ≫ AffineInvariantQuotient.projection Γ(X, T.val) G)
      fun g ↦ by rw [← Category.assoc, hcomap_hom, Category.assoc,
        AffineInvariantQuotient.specComap_projection]
  let qInv : (chartDiagram σ).obj T ⟶ (chartDiagram (restrictAction σ hU)).obj TU :=
    AffineInvariantQuotient.descOfFinite
      (eSpec.inv ≫ AffineInvariantQuotient.projection Γ((U : Scheme), TU.val) G)
      fun g ↦ by rw [← Category.assoc, hcomap_inv, Category.assoc,
        AffineInvariantQuotient.specComap_projection]
  have hIso : IsIso qHom := ⟨qInv,
    AffineInvariantQuotient.hom_ext_of_finite (A := Γ((U : Scheme), TU.val)) (G := G) <| by
      simp [qHom, qInv, AffineInvariantQuotient.projection_descOfFinite_assoc],
    AffineInvariantQuotient.hom_ext_of_finite (A := Γ(X, T.val)) (G := G) <| by
      simp [qHom, qInv, AffineInvariantQuotient.projection_descOfFinite_assoc]⟩
  have hfac : chartι (restrictAction σ hU) TU ≫ invariantOpenDesc σ hσ hU =
      qHom ≫ chartι σ T := by
    have hσU := hasInvariantAffineCover_restrict σ hσ hU
    apply AffineInvariantQuotient.hom_ext_of_finite (A := Γ((U : Scheme), TU.val)) (G := G)
    rw [← Category.assoc, ← fromSpec_projection hσU, Category.assoc, projection_invariantOpenDesc,
      ← Category.assoc, ← he_from, Category.assoc, fromSpec_projection, ← Category.assoc,
      AffineInvariantQuotient.projection_descOfFinite_assoc]
  rw [hfac]
  infer_instance

/-- For any `G`-invariant open `U ⊆ X`, the descended morphism `U/G ⟶ X/G` is an open
immersion. -/
instance isOpenImmersion_invariantOpenDesc (hσ : HasInvariantAffineCover σ)
    {U : X.Opens} (hU : U.IsInvariant σ) :
    IsOpenImmersion (invariantOpenDesc σ hσ hU) := by
  have hσU := hasInvariantAffineCover_restrict σ hσ hU
  refine IsOpenImmersion.of_forall_source_exists _ (invariantOpenDesc_injective σ hσ hU) fun q ↦ ?_
  obtain ⟨u, rfl⟩ := (projection (restrictAction σ hU) hσU).surjective q
  let V : InvariantAffineOpens σ := (invariantAffineCover σ hσ).idx (U.ι u)
  obtain ⟨p₀, hp₀⟩ := (invariantAffineCover σ hσ).covers (U.ι u)
  have hxV : U.ι u ∈ V.val := V.property.1.range_fromSpec.le ⟨p₀, hp₀⟩
  obtain ⟨r, hxr, hrU⟩ := exists_basicOpen_le V hU hxV u.2
  let T := V.basicOpen r
  have hTU : T.val ≤ U := by rw [InvariantAffineOpens.coe_basicOpen]; exact hrU
  let TU := restrictInvariantOpen σ hU T hTU
  let := Scheme.sectionsMulSemiringAction (restrictAction σ hU) TU.property.2
  refine ⟨_, chartι (restrictAction σ hU) TU, inferInstance, ?_,
    chartι_invariantOpenDesc_isOpenImmersion σ hσ hU T hTU⟩
  have hxT : U.ι u ∈ T.val := by rw [InvariantAffineOpens.coe_basicOpen]; exact hxr
  obtain ⟨p, hp⟩ := TU.property.1.range_fromSpec.ge hxT
  refine ⟨AffineInvariantQuotient.projection Γ((U : Scheme), TU.val) G p, ?_⟩
  change (AffineInvariantQuotient.projection Γ((U : Scheme), TU.val) G ≫
      chartι (restrictAction σ hU) TU) p = projection (restrictAction σ hU) hσU u
  rw [← fromSpec_projection hσU, Scheme.Hom.comp_apply, hp]

/-- The preimage of the image of `U/G ⟶ X/G` in `X` is `U`. -/
theorem preimage_opensRange_invariantOpenDesc (hσ : HasInvariantAffineCover σ)
    {U : X.Opens} (hU : U.IsInvariant σ) :
    projection σ hσ ⁻¹ᵁ (invariantOpenDesc σ hσ hU).opensRange = U := by
  have hσU := hasInvariantAffineCover_restrict σ hσ hU
  ext x
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨u, rfl⟩ := (projection (restrictAction σ hU) hσU).surjective q
    have hproj : projection σ hσ (U.ι u) = projection σ hσ x := by
      simpa only [← Scheme.Hom.comp_apply, projection_invariantOpenDesc] using hq
    obtain ⟨g, hg⟩ := exists_orbit_eq_of_projection_eq σ hσ hproj
    rw [hg]
    exact (hU.apply_mem_iff g).mpr u.2
  · intro hx
    obtain ⟨u, rfl⟩ : x ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hx
    refine ⟨projection (restrictAction σ hU) hσU u, ?_⟩
    rw [← Scheme.Hom.comp_apply, projection_invariantOpenDesc]
    rfl

end OpenQuotient

end Lib.HilbertModularForms.Geometry.Engine
