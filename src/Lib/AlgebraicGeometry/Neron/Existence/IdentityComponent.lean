module

public import Lib.AlgebraicGeometry.Neron.Existence.Setup
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
public import TauCeti.CategoryTheory.Monoidal.Grp.Subobject
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Open Identity Component of a Group Scheme over a DVR (BLR §7.1 / SGA3 VI_B)

For a smooth separated quasi-compact group scheme `G` over a discrete valuation ring `R`,
constructs the **open identity component** `G⁰ = identityComponent R G` obtained by deleting
the non-identity connected components of the special fibre `G_s`:

- `identityComponentOpen R G`: the open subscheme `G \ (G_s \ (G_s)⁰)`;
- `identityComponentι R G : G⁰ ⟶ G` is an open immersion, inducing an isomorphism on the generic
  fibre `G⁰_K ≅ G_K` and identifying `(G⁰)_s` with the identity connected component `(G_s)⁰`;
- `finite_connectedComponents_specialFiber`: the special fibre has finitely many connected
  components (finite component group `Φ`);
- when `G_K` is geometrically connected, `G⁰` is a geometrically connected open subgroup scheme of
  `G` (`grpObj_identityComponent`, `isMonHom_identityComponentι`,
  `geometricallyConnected_identityComponent`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace MonObj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section IdentityComponent

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (G : Over (Spec (.of R))) [GrpObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom]

/-- The identity section of the special fibre `G_s ⟶ Spec (ResidueField R)`. -/
def specialFiberZeroSection :
    Spec (.of (ResidueField R)) ⟶ (TauCeti.specialFiber R G.hom).left :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ η[G].left)
    (𝟙 _) (by
    change (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ η[G].left) ≫ G.hom =
      𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))
    have hη : η[G].left ≫ G.hom = 𝟙 (Spec (.of R)) := by
      simpa only [Over.tensorUnit_hom] using η[G].w
    rw [Category.assoc, hη, Category.comp_id, Category.id_comp])

omit [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] in
/-- The identity section of `G_s` is a section of `(specialFiber R G.hom).hom`. -/
@[reassoc (attr := simp)]
theorem specialFiberZeroSection_comp :
    specialFiberZeroSection R G ≫ (TauCeti.specialFiber R G.hom).hom =
      𝟙 (Spec (.of (ResidueField R))) :=
  pullback.lift_snd _ _ _

/-- The identity point `e_s` of the special fibre `G_s`. -/
def specialFiberZeroPoint : (TauCeti.specialFiber R G.hom).left :=
  specialFiberZeroSection R G (closedPoint (ResidueField R))

private instance isLocallyNoetherian_specialFiber :
    IsLocallyNoetherian (TauCeti.specialFiber R G.hom).left :=
  LocallyOfFiniteType.isLocallyNoetherian (TauCeti.specialFiber R G.hom).hom

/-- The special fibre `G_s` is locally connected (since it is locally Noetherian). -/
instance locallyConnectedSpace_specialFiber :
    LocallyConnectedSpace (TauCeti.specialFiber R G.hom).left :=
  inferInstance

omit [IsSeparated G.hom] [QuasiCompact G.hom] in
/-- The image in `G` of the complement of the identity component of `G_s` is closed. -/
theorem isClosed_image_compl_connectedComponent_specialFiber :
    IsClosed ((TauCeti.specialFiberι R G.hom) ''
      (connectedComponent (specialFiberZeroPoint R G))ᶜ) := by
  have hcl : IsClosed (connectedComponent (specialFiberZeroPoint R G))ᶜ :=
    isOpen_connectedComponent.isClosed_compl
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion (TauCeti.specialFiberι R G.hom) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst G.hom _))
  exact (TauCeti.specialFiberι R G.hom).isClosedEmbedding.isClosedMap _ hcl

/-- The **open identity component** `G⁰ ⊆ G` as an open subset of `G.left`: the complement of the
non-identity connected components of the special fibre `G_s`. -/
def identityComponentOpen : G.left.Opens :=
  ⟨((TauCeti.specialFiberι R G.hom) '' (connectedComponent (specialFiberZeroPoint R G))ᶜ)ᶜ,
    (isClosed_image_compl_connectedComponent_specialFiber R G).isOpen_compl⟩

/-- The **open identity component** `G⁰` as a scheme over `Spec R`. -/
def identityComponent : Over (Spec (.of R)) :=
  Over.mk ((identityComponentOpen R G).ι ≫ G.hom)

/-- The canonical open immersion `G⁰ ⟶ G` over `Spec R`. -/
def identityComponentι : identityComponent R G ⟶ G :=
  Over.homMk (identityComponentOpen R G).ι rfl

instance isOpenImmersion_identityComponentι :
    IsOpenImmersion (identityComponentι R G).left :=
  inferInstanceAs (IsOpenImmersion (identityComponentOpen R G).ι)

instance smooth_identityComponent : Smooth (identityComponent R G).hom :=
  inferInstanceAs (Smooth ((identityComponentOpen R G).ι ≫ G.hom))

instance isSeparated_identityComponent : IsSeparated (identityComponent R G).hom :=
  inferInstanceAs (IsSeparated ((identityComponentOpen R G).ι ≫ G.hom))

instance quasiCompact_identityComponent : QuasiCompact (identityComponent R G).hom := by
  have : IsNoetherian G.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType G.hom
  have : CompactSpace (identityComponentOpen R G).toScheme :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have : QuasiCompact (identityComponentOpen R G).ι :=
    (quasiCompact_iff_compactSpace _).mpr inferInstance
  exact inferInstanceAs (QuasiCompact ((identityComponentOpen R G).ι ≫ G.hom))

/-- The special fibre `G_s` has finitely many connected components (finite component group `Φ`). -/
theorem finite_connectedComponents_specialFiber :
    Finite (ConnectedComponents (TauCeti.specialFiber R G.hom).left) := by
  let _ := ‹GrpObj G›; let _ := ‹IsSeparated G.hom›
  have : QuasiCompact (TauCeti.specialFiber R G.hom).hom := by rw [TauCeti.specialFiber_hom]; infer_instance
  have : IsNoetherian (TauCeti.specialFiber R G.hom).left :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (TauCeti.specialFiber R G.hom).hom
  exact TauCeti.finite_connectedComponents_of_noetherianSpace

/-- The preimage of `identityComponentOpen R G` in the special fibre `G_s` is precisely the
connected component of the identity `e_s`. -/
theorem preimage_specialFiberι_identityComponentOpen :
    TauCeti.specialFiberι R G.hom ⁻¹ᵁ identityComponentOpen R G =
      Scheme.connectedComponentOpen (TauCeti.specialFiber R G.hom).left
        (specialFiberZeroPoint R G) := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  have := TauCeti.isClosedImmersion_specialFiberι R G.hom
  have hinj := (TauCeti.specialFiberι R G.hom).isClosedEmbedding.injective
  refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
  simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, Scheme.coe_connectedComponentOpen,
    identityComponentOpen, TopologicalSpace.Opens.coe_mk, Set.mem_compl_iff, Set.mem_image,
    hinj.eq_iff, exists_eq_right, not_not]

/-- The special fibre of `G⁰` is isomorphic over `Spec (ResidueField R)` to the identity connected
component `(G_s)⁰`. -/
theorem exists_specialFiber_identityComponent_iso :
    Nonempty (TauCeti.specialFiber R (identityComponent R G).hom ≅
      Over.mk ((Scheme.connectedComponentOpen (TauCeti.specialFiber R G.hom).left
        (specialFiberZeroPoint R G)).ι ≫ (TauCeti.specialFiber R G.hom).hom)) := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  let hP := (isPullback_morphismRestrict (TauCeti.specialFiberι R G.hom)
    (identityComponentOpen R G)).paste_vert (TauCeti.isPullback_specialFiber R G.hom)
  let e1 := hP.isoIsPullback _ _ (TauCeti.isPullback_specialFiber R (identityComponent R G).hom)
  refine ⟨Over.isoMk (e1.symm.trans (Scheme.isoOfEq _ (preimage_specialFiberι_identityComponentOpen R G))) ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Over.mk_hom, Category.assoc, Scheme.isoOfEq_hom_ι_assoc]
  exact hP.isoIsPullback_inv_snd _ _ (TauCeti.isPullback_specialFiber R (identityComponent R G).hom)

omit [IsSeparated G.hom] [QuasiCompact G.hom] in
private lemma mem_identityComponentOpen_of_hom_ne {x : G.left} (hx : G.hom x ≠ closedPoint R) :
    x ∈ identityComponentOpen R G := fun ⟨y, _, hy⟩ ↦
  hx (hy ▸ (TauCeti.range_specialFiberι R G.hom).subset ⟨y, rfl⟩)

private lemma specialFiberι_mem_iff {z : (TauCeti.specialFiber R G.hom).left} :
    TauCeti.specialFiberι R G.hom z ∈ identityComponentOpen R G ↔
      z ∈ connectedComponent (specialFiberZeroPoint R G) := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  change z ∈ TauCeti.specialFiberι R G.hom ⁻¹ᵁ identityComponentOpen R G ↔ _
  rw [preimage_specialFiberι_identityComponentOpen, ← SetLike.mem_coe, Scheme.coe_connectedComponentOpen]

section GenericAndGroup

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Every point of the generic fibre of `G` lies in `identityComponentOpen R G`. -/
theorem genericFiber_le_identityComponentOpen :
    G.hom ⁻¹ᵁ (Spec.algebraMap R K).opensRange ≤ identityComponentOpen R G := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  exact fun x hx ↦ mem_identityComponentOpen_of_hom_ne R G ((mem_opensRange_specAlgebraMap_iff R K (G.hom x)).mp hx)

/-- The open immersion `G⁰ ⟶ G` becomes an isomorphism on the generic fibre `G⁰_K ≅ G_K`. -/
instance isIso_pullback_identityComponentι_genericFiber :
    IsIso ((Over.pullback (Spec.algebraMap R K)).map (identityComponentι R G)) := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  let s := Spec.algebraMap R K; let φ := (Over.pullback s).map (identityComponentι R G)
  have hcomp : φ.left ≫ pullback.fst G.hom s = pullback.fst (identityComponent R G).hom s ≫ (identityComponentι R G).left := by simp [φ]
  have : IsOpenImmersion (φ.left ≫ pullback.fst G.hom s) := by rw [hcomp]; infer_instance
  have : IsOpenImmersion φ.left := IsOpenImmersion.of_comp _ (pullback.fst G.hom s)
  have htop : φ.left.opensRange = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hx : pullback.fst G.hom s y ∈ G.hom ⁻¹ᵁ s.opensRange := by
      change G.hom _ ∈ s.opensRange; rw [← Scheme.Hom.comp_apply, pullback.condition]; exact ⟨pullback.snd G.hom s y, rfl⟩
    obtain ⟨x₀, hx₀⟩ : pullback.fst G.hom s y ∈ Set.range (identityComponentι R G).left :=
      (Scheme.Opens.range_ι _).symm ▸ genericFiber_le_identityComponentOpen R G K hx
    have hmatch : (identityComponent R G).hom x₀ = s (pullback.snd G.hom s y) := by
      change G.hom ((identityComponentι R G).left x₀) = _; rw [hx₀, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    obtain ⟨z, hz1, _⟩ := Scheme.Pullback.exists_preimage_pullback x₀ (pullback.snd G.hom s y) hmatch
    exact ⟨z, (pullback.fst G.hom s).isOpenEmbedding.injective <| by rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply, hz1, hx₀]⟩
  have : IsIso φ.left := isIso_of_isOpenImmersion_of_opensRange_eq_top φ.left htop
  exact ⟨⟨(Over.isoMk (asIso φ.left) φ.w).inv, Over.OverMorphism.ext (IsIso.hom_inv_id _), Over.OverMorphism.ext (IsIso.inv_hom_id _)⟩⟩

private lemma specMap_algebraMap_residueField_closedPoint :
    Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) (closedPoint (ResidueField R)) = closedPoint R := by
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R (ResidueField R)) (closedPoint (ResidueField R)).asIdeal = (closedPoint R).asIdeal
  rw [show (closedPoint (ResidueField R)).asIdeal = maximalIdeal (ResidueField R) from rfl,
    show (closedPoint R).asIdeal = maximalIdeal R from rfl, maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, ResidueField.algebraMap_eq, ker_residue]

omit [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] in
private lemma specialFiberι_zeroPoint :
    TauCeti.specialFiberι R G.hom (specialFiberZeroPoint R G) = η[G].left (closedPoint R) := by
  let pt : Spec (.of (ResidueField R)) := closedPoint (ResidueField R)
  have hcomp : specialFiberZeroSection R G ≫ TauCeti.specialFiberι R G.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ η[G].left := pullback.lift_fst _ _ _
  change (specialFiberZeroSection R G ≫ TauCeti.specialFiberι R G.hom) pt = _
  rw [hcomp, Scheme.Hom.comp_apply, specMap_algebraMap_residueField_closedPoint]

/-- The unit section `η[G]` lands inside `identityComponentOpen R G`. -/
theorem range_one_le_identityComponentOpen :
    Set.range η[G].left ⊆ Set.range (identityComponentι R G).left := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  change Set.range η[G].left ⊆ Set.range (identityComponentOpen R G).ι; rw [Scheme.Opens.range_ι]
  rintro _ ⟨s₀, rfl⟩
  by_cases hs : s₀ = closedPoint R
  · subst hs; rw [← specialFiberι_zeroPoint R G]; exact (specialFiberι_mem_iff R G).mpr mem_connectedComponent
  · have hη : η[G].left ≫ G.hom = 𝟙 (Spec (.of R)) := by simpa only [Over.tensorUnit_hom, Over.tensorUnit_left] using η[G].w
    exact mem_identityComponentOpen_of_hom_ne R G fun hcp ↦ hs <| by rwa [← Scheme.Hom.comp_apply, hη] at hcp

/-- Inversion on `G` maps `G⁰` into `G⁰`. -/
theorem range_inv_le_identityComponentOpen :
    Set.range (identityComponentι R G ≫ ι[G]).left ⊆ Set.range (identityComponentι R G).left := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  change Set.range _ ⊆ Set.range (identityComponentOpen R G).ι; rw [Scheme.Opens.range_ι]
  rintro _ ⟨y, rfl⟩
  let x := (identityComponentι R G).left y
  have hx : x ∈ identityComponentOpen R G := by rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
  change ι[G].left x ∈ identityComponentOpen R G
  by_cases hcp : G.hom x = closedPoint R
  · obtain ⟨z, hz⟩ : x ∈ Set.range (TauCeti.specialFiberι R G.hom) := by rw [TauCeti.range_specialFiberι]; exact hcp
    let inv_s := ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))).map ι[G]).left
    have hcomm : inv_s ≫ TauCeti.specialFiberι R G.hom = TauCeti.specialFiberι R G.hom ≫ ι[G].left := pullback.lift_fst _ _ _
    have hfix : inv_s (specialFiberZeroPoint R G) = specialFiberZeroPoint R G := by
      have := TauCeti.isClosedImmersion_specialFiberι R G.hom
      apply (TauCeti.specialFiberι R G.hom).isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, specialFiberι_zeroPoint]
      let cp : (𝟙_ (Over (Spec (.of R)))).left := closedPoint R
      change (η[G] ≫ ι[G]).left cp = η[G].left cp; rw [GrpObj.one_inv]
    have hmem := (specialFiberι_mem_iff R G).mpr (by
      rw [← hfix]
      exact (isConnected_connectedComponent.image inv_s inv_s.continuous.continuousOn).subset_connectedComponent
        ⟨specialFiberZeroPoint R G, mem_connectedComponent, rfl⟩ ⟨z, (specialFiberι_mem_iff R G).mp (hz ▸ hx), rfl⟩)
    rwa [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, hz] at hmem
  · exact mem_identityComponentOpen_of_hom_ne R G fun hcp' ↦ hcp <| by rwa [← Scheme.Hom.comp_apply, ι[G].w] at hcp'

private def specialFiberIdentityComponentZeroSection :
    Spec (.of (ResidueField R)) ⟶ (TauCeti.specialFiber R (identityComponent R G).hom).left :=
  let e₀ := IsOpenImmersion.lift (identityComponentι R G).left η[G].left (range_one_le_identityComponentOpen R G)
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ e₀) (𝟙 _) (by
    have he₀ : e₀ ≫ (identityComponent R G).hom = 𝟙 (Spec (.of R)) := by
      change e₀ ≫ (identityComponentι R G).left ≫ G.hom = 𝟙 _
      rw [← Category.assoc, IsOpenImmersion.lift_fac]; simpa only [Over.tensorUnit_hom, Over.tensorUnit_left] using η[G].w
    change (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ e₀) ≫ (identityComponent R G).hom = _
    rw [Category.assoc, he₀, Category.comp_id, Category.id_comp])

private lemma connectedSpace_specialFiber_identityComponent :
    ConnectedSpace (TauCeti.specialFiber R (identityComponent R G).hom).left := by
  obtain ⟨e⟩ := exists_specialFiber_identityComponent_iso R G
  exact e.hom.left.homeomorph.symm.connectedSpace_iff.mp (Scheme.connectedSpace_connectedComponentOpen _ _)

private lemma geometricallyConnected_specialFiber_identityComponent :
    GeometricallyConnected (TauCeti.specialFiber R (identityComponent R G).hom).hom :=
  let _ := connectedSpace_specialFiber_identityComponent R G
  TauCeti.geometricallyConnected_of_section (s := specialFiberIdentityComponentZeroSection R G) (pullback.lift_snd _ _ _)

/-- Multiplication on `G` maps `G⁰ ×_R G⁰` into `G⁰`. -/
theorem range_mul_le_identityComponentOpen :
    Set.range ((identityComponentι R G ⊗ₘ identityComponentι R G) ≫ μ[G]).left ⊆
      Set.range (identityComponentι R G).left := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  change Set.range _ ⊆ Set.range (identityComponentOpen R G).ι; rw [Scheme.Opens.range_ι]
  rintro _ ⟨p, rfl⟩
  let G0 := identityComponent R G
  change μ[G].left ((identityComponentι R G ⊗ₘ identityComponentι R G).left p) ∈ identityComponentOpen R G
  by_cases hcp : (G0 ⊗ G0).hom p = closedPoint R
  · let resSpec := Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))
    let G0_s := (Over.pullback resSpec).obj G0
    have : GeometricallyConnected G0_s.hom := geometricallyConnected_specialFiber_identityComponent R G
    have : Smooth G0_s.hom := by dsimp [G0_s]; infer_instance
    have : UniversallyOpen G0_s.hom := UniversallyOpen.of_flat G0_s.hom; have : ConnectedSpace G0_s.left := connectedSpace_specialFiber_identityComponent R G
    have : ConnectedSpace (G0_s ⊗ G0_s).left := by change ConnectedSpace ↥(pullback G0_s.hom G0_s.hom); infer_instance
    let μ_pull := (Functor.LaxMonoidal.μ (Over.pullback resSpec) G0 G0).left
    have : IsIso (Functor.LaxMonoidal.μ (Over.pullback resSpec) G0 G0) := inferInstance
    have : IsIso μ_pull := inferInstanceAs (IsIso ((Over.forget _).map (Functor.LaxMonoidal.μ (Over.pullback resSpec) G0 G0)))
    obtain ⟨q₀, hq₀⟩ : p ∈ Set.range (TauCeti.specialFiberι R (G0 ⊗ G0).hom) := by rw [TauCeti.range_specialFiberι]; exact hcp
    let p_s : (G0_s ⊗ G0_s).left := (inv μ_pull) q₀
    have hp_s : pullback.fst (G0 ⊗ G0).hom resSpec (μ_pull p_s) = p := by
      rw [show μ_pull p_s = q₀ from by rw [← Scheme.Hom.comp_apply (f := inv μ_pull) (g := μ_pull), IsIso.inv_hom_id]; rfl]; exact hq₀
    let f : (G0_s ⊗ G0_s).left ⟶ G.left := μ_pull ≫ pullback.fst (G0 ⊗ G0).hom resSpec ≫ (identityComponentι R G ⊗ₘ identityComponentι R G).left ≫ μ[G].left
    have hf_base : f ≫ G.hom = (μ_pull ≫ pullback.snd (G0 ⊗ G0).hom resSpec) ≫ resSpec := by
      rw [show f = μ_pull ≫ pullback.fst (G0 ⊗ G0).hom resSpec ≫
          ((identityComponentι R G ⊗ₘ identityComponentι R G) ≫ μ[G]).left from by simp [f, Over.comp_left],
        Category.assoc, Category.assoc, ((identityComponentι R G ⊗ₘ identityComponentι R G) ≫ μ[G]).w, pullback.condition, Category.assoc]
    let f_s := pullback.lift f (μ_pull ≫ pullback.snd (G0 ⊗ G0).hom resSpec) hf_base
    have hfs : f_s ≫ TauCeti.specialFiberι R G.hom = f := pullback.lift_fst _ _ _
    let e₀_s : Spec (.of (ResidueField R)) ⟶ G0_s.left := specialFiberIdentityComponentZeroSection R G
    let diag_e : Spec (.of (ResidueField R)) ⟶ (G0_s ⊗ G0_s).left := pullback.lift e₀_s e₀_s rfl
    have he₀s : e₀_s ≫ pullback.fst G0.hom resSpec ≫ (identityComponentι R G).left = resSpec ≫ η[G].left := by
      dsimp only [e₀_s, specialFiberIdentityComponentZeroSection, G0, resSpec]
      rw [← Category.assoc]; erw [pullback.lift_fst]; rw [Category.assoc, IsOpenImmersion.lift_fac]
    have hdiag : diag_e ≫ f = resSpec ≫ η[G].left := by
      have hpair : diag_e ≫ μ_pull ≫ pullback.fst (G0 ⊗ G0).hom resSpec ≫
          (identityComponentι R G ⊗ₘ identityComponentι R G).left = resSpec ≫ (lift η[G] η[G]).left := by
        apply pullback.hom_ext <;> simp only [Category.assoc, Over.lift_left, pullback.lift_fst,
          pullback.lift_snd, Over.tensorHom_left_fst, Over.tensorHom_left_snd]
        · rw [← Category.assoc (pullback.fst _ _), ← Category.assoc μ_pull, Over.μ_pullback_left_fst_fst (f := resSpec) G0 G0,
            ← Category.assoc, ← Category.assoc, pullback.lift_fst, Category.assoc, he₀s]
        · rw [← Category.assoc (pullback.fst _ _), ← Category.assoc μ_pull, Over.μ_pullback_left_fst_snd (f := resSpec) G0 G0,
            ← Category.assoc, ← Category.assoc, pullback.lift_snd, Category.assoc, he₀s]
      rw [show diag_e ≫ f = (diag_e ≫ μ_pull ≫ pullback.fst (G0 ⊗ G0).hom resSpec ≫
          (identityComponentι R G ⊗ₘ identityComponentι R G).left) ≫ μ[G].left from by simp only [f, Category.assoc], hpair, Category.assoc]
      change resSpec ≫ ((1 : 𝟙_ (Over (Spec (.of R))) ⟶ G) * 1).left = _; rw [_root_.one_mul, MonObj.one_eq_one]
    have hfix : f_s (diag_e (closedPoint (ResidueField R))) = specialFiberZeroPoint R G := by
      have := TauCeti.isClosedImmersion_specialFiberι R G.hom
      apply (TauCeti.specialFiberι R G.hom).isClosedEmbedding.injective
      let pt : Spec (.of (ResidueField R)) := closedPoint (ResidueField R)
      change (f_s ≫ TauCeti.specialFiberι R G.hom) (diag_e pt) = _
      rw [hfs, ← Scheme.Hom.comp_apply, hdiag, Scheme.Hom.comp_apply, specMap_algebraMap_residueField_closedPoint, specialFiberι_zeroPoint]
    have hmem := (specialFiberι_mem_iff R G).mpr (by
      rw [← hfix]; exact (isConnected_univ.image f_s f_s.continuous.continuousOn).isPreconnected.subset_connectedComponent
        ⟨diag_e (closedPoint (ResidueField R)), Set.mem_univ _, rfl⟩ ⟨p_s, Set.mem_univ _, rfl⟩)
    rwa [← Scheme.Hom.comp_apply, hfs, show f p_s = μ[G].left ((identityComponentι R G ⊗ₘ identityComponentι R G).left p)
      from by simp only [f, Scheme.Hom.comp_apply, hp_s]] at hmem
  · exact mem_identityComponentOpen_of_hom_ne R G fun hcp' ↦ hcp <| by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at hcp'
      rwa [← Category.assoc, ← Over.comp_left, ((identityComponentι R G ⊗ₘ identityComponentι R G) ≫ μ[G]).w] at hcp'

/-- Lift a morphism into `G` whose set-theoretic range lies inside `G⁰` to a morphism into `G⁰`. -/
def openOverLift {H : Over (Spec (.of R))} (f : H ⟶ G)
    (hf : Set.range f.left ⊆ Set.range (identityComponentι R G).left) :
    H ⟶ identityComponent R G :=
  Over.homMk (IsOpenImmersion.lift (identityComponentι R G).left f.left hf) (by
    change IsOpenImmersion.lift (identityComponentι R G).left f.left hf ≫
      (identityComponentι R G).left ≫ G.hom = H.hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])

/-- The open identity component `G⁰` inherits a group scheme structure over `Spec R`. -/
@[instance_reducible]
def grpObjIdentityComponent : GrpObj (identityComponent R G) := by
  haveI : Mono (identityComponentι R G) := Over.mono_of_mono_left (identityComponentι R G)
  exact TauCeti.grpObjOfMono (identityComponentι R G)
    (openOverLift R G η[G] (range_one_le_identityComponentOpen R G))
    (openOverLift R G ((identityComponentι R G ⊗ₘ identityComponentι R G) ≫ μ[G])
      (range_mul_le_identityComponentOpen R G))
    (openOverLift R G (identityComponentι R G ≫ ι[G])
      (range_inv_le_identityComponentOpen R G))
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))

/-- The open immersion `G⁰ ⟶ G` is a group scheme homomorphism. -/
theorem isMonHom_identityComponentι :
    letI : GrpObj (identityComponent R G) := grpObjIdentityComponent R G
    IsMonHom (identityComponentι R G) := by
  have : Mono (identityComponentι R G) := Over.mono_of_mono_left (identityComponentι R G)
  exact TauCeti.isMonHom_grpObjOfMono (identityComponentι R G) _ _ _ _ _ _

/-- When `G_K` is geometrically connected, `G⁰ ⟶ Spec R` has geometrically connected fibres. -/
theorem geometricallyConnected_identityComponent
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    [GeometricallyConnected (TauCeti.genericFiber R K G.hom).hom] :
    GeometricallyConnected (identityComponent R G).hom := by
  let _ := ‹IsSeparated G.hom›; let _ := ‹QuasiCompact G.hom›
  rw [GeometricallyConnected.iff_geometricallyConnected_fiber,
    TauCeti.forall_fiberToSpecResidueField_iff K (identityComponent R G).hom @GeometricallyConnected]
  refine ⟨?_, geometricallyConnected_specialFiber_identityComponent R G⟩
  let e := asIso ((Over.pullback (Spec.algebraMap R K)).map (identityComponentι R G))
  have hw : e.hom.left ≫ (TauCeti.genericFiber R K G.hom).hom = (TauCeti.genericFiber R K (identityComponent R G).hom).hom := e.hom.w
  rw [← hw, MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected]; infer_instance

end GenericAndGroup

end IdentityComponent

end Lib.AlgebraicGeometry.Neron.Existence
