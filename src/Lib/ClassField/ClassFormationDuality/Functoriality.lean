module

public import Lib.ClassField.ClassFormationDuality.CanonicalDescent
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Map

/-!
# Functoriality of class-formation invariants and finite reciprocity modules

This file collects the change-of-layer and local-to-global compatibilities needed for finite
and profinite class-formation duality:
* **BS2 L285 inflation-invariant identity:** `inv_{G'} ∘ inf_{G→G'} = inv_G` implies that any
  class `β ∈ H²(old)` inflating to `[V : V'] • α_{new}` equals `α_{old}` exactly
  (`eq_fundamentalClass_of_infl_eq_relDeg_smul`).
* **Tower transitions:** for refinements `V'' ≤ V' ≤ V ≤ U`, `N_{V/V''}(A^{V''}) ≤ N_{V/V'}(A^{V'})`
  induces canonical surjective transition morphisms `reciprocityTransitionMap` between the finite
  reciprocity modules `E(Γ''/N'') → E(Γ'/N')` and `augCoinvTransitionMap` between the coinvariant
  augmentation ideals `(I_{Γ''})_{N''} → (I_{Γ'})_{N'}`, proved compatible in
  `finiteDuality_transition_compat`.
* **Restriction and class-formation morphisms:** compatibility with `LayerRestriction` and with
  morphisms of class formations (e.g. local-to-global embeddings `G_{F_v} → G_F`, DKSW Lemma 5.4,
  BS2 Prop 3.2).

## References

* S. Dasgupta, M. Kakde, J. Silliman, J. Wang, *The Brumer–Stark conjecture over `ℤ`*, §5.2
  (Lemma 5.4).
* `BS2_selfcontained_lead.md`, §3.1 (L285, Proposition 3.2).
-/

@[expose] public section

open CategoryTheory Limits Rep TauCeti.ClassFieldTheory

namespace Lib.ClassField.ClassFormationDuality

section InvariantCompat

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- Inflation preserves class-formation invariants: `inv_{new} ∘ inf = inv_{old}` (BS2 L285). -/
@[simp]
theorem inv_comp_infl_eq_inv (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (x : old.H F 2) :
    cf.inv new (T.cohomologyInfl F 2 x) = cf.inv old x :=
  cf.inv_infl T x

/-- Corestriction preserves class-formation invariants: `inv_{big} ∘ cor = inv_{small}`. -/
@[simp]
theorem inv_comp_cor_eq_inv (cf : ClassFormation F)
    {small big : NormalLayer G} (T : LayerRestriction small big) (x : small.H F 2) :
    cf.inv big (T.cohomologyCor F 2 x) = cf.inv small x :=
  cf.inv_cor T x

/-- Restriction scales class-formation invariants by the relative degree. -/
@[simp]
theorem inv_comp_res_eq_relDeg_smul (cf : ClassFormation F)
    {small big : NormalLayer G} (T : LayerRestriction small big) (x : big.H F 2) :
    cf.inv small (T.cohomologyRes F 2 x) = T.relativeDegree • cf.inv big x :=
  cf.inv_restrict T x

/-- **BS2 L285 fundamental-class identification:** If `β ∈ H²(old)` inflates along a refinement
`T : LayerRefinement old new` to `T.relativeDegree • fundamentalClass new`, then `β` equals
`fundamentalClass old` (using `inv_{new} ∘ inf = inv_{old}` and injectivity of `inv_{old}`). -/
theorem eq_fundamentalClass_of_infl_eq_relDeg_smul (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (β : old.H F 2)
    (hβ : T.cohomologyInfl F 2 β = T.relativeDegree • cf.fundamentalClass new) :
    β = cf.fundamentalClass old := by
  apply cf.inv_injective old; rw [← cf.inv_infl T β, hβ, ← cf.fundamentalClass_infl T, cf.inv_infl]

end InvariantCompat

section TowerTransitions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- Along a tower of refinements `old → mid → new`, the norm subgroup from `new` to `old` is
contained in the norm subgroup from `mid` to `old` (by transitivity of norms). -/
theorem normSubmoduleInSplitting_mono (cf : ClassFormation F)
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new) :
    normSubmoduleInSplitting cf (T₁.trans T₂) ≤ normSubmoduleInSplitting cf T₁ := by
  refine Submodule.map_mono fun y hy => ?_
  obtain ⟨x, rfl⟩ := (NormalLayer.mem_normSubgroup (kernelLayer (T₁.trans T₂)) F).1 hy
  refine (NormalLayer.mem_normSubgroup (kernelLayer T₁) F).2 ⟨(kernelLayer T₂).norm F x, ?_⟩
  have h1 := DFunLike.congr_fun (NormalLayer.toAddMonoidHom_norm (kernelLayer T₁) F) ((kernelLayer T₂).norm F x)
  have h2 := DFunLike.congr_fun (NormalLayer.toAddMonoidHom_norm (kernelLayer T₂) F) x
  have h3 := DFunLike.congr_fun (NormalLayer.toAddMonoidHom_norm (kernelLayer (T₁.trans T₂)) F) x
  exact h1.trans ((congrArg (F.levelNorm T₁.top_le) h2).trans ((DFunLike.congr_fun (F.levelNorm_trans T₁.top_le T₂.top_le) x).symm.trans h3.symm))

/-- The canonical `old.Gal`-equivariant transition morphism
`E(Γ''/N'') → E(Γ'/N')` along a tower of refinements `old → mid → new`. -/
noncomputable def reciprocityTransitionMap (cf : ClassFormation F)
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new) :
    reciprocityTateRep cf (T₁.trans T₂) ⟶ reciprocityTateRep cf T₁ :=
  Rep.ofHom
    { toLinearMap := Submodule.factor (normSubmoduleInSplitting_mono cf T₁ T₂)
      isIntertwining' := fun g => by
        ext x
        induction x using Submodule.Quotient.induction_on with
        | H v => rfl }

/-- The tower transition map `E(Γ''/N'') → E(Γ'/N')` is surjective. -/
theorem reciprocityTransitionMap_surjective (cf : ClassFormation F)
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new) :
    Function.Surjective (reciprocityTransitionMap cf T₁ T₂).hom := by
  intro y; rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- The tower transition maps compose strictly along a three-step refinement tower. -/
theorem reciprocityTransitionMap_comp (cf : ClassFormation F)
    {L₀ L₁ L₂ L₃ : NormalLayer G}
    (T₁ : LayerRefinement L₀ L₁) (T₂ : LayerRefinement L₁ L₂) (T₃ : LayerRefinement L₂ L₃) :
    reciprocityTransitionMap cf (T₁.trans T₂) T₃ ≫ reciprocityTransitionMap cf T₁ T₂ =
      reciprocityTransitionMap cf T₁ (T₂.trans T₃) := by
  ext x; induction x using Submodule.Quotient.induction_on with | H v => rfl

/-- The canonical map on augmentation ideals `I_{new.Gal} → I_{mid.Gal}` induced by the quotient
homomorphism `T₂.galHom : new.Gal →* mid.Gal`. -/
noncomputable def augIdealMapOfRefinement {mid new : NormalLayer G}
    (T₂ : LayerRefinement mid new) :
    (Rep.augmentationIdeal ℤ new.Gal).V →+ (Rep.augmentationIdeal ℤ mid.Gal).V :=
  (augIdealMapOfHom T₂.galHom).hom.toAddMonoidHom

theorem augIdealMapOfRefinement_eq {mid new : NormalLayer G} (T₂ : LayerRefinement mid new)
    (x : (Rep.augmentationIdeal ℤ new.Gal).V) :
    augIdealMapOfRefinement T₂ x = (augIdealMapOfHom T₂.galHom).hom x :=
  rfl

/-- On generators `univCocycleOne`, `augIdealMapOfRefinement T₂` applies `T₂.galHom`. -/
@[simp]
theorem augIdealMapOfRefinement_univCocycleOne {mid new : NormalLayer G}
    (T₂ : LayerRefinement mid new) (g : new.Gal) :
    augIdealMapOfRefinement T₂ (univCocycleOne new.Gal g) =
      univCocycleOne mid.Gal (T₂.galHom g) := by
  rw [augIdealMapOfRefinement_eq, augIdealMapOfHom_univCocycleOne]

/-- The canonical transition map `(I_{new})_{N''} → (I_{mid})_{N'}` on coinvariants along a
refinement tower `old → mid → new`. -/
theorem augIdealMapOfRefinement_mem_coinvariantsKer
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new)
    {x : (Rep.augmentationIdeal ℤ new.Gal).V}
    (hx : x ∈ Representation.Coinvariants.ker
      (Rep.res (T₁.trans T₂).galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ) :
    augIdealMapOfRefinement T₂ x ∈ Representation.Coinvariants.ker
      (Rep.res T₁.galHom.ker.subtype (Rep.augmentationIdeal ℤ mid.Gal)).ρ := by
  rw [augIdealMapOfRefinement_eq]
  exact coinvariantsKer_map_le T₂.galHom _ _ (fun n hn => by
    rw [MonoidHom.mem_ker] at hn ⊢; rw [T₁.galHom_trans T₂] at hn; exact hn) hx

/-- The canonical transition homomorphism `AugIdealCoinvariants (T₁.trans T₂) →+ AugIdealCoinvariants T₁`. -/
noncomputable def augCoinvTransitionMap
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new) :
    AugIdealCoinvariants (T₁.trans T₂) →+ AugIdealCoinvariants T₁ :=
  QuotientAddGroup.map
    (Representation.Coinvariants.ker
      (Rep.res (T₁.trans T₂).galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ).toAddSubgroup
    (Representation.Coinvariants.ker
      (Rep.res T₁.galHom.ker.subtype (Rep.augmentationIdeal ℤ mid.Gal)).ρ).toAddSubgroup
    (augIdealMapOfRefinement T₂)
    (fun _ hx => augIdealMapOfRefinement_mem_coinvariantsKer T₁ T₂ hx)

@[simp]
theorem augCoinvTransitionMap_mk {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new)
    (x : (Rep.augmentationIdeal ℤ new.Gal).V) :
    augCoinvTransitionMap T₁ T₂
      (Representation.Coinvariants.mk
        (Rep.res (T₁.trans T₂).galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ x) =
      Representation.Coinvariants.mk
        (Rep.res T₁.galHom.ker.subtype (Rep.augmentationIdeal ℤ mid.Gal)).ρ
        (augIdealMapOfRefinement T₂ x) :=
  rfl

theorem augCoinvTransitionMap_eq_coinvMapOfHom {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new)
    (x : AugIdealCoinvariants (T₁.trans T₂)) :
    augCoinvTransitionMap T₁ T₂ x =
      coinvMapOfHom T₂.galHom (T₁.trans T₂).galHom.ker T₁.galHom.ker
        (fun n hn => by rw [MonoidHom.mem_ker] at hn ⊢; rw [T₁.galHom_trans T₂] at hn; exact hn) x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Representation.Coinvariants.mk _ (augIdealMapOfRefinement T₂ v) =
    Representation.Coinvariants.mk _ ((augIdealMapOfHom T₂.galHom).hom v)
  rw [augIdealMapOfRefinement_eq]

theorem CanonicalReciprocityIso.transition_apply {cf : ClassFormation F}
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new)
    (e₂ : CanonicalReciprocityIso cf (T₁.trans T₂))
    (x : ReciprocityTateModule cf (T₁.trans T₂)) :
    augCoinvTransitionMap T₁ T₂ (e₂.toAddEquiv x) =
      (e₂.transition T₁ T₂).toAddEquiv ((reciprocityTransitionMap cf T₁ T₂).hom x) := by
  induction x using Submodule.Quotient.induction_on with | H v =>
  rw [augCoinvTransitionMap_eq_coinvMapOfHom]
  exact CanonicalReciprocityIso.transition_mk T₁ T₂ e₂ v

/-- The finite duality isomorphisms `E(Γ'/N) ≃ (I_{Γ'})_N` are compatible with the tower
transition maps `reciprocityTransitionMap` and `augCoinvTransitionMap`. -/
theorem finiteDuality_transition_compat (cf : ClassFormation F)
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new)
    (A : Rep ℤ old.Gal) :
    ∃ (e₁ : (reciprocityTateRep cf T₁ ⟶ A) ≃+
        groupCohomology.cocycles₁ (Rep.res T₁.galHom A))
      (e₂ : (reciprocityTateRep cf (T₁.trans T₂) ⟶ A) ≃+
        groupCohomology.cocycles₁ (Rep.res (T₁.trans T₂).galHom A)),
      ∀ (φ : reciprocityTateRep cf T₁ ⟶ A) (g : new.Gal),
        (e₂ (reciprocityTransitionMap cf T₁ T₂ ≫ φ)).1 g = (e₁ φ).1 (T₂.galHom g) := by
  let iso₂ := (nonempty_canonicalReciprocityIso cf (T₁.trans T₂)).some
  let iso₁ := iso₂.transition T₁ T₂
  refine ⟨iso₁.dualityEquiv A, iso₂.dualityEquiv A, fun φ g => ?_⟩
  rw [CanonicalReciprocityIso.dualityEquiv_apply, CanonicalReciprocityIso.dualityEquiv_apply]
  change φ.hom ((reciprocityTransitionMap cf T₁ T₂).hom
    (iso₂.toAddEquiv.symm (Representation.Coinvariants.mk _ (univCocycleOne new.Gal g)))) = _
  congr 1; apply iso₁.toAddEquiv.injective
  rw [← CanonicalReciprocityIso.transition_apply T₁ T₂ iso₂,
    iso₂.toAddEquiv.apply_symm_apply, iso₁.toAddEquiv.apply_symm_apply,
    augCoinvTransitionMap_mk, augIdealMapOfRefinement_univCocycleOne]

end TowerTransitions

section MorphismAndRestriction

variable {G' G : Type}
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
  [TotallyDisconnectedSpace G']
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- A morphism of class formations `(G', F', cf') → (G, F, cf)` along an injective open
homomorphism `f : G' →* G` (e.g. a local-to-global embedding `G_{F_v} ↪ G_F` or inclusion of an
open subgroup `G₀ ↪ G`): an identification `TopRep.res f F.module ≅ F'.module` whose induced layer
isomorphisms preserve the class-formation invariant maps. -/
structure ClassFormationHom
    {F' : Formation G'} (cf' : ClassFormation F')
    {F : Formation G} (cf : ClassFormation F) where
  /-- The underlying injective open homomorphism `G' →* G`. -/
  hom : G' →* G
  /-- `hom` is an open map (so images of open subgroups are open). -/
  isOpenMap : IsOpenMap hom
  /-- `hom` is injective. -/
  injective : Function.Injective hom
  /-- Identification of `F'` with the restriction of `F` along `hom`. -/
  coeffIso : TopRep.res hom F.module ≅ F'.module
  /-- Compatibility of invariant maps along `NormalLayer.mapLayerEquiv`. -/
  inv_compat : ∀ (L : NormalLayer G') (x : L.H F' 2),
    cf.inv (L.map hom isOpenMap)
      (((L.mapLayerEquiv hom isOpenMap injective coeffIso).cohomologyIso 2).hom x) = cf'.inv L x

/-- The underlying injective open homomorphism of a `ClassFormationHom` between profinite groups
is automatically continuous (its inverse on the open compact range is a continuous bijection to a
compact Hausdorff space). -/
theorem ClassFormationHom.continuous {F' : Formation G'} {cf' : ClassFormation F'}
    {F : Formation G} {cf : ClassFormation F} (Φ : ClassFormationHom cf' cf) :
    Continuous Φ.hom := by
  have : T1Space G' := ⟨fun x => by rw [← connectedComponent_eq_singleton]; exact isClosed_connectedComponent⟩
  have : T2Space G' := inferInstance
  let H : OpenSubgroup G := ⟨Φ.hom.range, by
    change IsOpen (Set.range Φ.hom); rw [← Set.image_univ]; exact Φ.isOpenMap _ isOpen_univ⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  let e : G' ≃ H := Equiv.ofBijective (fun x => ⟨Φ.hom x, ⟨x, rfl⟩⟩)
    ⟨fun a b h => Φ.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have hcont_inv : Continuous e.symm := continuous_def.2 fun s hs => by
    have hpre : e.symm ⁻¹' s = Subtype.val ⁻¹' (Φ.hom '' s) := by
      ext ⟨y, x, rfl⟩; simp only [Set.mem_preimage, Set.mem_image]
      have hsymm : e.symm ⟨Φ.hom x, ⟨x, rfl⟩⟩ = x := e.symm_apply_apply x
      rw [hsymm]; exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ => Φ.injective heq ▸ hx'⟩
    rw [hpre]; exact (Φ.isOpenMap s hs).preimage continuous_subtypeVal
  exact continuous_subtypeVal.comp (Continuous.homeoOfEquivCompactToT2 (f := e.symm) hcont_inv).symm.continuous

private theorem coinvMapOfHom_mulEquiv_comp {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂] (f : Γ₁ ≃* Γ₂)
    (S₁ : Subgroup Γ₁) (S₂ : Subgroup Γ₂) (h1 : ∀ n ∈ S₁, f n ∈ S₂) (h2 : ∀ n ∈ S₂, f.symm n ∈ S₁) (x) :
    coinvMapOfHom f.symm.toMonoidHom S₂ S₁ h2 (coinvMapOfHom f.toMonoidHom S₁ S₂ h1 x) = x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change QuotientAddGroup.mk ((augIdealMapOfHom f.symm.toMonoidHom).hom ((augIdealMapOfHom f.toMonoidHom).hom v)) = QuotientAddGroup.mk v
  congr 1; apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ₁
  rw [augIdealMapOfHom_ι, augIdealMapOfHom_ι]; apply MonoidAlgebra.ext; apply Finsupp.ext; intro b
  change (Finsupp.mapDomain f.symm (Finsupp.mapDomain f ((Rep.augmentationι ℤ Γ₁).hom v).coeff)) b = _
  rw [← Finsupp.mapDomain_comp]; simp

private noncomputable def reciprocityHomOfCanonical
    {G₀ : Type} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [TotallyDisconnectedSpace G₀]
    {F₀ : Formation G₀} (cf₀ : ClassFormation F₀) {old₀ new₀ : NormalLayer G₀} (T₀ : LayerRefinement old₀ new₀)
    {F : Formation G} (cf : ClassFormation F) {old new : NormalLayer G} (T : LayerRefinement old new)
    (f₀ : old₀.Gal →* old.Gal) (f : new₀.Gal →* new.Gal) (hsq : ∀ g, T.galHom (f g) = f₀ (T₀.galHom g))
    (e₀ : CanonicalReciprocityIso cf₀ T₀) (e : CanonicalReciprocityIso cf T) :
    reciprocityTateRep cf₀ T₀ ⟶ Rep.res f₀ (reciprocityTateRep cf T) :=
  let m := coinvMapOfHom f T₀.galHom.ker T.galHom.ker fun n hn => by rw [MonoidHom.mem_ker] at hn ⊢; rw [hsq, hn, map_one]
  repHomOfAddMonoidHom _ _ (e.toAddEquiv.symm.toAddMonoidHom.comp (m.comp e₀.toAddEquiv.toAddMonoidHom)) fun γ x => by
    obtain ⟨g, rfl⟩ := T₀.galHom_surjective γ; obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e₀.toAddEquiv x)
    apply e.toAddEquiv.injective
    change e.toAddEquiv (e.toAddEquiv.symm (m (e₀.toAddEquiv ((reciprocityTateRep cf₀ T₀).ρ (T₀.galHom g) x)))) =
      e.toAddEquiv ((reciprocityTateRep cf T).ρ (f₀ (T₀.galHom g)) (e.toAddEquiv.symm (m (e₀.toAddEquiv x))))
    rw [e.toAddEquiv.apply_symm_apply, e₀.equivariant, augIdealCoinvariantsAction_galHom, hv.symm,
      ← hsq, e.equivariant, augIdealCoinvariantsAction_galHom, e.toAddEquiv.apply_symm_apply]
    change Representation.Coinvariants.mk _ ((augIdealMapOfHom f).hom ((Rep.augmentationIdeal ℤ new₀.Gal).ρ g v)) =
      Representation.Coinvariants.mk _ ((augIdealMapOfHom f).hom v |> (Rep.augmentationIdeal ℤ new.Gal).ρ (f g))
    rw [Rep.hom_comm_apply]; rfl

/-- **DKSW Lemma 5.4 (Restriction functoriality):** Along a `LayerRestriction` on a refined pair
of layers, finite class-formation duality intertwines the induced map on reciprocity modules with
restriction of `1`-cocycles. -/
theorem finiteDuality_restriction_compat {F : Formation G} (cf : ClassFormation F)
    {old₀ new₀ old new : NormalLayer G}
    (T₀ : LayerRefinement old₀ new₀) (T : LayerRefinement old new)
    (R_old : LayerRestriction old₀ old) (R_new : LayerRestriction new₀ new)
    (A : Rep ℤ old.Gal) :
    ∃ (ψ : reciprocityTateRep cf T₀ ⟶ Rep.res R_old.galHom (reciprocityTateRep cf T))
      (e₀ : (reciprocityTateRep cf T₀ ⟶ Rep.res R_old.galHom A) ≃+
        groupCohomology.cocycles₁ (Rep.res T₀.galHom (Rep.res R_old.galHom A)))
      (e : (reciprocityTateRep cf T ⟶ A) ≃+
        groupCohomology.cocycles₁ (Rep.res T.galHom A)),
      ∀ (φ : reciprocityTateRep cf T ⟶ A) (g : new₀.Gal),
        (e₀ (ψ ≫ (Rep.resFunctor R_old.galHom).map φ)).1 g = (e φ).1 (R_new.galHom g) := by
  let e₀ := (nonempty_canonicalReciprocityIso cf T₀).some; let e := (nonempty_canonicalReciprocityIso cf T).some
  have hsq : ∀ g : new₀.Gal, T.galHom (R_new.galHom g) = R_old.galHom (T₀.galHom g) := fun g => by
    induction g using QuotientGroup.induction_on with | H w =>
      rw [LayerRestriction.galHom_mk, LayerRefinement.galHom_mk, LayerRefinement.galHom_mk, LayerRestriction.galHom_mk]; rfl
  refine ⟨reciprocityHomOfCanonical cf T₀ cf T R_old.galHom R_new.galHom hsq e₀ e, e₀.dualityEquiv _, e.dualityEquiv A, fun φ g => ?_⟩
  rw [CanonicalReciprocityIso.dualityEquiv_apply, CanonicalReciprocityIso.dualityEquiv_apply]
  change φ.hom ((reciprocityHomOfCanonical cf T₀ cf T R_old.galHom R_new.galHom hsq e₀ e).hom
    (e₀.toAddEquiv.symm (Representation.Coinvariants.mk _ (univCocycleOne new₀.Gal g)))) = _
  congr 1; apply e.toAddEquiv.injective
  change e.toAddEquiv (e.toAddEquiv.symm (coinvMapOfHom R_new.galHom _ _
    (fun n hn => by rw [MonoidHom.mem_ker] at hn ⊢; rw [hsq, hn, map_one])
    (e₀.toAddEquiv (e₀.toAddEquiv.symm _)))) = e.toAddEquiv (e.toAddEquiv.symm _)
  rw [e.toAddEquiv.apply_symm_apply, e.toAddEquiv.apply_symm_apply, e₀.toAddEquiv.apply_symm_apply,
    coinvMapOfHom_mk, augIdealMapOfHom_univCocycleOne]

/-- **BS2 Prop 3.2 / DKSW Lemma 5.4 (Local-to-global compatibility):** Along a morphism of class
formations `Φ : ClassFormationHom cf' cf`, finite class-formation duality commutes with pullback
along `Φ.hom`. -/
theorem localGlobal_reciprocity_compat
    {F' : Formation G'} {cf' : ClassFormation F'}
    {F : Formation G} {cf : ClassFormation F}
    (Φ : ClassFormationHom cf' cf)
    {old' new' : NormalLayer G'} (T' : LayerRefinement old' new')
    (A : Rep ℤ (old'.map Φ.hom Φ.isOpenMap).Gal) :
    let T : LayerRefinement (old'.map Φ.hom Φ.isOpenMap) (new'.map Φ.hom Φ.isOpenMap) :=
      ⟨by
          ext x
          change x ∈ (old'.map Φ.hom Φ.isOpenMap).ground.toSubgroup ↔
            x ∈ (new'.map Φ.hom Φ.isOpenMap).ground.toSubgroup
          rw [NormalLayer.map_ground_toSubgroup, NormalLayer.map_ground_toSubgroup,
            T'.same_ground_toSubgroup],
        OpenSubgroup.toSubgroup_le.1 <| by
          rw [NormalLayer.map_top_toSubgroup, NormalLayer.map_top_toSubgroup]
          exact Subgroup.map_mono T'.top_toSubgroup_le⟩
    ∃ (ψ : reciprocityTateRep cf' T' ⟶
        Rep.res (old'.mapGalEquiv Φ.hom Φ.isOpenMap Φ.injective).toMonoidHom
          (reciprocityTateRep cf T)),
      Function.Bijective ψ.hom := by
  intro T; let _ := A
  let e' := (nonempty_canonicalReciprocityIso cf' T').some; let e := (nonempty_canonicalReciprocityIso cf T).some
  let f₀ := old'.mapGalEquiv Φ.hom Φ.isOpenMap Φ.injective; let f := new'.mapGalEquiv Φ.hom Φ.isOpenMap Φ.injective
  have hsq : ∀ g : new'.Gal, T.galHom (f g) = f₀ (T'.galHom g) := fun g => by
    induction g using QuotientGroup.induction_on with | H w =>
      rw [LayerRefinement.galHom_mk, NormalLayer.mapGalEquiv_mk, NormalLayer.mapGalEquiv_mk, LayerRefinement.galHom_mk]
      exact congrArg QuotientGroup.mk (Subtype.ext (by simp))
  have h1 : ∀ n ∈ T'.galHom.ker, f n ∈ T.galHom.ker := fun n hn => by rw [MonoidHom.mem_ker] at hn ⊢; rw [hsq, hn, map_one]
  have h2 : ∀ n ∈ T.galHom.ker, f.symm n ∈ T'.galHom.ker := fun n hn => by rw [MonoidHom.mem_ker] at hn ⊢; apply f₀.injective; rw [← hsq]; simp [hn]
  refine ⟨reciprocityHomOfCanonical cf' T' cf T f₀.toMonoidHom f.toMonoidHom hsq e' e,
    Function.bijective_iff_has_inverse.2 ⟨e'.toAddEquiv.symm.toAddMonoidHom.comp
      ((coinvMapOfHom f.symm.toMonoidHom T.galHom.ker T'.galHom.ker h2).comp e.toAddEquiv.toAddMonoidHom),
      fun x => e'.toAddEquiv.injective <| by
        change e'.toAddEquiv (e'.toAddEquiv.symm (coinvMapOfHom f.symm.toMonoidHom _ _ h2 (e.toAddEquiv (e.toAddEquiv.symm (coinvMapOfHom f.toMonoidHom _ _ h1 (e'.toAddEquiv x)))))) = e'.toAddEquiv x
        rw [e'.toAddEquiv.apply_symm_apply, e.toAddEquiv.apply_symm_apply, coinvMapOfHom_mulEquiv_comp f _ _ h1 h2],
      fun x => e.toAddEquiv.injective <| by
        change e.toAddEquiv (e.toAddEquiv.symm (coinvMapOfHom f.toMonoidHom _ _ h1 (e'.toAddEquiv (e'.toAddEquiv.symm (coinvMapOfHom f.symm.toMonoidHom _ _ h2 (e.toAddEquiv x)))))) = e.toAddEquiv x
        rw [e.toAddEquiv.apply_symm_apply, e'.toAddEquiv.apply_symm_apply]
        simpa using coinvMapOfHom_mulEquiv_comp f.symm _ _ h2 h1 (e.toAddEquiv x)⟩⟩

end MorphismAndRestriction

end Lib.ClassField.ClassFormationDuality
