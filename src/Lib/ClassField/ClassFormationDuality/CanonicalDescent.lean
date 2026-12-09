module

public import Lib.ClassField.ClassFormationDuality.AugCoinv
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap

/-!
# Canonical finite reciprocity isomorphisms and tower transitions

This file packages the canonical finite-level reciprocity isomorphisms `CanonicalReciprocityIso cf T`:
* `CanonicalReciprocityIso cf T`: `old.Gal`-equivariant isomorphisms
  `ReciprocityTateModule cf T ≃+ AugIdealCoinvariants T` commuting with `reciprocityKernelMap`
  and `reciprocityTateToAug`;
* `nonempty_canonicalReciprocityIso` and `finite_canonicalReciprocityIso`: every level admits a
  nonempty finite torsor of canonical reciprocity isomorphisms;
* `CanonicalReciprocityIso.transition` (`_mk`, `_comp`): strict tower transitions commuting with
  `reciprocityTransitionMap` and `augCoinvTransitionMap`;
* `CanonicalReciprocityIso.dualityEquiv`: finite duality
  `(reciprocityTateRep cf T ⟶ A) ≃+ Z¹(new.Gal, A)`.
-/

@[expose] public section

open CategoryTheory Limits Rep TauCeti.ClassFieldTheory

namespace Lib.ClassField.ClassFormationDuality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- Canonical extension-isomorphism class `ReciprocityTateModule cf T ≃+ AugIdealCoinvariants T`
respecting the `old.Gal`-action, the choice-free kernel map `reciprocityKernelMap`, and the
projection to `I_{old.Gal}`. -/
structure CanonicalReciprocityIso (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) where
  toAddEquiv : ReciprocityTateModule cf T ≃+ AugIdealCoinvariants T
  equivariant : ∀ (g : new.Gal) (x : ReciprocityTateModule cf T),
    toAddEquiv ((reciprocityTateRep cf T).ρ (T.galHom g) x) =
      (augIdealCoinvariantsRep T).ρ (T.galHom g) (toAddEquiv x)
  comp_normQuotient : ∀ q : (kernelLayer T).NormQuotient F,
    toAddEquiv (normQuotientToReciprocityTate cf T q) = reciprocityKernelMap cf T q
  comp_toAug : ∀ x : ReciprocityTateModule cf T,
    (augCoinvToAug T).hom (toAddEquiv x) = reciprocityTateToAug cf T x

@[ext]
theorem CanonicalReciprocityIso.ext {cf : ClassFormation F}
    {old new : NormalLayer G} {T : LayerRefinement old new}
    {e₁ e₂ : CanonicalReciprocityIso cf T}
    (h : ∀ x, e₁.toAddEquiv x = e₂.toAddEquiv x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact AddEquiv.ext h

/-- Existence of a canonical reciprocity isomorphism for every finite refinement `T`. -/
theorem nonempty_canonicalReciprocityIso (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    Nonempty (CanonicalReciprocityIso cf T) := by
  obtain ⟨e, he₁, he₂, he₃, he₄⟩ := exists_coinflation_splittingEquiv_strong cf T
  let ρNV := (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ
  let ρNI := (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ
  let f : (tateSplittingModule cf old).V →+ AugIdealCoinvariants T :=
    (splittingCoinvProj cf T).comp e.symm.toAddMonoidHom
  have hf_ker : (normSubmoduleInSplitting cf T).toAddSubgroup ≤ f.ker := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := (NormalLayer.mem_normSubgroup (kernelLayer T) F).1 hy
    let a' : F.level new.top := ⟨a.1, a.2⟩
    change splittingCoinvProj cf T (e.symm ((tateSplittingIncl cf old).hom y)) = 0
    rw [← ha, show (kernelLayer T).norm F a = (kernelLayer T).norm F a' from rfl,
      ← he₁ a', e.symm_apply_apply, splittingCoinvProj_mk,
      ← ConcreteCategory.comp_apply, tateSplittingIncl_comp_proj]; simp
  let q : ReciprocityTateModule cf T →+ AugIdealCoinvariants T :=
    QuotientAddGroup.lift (normSubmoduleInSplitting cf T).toAddSubgroup f hf_ker
  have hsurjP := (Rep.epi_iff_surjective _).1 (tateSplittingModule_shortExact cf new).epi_g
  have hker_surj : ∀ y ∈ Representation.Coinvariants.ker ρNI,
      ∃ x ∈ Representation.Coinvariants.ker ρNV, (tateSplittingProj cf new).hom x = y := fun y hy =>
    Submodule.span_induction
      (by rintro _ ⟨⟨n, z⟩, rfl⟩; obtain ⟨v, hv⟩ := hsurjP z
          exact ⟨ρNV n v - v, Submodule.subset_span ⟨⟨n, v⟩, rfl⟩, by
            rw [map_sub, show (tateSplittingProj cf new).hom (ρNV n v) =
              ρNI n ((tateSplittingProj cf new).hom v) from Rep.hom_comm_apply _ n.1 v, hv]⟩)
      ⟨0, Submodule.zero_mem _, map_zero _⟩
      (fun _ _ _ _ ⟨xa, hxa, ha⟩ ⟨xb, hxb, hb⟩ =>
        ⟨xa + xb, Submodule.add_mem _ hxa hxb, by rw [map_add, ha, hb]⟩)
      (fun r _ _ ⟨xa, hxa, ha⟩ =>
        ⟨@HSMul.hSMul ℤ _ _ (@instHSMul _ _
            (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).hV2.toSMul) r xa,
          Submodule.smul_mem _ r hxa, by
          rw [rep_smul_eq (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)),
            rep_smul_eq (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)),
            map_zsmul, ha]⟩) hy
  have hq_bij : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
    · induction z using QuotientAddGroup.induction_on with | H v =>
      obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective _ (e.symm v)
      obtain ⟨k, hk, hpk⟩ := hker_surj _ ((Representation.Coinvariants.mk_eq_zero ρNI).1 <| by
        change splittingCoinvProj cf T (Representation.Coinvariants.mk ρNV w) = 0
        rw [show Representation.Coinvariants.mk ρNV w = e.symm v from hw]; exact hz)
      obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1
        (tateSplittingModule_shortExact cf new).exact (w - k)).1 (by
          change (tateSplittingProj cf new).hom (w - k) = 0; rw [map_sub]; exact sub_eq_zero.2 hpk.symm)
      rw [show v = (tateSplittingIncl cf old).hom ((kernelLayer T).norm F a) by
        rw [← he₁ a, ha, show Representation.Coinvariants.mk ρNV (w - k) = e.symm v by
          rw [map_sub, (Representation.Coinvariants.mk_eq_zero ρNV).2 hk, sub_zero]; exact hw,
          e.apply_symm_apply]]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_map_of_mem ((NormalLayer.mem_normSubgroup (kernelLayer T) F).2 ⟨a, rfl⟩))
    · obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ y; obtain ⟨w, hw⟩ := hsurjP x
      refine ⟨Submodule.Quotient.mk (e (Representation.Coinvariants.mk ρNV w)), ?_⟩
      change splittingCoinvProj cf T (e.symm (e (Representation.Coinvariants.mk ρNV w))) = y
      rw [e.symm_apply_apply, splittingCoinvProj_mk, hw]; exact hx
  refine ⟨{ toAddEquiv := AddEquiv.ofBijective q hq_bij, equivariant := ?_, comp_normQuotient := ?_, comp_toAug := ?_ }⟩
  · intro g z; induction z using QuotientAddGroup.induction_on with | H v =>
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective _ (e.symm v)
    have heact : e.symm ((tateSplittingModule cf old).ρ (T.galHom g) v) =
        Representation.Coinvariants.mk ρNV ((tateSplittingModule cf new).ρ g w) :=
      e.injective (by
        rw [e.apply_symm_apply, he₂, show e (Representation.Coinvariants.mk ρNV w) = v by
          rw [show Representation.Coinvariants.mk ρNV w = e.symm v from hw, e.apply_symm_apply]])
    rw [augIdealCoinvariantsAction_galHom]
    change splittingCoinvProj cf T (e.symm ((tateSplittingModule cf old).ρ (T.galHom g) v)) =
      Submodule.mapQ _ _ ((Rep.augmentationIdeal ℤ new.Gal).ρ g) _ (splittingCoinvProj cf T (e.symm v))
    rw [heact, ← show Representation.Coinvariants.mk ρNV w = e.symm v from hw,
      splittingCoinvProj_mk, splittingCoinvProj_mk]; change _ = Representation.Coinvariants.mk _ _
    rw [Rep.hom_comm_apply]
  · intro z; induction z using Submodule.Quotient.induction_on with | H a =>
    let eNorm := AddEquiv.ofBijective _ (splittingNormCoinvariantsToInvariants_bijective cf T)
    let w := eNorm.symm ⟨(tateSplittingIncl cf new).hom ((T.repHom F).hom a),
      incl_repHom_mem_invariants cf T a⟩
    have hw : (splittingNormCoinvariantsToInvariants cf T w).1 =
        (tateSplittingIncl cf new).hom ((T.repHom F).hom a) :=
      congrArg Subtype.val (eNorm.apply_symm_apply _)
    rw [reciprocityKernelMap_apply cf T a w hw]
    change splittingCoinvProj cf T (e.symm ((tateSplittingIncl cf old).hom a)) = _
    rw [← he₃ a w hw, e.symm_apply_apply]
  · intro z; induction z using Submodule.Quotient.induction_on with | H v =>
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective _ (e.symm v)
    have hvw : v = e (Representation.Coinvariants.mk ρNV w) := by
      rw [show Representation.Coinvariants.mk ρNV w = e.symm v from hw, e.apply_symm_apply]
    change (augCoinvToAug T).hom (splittingCoinvProj cf T (e.symm v)) =
      (tateSplittingProj cf old).hom v
    rw [← show Representation.Coinvariants.mk ρNV w = e.symm v from hw,
      splittingCoinvProj_mk, augCoinvToAug_mk, hvw]
    exact TauCeti.AugmentationIdeal.augmentationι_injective ℤ old.Gal <|
      (augIdealMapOfHom_ι T.galHom _).trans (he₄ w).symm

/-- For every finite refinement `T`, the set of canonical reciprocity isomorphisms is finite. -/
theorem finite_canonicalReciprocityIso (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    Finite (CanonicalReciprocityIso cf T) := by
  classical
  let e₀ := (nonempty_canonicalReciprocityIso cf T).some
  have hsurj := (exact_normQuotient_reciprocityTate_aug cf T).2.2
  have hex := (exact_normQuotient_reciprocityTate_aug cf T).2.1
  choose xGen hxGen using fun γ : old.Gal => hsurj (univCocycleOne old.Gal γ)
  have hdiff (e : CanonicalReciprocityIso cf T) (γ : old.Gal) :
      ∃ q : (kernelLayer T).NormQuotient F,
        normQuotientToReciprocityTate cf T q = e₀.toAddEquiv.symm (e.toAddEquiv (xGen γ)) - xGen γ :=
    (hex _).1 <| by
      rw [map_sub, ← e₀.comp_toAug, e₀.toAddEquiv.apply_symm_apply, e.comp_toAug, sub_self]
  have : Finite (Group.Abelianization (kernelLayer T).Gal) :=
    Finite.of_surjective _ QuotientGroup.mk_surjective
  have : Finite ((kernelLayer T).NormQuotient F) :=
    Finite.of_equiv _ (cf.artinEquiv (kernelLayer T)).toEquiv.symm
  refine Finite.of_injective
    (fun e : CanonicalReciprocityIso cf T => fun γ : old.Gal => (hdiff e γ).choose) ?_
  intro e₁ e₂ h
  have hgen (γ : old.Gal) : e₁.toAddEquiv (xGen γ) = e₂.toAddEquiv (xGen γ) := by
    have hq := congrArg (normQuotientToReciprocityTate cf T) (congrFun h γ)
    rw [(hdiff e₁ γ).choose_spec, (hdiff e₂ γ).choose_spec] at hq
    exact e₀.toAddEquiv.symm.injective (sub_left_inj.1 hq)
  ext z
  let y : ReciprocityTateModule cf T :=
    ((Rep.augmentationι ℤ old.Gal).hom (reciprocityTateToAug cf T z)).coeff.sum fun γ r => r • xGen γ
  have hzy : reciprocityTateToAug cf T (z - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    conv_lhs => rw [augIdeal_eq_sum_univCocycleOne (reciprocityTateToAug cf T z)]
    simp only [y, Finsupp.sum, map_sum, map_zsmul, hxGen]
  obtain ⟨q, hq⟩ := (hex (z - y)).1 hzy
  have hz : z = normQuotientToReciprocityTate cf T q + y := eq_add_of_sub_eq hq.symm
  rw [hz, map_add, map_add, e₁.comp_normQuotient, e₂.comp_normQuotient]
  congr 1; simp only [y, Finsupp.sum, map_sum, map_zsmul, hgen]

/-- Tower transition `CanonicalReciprocityIso cf (T₁.trans T₂) → CanonicalReciprocityIso cf T₁`
commuting with `reciprocityTransitionMap` and `augCoinvTransitionMap`. -/
noncomputable def CanonicalReciprocityIso.transition {cf : ClassFormation F}
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new)
    (e₂ : CanonicalReciprocityIso cf (T₁.trans T₂)) : CanonicalReciprocityIso cf T₁ := by
  let hker_map : ∀ n ∈ (T₁.trans T₂).galHom.ker, T₂.galHom n ∈ T₁.galHom.ker := fun n hn => by
    rw [MonoidHom.mem_ker] at hn ⊢; rw [T₁.galHom_trans T₂] at hn; exact hn
  let m := coinvMapOfHom T₂.galHom (T₁.trans T₂).galHom.ker T₁.galHom.ker hker_map
  let raw : (tateSplittingModule cf old).V →+ AugIdealCoinvariants T₁ :=
    m.comp (e₂.toAddEquiv.toAddMonoidHom.comp (reciprocityTateMk cf (T₁.trans T₂)))
  have hker : (normSubmoduleInSplitting cf T₁).toAddSubgroup ≤ raw.ker := by
    rintro _ ⟨a, ha, rfl⟩
    change m (e₂.toAddEquiv (normQuotientToReciprocityTate cf (T₁.trans T₂) (Submodule.Quotient.mk a))) = 0
    rw [e₂.comp_normQuotient, reciprocityKernelMap_transition cf T₁ T₂ a]
    rw [show (Submodule.Quotient.mk a : (kernelLayer T₁).NormQuotient F) = 0 from
      (Submodule.Quotient.mk_eq_zero _).2 ha, map_zero]
  let f : ReciprocityTateModule cf T₁ →+ AugIdealCoinvariants T₁ :=
    QuotientAddGroup.lift (normSubmoduleInSplitting cf T₁).toAddSubgroup raw hker
  have hf_norm (q : (kernelLayer T₁).NormQuotient F) :
      f (normQuotientToReciprocityTate cf T₁ q) = reciprocityKernelMap cf T₁ q := by
    induction q using Submodule.Quotient.induction_on with | H a =>
    change m (e₂.toAddEquiv (normQuotientToReciprocityTate cf (T₁.trans T₂) (Submodule.Quotient.mk a))) = _
    rw [e₂.comp_normQuotient, reciprocityKernelMap_transition cf T₁ T₂ a]
  have hf_aug (x : ReciprocityTateModule cf T₁) :
      (augCoinvToAug T₁).hom (f x) = reciprocityTateToAug cf T₁ x := by
    induction x using Submodule.Quotient.induction_on with | H v =>
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (e₂.toAddEquiv (Submodule.Quotient.mk v))
    have hmk : Representation.Coinvariants.mk
        (Rep.res (T₁.trans T₂).galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ w =
        e₂.toAddEquiv (Submodule.Quotient.mk v) := hw
    change (augCoinvToAug T₁).hom (m (e₂.toAddEquiv (Submodule.Quotient.mk v))) = _
    rw [← hmk, coinvMapOfHom_mk, augCoinvToAug_mk, ← augIdealMapOfHom_comp, ← T₁.galHom_trans T₂]
    have h2 := e₂.comp_toAug (Submodule.Quotient.mk v)
    rw [← hmk, augCoinvToAug_mk] at h2
    exact h2
  let e₀ := (nonempty_canonicalReciprocityIso cf T₁).some
  have hex := (exact_normQuotient_reciprocityTate_aug cf T₁).2.1
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨q, hq⟩ := (hex x).1 (by rw [← hf_aug, hx, map_zero])
      rw [← hq, hf_norm, ← e₀.comp_normQuotient] at hx
      rw [← hq, e₀.toAddEquiv.injective (hx.trans (map_zero _).symm)]
    · let x₀ := e₀.toAddEquiv.symm y
      have h0 : reciprocityTateToAug cf T₁ (e₀.toAddEquiv.symm (y - f x₀)) = 0 := by
        rw [← e₀.comp_toAug, e₀.toAddEquiv.apply_symm_apply, map_sub, hf_aug,
          ← e₀.comp_toAug, e₀.toAddEquiv.apply_symm_apply, sub_self]
      obtain ⟨q, hq⟩ := (hex _).1 h0
      refine ⟨x₀ + normQuotientToReciprocityTate cf T₁ q, ?_⟩
      rw [map_add, hf_norm, ← e₀.comp_normQuotient, hq, e₀.toAddEquiv.apply_symm_apply, add_sub_cancel]
  exact
    { toAddEquiv := AddEquiv.ofBijective f hbij
      equivariant := fun g x => by
        obtain ⟨g', rfl⟩ := T₂.galHom_surjective g
        induction x using Submodule.Quotient.induction_on with | H v =>
        have htr : T₁.galHom (T₂.galHom g') = (T₁.trans T₂).galHom g' := by
          rw [T₁.galHom_trans T₂]; rfl
        change m (e₂.toAddEquiv (Submodule.Quotient.mk ((tateSplittingModule cf old).ρ
          (T₁.galHom (T₂.galHom g')) v))) =
          (augIdealCoinvariantsRep T₁).ρ (T₁.galHom (T₂.galHom g'))
            (m (e₂.toAddEquiv (Submodule.Quotient.mk v)))
        have heq2 := e₂.equivariant g' (Submodule.Quotient.mk v)
        rw [augIdealCoinvariantsAction_galHom] at heq2
        change e₂.toAddEquiv (Submodule.Quotient.mk ((tateSplittingModule cf old).ρ
          ((T₁.trans T₂).galHom g') v)) = _ at heq2
        rw [← htr] at heq2
        rw [heq2, augIdealCoinvariantsAction_galHom]
        obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (e₂.toAddEquiv (Submodule.Quotient.mk v))
        rw [← show Representation.Coinvariants.mk _ w = e₂.toAddEquiv (Submodule.Quotient.mk v) from hw]
        change Representation.Coinvariants.mk _ ((augIdealMapOfHom T₂.galHom).hom
          ((Rep.augmentationIdeal ℤ new.Gal).ρ g' w)) = _
        rw [Rep.hom_comm_apply]; rfl
      comp_normQuotient := hf_norm
      comp_toAug := hf_aug }

theorem CanonicalReciprocityIso.transition_mk {cf : ClassFormation F}
    {old mid new : NormalLayer G}
    (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new)
    (e₂ : CanonicalReciprocityIso cf (T₁.trans T₂)) (v : (tateSplittingModule cf old).V) :
    coinvMapOfHom T₂.galHom (T₁.trans T₂).galHom.ker T₁.galHom.ker
      (fun n hn => by rw [MonoidHom.mem_ker] at hn ⊢; rw [T₁.galHom_trans T₂] at hn; exact hn)
      (e₂.toAddEquiv (Submodule.Quotient.mk v)) =
      (e₂.transition T₁ T₂).toAddEquiv (Submodule.Quotient.mk v) :=
  rfl

theorem CanonicalReciprocityIso.transition_comp {cf : ClassFormation F}
    {L₀ L₁ L₂ L₃ : NormalLayer G}
    (T₁ : LayerRefinement L₀ L₁) (T₂ : LayerRefinement L₁ L₂) (T₃ : LayerRefinement L₂ L₃)
    (e₃ : CanonicalReciprocityIso cf ((T₁.trans T₂).trans T₃)) :
    (e₃.transition (T₁.trans T₂) T₃).transition T₁ T₂ = e₃.transition T₁ (T₂.trans T₃) := by
  ext x; induction x using Submodule.Quotient.induction_on with | H v =>
  rw [← transition_mk, ← transition_mk, ← transition_mk, ← coinvMapOfHom_comp]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (e₃.toAddEquiv (Submodule.Quotient.mk v))
  rw [← show Representation.Coinvariants.mk _ w = e₃.toAddEquiv (Submodule.Quotient.mk v) from hw,
    coinvMapOfHom_mk, coinvMapOfHom_mk, ← T₂.galHom_trans T₃]

/-- The duality equivalence `(reciprocityTateRep cf T ⟶ A) ≃+ Z¹(new.Gal, A)` induced by a
canonical reciprocity isomorphism `e : CanonicalReciprocityIso cf T`. -/
noncomputable def CanonicalReciprocityIso.dualityEquiv {cf : ClassFormation F}
    {old new : NormalLayer G} {T : LayerRefinement old new}
    (e : CanonicalReciprocityIso cf T) (A : Rep ℤ old.Gal) :
    (reciprocityTateRep cf T ⟶ A) ≃+ groupCohomology.cocycles₁ (Rep.res T.galHom A) :=
  let mkCoinv : (Rep.augmentationIdeal ℤ new.Gal).V →+ AugIdealCoinvariants T :=
    (Representation.Coinvariants.ker _).mkQ.toAddMonoidHom
  let mkHom : Rep.augmentationIdeal ℤ new.Gal ⟶ Rep.res T.galHom (reciprocityTateRep cf T) :=
    repHomOfAddMonoidHom _ _ (e.toAddEquiv.symm.toAddMonoidHom.comp mkCoinv) fun g x =>
      e.toAddEquiv.injective <| by
        change e.toAddEquiv (e.toAddEquiv.symm (mkCoinv ((Rep.augmentationIdeal ℤ new.Gal).ρ g x))) =
          e.toAddEquiv ((reciprocityTateRep cf T).ρ (T.galHom g) (e.toAddEquiv.symm (mkCoinv x)))
        rw [e.toAddEquiv.apply_symm_apply, e.equivariant, e.toAddEquiv.apply_symm_apply,
          augIdealCoinvariantsAction_galHom]; rfl
  let toFun : (reciprocityTateRep cf T ⟶ A) →+ groupCohomology.cocycles₁ (Rep.res T.galHom A) :=
    { toFun := fun φ => homAugmentationIdealToCocycles₁ (Rep.res T.galHom A)
        (mkHom ≫ (Rep.resFunctor T.galHom).map φ)
      map_zero' := by ext g; rfl
      map_add' := fun _ _ => by ext g; rfl }
  AddEquiv.ofBijective toFun <| (homAugmentationIdealToCocycles₁_bijective (Rep.res T.galHom A)).comp
    ⟨fun φ₁ φ₂ h => by
      ext y; obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e.toAddEquiv y)
      have hvy : mkHom.hom v = y := by
        change e.toAddEquiv.symm (mkCoinv v) = y
        rw [show mkCoinv v = e.toAddEquiv y from hv, e.toAddEquiv.symm_apply_apply]
      have h1 : φ₁.hom (mkHom.hom v) = φ₂.hom (mkHom.hom v) := ConcreteCategory.congr_hom h v
      rwa [hvy] at h1,
    fun f => by
      let liftCoinv := QuotientAddGroup.lift
        (Representation.Coinvariants.ker
          (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ).toAddSubgroup
        f.hom.toAddMonoidHom fun x hx =>
        coinvariantsKer_augIdeal_le T.galHom.ker f.hom.toAddMonoidHom (fun n hn v => by
          change f.hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n v) = f.hom v
          rw [Rep.hom_comm_apply]; change A.ρ (T.galHom n) (f.hom v) = f.hom v
          rw [MonoidHom.mem_ker.1 hn, map_one]; rfl) hx
      refine ⟨repHomOfAddMonoidHom (reciprocityTateRep cf T) A
        (liftCoinv.comp e.toAddEquiv.toAddMonoidHom) fun γ x => by
          obtain ⟨g₀, rfl⟩ := T.galHom_surjective γ
          obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e.toAddEquiv x)
          change liftCoinv (e.toAddEquiv ((reciprocityTateRep cf T).ρ (T.galHom g₀) x)) =
            A.ρ (T.galHom g₀) (liftCoinv (e.toAddEquiv x))
          rw [e.equivariant, augIdealCoinvariantsAction_galHom, hv.symm]
          exact Rep.hom_comm_apply f g₀ v,
        by ext v; change liftCoinv (e.toAddEquiv (e.toAddEquiv.symm (mkCoinv v))) = f.hom v
           rw [e.toAddEquiv.apply_symm_apply]; rfl⟩⟩

theorem CanonicalReciprocityIso.dualityEquiv_apply {cf : ClassFormation F}
    {old new : NormalLayer G} {T : LayerRefinement old new}
    (e : CanonicalReciprocityIso cf T) (A : Rep ℤ old.Gal)
    (φ : reciprocityTateRep cf T ⟶ A) (g : new.Gal) :
    (e.dualityEquiv A φ).1 g =
      φ.hom (e.toAddEquiv.symm (Representation.Coinvariants.mk _ (univCocycleOne new.Gal g))) :=
  rfl

end Lib.ClassField.ClassFormationDuality
