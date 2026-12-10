module

public import Lib.ClassField.ClassFormationDuality.FiniteDescent
import Mathlib.Tactic.TypeStar

/-!
# Augmentation-ideal coinvariants and the canonical reciprocity kernel map

This file provides functorial augmentation-ideal coinvariant maps and the choice-free canonical
kernel homomorphism used to make finite and profinite class-formation duality tower-compatible:
* `augIdealMapOfHom` and `coinvMapOfHom`: functorial maps on `I_Γ` and `(I_Γ)_S` along group
  homomorphisms;
* `augIdealCoinvariantsRep` and `augCoinvToAug`: the canonical `old.Gal`-action on
  `AugIdealCoinvariants T` and its equivariant projection to `I_{old.Gal}`;
* `reciprocityKernelMap cf T`: the choice-free canonical homomorphism
  `(kernelLayer T).NormQuotient F →+ AugIdealCoinvariants T`, proved compatible with refinement
  towers in `reciprocityKernelMap_transition`.
-/

@[expose] public section

open CategoryTheory Limits Rep TauCeti.ClassFieldTheory

namespace Lib.ClassField.ClassFormationDuality

section AugCoinvFunctoriality

theorem rep_smul_eq {Γ : Type} [Group Γ] (X : Rep ℤ Γ) (r : ℤ) (y : X.V) :
    @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _
      (@DistribMulAction.toDistribSMul ℤ _ _ _ (@Module.toDistribMulAction ℤ _ _ _ X.hV2)).toSMul)
      r y = r • y := by rw [Subsingleton.elim X.hV2 (AddCommGroup.toIntModule _)]

/-- Construct a `Rep ℤ Γ` morphism from an intertwining `AddMonoidHom`. -/
noncomputable def repHomOfAddMonoidHom {Γ : Type} [Group Γ] (X Y : Rep ℤ Γ)
    (f : X.V →+ Y.V) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := f, map_add' := map_add f
          map_smul' := fun r x => by
            simp only [RingHom.id_apply]; rw [rep_smul_eq X r x, map_zsmul, ← rep_smul_eq Y r (f x)] }
      isIntertwining' := fun g => LinearMap.ext (hf g) }

theorem mapDomainLinearMap_single {A B : Type*} [Monoid A] [Monoid B]
    (f : A →* B) (a : A) (c : ℤ) :
    MonoidAlgebra.mapDomainLinearMap ℤ ℤ f (MonoidAlgebra.single a c) =
      MonoidAlgebra.single (f a) c := by ext b; simp [MonoidAlgebra.mapDomainLinearMap]

/-- Functoriality of the augmentation ideal along a group homomorphism `f : Γ₁ →* Γ₂`. -/
noncomputable def augIdealMapOfHom {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂] (f : Γ₁ →* Γ₂) :
    Rep.augmentationIdeal ℤ Γ₁ ⟶ Rep.res f (Rep.augmentationIdeal ℤ Γ₂) :=
  have hmem : ∀ x : (Rep.augmentationIdeal ℤ Γ₁).V, ∃ y : (Rep.augmentationIdeal ℤ Γ₂).V,
      (Rep.augmentationι ℤ Γ₂).hom y =
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ f ((Rep.augmentationι ℤ Γ₁).hom x) := fun x =>
    (TauCeti.AugmentationIdeal.exact_augmentationι_augmentation ℤ Γ₂ _).1 <| by
      have hx := Rep.augmentationι_hom_mem_ker ℤ Γ₁ x
      rw [RingHom.mem_ker, MonoidAlgebra.augmentation_eq_sum_coeff] at hx
      rw [Rep.augmentation_hom_apply, MonoidAlgebra.augmentation_eq_sum_coeff]
      change ((Finsupp.mapDomain f ((Rep.augmentationι ℤ Γ₁).hom x).coeff).sum fun _ c => c) = 0
      rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  let mapAdd : (Rep.augmentationIdeal ℤ Γ₁).V →+ (Rep.augmentationIdeal ℤ Γ₂).V :=
    { toFun := fun x => Classical.choose (hmem x)
      map_zero' := TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ₂ <| by
        rw [Classical.choose_spec (hmem 0), map_zero, map_zero, map_zero]
      map_add' := fun x y => TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ₂ <| by
        rw [Classical.choose_spec (hmem (x + y)), map_add, map_add, map_add,
          Classical.choose_spec (hmem x), Classical.choose_spec (hmem y)] }
  repHomOfAddMonoidHom _ _ mapAdd fun g x =>
    TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ₂ <| by
      change (Rep.augmentationι ℤ Γ₂).hom (Classical.choose (hmem _)) = _
      rw [Classical.choose_spec (hmem _), Rep.hom_comm_apply]
      have hmul : ∀ w : MonoidAlgebra ℤ Γ₁,
          MonoidAlgebra.mapDomainLinearMap ℤ ℤ f ((Rep.leftRegular ℤ Γ₁).ρ g w) =
            (Rep.leftRegular ℤ Γ₂).ρ (f g) (MonoidAlgebra.mapDomainLinearMap ℤ ℤ f w) := fun w => by
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp | add a b ha hb => simp only [map_add, ha, hb]
        | single h c => simp only [Representation.leftRegular_apply_eq_single_mul,
            MonoidAlgebra.single_mul_single, mapDomainLinearMap_single, map_mul]
      change MonoidAlgebra.mapDomainLinearMap ℤ ℤ f ((Rep.leftRegular ℤ Γ₁).ρ g ((Rep.augmentationι ℤ Γ₁).hom x)) = _
      rw [hmul, ← Classical.choose_spec (hmem x)]; exact (Rep.hom_comm_apply (Rep.augmentationι ℤ Γ₂) (f g) _).symm

theorem augIdealMapOfHom_ι {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂] (f : Γ₁ →* Γ₂)
    (x : (Rep.augmentationIdeal ℤ Γ₁).V) :
    (Rep.augmentationι ℤ Γ₂).hom ((augIdealMapOfHom f).hom x) =
      MonoidAlgebra.mapDomainLinearMap ℤ ℤ f ((Rep.augmentationι ℤ Γ₁).hom x) :=
  Classical.choose_spec (p := fun y => (Rep.augmentationι ℤ Γ₂).hom y =
    MonoidAlgebra.mapDomainLinearMap ℤ ℤ f ((Rep.augmentationι ℤ Γ₁).hom x)) _

@[simp]
theorem augIdealMapOfHom_univCocycleOne {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂]
    (f : Γ₁ →* Γ₂) (g : Γ₁) :
    (augIdealMapOfHom f).hom (univCocycleOne Γ₁ g) = univCocycleOne Γ₂ (f g) :=
  TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ₂ <| by
    rw [augIdealMapOfHom_ι, univCocycleOne, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub,
      TauCeti.AugmentationIdeal.ι_singleSub, map_sub, mapDomainLinearMap_single, mapDomainLinearMap_single, map_one]

theorem augIdealMapOfHom_comp {Γ₁ Γ₂ Γ₃ : Type} [Group Γ₁] [Group Γ₂] [Group Γ₃]
    (f : Γ₁ →* Γ₂) (g : Γ₂ →* Γ₃) (x : (Rep.augmentationIdeal ℤ Γ₁).V) :
    (augIdealMapOfHom (g.comp f)).hom x = (augIdealMapOfHom g).hom ((augIdealMapOfHom f).hom x) := by
  apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ₃
  rw [augIdealMapOfHom_ι, augIdealMapOfHom_ι, augIdealMapOfHom_ι]
  apply MonoidAlgebra.ext; apply Finsupp.ext; intro b
  change (Finsupp.mapDomain (g ∘ f) _) b = (Finsupp.mapDomain g (Finsupp.mapDomain f _)) b
  rw [Finsupp.mapDomain_comp]

theorem augIdealMapOfHom_id {Γ : Type} [Group Γ] (x : (Rep.augmentationIdeal ℤ Γ).V) :
    (augIdealMapOfHom (MonoidHom.id Γ)).hom x = x := by
  apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ; rw [augIdealMapOfHom_ι]
  apply MonoidAlgebra.ext; apply Finsupp.ext; intro b; change (Finsupp.mapDomain id _) b = _; simp

theorem coinvariantsKer_augIdeal_le {Γ : Type} [Group Γ] (S : Subgroup Γ)
    {M : Type} [AddCommGroup M] (f : (Rep.augmentationIdeal ℤ Γ).V →+ M)
    (hf : ∀ n ∈ S, ∀ v, f ((Rep.augmentationIdeal ℤ Γ).ρ n v) = f v)
    {x : (Rep.augmentationIdeal ℤ Γ).V}
    (hx : x ∈ (Representation.Coinvariants.ker
      (Rep.res S.subtype (Rep.augmentationIdeal ℤ Γ)).ρ).toAddSubgroup) : f x = 0 := by
  rw [Submodule.mem_toAddSubgroup, Representation.Coinvariants.ker] at hx
  refine Submodule.span_induction ?_ (map_zero f) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun r y _ ha => by rw [rep_smul_eq _ r y, map_zsmul, ha, zsmul_zero]) hx
  rintro _ ⟨⟨⟨n, hn⟩, v⟩, rfl⟩; change f ((Rep.augmentationIdeal ℤ Γ).ρ n v - v) = 0; rw [map_sub, hf n hn v, sub_self]

theorem coinvariantsKer_map_le {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂]
    (k : Γ₁ →* Γ₂) (S₁ : Subgroup Γ₁) (S₂ : Subgroup Γ₂) (hk : ∀ n ∈ S₁, k n ∈ S₂)
    {x : (Rep.augmentationIdeal ℤ Γ₁).V}
    (hx : x ∈ (Representation.Coinvariants.ker
      (Rep.res S₁.subtype (Rep.augmentationIdeal ℤ Γ₁)).ρ).toAddSubgroup) :
    (augIdealMapOfHom k).hom x ∈ (Representation.Coinvariants.ker
      (Rep.res S₂.subtype (Rep.augmentationIdeal ℤ Γ₂)).ρ).toAddSubgroup :=
  (Submodule.Quotient.mk_eq_zero _).1 <| coinvariantsKer_augIdeal_le S₁
    ((Representation.Coinvariants.ker _).mkQ.toAddMonoidHom.comp (augIdealMapOfHom k).hom.toAddMonoidHom)
    (fun n hn v => sub_eq_zero.1 <| by
      change (Representation.Coinvariants.ker _).mkQ
        ((augIdealMapOfHom k).hom ((Rep.augmentationIdeal ℤ _).ρ n v) - (augIdealMapOfHom k).hom v) = 0
      rw [Rep.hom_comm_apply]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Representation.Coinvariants.sub_mem_ker (⟨k n, hk n hn⟩ : S₂) _)) hx

/-- Functoriality of augmentation-ideal coinvariants along `k : Γ₁ →* Γ₂` sending `S₁` into `S₂`. -/
noncomputable def coinvMapOfHom {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂]
    (k : Γ₁ →* Γ₂) (S₁ : Subgroup Γ₁) (S₂ : Subgroup Γ₂) (hk : ∀ n ∈ S₁, k n ∈ S₂) :
    Representation.Coinvariants (Rep.res S₁.subtype (Rep.augmentationIdeal ℤ Γ₁)).ρ →+
      Representation.Coinvariants (Rep.res S₂.subtype (Rep.augmentationIdeal ℤ Γ₂)).ρ :=
  QuotientAddGroup.map _ _ (augIdealMapOfHom k).hom.toAddMonoidHom (fun _ hx => coinvariantsKer_map_le k S₁ S₂ hk hx)

@[simp]
theorem coinvMapOfHom_mk {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂]
    (k : Γ₁ →* Γ₂) (S₁ : Subgroup Γ₁) (S₂ : Subgroup Γ₂) (hk : ∀ n ∈ S₁, k n ∈ S₂)
    (x : (Rep.augmentationIdeal ℤ Γ₁).V) :
    coinvMapOfHom k S₁ S₂ hk (Representation.Coinvariants.mk _ x) =
      Representation.Coinvariants.mk _ ((augIdealMapOfHom k).hom x) := rfl

theorem coinvMapOfHom_comp {Γ₁ Γ₂ Γ₃ : Type} [Group Γ₁] [Group Γ₂] [Group Γ₃]
    (k₁ : Γ₁ →* Γ₂) (k₂ : Γ₂ →* Γ₃) (S₁ : Subgroup Γ₁) (S₂ : Subgroup Γ₂) (S₃ : Subgroup Γ₃)
    (hk₁ : ∀ n ∈ S₁, k₁ n ∈ S₂) (hk₂ : ∀ n ∈ S₂, k₂ n ∈ S₃) (x) :
    coinvMapOfHom (k₂.comp k₁) S₁ S₃ (fun n hn => hk₂ _ (hk₁ n hn)) x =
      coinvMapOfHom k₂ S₂ S₃ hk₂ (coinvMapOfHom k₁ S₁ S₂ hk₁ x) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Representation.Coinvariants.mk _ ((augIdealMapOfHom (k₂.comp k₁)).hom v) =
    Representation.Coinvariants.mk _ ((augIdealMapOfHom k₂).hom ((augIdealMapOfHom k₁).hom v))
  rw [augIdealMapOfHom_comp]

theorem augIdeal_eq_sum_univCocycleOne {Γ : Type} [Group Γ] (x : (Rep.augmentationIdeal ℤ Γ).V) :
    x = ((Rep.augmentationι ℤ Γ).hom x).coeff.sum fun g (r : ℤ) => r • univCocycleOne Γ g := by
  apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ; rw [Finsupp.sum, map_sum]
  have h (g : Γ) (r : ℤ) : (Rep.augmentationι ℤ Γ).hom (r • univCocycleOne Γ g) =
      MonoidAlgebra.single g r - MonoidAlgebra.single 1 r := by
    have hsm := (Rep.augmentationι ℤ Γ).hom.toAddMonoidHom.map_zsmul r (univCocycleOne Γ g)
    change (Rep.augmentationι ℤ Γ).hom (r • univCocycleOne Γ g) = r • (Rep.augmentationι ℤ Γ).hom (univCocycleOne Γ g) at hsm
    have h1 (a : Γ) : r • MonoidAlgebra.single a (1 : ℤ) = MonoidAlgebra.single a r := by
      ext k; change (r • Finsupp.single a (1 : ℤ)) k = (Finsupp.single a r) k; simp
    rw [hsm, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, zsmul_sub, h1 g, h1 1]
  have hc : ∑ g ∈ ((Rep.augmentationι ℤ Γ).hom x).coeff.support,
      MonoidAlgebra.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) = 0 := by
    have hs (g : Γ) : MonoidAlgebra.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) =
        ((Rep.augmentationι ℤ Γ).hom x).coeff g • MonoidAlgebra.single (1 : Γ) 1 := by
      ext k; change (Finsupp.single (1 : Γ) _ : Γ →₀ ℤ) k = (_ • Finsupp.single (1 : Γ) (1 : ℤ) : Γ →₀ ℤ) k; simp
    simp_rw [hs, ← Finset.sum_smul]
    have hsum := TauCeti.AugmentationIdeal.sum_coeff_augmentationι ℤ Γ x; rw [Finsupp.sum] at hsum; rw [hsum, zero_smul]
  simp_rw [h, Finset.sum_sub_distrib]; rw [hc, sub_zero]
  exact (MonoidAlgebra.sum_coeff_single ((Rep.augmentationι ℤ Γ).hom x)).symm

end AugCoinvFunctoriality

section KernelMap

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- The canonical `old.Gal`-action on `AugIdealCoinvariants T`. -/
noncomputable def augIdealCoinvariantsAction {old new : NormalLayer G}
    (T : LayerRefinement old new) : Representation ℤ old.Gal (AugIdealCoinvariants T) where
  toFun γ :=
    (Submodule.mapQ _ _ ((Rep.augmentationIdeal ℤ new.Gal).ρ (Function.surjInv T.galHom_surjective γ))
      (fun _ hx => Submodule.mem_comap.2 (rho_mem_coinvariantsKer_augIdeal T _ hx))).toAddMonoidHom.toIntLinearMap
  map_one' := by
    ext x; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Representation.Coinvariants.mk _ _ = Representation.Coinvariants.mk _ v
    rw [← sub_eq_zero, ← map_sub, Representation.Coinvariants.mk_eq_zero]
    exact Representation.Coinvariants.sub_mem_ker (⟨Function.surjInv T.galHom_surjective 1,
      by rw [MonoidHom.mem_ker, Function.surjInv_eq T.galHom_surjective]⟩ : T.galHom.ker) v
  map_mul' γ₁ γ₂ := by
    ext x; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Representation.Coinvariants.mk _ _ = Representation.Coinvariants.mk _ _
    let s := Function.surjInv T.galHom_surjective
    have hs (γ : old.Gal) : T.galHom (s γ) = γ := Function.surjInv_eq T.galHom_surjective γ
    let n : T.galHom.ker := ⟨s (γ₁ * γ₂) * (s γ₁ * s γ₂)⁻¹, by simp [hs]⟩
    have heq : (Rep.augmentationIdeal ℤ new.Gal).ρ (s (γ₁ * γ₂)) v = (Rep.augmentationIdeal ℤ new.Gal).ρ n.1
        ((Rep.augmentationIdeal ℤ new.Gal).ρ (s γ₁) ((Rep.augmentationIdeal ℤ new.Gal).ρ (s γ₂) v)) := by
      simp only [← mul_apply_eq_comp, ← map_mul, n]; congr 2; group
    rw [heq, ← sub_eq_zero, ← map_sub, Representation.Coinvariants.mk_eq_zero]
    exact Representation.Coinvariants.sub_mem_ker n _

/-- `AugIdealCoinvariants T` as a `Rep ℤ old.Gal`. -/
noncomputable abbrev augIdealCoinvariantsRep {old new : NormalLayer G}
    (T : LayerRefinement old new) : Rep ℤ old.Gal := Rep.of (augIdealCoinvariantsAction T)

theorem augIdealCoinvariantsAction_galHom {old new : NormalLayer G}
    (T : LayerRefinement old new) (g : new.Gal) (x : AugIdealCoinvariants T) :
    (augIdealCoinvariantsRep T).ρ (T.galHom g) x =
      Submodule.mapQ _ _ ((Rep.augmentationIdeal ℤ new.Gal).ρ g)
        (fun _ hx => Submodule.mem_comap.2 (rho_mem_coinvariantsKer_augIdeal T g hx)) x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Representation.Coinvariants.mk _ _ = Representation.Coinvariants.mk _ _
  let s := Function.surjInv T.galHom_surjective (T.galHom g)
  let n : T.galHom.ker := ⟨s * g⁻¹, by simp [s, Function.surjInv_eq T.galHom_surjective]⟩
  have heq : (Rep.augmentationIdeal ℤ new.Gal).ρ s v =
      (Rep.augmentationIdeal ℤ new.Gal).ρ n.1 ((Rep.augmentationIdeal ℤ new.Gal).ρ g v) := by
    simp only [← mul_apply_eq_comp, ← map_mul, n]; congr 2; group
  rw [heq, ← sub_eq_zero, ← map_sub, Representation.Coinvariants.mk_eq_zero]
  exact Representation.Coinvariants.sub_mem_ker n _

/-- Canonical `old.Gal`-equivariant projection `(I_{new.Gal})_N → I_{old.Gal}`. -/
noncomputable def augCoinvToAug {old new : NormalLayer G} (T : LayerRefinement old new) :
    augIdealCoinvariantsRep T ⟶ Rep.augmentationIdeal ℤ old.Gal :=
  let liftMap : AugIdealCoinvariants T →+ (Rep.augmentationIdeal ℤ old.Gal).V :=
    QuotientAddGroup.lift (Representation.Coinvariants.ker
        (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ).toAddSubgroup
      (augIdealMapOfHom T.galHom).hom.toAddMonoidHom fun x hx =>
      coinvariantsKer_augIdeal_le T.galHom.ker (augIdealMapOfHom T.galHom).hom.toAddMonoidHom
        (fun n hn v => by
          change (augIdealMapOfHom T.galHom).hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n v) = _
          rw [Rep.hom_comm_apply]; change (Rep.augmentationIdeal ℤ old.Gal).ρ (T.galHom n) _ = _
          rw [MonoidHom.mem_ker.1 hn, map_one]; rfl) hx
  repHomOfAddMonoidHom (augIdealCoinvariantsRep T) (Rep.augmentationIdeal ℤ old.Gal) liftMap fun γ x => by
    obtain ⟨g, rfl⟩ := T.galHom_surjective γ; rw [augIdealCoinvariantsAction_galHom]
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x; exact Rep.hom_comm_apply (augIdealMapOfHom T.galHom) g v

@[simp]
theorem augCoinvToAug_mk {old new : NormalLayer G} (T : LayerRefinement old new)
    (x : (Rep.augmentationIdeal ℤ new.Gal).V) :
    (augCoinvToAug T).hom (Representation.Coinvariants.mk _ x) = (augIdealMapOfHom T.galHom).hom x := rfl

/-- Canonical projection `(V_{new})_N → (I_{new.Gal})_N` induced by `tateSplittingProj cf new`. -/
noncomputable def splittingCoinvProj (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    SplittingCoinvariants cf T →+ AugIdealCoinvariants T :=
  let ρNV := (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ
  let ρNI := (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ
  QuotientAddGroup.lift (Representation.Coinvariants.ker ρNV).toAddSubgroup
    ((Representation.Coinvariants.mk ρNI).toAddMonoidHom.comp (tateSplittingProj cf new).hom.toAddMonoidHom) <| by
    intro x hx; refine Submodule.span_induction (p := fun y _ =>
      Representation.Coinvariants.mk ρNI ((tateSplittingProj cf new).hom y) = 0) ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add, map_add, ha, hb, add_zero]) (fun r a _ ha => by
        rw [rep_smul_eq (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)) r a, map_zsmul, map_zsmul, ha, zsmul_zero]) hx
    rintro _ ⟨⟨n, v⟩, rfl⟩
    change Representation.Coinvariants.mk ρNI ((tateSplittingProj cf new).hom ((tateSplittingModule cf new).ρ n.1 v - v)) = 0
    rw [map_sub, Rep.hom_comm_apply]; exact (Representation.Coinvariants.mk_eq_zero ρNI).2 (Representation.Coinvariants.sub_mem_ker n _)

@[simp]
theorem splittingCoinvProj_mk (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (v : (tateSplittingModule cf new).V) :
    splittingCoinvProj cf T (Representation.Coinvariants.mk _ v) =
      Representation.Coinvariants.mk _ ((tateSplittingProj cf new).hom v) := rfl

theorem incl_repHom_mem_invariants (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (a : F.level old.top) :
    (tateSplittingIncl cf new).hom ((T.repHom F).hom a) ∈
      (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.invariants := fun n => by
  change (tateSplittingModule cf new).ρ n.1 ((tateSplittingIncl cf new).hom ((T.repHom F).hom a)) = _
  rw [← Rep.hom_comm_apply, ← Rep.hom_comm_apply]
  change (tateSplittingIncl cf new).hom ((T.repHom F).hom ((old.rep F).ρ (T.galHom n.1) a)) = _
  rw [n.2, map_one, one_apply_eq_self]

/-- The choice-free canonical kernel homomorphism `(kernelLayer T).NormQuotient F →+ AugIdealCoinvariants T`. -/
noncomputable def reciprocityKernelMap (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    (kernelLayer T).NormQuotient F →+ AugIdealCoinvariants T :=
  let eNorm := AddEquiv.ofBijective _ (splittingNormCoinvariantsToInvariants_bijective cf T)
  let raw : F.level old.top →+ AugIdealCoinvariants T :=
    { toFun := fun a => splittingCoinvProj cf T (eNorm.symm
        ⟨(tateSplittingIncl cf new).hom ((T.repHom F).hom a), incl_repHom_mem_invariants cf T a⟩)
      map_zero' := by
        have h0 : (⟨(tateSplittingIncl cf new).hom ((T.repHom F).hom (0 : F.level old.top)),
            incl_repHom_mem_invariants cf T 0⟩ : (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.invariants) = 0 :=
          Subtype.ext (by simp)
        rw [h0, map_zero, map_zero]
      map_add' := fun a b => by
        have hadd : (⟨(tateSplittingIncl cf new).hom ((T.repHom F).hom (a + b)), incl_repHom_mem_invariants cf T (a + b)⟩ :
            (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.invariants) =
            ⟨(tateSplittingIncl cf new).hom ((T.repHom F).hom a), incl_repHom_mem_invariants cf T a⟩ +
            ⟨(tateSplittingIncl cf new).hom ((T.repHom F).hom b), incl_repHom_mem_invariants cf T b⟩ := Subtype.ext (by simp)
        rw [hadd, map_add, map_add] }
  QuotientAddGroup.lift ((kernelLayer T).normSubgroup F).toAddSubgroup raw <| by
    intro a ha; obtain ⟨b, rfl⟩ := (NormalLayer.mem_normSubgroup (kernelLayer T) F).1 ha
    let b' : F.level new.top := ⟨b.1, b.2⟩; obtain ⟨e, he₁, _, he₃, _⟩ := exists_coinflation_splittingEquiv_strong cf T
    let w := eNorm.symm ⟨(tateSplittingIncl cf new).hom ((T.repHom F).hom ((kernelLayer T).norm F b)),
      incl_repHom_mem_invariants cf T _⟩
    have hw : w = Representation.Coinvariants.mk _ ((tateSplittingIncl cf new).hom b') :=
      e.injective <| (he₃ ((kernelLayer T).norm F b) w (congrArg Subtype.val (eNorm.apply_symm_apply _))).trans
        ((show (tateSplittingIncl cf old).hom ((kernelLayer T).norm F b) =
          (tateSplittingIncl cf old).hom ((kernelLayer T).norm F b') from rfl).trans (he₁ b').symm)
    change splittingCoinvProj cf T w = 0; rw [hw, splittingCoinvProj_mk, ← ConcreteCategory.comp_apply, tateSplittingIncl_comp_proj]; simp

theorem reciprocityKernelMap_apply (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (a : F.level old.top)
    (w : SplittingCoinvariants cf T)
    (hw : (splittingNormCoinvariantsToInvariants cf T w).1 = (tateSplittingIncl cf new).hom ((T.repHom F).hom a)) :
    reciprocityKernelMap cf T (Submodule.Quotient.mk a) = splittingCoinvProj cf T w := by
  let eNorm := AddEquiv.ofBijective _ (splittingNormCoinvariantsToInvariants_bijective cf T)
  exact congrArg (splittingCoinvProj cf T) (eNorm.injective ((eNorm.apply_symm_apply _).trans (Subtype.ext hw.symm)))

/-- Compatibility of `reciprocityKernelMap` along a refinement tower `old → mid → new`. -/
theorem reciprocityKernelMap_transition (cf : ClassFormation F)
    {old mid new : NormalLayer G} (T₁ : LayerRefinement old mid) (T₂ : LayerRefinement mid new) (a : F.level old.top) :
    coinvMapOfHom T₂.galHom (T₁.trans T₂).galHom.ker T₁.galHom.ker
      (fun n hn => by rw [MonoidHom.mem_ker] at hn ⊢; rw [T₁.galHom_trans T₂] at hn; exact hn)
      (reciprocityKernelMap cf (T₁.trans T₂) (Submodule.Quotient.mk a)) =
        reciprocityKernelMap cf T₁ (Submodule.Quotient.mk a) := by
  classical
  let N₁ := T₁.galHom.ker; let N₂ := (T₁.trans T₂).galHom.ker; let K := T₂.galHom.ker
  let : Fintype N₁ := Fintype.ofFinite _; let : Fintype N₂ := Fintype.ofFinite _; let : Fintype K := Fintype.ofFinite _
  obtain ⟨e₂, _, he₂_act, he₂_old, he₂_proj⟩ := exists_coinflation_splittingEquiv_strong cf T₂
  let eNorm₂ := AddEquiv.ofBijective _ (splittingNormCoinvariantsToInvariants_bijective cf (T₁.trans T₂))
  let w₂ := eNorm₂.symm ⟨(tateSplittingIncl cf new).hom (((T₁.trans T₂).repHom F).hom a),
    incl_repHom_mem_invariants cf (T₁.trans T₂) a⟩
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ w₂
  have hnorm_val {L₁ L₂ : NormalLayer G} (T : LayerRefinement L₁ L₂) [Fintype T.galHom.ker]
      (v : (tateSplittingModule cf L₂).V) :
      (splittingNormCoinvariantsToInvariants cf T (Representation.Coinvariants.mk _ v)).1 =
        ∑ n : T.galHom.ker, (tateSplittingModule cf L₂).ρ n.1 v := by
    have hval : (splittingNormCoinvariantsToInvariants cf T (Representation.Coinvariants.mk _ v)).1 =
        (Rep.res T.galHom.ker.subtype (tateSplittingModule cf L₂)).ρ.norm v := by
      simp only [splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]
      erw [QuotientAddGroup.lift_mk']; dsimp; convert rfl
    rw [hval, Representation.norm, LinearMap.sum_apply]; rfl
  have hx_norm : ∑ n : N₂, (tateSplittingModule cf new).ρ n.1 x =
      (tateSplittingIncl cf new).hom (((T₁.trans T₂).repHom F).hom a) := by
    have h1 : (eNorm₂ w₂).1 = (tateSplittingIncl cf new).hom (((T₁.trans T₂).repHom F).hom a) :=
      congrArg Subtype.val (eNorm₂.apply_symm_apply _)
    rw [← show Representation.Coinvariants.mk _ x = w₂ from hx] at h1; exact (hnorm_val (T₁.trans T₂) x).symm.trans h1
  let y : (tateSplittingModule cf mid).V := e₂ (Representation.Coinvariants.mk _ x)
  let sec : N₁ → N₂ := fun n₁ => ⟨Function.surjInv T₂.galHom_surjective n₁.1, by
    rw [MonoidHom.mem_ker, T₁.galHom_trans T₂, MonoidHom.comp_apply, Function.surjInv_eq T₂.galHom_surjective]; exact n₁.2⟩
  have hsec (n₁ : N₁) : T₂.galHom (sec n₁).1 = n₁.1 := Function.surjInv_eq T₂.galHom_surjective n₁.1
  have hmemN₁ (n₂ : N₂) : T₂.galHom n₂.1 ∈ N₁ := by
    rw [MonoidHom.mem_ker]; simpa [T₁.galHom_trans T₂] using MonoidHom.mem_ker.1 n₂.2
  let eKN : K × N₁ ≃ N₂ :=
    { toFun := fun p => ⟨p.1.1 * (sec p.2).1, by
        rw [MonoidHom.mem_ker, T₁.galHom_trans T₂, MonoidHom.comp_apply, map_mul, MonoidHom.mem_ker.1 p.1.2, one_mul, hsec]
        exact p.2.2⟩
      invFun := fun n₂ => (⟨n₂.1 * (sec ⟨T₂.galHom n₂.1, hmemN₁ n₂⟩).1⁻¹,
          by rw [MonoidHom.mem_ker, map_mul, map_inv, hsec, mul_inv_cancel]⟩, ⟨T₂.galHom n₂.1, hmemN₁ n₂⟩)
      left_inv := fun ⟨k, n₁⟩ => Prod.ext (Subtype.ext (by
          dsimp; have h2 : ∀ hp, (⟨T₂.galHom (k.1 * (sec n₁).1), hp⟩ : N₁) = n₁ := fun _ =>
            Subtype.ext (by dsimp; rw [map_mul, MonoidHom.mem_ker.1 k.2, one_mul, hsec])
          rw [h2]; group))
        (Subtype.ext (by dsimp; rw [map_mul, MonoidHom.mem_ker.1 k.2, one_mul, hsec]))
      right_inv := fun n₂ => Subtype.ext (by dsimp; group) }
  have hy_norm : (splittingNormCoinvariantsToInvariants cf T₁ (Representation.Coinvariants.mk _ y)).1 =
      (tateSplittingIncl cf mid).hom ((T₁.repHom F).hom a) := by
    rw [hnorm_val T₁ y]
    have hstep (n₁ : N₁) : (tateSplittingModule cf mid).ρ n₁.1 y =
        e₂ (Representation.Coinvariants.mk _ ((tateSplittingModule cf new).ρ (sec n₁).1 x)) := by
      rw [← hsec n₁]; exact (he₂_act (sec n₁).1 x).symm
    simp_rw [hstep]; rw [← map_sum e₂, ← map_sum (Representation.Coinvariants.mk _)]
    refine he₂_old ((T₁.repHom F).hom a) _ ?_; rw [hnorm_val T₂ _]
    calc ∑ k : K, (tateSplittingModule cf new).ρ k.1 (∑ n₁ : N₁, (tateSplittingModule cf new).ρ (sec n₁).1 x)
        = ∑ p : K × N₁, (tateSplittingModule cf new).ρ (eKN p).1 x := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_sum]; refine Finset.sum_congr rfl fun n₁ _ => ?_
          exact (congrArg (· x) ((tateSplittingModule cf new).ρ.map_mul k.1 (sec n₁).1)).symm
      _ = ∑ n₂ : N₂, (tateSplittingModule cf new).ρ n₂.1 x := Fintype.sum_equiv eKN _ _ fun _ => rfl
      _ = (tateSplittingIncl cf new).hom ((T₂.repHom F).hom ((T₁.repHom F).hom a)) := by
          rw [hx_norm]; congr 1; ext
          rw [(T₁.trans T₂).repHom_hom_apply_coe, T₂.repHom_hom_apply_coe, T₁.repHom_hom_apply_coe]
  rw [reciprocityKernelMap_apply cf T₁ a (Representation.Coinvariants.mk _ y) hy_norm,
    reciprocityKernelMap_apply cf (T₁.trans T₂) a (Representation.Coinvariants.mk _ x)
      ((hnorm_val (T₁.trans T₂) x).trans hx_norm),
    splittingCoinvProj_mk, splittingCoinvProj_mk, coinvMapOfHom_mk]
  congr 1; exact TauCeti.AugmentationIdeal.augmentationι_injective ℤ mid.Gal <|
    (augIdealMapOfHom_ι T₂.galHom _).trans (he₂_proj x).symm

end KernelMap

end Lib.ClassField.ClassFormationDuality
