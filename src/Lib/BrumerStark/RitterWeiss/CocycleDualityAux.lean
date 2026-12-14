module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
public import Lib.ClassField.ClassFormationDuality.BarResolution
import Lib.BrumerStark.RitterWeiss.CoinflationAux
import Mathlib.Tactic.TypeStar

/-!
# Auxiliary Lemmas for `CocycleDuality`

Layer-extension compatibility (`rwCocycle_layerClass_ext`), Galois-group map compatibility
(`rwCocycle_galHom_eq`), augmentation-ideal helpers, and `Rep` hom constructors.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

section LayerClassExt

variable (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H]
  [IsScalarTower F K H] [IsGalois F K] [IsGalois F H]

/-- Compatibility of `T.repHom (globalFormation F)` with `ideleClassExtension K H` under
`globalLayerClassEquiv`, accounting for the conjugation `γ₀` matching the two embeddings of `K`. -/
theorem rwCocycle_layerClass_ext (γ₀ : K ≃ₐ[F] K)
    (hγ₀ : (IsSepClosed.lift : K →ₐ[F] SeparableClosure F).comp (γ₀ : K →ₐ[F] K) =
      (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F K H))
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F K))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)))
    (a : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F K)).rep (globalFormation F)).V) :
    globalLayerClassEquiv F H ((T.repHom (globalFormation F)).hom a) =
      Additive.ofMul (ideleClassExtension K H
        ((ideleClassRep F K).ρ γ₀⁻¹ (globalLayerClassEquiv F K a)).toMul) := by
  let ιH : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιK : K →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let _ := fieldRangeNumberField ιH
  let _ := fieldRangeNumberField ιK
  have hK := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ιK
  have hH := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ιH
  have hγ (k : K) : ιK (γ₀ k) = ιH (algebraMap K H k) := DFunLike.congr_fun hγ₀ k
  have hinv (k : K) : γ₀ (γ₀⁻¹ k) = k := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hle : ιK.fieldRange ≤ ιH.fieldRange := by
    rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K H (γ₀⁻¹ k), (hγ _).symm.trans (congrArg ιK (hinv k))⟩
  let : Algebra ιK.fieldRange ιH.fieldRange := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ιK.fieldRange ιH.fieldRange (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨c', hc'⟩ := (ideleClassLevelEquiv hK).surjective a
  subst hc'
  have hlev : (T.repHom (globalFormation F)).hom (ideleClassLevelEquiv hK c') =
      ideleClassLevelEquiv hH (Additive.ofMul
        (ideleClassExtension ιK.fieldRange ιH.fieldRange c'.toMul)) :=
    Subtype.ext ((T.repHom_hom_apply_coe _ _).trans
      (coe_ideleClassLevelEquiv_ideleClassExtension hK hH c'.toMul).symm)
  have hcompat (x : ιK.fieldRange) :
      (ιH.equivFieldRange.symm : ιH.fieldRange ≃+* H)
          (algebraMap ιK.fieldRange ιH.fieldRange x) =
        algebraMap K H (((ιK.equivFieldRange.symm : ιK.fieldRange ≃+* K).trans
          (γ₀⁻¹).toRingEquiv) x) := by
    obtain ⟨k, rfl⟩ := ιK.equivFieldRange.surjective x
    change ιH.equivFieldRange.symm (algebraMap _ _ (ιK.equivFieldRange k)) =
      algebraMap K H (γ₀⁻¹ (ιK.equivFieldRange.symm (ιK.equivFieldRange k)))
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    change ιK k = ιH (algebraMap K H (γ₀⁻¹ k))
    rw [← hγ, hinv]
  rw [hlev]
  change Additive.ofMul (ideleClassEquiv (ιH.equivFieldRange.symm : ιH.fieldRange ≃+* H)
      ((ideleClassLevelEquiv hH).symm (ideleClassLevelEquiv hH _)).toMul) =
    Additive.ofMul (ideleClassExtension K H ((ideleClassRep F K).ρ γ₀⁻¹
      (Additive.ofMul (ideleClassEquiv (ιK.equivFieldRange.symm : ιK.fieldRange ≃+* K)
        ((ideleClassLevelEquiv hK).symm (ideleClassLevelEquiv hK c')).toMul))).toMul)
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  erw [tateCoinf_ideleClassRep_ρ_apply]
  exact congrArg Additive.ofMul ((tateCoinf_ideleClassEquiv_ideleClassExtension _ _ hcompat c'.toMul).trans
    (congrArg (ideleClassExtension K H) (DFunLike.congr_fun (ideleClassEquiv_trans
      (ιK.equivFieldRange.symm : ιK.fieldRange ≃+* K) (γ₀⁻¹).toRingEquiv) c'.toMul).symm))

end LayerClassExt

theorem rwCocycle_mapDomain_comp {A B C : Type} (f : A → B) (g : B → C) (z : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f z) = MonoidAlgebra.mapDomain (g ∘ f) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, ha, hb,
      MonoidAlgebra.mapDomain_add]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

theorem rwCocycle_mapDomainLinearMap_eq {A B : Type} (f : A → B) (z : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomainLinearMap ℤ ℤ f z = MonoidAlgebra.mapDomain f z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, MonoidAlgebra.mapDomain_add, ha, hb]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

theorem rwCocycle_mapDomain_id {A : Type} (z : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomain id z = z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, ha, hb]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

theorem rwCocycle_addHom_smul_inst {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (m : Module ℤ M) (n : Module ℤ N) (f : M →+ N) (r : ℤ) (x : M) :
    f (@HSMul.hSMul ℤ M M (@instHSMul _ _ m.toDistribMulAction.toDistribSMul.toSMul) r x) =
      @HSMul.hSMul ℤ N N (@instHSMul _ _ n.toDistribMulAction.toDistribSMul.toSMul) r (f x) := by
  cases Subsingleton.elim m (AddCommGroup.toIntModule M)
  cases Subsingleton.elim n (AddCommGroup.toIntModule N)
  exact f.map_zsmul r x

/-- A `G`-equivariant additive map between integral representations, as a morphism of `Rep`. -/
def rwMkRepHomOfAddHom {G : Type} [Monoid G] (A B : Rep ℤ G) (f : A.V →+ B.V)
    (hf : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) : A ⟶ B :=
  Rep.ofHom ⟨⟨⟨f, f.map_add⟩, fun r a ↦ rwCocycle_addHom_smul_inst A.hV2 B.hV2 f r a⟩,
    fun g ↦ LinearMap.ext (hf g)⟩

theorem rwMkRepHomOfAddHom_apply {G : Type} [Monoid G] (A B : Rep ℤ G) (f : A.V →+ B.V)
    (hf : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) (x : A.V) :
    (rwMkRepHomOfAddHom A B f hf).hom x = f x :=
  rfl

/-- Additive homomorphism `ofMul (∏ t, g) = ∑ t, ofMul (g)`. -/
theorem rwCocycle_ofMul_prod {ι M : Type*} [CommMonoid M] (t : Finset ι) (g : ι → M) :
    Additive.ofMul (∏ i ∈ t, g i) = ∑ i ∈ t, Additive.ofMul (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- Expand an element of `I_Γ` as a `ℤ`-linear combination of `univCocycleOne Γ g`. -/
theorem rwCocycle_augIdeal_eq_sum_univCocycleOne {Γ : Type} [Group Γ]
    (x : (Rep.augmentationIdeal ℤ Γ).V) :
    x = ((Rep.augmentationι ℤ Γ).hom x).coeff.sum fun g r => r • univCocycleOne Γ g := by
  apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ; rw [Finsupp.sum, map_sum]
  have h (g : Γ) (r : ℤ) :
      (Rep.augmentationι ℤ Γ).hom (r • univCocycleOne Γ g) =
        MonoidAlgebra.single g r - MonoidAlgebra.single 1 r := by
    have hsm := (Rep.augmentationι ℤ Γ).hom.toAddMonoidHom.map_zsmul r (univCocycleOne Γ g)
    change (Rep.augmentationι ℤ Γ).hom (r • univCocycleOne Γ g) =
      r • (Rep.augmentationι ℤ Γ).hom (univCocycleOne Γ g) at hsm
    have h1 (a : Γ) : r • MonoidAlgebra.single a (1 : ℤ) = MonoidAlgebra.single a r := by
      ext k; change (r • Finsupp.single a (1 : ℤ)) k = (Finsupp.single a r) k; simp
    rw [hsm, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, zsmul_sub, h1 g, h1 1]
  have hc : ∑ g ∈ ((Rep.augmentationι ℤ Γ).hom x).coeff.support,
      MonoidAlgebra.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) = 0 := by
    have hs (g : Γ) : MonoidAlgebra.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) =
        ((Rep.augmentationι ℤ Γ).hom x).coeff g • MonoidAlgebra.single (1 : Γ) 1 := by
      ext k
      change (Finsupp.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) : Γ →₀ ℤ) k =
        (((Rep.augmentationι ℤ Γ).hom x).coeff g • Finsupp.single (1 : Γ) (1 : ℤ) : Γ →₀ ℤ) k
      simp
    simp_rw [hs, ← Finset.sum_smul]
    have hsum := TauCeti.AugmentationIdeal.sum_coeff_augmentationι ℤ Γ x
    rw [Finsupp.sum] at hsum; rw [hsum, zero_smul]
  simp_rw [h, Finset.sum_sub_distrib]; rw [hc, sub_zero]
  exact (MonoidAlgebra.sum_coeff_single ((Rep.augmentationι ℤ Γ).hom x)).symm

/-- Additive maps out of `I_Γ` agreeing on the universal cocycle `g ↦ [g] - [1]` are equal. -/
theorem rwCocycle_augIdeal_addHom_ext {Γ M : Type} [Group Γ] [AddCommGroup M]
    (A B : (Rep.augmentationIdeal ℤ Γ).V →+ M)
    (h : ∀ g, A (univCocycleOne Γ g) = B (univCocycleOne Γ g)) :
    A = B := by
  ext u
  rw [rwCocycle_augIdeal_eq_sum_univCocycleOne u, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_zsmul, map_zsmul, h]

theorem rwCocycle_mapDomain_single_sub_single {G G' : Type} [Group G] [Group G'] (f : G →* G')
    (g : G) :
    MonoidAlgebra.mapDomain f (MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single 1 1) =
      MonoidAlgebra.single (f g) 1 - MonoidAlgebra.single 1 1 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← MonoidAlgebra.single_neg, ← MonoidAlgebra.single_neg,
    MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
    map_one]

/-- View any `ℤ[G]`-module `N` as an integral `G`-representation. -/
def repOfModuleAction (G N : Type) [Group G] [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N] :
    Representation ℤ G N where
  toFun g := DistribSMul.toLinearMap ℤ N (MonoidAlgebra.single g (1 : ℤ))
  map_one' := LinearMap.ext fun n ↦ by simp [← MonoidAlgebra.one_def]
  map_mul' g₁ g₂ := LinearMap.ext fun n ↦ by
    change MonoidAlgebra.single (g₁ * g₂) (1 : ℤ) • n =
      MonoidAlgebra.single g₁ (1 : ℤ) • MonoidAlgebra.single g₂ (1 : ℤ) • n
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

/-- The `ℤ[G]`-linear equivalence between `(Rep.of (repOfModuleAction G N)).ρ.asModule` and `N`. -/
def repOfModuleAsLinear (G N : Type) [Group G] [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N] :
    (Rep.of (repOfModuleAction G N)).ρ.asModule ≃ₗ[MonoidAlgebra ℤ G] N where
  toFun x := (Rep.of (repOfModuleAction G N)).ρ.asModuleEquiv x
  invFun n := (Rep.of (repOfModuleAction G N)).ρ.asModuleEquiv.symm n
  left_inv := (Rep.of (repOfModuleAction G N)).ρ.asModuleEquiv.symm_apply_apply
  right_inv := (Rep.of (repOfModuleAction G N)).ρ.asModuleEquiv.apply_symm_apply
  map_add' _ _ := map_add _ _ _
  map_smul' r x := by
    simp only [RingHom.id_apply, Representation.asModuleEquiv_map_smul]
    generalize (Rep.of (repOfModuleAction G N)).ρ.asModuleEquiv x = y
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply, zero_smul]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_smul]
    | single g c =>
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
      have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℤ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, smul_assoc]; rfl

end Lib.BrumerStark.RitterWeiss
