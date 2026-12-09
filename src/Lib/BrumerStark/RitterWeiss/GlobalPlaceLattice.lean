module

public import Lib.BrumerStark.Core.Defs
public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.RepresentationTheory.Pi.Basic
import Lib.Adelic.Adeles.Basic

/-!
# Place-Fiber Decomposition of the Permutation Lattice `Y_{H,S}`

Helper module for `Lib.BrumerStark.RitterWeiss.GlobalDiagram` decomposing the permutation
representation `Y_{H,S} = ℤ[PlacesAbove F H Finset.univ S]` into a finite product of fiber
permutation representations over `InfinitePlace F ⊕ S'`, together with the kernel identification
for `TauCeti.permutationAugmentation`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

abbrev InfPlaceOver (v : InfinitePlace F) : Type :=
  { w : InfinitePlace H // w.comap (algebraMap F H) = v }

instance instMulActionInfPlaceOver (v : InfinitePlace F) :
    MulAction (GalG F H) (InfPlaceOver F H v) where
  smul g w := ⟨g • w.1, by
    have h1 : (g • w.1).comap (algebraMap F H) = w.1.comap (algebraMap F H) := by
      ext x; change (g • w.1) (algebraMap F H x) = w.1 (algebraMap F H x)
      rw [InfinitePlace.smul_apply, AlgEquiv.commutes]
    exact h1.trans w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul g₁ g₂ w := Subtype.ext (mul_smul g₁ g₂ w.1)

instance instIsPretransitiveInfPlaceOver (v : InfinitePlace F) :
    MulAction.IsPretransitive (GalG F H) (InfPlaceOver F H v) where
  exists_smul_eq w₁ w₂ := by
    have hq : InfinitePlace.orbitRelEquiv (k := F) (K := H) ⟦w₁.1⟧ =
        InfinitePlace.orbitRelEquiv (k := F) (K := H) ⟦w₂.1⟧ := by
      rw [InfinitePlace.orbitRelEquiv_apply_mk'', InfinitePlace.orbitRelEquiv_apply_mk'',
        w₁.2, w₂.2]
    obtain ⟨g, hg⟩ := Quotient.exact (InfinitePlace.orbitRelEquiv (k := F) (K := H) |>.injective hq)
    exact ⟨g⁻¹, Subtype.ext (inv_smul_eq_iff.mpr hg.symm)⟩

abbrev FinPlaceOverS (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) : Type :=
  { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal ∧ v ∈ S }

instance instMulActionFinPlaceOverS (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) : MulAction (GalG F H) (FinPlaceOverS F H S v) where
  smul g w :=
    let w' := (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v).symm
      (g • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v ⟨w.1, w.2.1⟩)
    ⟨w'.1, ⟨w'.2, w.2.2⟩⟩
  one_smul w := by
    apply Subtype.ext
    change ((HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v).symm
      ((1 : GalG F H) • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v ⟨w.1, w.2.1⟩)).1 = w.1
    rw [one_smul, Equiv.symm_apply_apply]
  mul_smul g₁ g₂ w := by
    apply Subtype.ext
    change ((HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v).symm
        ((g₁ * g₂) • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v ⟨w.1, w.2.1⟩)).1 =
      ((HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v).symm
        (g₁ • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v
          ((HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v).symm
            (g₂ • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v ⟨w.1, w.2.1⟩)))).1
    rw [Equiv.apply_symm_apply, mul_smul]

instance instIsPretransitiveFinPlaceOverS (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) :
    MulAction.IsPretransitive (GalG F H) (FinPlaceOverS F H S v) where
  exists_smul_eq w₁ w₂ := by
    have := w₁.2.1; have := w₂.2.1
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₁.1.asIdeal w₂.1.asIdeal (GalG F H)
    refine ⟨g, Subtype.ext <| HeightOneSpectrum.ext ?_⟩
    change ((HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v).symm
      (g • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v ⟨w₁.1, w₁.2.1⟩)).1.asIdeal = w₂.1.asIdeal
    rw [HeightOneSpectrum.liesOverEquivPrimesOver_symm_apply,
      TauCeti.coe_smul_primesOver_ringOfIntegers, HeightOneSpectrum.liesOverEquivPrimesOver_apply, hg]

abbrev PlaceFiber (S : Finset (HeightOneSpectrum (𝓞 F)))
    (S' : Finset (HeightOneSpectrum (𝓞 F))) : InfinitePlace F ⊕ S' → Type
  | .inl v => InfPlaceOver F H v
  | .inr v => FinPlaceOverS F H S v.1

instance instMulActionPlaceFiber (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (i : InfinitePlace F ⊕ S') :
    MulAction (GalG F H) (PlaceFiber F H S S' i) :=
  match i with
  | .inl v => instMulActionInfPlaceOver F H v
  | .inr v => instMulActionFinPlaceOverS F H S v.1

def placesAbovePiIso (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hSS' : S ⊆ S') :
    Rep.pi (fun i : InfinitePlace F ⊕ S' ↦
      Rep.ofMulAction ℤ (GalG F H) (PlaceFiber F H S S' i)) ≅
      Rep.of (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ S)) := by
  classical
  let X := PlaceFiber F H S S'
  let ePrimes := sigmaPrimesOverEquivPrimesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))
  let eSigma : (Σ i : InfinitePlace F ⊕ S', X i) ≃ PlacesAbove F H Finset.univ S :=
    { toFun := fun ⟨i, x⟩ ↦ match i, x with
        | .inl _, w => .inl ⟨w.1, Finset.mem_univ _⟩
        | .inr v, w => .inr (ePrimes ⟨⟨v.1, w.2.2⟩,
            HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1 ⟨w.1, w.2.1⟩⟩)
      invFun := fun y ↦ match y with
        | .inl w => ⟨.inl (w.1.comap (algebraMap F H)), ⟨w.1, rfl⟩⟩
        | .inr w =>
            let p := ePrimes.symm w
            let w' := (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) p.1.1).symm p.2
            ⟨.inr ⟨p.1.1, hSS' p.1.2⟩, ⟨w'.1, w'.2, p.1.2⟩⟩
      left_inv := fun ⟨i, x⟩ ↦ match i, x with
        | .inl v, w => by
          rcases w with ⟨w, hw⟩; subst hw; rfl
        | .inr v, w => by
          dsimp only
          rw [ePrimes.symm_apply_apply]
          dsimp only
          rw [Equiv.symm_apply_apply]
      right_inv := fun y ↦ match y with
        | .inl w => rfl
        | .inr w => by simp [ePrimes] }
  have heSigma (g : GalG F H) (z : Σ i : InfinitePlace F ⊕ S', X i) :
      eSigma (g • z) = g • eSigma z := by
    rcases z with ⟨i, x⟩
    rcases i with v | v
    · rfl
    · change Sum.inr (ePrimes ⟨⟨v.1, _⟩,
          HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1 ⟨(g • x).1, (g • x).2.1⟩⟩) =
        g • Sum.inr (ePrimes ⟨⟨v.1, x.2.2⟩,
          HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1 ⟨x.1, x.2.1⟩⟩)
      apply Sum.inr.inj_iff.mpr
      have h1 : HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1
            ⟨(g • x).1, (g • x).2.1⟩ =
          g • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1 ⟨x.1, x.2.1⟩ := by
        change HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1
          ((HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1).symm
            (g • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1 ⟨x.1, x.2.1⟩)) = _
        exact Equiv.apply_symm_apply _ _
      have hsig : (⟨⟨v.1, (g • x).2.2⟩,
            HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1 ⟨(g • x).1, (g • x).2.1⟩⟩ :
            Σ p : S, p.1.asIdeal.primesOver (𝓞 H)) =
          g • ⟨⟨v.1, x.2.2⟩,
            HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v.1 ⟨x.1, x.2.1⟩⟩ :=
        Sigma.ext rfl (heq_of_eq h1)
      have h2 := congrArg ePrimes hsig
      exact h2.trans (TauCeti.sigmaPrimesOverEquivPrimesAbove_smul F H (S : Set _) g _)
  let injSigma (i : InfinitePlace F ⊕ S') :
      Function.Injective (Sigma.mk i : X i → Σ j : InfinitePlace F ⊕ S', X j) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  let cEquiv : MonoidAlgebra ℤ (Σ i : InfinitePlace F ⊕ S', X i) ≃ₗ[ℤ]
      ((Σ i : InfinitePlace F ⊕ S', X i) →₀ ℤ) := MonoidAlgebra.coeffLinearEquiv ℤ
  let cEquivF (i : InfinitePlace F ⊕ S') :
      MonoidAlgebra ℤ (X i) ≃ₗ[ℤ] (X i →₀ ℤ) := MonoidAlgebra.coeffLinearEquiv ℤ
  let eAlg : (∀ i, (Rep.ofMulAction ℤ (GalG F H) (X i)).V) ≃ₗ[ℤ]
      MonoidAlgebra ℤ (Σ i : InfinitePlace F ⊕ S', X i) :=
    { toFun := fun f ↦ ∑ i, MonoidAlgebra.mapDomain (Sigma.mk i) (f i)
      invFun := fun y i ↦ (cEquivF i).symm
        (Finsupp.comapDomain (Sigma.mk i) (cEquiv y) (injSigma i).injOn)
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, MonoidAlgebra.mapDomain_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [Pi.smul_apply, MonoidAlgebra.mapDomain_smul, Finset.smul_sum, RingHom.id_apply]
      left_inv := fun f ↦ by
        ext i x
        change (Finsupp.comapDomain (Sigma.mk i)
          (cEquiv (∑ j, MonoidAlgebra.mapDomain (Sigma.mk j) (f j))) (injSigma i).injOn) x =
            (cEquivF i (f i)) x
        rw [Finsupp.comapDomain_apply, map_sum]
        have hsum (s : Finset (InfinitePlace F ⊕ S')) (z : Σ j : InfinitePlace F ⊕ S', X j) :
            (∑ j ∈ s, cEquiv (MonoidAlgebra.mapDomain (Sigma.mk j) (f j))) z =
              ∑ j ∈ s, (cEquiv (MonoidAlgebra.mapDomain (Sigma.mk j) (f j))) z := by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
        rw [hsum, Finset.sum_eq_single i]
        · change (Finsupp.mapDomain (Sigma.mk i) (cEquivF i (f i))) ⟨i, x⟩ = (cEquivF i (f i)) x
          induction cEquivF i (f i) using Finsupp.induction with
          | zero => simp
          | single_add a b g _ _ ih =>
            simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
              Finsupp.single_apply, (injSigma i).eq_iff] at ih ⊢
            rw [ih]
        · intro j _ hji
          exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨y, hy⟩ ↦ hji (Sigma.mk.inj hy).1)
        · intro hi; exact absurd (Finset.mem_univ i) hi
      right_inv := fun y ↦ by
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp [cEquiv, cEquivF]
        | add a b ha hb =>
          dsimp only at ha hb ⊢
          rw [map_add]
          have hadd (i : InfinitePlace F ⊕ S') :
              Finsupp.comapDomain (Sigma.mk i) (cEquiv a + cEquiv b) (injSigma i).injOn =
                Finsupp.comapDomain (Sigma.mk i) (cEquiv a) (injSigma i).injOn +
                  Finsupp.comapDomain (Sigma.mk i) (cEquiv b) (injSigma i).injOn := by
            ext w; rfl
          simp_rw [hadd, map_add, MonoidAlgebra.mapDomain_add, Finset.sum_add_distrib]
          rw [ha, hb]
        | single z r =>
          rcases z with ⟨i, x⟩
          dsimp only
          rw [Finset.sum_eq_single i]
          · change MonoidAlgebra.mapDomain (Sigma.mk i) ((cEquivF i).symm
              (Finsupp.comapDomain (Sigma.mk i) (Finsupp.single ⟨i, x⟩ r) (injSigma i).injOn)) =
                MonoidAlgebra.single ⟨i, x⟩ r
            rw [Finsupp.comapDomain_single]
            exact MonoidAlgebra.mapDomain_single
          · intro j _ hji
            have h0 : Finsupp.comapDomain (Sigma.mk j)
                (cEquiv (MonoidAlgebra.single (⟨i, x⟩ : Σ i : InfinitePlace F ⊕ S', X i) r))
                (injSigma j).injOn = 0 := by
              ext w
              change (cEquiv (MonoidAlgebra.single (⟨i, x⟩ : Σ i : InfinitePlace F ⊕ S', X i) r)) ⟨j, w⟩ = 0
              change Finsupp.single (⟨i, x⟩ : Σ i : InfinitePlace F ⊕ S', X i) r ⟨j, w⟩ = 0
              simp only [Finsupp.single_apply]
              split_ifs with h
              · exact absurd (Sigma.mk.inj h).1 hji.symm
              · rfl
            simp only [h0, map_zero, MonoidAlgebra.mapDomain_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi }
  let e1 : Rep.pi (fun i : InfinitePlace F ⊕ S' ↦
      Rep.ofMulAction ℤ (GalG F H) (PlaceFiber F H S S' i)) ≅
      Rep.ofMulAction ℤ (GalG F H) (Σ i : InfinitePlace F ⊕ S', X i) :=
    Rep.mkIso (Representation.Equiv.mk eAlg fun g ↦ LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, eAlg, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        Representation.pi_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      generalize f i = u
      induction u using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, map_add, ha, hb]
      | single x r => simp [Representation.ofMulAction_single, MonoidAlgebra.mapDomain_single])
  exact e1 ≪≫ ofMulActionIsoCongr ℤ eSigma heSigma

def kernelPermutationAugmentationIso (S : Finset (HeightOneSpectrum (𝓞 F))) :
    kernel (TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)) ≅
      Rep.of (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
        (PlacesAbove F H Finset.univ S)).toRepresentation := by
  let X := PlacesAbove F H Finset.univ S
  let f := TauCeti.permutationAugmentation ℤ (GalG F H) X
  let incl : Rep.of (TauCeti.augmentationSubrepresentation ℤ (GalG F H) X).toRepresentation ⟶
      Rep.ofMulAction ℤ (GalG F H) X :=
    Rep.ofHom (TauCeti.augmentationSubrepresentation ℤ (GalG F H) X).subtype
  have h0 : incl ≫ f = 0 := Rep.hom_ext <| DFunLike.ext _ _ fun v ↦ by
    change f.hom (incl.hom v) = 0
    have hv : incl.hom v = v.1 := congrFun (Subrepresentation.coe_subtype _) v
    rw [hv]
    exact (TauCeti.permutationAugmentation_apply ℤ (GalG F H) X v.1).trans
      ((TauCeti.mem_augmentationSubrepresentation_iff (k := ℤ) (G := GalG F H)).mp v.property)
  let inv : Rep.of (TauCeti.augmentationSubrepresentation ℤ (GalG F H) X).toRepresentation ⟶
      kernel f := kernel.lift f incl h0
  have hmem (x : (kernel f).V) : (kernel.ι f).hom x ∈
      TauCeti.augmentationSubrepresentation ℤ (GalG F H) X := by
    rw [TauCeti.mem_augmentationSubrepresentation_iff, ← TauCeti.permutationAugmentation_apply ℤ (GalG F H) X]
    exact ConcreteCategory.congr_hom (kernel.condition f) x
  let hom : kernel f ⟶ Rep.of (TauCeti.augmentationSubrepresentation ℤ (GalG F H) X).toRepresentation :=
    Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap (kernel f).ρ
      (TauCeti.augmentationSubrepresentation ℤ (GalG F H) X).toRepresentation
      { toFun := fun x ↦ ⟨(kernel.ι f).hom x, hmem x⟩
        map_add' := fun x y ↦ Subtype.ext ((kernel.ι f).hom.map_add x y)
        map_smul' := fun r x ↦ Subtype.ext ((kernel.ι f).hom.toLinearMap.map_smul r x) }
      fun g x ↦ Subtype.ext (Rep.hom_comm_apply (kernel.ι f) g x))
  exact ⟨hom, inv,
    (cancel_mono (kernel.ι f)).1 (by
      rw [Category.assoc, kernel.lift_ι, Category.id_comp]
      exact Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ congrFun (Subrepresentation.coe_subtype _) (hom.hom x)),
    Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ Subtype.ext <|
      (ConcreteCategory.congr_hom (kernel.lift_ι f incl h0) x).trans
        (congrFun (Subrepresentation.coe_subtype _) x)⟩

end Lib.BrumerStark.RitterWeiss
