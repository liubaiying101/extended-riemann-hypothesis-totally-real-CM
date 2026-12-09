module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import Lib.AlgebraicGeometry.AbelianVariety.ChowLemma
import Lib.AlgebraicGeometry.AbelianVariety.CubeArtinian
import Lib.AlgebraicGeometry.AbelianVariety.Seesaw
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Segre
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.Coherent.Basic

/-! # The Theorem of the Cube
Proves `cube_projective`, `theorem_of_the_cube`, `theorem_of_the_cube_triple_hom`,
`pairing_mul_left`, `pairing_mul_right`, and `parallelogramLaw_of_inv` (Mumford, §6, pp. 55–58). -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AbelianVariety
attribute [local instance] MvPolynomial.gradedAlgebra

private lemma isClosedImmersion_pullback_map {S X₁ Y₁ X₂ Y₂ : Scheme.{0}} {x₁ : X₁ ⟶ S} {y₁ : Y₁ ⟶ S} {x₂ : X₂ ⟶ S} {y₂ : Y₂ ⟶ S}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hf : IsClosedImmersion f) (hg : IsClosedImmersion g) (hfw : f ≫ y₁ = x₁) (hgw : g ≫ y₂ = x₂) :
    IsClosedImmersion (pullback.map x₁ x₂ y₁ y₂ f g (𝟙 S) (by simp [hfw]) (by simp [hgw])) := by
  let P₁ := pullback.map x₁ x₂ y₁ x₂ f (𝟙 X₂) (𝟙 S) (by simp [hfw]) (by simp); let P₂ := pullback.map y₁ x₂ y₁ y₂ (𝟙 Y₁) g (𝟙 S) (by simp) (by simp [hgw])
  have h1 : IsPullback P₁ (pullback.fst x₁ x₂) (pullback.fst y₁ x₂) f := IsPullback.of_right (by rw [hfw, show P₁ ≫ pullback.snd _ _ = pullback.snd _ _ by simp [P₁]]; exact (IsPullback.of_hasPullback _ _).flip) (by simp [P₁]) (IsPullback.of_hasPullback _ _).flip
  have h2 : IsPullback P₂ (pullback.snd y₁ x₂) (pullback.snd y₁ y₂) g := IsPullback.of_right (by rw [hgw, show P₂ ≫ pullback.fst _ _ = pullback.fst _ _ by simp [P₂]]; exact IsPullback.of_hasPullback _ _) (by simp [P₂]) (IsPullback.of_hasPullback _ _)
  have : IsClosedImmersion P₁ := MorphismProperty.of_isPullback h1.flip hf; have : IsClosedImmersion P₂ := MorphismProperty.of_isPullback h2.flip hg
  rw [show pullback.map x₁ x₂ y₁ y₂ f g (𝟙 S) (by simp [hfw]) (by simp [hgw]) = P₁ ≫ P₂ by apply pullback.hom_ext <;> simp [P₁, P₂]]; infer_instance

private lemma isClosedImmersion_prod_graph {S A B A' B' : Scheme.{0}} {a : A ⟶ S} {b : B ⟶ S} {a' : A' ⟶ S} {b' : B' ⟶ S} {πA : A' ⟶ A} {πB : B' ⟶ B}
    (hA : πA ≫ a = a') (hB : πB ≫ b = b') (hgA : IsClosedImmersion (pullback.lift (f := a) (g := a') πA (𝟙 A') (by simp [hA]))) (hgB : IsClosedImmersion (pullback.lift (f := b) (g := b') πB (𝟙 B') (by simp [hB]))) :
    IsClosedImmersion (pullback.lift (f := pullback.snd a b ≫ b) (g := pullback.snd a' b' ≫ b') (pullback.map a' b' a b πA πB (𝟙 S) (by simp [hA]) (by simp [hB])) (𝟙 (pullback a' b')) (by simp [hB])) := by
  let gA := pullback.lift (f := a) (g := a') πA (𝟙 A') (by simp [hA]); let gB := pullback.lift (f := b) (g := b') πB (𝟙 B') (by simp [hB])
  have hgAw : gA ≫ pullback.snd a a' ≫ a' = a' := by simp [gA]
  have hgBw : gB ≫ pullback.snd b b' ≫ b' = b' := by simp [gB]
  have hmap : IsClosedImmersion (pullback.map a' b' (pullback.snd a a' ≫ a') (pullback.snd b b' ≫ b') gA gB (𝟙 S) (by simp [hgAw]) (by simp [hgBw])) := isClosedImmersion_pullback_map gA gB hgA hgB hgAw hgBw
  let eR : pullback (pullback.snd a a' ≫ a') (pullback.snd b b' ≫ b') ≅ pullback (pullback.snd a b ≫ b) (pullback.snd a' b' ≫ b') :=
    { hom := pullback.lift (pullback.lift (pullback.fst _ _ ≫ pullback.fst a a') (pullback.snd _ _ ≫ pullback.fst b b') (by rw [Category.assoc, pullback.condition (f := a), pullback.condition (f := pullback.snd a a' ≫ a'), Category.assoc, pullback.condition (f := b)]))
        (pullback.lift (pullback.fst _ _ ≫ pullback.snd a a') (pullback.snd _ _ ≫ pullback.snd b b') (by rw [Category.assoc, Category.assoc, pullback.condition (f := pullback.snd a a' ≫ a')])) (by rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc, Category.assoc, pullback.condition (f := b), Category.assoc])
      inv := pullback.lift (pullback.lift (pullback.fst _ _ ≫ pullback.fst a b) (pullback.snd _ _ ≫ pullback.fst a' b') (by rw [Category.assoc, pullback.condition (f := a), pullback.condition (f := pullback.snd a b ≫ b), Category.assoc, pullback.condition (f := a')]))
        (pullback.lift (pullback.fst _ _ ≫ pullback.snd a b) (pullback.snd _ _ ≫ pullback.snd a' b') (by rw [Category.assoc, Category.assoc, pullback.condition (f := pullback.snd a b ≫ b)])) (by rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc, Category.assoc, Category.assoc]; exact congrArg (pullback.snd _ _ ≫ ·) (pullback.condition (f := a') (g := b')))
      hom_inv_id := by apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [Category.assoc]
      inv_hom_id := by apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [Category.assoc] }
  have : IsIso eR.hom := ⟨⟨eR.inv, eR.hom_inv_id, eR.inv_hom_id⟩⟩
  rw [show pullback.lift _ (𝟙 _) _ = pullback.map a' b' (pullback.snd a a' ≫ a') (pullback.snd b b' ≫ b') gA gB (𝟙 S) (by simp [hgAw]) (by simp [hgBw]) ≫ eR.hom by apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [gA, gB, eR]]
  exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ eR.hom).mpr hmap

private lemma isClosedImmersion_prod_left_graph {S U U' C : Scheme.{0}} {u : U ⟶ S} {u' : U' ⟶ S} {c : C ⟶ S} {p : U' ⟶ U} (hp : p ≫ u = u')
    (hgp : IsClosedImmersion (pullback.lift (f := u) (g := u') p (𝟙 U') (by simp [hp]))) :
    IsClosedImmersion (pullback.lift (f := pullback.snd u c ≫ c) (g := u') (pullback.map u' c u c p (𝟙 C) (𝟙 S) (by simp [hp]) (by simp)) (pullback.fst u' c) (by simp [pullback.condition])) := by
  let g₀ := pullback.lift (f := u) (g := u') p (𝟙 U') (by simp [hp]); have hg₀ : g₀ ≫ pullback.snd u u' ≫ u' = u' := by simp [g₀]
  have hmap : IsClosedImmersion (pullback.map u' c (pullback.snd u u' ≫ u') c g₀ (𝟙 C) (𝟙 S) (by simp [hg₀]) (by simp)) := isClosedImmersion_pullback_map g₀ (𝟙 C) hgp inferInstance hg₀ (by simp)
  let eQ : pullback (pullback.snd u u' ≫ u') c ≅ pullback (pullback.snd u c ≫ c) u' :=
    { hom := pullback.lift (f := pullback.snd u c ≫ c) (g := u') (pullback.lift (f := u) (g := c) (pullback.fst (pullback.snd u u' ≫ u') c ≫ pullback.fst u u') (pullback.snd (pullback.snd u u' ≫ u') c) (by rw [Category.assoc, pullback.condition (f := u)]; exact pullback.condition)) (pullback.fst _ _ ≫ pullback.snd u u') (by rw [pullback.lift_snd_assoc]; exact pullback.condition.symm)
      inv := pullback.lift (f := pullback.snd u u' ≫ u') (g := c) (pullback.lift (f := u) (g := u') (pullback.fst (pullback.snd u c ≫ c) u' ≫ pullback.fst u c) (pullback.snd (pullback.snd u c ≫ c) u') (by rw [Category.assoc, pullback.condition (f := u)]; exact pullback.condition)) (pullback.fst _ _ ≫ pullback.snd u c) (by rw [pullback.lift_snd_assoc]; exact (pullback.condition (f := pullback.snd u c ≫ c) (g := u')).symm)
      hom_inv_id := by apply pullback.hom_ext <;> (try apply pullback.hom_ext) <;> simp [Category.assoc]
      inv_hom_id := by apply pullback.hom_ext <;> (try apply pullback.hom_ext) <;> simp [Category.assoc] }
  have : IsIso eQ.hom := ⟨⟨eQ.inv, eQ.hom_inv_id, eQ.inv_hom_id⟩⟩
  rw [show pullback.lift _ (pullback.fst u' c) _ = pullback.map u' c (pullback.snd u u' ≫ u') c g₀ (𝟙 C) (𝟙 S) (by simp [hg₀]) (by simp) ≫ eQ.hom by apply pullback.hom_ext <;> (try apply pullback.hom_ext) <;> simp [g₀, eQ]]
  exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ eQ.hom).mpr hmap

private lemma exists_closedImmersion_mvPolynomial (K : Type) [Field K] (Z : Scheme.{0}) [Z.Over (Spec (.of K))] [Z.IsProjectiveOver K] :
    ∃ (σ : Type) (_ : Finite σ) (f : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)), IsClosedImmersion f ∧ f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K) = Z ↘ Spec (.of K) := by
  obtain ⟨M, _, _, _, e, he, he_over⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion (R := K) (X := Z); obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' K M
  let q := p.comp (Finsupp.linearEquivFunOnFinite K K (Fin n)).toLinearMap; let b : Module.Basis (Fin n) K (Fin n →₀ K) := Finsupp.basisSingleOne; let eMv := (SymmetricAlgebra.equivMvPolynomial b).symm
  let ψ₁ : MvPolynomial.homogeneousSubmodule (Fin n) K →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin n →₀ K) :=
    { toRingHom := eMv.toRingHom, map_mem := fun {d x} hx ↦ by change eMv x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin n →₀ K) d; rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin n →₀ K) b d (eMv x)]; dsimp only [eMv]; rw [AlgEquiv.apply_symm_apply]; exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp hx }
  let ψ := (SymmetricAlgebra.gradedMap K q).comp ψ₁
  have hψ : Function.Surjective ψ := fun y ↦ by obtain ⟨x₁, hx₁⟩ := SymmetricAlgebra.map_surjective K q (hp.comp (Finsupp.linearEquivFunOnFinite K K (Fin n)).surjective) y; exact ⟨(SymmetricAlgebra.equivMvPolynomial b) x₁, by change (SymmetricAlgebra.gradedMap K q) (eMv _) = y; dsimp only [eMv]; rw [AlgEquiv.symm_apply_apply, SymmetricAlgebra.gradedMap_apply, hx₁]⟩
  let hirr := HomogeneousIdeal.irrelevant_le_map_of_surjective ψ hψ; let j := Proj.map ψ hirr
  have hj_over : j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin n) K) = TauCeti.SymmetricAlgebra.projToSpec K M := by
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; apply CommRingCat.hom_ext; ext r
    change (SymmetricAlgebra.gradedMap K q) (eMv (algebraMap K _ r)) = algebraMap K _ r; dsimp only [eMv]; rw [AlgEquiv.commutes, SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]
  have : IsClosedImmersion j := Proj.isClosedImmersion_map ψ hirr hψ; exact ⟨Fin n, inferInstance, e ≫ j, inferInstance, by rw [Category.assoc, hj_over]; exact he_over.comp_over⟩

private lemma isProjectiveOver_pullback {K : Type} [Field K] {X Y : Scheme.{0}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [X.IsProjectiveOver K] [Y.IsProjectiveOver K] :
    (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).IsProjectiveOver K := by
  let W := pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)); obtain ⟨σ₁, _, f₁, hf₁, hf₁w⟩ := exists_closedImmersion_mvPolynomial K X; obtain ⟨σ₂, _, f₂, hf₂, hf₂w⟩ := exists_closedImmersion_mvPolynomial K Y
  let m := pullback.map (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ₁ K)) (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ₂ K)) f₁ f₂ (𝟙 _) (by simp [hf₁w]) (by simp [hf₂w])
  have hm_closed : IsClosedImmersion m := isClosedImmersion_pullback_map f₁ f₂ hf₁ hf₂ hf₁w hf₂w
  let emb := (m ≫ Proj.segre K) ≫ Proj.polynomialProjectiveEmbedding K (σ₁ × σ₂); have : IsClosedImmersion emb := inferInstance
  have : emb.IsOver (Spec (.of K)) := ⟨by change ((m ≫ Proj.segre K) ≫ Proj.polynomialProjectiveEmbedding K (σ₁ × σ₂)) ≫ TauCeti.SymmetricAlgebra.projToSpec K _ = W ↘ Spec (.of K); rw [Category.assoc, Proj.polynomialProjectiveEmbedding_projToSpec, Category.assoc, Proj.segre_toSpecCoeff, ← Category.assoc, show m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f₁ by simp [m], Category.assoc, hf₁w, pullback.condition]; rfl⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion K emb

private lemma geometricallyIntegral_pullback {K : Type} [Field K] {X Y : Scheme.{0}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [GeometricallyIntegral (X ↘ Spec (.of K))] [GeometricallyIntegral (Y ↘ Spec (.of K))] : GeometricallyIntegral (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ↘ Spec (.of K)) := by
  rw [geometricallyIntegral_iff]; intro L _ x Z fst snd h; have hw : pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ↘ Spec (.of K) = pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ≫ (X ↘ Spec (.of K)) := pullback.condition.symm
  exact IsIntegral.of_isIso ((h.isoIsPullback _ _ (by rw [hw]; exact IsPullback.of_hasPullback _ _)) ≪≫ (pullbackRightPullbackFstIso (X ↘ Spec (.of K)) x (pullback.fst _ _)).symm).symm.hom

private lemma geometricallyIntegral_of_isIntegral_of_isAlgClosed {K : Type} [Field K] [IsAlgClosed K] (X : Scheme.{0}) [X.Over (Spec (.of K))] [IsIntegral X] : GeometricallyIntegral (X ↘ Spec (.of K)) := by
  let x := Classical.arbitrary X; obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  have : IsAffine U.toScheme := hU; have : Nonempty U := ⟨⟨x, hxU⟩⟩; have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hIrr : IrreducibleSpace (PrimeSpectrum ↑Γ(U.toScheme, ⊤)) := (U.toScheme.isoSpec.hom.homeomorph.irreducibleSpace_iff).mp inferInstance
  let φ := Spec.preimage (U.toScheme.isoSpec.inv ≫ U.ι ≫ (X ↘ Spec (.of K))); have hφ_gi : GeometricallyIrreducible (Spec.map φ) := @geometricallyIrreducible_Spec_of_isSepClosed K Γ(U.toScheme, ⊤) _ _ _ hIrr (Spec.map φ)
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible := GeometricallyIrreducible.eq_geometrically ▸ inferInstance
  have : GeometricallyIrreducible (U.ι ≫ (X ↘ Spec (.of K))) := by rw [show U.ι ≫ (X ↘ Spec (.of K)) = U.toScheme.isoSpec.hom ≫ Spec.map φ by dsimp [φ]; rw [Spec.map_preimage, Iso.hom_inv_id_assoc]]; exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible U.toScheme.isoSpec.hom (Spec.map φ)).mpr hφ_gi
  have : IsDominant U.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact U.isOpen.dense ⟨x, hxU⟩⟩; have : GeometricallyIrreducible (X ↘ Spec (.of K)) := GeometricallyIrreducible.of_comp_isDominant U.ι (X ↘ Spec (.of K))
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible (X ↘ Spec (.of K))

private lemma mk_eq_one_of_nonvanishing {X : Scheme.{0}} (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (hs : ⊤ ≤ L.obj.nonvanishingLocus s) : LineBundleClass.mk L = 1 := by
  have := TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (L.obj.sectionsEquivTop.symm s) fun W ↦ (by rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]; exact (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp hs W.unop W.unop.leTop)
  exact LineBundleClass.mk_eq_one_iff.mpr ⟨(asIso (L.obj.unitHomEquiv.symm (L.obj.sectionsEquivTop.symm s))).symm⟩

private lemma residueField_localization_bijective {K A : Type} [Field K] [CommRing A] [Algebra K A] (π : A →+* K) (hπ : π.comp (algebraMap K A) = RingHom.id K) :
    let p := RingHom.ker π; have : p.IsPrime := (RingHom.ker_isMaximal_of_surjective π fun c ↦ ⟨algebraMap K A c, by simpa using RingHom.congr_fun hπ c⟩).isPrime
    Function.Bijective (algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime p))) := by
  intro p _; let R := Localization.AtPrime p; refine ⟨(algebraMap K (IsLocalRing.ResidueField R)).injective, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z; obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  have hs0 : π s.1 ≠ 0 := fun h ↦ s.2 (RingHom.mem_ker.mpr h); refine ⟨π a * (π s.1)⁻¹, ?_⟩
  have hmemA : algebraMap K A (π a * (π s.1)⁻¹) * s.1 - a ∈ p := by rw [RingHom.mem_ker, map_sub, map_mul, ← RingHom.comp_apply, hπ, RingHom.id_apply]; simp [mul_assoc, inv_mul_cancel₀ hs0]
  have hmemR : algebraMap K R (π a * (π s.1)⁻¹) - IsLocalization.mk' R a s ∈ IsLocalRing.maximalIdeal R := by
    have h2 : IsLocalization.mk' R 1 s * algebraMap A R (algebraMap K A (π a * (π s.1)⁻¹) * s.1) = algebraMap K R (π a * (π s.1)⁻¹) := by rw [map_mul, mul_left_comm, IsLocalization.mk'_spec R 1 s, map_one, mul_one, (IsScalarTower.algebraMap_apply K A R _).symm]
    rw [show algebraMap K R (π a * (π s.1)⁻¹) - IsLocalization.mk' R a s = IsLocalization.mk' R 1 s * algebraMap A R (algebraMap K A (π a * (π s.1)⁻¹) * s.1 - a) by rw [map_sub, mul_sub, h2, mul_comm (IsLocalization.mk' R 1 s), ← IsLocalization.mk'_eq_mul_mk'_one]]
    exact Ideal.mul_mem_left _ _ ((IsLocalization.AtPrime.map_eq_maximalIdeal p R) ▸ Ideal.mem_map_of_mem _ hmemA)
  rw [← sub_eq_zero, IsScalarTower.algebraMap_apply K R (IsLocalRing.ResidueField R)]; change IsLocalRing.residue R _ - IsLocalRing.residue R _ = 0; rw [← map_sub]; exact RingHom.mem_ker.mp (by rw [IsLocalRing.ker_residue]; exact hmemR)

private lemma finiteDimensional_quotient_maximalIdeal_pow {K R : Type} [Field K] [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Algebra K R]
    (hR : Function.Bijective (algebraMap K (IsLocalRing.ResidueField R))) (n : ℕ) : FiniteDimensional K (R ⧸ IsLocalRing.maximalIdeal R ^ n) := by
  let m := IsLocalRing.maximalIdeal R; induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Module.Finite.of_finite
  | succ k ih =>
    let q := Ideal.Quotient.mk (m ^ (k + 1)); let M : Submodule K (R ⧸ m ^ (k + 1)) := ((m ^ k).map q).restrictScalars K; obtain ⟨s, hs⟩ := IsNoetherian.noetherian (m ^ k)
    have : Module.Finite K M := by
      have hspan : M = Submodule.span K (q '' (s : Set R)) := le_antisymm (fun z hz ↦ by
        rw [Submodule.restrictScalars_mem, Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at hz; obtain ⟨x, hx, rfl⟩ := hz; obtain ⟨c, _, rfl⟩ := Submodule.mem_span_finset.mp (hs.symm ▸ hx); rw [map_sum]
        refine Submodule.sum_mem _ fun i hi ↦ ?_; obtain ⟨k₀, hk₀⟩ := hR.2 (IsLocalRing.residue R (c i))
        have hdiff : c i - algebraMap K R k₀ ∈ m := by dsimp only [m]; rw [← IsLocalRing.ker_residue (R := R), RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr (hk₀.symm.trans (IsScalarTower.algebraMap_apply K R (IsLocalRing.ResidueField R) k₀))
        have hmul : (c i - algebraMap K R k₀) * i ∈ m ^ (k + 1) := by rw [pow_succ']; exact Ideal.mul_mem_mul hdiff (hs ▸ Ideal.subset_span hi)
        rw [show q (c i • i) = k₀ • q i by rw [← sub_eq_zero, smul_eq_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply K R (R ⧸ m ^ (k + 1)), Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_sub, ← sub_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)) (Submodule.span_le.mpr <| by rintro _ ⟨g, hg, rfl⟩; exact Ideal.mem_map_of_mem q (hs ▸ Ideal.subset_span hg))
      rw [hspan]; exact Module.Finite.span_of_finite K ((s.finite_toSet).image q)
    let f : (R ⧸ m ^ (k + 1)) →ₗ[K] (R ⧸ m ^ k) := { toFun := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k)), map_add' := map_add _, map_smul' := fun _ x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl }
    have hf_ker : LinearMap.ker f = M := by ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, M, Submodule.restrictScalars_mem, Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective]; exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ (show b - (b - a) = a by abel) ▸ Submodule.sub_mem _ hb (Ideal.pow_le_pow_right (Nat.le_succ k) (Ideal.Quotient.eq.mp hba))⟩
    have : Module.Finite K ((R ⧸ m ^ (k + 1)) ⧸ M) := by rw [← hf_ker]; exact Module.Finite.equiv (f.quotKerEquivOfSurjective (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ k)))).symm
    exact Module.Finite.of_submodule_quotient M

private lemma exists_open_trivial_fibers_of_trivial_at_localization {K A : Type} [Field K] [CommRing A] [Algebra K A] (p : Ideal A) [p.IsPrime]
    {W : Scheme.{0}} [W.Over (Spec (.of K))] [IsProper (W ↘ Spec (.of K))] (L_A : InvertibleSheaf (pullback (W ↘ Spec (.of K)) (Spec.algebraMap K A)))
    (hLR : LineBundleClass.pullback (pullback.map (W ↘ Spec (.of K)) (Spec.algebraMap K (Localization.AtPrime p)) (W ↘ Spec (.of K)) (Spec.algebraMap K A) (𝟙 W) (Spec.algebraMap A (Localization.AtPrime p)) (𝟙 _) (by simp) (by simp [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq K A (Localization.AtPrime p)])) (LineBundleClass.mk L_A) = 1) :
    ∃ V : (Spec (.of A)).Opens, (⟨p, ‹_›⟩ : PrimeSpectrum A) ∈ V ∧ ∀ q ∈ V, LineBundleClass.pullback ((pullback.snd (W ↘ Spec (.of K)) (Spec.algebraMap K A)).fiberι q) (LineBundleClass.mk L_A) = 1 := by
  let R := Localization.AtPrime p; let W_A := pullback (W ↘ Spec (.of K)) (Spec.algebraMap K A); let W_R := pullback (W ↘ Spec (.of K)) (Spec.algebraMap K R); let f_A : W_A ⟶ Spec (.of A) := pullback.snd _ _; let f_R : W_R ⟶ Spec (.of R) := pullback.snd _ _
  let g_R : W_R ⟶ W_A := pullback.map _ _ _ _ (𝟙 W) (Spec.algebraMap A R) (𝟙 _) (by simp) (by simp [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq K A R]); let : W_A.Over (Spec (.of A)) := ⟨f_A⟩; let : W_R.Over (Spec (.of R)) := ⟨f_R⟩; let U_R : W_R.Opens := g_R ⁻¹ᵁ ⊤
  have H_R : IsPullback g_R (W_R ↘ Spec (.of R)) (W_A ↘ Spec (.of A)) (Spec.algebraMap A R) := IsPullback.of_right (by rw [show g_R ≫ pullback.fst _ _ = pullback.fst _ _ by simp [g_R], show Spec.algebraMap A R ≫ Spec.algebraMap K A = Spec.algebraMap K R by simp [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq K A R]]; exact IsPullback.of_hasPullback _ _) (by change g_R ≫ f_A = f_R ≫ Spec.algebraMap A R; simp [g_R, f_A, f_R]) (IsPullback.of_hasPullback _ _)
  have : IsProper f_A := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance; have : CompactSpace W_A := QuasiCompact.compactSpace_of_compactSpace f_A; have : QuasiSeparatedSpace W_A := quasiSeparatedSpace_of_quasiSeparated f_A; have : Module.Flat A R := IsLocalization.flat R p.primeCompl
  obtain ⟨eR : ((InvertibleSheaf.pullback g_R).obj L_A).obj ≅ 𝟙_ W_R.Modules⟩ := LineBundleClass.mk_eq_one_iff.mp (by rwa [← LineBundleClass.pullback_mk])
  let oneR : Γ(W_R, ⊤) := 1; let u_R : Γ((Scheme.Modules.pullback g_R).obj L_A.obj, ⊤) := eR.inv.app ⊤ oneR
  have hu_R : ((Scheme.Modules.pullback g_R).obj L_A.obj).nonvanishingLocus u_R = ⊤ := by have hev : eR.hom.app ⊤ u_R = oneR := ConcreteCategory.congr_hom (congrArg (fun φ : 𝟙_ W_R.Modules ⟶ _ ↦ φ.app ⊤) eR.inv_hom_id) oneR; exact (Scheme.Modules.nonvanishingLocus_hom_app eR u_R).symm.trans (by rw [hev]; exact (Scheme.Modules.nonvanishingLocus_unit oneR).trans W_R.basicOpen_one)
  let u_R' : Γ((Scheme.Modules.pullback g_R).obj L_A.obj, U_R) := ((Scheme.Modules.pullback g_R).obj L_A.obj).presheaf.map (eqToHom (Opens.ext Set.preimage_univ)).op u_R
  have hu_R' : ((Scheme.Modules.pullback g_R).obj L_A.obj).nonvanishingLocus u_R' = ⊤ := by rw [Scheme.Modules.nonvanishingLocus_map, hu_R, inf_top_eq]; exact Opens.ext Set.preimage_univ
  let : Algebra A Γ(W_A, ⊤) := ((W_A.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra; let : Algebra R Γ(W_R, U_R) := ((W_R.baseRingToStructurePresheaf R).app (op U_R)).hom.toAlgebra
  let : Module A Γ(L_A.obj, ⊤) := Module.compHom _ ((W_A.baseRingToStructurePresheaf A).app (op ⊤)).hom; let : Module R Γ((Scheme.Modules.pullback g_R).obj L_A.obj, U_R) := Module.compHom _ ((W_R.baseRingToStructurePresheaf R).app (op U_R)).hom; let : Module A Γ((Scheme.Modules.pullback g_R).obj L_A.obj, U_R) := Module.compHom _ (algebraMap A R)
  have : IsScalarTower A Γ(W_A, ⊤) Γ(L_A.obj, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl; have : IsScalarTower R Γ(W_R, U_R) Γ((Scheme.Modules.pullback g_R).obj L_A.obj, U_R) := .of_algebraMap_smul fun _ _ ↦ rfl; have : IsScalarTower A R Γ((Scheme.Modules.pullback g_R).obj L_A.obj, U_R) := .of_algebraMap_smul fun _ _ ↦ rfl
  let hbc : IsBaseChange R (g_R.pullbackSectionsBaseLinear L_A.obj ⊤ H_R.toCommSq) := @Scheme.Hom.isBaseChange_pullbackSections_of_isQuasiSeparated A R _ _ _ W_A W_R ⟨f_A⟩ ⟨f_R⟩ g_R L_A.obj inferInstance H_R inferInstance ⊤ isCompact_univ isQuasiSeparated_univ inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
  have hgen : ∀ z : R ⊗[A] Γ(L_A.obj, ⊤), ∃ (d : p.primeCompl) (s : Γ(L_A.obj, ⊤)), (algebraMap A R d.1) • z = 1 ⊗ₜ[A] s := by
    intro z; induction z using TensorProduct.inductionOn with
    | tmul r s => obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl r; refine ⟨d, a • s, ?_⟩; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, IsLocalization.mk'_spec R a d, ← mul_one (algebraMap A R a), ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add x y hx hy => obtain ⟨d₁, s₁, h1⟩ := hx; obtain ⟨d₂, s₂, h2⟩ := hy; exact ⟨d₁ * d₂, d₂.1 • s₁ + d₁.1 • s₂, by rw [smul_add, Submonoid.coe_mul, map_mul, mul_comm (algebraMap A R d₁.1) (algebraMap A R d₂.1), mul_smul, h1, mul_comm (algebraMap A R d₂.1), mul_smul, h2, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]; simp only [Algebra.smul_def, TensorProduct.smul_tmul', mul_one, Algebra.algebraMap_self, RingHom.id_apply]⟩
  obtain ⟨d, s, hd⟩ := hgen (hbc.equiv.symm u_R')
  have hs : (algebraMap A R d.1) • u_R' = g_R.pullbackSections L_A.obj ⊤ s := by have h1 := congrArg hbc.equiv hd; rw [hbc.equiv.map_smul, hbc.equiv.apply_symm_apply, IsBaseChange.equiv_tmul, one_smul] at h1; exact h1.trans (g_R.pullbackSectionsBaseLinear_apply L_A.obj ⊤ H_R.toCommSq s)
  have hloc_s : ((Scheme.Modules.pullback g_R).obj L_A.obj).nonvanishingLocus (g_R.pullbackSections L_A.obj ⊤ s) = ⊤ := by rw [← hs]; change ((Scheme.Modules.pullback g_R).obj L_A.obj).nonvanishingLocus (((W_R.baseRingToStructurePresheaf R).app (op U_R)).hom (algebraMap A R d.1) • u_R') = ⊤; rw [Scheme.Modules.nonvanishingLocus_smul, hu_R', inf_top_eq]; exact W_R.basicOpen_of_isUnit ((IsLocalization.map_units R d).map _)
  let Z_bad : Set W_A := (L_A.obj.nonvanishingLocus s : Set W_A)ᶜ; have hZ_closed : IsClosed (f_A '' Z_bad) := f_A.isClosedMap Z_bad (L_A.obj.nonvanishingLocus s).isOpen.isClosed_compl
  have hp_nmem : (⟨p, ‹_›⟩ : Spec (.of A)) ∉ f_A '' Z_bad := by
    rintro ⟨w, hw_bad, hw_eq⟩
    have hsp : Spec.algebraMap A R (IsLocalRing.closedPoint R) = (⟨p, ‹_›⟩ : Spec (.of A)) := PrimeSpectrum.ext <| le_antisymm (fun x hx ↦ by_contra fun hxn ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hx (IsLocalization.map_units R (⟨x, hxn⟩ : p.primeCompl)))) fun x hx ↦ Ideal.mem_comap.mpr (show algebraMap A R x ∈ IsLocalRing.maximalIdeal R from (IsLocalization.AtPrime.map_eq_maximalIdeal p R) ▸ Ideal.mem_map_of_mem _ hx)
    obtain ⟨w', hw'g, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f_A) (g := Spec.algebraMap A R) w (IsLocalRing.closedPoint R) (hw_eq.trans hsp.symm)
    have hw'_mem : g_R (H_R.isoPullback.inv w') ∈ L_A.obj.nonvanishingLocus s := show H_R.isoPullback.inv w' ∈ g_R ⁻¹ᵁ L_A.obj.nonvanishingLocus s from by rw [← g_R.nonvanishingLocus_pullbackSections s, hloc_s]; trivial
    exact hw_bad (((congrArg (fun φ : _ ⟶ W_A ↦ φ w') H_R.isoPullback_inv_fst).trans hw'g) ▸ hw'_mem)
  refine ⟨⟨(f_A '' Z_bad)ᶜ, hZ_closed.isOpen_compl⟩, hp_nmem, fun q hq ↦ ?_⟩; rw [LineBundleClass.pullback_mk]; refine mk_eq_one_of_nonvanishing _ ((f_A.fiberι q).pullbackSections L_A.obj ⊤ s) fun x _ ↦ ?_
  change x ∈ ((Scheme.Modules.pullback (f_A.fiberι q)).obj L_A.obj).nonvanishingLocus ((f_A.fiberι q).pullbackSections L_A.obj ⊤ s); rw [Scheme.Hom.nonvanishingLocus_pullbackSections]
  have hq_eq : f_A (f_A.fiberι q x) = q := by rw [← Scheme.Hom.comp_apply, show f_A.fiberι q ≫ f_A = f_A.fiberToSpecResidueField q ≫ (Spec (.of A)).fromSpecResidueField q from pullback.condition, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  by_contra hbad; exact hq ⟨f_A.fiberι q x, hbad, hq_eq⟩

/-- **Projective Theorem of the Cube** (Mumford, *Abelian Varieties*, §6, pp. 55–58). -/
theorem cube_projective {K : Type} [Field K] {X Y Z : Scheme.{0}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K] [GeometricallyIntegral (X ↘ Spec (.of K))]
    [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K] [GeometricallyIntegral (Y ↘ Spec (.of K))] (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 _) (y₀ : Spec (.of K) ⟶ Y) (hy₀ : y₀ ≫ (Y ↘ Spec (.of K)) = 𝟙 _)
    [Z.Over (Spec (.of K))] [IsIntegral Z] [IsLocallyNoetherian Z] [LocallyOfFiniteType (Z ↘ Spec (.of K))] (z₀ : Spec (.of K) ⟶ Z) (hz₀ : z₀ ≫ (Z ↘ Spec (.of K)) = 𝟙 _)
    (L : InvertibleSheaf (pullback (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ↘ Spec (.of K)) (Z ↘ Spec (.of K))))
    (hLx : LineBundleClass.pullback (pullback.map (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (pullback.lift (f := X ↘ Spec (.of K)) (g := Y ↘ Spec (.of K)) ((Y ↘ Spec (.of K)) ≫ x₀) (𝟙 Y) (by simp [hx₀])) (𝟙 Z) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp) (by simp)) (LineBundleClass.mk L) = 1)
    (hLy : LineBundleClass.pullback (pullback.map (X ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (pullback.lift (f := X ↘ Spec (.of K)) (g := Y ↘ Spec (.of K)) (𝟙 X) ((X ↘ Spec (.of K)) ≫ y₀) (by simp [hy₀])) (𝟙 Z) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp [hy₀]) (by simp)) (LineBundleClass.mk L) = 1)
    (hLz : LineBundleClass.pullback (pullback.lift (f := pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ↘ Spec (.of K)) (g := Z ↘ Spec (.of K)) (𝟙 _) ((pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ↘ Spec (.of K)) ≫ z₀) (by simp [hz₀])) (LineBundleClass.mk L) = 1) : LineBundleClass.mk L = 1 := by
  let W := pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)); have : W.IsProjectiveOver K := isProjectiveOver_pullback; have : GeometricallyIntegral (W ↘ Spec (.of K)) := geometricallyIntegral_pullback; have : IsProper (W ↘ Spec (.of K)) := Scheme.IsProjectiveOver.isProper (R := K)
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of K)); have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated (W ↘ Spec (.of K)); have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K)); have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of K)); have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K)); have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of K))
  let w₀ : Spec (.of K) ⟶ W := pullback.lift x₀ y₀ (hx₀.trans hy₀.symm); have hw₀ : w₀ ≫ (W ↘ Spec (.of K)) = 𝟙 _ := by change w₀ ≫ pullback.snd _ _ ≫ (Y ↘ Spec (.of K)) = 𝟙 _; simp [w₀, hy₀]
  have hrigid : LineBundleClass.pullback (pullback.lift ((Z ↘ Spec (.of K)) ≫ w₀) (𝟙 Z) (by rw [Category.assoc, hw₀, Category.comp_id, Category.id_comp])) (LineBundleClass.mk L) = 1 := by
    have hfac : pullback.lift ((Z ↘ Spec (.of K)) ≫ w₀) (𝟙 Z) (by rw [Category.assoc, hw₀, Category.comp_id, Category.id_comp]) = pullback.lift ((Z ↘ Spec (.of K)) ≫ x₀) (𝟙 Z) (by simp [hx₀]) ≫ pullback.map (X ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (W ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (pullback.lift (𝟙 X) ((X ↘ Spec (.of K)) ≫ y₀) (by simp [hy₀])) (𝟙 Z) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp [hy₀]) (by simp) := by
      apply pullback.hom_ext <;> first | (simp only [pullback.lift_fst, Category.assoc]; apply pullback.hom_ext <;> simp [w₀, reassoc_of% hx₀]) | simp
    rw [hfac, ← LineBundleClass.pullback_comp, hLy, LineBundleClass.pullback_one]
  refine seesaw_rigidified (X := W) (Y := Z) w₀ hw₀ L (fun y ↦ ?_) hrigid
  let z : Z := z₀ (IsLocalRing.closedPoint K); obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z); have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι; have : IsAffine U.toScheme := hU
  let A := Γ(U.toScheme, ⊤); have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩; let eU : U.toScheme ≅ Spec (.of A) := U.toScheme.isoSpec
  let : Algebra K A := (Spec.preimage (eU.inv ≫ U.ι ≫ (Z ↘ Spec (.of K)))).hom.toAlgebra; have hspecA : Spec.algebraMap K A = eU.inv ≫ U.ι ≫ (Z ↘ Spec (.of K)) := Spec.map_preimage _
  let zU : Spec (.of K) ⟶ U.toScheme := IsOpenImmersion.lift U.ι z₀ (by rw [Set.range_subset_iff]; intro pt; rw [Subsingleton.elim pt (IsLocalRing.closedPoint K), Scheme.Opens.range_ι]; exact hzU)
  have hzU_ι : zU ≫ U.ι = z₀ := IsOpenImmersion.lift_fac U.ι z₀ _; let πA : A →+* K := (Spec.preimage (zU ≫ eU.hom)).hom; have hπA_map : Spec.map (CommRingCat.ofHom πA) = zU ≫ eU.hom := Spec.map_preimage _
  have hπA : πA.comp (algebraMap K A) = RingHom.id K := congrArg CommRingCat.Hom.hom <| Spec.map_injective <|
    show Spec.map (CommRingCat.ofHom (πA.comp (algebraMap K A))) = Spec.map (CommRingCat.ofHom (RingHom.id K)) from by rw [CommRingCat.ofHom_comp, Spec.map_comp, hπA_map, ← Spec.algebraMap, hspecA, Category.assoc zU, Iso.hom_inv_id_assoc, reassoc_of% hzU_ι, hz₀, CommRingCat.ofHom_id, Spec.map_id]
  let p := RingHom.ker πA; have : p.IsPrime := (RingHom.ker_isMaximal_of_surjective πA fun c ↦ ⟨algebraMap K A c, by simpa using RingHom.congr_fun hπA c⟩).isPrime
  have hp_spec : (⟨p, ‹_›⟩ : Spec (.of A)) = eU.hom ⟨z, hzU⟩ := by
    rw [← show Spec.map (CommRingCat.ofHom πA) (IsLocalRing.closedPoint K) = (⟨p, ‹_›⟩ : Spec (.of A)) by apply PrimeSpectrum.ext; change Ideal.comap πA (IsLocalRing.maximalIdeal K) = p; rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot], hπA_map]; change eU.hom (zU (IsLocalRing.closedPoint K)) = eU.hom ⟨z, hzU⟩; congr 1; apply Subtype.ext; exact congrArg (fun φ : Spec (.of K) ⟶ Z ↦ φ (IsLocalRing.closedPoint K)) hzU_ι
  let fU := pullback.map (W ↘ Spec (.of K)) (Spec.algebraMap K A) (W ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (𝟙 W) (eU.inv ≫ U.ι) (𝟙 _) (by simp) (by simp [hspecA])
  let L_A := (InvertibleSheaf.pullback fU).obj L; let R := Localization.AtPrime p; have hR_res := residueField_localization_bijective πA hπA; let gR := pullback.map (W ↘ Spec (.of K)) (Spec.algebraMap K R) (W ↘ Spec (.of K)) (Spec.algebraMap K A) (𝟙 W) (Spec.algebraMap A R) (𝟙 _) (by simp) (by simp [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq K A R])
  have hLR : LineBundleClass.pullback gR (LineBundleClass.mk L_A) = 1 := by
    rw [LineBundleClass.pullback_mk]; refine trivial_of_trivial_mod_maximalIdeal_pow hR_res _ fun n hn ↦ ?_; let An := R ⧸ IsLocalRing.maximalIdeal R ^ n
    have : Nontrivial An := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ Ideal.pow_le_self (Nat.ne_zero_of_lt hn)))
    have : IsLocalRing An := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective; have : FiniteDimensional K An := finiteDimensional_quotient_maximalIdeal_pow hR_res n; have : IsLocalHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    let rk := IsLocalRing.ResidueField.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n)); have hcomp_rk : algebraMap K (IsLocalRing.ResidueField An) = rk.comp (algebraMap K (IsLocalRing.ResidueField R)) := by ext c; rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K R (IsLocalRing.ResidueField An), IsScalarTower.algebraMap_apply K R (IsLocalRing.ResidueField R)]; exact (IsLocalRing.ResidueField.map_residue _ _).symm
    have hAn_res : Function.Bijective (algebraMap K (IsLocalRing.ResidueField An)) := by rw [hcomp_rk, RingHom.coe_comp]; exact Function.Bijective.comp ⟨rk.injective, fun w ↦ by obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective w; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀; exact ⟨IsLocalRing.residue R a, IsLocalRing.ResidueField.map_residue _ a⟩⟩ hR_res
    let qn := pullback.map (W ↘ Spec (.of K)) (Spec.algebraMap K An) (W ↘ Spec (.of K)) (Spec.algebraMap K R) (𝟙 W) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))) (𝟙 _) (by simp) (by simp [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
    have hAnZ : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n))) ≫ Spec.algebraMap A R ≫ eU.inv ≫ U.ι) ≫ (Z ↘ Spec (.of K)) = Spec.algebraMap K An := by
      have h1 : (Spec.algebraMap A R ≫ eU.inv ≫ U.ι) ≫ (Z ↘ Spec (.of K)) = Spec.algebraMap K R := by rw [Category.assoc, Category.assoc, ← hspecA, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      simp only [Spec.algebraMap] at h1 ⊢; rw [Category.assoc, h1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hpull_eq : LineBundleClass.pullback qn (LineBundleClass.mk ((InvertibleSheaf.pullback gR).obj L_A)) = LineBundleClass.mk ((InvertibleSheaf.pullback (qn ≫ gR ≫ fU)).obj L) := by rw [← LineBundleClass.pullback_mk (f := gR), show LineBundleClass.mk L_A = LineBundleClass.pullback fU (LineBundleClass.mk L) from (LineBundleClass.pullback_mk fU L).symm, LineBundleClass.pullback_comp (g := gR), LineBundleClass.pullback_comp (g := fU), LineBundleClass.pullback_mk, Category.assoc]
    rw [hpull_eq]; refine cube_artinian (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral K) (Y.baseRingToGlobalSections_bijective_of_geometricallyIntegral K) x₀ hx₀ y₀ hy₀ hAn_res ((InvertibleSheaf.pullback (qn ≫ gR ≫ fU)).obj L) ?_ ?_ ?_
    · rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp (g := qn ≫ gR ≫ fU)]
      have hring : (IsLocalRing.residue An).comp ((Ideal.Quotient.mk _).comp (algebraMap A R)) = (algebraMap K (IsLocalRing.ResidueField An)).comp πA := by
        ext a; have hdiff : algebraMap A R a - algebraMap K R (πA a) ∈ IsLocalRing.maximalIdeal R := by
          have : a - algebraMap K A (πA a) ∈ p := by rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hπA, RingHom.id_apply, sub_self]
          rw [IsScalarTower.algebraMap_apply K A R, ← map_sub, ← IsLocalization.AtPrime.map_eq_maximalIdeal p R]; exact Ideal.mem_map_of_mem _ this
        have hres_eq : IsLocalRing.residue R (algebraMap A R a) = algebraMap K (IsLocalRing.ResidueField R) (πA a) := by rw [← sub_eq_zero, IsScalarTower.algebraMap_apply K R (IsLocalRing.ResidueField R)]; change IsLocalRing.residue R _ - IsLocalRing.residue R _ = 0; rw [← map_sub]; exact RingHom.mem_ker.mp (by rw [IsLocalRing.ker_residue]; exact hdiff)
        rw [RingHom.comp_apply, RingHom.comp_apply, (IsLocalRing.ResidueField.map_residue _ (algebraMap A R a)).symm, hres_eq, ← RingHom.comp_apply, ← hcomp_rk]; rfl
      have hspec_eq : Spec.algebraMap An (IsLocalRing.ResidueField An) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ Spec.algebraMap A R ≫ eU.inv ≫ U.ι = Spec.algebraMap K (IsLocalRing.ResidueField An) ≫ z₀ := by
        rw [← hzU_ι]; (conv_rhs => rw [← Iso.hom_inv_id_assoc eU U.ι, ← Category.assoc zU eU.hom, ← hπA_map]); simp only [Spec.algebraMap, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; congr 2; apply CommRingCat.hom_ext; exact hring
      have hfac : pullback.map (W ↘ Spec (.of K)) (Spec.algebraMap K (IsLocalRing.ResidueField An)) (W ↘ Spec (.of K)) (Spec.algebraMap K An) (𝟙 W) (Spec.algebraMap An (IsLocalRing.ResidueField An)) (𝟙 _) (by simp) (by rw [Category.comp_id, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun φ : K →+* _ ↦ Spec.map (CommRingCat.ofHom φ)) (IsScalarTower.algebraMap_eq K An _)) ≫ qn ≫ gR ≫ fU = pullback.fst _ _ ≫ pullback.lift (𝟙 W) ((W ↘ Spec (.of K)) ≫ z₀) (by simp [hz₀]) := by apply pullback.hom_ext <;> simp [qn, gR, fU, hspec_eq, reassoc_of% (pullback.condition (f := W ↘ Spec (.of K)))]
      rw [hfac, ← LineBundleClass.pullback_comp, hLz, LineBundleClass.pullback_one]
    · rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp (g := qn ≫ gR ≫ fU)]; let f_y := pullback.map (X ↘ Spec (.of K)) (Spec.algebraMap K An) (X ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (𝟙 X) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ Spec.algebraMap A R ≫ eU.inv ≫ U.ι) (𝟙 _) (by simp) (by simp [hAnZ])
      have hfac : pullback.map (X ↘ Spec (.of K)) (Spec.algebraMap K An) (W ↘ Spec (.of K)) (Spec.algebraMap K An) (pullback.lift (𝟙 X) ((X ↘ Spec (.of K)) ≫ y₀) (by simp [hy₀])) (𝟙 _) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp [hy₀]) (by simp) ≫ qn ≫ gR ≫ fU = f_y ≫ pullback.map (X ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (W ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (pullback.lift (𝟙 X) ((X ↘ Spec (.of K)) ≫ y₀) (by simp [hy₀])) (𝟙 Z) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp [hy₀]) (by simp) := by apply pullback.hom_ext <;> simp [f_y, qn, gR, fU]
      rw [hfac, ← LineBundleClass.pullback_comp, hLy, LineBundleClass.pullback_one]
    · rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp (g := qn ≫ gR ≫ fU)]; let f_x := pullback.map (Y ↘ Spec (.of K)) (Spec.algebraMap K An) (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (𝟙 Y) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ Spec.algebraMap A R ≫ eU.inv ≫ U.ι) (𝟙 _) (by simp) (by simp [hAnZ])
      have hfac : pullback.map (Y ↘ Spec (.of K)) (Spec.algebraMap K An) (W ↘ Spec (.of K)) (Spec.algebraMap K An) (pullback.lift ((Y ↘ Spec (.of K)) ≫ x₀) (𝟙 Y) (by simp [hx₀])) (𝟙 _) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp) (by simp) ≫ qn ≫ gR ≫ fU = f_x ≫ pullback.map (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (W ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (pullback.lift ((Y ↘ Spec (.of K)) ≫ x₀) (𝟙 Y) (by simp [hx₀])) (𝟙 Z) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp) (by simp) := by apply pullback.hom_ext <;> simp [f_x, qn, gR, fU]
      rw [hfac, ← LineBundleClass.pullback_comp, hLx, LineBundleClass.pullback_one]
  obtain ⟨V, hpV, hV⟩ := exists_open_trivial_fibers_of_trivial_at_localization p L_A hLR; let V_Z : Z.Opens := ⟨U.ι '' (eU.hom ⁻¹' V), U.isOpenEmbedding.isOpenMap _ (V.isOpen.preimage eU.hom.continuous)⟩
  have hV_sub : (V_Z : Set Z) ⊆ {y : Z | LineBundleClass.pullback ((pullback.snd (W ↘ Spec (.of K)) (Z ↘ Spec (.of K))).fiberι y) (LineBundleClass.mk L) = 1} := by
    rintro _ ⟨u, huV, rfl⟩; let q : Spec (.of A) := eU.hom u; let fZ := pullback.snd (W ↘ Spec (.of K)) (Z ↘ Spec (.of K)); let fA := pullback.snd (W ↘ Spec (.of K)) (Spec.algebraMap K A); let ιU : Spec (.of A) ⟶ Z := eU.inv ≫ U.ι; have : IsOpenImmersion ιU := inferInstance
    have hcomm : Spec.map (inv (ιU.residueFieldMap q)) ≫ (Spec (.of A)).fromSpecResidueField q ≫ ιU = Z.fromSpecResidueField (ιU q) := by rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField ιU q, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
    let wA_map : fZ.fiber (ιU q) ⟶ pullback (W ↘ Spec (.of K)) (Spec.algebraMap K A) := pullback.lift (fZ.fiberι (ιU q) ≫ pullback.fst _ _) (fZ.fiberToSpecResidueField (ιU q) ≫ Spec.map (inv (ιU.residueFieldMap q)) ≫ (Spec (.of A)).fromSpecResidueField q) (by rw [Category.assoc, pullback.condition (f := W ↘ Spec (.of K)) (g := Z ↘ Spec (.of K))]; change (fZ.fiberι (ιU q) ≫ fZ) ≫ (Z ↘ Spec (.of K)) = _; rw [show fZ.fiberι (ιU q) ≫ fZ = fZ.fiberToSpecResidueField (ιU q) ≫ Z.fromSpecResidueField (ιU q) from pullback.condition, ← hcomm]; simp only [Category.assoc, show ιU ≫ (Z ↘ Spec (.of K)) = Spec.algebraMap K A by simp [ιU, hspecA]])
    let g_fib : fZ.fiber (ιU q) ⟶ fA.fiber q := pullback.lift wA_map (fZ.fiberToSpecResidueField (ιU q) ≫ Spec.map (inv (ιU.residueFieldMap q))) (by simp only [wA_map, fA, pullback.lift_snd, Category.assoc])
    have hg_fst : g_fib ≫ fA.fiberι q = wA_map := pullback.lift_fst _ _ _; have hg_snd : g_fib ≫ fA.fiberToSpecResidueField q = fZ.fiberToSpecResidueField (ιU q) ≫ Spec.map (inv (ιU.residueFieldMap q)) := pullback.lift_snd _ _ _
    have h_fib_comm : g_fib ≫ fA.fiberι q ≫ fU = fZ.fiberι (ιU q) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, show fU ≫ pullback.fst _ _ = pullback.fst _ _ by simp [fU], ← Category.assoc g_fib, hg_fst]; simp [wA_map]
      · have h1 : fA.fiberι q ≫ fA = fA.fiberToSpecResidueField q ≫ (Spec (.of A)).fromSpecResidueField q := pullback.condition
        rw [Category.assoc, Category.assoc, show fU ≫ fZ = fA ≫ ιU by simp [fU, fZ, fA, ιU], ← Category.assoc (fA.fiberι q), h1, Category.assoc, ← Category.assoc g_fib, hg_snd, Category.assoc, hcomm]; exact pullback.condition.symm
    change LineBundleClass.pullback (fZ.fiberι (U.ι u)) (LineBundleClass.mk L) = 1; rw [show U.ι u = ιU q by simp [ιU, q], ← h_fib_comm, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, show LineBundleClass.pullback fU (LineBundleClass.mk L) = LineBundleClass.mk L_A from LineBundleClass.pullback_mk fU L, hV q huV, LineBundleClass.pullback_one]
  exact (Set.ext_iff.mp (Set.Subset.antisymm (Set.subset_univ _) ((V_Z.isOpen.dense ⟨z, ⟨⟨z, hzU⟩, show eU.hom ⟨z, hzU⟩ ∈ V from hp_spec ▸ hpV, rfl⟩⟩).closure_eq ▸ (isClosed_trivialFiberLocus (X := W) (Y := Z) L).closure_subset_iff.mpr hV_sub)) y).mpr (Set.mem_univ y)

/-- **Theorem of the Cube** for abelian varieties over an algebraically closed field. -/
theorem theorem_of_the_cube {K : Type} [Field K] [IsAlgClosed K] (A B C : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (L : InvertibleSheaf ((A.toOver ⊗ B.toOver) ⊗ C.toOver).left)
    (hLA : LineBundleClass.pullback ((lift (1 : B.toOver ⟶ A.toOver) (𝟙 B.toOver)) ⊗ₘ 𝟙 C.toOver).left (LineBundleClass.mk L) = 1)
    (hLB : LineBundleClass.pullback ((lift (𝟙 A.toOver) (1 : A.toOver ⟶ B.toOver)) ⊗ₘ 𝟙 C.toOver).left (LineBundleClass.mk L) = 1)
    (hLC : LineBundleClass.pullback (lift (𝟙 (A.toOver ⊗ B.toOver)) (1 : (A.toOver ⊗ B.toOver) ⟶ C.toOver)).left (LineBundleClass.mk L) = 1) : LineBundleClass.mk L = 1 := by
  let : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩; let : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩; let : C.toScheme.Over (Spec (.of K)) := ⟨C.toOver.hom⟩
  have : GeometricallyIntegral (A.toScheme ↘ Spec (.of K)) := A.geometricallyIntegral; have : GeometricallyIntegral (B.toScheme ↘ Spec (.of K)) := B.geometricallyIntegral; have : GeometricallyIntegral (C.toScheme ↘ Spec (.of K)) := C.geometricallyIntegral
  have : LocallyOfFiniteType (A.toScheme ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType A.toOver.hom); have : LocallyOfFiniteType (B.toScheme ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType B.toOver.hom); have : LocallyOfFiniteType (C.toScheme ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType C.toOver.hom)
  have : Smooth (A.toScheme ↘ Spec (.of K)) := inferInstanceAs (Smooth A.toOver.hom); have : Smooth (B.toScheme ↘ Spec (.of K)) := inferInstanceAs (Smooth B.toOver.hom); have : Smooth (C.toScheme ↘ Spec (.of K)) := inferInstanceAs (Smooth C.toOver.hom)
  obtain ⟨A', _, _, _, πA, hπA, _, _, hgrA, UA, hUA0, _⟩ := exists_projective_birational_of_abelianVariety A; obtain ⟨B', _, _, _, πB, hπB, _, _, hgrB, UB, hUB0, _⟩ := exists_projective_birational_of_abelianVariety B
  have hπA' : πA ≫ (A.toScheme ↘ Spec (.of K)) = A' ↘ Spec (.of K) := hπA; have hπB' : πB ≫ (B.toScheme ↘ Spec (.of K)) = B' ↘ Spec (.of K) := hπB
  let liftPt {S : Scheme.{0}} [S.Over (Spec (.of K))] {V : TauCeti.AlgebraicGeometry.AbelianVariety K} (π : S ⟶ V.toScheme) (hπ : π ≫ V.toOver.hom = S ↘ Spec (.of K)) (U : V.toScheme.Opens) (hU0 : V.zeroPoint ∈ U) [IsIso (π ∣_ U)] :
      ∃ s₀ : Spec (.of K) ⟶ S, s₀ ≫ π = V.zeroSection ∧ s₀ ≫ (S ↘ Spec (.of K)) = 𝟙 _ := by
    let s₀ := IsOpenImmersion.lift U.ι V.zeroSection (by rw [Set.range_subset_iff]; intro pt; rw [Subsingleton.elim pt (IsLocalRing.closedPoint K), Scheme.Opens.range_ι]; exact V.zeroPoint_def ▸ hU0) ≫ inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι
    have hsπ : s₀ ≫ π = V.zeroSection := by simp only [s₀, Category.assoc]; rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc, IsOpenImmersion.lift_fac]
    exact ⟨s₀, hsπ, by rw [← hπ, reassoc_of% hsπ, V.zeroSection_comp_toOver_hom]⟩
  obtain ⟨a₀', ha₀π, ha₀⟩ := liftPt πA hπA UA hUA0; obtain ⟨b₀', hb₀π, hb₀⟩ := liftPt πB hπB UB hUB0
  let AB := pullback (A.toScheme ↘ Spec (.of K)) (B.toScheme ↘ Spec (.of K)); let AB' := pullback (A' ↘ Spec (.of K)) (B' ↘ Spec (.of K)); let ABC := pullback (AB ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)); let ABC' := pullback (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K))
  let πAB : AB' ⟶ AB := pullback.map _ _ _ _ πA πB (𝟙 _) (by simp [hπA']) (by simp [hπB']); have hπAB : πAB ≫ (AB ↘ Spec (.of K)) = AB' ↘ Spec (.of K) := by change πAB ≫ pullback.snd _ _ ≫ (B.toScheme ↘ Spec (.of K)) = pullback.snd _ _ ≫ (B' ↘ Spec (.of K)); simp [πAB, hπB']
  let π : ABC' ⟶ ABC := pullback.map _ _ _ _ πAB (𝟙 C.toScheme) (𝟙 _) (by simp [hπAB]) (by simp); have hπ_over : π ≫ (ABC ↘ Spec (.of K)) = ABC' ↘ Spec (.of K) := by change π ≫ pullback.snd _ _ ≫ C.toOver.hom = pullback.snd _ _ ≫ C.toOver.hom; simp [π]
  have : GeometricallyIntegral (A' ↘ Spec (.of K)) := geometricallyIntegral_of_isIntegral_of_isAlgClosed A'; have : GeometricallyIntegral (B' ↘ Spec (.of K)) := geometricallyIntegral_of_isIntegral_of_isAlgClosed B'; have : IsProper (A' ↘ Spec (.of K)) := Scheme.IsProjectiveOver.isProper (R := K); have : IsProper (B' ↘ Spec (.of K)) := Scheme.IsProjectiveOver.isProper (R := K)
  have : GeometricallyIntegral (AB' ↘ Spec (.of K)) := geometricallyIntegral_pullback; have : LocallyOfFiniteType (AB' ↘ Spec (.of K)) := MorphismProperty.comp_mem @LocallyOfFiniteType _ _ (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance) inferInstance; have : GeometricallyIntegral (ABC' ↘ Spec (.of K)) := geometricallyIntegral_pullback; have : GeometricallyIntegral (AB ↘ Spec (.of K)) := geometricallyIntegral_pullback
  have : LocallyOfFiniteType (AB ↘ Spec (.of K)) := MorphismProperty.comp_mem @LocallyOfFiniteType _ _ (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance) inferInstance; have : GeometricallyIntegral (ABC ↘ Spec (.of K)) := geometricallyIntegral_pullback; have : Smooth (AB ↘ Spec (.of K)) := MorphismProperty.comp_mem @Smooth _ _ (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance) inferInstance
  have : Smooth (ABC ↘ Spec (.of K)) := MorphismProperty.comp_mem @Smooth _ _ (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance) inferInstance; have : IsIntegral ABC := GeometricallyIntegral.isIntegral_of_subsingleton (ABC ↘ Spec (.of K)); have : IsIntegral ABC' := GeometricallyIntegral.isIntegral_of_subsingleton (ABC' ↘ Spec (.of K))
  have : IsLocallyNoetherian ABC := LocallyOfFiniteType.isLocallyNoetherian (ABC ↘ Spec (.of K)); have : IsRegular ABC := TauCeti.AlgebraicGeometry.IsRegular.of_smooth (ABC ↘ Spec (.of K)); have hnorm : ∀ V : ABC.affineOpens, IsIntegrallyClosed Γ(ABC, V) := fun V ↦ inferInstance; have : AB'.IsProjectiveOver K := isProjectiveOver_pullback
  have hproj : ∃ (P : Scheme.{0}) (_ : P.Over (Spec (.of K))) (_ : P.IsProjectiveOver K) (j : ABC' ⟶ P) (hj : π ≫ (ABC ↘ Spec (.of K)) = j ≫ (P ↘ Spec (.of K))), IsClosedImmersion (pullback.lift π j hj) := ⟨AB', inferInstance, inferInstance, pullback.fst _ _, by rw [hπ_over]; exact pullback.condition.symm, isClosedImmersion_prod_left_graph hπAB (isClosedImmersion_prod_graph hπA' hπB' hgrA hgrB)⟩
  have hbirat : ∃ U : ABC.Opens, Nonempty U ∧ IsIso (π ∣_ U) := by
    let U : ABC.Opens := pullback.fst (AB ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) ⁻¹ᵁ ((pullback.fst (A.toScheme ↘ Spec (.of K)) (B.toScheme ↘ Spec (.of K)) ⁻¹ᵁ UA) ⊓ (pullback.snd (A.toScheme ↘ Spec (.of K)) (B.toScheme ↘ Spec (.of K)) ⁻¹ᵁ UB))
    let ab₀ : Spec (.of K) ⟶ AB := pullback.lift (f := A.toScheme ↘ Spec (.of K)) (g := B.toScheme ↘ Spec (.of K)) A.zeroSection B.zeroSection (by change A.zeroSection ≫ A.toOver.hom = B.zeroSection ≫ B.toOver.hom; rw [A.zeroSection_comp_toOver_hom, B.zeroSection_comp_toOver_hom])
    have hz0U : pullback.lift ab₀ C.zeroSection (by change ab₀ ≫ pullback.snd _ _ ≫ B.toOver.hom = C.zeroSection ≫ C.toOver.hom; dsimp only [ab₀]; rw [pullback.lift_snd_assoc, B.zeroSection_comp_toOver_hom, C.zeroSection_comp_toOver_hom]) (IsLocalRing.closedPoint K) ∈ U :=
      ⟨by change ((pullback.lift ab₀ C.zeroSection _ ≫ pullback.fst _ _) ≫ pullback.fst _ _) (IsLocalRing.closedPoint K) ∈ UA; rw [pullback.lift_fst]; dsimp only [ab₀]; rw [pullback.lift_fst, ← A.zeroPoint_def]; exact hUA0,
       by change ((pullback.lift ab₀ C.zeroSection _ ≫ pullback.fst _ _) ≫ pullback.snd _ _) (IsLocalRing.closedPoint K) ∈ UB; rw [pullback.lift_fst]; dsimp only [ab₀]; rw [pullback.lift_snd, ← B.zeroPoint_def]; exact hUB0⟩
    let invA : UA.toScheme ⟶ A' := inv (πA ∣_ UA) ≫ (πA ⁻¹ᵁ UA).ι; let invB : UB.toScheme ⟶ B' := inv (πB ∣_ UB) ≫ (πB ⁻¹ᵁ UB).ι
    have hinvA : invA ≫ πA = UA.ι := by simp [invA, morphismRestrict_ι]
    have hinvB : invB ≫ πB = UB.ι := by simp [invB, morphismRestrict_ι]
    let uA : U.toScheme ⟶ UA.toScheme := IsOpenImmersion.lift UA.ι (U.ι ≫ pullback.fst _ _ ≫ pullback.fst _ _) (by rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; exact x.2.1)
    let uB : U.toScheme ⟶ UB.toScheme := IsOpenImmersion.lift UB.ι (U.ι ≫ pullback.fst _ _ ≫ pullback.snd _ _) (by rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; exact x.2.2)
    have huA : uA ≫ UA.ι = U.ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ := IsOpenImmersion.lift_fac _ _ _; have huB : uB ≫ UB.ι = U.ι ≫ pullback.fst _ _ ≫ pullback.snd _ _ := IsOpenImmersion.lift_fac _ _ _
    let f_inv : U.toScheme ⟶ ABC' := pullback.lift (pullback.lift (uA ≫ invA) (uB ≫ invB) (by simp only [Category.assoc, ← hπA', ← hπB', reassoc_of% hinvA, reassoc_of% hinvB, reassoc_of% huA, reassoc_of% huB]; exact congrArg (U.ι ≫ pullback.fst _ _ ≫ ·) (pullback.condition (f := A.toScheme ↘ Spec (.of K)) (g := B.toScheme ↘ Spec (.of K)))))
      (U.ι ≫ pullback.snd _ _) (by change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ (B' ↘ Spec (.of K)) = _; simp only [Category.assoc, pullback.lift_snd_assoc, ← hπB', reassoc_of% hinvB, reassoc_of% huB]; exact congrArg (U.ι ≫ ·) (pullback.condition (f := AB ↘ Spec (.of K)) (g := C.toScheme ↘ Spec (.of K))))
    have hf_inv_π : f_inv ≫ π = U.ι := by apply pullback.hom_ext <;> first | (apply pullback.hom_ext <;> simp [f_inv, π, πAB, hinvA, hinvB, huA, huB]) | simp [f_inv, π]
    let inv_U : U.toScheme ⟶ (π ⁻¹ᵁ U).toScheme := IsOpenImmersion.lift (π ⁻¹ᵁ U).ι f_inv (by rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; change (f_inv ≫ π) x ∈ U; rw [hf_inv_π]; exact x.2)
    have hinv_U : inv_U ≫ (π ⁻¹ᵁ U).ι = f_inv := IsOpenImmersion.lift_fac _ _ _
    have h1 : inv_U ≫ (π ∣_ U) = 𝟙 _ := (cancel_mono U.ι).mp <| by rw [Category.assoc, morphismRestrict_ι, reassoc_of% hinv_U, hf_inv_π, Category.id_comp]
    have h2 : (π ∣_ U) ≫ inv_U = 𝟙 _ := (cancel_mono (π ⁻¹ᵁ U).ι).mp <| by
      rw [Category.assoc, hinv_U, Category.id_comp]; apply pullback.hom_ext
      · apply pullback.hom_ext
        · let vA : (π ⁻¹ᵁ U).toScheme ⟶ (πA ⁻¹ᵁ UA).toScheme := IsOpenImmersion.lift (πA ⁻¹ᵁ UA).ι ((π ⁻¹ᵁ U).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _)
            (by rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; change ((π ⁻¹ᵁ U).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ πA) x ∈ UA; rw [show pullback.fst (A' ↘ Spec (.of K)) (B' ↘ Spec (.of K)) ≫ πA = πAB ≫ pullback.fst _ _ by simp [πAB], ← Category.assoc (pullback.fst _ _) πAB, show pullback.fst (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) ≫ πAB = π ≫ pullback.fst _ _ by simp [π]]; exact x.2.1)
          have hvA_fac : vA ≫ (πA ⁻¹ᵁ UA).ι = (π ⁻¹ᵁ U).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ := IsOpenImmersion.lift_fac _ _ _
          have hvA : vA ≫ (πA ∣_ UA) = (π ∣_ U) ≫ uA := (cancel_mono UA.ι).mp <| by rw [Category.assoc, morphismRestrict_ι, reassoc_of% hvA_fac, Category.assoc, huA, morphismRestrict_ι_assoc]; simp [π, πAB]
          rw [Category.assoc (π ∣_ U) f_inv]; dsimp only [f_inv]; rw [pullback.lift_fst, Category.assoc (π ∣_ U), pullback.lift_fst, ← Category.assoc (π ∣_ U), ← hvA, Category.assoc vA]; dsimp only [invA]; rw [IsIso.hom_inv_id_assoc, hvA_fac, Category.assoc]
        · let vB : (π ⁻¹ᵁ U).toScheme ⟶ (πB ⁻¹ᵁ UB).toScheme := IsOpenImmersion.lift (πB ⁻¹ᵁ UB).ι ((π ⁻¹ᵁ U).ι ≫ pullback.fst _ _ ≫ pullback.snd _ _)
            (by rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; change ((π ⁻¹ᵁ U).ι ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ πB) x ∈ UB; rw [show pullback.snd (A' ↘ Spec (.of K)) (B' ↘ Spec (.of K)) ≫ πB = πAB ≫ pullback.snd _ _ by simp [πAB], ← Category.assoc (pullback.fst _ _) πAB, show pullback.fst (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) ≫ πAB = π ≫ pullback.fst _ _ by simp [π]]; exact x.2.2)
          have hvB_fac : vB ≫ (πB ⁻¹ᵁ UB).ι = (π ⁻¹ᵁ U).ι ≫ pullback.fst _ _ ≫ pullback.snd _ _ := IsOpenImmersion.lift_fac _ _ _
          have hvB : vB ≫ (πB ∣_ UB) = (π ∣_ U) ≫ uB := (cancel_mono UB.ι).mp <| by rw [Category.assoc, morphismRestrict_ι, reassoc_of% hvB_fac, Category.assoc, huB, morphismRestrict_ι_assoc]; simp [π, πAB]
          rw [Category.assoc (π ∣_ U) f_inv]; dsimp only [f_inv]; rw [pullback.lift_fst, Category.assoc (π ∣_ U), pullback.lift_snd, ← Category.assoc (π ∣_ U), ← hvB, Category.assoc vB]; dsimp only [invB]; rw [IsIso.hom_inv_id_assoc, hvB_fac, Category.assoc]
      · simp [f_inv, π]
    exact ⟨U, ⟨⟨_, hz0U⟩⟩, ⟨⟨inv_U, h2, h1⟩⟩⟩
  let eProd : ABC ≅ ((A.toOver ⊗ B.toOver) ⊗ C.toOver).left :=
    { hom := pullback.lift (f := (A.toOver ⊗ B.toOver).hom) (g := C.toOver.hom) (pullback.fst _ _) (pullback.snd _ _) (by dsimp only [Over.tensorObj_hom]; rw [pullback.condition (f := A.toOver.hom)]; exact pullback.condition)
      inv := pullback.lift (f := AB ↘ Spec (.of K)) (g := C.toScheme ↘ Spec (.of K)) (pullback.fst _ _) (pullback.snd _ _) (by change pullback.fst _ _ ≫ pullback.snd _ _ ≫ B.toOver.hom = pullback.snd _ _ ≫ C.toOver.hom; rw [← pullback.condition (f := A.toOver.hom)]; exact pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> first | (rw [Category.assoc]; erw [pullback.lift_fst, pullback.lift_fst, Category.id_comp]) | (rw [Category.assoc]; erw [pullback.lift_snd, pullback.lift_snd, Category.id_comp])
      inv_hom_id := by apply pullback.hom_ext <;> first | (rw [Category.assoc]; erw [pullback.lift_fst, pullback.lift_fst, Category.id_comp]) | (rw [Category.assoc]; erw [pullback.lift_snd, pullback.lift_snd, Category.id_comp]) }
  suffices h : LineBundleClass.pullback eProd.hom (LineBundleClass.mk L) = 1 by
    rw [← LineBundleClass.pullback_id (LineBundleClass.mk L), ← eProd.inv_hom_id, ← LineBundleClass.pullback_comp, h, LineBundleClass.pullback_one]
  have : π.IsOver (Spec (.of K)) := ⟨hπ_over⟩; refine pullback_lineBundleClass_injective_of_birational_normal π hnorm hproj hbirat ?_
  have heP1 : eProd.hom ≫ pullback.fst (A.toOver ⊗ B.toOver).hom C.toOver.hom = pullback.fst (AB ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) := pullback.lift_fst _ _ _
  have hπ1 : π ≫ pullback.fst (AB ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) = pullback.fst (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) ≫ πAB := (by simp [π]); have hπ2 : π ≫ pullback.snd (AB ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) = pullback.snd (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) := (by simp [π])
  have hπAB1 : πAB ≫ pullback.fst (A.toScheme ↘ Spec (.of K)) (B.toScheme ↘ Spec (.of K)) = pullback.fst (A' ↘ Spec (.of K)) (B' ↘ Spec (.of K)) ≫ πA := (by simp [πAB]); have hπAB2 : πAB ≫ pullback.snd (A.toScheme ↘ Spec (.of K)) (B.toScheme ↘ Spec (.of K)) = pullback.snd (A' ↘ Spec (.of K)) (B' ↘ Spec (.of K)) ≫ πB := (by simp [πAB])
  have heP_A : π ≫ eProd.hom ≫ pullback.fst (A.toOver ⊗ B.toOver).hom C.toOver.hom ≫ pullback.fst A.toOver.hom B.toOver.hom = pullback.fst (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) ≫ pullback.fst (A' ↘ Spec (.of K)) (B' ↘ Spec (.of K)) ≫ πA := by rw [← Category.assoc eProd.hom]; erw [heP1]; erw [← Category.assoc, hπ1, Category.assoc, hπAB1]
  have heP_B : π ≫ eProd.hom ≫ pullback.fst (A.toOver ⊗ B.toOver).hom C.toOver.hom ≫ pullback.snd A.toOver.hom B.toOver.hom = pullback.fst (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) ≫ pullback.snd (A' ↘ Spec (.of K)) (B' ↘ Spec (.of K)) ≫ πB := by rw [← Category.assoc eProd.hom]; erw [heP1]; erw [← Category.assoc, hπ1, Category.assoc, hπAB2]
  have heP_C : π ≫ eProd.hom ≫ pullback.snd (A.toOver ⊗ B.toOver).hom C.toOver.hom = pullback.snd (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) := by erw [pullback.lift_snd]; exact hπ2
  have h1A : (1 : B.toOver ⟶ A.toOver).left = B.toOver.hom ≫ A.zeroSection := (by change (toUnit B.toOver ≫ η[A.toOver]).left = _; rw [Over.comp_left, show (toUnit B.toOver).left = B.toOver.hom by simp]); have h1B : (1 : A.toOver ⟶ B.toOver).left = A.toOver.hom ≫ B.zeroSection := (by change (toUnit A.toOver ≫ η[B.toOver]).left = _; rw [Over.comp_left, show (toUnit A.toOver).left = A.toOver.hom by simp])
  have h1C : (1 : (A.toOver ⊗ B.toOver) ⟶ C.toOver).left = (A.toOver ⊗ B.toOver).hom ≫ C.zeroSection := (by change (toUnit _ ≫ η[C.toOver]).left = _; rw [Over.comp_left, show (toUnit (A.toOver ⊗ B.toOver)).left = (A.toOver ⊗ B.toOver).hom by simp])
  rw [LineBundleClass.pullback_one, LineBundleClass.pullback_comp, LineBundleClass.pullback_mk]; refine cube_projective a₀' ha₀ b₀' hb₀ C.zeroSection C.zeroSection_comp_toOver_hom ((InvertibleSheaf.pullback (π ≫ eProd.hom)).obj L) ?_ ?_ ?_
  · rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp (g := π ≫ eProd.hom)]
    have hfac : pullback.map (B' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) (pullback.lift (B' ↘ Spec (.of K) ≫ a₀') (𝟙 B') (by simp [ha₀])) (𝟙 C.toScheme) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp) (by simp) ≫ π ≫ eProd.hom =
        pullback.map (B' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) B.toOver.hom C.toOver.hom πB (𝟙 C.toScheme) (𝟙 _) (by exact hπB.symm) (by simp; rfl) ≫ ((lift (1 : B.toOver ⟶ A.toOver) (𝟙 B.toOver)) ⊗ₘ 𝟙 C.toOver).left := by
      apply pullback.hom_ext
      · apply pullback.hom_ext; { simp only [Category.assoc, heP_A, Over.tensorHom_left_fst, Over.lift_left, h1A, pullback.map, pullback.lift_fst_assoc, pullback.lift_fst, ha₀π, reassoc_of% hπB] }; simp only [Category.assoc, heP_B, Over.tensorHom_left_fst, Over.lift_left, Over.id_left, pullback.map, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp, Category.comp_id]
      · simp only [Category.assoc, heP_C, Over.tensorHom_left_snd, Over.id_left, pullback.map, pullback.lift_snd, Category.comp_id]
    rw [hfac, ← LineBundleClass.pullback_comp, hLA, LineBundleClass.pullback_one]
  · rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp (g := π ≫ eProd.hom)]
    have hfac : pullback.map (A' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) (AB' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) (pullback.lift (𝟙 A') (A' ↘ Spec (.of K) ≫ b₀') (by simp [hb₀])) (𝟙 C.toScheme) (𝟙 _) (by change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _; simp [hb₀]) (by simp) ≫ π ≫ eProd.hom =
        pullback.map (A' ↘ Spec (.of K)) (C.toScheme ↘ Spec (.of K)) A.toOver.hom C.toOver.hom πA (𝟙 C.toScheme) (𝟙 _) (by exact hπA.symm) (by simp; rfl) ≫ ((lift (𝟙 A.toOver) (1 : A.toOver ⟶ B.toOver)) ⊗ₘ 𝟙 C.toOver).left := by
      apply pullback.hom_ext
      · apply pullback.hom_ext; { simp only [Category.assoc, heP_A, Over.tensorHom_left_fst, Over.lift_left, Over.id_left, pullback.map, pullback.lift_fst_assoc, pullback.lift_fst, Category.id_comp, Category.comp_id] }; simp only [Category.assoc, heP_B, Over.tensorHom_left_fst, Over.lift_left, h1B, pullback.map, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_snd, hb₀π, reassoc_of% hπA]
      · simp only [Category.assoc, heP_C, Over.tensorHom_left_snd, Over.id_left, pullback.map, pullback.lift_snd, Category.comp_id]
    rw [hfac, ← LineBundleClass.pullback_comp, hLB, LineBundleClass.pullback_one]
  · rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp (g := π ≫ eProd.hom)]; let πAB' : AB' ⟶ (A.toOver ⊗ B.toOver).left := πAB
    have hfac : pullback.lift (𝟙 AB') (AB' ↘ Spec (.of K) ≫ C.zeroSection) (by rw [Category.assoc, show C.zeroSection ≫ (C.toScheme ↘ Spec (.of K)) = 𝟙 _ from C.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]) ≫ π ≫ eProd.hom =
        πAB' ≫ (lift (𝟙 (A.toOver ⊗ B.toOver)) (1 : (A.toOver ⊗ B.toOver) ⟶ C.toOver)).left := by
      apply pullback.hom_ext
      · apply pullback.hom_ext; { simp only [Category.assoc, heP_A, pullback.lift_fst_assoc, Over.lift_left, Over.id_left, Category.id_comp]; erw [hπAB1] }; simp only [Category.assoc, heP_B, pullback.lift_fst_assoc, Over.lift_left, Over.id_left, Category.id_comp]; erw [hπAB2]
      · simp only [Category.assoc, heP_C, pullback.lift_snd, Over.lift_left, h1C]; rw [Over.tensorObj_hom]; erw [← Category.assoc πAB', ← Category.assoc πAB']; erw [hπAB1]; rw [Category.assoc, Category.assoc, reassoc_of% hπA, ← Category.assoc, pullback.condition]; rfl
    rw [hfac, ← LineBundleClass.pullback_comp, hLC, LineBundleClass.pullback_one]

private lemma pullback_unit_eq_one {K : Type} [Field K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) {S : Over (Spec (.of K))} (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (1 : S ⟶ A.toOver).left c = 1 := by
  change LineBundleClass.pullback (toUnit S ≫ η[A.toOver]).left c = 1; have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) := by dsimp [Over.tensorUnit_left]; infer_instance
  rw [Over.comp_left, ← LineBundleClass.pullback_comp, Subsingleton.elim (LineBundleClass.pullback η[A.toOver].left c) 1, LineBundleClass.pullback_one]

/-- Morphism form of the theorem of the cube. -/
theorem theorem_of_the_cube_triple_hom {K : Type} [Field K] [IsAlgClosed K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) {T : Over (Spec (.of K))}
    (f g h : T ⟶ A.toOver) (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (f * g * h).left c * (LineBundleClass.pullback (f * g).left c)⁻¹ * (LineBundleClass.pullback (f * h).left c)⁻¹ * (LineBundleClass.pullback (g * h).left c)⁻¹ *
      LineBundleClass.pullback f.left c * LineBundleClass.pullback g.left c * LineBundleClass.pullback h.left c = 1 := by
  let AAA := (A.toOver ⊗ A.toOver) ⊗ A.toOver; let p₁ : AAA ⟶ A.toOver := CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _; let p₂ : AAA ⟶ A.toOver := CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _; let p₃ : AAA ⟶ A.toOver := CartesianMonoidalCategory.snd _ _
  let eval3 {S : Over (Spec (.of K))} (a b d : S ⟶ A.toOver) : LineBundleClass S.left := LineBundleClass.pullback (a * b * d).left c * (LineBundleClass.pullback (a * b).left c)⁻¹ * (LineBundleClass.pullback (a * d).left c)⁻¹ * (LineBundleClass.pullback (b * d).left c)⁻¹ * LineBundleClass.pullback a.left c * LineBundleClass.pullback b.left c * LineBundleClass.pullback d.left c
  have hp1 {S : Over (Spec (.of K))} (m : S ⟶ AAA) : LineBundleClass.pullback m.left (eval3 p₁ p₂ p₃) = eval3 (m ≫ p₁) (m ≫ p₂) (m ≫ p₃) := by simp only [eval3, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, LineBundleClass.pullback_comp, ← Over.comp_left, MonObj.comp_mul]
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (eval3 p₁ p₂ p₃)
  have huniv : eval3 p₁ p₂ p₃ = 1 := by
    rw [← hL]; refine theorem_of_the_cube A A A L ?_ ?_ ?_ <;> rw [hL, hp1]
    · rw [show ((lift (1 : A.toOver ⟶ A.toOver) (𝟙 A.toOver)) ⊗ₘ 𝟙 A.toOver) ≫ p₁ = 1 by simp [p₁]]; apply Additive.ofMul.injective; simp only [eval3, pullback_unit_eq_one, _root_.one_mul, ofMul_mul, ofMul_inv, ofMul_one]; abel
    · rw [show ((lift (𝟙 A.toOver) (1 : A.toOver ⟶ A.toOver)) ⊗ₘ 𝟙 A.toOver) ≫ p₂ = 1 by simp [p₂]]; apply Additive.ofMul.injective; simp only [eval3, pullback_unit_eq_one, _root_.one_mul, _root_.mul_one, ofMul_mul, ofMul_inv, ofMul_one]; abel
    · rw [show (lift (𝟙 (A.toOver ⊗ A.toOver)) (1 : (A.toOver ⊗ A.toOver) ⟶ A.toOver)) ≫ p₃ = 1 by simp [p₃]]; apply Additive.ofMul.injective; simp only [eval3, pullback_unit_eq_one, _root_.mul_one, ofMul_mul, ofMul_inv, ofMul_one]; abel
  let φ : T ⟶ AAA := CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift f g) h
  have hφ := congrArg (LineBundleClass.pullback φ.left) huniv; rw [hp1, LineBundleClass.pullback_one] at hφ; simpa [φ, p₁, p₂, p₃, eval3] using hφ

/-- Bilinearity in the second argument of `LineBundleClass.pairing` on an abelian variety. -/
theorem pairing_mul_right {K : Type} [Field K] [IsAlgClosed K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) {T : Over (Spec (.of K))}
    (f g h : T ⟶ A.toOver) (c : LineBundleClass A.toScheme) : LineBundleClass.pairing c f (g * h) = LineBundleClass.pairing c f g * LineBundleClass.pairing c f h := by
  have hcube := congrArg Additive.ofMul (theorem_of_the_cube_triple_hom A f g h c); rw [mul_assoc f g h] at hcube
  apply Additive.ofMul.injective; simp only [LineBundleClass.pairing_def, pullback_unit_eq_one, mul_one, ofMul_mul, ofMul_inv, ofMul_one] at hcube ⊢; rw [← sub_eq_zero, ← hcube]; abel

/-- Bilinearity in the first argument of `LineBundleClass.pairing` on an abelian variety. -/
theorem pairing_mul_left {K : Type} [Field K] [IsAlgClosed K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) {T : Over (Spec (.of K))}
    (f g h : T ⟶ A.toOver) (c : LineBundleClass A.toScheme) : LineBundleClass.pairing c (f * g) h = LineBundleClass.pairing c f h * LineBundleClass.pairing c g h := by
  have hcube := congrArg Additive.ofMul (theorem_of_the_cube_triple_hom A f g h c)
  apply Additive.ofMul.injective; simp only [LineBundleClass.pairing_def, pullback_unit_eq_one, mul_one, ofMul_mul, ofMul_inv, ofMul_one] at hcube ⊢; rw [← sub_eq_zero, ← hcube]; abel

/-- A symmetric line bundle class (`[-1]^* c = c`) on an abelian variety satisfies the parallelogram law. -/
theorem parallelogramLaw_of_inv {K : Type} [Field K] [IsAlgClosed K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (c : LineBundleClass A.toScheme)
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) : LineBundleClass.ParallelogramLaw c := by
  rw [LineBundleClass.parallelogramLaw_iff]; intro T x y; have hpair := (pairing_mul_right A x y y⁻¹ c).symm; rw [mul_inv_cancel, LineBundleClass.pairing_one_right] at hpair
  have hinv : LineBundleClass.pullback (y⁻¹).left c = LineBundleClass.pullback y.left c := by change LineBundleClass.pullback (y ≫ ι[A.toOver]).left c = _; rw [Over.comp_left, ← LineBundleClass.pullback_comp, hc]
  simp only [LineBundleClass.pairing_def, hinv, pullback_unit_eq_one, mul_one, div_eq_mul_inv] at hpair ⊢; rw [one_pow, mul_one]
  have hp := congrArg Additive.ofMul hpair; apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one, sq] at hp ⊢; rw [← sub_eq_zero, ← hp]; abel
end Lib.AlgebraicGeometry.AbelianVariety
