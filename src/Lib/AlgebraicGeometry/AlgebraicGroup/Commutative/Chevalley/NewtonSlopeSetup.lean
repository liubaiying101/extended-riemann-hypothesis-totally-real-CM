module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeAddAux
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NonProperCurve
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-! # Setup Package for Newton Slope Extraction (`NewtonSlopeSetup`) -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open scoped Classical TensorProduct CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

/-- Product map `(f, g) ↦ (a ⊗ₜ b ↦ f a * g b)` out of `A ⊗[K] A` without `IsScalarTower K K C`. -/
def tensorPairLift {K A C : Type} [CommRing K] [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] (f g : A →ₐ[K] C) : A ⊗[K] A →ₐ[K] C :=
  (Algebra.TensorProduct.lmul' K (S := C)).comp (Algebra.TensorProduct.map f g)

@[simp] theorem tensorPairLift_tmul {K A C : Type} [CommRing K] [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] (f g : A →ₐ[K] C) (a b : A) :
    tensorPairLift f g (a ⊗ₜ[K] b) = f a * g b := by simp [tensorPairLift]

/-- Bundled geometric and bivariate-series setup for Brion's Lemma 4.3.1 on a non-proper smooth
connected commutative algebraic group `G` over `K`. -/
structure NewtonSlopeSetup (K : Type) [Field K] (G : Over (Spec (CommRingCat.of K))) [GrpObj G] where
  γ : (Spec (CommRingCat.of (LaurentSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ G
  hγ_nonext : ¬ ∃ g : (Spec (CommRingCat.of (PowerSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ G,
    (Spec.map (CommRingCat.ofHom (ofPowerSeriesAlgHom K K).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ g = γ
  R_U : Type
  [commRing_U : CommRing R_U]
  [algebra_U : Algebra K R_U]
  [smooth_U : Algebra.Smooth K R_U]
  ε_U : R_U →ₐ[K] K
  ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G
  [isOpenImmersion_U : IsOpenImmersion ι_U.left]
  hι_one : (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = toUnit _ ≫ η[G]
  M : ℕ
  y : Fin M → R_U
  hy_gen : Algebra.adjoin K (Set.range y) = ⊤
  hy_zero : ∀ j : Fin M, ε_U (y j) = 0
  d_mul : R_U ⊗[K] R_U
  hd_mul : (Algebra.TensorProduct.lift ε_U ε_U (fun _ _ ↦ Commute.all _ _)) d_mul ≠ 0
  μ_loc : R_U →ₐ[K] Localization.Away d_mul
  hμ_mul : ∀ {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R_U →ₐ[K] B) (Φ : Localization.Away d_mul →ₐ[K] B),
    (∀ z, Φ (algebraMap _ _ z) = Algebra.TensorProduct.lift α₁ α₂ (fun _ _ ↦ Commute.all _ _) z) →
    (Spec.map (CommRingCat.ofHom (Φ.comp μ_loc).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
      ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) *
      ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U)
  R_V : Type
  [commRing_V : CommRing R_V]
  [algebra_V : Algebra K R_V]
  ι_V : (Spec (CommRingCat.of R_V)).asOver (Spec (CommRingCat.of K)) ⟶ G
  [isOpenImmersion_V : IsOpenImmersion ι_V.left]
  γ_V : R_V →ₐ[K] LaurentSeries K
  hγ_V : (Spec.map (CommRingCat.ofHom γ_V.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V = γ
  f_diff : R_V ⊗[K] R_V
  hf_diff : tensorPairLift γ_V γ_V f_diff ≠ 0
  Φ_diff : R_U →ₐ[K] Localization.Away f_diff
  hΦ_diff : ∀ {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R_V →ₐ[K] B) (Ψ : Localization.Away f_diff →ₐ[K] B),
    (∀ z, Ψ (algebraMap _ _ z) = tensorPairLift α₁ α₂ z) →
    (Spec.map (CommRingCat.ofHom (Ψ.comp Φ_diff).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
      ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V) *
      ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V)⁻¹
  h : BivBounded K
  hh0 : h.1.constantCoeff = 1
  q : Fin M → BivBounded K
  hq0 : ∀ j : Fin M, (q j).1.constantCoeff = 0
  e : Fin M → ℕ
  num_diff : Fin M → R_V ⊗[K] R_V
  Φ_loc : R_U →ₐ[K] Localization.Away h
  hh_def : h = laurentCBounded K (tensorPairLift γ_V γ_V f_diff)⁻¹ *
    Algebra.TensorProduct.lift ((laurentShiftBounded K).comp γ_V) ((laurentCBounded K).comp γ_V)
      (fun _ _ ↦ Commute.all _ _) f_diff
  hΦ_diff_y : ∀ j : Fin M, Φ_diff (y j) =
    algebraMap (R_V ⊗[K] R_V) (Localization.Away f_diff) (num_diff j) * (IsLocalization.Away.invSelf f_diff) ^ (e j)
  hq_def : ∀ j : Fin M, q j = (laurentCBounded K (tensorPairLift γ_V γ_V f_diff)⁻¹) ^ (e j) *
    Algebra.TensorProduct.lift ((laurentShiftBounded K).comp γ_V) ((laurentCBounded K).comp γ_V)
      (fun _ _ ↦ Commute.all _ _) (num_diff j)
  hΦ_y : ∀ j : Fin M, Φ_loc (y j) =
    algebraMap (BivBounded K) (Localization.Away h) (q j) * (IsLocalization.Away.invSelf h) ^ (e j)
  hΦ_mul : ∀ {E : Type} [Field E] [Algebra K E] (φ₁ ξ : PowerSeries E)
    (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0) (hξ0 : ξ.constantCoeff = 0)
    (hφ₂_ne : φ₁ * (1 + ξ) ≠ 0) (hh_ne : substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 h ≠ 0),
    let S_away := IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (IsUnit.mk0 _ hh_ne)
    (Spec.map (CommRingCat.ofHom (S_away.comp Φ_loc).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
      ((Spec.map (CommRingCat.ofHom (laurentSubst K E (φ₁ * (1 + ξ)) (by simp [hφ₁0]) hφ₂_ne).toRingHom)).asOver
        (Spec (CommRingCat.of K)) ≫ γ) *
      ((Spec.map (CommRingCat.ofHom (laurentSubst K E φ₁ hφ₁0 hφ₁_ne).toRingHom)).asOver
        (Spec (CommRingCat.of K)) ≫ γ)⁻¹

section Helpers

private lemma specMap_algHom_inj {K R B : Type} [CommRing K] [CommRing R] [CommRing B]
    [Algebra K R] [Algebra K B] {φ₁ φ₂ : R →ₐ[K] B}
    (h : (Spec.map (CommRingCat.ofHom φ₁.toRingHom)).asOver (Spec (CommRingCat.of K)) =
      (Spec.map (CommRingCat.ofHom φ₂.toRingHom)).asOver (Spec (CommRingCat.of K))) : φ₁ = φ₂ := by
  apply (TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom (R := K)).symm.injective
  apply Subtype.ext; simp only [TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply]
  exact congrArg Over.Hom.left h

private def tensorOverIso (K A : Type) [Field K] [CommRing A] [Algebra K A] :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K))) ⊗
      ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K))) ≅
      (Spec (CommRingCat.of (A ⊗[K] A))).asOver (Spec (CommRingCat.of K)) :=
  Over.isoMk (pullbackSpecIso K A A) (pullbackSpecIso_hom_base K A A)

private lemma specMap_pairLift_comp_tensorOverIso_inv {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (α₁ α₂ : A →ₐ[K] B) :
    (Spec.map (CommRingCat.ofHom (tensorPairLift α₁ α₂).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ (tensorOverIso K A).inv =
      CartesianMonoidalCategory.lift ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)))
        ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K))) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]; ext1; change Spec.map (CommRingCat.ofHom _) ≫ (pullbackSpecIso K A A).inv ≫ pullback.fst _ _ = _
    rw [pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext a; simp
  · rw [Category.assoc, lift_snd]; ext1; change Spec.map (CommRingCat.ofHom _) ≫ (pullbackSpecIso K A A).inv ≫ pullback.snd _ _ = _
    rw [pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext a; simp

private lemma comp_tensorOverIso_mul {K R : Type} [Field K] [CommRing R] [Algebra K R] {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    (f_ch : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of K)) ⟶ G) {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R →ₐ[K] B) :
    (Spec.map (CommRingCat.ofHom (tensorPairLift α₁ α₂).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫
        ((tensorOverIso K R).inv ≫ (f_ch ⊗ₘ f_ch) ≫ μ[G]) =
      ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ f_ch) *
        ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ f_ch) := by
  rw [← Category.assoc, specMap_pairLift_comp_tensorOverIso_inv]
  change (CartesianMonoidalCategory.lift _ _ ≫ (f_ch ⊗ₘ f_ch)) ≫ μ[G] = CartesianMonoidalCategory.lift _ _ ≫ μ[G]
  refine congrArg (· ≫ μ[G]) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
  · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]

private lemma comp_tensorOverIso_diff {K R : Type} [Field K] [CommRing R] [Algebra K R] {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    (f_ch : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of K)) ⟶ G) {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R →ₐ[K] B) :
    (Spec.map (CommRingCat.ofHom (tensorPairLift α₁ α₂).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫
        ((tensorOverIso K R).inv ≫ ((fst _ _ ≫ f_ch) * (snd _ _ ≫ f_ch)⁻¹)) =
      ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ f_ch) *
        ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ f_ch)⁻¹ := by
  rw [← Category.assoc, specMap_pairLift_comp_tensorOverIso_inv, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc]

private lemma chartOfAffineOpen {K F : Type} [Field K] [Field F] [Algebra K F]
    (G : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType G.hom]
    (pt : (Spec (CommRingCat.of F)).asOver (Spec (CommRingCat.of K)) ⟶ G)
    (U : G.left.Opens) (hU : IsAffineOpen U) (hx : pt.left (⊥ : PrimeSpectrum (CommRingCat.of F)) ∈ U)
    [Algebra K Γ(G.left, U)] (f_ch : (Spec (CommRingCat.of Γ(G.left, U))).asOver (Spec (CommRingCat.of K)) ⟶ G)
    (hf_left : f_ch.left = hU.fromSpec) :
    IsOpenImmersion f_ch.left ∧ Algebra.FiniteType K Γ(G.left, U) ∧
      ∃ ψ : Γ(G.left, U) →ₐ[K] F, (Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ f_ch = pt := by
  let fL : Spec (CommRingCat.of Γ(G.left, U)) ⟶ G.left := f_ch.left
  have hf_open : IsOpenImmersion fL := by dsimp only [fL]; rw [hf_left]; infer_instance
  have hft : Algebra.FiniteType K Γ(G.left, U) := LocallyOfFiniteType.Spec_algebraMap_iff.mp <| by
    change LocallyOfFiniteType ((Spec (CommRingCat.of Γ(G.left, U))).asOver (Spec (CommRingCat.of K))).hom
    rw [← Over.w f_ch]; exact locallyOfFiniteType_comp fL G.hom
  have hrange : Set.range pt.left ⊆ Set.range fL := by
    rintro _ ⟨z, rfl⟩
    rw [@Subsingleton.elim (PrimeSpectrum (CommRingCat.of F)) _ z _, ← Scheme.Hom.coe_opensRange,
      show fL.opensRange = hU.fromSpec.opensRange from by simp [fL, hf_left], hU.opensRange_fromSpec]; exact hx
  obtain ⟨ψ, hψ, -⟩ := @existsUnique_spec_map_comp_eq_of_range_subset (CommRingCat.of K) Γ(G.left, U) F
    _ _ _ _ _ G.left ⟨G.hom⟩ fL hf_open ⟨Over.w f_ch⟩ pt.left ⟨Over.w pt⟩ hrange
  exact ⟨hf_open, hft, ψ, Over.OverMorphism.ext hψ⟩

private lemma exists_away_factor {K A F : Type} [Field K] [CommRing A] [Algebra K A] [Field F] [Algebra K F]
    {G : Over (Spec (CommRingCat.of K))} {R_U : Type} [CommRing R_U] [Algebra K R_U]
    (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G) [IsOpenImmersion ι_U.left]
    (π_pt : A →ₐ[K] F) (φ : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) ⟶ G)
    (h_mem : ((Spec.map (CommRingCat.ofHom π_pt.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ φ).left
      (⊥ : PrimeSpectrum (CommRingCat.of F)) ∈ ι_U.left.opensRange) :
    ∃ (d : A) (_ : π_pt d ≠ 0) (μ_alg : R_U →ₐ[K] Localization.Away d),
      ∀ {B : Type} [CommRing B] [Algebra K B] (β : A →ₐ[K] B) (Φ : Localization.Away d →ₐ[K] B),
        (∀ z, Φ (algebraMap _ _ z) = β z) →
        (Spec.map (CommRingCat.ofHom (Φ.comp μ_alg).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
          (Spec.map (CommRingCat.ofHom β.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ φ := by
  let W : (Spec (CommRingCat.of A)).Opens := φ.left ⁻¹ᵁ ι_U.left.opensRange
  let W_set : Set (PrimeSpectrum (CommRingCat.of A)) := (W : Set (Spec (CommRingCat.of A)))
  let p₀ : PrimeSpectrum (CommRingCat.of A) := Spec.map (CommRingCat.ofHom π_pt.toRingHom) (⊥ : PrimeSpectrum (CommRingCat.of F))
  obtain ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, hd_mem, hd_sub⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := CommRingCat.of A)).exists_subset_of_mem_open (h_mem : p₀ ∈ W_set) (W.isOpen : IsOpen W_set)
  have hd_mem' : PrimeSpectrum.comap π_pt.toRingHom (⊥ : PrimeSpectrum (CommRingCat.of F)) ∈ PrimeSpectrum.basicOpen d := hd_mem
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hd_mem'
  have hd_ne : π_pt d ≠ 0 := fun h0 ↦ hd_mem' h0
  let j_d := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away d)))
  let φL : Spec (CommRingCat.of A) ⟶ G.left := φ.left; let ιL : Spec (CommRingCat.of R_U) ⟶ G.left := ι_U.left
  have : IsOpenImmersion ιL := ‹_›
  have hrange : Set.range (j_d ≫ φL) ⊆ Set.range ιL := by
    rintro _ ⟨z, rfl⟩; rw [← Scheme.Hom.coe_opensRange]; apply φ.left.mem_preimage.mp (hd_sub ?_)
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]; exact ⟨z, rfl⟩
  have hjφ : (j_d ≫ φL).IsOver (Spec (CommRingCat.of K)) := ⟨by
    change (j_d ≫ φL) ≫ G.hom = Spec.algebraMap K (Localization.Away d)
    rw [Category.assoc, show φL ≫ G.hom = Spec.algebraMap K A from Over.w φ]; exact Spec.algebraMap_comp_algebraMap K A (Localization.Away d)⟩
  obtain ⟨μ_alg, hμ, -⟩ := @existsUnique_spec_map_comp_eq_of_range_subset (CommRingCat.of K) R_U
    (Localization.Away d) _ _ _ _ _ G.left ⟨G.hom⟩ ιL ‹_› ⟨Over.w ι_U⟩ (j_d ≫ φL) hjφ hrange
  refine ⟨d, hd_ne, μ_alg, fun β Φ hΦ ↦ Over.OverMorphism.ext ?_⟩
  change Spec.map (CommRingCat.ofHom (Φ.comp μ_alg).toRingHom) ≫ ιL = Spec.map (CommRingCat.ofHom β.toRingHom) ≫ φL
  rw [show (Φ.comp μ_alg).toRingHom = Φ.toRingHom.comp μ_alg.toRingHom from rfl, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hμ, ← Category.assoc]
  congr 1; simp only [j_d, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext hΦ

private lemma exists_zero_const_generators {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U]
    [Algebra.FiniteType K R_U] (ε_U : R_U →ₐ[K] K) :
    ∃ (M : ℕ) (y : Fin M → R_U), Algebra.adjoin K (Set.range y) = ⊤ ∧ ∀ j : Fin M, ε_U (y j) = 0 := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K R_U›.out
  let e_s : s ≃ Fin s.card := s.equivFin
  let y : Fin s.card → R_U := fun j ↦ (e_s.symm j).1 - algebraMap K R_U (ε_U (e_s.symm j).1)
  refine ⟨s.card, y, top_le_iff.mp (hs ▸ Algebra.adjoin_le fun x hx ↦ ?_), fun j ↦ by simp [y]⟩
  rw [← show y (e_s ⟨x, hx⟩) + algebraMap K R_U (ε_U x) = x by simp [y]]
  exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ _)

private def constBiv (K : Type) [Field K] : BivBounded K →ₐ[K] LaurentSeries K where
  toFun S := S.1.constantCoeff
  map_one' := (by simp); map_mul' _ _ := (by simp); map_zero' := (by simp); map_add' _ _ := (by simp)
  commutes' c := PowerSeries.constantCoeff_C (algebraMap K (LaurentSeries K) c)

private lemma specMap_tensor_eq {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {f g : A ⊗[K] A →ₐ[K] B} (h : f = g) :
    (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of K)) =
      (Spec.map (CommRingCat.ofHom g.toRingHom)).asOver (Spec (CommRingCat.of K)) := by subst h; rfl

private lemma bivPullbackOfDiff {K : Type} [Field K] {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    {R_U R_V : Type} [CommRing R_U] [Algebra K R_U] [CommRing R_V] [Algebra K R_V]
    (ε_U : R_U →ₐ[K] K) (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G) [IsOpenImmersion ι_U.left]
    (hι_one : (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = toUnit _ ≫ η[G])
    {M : ℕ} (y : Fin M → R_U) (hy_zero : ∀ j : Fin M, ε_U (y j) = 0)
    (ι_V : (Spec (CommRingCat.of R_V)).asOver (Spec (CommRingCat.of K)) ⟶ G)
    (γ : (Spec (CommRingCat.of (LaurentSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ G)
    (γ_V : R_V →ₐ[K] LaurentSeries K) (hγ_V : (Spec.map (CommRingCat.ofHom γ_V.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V = γ)
    (f_diff : R_V ⊗[K] R_V) (hf_diff : tensorPairLift γ_V γ_V f_diff ≠ 0) (Φ_diff : R_U →ₐ[K] Localization.Away f_diff)
    (hΦ_diff : ∀ {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R_V →ₐ[K] B) (Ψ : Localization.Away f_diff →ₐ[K] B),
      (∀ z, Ψ (algebraMap _ _ z) = tensorPairLift α₁ α₂ z) →
      (Spec.map (CommRingCat.ofHom (Ψ.comp Φ_diff).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V) *
        ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V)⁻¹) :
    ∃ (h : BivBounded K) (_ : h.1.constantCoeff = 1) (q : Fin M → BivBounded K) (_ : ∀ j, (q j).1.constantCoeff = 0)
      (e : Fin M → ℕ) (num_diff : Fin M → R_V ⊗[K] R_V) (Φ_loc : R_U →ₐ[K] Localization.Away h),
      h = laurentCBounded K (tensorPairLift γ_V γ_V f_diff)⁻¹ *
        Algebra.TensorProduct.lift ((laurentShiftBounded K).comp γ_V) ((laurentCBounded K).comp γ_V) (fun _ _ ↦ Commute.all _ _) f_diff ∧
      (∀ j, Φ_diff (y j) = algebraMap _ (Localization.Away f_diff) (num_diff j) * (IsLocalization.Away.invSelf f_diff) ^ (e j)) ∧
      (∀ j, q j = (laurentCBounded K (tensorPairLift γ_V γ_V f_diff)⁻¹) ^ (e j) *
        Algebra.TensorProduct.lift ((laurentShiftBounded K).comp γ_V) ((laurentCBounded K).comp γ_V) (fun _ _ ↦ Commute.all _ _) (num_diff j)) ∧
      (∀ j, Φ_loc (y j) = algebraMap (BivBounded K) (Localization.Away h) (q j) * (IsLocalization.Away.invSelf h) ^ (e j)) ∧
      (∀ {E : Type} [Field E] [Algebra K E] (φ₁ ξ : PowerSeries E) (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0)
        (hξ0 : ξ.constantCoeff = 0) (hφ₂_ne : φ₁ * (1 + ξ) ≠ 0) (hh_ne : substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 h ≠ 0),
        let S_away := IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (IsUnit.mk0 _ hh_ne)
        (Spec.map (CommRingCat.ofHom (S_away.comp Φ_loc).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
          ((Spec.map (CommRingCat.ofHom (laurentSubst K E (φ₁ * (1 + ξ)) (by simp [hφ₁0]) hφ₂_ne).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ γ) *
          ((Spec.map (CommRingCat.ofHom (laurentSubst K E φ₁ hφ₁0 hφ₁_ne).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ γ)⁻¹) := by
  let c₀ : LaurentSeries K := tensorPairLift γ_V γ_V f_diff
  let f_biv : R_V ⊗[K] R_V →ₐ[K] BivBounded K := Algebra.TensorProduct.lift ((laurentShiftBounded K).comp γ_V) ((laurentCBounded K).comp γ_V) (fun _ _ ↦ Commute.all _ _)
  let h : BivBounded K := laurentCBounded K c₀⁻¹ * f_biv f_diff
  have hconst_biv (z : R_V ⊗[K] R_V) : constBiv K (f_biv z) = tensorPairLift γ_V γ_V z := by
    induction z using TensorProduct.inductionOn with
    | tmul r₁ r₂ =>
      change constBiv K (f_biv (r₁ ⊗ₜ[K] r₂)) = γ_V r₁ * γ_V r₂
      rw [Algebra.TensorProduct.lift_tmul, map_mul, AlgHom.comp_apply, AlgHom.comp_apply]
      exact congrArg₂ (· * ·) (laurentShift_constantCoeff (γ_V r₁)) (PowerSeries.constantCoeff_C (γ_V r₂))
    | add x y hx hy => simp [map_add, hx, hy]
  have hh0 : h.1.constantCoeff = 1 := by
    change constBiv K (laurentCBounded K c₀⁻¹ * f_biv f_diff) = 1
    rw [map_mul, show constBiv K (laurentCBounded K c₀⁻¹) = c₀⁻¹ from PowerSeries.constantCoeff_C _, hconst_biv]; exact inv_mul_cancel₀ hf_diff
  have hinv_f : algebraMap (R_V ⊗[K] R_V) (Localization.Away f_diff) f_diff * IsLocalization.Away.invSelf f_diff = 1 := by simp [IsLocalization.Away.invSelf, mul_comm]
  have hnum (j : Fin M) : ∃ num : R_V ⊗[K] R_V, ∃ exp : ℕ, Φ_diff (y j) = algebraMap _ (Localization.Away f_diff) num * (IsLocalization.Away.invSelf f_diff) ^ exp := by
    obtain ⟨⟨num, _, n, rfl⟩, hspec⟩ := IsLocalization.surj (Submonoid.powers f_diff) (Φ_diff (y j)); refine ⟨num, n, ?_⟩
    rw [← mul_one (Φ_diff (y j)), ← show algebraMap _ (Localization.Away f_diff) (f_diff ^ n) * (IsLocalization.Away.invSelf f_diff) ^ n = 1 by rw [map_pow, ← mul_pow, hinv_f, one_pow], ← mul_assoc, hspec]
  choose num_diff e hΦ_diff_y using hnum
  let q (j : Fin M) : BivBounded K := (laurentCBounded K c₀⁻¹) ^ (e j) * f_biv (num_diff j)
  have hinv_h : algebraMap (BivBounded K) (Localization.Away h) h * IsLocalization.Away.invSelf h = 1 := by simp [IsLocalization.Away.invSelf, mul_comm]
  let inv_f_in_h : Localization.Away h := algebraMap (BivBounded K) (Localization.Away h) (laurentCBounded K c₀⁻¹) * IsLocalization.Away.invSelf h
  let f_away : R_V ⊗[K] R_V →ₐ[K] Localization.Away h := (IsScalarTower.toAlgHom K (BivBounded K) (Localization.Away h)).comp f_biv
  have hmul_f_h : f_away f_diff * inv_f_in_h = 1 := by
    change algebraMap (BivBounded K) (Localization.Away h) (f_biv f_diff) * (algebraMap _ _ (laurentCBounded K c₀⁻¹) * _) = 1
    rw [← mul_assoc, ← map_mul, mul_comm (f_biv f_diff), hinv_h]
  let Λ : Localization.Away f_diff →ₐ[K] Localization.Away h := IsLocalization.Away.liftAlgHom (S := Localization.Away f_diff) f_diff (IsUnit.of_mul_eq_one inv_f_in_h hmul_f_h)
  let Φ_loc : R_U →ₐ[K] Localization.Away h := Λ.comp Φ_diff
  have hΛ_inv : Λ (IsLocalization.Away.invSelf f_diff) = inv_f_in_h := by
    have h1 := congrArg Λ hinv_f; rw [map_mul, map_one, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at h1
    change f_away f_diff * Λ (IsLocalization.Away.invSelf f_diff) = 1 at h1
    rw [← one_mul (Λ _), ← hmul_f_h, mul_right_comm, h1, one_mul]
  have hΦ_y : ∀ j : Fin M, Φ_loc (y j) = algebraMap (BivBounded K) (Localization.Away h) (q j) * (IsLocalization.Away.invSelf h) ^ (e j) := fun j ↦ by
    dsimp only [Φ_loc, AlgHom.comp_apply, q]; rw [hΦ_diff_y j, map_mul, map_pow, hΛ_inv, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change algebraMap (BivBounded K) (Localization.Away h) (f_biv (num_diff j)) * inv_f_in_h ^ e j = _; dsimp only [inv_f_in_h]; rw [map_mul, map_pow, mul_pow]; ring
  have hq0 : ∀ j : Fin M, (q j).1.constantCoeff = 0 := fun j ↦ by
    let Ψ_γ : Localization.Away f_diff →ₐ[K] LaurentSeries K := IsLocalization.Away.liftAlgHom (S := Localization.Away f_diff) f_diff (IsUnit.mk0 _ hf_diff)
    have hcomp_over : (Spec.map (CommRingCat.ofHom (Ψ_γ.comp Φ_diff).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        (Spec.map (CommRingCat.ofHom ((Algebra.ofId K (LaurentSeries K)).comp ε_U).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U := by
      rw [hΦ_diff γ_V γ_V Ψ_γ (fun z ↦ by rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl), hγ_V, mul_inv_cancel]
      have h1 : ((Spec.map (CommRingCat.ofHom (Algebra.ofId K (LaurentSeries K)).toRingHom)).asOver (Spec (CommRingCat.of K))) ≫
          toUnit ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K))) ≫ η[G] = (1 : _ ⟶ G) := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η[G]) (toUnit_unique _ _))
      rw [← h1, ← hι_one, ← Category.assoc]
      exact congrArg (· ≫ ι_U) (Over.OverMorphism.ext (by change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl))
    have : Mono ι_U := Over.mono_of_mono_left ι_U
    have hval := congrArg (· (y j)) (specMap_algHom_inj ((cancel_mono ι_U).mp hcomp_over))
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hy_zero j, map_zero, hΦ_diff_y j, map_mul, map_pow, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, away_lift_invSelf] at hval
    change constBiv K (q j) = 0; rw [map_mul, map_pow, show constBiv K (laurentCBounded K c₀⁻¹) = c₀⁻¹ from PowerSeries.constantCoeff_C _, hconst_biv, mul_comm]; exact hval
  refine ⟨h, hh0, q, hq0, e, num_diff, Φ_loc, rfl, hΦ_diff_y, fun _ ↦ rfl, hΦ_y, fun {E} _ _ φ₁ ξ hφ₁0 hφ₁_ne hξ0 hφ₂_ne hh_ne ↦ ?_⟩
  let S_away := IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (IsUnit.mk0 _ hh_ne)
  let α₁ := (laurentSubst K E (φ₁ * (1 + ξ)) (by simp [hφ₁0]) hφ₂_ne).comp γ_V; let α₂ := (laurentSubst K E φ₁ hφ₁0 hφ₁_ne).comp γ_V
  have hΨ_lift (z : R_V ⊗[K] R_V) : (S_away.comp Λ) (algebraMap _ _ z) = tensorPairLift α₁ α₂ z := by
    have hΛz : Λ (algebraMap _ _ z) = algebraMap (BivBounded K) (Localization.Away h) (f_biv z) := by
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
    have hSz : S_away (algebraMap (BivBounded K) (Localization.Away h) (f_biv z)) = substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 (f_biv z) := by
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
    rw [AlgHom.comp_apply, hΛz, hSz]; clear hΛz hSz
    induction z using TensorProduct.inductionOn with
    | tmul r₁ r₂ =>
      simp only [f_biv, Algebra.TensorProduct.lift_tmul, tensorPairLift_tmul, α₁, α₂, AlgHom.comp_apply, map_mul]
      rw [substBiv_laurentShiftBounded, substBiv_laurentCBounded]
    | add x y hx hy => simp [map_add, hx, hy]
  have hfac (ψ : LaurentSeries K →ₐ[K] LaurentSeries E) : (Spec.map (CommRingCat.ofHom (ψ.comp γ_V).toRingHom)).asOver (Spec (CommRingCat.of K)) =
      (Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ (Spec.map (CommRingCat.ofHom γ_V.toRingHom)).asOver (Spec (CommRingCat.of K)) := by
    ext1; change Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  change (Spec.map (CommRingCat.ofHom ((S_away.comp Λ).comp Φ_diff).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = _
  rw [hΦ_diff α₁ α₂ (S_away.comp Λ) hΨ_lift, ← hγ_V, hfac, hfac, Category.assoc, Category.assoc]

end Helpers

/-- Extracts the full geometric and bivariate-series setup (`NewtonSlopeSetup`) for Brion's Lemma 4.3.1. -/
theorem exists_newtonSlope_setup {K : Type} [Field K] [IsAlgClosed K]
    (G : Over (Spec (CommRingCat.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [IsSeparated G.hom] (hnp : ¬ IsProper G.hom) : Nonempty (NewtonSlopeSetup K G) := by
  have : GeometricallyIntegral G.hom := TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral G.hom
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  obtain ⟨f_γ, hf_γ_over, hf_γ_nonext⟩ := @exists_nonextending_laurentSeries_of_not_isProper K _ _ G.left ⟨G.hom⟩ _ ‹_› ‹_› ‹_› hnp
  let γ : (Spec (CommRingCat.of (LaurentSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ G :=
    Over.homMk f_γ (by change f_γ ≫ G.hom = Spec.algebraMap K (LaurentSeries K); exact hf_γ_over)
  have hγ_nonext : ¬ ∃ g : (Spec (CommRingCat.of (PowerSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ G,
      (Spec.map (CommRingCat.ofHom (ofPowerSeriesAlgHom K K).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ g = γ :=
    fun ⟨g, hg⟩ ↦ hf_γ_nonext ⟨g.left, congrArg Over.Hom.left hg⟩
  let pt_id : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ⟶ G := toUnit _ ≫ η[G]
  obtain ⟨_, ⟨U, hU, rfl⟩, hx_id, -⟩ := G.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt_id.left (⊥ : PrimeSpectrum (CommRingCat.of K)))) isOpen_univ
  have hUa : IsAffineOpen U := hU; let R_U : Type := Γ(G.left, U); let : Algebra K R_U := Scheme.Hom.sectionsAlgebra G.hom U
  let ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G := Over.homMk hUa.fromSpec (Scheme.Hom.fromSpec_toSpec G.hom hUa)
  obtain ⟨hιU_open, hftU, ε_U, hι_one⟩ := chartOfAffineOpen G pt_id U hUa hx_id ι_U rfl
  have hsmU : Algebra.Smooth K R_U := RingHom.smooth_algebraMap.mp (by
    rw [Scheme.Hom.algebraMap_sections G.hom U, CommRingCat.hom_comp]
    exact (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (.of K)).inv.hom)
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.bijective).comp (G.hom.smooth_appLE (isAffineOpen_top _) hUa le_top))
  obtain ⟨M, y, hy_gen, hy_zero⟩ := exists_zero_const_generators ε_U
  let φ_mul : (Spec (CommRingCat.of (R_U ⊗[K] R_U))).asOver (Spec (CommRingCat.of K)) ⟶ G := (tensorOverIso K R_U).inv ≫ (ι_U ⊗ₘ ι_U) ≫ μ[G]
  have hmul_pt : ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift ε_U ε_U (fun _ _ ↦ Commute.all _ _)).toRingHom)).asOver
      (Spec (CommRingCat.of K)) ≫ φ_mul).left (⊥ : PrimeSpectrum (CommRingCat.of K)) ∈ ι_U.left.opensRange := by
    have heq : (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift ε_U ε_U (fun _ _ ↦ Commute.all _ _)).toRingHom)).asOver
        (Spec (CommRingCat.of K)) ≫ φ_mul = pt_id := by
      rw [specMap_tensor_eq (Algebra.TensorProduct.ext' fun _ _ ↦ by simp :
        Algebra.TensorProduct.lift ε_U ε_U (fun _ _ ↦ Commute.all _ _) = tensorPairLift ε_U ε_U)]
      change (Spec.map (CommRingCat.ofHom (tensorPairLift ε_U ε_U).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫
        ((tensorOverIso K R_U).inv ≫ (ι_U ⊗ₘ ι_U) ≫ μ[G]) = pt_id
      rw [comp_tensorOverIso_mul, hι_one]; exact mul_one (1 : _ ⟶ G)
    rw [heq, ← SetLike.mem_coe, Scheme.Hom.coe_opensRange]; change pt_id.left (⊥ : PrimeSpectrum (CommRingCat.of K)) ∈ Set.range hUa.fromSpec
    rw [← Scheme.Hom.coe_opensRange, hUa.opensRange_fromSpec]; exact hx_id
  obtain ⟨d_mul, hd_mul, μ_loc, hμ_fac⟩ := exists_away_factor ι_U (Algebra.TensorProduct.lift ε_U ε_U (fun _ _ ↦ Commute.all _ _)) φ_mul hmul_pt
  have hμ_mul : ∀ {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R_U →ₐ[K] B) (Φ : Localization.Away d_mul →ₐ[K] B),
      (∀ z, Φ (algebraMap _ _ z) = Algebra.TensorProduct.lift α₁ α₂ (fun _ _ ↦ Commute.all _ _) z) →
      (Spec.map (CommRingCat.ofHom (Φ.comp μ_loc).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) *
        ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) := fun α₁ α₂ Φ hΦ ↦ by
    rw [hμ_fac (Algebra.TensorProduct.lift α₁ α₂ (fun _ _ ↦ Commute.all _ _)) Φ hΦ,
      specMap_tensor_eq (Algebra.TensorProduct.ext' fun _ _ ↦ by simp :
        Algebra.TensorProduct.lift α₁ α₂ (fun _ _ ↦ Commute.all _ _) = tensorPairLift α₁ α₂)]
    exact comp_tensorOverIso_mul ι_U α₁ α₂
  obtain ⟨_, ⟨V, hV, rfl⟩, hx_γ, -⟩ := G.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (γ.left (⊥ : PrimeSpectrum (CommRingCat.of (LaurentSeries K))))) isOpen_univ
  have hVa : IsAffineOpen V := hV; let R_V : Type := Γ(G.left, V); let : Algebra K R_V := Scheme.Hom.sectionsAlgebra G.hom V
  let ι_V : (Spec (CommRingCat.of R_V)).asOver (Spec (CommRingCat.of K)) ⟶ G := Over.homMk hVa.fromSpec (Scheme.Hom.fromSpec_toSpec G.hom hVa)
  obtain ⟨hιV_open, -, γ_V, hγ_V⟩ := chartOfAffineOpen G γ V hVa hx_γ ι_V rfl
  let φ_diff : (Spec (CommRingCat.of (R_V ⊗[K] R_V))).asOver (Spec (CommRingCat.of K)) ⟶ G :=
    (tensorOverIso K R_V).inv ≫ ((fst _ _ ≫ ι_V) * (snd _ _ ≫ ι_V)⁻¹)
  have hdiff_pt : ((Spec.map (CommRingCat.ofHom (tensorPairLift γ_V γ_V).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ φ_diff).left
      (⊥ : PrimeSpectrum (CommRingCat.of (LaurentSeries K))) ∈ ι_U.left.opensRange := by
    let π_L := (Spec.map (CommRingCat.ofHom (Algebra.ofId K (LaurentSeries K)).toRingHom)).asOver (Spec (CommRingCat.of K))
    have heq : (Spec.map (CommRingCat.ofHom (tensorPairLift γ_V γ_V).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ φ_diff = π_L ≫ pt_id := by
      rw [comp_tensorOverIso_diff ι_V γ_V γ_V, hγ_V, mul_inv_cancel]
      exact (congrArg (· ≫ η[G]) (toUnit_unique _ _)).trans (Category.assoc _ _ _)
    rw [heq, ← SetLike.mem_coe, Scheme.Hom.coe_opensRange]; change pt_id.left _ ∈ Set.range hUa.fromSpec
    rw [← Scheme.Hom.coe_opensRange, hUa.opensRange_fromSpec]
    have : ∀ z : PrimeSpectrum (CommRingCat.of K), pt_id.left z ∈ U := fun z ↦ by rw [@Subsingleton.elim (PrimeSpectrum (CommRingCat.of K)) _ z ⊥]; exact hx_id
    exact this _
  obtain ⟨f_diff, hf_diff, Φ_diff, hΦ_diff_fac⟩ := exists_away_factor ι_U (tensorPairLift γ_V γ_V) φ_diff hdiff_pt
  have hΦ_diff : ∀ {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R_V →ₐ[K] B) (Ψ : Localization.Away f_diff →ₐ[K] B),
      (∀ z, Ψ (algebraMap _ _ z) = tensorPairLift α₁ α₂ z) →
      (Spec.map (CommRingCat.ofHom (Ψ.comp Φ_diff).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V) *
        ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V)⁻¹ := fun α₁ α₂ Ψ hΨ ↦ by
    rw [hΦ_diff_fac (tensorPairLift α₁ α₂) Ψ hΨ]; exact comp_tensorOverIso_diff ι_V α₁ α₂
  obtain ⟨h, hh0, q, hq0, e, num_diff, Φ_loc, hh_def, hΦ_diff_y, hq_def, hΦ_y, hΦ_mul⟩ :=
    bivPullbackOfDiff ε_U ι_U hι_one y hy_zero ι_V γ γ_V hγ_V f_diff hf_diff Φ_diff hΦ_diff
  exact ⟨⟨γ, hγ_nonext, R_U, ε_U, ι_U, hι_one, M, y, hy_gen, hy_zero, d_mul, hd_mul, μ_loc, hμ_mul, R_V, ι_V, γ_V, hγ_V,
    f_diff, hf_diff, Φ_diff, hΦ_diff, h, hh0, q, hq0, e, num_diff, Φ_loc, hh_def, hΦ_diff_y, hq_def, hΦ_y, hΦ_mul⟩⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley