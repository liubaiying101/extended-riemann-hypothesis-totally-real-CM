module

public import Lib.BrumerStark.Statement.OddTarget
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.RitterWeiss.MinusRing
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Minus Part of `X_{H,Σ}` versus the Place Lattice (DK §6.2)

Defines `decompAugIdeal` and `placeQuotientModule`, and proves that over `R = ℤ_ℓ[G]⁻` (`ℓ` odd)
the base change of the degree-zero places `X_{H,Σ}` agrees with that of the full place lattice
(`baseChange_degreeZero_equiv_placeLattice`), since `R ⊗_{ℤ[G]} ℤ = 0`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- The ideal `(g - 1 : g ∈ G_w)` of `R = ℤ_ℓ[G]⁻` attached to the decomposition group of a finite
place `w` of `H`. -/
def decompAugIdeal (w : HeightOneSpectrum (𝓞 H)) : Ideal (ellMinusGroupRing F H ℓ) :=
  Ideal.span (Set.range fun g : MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal ↦
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
      (MonoidAlgebra.single (g : H ≃ₐ[F] H) (1 : ℤ)) - 1)

/-- The quotient `R / (g - 1 : g ∈ G_w)` representing the `v`-summand of `(X_{H,Σ})_ℓ⁻`. -/
abbrev placeQuotientModule (w : HeightOneSpectrum (𝓞 H)) : Type :=
  ellMinusGroupRing F H ℓ ⧸ decompAugIdeal ℓ F H w

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H]
  [IsAbelianGalois F H] in
lemma smul_single_asModuleEquiv_symm {X : Type*} [MulAction (H ≃ₐ[F] H) X]
    (g : H ≃ₐ[F] H) (x : X) :
    (MonoidAlgebra.single g (1 : ℤ)) •
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H) X).asModuleEquiv.symm
          (MonoidAlgebra.single x (1 : ℤ)) =
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H) X).asModuleEquiv.symm
        (MonoidAlgebra.single (g • x) (1 : ℤ)) := by
  apply (Representation.ofMulAction ℤ (H ≃ₐ[F] H) X).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    Representation.ofMulAction_single]

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H]
  [IsAbelianGalois F H] in
lemma ofMulAction_ext {X M : Type*} [MulAction (H ≃ₐ[F] H) X] [AddCommGroup M]
    (φ ψ : (Representation.ofMulAction ℤ (H ≃ₐ[F] H) X).asModule →+ M)
    (h : ∀ x : X,
      φ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) X).asModuleEquiv.symm
        (MonoidAlgebra.single x (1 : ℤ))) =
      ψ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) X).asModuleEquiv.symm
        (MonoidAlgebra.single x (1 : ℤ)))) : φ = ψ := by
  refine AddMonoidHom.ext fun m ↦ ?_
  obtain ⟨f, rfl⟩ := (Representation.ofMulAction ℤ (H ≃ₐ[F] H) X).asModuleEquiv.symm.surjective m
  induction f using MonoidAlgebra.induction_linear with
  | zero => rw [LinearEquiv.map_zero, map_zero, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x c =>
    have hc : c • MonoidAlgebra.single x (1 : ℤ) = MonoidAlgebra.single x c := by simp
    rw [← hc, map_zsmul, map_zsmul, map_zsmul, h x]

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H]
  [IsAbelianGalois F H] in
lemma map_smul_monoidAlgebra {G : Type*} [Monoid G] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module (MonoidAlgebra ℤ G) M₁]
    [AddCommGroup M₂] [Module (MonoidAlgebra ℤ G) M₂]
    (φ : M₁ →ₗ[ℤ] M₂)
    (hφ : ∀ (g : G) (m : M₁), φ (MonoidAlgebra.single g (1 : ℤ) • m) =
      MonoidAlgebra.single g (1 : ℤ) • φ m)
    (r : MonoidAlgebra ℤ G) (m : M₁) : φ (r • m) = r • φ m := by
  induction r using MonoidAlgebra.induction_on with
  | of g => simpa using hφ g m
  | add r₁ r₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
  | smul c r hr => simp only [smul_assoc, map_zsmul, hr]

lemma eq_of_two_smul_eq (hℓ_odd : ℓ ≠ 2) {M : Type*} [AddCommGroup M]
    [Module (ellMinusGroupRing F H ℓ) M] {x y : M}
    (h : (2 : ellMinusGroupRing F H ℓ) • x = (2 : ellMinusGroupRing F H ℓ) • y) : x = y := by
  obtain ⟨u, hu⟩ := isUnit_two_ellMinusGroupRing ℓ F H hℓ_odd
  have h' : u • x = u • y := by simpa [Units.smul_def, hu] using h
  rw [← inv_smul_smul u x, ← inv_smul_smul u y, h']

lemma subsingleton_tensor_of_cmConj_fix (hℓ_odd : ℓ ≠ 2)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) M]
    (hm : ∀ m : M, (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) • m = m) :
    Subsingleton (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] M) := by
  refine ⟨fun a b ↦ eq_of_two_smul_eq ℓ F H hℓ_odd ?_⟩
  suffices ∀ z : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] M,
      (2 : ellMinusGroupRing F H ℓ) • z = 0 by rw [this a, this b]
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r m =>
    have hneg : r ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m =
        -(r ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m) := by
      calc r ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m
          = r ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
              (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • m) := by rw [hm]
        _ = (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • r) ⊗ₜ m :=
              (TensorProduct.smul_tmul _ r m).symm
        _ = (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
              (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) * r) ⊗ₜ m := by
              rw [Algebra.smul_def]
        _ = ((-1 : ellMinusGroupRing F H ℓ) * r) ⊗ₜ m := by
              rw [algebraMap_cmConjAut_ellMinusGroupRing]
        _ = -(r ⊗ₜ m) := by rw [neg_mul, one_mul, TensorProduct.neg_tmul]
    rw [two_smul]
    conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel _
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

omit [IsAbelianGalois F H] in
lemma cmConjAut_smul_infPlace (w : infPlacesAbove F H Finset.univ) :
    cmConjAut F H • w = w := by
  refine Subtype.ext ?_
  ext x
  change (cmConjAut F H • w.1) x = w.1 x
  have hinv : (cmConjAut F H).symm x = cmConjAut F H x :=
    (AlgEquiv.symm_apply_eq _).2 (AlgEquiv.congr_fun (cmConjAut_mul_self F H) x).symm
  rw [InfinitePlace.smul_apply, hinv]
  exact NumberField.IsCMField.infinitePlace_complexConj H w.1 x

lemma baseChange_degreeZero_equiv_placeLattice (hℓ_odd : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ e : (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        degreeZeroPlacesModule F H Finset.univ S) ≃ₗ[ellMinusGroupRing F H ℓ]
        (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
          placeLatticeModule F H Finset.univ S),
      ∀ x : degreeZeroPlacesModule F H Finset.univ S,
        e ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ x) =
          (1 : ellMinusGroupRing F H ℓ) ⊗ₜ
            ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
              (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm
                ((Representation.asModuleEquiv _ x :
                  (TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H)
                    (PlacesAbove F H Finset.univ S)).toSubmodule) :
                  MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S))) := by
  let eDeg := (TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H)
    (PlacesAbove F H Finset.univ S)).toRepresentation.asModuleEquiv
  let eSum := (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
    (PlacesAbove F H Finset.univ S)).asModuleEquiv
  let eTriv := (Representation.trivial ℤ (H ≃ₐ[F] H) ℤ).asModuleEquiv
  let fZ : degreeZeroPlacesModule F H Finset.univ S →ₗ[ℤ]
      placeLatticeModule F H Finset.univ S :=
    eSum.symm.toLinearMap.comp ((Submodule.subtype _).comp eDeg.toLinearMap)
  let f : degreeZeroPlacesModule F H Finset.univ S →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      placeLatticeModule F H Finset.univ S :=
    { fZ with
      map_smul' := map_smul_monoidAlgebra fZ fun σ x ↦ by
        apply eSum.injective
        change ((eDeg (MonoidAlgebra.single σ (1 : ℤ) • x)).1) =
          eSum (MonoidAlgebra.single σ (1 : ℤ) • eSum.symm ((eDeg x).1))
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
          Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
          LinearEquiv.apply_symm_apply]
        rfl }
  let gZ : placeLatticeModule F H Finset.univ S →ₗ[ℤ]
      (Representation.trivial ℤ (H ≃ₐ[F] H) ℤ).asModule :=
    eTriv.symm.toLinearMap.comp
      ((MonoidAlgebra.basis (PlacesAbove F H Finset.univ S) ℤ).sumCoords.comp eSum.toLinearMap)
  let g : placeLatticeModule F H Finset.univ S →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (Representation.trivial ℤ (H ≃ₐ[F] H) ℤ).asModule :=
    { gZ with
      map_smul' := map_smul_monoidAlgebra gZ fun σ y ↦ by
        apply eTriv.injective
        change (MonoidAlgebra.basis (PlacesAbove F H Finset.univ S) ℤ).sumCoords
            (eSum (MonoidAlgebra.single σ (1 : ℤ) • y)) =
          eTriv (MonoidAlgebra.single σ (1 : ℤ) • eTriv.symm
            ((MonoidAlgebra.basis (PlacesAbove F H Finset.univ S) ℤ).sumCoords (eSum y)))
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
          Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
          LinearEquiv.apply_symm_apply]
        exact TauCeti.sumCoords_basis_ofMulAction ℤ (H ≃ₐ[F] H) _ σ (eSum y) }
  have hf_inj : Function.Injective f :=
    eSum.symm.injective.comp (Subtype.val_injective.comp eDeg.injective)
  have hg_surj : Function.Surjective g := fun z ↦ by
    let x₀ : PlacesAbove F H Finset.univ S :=
      .inl ⟨Classical.arbitrary (InfinitePlace H), Finset.mem_univ _⟩
    refine ⟨eSum.symm (MonoidAlgebra.single x₀ (eTriv z)), eTriv.injective ?_⟩
    change (MonoidAlgebra.basis (PlacesAbove F H Finset.univ S) ℤ).sumCoords
        (eSum (eSum.symm (MonoidAlgebra.single x₀ (eTriv z)))) = eTriv z
    rw [LinearEquiv.apply_symm_apply]
    simp [MonoidAlgebra.basis_repr]
  have hfg_ex : Function.Exact f g := fun y ↦ by
    change gZ y = 0 ↔ ∃ x, fZ x = y
    have hg0 : gZ y = 0 ↔
        (MonoidAlgebra.basis (PlacesAbove F H Finset.univ S) ℤ).sumCoords (eSum y) = 0 :=
      eTriv.symm.map_eq_zero_iff
    rw [hg0, ← TauCeti.mem_augmentationSubrepresentation_iff (k := ℤ) (G := H ≃ₐ[F] H)
      (X := PlacesAbove F H Finset.univ S)]
    constructor
    · intro hy
      refine ⟨eDeg.symm ⟨eSum y, hy⟩, eSum.injective ?_⟩
      change (eDeg (eDeg.symm ⟨eSum y, hy⟩)).1 = eSum y
      rw [LinearEquiv.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      change eSum (eSum.symm ((eDeg x).1)) ∈ _
      rw [LinearEquiv.apply_symm_apply]
      exact (eDeg x).2
  have : Module.Flat (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) :=
    flat_ellMinusGroupRing ℓ F H hℓ_odd
  have hfR_inj : Function.Injective (f.baseChange (ellMinusGroupRing F H ℓ)) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf_inj
  have : Subsingleton (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (Representation.trivial ℤ (H ≃ₐ[F] H) ℤ).asModule) :=
    subsingleton_tensor_of_cmConj_fix ℓ F H hℓ_odd fun m ↦ by
      apply eTriv.injective
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]
      rfl
  have hfgR_ex := lTensor_exact (ellMinusGroupRing F H ℓ) hfg_ex hg_surj
  have hfR_surj : Function.Surjective (f.baseChange (ellMinusGroupRing F H ℓ)) :=
    fun y ↦ (hfgR_ex y).mp (Subsingleton.elim _ 0)
  exact ⟨LinearEquiv.ofBijective (f.baseChange (ellMinusGroupRing F H ℓ)) ⟨hfR_inj, hfR_surj⟩,
    fun _ ↦ rfl⟩

end Lib.BrumerStark.RitterWeiss
