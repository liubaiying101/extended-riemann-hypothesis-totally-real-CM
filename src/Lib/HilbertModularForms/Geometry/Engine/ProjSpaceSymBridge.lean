module

public import Lib.General.Geometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Projective-Space / Symmetric-Algebra Bridge (`New.ProjSpace ⨯ Spec R ≅ Proj (Sym_R)`)

Connects `New.ProjSpace T` (`Proj ℤ[X_t]`) to TauCeti's `Proj (Sym_R (T →₀ R))` and
`Scheme.IsProjectiveOver R`, providing:
1. Graded base-change isomorphism `ProjSpace T ⨯ Spec R ≅ Proj (MvPolynomial.homogeneousSubmodule T R)`.
2. Closed immersions into `Proj (Sym_R (T →₀ R))` for closed subschemes of `ProjSpace T ⨯ Spec R`.
3. Ampleness of `j^* 𝒪(1)` and local Noetherianity for schemes projective over a Noetherian ring `R`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MvPolynomial New
  TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

theorem mvPolynomial_baseChange_gradedEquiv (R T : Type) [CommRing R] :
    ∃ e : (R ⊗[ℤ] MvPolynomial T ℤ) ≃ₐ[R] MvPolynomial T R,
      (∀ t : T, e (1 ⊗ₜ[ℤ] MvPolynomial.X t) = MvPolynomial.X t) ∧
      (∀ n : ℕ, ∀ x, x ∈ (MvPolynomial.homogeneousSubmodule T ℤ n).baseChange R ↔
        e x ∈ MvPolynomial.homogeneousSubmodule T R n) := by
  let e : (R ⊗[ℤ] MvPolynomial T ℤ) ≃ₐ[R] MvPolynomial T R :=
    MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R
  refine ⟨e, fun t ↦ ?_, fun n x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [← MvPolynomial.algebraTensorAlgEquiv_symm_X ℤ R t]
    exact e.apply_symm_apply _
  · have hle : (MvPolynomial.homogeneousSubmodule T ℤ n).baseChange R ≤
        (MvPolynomial.homogeneousSubmodule T R n).comap e.toLinearMap := by
      rw [Submodule.baseChange_le_iff_le_comap]
      intro p hp
      change e (1 ⊗ₜ[ℤ] p) ∈ MvPolynomial.homogeneousSubmodule T R n
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.IsHomogeneous.map hp (algebraMap ℤ R)
    exact hle hx
  · have hbwd : ∀ y : MvPolynomial T R, y.IsHomogeneous n →
        e.symm y ∈ (MvPolynomial.homogeneousSubmodule T ℤ n).baseChange R := by
      intro y hy
      induction hy using MvPolynomial.IsWeightedHomogeneous.induction_on with
      | zero => simp
      | add _ _ _ _ hp hq =>
        simpa only [map_add] using Submodule.add_mem _ hp hq
      | monomial d r hr =>
        rw [MvPolynomial.algebraTensorAlgEquiv_symm_monomial]
        refine Submodule.tmul_mem_baseChange_of_mem r ?_
        rw [MvPolynomial.mem_homogeneousSubmodule]
        refine MvPolynomial.isHomogeneous_monomial 1 ?_
        rw [Finsupp.degree_eq_weight_one]
        exact hr
    simpa [e.symm_apply_apply] using hbwd (e x) hx

theorem nonempty_projSpace_prod_spec_iso_projMvPoly (R T : Type) [CommRing R] :
    ∃ e : ProjSpace T ⨯ Spec (.of R) ≅ Proj (MvPolynomial.homogeneousSubmodule T R),
      e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) = prod.snd := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule.{0} T ℤ
  have hpb : IsPullback (prod.fst : ProjSpace T ⨯ Spec (.of R) ⟶ _) prod.snd
      (Proj.toSpecCoeff 𝒜) (Spec.map (CommRingCat.ofHom (algebraMap ℤ R))) := by
    have h := IsPullback.of_is_product' (prodIsProd (ProjSpace T) (Spec (.of R))) specZIsTerminal
    rwa [specZIsTerminal.hom_ext (specZIsTerminal.from (ProjSpace T)) (Proj.toSpecCoeff 𝒜),
      specZIsTerminal.hom_ext (specZIsTerminal.from (Spec (.of R)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ R)))] at h
  obtain ⟨eqv, _, heqv⟩ := mvPolynomial_baseChange_gradedEquiv R T
  let f : (fun n ↦ (𝒜 n).baseChange R) →+*ᵍ MvPolynomial.homogeneousSubmodule T R :=
    { toRingHom := eqv.toRingHom
      map_mem := fun hx ↦ (heqv _ _).mp hx }
  let g : MvPolynomial.homogeneousSubmodule T R →+*ᵍ (fun n ↦ (𝒜 n).baseChange R) :=
    { toRingHom := eqv.symm.toRingHom
      map_mem := fun hy ↦ (heqv _ _).mpr (by simpa using hy) }
  have hfg : Function.RightInverse f g := fun x ↦ eqv.symm_apply_apply x
  have hgf : Function.LeftInverse f g := fun y ↦ eqv.apply_symm_apply y
  let isoProj : Proj (fun n ↦ (𝒜 n).baseChange R) ≅ Proj (MvPolynomial.homogeneousSubmodule T R) :=
    Proj.mapIso g f hfg hgf
  refine ⟨hpb.isoPullback ≪≫ (Proj.baseChangeIso 𝒜 R).symm ≪≫ isoProj, ?_⟩
  have hmap : isoProj.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) =
      Proj.toSpecCoeff (fun n ↦ (𝒜 n).baseChange R) := by
    change (Proj.mapIso g f hfg hgf).hom ≫ _ = _
    rw [Proj.mapIso_hom g f hfg hgf]
    exact Proj.map_toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) g _ fun r ↦ Subtype.ext <|
      eqv.symm.commutes r
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, hmap,
    ← Proj.baseChangeIso_hom_snd 𝒜 R, Iso.symm_hom, Iso.inv_hom_id_assoc, hpb.isoPullback_hom_snd]

theorem exists_closedImmersion_projSym_of_closed_in_projSpace_prod
    (R T : Type) [CommRing R] [Finite T] {Y : Scheme.{0}}
    (i : Y ⟶ ProjSpace T ⨯ Spec (.of R)) [IsClosedImmersion i] :
    ∃ j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)),
      IsClosedImmersion j ∧
      j ≫ TauCeti.SymmetricAlgebra.projToSpec R (T →₀ R) = i ≫ prod.snd := by
  obtain ⟨e, he⟩ := nonempty_projSpace_prod_spec_iso_projMvPoly R T
  refine ⟨i ≫ e.hom ≫ Proj.polynomialProjectiveEmbedding R T, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, Proj.polynomialProjectiveEmbedding_projToSpec, he]

theorem isProjectiveOver_of_closed_in_projSpace_prod (R T : Type) [CommRing R] [Finite T]
    {Y : Scheme.{0}} [Y.Over (Spec (.of R))]
    (i : Y ⟶ ProjSpace T ⨯ Spec (.of R)) [IsClosedImmersion i]
    (hi : i ≫ prod.snd = Y ↘ Spec (.of R)) :
    Y.IsProjectiveOver R := by
  obtain ⟨j, hj_closed, hj_spec⟩ := exists_closedImmersion_projSym_of_closed_in_projSpace_prod R T i
  exact ⟨⟨T →₀ R, inferInstance, inferInstance, Module.Finite.finsupp, j, hj_closed,
    ⟨by simpa [TauCeti.SymmetricAlgebra.over_eq_projToSpec] using hj_spec.trans hi⟩⟩⟩

theorem isAmple_pullback_twistingSheaf_of_closedImmersion (R M : Type) [CommRing R]
    [AddCommMonoid M] [Module R M] [Module.Finite R M] {Y : Scheme.{0}}
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) [IsClosedImmersion j] :
    (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1,
        inferInstance⟩)).IsAmple := by
  simpa [LineBundleClass.pullback_mk] using
    (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R M Nat.one_pos).pullback j

theorem isLocallyNoetherian_of_isProjectiveOver (R : Type) [CommRing R] [IsNoetherianRing R]
    {Y : Scheme.{0}} [Y.Over (Spec (.of R))] [Y.IsProjectiveOver R] :
    IsLocallyNoetherian Y :=
  LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of R))

end Lib.HilbertModularForms.Geometry.Engine
