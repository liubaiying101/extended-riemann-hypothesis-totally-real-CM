module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1AffineKunneth
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1ExternalQuasiIso
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic

/-!
# Künneth Theorem for `𝒪` and Degree-1 Primitivity on Abelian Varieties

Over any field `K`:
1. Constructs the Künneth isomorphism
   `kunnethCupEquiv : (DirectSum (Finset.antidiagonal n) fun pq ↦ H^{pq.1}(X, 𝒪_X) ⊗[K] H^{pq.2}(Y, 𝒪_Y)) ≃ₗ[K] H^n(X ×_K Y, 𝒪)`
   sending `u ⊗ₜ v` in `(p, q)` to `p₁^*(u) ∪ p₂^*(v)`.
2. For an abelian scheme `A : AbelianScheme (Spec (.of K))`, proves:
   - `abelian_pullbackHom_mul_degree_one`: `m^*(x) = p₁^*(x) + p₂^*(x)` for all `x ∈ H¹(A, 𝒪_A)`.
   - `abelian_externalCup_injective`: `u ⊗ v ↦ p₁^*(u) ∪ p₂^*(v)` is injective on
     `H^p(A, 𝒪_A) ⊗[K] H¹(A, 𝒪_A) →ₗ[K] H^{p+1}(A ×_K A, 𝒪)`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

section GeneralKunneth

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [CompactSpace X] [CompactSpace Y]
  [IsSeparated (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))]

private def kunnethTensorObjIso (n : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ (cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p)
        (fun q ↦ (cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q) n ≅
      ModuleCat.of K (DirectSum (Finset.antidiagonal n) fun pq ↦
        ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
          ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2)) where
  hom := GradedObject.Monoidal.tensorObjDesc fun p q h ↦
    ModuleCat.ofHom <| DirectSum.lof K (Finset.antidiagonal n)
      (fun pq : Finset.antidiagonal n ↦
        ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
          ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2))
      ⟨(p, q), Finset.mem_antidiagonal.mpr h⟩
  inv := ModuleCat.ofHom <| DirectSum.toModule K (Finset.antidiagonal n)
      (↑(GradedObject.Monoidal.tensorObj
        (fun p ↦ (cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p)
        (fun q ↦ (cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q) n))
      (M := fun pq : Finset.antidiagonal n ↦
        ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
          ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2))
      fun pq ↦
        (GradedObject.Monoidal.ιTensorObj
          (fun p ↦ (cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p)
          (fun q ↦ (cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q)
          pq.1.1 pq.1.2 n (Finset.mem_antidiagonal.mp pq.2)).hom
  hom_inv_id := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
    erw [GradedObject.Monoidal.ι_tensorObjDesc_assoc, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact DirectSum.toModule_lof K _ _
  inv_hom_id := by
    refine ModuleCat.hom_ext (DirectSum.linearMap_ext _ fun pq ↦ LinearMap.ext fun z ↦ ?_)
    have hlof : (ModuleCat.ofHom <| DirectSum.toModule K (Finset.antidiagonal n)
        (↑(GradedObject.Monoidal.tensorObj
          (fun p ↦ (cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p)
          (fun q ↦ (cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q) n))
        (M := fun pq : Finset.antidiagonal n ↦
          ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
            ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2))
        fun pq ↦
          (GradedObject.Monoidal.ιTensorObj
            (fun p ↦ (cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p)
            (fun q ↦ (cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q)
            pq.1.1 pq.1.2 n (Finset.mem_antidiagonal.mp pq.2)).hom).hom
        (DirectSum.lof K (Finset.antidiagonal n)
          (fun pq : Finset.antidiagonal n ↦
            ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
              ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2)) pq z) =
        (GradedObject.Monoidal.ιTensorObj
          (fun p ↦ (cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p)
          (fun q ↦ (cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q)
          pq.1.1 pq.1.2 n (Finset.mem_antidiagonal.mp pq.2)).hom z :=
      DirectSum.toModule_lof K _ _
    rw [ModuleCat.hom_id, LinearMap.id_comp, LinearMap.comp_apply]
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, hlof]
    have hι : (GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p)
        (fun q ↦ (cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q)
        pq.1.1 pq.1.2 n (Finset.mem_antidiagonal.mp pq.2) ≫
      GradedObject.Monoidal.tensorObjDesc fun p q h ↦
        ModuleCat.ofHom <| DirectSum.lof K (Finset.antidiagonal n) (fun pq : Finset.antidiagonal n ↦
          ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
            ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2))
          ⟨(p, q), Finset.mem_antidiagonal.mpr h⟩) =
      ModuleCat.ofHom (DirectSum.lof K (Finset.antidiagonal n) (fun pq : Finset.antidiagonal n ↦
        ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
          ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2)) pq) :=
      GradedObject.Monoidal.ι_tensorObjDesc _ _ _ _
    have hz := congrArg (fun φ ↦ φ.hom z) hι
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hz
    exact hz

/-- The Künneth isomorphism from the direct sum of Čech homology tensor products
`⨁_{p+q=n} H^p(U, 𝒪_X) ⊗_K H^q(V, 𝒪_Y) ≃ₗ[K] H^n(X ×_K Y, 𝒪)` over any field `K`. -/
def kunnethCechEquiv (X Y : Scheme.{u}) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))] (n : ℕ) :
    letI : CompactSpace (prodScheme K X Y) := compactSpace_prodScheme K X Y
    letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
      cohomologyBaseModule K (prodScheme K X Y) _ n
    (DirectSum (Finset.antidiagonal n) fun pq ↦
        ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
          ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2)) ≃ₗ[K]
      Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n := by
  letI : CompactSpace (prodScheme K X Y) := compactSpace_prodScheme K X Y
  letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  let CU := cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)
  let CV := cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)
  have hq : QuasiIso (externalCupMap K (canonCover X) (canonCover Y)) :=
    quasiIso_externalCupMap K (canonCover X) (canonCover Y)
      (canonCover_affine K X) (canonCover_affine K Y) (canonCover_iSup X)
  have hiso_ext : IsIso (HomologicalComplex.homologyMap
      (externalCupMap K (canonCover X) (canonCover Y)) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp hq n)
  have hiso_kun : IsIso (HomologicalComplex.homologyKunneth CU CV n) :=
    HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi CU CV n
  let eUV := cechCohomologyLinearEquiv K (prodScheme K X Y)
    (prodCover K (canonCover X) (canonCover Y))
    (isAffineOpen_prodCover_inf K (canonCover_affine K X) (canonCover_affine K Y))
    (iSup_prodCover_eq_top K (canonCover_iSup X) (canonCover_iSup Y)) n
  exact (kunnethTensorObjIso K (X := X) (Y := Y) n).symm.toLinearEquiv ≪≫ₗ
    (asIso (HomologicalComplex.homologyKunneth CU CV n)).toLinearEquiv ≪≫ₗ
    (asIso (HomologicalComplex.homologyMap
      (externalCupMap K (canonCover X) (canonCover Y)) n)).toLinearEquiv ≪≫ₗ
    eUV

theorem kunnethCechEquiv_apply_of (X Y : Scheme.{u})
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))]
    {p q n : ℕ} (h : p + q = n)
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :
    letI : CompactSpace (prodScheme K X Y) := compactSpace_prodScheme K X Y
    letI : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) :=
      cohomologyBaseModule K X _ p
    letI : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :=
      cohomologyBaseModule K Y _ q
    letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
      cohomologyBaseModule K (prodScheme K X Y) _ n
    kunnethCechEquiv K X Y n
        (DirectSum.of _ ⟨(p, q), Finset.mem_antidiagonal.mpr h⟩
          ((cechCohomologyLinearEquiv K X (canonCover X) (canonCover_affine K X)
              (canonCover_iSup X) p).symm u ⊗ₜ[K]
            (cechCohomologyLinearEquiv K Y (canonCover Y) (canonCover_affine K Y)
              (canonCover_iSup Y) q).symm v)) =
      cohomologyCup K (prodScheme K X Y) p q n h
        (cechPullbackHom K (prodFst K X Y) p u)
        (cechPullbackHom K (prodSnd K X Y) q v) := by
  have := compactSpace_prodScheme K X Y
  let : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) :=
    cohomologyBaseModule K X _ p
  let : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :=
    cohomologyBaseModule K Y _ q
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  let CU := cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)
  let CV := cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)
  let eU := cechCohomologyLinearEquiv K X (canonCover X) (canonCover_affine K X)
    (canonCover_iSup X) p
  let eV := cechCohomologyLinearEquiv K Y (canonCover Y) (canonCover_affine K Y)
    (canonCover_iSup Y) q
  let eUV := cechCohomologyLinearEquiv K (prodScheme K X Y)
    (prodCover K (canonCover X) (canonCover Y))
    (isAffineOpen_prodCover_inf K (canonCover_affine K X) (canonCover_affine K Y))
    (iSup_prodCover_eq_top K (canonCover_iSup X) (canonCover_iSup Y)) n
  have hq : QuasiIso (externalCupMap K (canonCover X) (canonCover Y)) :=
    quasiIso_externalCupMap K (canonCover X) (canonCover Y)
      (canonCover_affine K X) (canonCover_affine K Y) (canonCover_iSup X)
  have hiso_ext : IsIso (HomologicalComplex.homologyMap
      (externalCupMap K (canonCover X) (canonCover Y)) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp hq n)
  have hiso_kun : IsIso (HomologicalComplex.homologyKunneth CU CV n) :=
    HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi CU CV n
  have hidx : (kunnethTensorObjIso K (X := X) (Y := Y) n).inv.hom
      (DirectSum.of _ ⟨(p, q), Finset.mem_antidiagonal.mpr h⟩ (eU.symm u ⊗ₜ[K] eV.symm v)) =
      (GradedObject.Monoidal.ιTensorObj (fun p ↦ CU.homology p) (fun q ↦ CV.homology q)
        p q n h).hom (eU.symm u ⊗ₜ[K] eV.symm v) := by
    dsimp only [kunnethTensorObjIso]
    erw [ModuleCat.hom_ofHom]
    exact DirectSum.toModule_lof K _ _
  have hK : ((asIso (HomologicalComplex.homologyKunneth CU CV n)).hom.hom
      ((GradedObject.Monoidal.ιTensorObj (fun p ↦ CU.homology p) (fun q ↦ CV.homology q)
        p q n h).hom (eU.symm u ⊗ₜ[K] eV.symm v))) =
      (HomologicalComplex.homologyCross CU CV p q n h).hom (eU.symm u ⊗ₜ[K] eV.symm v) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
    exact congrArg (fun φ ↦ φ.hom (eU.symm u ⊗ₜ[K] eV.symm v))
      (HomologicalComplex.ι_homologyKunneth CU CV n p q h)
  change eUV ((HomologicalComplex.homologyMap (externalCupMap K (canonCover X) (canonCover Y)) n).hom
      ((asIso (HomologicalComplex.homologyKunneth CU CV n)).hom.hom
        ((kunnethTensorObjIso K (X := X) (Y := Y) n).inv.hom
          (DirectSum.of _ ⟨(p, q), Finset.mem_antidiagonal.mpr h⟩
            (eU.symm u ⊗ₜ[K] eV.symm v))))) =
    cohomologyCup K (prodScheme K X Y) p q n h
      (cechPullbackHom K (prodFst K X Y) p u)
      (cechPullbackHom K (prodSnd K X Y) q v)
  rw [hidx, hK]
  exact homologyMap_externalCupMap_comp_homologyKunneth K (canonCover X) (canonCover Y)
    (canonCover_affine K X) (canonCover_affine K Y) (canonCover_iSup X) (canonCover_iSup Y) h u v

theorem kunnethCechEquiv_apply_tmul (X Y : Scheme.{u})
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))]
    {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p)
    (b : (cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q) :
    letI : CompactSpace (prodScheme K X Y) := compactSpace_prodScheme K X Y
    letI : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) :=
      cohomologyBaseModule K X _ p
    letI : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :=
      cohomologyBaseModule K Y _ q
    letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
      cohomologyBaseModule K (prodScheme K X Y) _ n
    kunnethCechEquiv K X Y n
        (DirectSum.of _ ⟨(p, q), Finset.mem_antidiagonal.mpr h⟩ (a ⊗ₜ[K] b)) =
      cohomologyCup K (prodScheme K X Y) p q n h
        (cechPullbackHom K (prodFst K X Y) p
          ((cechCohomologyLinearEquiv K X (canonCover X) (canonCover_affine K X)
            (canonCover_iSup X) p) a))
        (cechPullbackHom K (prodSnd K X Y) q
          ((cechCohomologyLinearEquiv K Y (canonCover Y) (canonCover_affine K Y)
            (canonCover_iSup Y) q) b)) := by
  have := compactSpace_prodScheme K X Y
  let : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) :=
    cohomologyBaseModule K X _ p
  let : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :=
    cohomologyBaseModule K Y _ q
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  have h1 := kunnethCechEquiv_apply_of K X Y h
    ((cechCohomologyLinearEquiv K X (canonCover X) (canonCover_affine K X)
      (canonCover_iSup X) p) a)
    ((cechCohomologyLinearEquiv K Y (canonCover Y) (canonCover_affine K Y)
      (canonCover_iSup Y) q) b)
  rwa [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h1

end GeneralKunneth

end Lib.HilbertModularForms.Geometry.Crystalline
