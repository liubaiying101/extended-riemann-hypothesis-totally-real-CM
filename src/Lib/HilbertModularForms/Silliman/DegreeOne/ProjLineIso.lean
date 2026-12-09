module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import Mathlib.Tactic.Lemma

/-!
# Canonical Isomorphism `projectiveLine R ≅ Proj R[X₀, X₁]` (`g = 1`)

Local copy of `projectiveLineIsoProjMvPoly` (lines 34–153 of `ProjLineEmbeddings.lean`)
without importing `ProjSpaceMvPolyBridge`, avoiding the pre-existing `projSpaceProdSpecIsoProjMvPoly`
name collision with `RMAugMinCompactProps`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Silliman.DegreeOne

attribute [local instance] MvPolynomial.gradedAlgebra

def mvPolyFinTwoToSymGOne (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] _root_.SymmetricAlgebra R (Fin 2 → R) :=
  MvPolynomial.aeval fun i ↦ _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1)

def symFinTwoLinMapGOne (R : Type) [CommRing R] :
    (Fin 2 → R) →ₗ[R] MvPolynomial (Fin 2) R where
  toFun v := v 0 • MvPolynomial.X 0 + v 1 • MvPolynomial.X 1
  map_add' u v := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

def symFinTwoToMvPolyGOne (R : Type) [CommRing R] :
    _root_.SymmetricAlgebra R (Fin 2 → R) →ₐ[R] MvPolynomial (Fin 2) R :=
  _root_.SymmetricAlgebra.lift (symFinTwoLinMapGOne R)

lemma symFinTwoToMvPolyGOne_comp_mvPolyFinTwoToSymGOne (R : Type) [CommRing R] (x) :
    symFinTwoToMvPolyGOne R (mvPolyFinTwoToSymGOne R x) = x := by
  change (symFinTwoToMvPolyGOne R).comp (mvPolyFinTwoToSymGOne R) x = AlgHom.id R _ x
  congr 1; apply MvPolynomial.algHom_ext; intro i
  fin_cases i <;> simp [mvPolyFinTwoToSymGOne, symFinTwoToMvPolyGOne, symFinTwoLinMapGOne]

lemma mvPolyFinTwoToSymGOne_comp_symFinTwoToMvPolyGOne (R : Type) [CommRing R] (y) :
    mvPolyFinTwoToSymGOne R (symFinTwoToMvPolyGOne R y) = y := by
  change (mvPolyFinTwoToSymGOne R).comp (symFinTwoToMvPolyGOne R) y = AlgHom.id R _ y
  congr 1; apply _root_.SymmetricAlgebra.hom_ext
  refine LinearMap.ext fun v ↦ ?_
  have hv : v = v 0 • Pi.single 0 (1 : R) + v 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_rhs => rw [hv]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.coe_id,
    id_eq, symFinTwoToMvPolyGOne, SymmetricAlgebra.lift_ι_apply, symFinTwoLinMapGOne,
    LinearMap.coe_mk, AddHom.coe_mk, mvPolyFinTwoToSymGOne]
  simp only [map_add, _root_.map_smul, MvPolynomial.aeval_X]

def mvPolyFinTwoGradedHomGOne (R : Type) [CommRing R] :
    MvPolynomial.homogeneousSubmodule (Fin 2) R →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) where
  toRingHom := (mvPolyFinTwoToSymGOne R).toRingHom
  map_mem {n x} hx := by
    have hx' : x.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hx
    clear hx
    induction hx' using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ hp hq => simpa only [map_add] using Submodule.add_mem _ hp hq
    | monomial d r hr =>
      have hr' : d 0 + d 1 = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hr
      rw [← zero_add n, ← mul_one r, ← MvPolynomial.C_mul_monomial, map_mul]
      refine SetLike.mul_mem_graded ?_ ?_
      · rw [show ((mvPolyFinTwoToSymGOne R).toRingHom (MvPolynomial.C r)) =
            r • (1 : _root_.SymmetricAlgebra R (Fin 2 → R)) from by
          simp [mvPolyFinTwoToSymGOne, Algebra.algebraMap_eq_smul_one]]
        exact Submodule.smul_mem (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) 0) r
          (SetLike.GradedOne.one_mem :
            (1 : _root_.SymmetricAlgebra R (Fin 2 → R)) ∈
              TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) 0)
      · have hd1 : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
          ext i; fin_cases i <;> simp
        have hprod : MvPolynomial.monomial d (1 : R) =
            MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
          simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, hd1,
            mul_one]
        have hcoord : ∀ j : Fin 2, (mvPolyFinTwoToSymGOne R).toRingHom (MvPolynomial.X j) =
            TauCeti.AlgebraicGeometry.projectiveLine.coord R j := fun j ↦ by
          change mvPolyFinTwoToSymGOne R (MvPolynomial.X j) = _
          simp only [mvPolyFinTwoToSymGOne, MvPolynomial.aeval_X,
            TauCeti.AlgebraicGeometry.projectiveLine.ι_eq_smul_coord_add_smul_coord R j]
          fin_cases j <;> simp
        rw [hprod, map_mul, map_pow, map_pow, hcoord 0, hcoord 1]
        exact TauCeti.AlgebraicGeometry.projectiveLine.coord_pow_mul_coord_pow_mem R hr'

def symFinTwoGradedHomGOne (R : Type) [CommRing R] :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 2) R where
  toRingHom := (symFinTwoToMvPolyGOne R).toRingHom
  map_mem {n y} hy := by
    change y ∈ LinearMap.range (_root_.SymmetricAlgebra.ι R (Fin 2 → R)) ^ n at hy
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      simpa [Algebra.algebraMap_eq_smul_one] using
        Submodule.smul_mem (MvPolynomial.homogeneousSubmodule (Fin 2) R 0) r
          (SetLike.GradedOne.one_mem :
            (1 : MvPolynomial (Fin 2) R) ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R 0)
    | add x y i hx hy ihx ihy => simpa only [map_add] using Submodule.add_mem _ ihx ihy
    | mem_mul m hm i x hx ih =>
      obtain ⟨v, rfl⟩ := hm
      have h1 : symFinTwoToMvPolyGOne R (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v) ∈
          MvPolynomial.homogeneousSubmodule (Fin 2) R 1 := by
        simp only [symFinTwoToMvPolyGOne, SymmetricAlgebra.lift_ι_apply]
        change symFinTwoLinMapGOne R v ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R 1
        refine Submodule.add_mem _ (Submodule.smul_mem _ (v 0) ?_) (Submodule.smul_mem _ (v 1) ?_)
        · exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R 0)
        · exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R 1)
      rw [map_mul, show i.succ = 1 + i by omega]
      exact SetLike.mul_mem_graded h1 ih

/-- Canonical isomorphism `projectiveLine R ≅ Proj R[X₀, X₁]` over `Spec R`. -/
def projectiveLineIsoProjMvPolyGOne (R : Type) [CommRing R] :
    projectiveLine R ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R) :=
  Proj.mapIso (mvPolyFinTwoGradedHomGOne R) (symFinTwoGradedHomGOne R)
    (mvPolyFinTwoToSymGOne_comp_symFinTwoToMvPolyGOne R)
    (symFinTwoToMvPolyGOne_comp_mvPolyFinTwoToSymGOne R)

@[reassoc (attr := simp)]
theorem projectiveLineIsoProjMvPolyGOne_hom_toSpecCoeff (R : Type) [CommRing R] :
    (projectiveLineIsoProjMvPolyGOne R).hom ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) R) =
      projectiveLine R ↘ Spec (.of R) := by
  have hhom : (projectiveLineIsoProjMvPolyGOne R).hom =
      Proj.map (mvPolyFinTwoGradedHomGOne R)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective (mvPolyFinTwoGradedHomGOne R) fun y ↦
          ⟨symFinTwoToMvPolyGOne R y, mvPolyFinTwoToSymGOne_comp_symFinTwoToMvPolyGOne R y⟩) :=
    Proj.mapIso_hom (mvPolyFinTwoGradedHomGOne R) (symFinTwoGradedHomGOne R) _ _
  rw [hhom, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
    TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
  exact Proj.map_toSpecCoeff _ (mvPolyFinTwoGradedHomGOne R) _ fun r ↦ Subtype.ext <|
    (mvPolyFinTwoToSymGOne R).commutes r

end Lib.HilbertModularForms.Silliman.DegreeOne
