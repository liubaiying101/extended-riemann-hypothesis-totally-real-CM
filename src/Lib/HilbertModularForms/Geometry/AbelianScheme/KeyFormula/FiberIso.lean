module

public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Stalk/Fiber Isomorphism Criteria and Free-Bundle Determinant

1. `isIso_of_stalkₗ_bijective`: a morphism `φ : M ⟶ N` of `𝒪_S`-modules is an isomorphism if every
   stalk map `φ.stalkₗ x` is bijective.
2. `bijective_of_residueField_baseChange_injective`: over a local ring, a linear map between finite
   free modules of equal rank whose base change to the residue field is injective is bijective.
3. `isIso_of_fiber_injective`: a morphism `φ : E ⟶ F` between finite locally free sheaves of equal
   rank is an isomorphism if its fiber map `κ(x) ⊗ E_x → κ(x) ⊗ F_x` is injective at every `x : S`.
4. `det_free_eq_one`: `det (free S I) = 1` in `LineBundleClass S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- A morphism `φ : M ⟶ N` of `𝒪_S`-modules is an isomorphism if its stalk map `φ.stalkₗ x` is
bijective at every point `x : S`. -/
theorem isIso_of_stalkₗ_bijective {S : Scheme.{0}} {M N : S.Modules} (φ : M ⟶ N)
    (h : ∀ x : S, Function.Bijective (φ.stalkₗ x)) : IsIso φ :=
  (_root_.SheafOfModules.isIso_iff_forall_bijective_stalkMap (R := S.ringCatSheaf) φ).mpr
    fun x ↦ by
      have hx := h x
      rw [Hom.coe_stalkₗ] at hx
      exact hx

/-- Over a local ring `R`, an `R`-linear map `f : M →ₗ[R] N` between finite free modules of equal
rank whose base change to the residue field `κ` is injective is bijective. -/
theorem bijective_of_residueField_baseChange_injective {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Free R M] [Module.Finite R N] [Module.Free R N]
    (hrk : Module.finrank R M = Module.finrank R N) (f : M →ₗ[R] N)
    (hinj : Function.Injective (LinearMap.baseChange (IsLocalRing.ResidueField R) f)) :
    Function.Bijective f := by
  let n := Module.finrank R M
  let bM : Module.Basis (Fin n) R M := Module.finBasis R M
  let bN : Module.Basis (Fin n) R N := Module.finBasisOfFinrankEq R N hrk.symm
  let A : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix bM bN f
  let κ := IsLocalRing.ResidueField R
  let res : R →+* κ := IsLocalRing.residue R
  let bMκ : Module.Basis (Fin n) κ (κ ⊗[R] M) := bM.baseChange κ
  let bNκ : Module.Basis (Fin n) κ (κ ⊗[R] N) := bN.baseChange κ
  have hmat : LinearMap.toMatrix bMκ bNκ (LinearMap.baseChange κ f) = A.map res := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply, bMκ, bNκ, Module.Basis.baseChange_apply,
      LinearMap.baseChange_tmul]
    have hfj : f (bM j) = ∑ k : Fin n, A k j • bN k := by
      simp [A, LinearMap.toMatrix_apply]
    rw [hfj, TensorProduct.tmul_sum, map_sum]
    have hterm (k : Fin n) :
        (bN.baseChange κ).repr ((1 : κ) ⊗ₜ[R] (A k j • bN k)) i =
          if k = i then res (A k j) else 0 := by
      have hsm : ((1 : κ) ⊗ₜ[R] (A k j • bN k) : κ ⊗[R] N) =
          res (A k j) • (bN.baseChange κ k) := by
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul κ (A k j),
          Module.Basis.baseChange_apply]
        rfl
      rw [hsm, _root_.map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs <;> simp
    have hsum : (∑ x : Fin n, (bN.baseChange κ).repr ((1 : κ) ⊗ₜ[R] (A x j • bN x))) i =
        ∑ x : Fin n, (bN.baseChange κ).repr ((1 : κ) ⊗ₜ[R] (A x j • bN x)) i :=
      map_sum (Finsupp.applyAddHom i) _ _
    rw [hsum]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmul_inj : Function.Injective (A.map res).mulVecLin := by
    have hlin : Matrix.toLin bMκ bNκ (A.map res) = LinearMap.baseChange κ f := by
      rw [← hmat]; exact Matrix.toLin_toMatrix bMκ bNκ (LinearMap.baseChange κ f)
    have heq : (A.map res).mulVecLin =
        (bNκ.equivFun.toLinearMap.comp (Matrix.toLin bMκ bNκ (A.map res))).comp
          bMκ.equivFun.symm.toLinearMap := by
      apply LinearMap.ext; intro v; funext i
      simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply, mul_comm]
    rw [heq, hlin]
    exact (bNκ.equivFun.injective.comp hinj).comp bMκ.equivFun.symm.injective
  have hdet_ne : (A.map res).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (hmul_inj (hv0.trans (map_zero _).symm))
  have hdet_unit : IsUnit A.det := by
    have hdet' : res A.det ≠ 0 := by
      rw [RingHom.map_det res A]
      exact hdet_ne
    by_contra hnu
    exact hdet' (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr hdet_unit
  let g : N →ₗ[R] M := Matrix.toLin bN bM (U.inv : Matrix (Fin n) (Fin n) R)
  have hf_eq : f = Matrix.toLin bM bN A := (Matrix.toLin_toMatrix bM bN f).symm
  have hgf : g.comp f = LinearMap.id := by
    rw [hf_eq, ← Matrix.toLin_mul bM bN bM, ← hU, U.inv_val, Matrix.toLin_one]
  have hfg : f.comp g = LinearMap.id := by
    rw [hf_eq, ← Matrix.toLin_mul bN bM bN, ← hU, U.val_inv, Matrix.toLin_one]
  exact ⟨Function.LeftInverse.injective (f := f) (g := g) (fun x ↦ LinearMap.congr_fun hgf x),
    Function.RightInverse.surjective (f := f) (g := g) (fun x ↦ LinearMap.congr_fun hfg x)⟩

/-- **Fiberwise Nakayama criterion**: a morphism `φ : E ⟶ F` between finite locally free sheaves of
equal rank is an isomorphism if its fiber map `κ(x) ⊗ E_x → κ(x) ⊗ F_x` is injective at every
point `x : S`. -/
theorem isIso_of_fiber_injective {S : Scheme.{0}} {E F : FiniteLocallyFreeSheaf S} (φ : E ⟶ F)
    (hrk : ∀ x : S, E.rank x = F.rank x)
    (hinj : ∀ x : S, Function.Injective
      (LinearMap.baseChange (IsLocalRing.ResidueField (S.presheaf.stalk x)) (φ.hom.stalkₗ x))) :
    IsIso φ := by
  have : IsIso ((Scheme.Modules.isFiniteLocallyFree S).ι.map φ) :=
    isIso_of_stalkₗ_bijective φ.hom fun x ↦
      bijective_of_residueField_baseChange_injective
        (by rw [E.finrank_stalk, F.finrank_stalk, hrk x]) (φ.hom.stalkₗ x) (hinj x)
  exact (Scheme.Modules.isFiniteLocallyFree S).fullyFaithfulι.isIso_of_isIso_map φ

/-- The determinant of a finite free sheaf `free S I` is trivial in `LineBundleClass S`. -/
theorem det_free_eq_one (S : Scheme.{0}) (I : Type) [Fintype I] :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.free S I)) = 1 := by
  let r := Fintype.card I
  let eI : FiniteLocallyFreeSheaf.free S I ≅
      (FiniteLocallyFreeSheaf.FixedRank.free S r).obj :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.free_obj S I) ≪≫
      (SheafOfModules.freeFunctor (R := S.ringCatSheaf)).mapIso
        ((Fintype.equivFin I).trans Equiv.ulift.symm).toIso ≪≫
      eqToIso (by rw [FiniteLocallyFreeSheaf.FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]; rfl))
  let eCore : (⟨FiniteLocallyFreeSheaf.free S I⟩ : Core (FiniteLocallyFreeSheaf S)) ≅
      ⟨(FiniteLocallyFreeSheaf.FixedRank.free S r).obj⟩ := Core.isoMk eI
  let eDet : FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.free S I) ≅
      InvertibleSheaf.trivial S :=
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
      (FiniteLocallyFreeSheaf.determinantCore S).mapIso eCore ≪≫
      eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _) ≪≫
      FiniteLocallyFreeSheaf.detIsoDeterminant (FiniteLocallyFreeSheaf.FixedRank.free S r) ≪≫
      FiniteLocallyFreeSheaf.determinantFreeIso S r
  exact (LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible S).ι.mapIso eDet⟩).trans
    LineBundleClass.mk_trivial

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
