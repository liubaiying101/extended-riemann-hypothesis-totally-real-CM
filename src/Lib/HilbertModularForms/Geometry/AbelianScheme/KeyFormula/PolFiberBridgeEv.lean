module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeEvAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieAlgebra
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalSections
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-!
# Bijectivity of the Evaluation Pairing on Affine Opens

Proves `evSec_bijective` and exports `evSecEquiv` for an invertible sheaf `L` on an affine open
`U ⊆ S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma finite_projective_sections_of_invertible {S : Scheme.{0}}
    (L : InvertibleSheaf S) (U : S.affineOpens) :
    Module.Finite Γ(S, U.1) Γ(L.obj, U.1) ∧
      Module.Projective Γ(S, U.1) Γ(L.obj, U.1) := by
  let R := Γ(S, U.1)
  let R_cat : CommRingCat.{0} := .of R
  let j : Spec R_cat ⟶ S := U.2.fromSpec
  have : IsOpenImmersion j := U.2.isOpenImmersion_fromSpec
  let L₁ := (Scheme.Modules.pullback j).obj L.obj
  let E : FiniteLocallyFreeSheaf (Spec R_cat) :=
    (InvertibleSheaf.toFiniteLocallyFree (Spec R_cat)).obj
      ((InvertibleSheaf.pullback j).obj L)
  have hE : E.obj = L₁ := InvertibleSheaf.pullback_obj_obj j L
  obtain ⟨hfin, hproj⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E
  have hle : (⊤ : (Spec R_cat).Opens) ≤ j ⁻¹ᵁ U.1 := U.2.fromSpec_preimage_self.ge
  have himg : j ''ᵁ ⊤ = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]
  have hbij := bijective_pullbackSectionsLE_of_isOpenImmersion j L.obj U.1 himg hle
  let e : Γ(L.obj, U.1) ≃ₗ[R] (moduleSpecΓFunctor (R := R_cat)).obj E.obj :=
    LinearEquiv.ofBijective
      { toFun := fun s ↦ E.obj.moduleSpecΓAddEquiv.symm
          ((eqToHom hE.symm).app ⊤ (j.pullbackSectionsLE L.obj U.1 ⊤ hle s))
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun r s ↦ by
          rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]
          have ha := congrArg (fun φ : Γ(S, U.1) ⟶ Γ(Spec R_cat, ⊤) ↦ φ.hom r)
            (fromSpec_appLE_top U.2 hle)
          rw [ha]
          exact Scheme.Modules.moduleSpecΓAddEquiv_symm_smul _ r _ }
      ((Equiv.bijective E.obj.moduleSpecΓAddEquiv.symm.toEquiv).comp
        ((ConcreteCategory.bijective_of_isIso ((eqToHom hE.symm).app ⊤)).comp hbij))
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

theorem evSec_bijective {S : Scheme.{0}} (L : InvertibleSheaf S) (U : S.affineOpens) :
    Function.Bijective (evSec L U.1) := by
  let R := Γ(S, U.1)
  obtain ⟨hFin₁, hProj₁⟩ := finite_projective_sections_of_invertible L U
  obtain ⟨hFin₂, hProj₂⟩ := finite_projective_sections_of_invertible L.dual U
  let _ := hFin₁; let _ := hProj₁; let _ := hFin₂; let _ := hProj₂
  obtain ⟨hFinDual, hProjDual⟩ :=
    @ModuleCat.finite_projective_of_hasLeftDual R _ (ModuleCat.of R (Module.Dual R Γ(L.obj, U.1)))
      { leftDual := ModuleCat.of R Γ(L.obj, U.1)
        exact := ModuleCat.exactPairingDual (ModuleCat.of R Γ(L.obj, U.1)) }
  let _ := hFinDual; let _ := hProjDual
  have hBasePair : ∀ (K : Type) [Field K] [Algebra R K],
      { e : ((K ⊗[R] Γ(L.obj, U.1)) ⊗[K] (K ⊗[R] Γ(L.dual.obj, U.1))) ≃ₗ[K] K //
        ∀ (a c : K) (m : Γ(L.obj, U.1)) (n : Γ(L.dual.obj, U.1)),
          e ((a ⊗ₜ[R] m) ⊗ₜ[K] (c ⊗ₜ[R] n)) =
            (a * c) * algebraMap R K (evSec L U.1 n m) } := by
    intro K _ _
    let b := evSecTensorEquiv L U
    let eRid : (K ⊗[R] R) ≃ₗ[K] K := TensorProduct.AlgebraTensorModule.rid R K K
    let e := (TensorProduct.AlgebraTensorModule.distribBaseChange R K Γ(L.obj, U.1)
      Γ(L.dual.obj, U.1)).symm.trans ((b.baseChange R K _ _).trans eRid)
    refine ⟨e, fun a c m n ↦ ?_⟩
    simp only [e, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
      LinearEquiv.baseChange_tmul, eRid,
      TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
    rw [show b (m ⊗ₜ[R] n) = evSec L U.1 n m from evSecTensorEquiv_tmul L U m n]
    exact mul_comm _ (a * c)
  have hrk : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) Γ(L.dual.obj, U.1) p =
        Module.rankAtStalk (R := R) (Module.Dual R Γ(L.obj, U.1)) p := fun p ↦ by
    let K := p.asIdeal.ResidueField
    obtain ⟨e, _⟩ := hBasePair K
    have hmul : Module.finrank K (K ⊗[R] Γ(L.obj, U.1)) *
          Module.finrank K (K ⊗[R] Γ(L.dual.obj, U.1)) = 1 := by
      rw [← Module.finrank_tensorProduct, e.finrank_eq, Module.finrank_self]
    have hm1 := mul_eq_one.mp hmul |>.1
    have hn1 := mul_eq_one.mp hmul |>.2
    have hdual : Module.finrank K (K ⊗[R] Module.Dual R Γ(L.obj, U.1)) =
        Module.finrank K (K ⊗[R] Γ(L.obj, U.1)) := by
      rw [(dualBaseChangeEquiv R K Γ(L.obj, U.1)).finrank_eq, Subspace.dual_finrank_eq]
    rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq, hdual, hm1, hn1]
  have hinj : ∀ p : PrimeSpectrum R,
      Function.Injective ((evSec L U.1).baseChange p.asIdeal.ResidueField) := fun p ↦ by
    let K := p.asIdeal.ResidueField
    obtain ⟨e, he⟩ := hBasePair K
    have hmul : Module.finrank K (K ⊗[R] Γ(L.obj, U.1)) *
          Module.finrank K (K ⊗[R] Γ(L.dual.obj, U.1)) = 1 := by
      rw [← Module.finrank_tensorProduct, e.finrank_eq, Module.finrank_self]
    have hm1 := mul_eq_one.mp hmul |>.1
    let B := Module.finBasisOfFinrankEq K (K ⊗[R] Γ(L.obj, U.1)) hm1
    let eM : K ≃ₗ[K] (K ⊗[R] Γ(L.obj, U.1)) :=
      (LinearEquiv.funUnique (Fin 1) K K).symm.trans B.equivFun.symm
    let φe : (K ⊗[R] Γ(L.dual.obj, U.1)) ≃ₗ[K] K :=
      ((TensorProduct.lid K (K ⊗[R] Γ(L.dual.obj, U.1))).symm.trans
        (LinearEquiv.rTensor (K ⊗[R] Γ(L.dual.obj, U.1)) eM)).trans e
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hval : φe x = 0 := by
      have h0 : ∀ (u : K ⊗[R] Γ(L.obj, U.1)) (y : K ⊗[R] Γ(L.dual.obj, U.1)),
          e (u ⊗ₜ[K] y) = dualBaseChangeEquiv R K Γ(L.obj, U.1)
            ((evSec L U.1).baseChange K y) u := by
        intro u y
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ =>
          rw [TensorProduct.add_tmul, map_add, hu₁, hu₂, map_add]
        | tmul a m =>
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ hy₁ hy₂ =>
            rw [TensorProduct.tmul_add, map_add, hy₁, hy₂, map_add, map_add, LinearMap.add_apply]
          | tmul c n =>
            rw [he a c m n, LinearMap.baseChange_tmul, dualBaseChangeEquiv_tmul_tmul]
            ring
      change e (eM 1 ⊗ₜ[K] x) = 0
      rw [h0, hx, map_zero, LinearMap.zero_apply]
    exact φe.injective (hval.trans (map_zero φe).symm)
  exact bijective_of_residueField_baseChange_injective_proj (evSec L U.1) hrk hinj

/-- The `Γ(S, U.1)`-linear isomorphism `Γ(L∨, U.1) ≃ₗ[Γ(S, U.1)] Module.Dual Γ(S, U.1) Γ(L, U.1)`
over an affine open `U`. -/
def evSecEquiv {S : Scheme.{0}} (L : InvertibleSheaf S) (U : S.affineOpens) :
    Γ(L.dual.obj, U.1) ≃ₗ[Γ(S, U.1)] Module.Dual Γ(S, U.1) Γ(L.obj, U.1) :=
  LinearEquiv.ofBijective (evSec L U.1) (evSec_bijective L U)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
