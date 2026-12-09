module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspCharts
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspChart2
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Tame-Cover Smoothness on Cusp Charts 1 and 3 (`t = 0` and `s = 0`)

Shows that for `g : O[X]` and `R = O[X][1/g]`, `R[Z]/(Zᵉ - X) ≃ₐ[O] O[Z][1/g(Zᵉ)]`,
yielding `Smooth` over `Spec O` for `TauCeti.standardTameCover` over any étale neighborhood
`E₀` of `cuspBase₁` and `cuspBase₃`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma smooth_tameCover_of_alg_localization {O : Type} [CommRing O]
    (g : Polynomial O) (E₀ : Type) [CommRing E₀] [Algebra O E₀]
    [Algebra (Localization.Away g) E₀] [IsScalarTower O (Localization.Away g) E₀]
    [Algebra.Etale (Localization.Away g) E₀] (e : ℕ) :
    Smooth (Spec.algebraMap O (TauCeti.standardTameCover E₀
      (algebraMap (Localization.Away g) E₀
        (algebraMap (Polynomial O) (Localization.Away g) Polynomial.X)) e)) := by
  let R := Localization.Away g
  let f : R := algebraMap (Polynomial O) R Polynomial.X
  let T := TauCeti.standardTameCover E₀ (algebraMap R E₀ f) e
  let B := Localization.Away (g.comp (Polynomial.X ^ e : Polynomial O))
  let zB : B := algebraMap (Polynomial O) B Polynomial.X
  have _ : Algebra.Smooth O (Polynomial O) := smooth_polynomial
  have _ : Algebra.Smooth O B := smooth_localizationAway (g.comp (Polynomial.X ^ e : Polynomial O)) B
  have hgu : IsUnit ((Polynomial.aeval (zB ^ e)) g) := by
    have haev : ∀ p : Polynomial O, Polynomial.aeval zB p = algebraMap (Polynomial O) B p := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, IsScalarTower.algebraMap_apply O (Polynomial O) B a]; rfl
    have hcomp : Polynomial.aeval (zB ^ e) g = Polynomial.aeval zB (g.comp (Polynomial.X ^ e)) := by
      rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow]
    rw [hcomp, haev]
    exact IsLocalization.Away.algebraMap_isUnit (S := B) (g.comp (Polynomial.X ^ e))
  let rToB : R →ₐ[O] B := IsLocalization.Away.liftAlgHom g (f := Polynomial.aeval (zB ^ e)) hgu
  let _ : Algebra R B := rToB.toRingHom.toAlgebra
  have _ : IsScalarTower O R B := IsScalarTower.of_algebraMap_eq' rToB.comp_algebraMap.symm
  have _ : Algebra.Etale B (TensorProduct R B E₀) := Algebra.Etale.baseChange R E₀ B
  have _ : Algebra.Smooth O (TensorProduct R B E₀) := Algebra.Smooth.comp O B (TensorProduct R B E₀)
  let e_to_TBE : E₀ →ₐ[O] TensorProduct R B E₀ :=
    (Algebra.TensorProduct.includeRight (R := R) (A := B)).restrictScalars O
  have hz_root : Polynomial.eval₂ (e_to_TBE : E₀ →+* TensorProduct R B E₀) (zB ⊗ₜ[R] (1 : E₀))
      (Polynomial.X ^ e - Polynomial.C (algebraMap R E₀ f)) = 0 := by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    have hrf : algebraMap R B f = zB ^ e := by
      change rToB (algebraMap (Polynomial O) R Polynomial.X) = zB ^ e
      dsimp only [rToB]; rw [IsLocalization.Away.liftAlgHom_apply]; simp
    rw [Algebra.TensorProduct.tmul_pow, one_pow, ← hrf, sub_eq_zero]
    change (algebraMap R B f) ⊗ₜ[R] (1 : E₀) = (1 : B) ⊗ₜ[R] (algebraMap R E₀ f)
    rw [← mul_one (algebraMap R B f), ← Algebra.smul_def, _root_.TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  let fwd : T →ₐ[O] TensorProduct R B E₀ :=
    AdjoinRoot.liftAlgHom _ e_to_TBE (zB ⊗ₜ[R] (1 : E₀)) hz_root
  let zT : T := AdjoinRoot.root _
  have hz_pow : zT ^ e = algebraMap E₀ T (algebraMap R E₀ f) := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ e - Polynomial.C (algebraMap R E₀ f))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    exact sub_eq_zero.mp hr
  have hguT : IsUnit ((Polynomial.aeval zT) (g.comp (Polynomial.X ^ e))) := by
    have hcomp : ∀ q : Polynomial O, Polynomial.aeval zT (q.comp (Polynomial.X ^ e)) =
        algebraMap E₀ T (algebraMap R E₀ (algebraMap (Polynomial O) R q)) := fun q ↦ by
      rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow]
      induction q using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul,
          map_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hz_pow]
        change algebraMap O T a * _ = algebraMap E₀ T (algebraMap R E₀ (algebraMap (Polynomial O) R
          (algebraMap O (Polynomial O) a))) * _
        rw [← IsScalarTower.algebraMap_apply O (Polynomial O) R a,
          ← IsScalarTower.algebraMap_apply O R E₀ a, ← IsScalarTower.algebraMap_apply O E₀ T a]
    rw [hcomp g]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := R) g).map (algebraMap R E₀)).map (algebraMap E₀ T)
  let bToT : B →ₐ[O] T := IsLocalization.Away.liftAlgHom (g.comp (Polynomial.X ^ e))
    (f := Polynomial.aeval zT) hguT
  have hbToT_R : bToT.toRingHom.comp (algebraMap R B) = (algebraMap E₀ T).comp (algebraMap R E₀) := by
    apply IsLocalization.ringHom_ext (.powers g); apply Polynomial.ringHom_ext'
    · apply RingHom.ext; intro o
      change bToT (rToB (algebraMap O R o)) = algebraMap E₀ T (algebraMap R E₀ (algebraMap O R o))
      rw [AlgHom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply O R E₀,
        ← IsScalarTower.algebraMap_apply O E₀ T]
    · change bToT (rToB (algebraMap (Polynomial O) R Polynomial.X)) =
        algebraMap E₀ T (algebraMap R E₀ (algebraMap (Polynomial O) R Polynomial.X))
      have hr : rToB (algebraMap (Polynomial O) R Polynomial.X) = zB ^ e := by
        dsimp only [rToB]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        simp [zB]
      rw [hr, map_pow]
      change bToT (algebraMap (Polynomial O) B Polynomial.X) ^ e = _
      dsimp only [bToT]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]; exact hz_pow
  let bwdRing : TensorProduct R B E₀ →+* T :=
    Algebra.TensorProduct.liftRingHom bToT.toRingHom (algebraMap E₀ T) hbToT_R
  let bwd : TensorProduct R B E₀ →ₐ[O] T :=
    { toRingHom := bwdRing, commutes' := fun o ↦ by
        change bwdRing ((algebraMap O B o) ⊗ₜ[R] (1 : E₀)) = algebraMap O T o
        simp [bwdRing, map_one, mul_one, bToT.commutes] }
  have h_eq : T ≃ₐ[O] TensorProduct R B E₀ := by
    refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
    · apply AlgHom.toRingHom_injective; apply RingHom.ext; intro x
      induction x using TensorProduct.inductionOn with
      | tmul b y =>
        change fwd (bwdRing (b ⊗ₜ[R] y)) = b ⊗ₜ[R] y
        rw [Algebra.TensorProduct.liftRingHom_tmul]
        have hb : fwd (bToT b) = b ⊗ₜ[R] (1 : E₀) := by
          have hcomp : (fwd.toRingHom.comp bToT.toRingHom).comp (algebraMap (Polynomial O) B) =
              ((Algebra.TensorProduct.includeLeftRingHom : B →+* TensorProduct R B E₀).comp
                (algebraMap (Polynomial O) B)) := by
            apply Polynomial.ringHom_ext'
            · apply RingHom.ext; intro o
              change fwd (bToT (algebraMap O B o)) = (algebraMap O B o) ⊗ₜ[R] (1 : E₀)
              rw [AlgHom.commutes, AlgHom.commutes]; rfl
            · change fwd (bToT (algebraMap (Polynomial O) B Polynomial.X)) = zB ⊗ₜ[R] (1 : E₀)
              dsimp only [bToT]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
              simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
              exact AdjoinRoot.liftAlgHom_root _ _ _ _
          exact congrArg (fun h : B →+* TensorProduct R B E₀ ↦ h b)
            (IsLocalization.ringHom_ext (.powers (g.comp (Polynomial.X ^ e))) hcomp)
        have hy : fwd (algebraMap E₀ T y) = 1 ⊗ₜ[R] y := by
          change AdjoinRoot.liftAlgHom _ e_to_TBE _ _ (AdjoinRoot.of _ y) = e_to_TBE y
          exact AdjoinRoot.liftAlgHom_of _ _ _ _ y
        change fwd (bToT b * algebraMap E₀ T y) = b ⊗ₜ[R] y
        rw [map_mul, hb, hy, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y hx hy => simp [map_add, hx, hy]
    · apply AlgHom.toRingHom_injective; apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro y
        change bwdRing (fwd (algebraMap E₀ T y)) = algebraMap E₀ T y
        have hfy : fwd (algebraMap E₀ T y) = (1 : B) ⊗ₜ[R] y := by
          change AdjoinRoot.liftAlgHom _ e_to_TBE _ _ (AdjoinRoot.of _ y) = e_to_TBE y
          exact AdjoinRoot.liftAlgHom_of _ _ _ _ y
        rw [hfy, Algebra.TensorProduct.liftRingHom_tmul, map_one, one_mul]
      · change bwdRing (fwd zT) = zT
        have hfz : fwd zT = zB ⊗ₜ[R] (1 : E₀) := AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [hfz, Algebra.TensorProduct.liftRingHom_tmul, map_one, mul_one]
        change bToT (algebraMap (Polynomial O) B Polynomial.X) = zT
        dsimp only [bToT]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp [zT]
  have _ : Algebra.Smooth O T := Algebra.Smooth.of_equiv h_eq.symm
  exact specMap_smooth_of_algebraSmooth

lemma cusp₁_tame_smooth {O : Type} [CommRing O] (E₀ : Type) [CommRing E₀] [Algebra O E₀]
    [Algebra (cuspBase₁ O) E₀] [IsScalarTower O (cuspBase₁ O) E₀]
    [Algebra.Etale (cuspBase₁ O) E₀] (e : ℕ) (_ : 1 ≤ e) (_ : IsUnit (e : E₀)) :
    Smooth (Spec.algebraMap O (TauCeti.standardTameCover E₀
      (algebraMap (cuspBase₁ O) E₀ (cuspParam₁ O)) e)) :=
  smooth_tameCover_of_alg_localization (Polynomial.X ^ 2 + 11 * Polynomial.X - 1) E₀ e

lemma cusp₃_tame_smooth {O : Type} [CommRing O] (E₀ : Type) [CommRing E₀] [Algebra O E₀]
    [Algebra (cuspBase₃ O) E₀] [IsScalarTower O (cuspBase₃ O) E₀]
    [Algebra.Etale (cuspBase₃ O) E₀] (e : ℕ) (_ : 1 ≤ e) (_ : IsUnit (e : E₀)) :
    Smooth (Spec.algebraMap O (TauCeti.standardTameCover E₀
      (algebraMap (cuspBase₃ O) E₀ (cuspParam₃ O)) e)) :=
  smooth_tameCover_of_alg_localization (1 + 11 * Polynomial.X - Polynomial.X ^ 2) E₀ e

end Lib.HilbertModularForms.Geometry.Classical.X1
