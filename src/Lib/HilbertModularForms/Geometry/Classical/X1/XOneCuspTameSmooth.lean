module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspCharts
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspTame2Z
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspChart2
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Tame-Cover Smoothness on the Second Cusp Chart (`t² + 11t - 1 = 0`)

Covers `Spec (standardTameCover E₀ f₂ e)` by `D(Z)` (`cusp₂_awayZ_smooth`) and `D(2t + 11)`
(`cusp₂_awayDeriv_smooth`) using `RingHom.Smooth.ofLocalizationSpanTarget` and
`StandardEtalePair`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma cusp₂_awayDeriv_tensor {O E₀ S₀ : Type} [CommRing O] [CommRing E₀] [CommRing S₀]
    [Algebra O E₀] [Algebra (cuspBase₂ O) E₀] [IsScalarTower O (cuspBase₂ O) E₀]
    [Algebra.Etale (cuspBase₂ O) E₀] [Algebra O S₀] [Algebra (cuspBase₂ O) S₀]
    [IsScalarTower O (cuspBase₂ O) S₀] [Algebra.Smooth O S₀] (e : ℕ)
    [Algebra (TauCeti.standardTameCover (cuspBase₂ O) (cuspParam₂ O) e) S₀]
    [IsScalarTower O (TauCeti.standardTameCover (cuspBase₂ O) (cuspParam₂ O) e) S₀]
    [IsScalarTower (cuspBase₂ O) (TauCeti.standardTameCover (cuspBase₂ O) (cuspParam₂ O) e) S₀]
    [IsLocalization.Away (2 * algebraMap (cuspBase₂ O)
      (TauCeti.standardTameCover (cuspBase₂ O) (cuspParam₂ O) e)
      (algebraMap (Polynomial O) (cuspBase₂ O) Polynomial.X) + 11) S₀] :
    let R := cuspBase₂ O
    let T := TauCeti.standardTameCover E₀ (algebraMap R E₀ (cuspParam₂ O)) e
    let xT : T := algebraMap E₀ T (algebraMap R E₀ (algebraMap (Polynomial O) R Polynomial.X))
    Algebra.Smooth O (Localization.Away (2 * xT + 11)) := by
  let R := cuspBase₂ O
  let f2 := cuspParam₂ O
  let T := TauCeti.standardTameCover E₀ (algebraMap R E₀ f2) e
  let zT : T := AdjoinRoot.root _
  let xT : T := algebraMap E₀ T (algebraMap R E₀ (algebraMap (Polynomial O) R Polynomial.X))
  let L := Localization.Away (2 * xT + 11)
  let T₀ := TauCeti.standardTameCover R f2 e
  let z₀ : T₀ := AdjoinRoot.root _
  let x₀ : T₀ := algebraMap R T₀ (algebraMap (Polynomial O) R Polynomial.X)
  let zS₀ : S₀ := algebraMap T₀ S₀ z₀
  let xS₀ : S₀ := algebraMap T₀ S₀ x₀
  have hz₀_pow : z₀ ^ e = algebraMap R T₀ f2 := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ e - Polynomial.C f2)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    exact sub_eq_zero.mp hr
  have hzT_pow : zT ^ e = algebraMap E₀ T (algebraMap R E₀ f2) := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ e - Polynomial.C (algebraMap R E₀ f2))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    exact sub_eq_zero.mp hr
  have _ : Algebra.Etale S₀ (TensorProduct R S₀ E₀) := Algebra.Etale.baseChange R E₀ S₀
  have _ : Algebra.Smooth O (TensorProduct R S₀ E₀) := Algebra.Smooth.comp O S₀ (TensorProduct R S₀ E₀)
  let e_to_TSE : E₀ →ₐ[O] TensorProduct R S₀ E₀ :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S₀)).restrictScalars O
  have htE : Polynomial.eval₂ (e_to_TSE : E₀ →+* TensorProduct R S₀ E₀) (zS₀ ⊗ₜ[R] (1 : E₀))
      (Polynomial.X ^ e - Polynomial.C (algebraMap R E₀ f2)) = 0 := by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
    have h1 : zS₀ ^ e = algebraMap R S₀ f2 := by
      rw [show zS₀ ^ e = algebraMap T₀ S₀ (z₀ ^ e) from (map_pow _ _ _).symm, hz₀_pow,
        ← IsScalarTower.algebraMap_apply R T₀ S₀]
    rw [h1]
    change (algebraMap R S₀ f2) ⊗ₜ[R] (1 : E₀) = (1 : S₀) ⊗ₜ[R] (algebraMap R E₀ f2)
    rw [← mul_one (algebraMap R S₀ f2), ← Algebra.smul_def, _root_.TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  let tToTSE : T →ₐ[O] TensorProduct R S₀ E₀ :=
    AdjoinRoot.liftAlgHom _ e_to_TSE (zS₀ ⊗ₜ[R] (1 : E₀)) htE
  have hdT_u : IsUnit (tToTSE (2 * xT + 11)) := by
    have hx : tToTSE xT = xS₀ ⊗ₜ[R] (1 : E₀) := by
      dsimp only [tToTSE, xT]
      change AdjoinRoot.liftAlgHom _ e_to_TSE _ _ (AdjoinRoot.of _ _) = _
      rw [AdjoinRoot.liftAlgHom_of]
      have hx' : algebraMap R S₀ (algebraMap (Polynomial O) R Polynomial.X) = xS₀ :=
        IsScalarTower.algebraMap_apply R T₀ S₀ _
      change (1 : S₀) ⊗ₜ[R] (algebraMap R E₀ (algebraMap (Polynomial O) R Polynomial.X)) = _
      rw [← hx', ← mul_one (algebraMap R S₀ _), ← Algebra.smul_def, _root_.TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    have h2x11 : tToTSE (2 * xT + 11) = Algebra.TensorProduct.includeLeftRingHom (2 * xS₀ + 11) := by
      rw [map_add, map_mul, map_ofNat, map_ofNat, hx]
      change 2 * Algebra.TensorProduct.includeLeftRingHom xS₀ + 11 =
        Algebra.TensorProduct.includeLeftRingHom (2 * xS₀ + 11)
      simp only [map_add, map_mul, map_ofNat]
    have hu : IsUnit (2 * xS₀ + 11) := by
      simpa [xS₀, map_add, map_mul, map_ofNat] using
        IsLocalization.Away.algebraMap_isUnit (S := S₀) (2 * x₀ + 11)
    rw [h2x11]
    exact hu.map Algebra.TensorProduct.includeLeftRingHom
  let fwd : L →ₐ[O] TensorProduct R S₀ E₀ :=
    IsLocalization.Away.liftAlgHom (2 * xT + 11) (f := tToTSE) hdT_u
  let t0ToL : T₀ →ₐ[O] L := AdjoinRoot.liftAlgHom _
    ((IsScalarTower.toAlgHom O E₀ L).comp (IsScalarTower.toAlgHom O R E₀)) (algebraMap T L zT) (by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero,
        ← map_pow, hzT_pow]
      rfl)
  let s0ToL : S₀ →ₐ[O] L := IsLocalization.Away.liftAlgHom (2 * x₀ + 11) (f := t0ToL) (by
    have hx : t0ToL x₀ = algebraMap T L xT := by
      dsimp only [t0ToL, x₀]
      change AdjoinRoot.liftAlgHom _ _ _ _ (AdjoinRoot.of _ _) = _
      rw [AdjoinRoot.liftAlgHom_of]; rfl
    have h2x : t0ToL (2 * x₀ + 11) = algebraMap T L (2 * xT + 11) := by
      simp only [map_add, map_mul, map_ofNat, hx]
    rw [h2x]
    exact IsLocalization.Away.algebraMap_isUnit (S := L) (2 * xT + 11))
  have hs0ToL_R : s0ToL.toRingHom.comp (algebraMap R S₀) = (algebraMap E₀ L).comp (algebraMap R E₀) := by
    apply RingHom.ext; intro r
    change s0ToL (algebraMap R S₀ r) = algebraMap E₀ L (algebraMap R E₀ r)
    rw [IsScalarTower.algebraMap_apply R T₀ S₀]
    dsimp only [s0ToL]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    dsimp only [t0ToL]
    change AdjoinRoot.liftAlgHom _ _ _ _ (AdjoinRoot.of _ r) = _
    rw [AdjoinRoot.liftAlgHom_of]; rfl
  let bwdRing : TensorProduct R S₀ E₀ →+* L :=
    Algebra.TensorProduct.liftRingHom s0ToL.toRingHom (algebraMap E₀ L) hs0ToL_R
  let bwd : TensorProduct R S₀ E₀ →ₐ[O] L :=
    { toRingHom := bwdRing, commutes' := fun o ↦ by
        change bwdRing ((algebraMap O S₀ o) ⊗ₜ[R] (1 : E₀)) = algebraMap O L o
        simp [bwdRing, map_one, mul_one, s0ToL.commutes] }
  have he_L : L ≃ₐ[O] TensorProduct R S₀ E₀ := by
    refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
    · apply AlgHom.toRingHom_injective; apply RingHom.ext; intro x
      induction x using TensorProduct.inductionOn with
      | tmul s y =>
        change fwd (bwdRing (s ⊗ₜ[R] y)) = s ⊗ₜ[R] y
        rw [Algebra.TensorProduct.liftRingHom_tmul]
        have hs : fwd (s0ToL s) = s ⊗ₜ[R] (1 : E₀) := by
          have hring : (fwd.toRingHom.comp s0ToL.toRingHom).comp (algebraMap T₀ S₀) =
              (Algebra.TensorProduct.includeLeftRingHom : S₀ →+* TensorProduct R S₀ E₀).comp
                (algebraMap T₀ S₀) := by
            apply AdjoinRoot.ringHom_ext
            · apply RingHom.ext; intro r
              have hr1 : algebraMap T₀ S₀ (algebraMap R T₀ r) = algebraMap R S₀ r :=
                (IsScalarTower.algebraMap_apply R T₀ S₀ r).symm
              change fwd (s0ToL (algebraMap T₀ S₀ (algebraMap R T₀ r))) =
                (algebraMap T₀ S₀ (algebraMap R T₀ r)) ⊗ₜ[R] (1 : E₀)
              have hrL : s0ToL (algebraMap T₀ S₀ (algebraMap R T₀ r)) = algebraMap E₀ L (algebraMap R E₀ r) := by
                dsimp only [s0ToL]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
                dsimp only [t0ToL]
                change AdjoinRoot.liftAlgHom _ _ _ _ (AdjoinRoot.of _ r) = _
                rw [AdjoinRoot.liftAlgHom_of]; rfl
              rw [hrL, hr1]
              change fwd (algebraMap T L (algebraMap E₀ T (algebraMap R E₀ r))) = _
              dsimp only [fwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
              have hte := AdjoinRoot.liftAlgHom_of (Polynomial.X ^ e - Polynomial.C (algebraMap R E₀ f2))
                e_to_TSE (zS₀ ⊗ₜ[R] (1 : E₀)) htE (algebraMap R E₀ r)
              change tToTSE (algebraMap E₀ T (algebraMap R E₀ r)) = _ at hte
              change tToTSE (algebraMap E₀ T (algebraMap R E₀ r)) = _
              rw [hte]
              change (1 : S₀) ⊗ₜ[R] (algebraMap R E₀ r) = (algebraMap R S₀ r) ⊗ₜ[R] (1 : E₀)
              rw [← mul_one (algebraMap R S₀ r), ← Algebra.smul_def, _root_.TensorProduct.smul_tmul,
                Algebra.smul_def, mul_one]
            · change fwd (s0ToL (algebraMap T₀ S₀ z₀)) = zS₀ ⊗ₜ[R] (1 : E₀)
              have hs0z : s0ToL (algebraMap T₀ S₀ z₀) = algebraMap T L zT := by
                dsimp only [s0ToL]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
                dsimp only [t0ToL, z₀]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
              rw [hs0z]
              dsimp only [fwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
              exact AdjoinRoot.liftAlgHom_root _ _ _ _
          exact congrArg (fun h : S₀ →+* TensorProduct R S₀ E₀ ↦ h s)
            (IsLocalization.ringHom_ext (.powers (2 * x₀ + 11)) hring)
        have hy : fwd (algebraMap E₀ L y) = (1 : S₀) ⊗ₜ[R] y := by
          change fwd (algebraMap T L (algebraMap E₀ T y)) = _
          dsimp only [fwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          exact AdjoinRoot.liftAlgHom_of _ _ _ _ y
        change fwd (s0ToL s * algebraMap E₀ L y) = s ⊗ₜ[R] y
        rw [map_mul, hs, hy, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y hx hy => simp [map_add, hx, hy]
    · apply AlgHom.toRingHom_injective; apply IsLocalization.ringHom_ext (.powers (2 * xT + 11))
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro y
        change bwdRing (fwd (algebraMap T L (algebraMap E₀ T y))) = algebraMap T L (algebraMap E₀ T y)
        have hf : fwd (algebraMap T L (algebraMap E₀ T y)) = (1 : S₀) ⊗ₜ[R] y := by
          dsimp only [fwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          exact AdjoinRoot.liftAlgHom_of _ _ _ _ y
        rw [hf, Algebra.TensorProduct.liftRingHom_tmul, map_one, one_mul]; rfl
      · change bwdRing (fwd (algebraMap T L zT)) = algebraMap T L zT
        have hfz : fwd (algebraMap T L zT) = zS₀ ⊗ₜ[R] (1 : E₀) := by
          dsimp only [fwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          exact AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [hfz, Algebra.TensorProduct.liftRingHom_tmul, map_one, mul_one]
        change s0ToL (algebraMap T₀ S₀ z₀) = _
        dsimp only [s0ToL, zS₀]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        dsimp only [t0ToL, z₀]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
  exact Algebra.Smooth.of_equiv he_L.symm

private lemma cusp₂_awayDeriv_smooth {O E₀ : Type} [CommRing O] [CommRing E₀] [Algebra O E₀]
    [Algebra (cuspBase₂ O) E₀] [IsScalarTower O (cuspBase₂ O) E₀]
    [Algebra.Etale (cuspBase₂ O) E₀] (e : ℕ) :
    let R := cuspBase₂ O
    let T := TauCeti.standardTameCover E₀ (algebraMap R E₀ (cuspParam₂ O)) e
    let xT : T := algebraMap E₀ T (algebraMap R E₀ (algebraMap (Polynomial O) R Polynomial.X))
    Algebra.Smooth O (Localization.Away (2 * xT + 11)) := by
  let R := cuspBase₂ O
  let f2 := cuspParam₂ O
  let T₀ := TauCeti.standardTameCover R f2 e
  let z₀ : T₀ := AdjoinRoot.root _
  let x₀ : T₀ := algebraMap R T₀ (algebraMap (Polynomial O) R Polynomial.X)
  let S₀ := Localization.Away (2 * x₀ + 11)
  have _ : Algebra.Smooth O (Polynomial O) := smooth_polynomial
  let P₂ : StandardEtalePair (Polynomial O) :=
    { f := Polynomial.X ^ 2 + 11 * Polynomial.X - Polynomial.C (1 + Polynomial.X ^ e)
      monic_f := monic_quad_sub (1 + Polynomial.X ^ e)
      g := Polynomial.X * (2 * Polynomial.X + 11)
      cond := by
        refine ⟨Polynomial.X, 0, 1, ?_⟩
        rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C, sub_zero]
        simp; ring }
  have _ : Algebra.Etale (Polynomial O) P₂.Ring := inferInstance
  let zS₀ : S₀ := algebraMap T₀ S₀ z₀
  let xS₀ : S₀ := algebraMap T₀ S₀ x₀
  let ozToS₀ : Polynomial O →ₐ[O] S₀ := Polynomial.aeval zS₀
  let _ : Algebra (Polynomial O) S₀ := ozToS₀.toRingHom.toAlgebra
  have hz₀_pow : z₀ ^ e = algebraMap R T₀ f2 := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ e - Polynomial.C f2)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    exact sub_eq_zero.mp hr
  have hP₂_map : Polynomial.aeval xS₀ P₂.f = 0 ∧ IsUnit (Polynomial.aeval xS₀ P₂.g) := by
    refine ⟨?_, ?_⟩
    · have hzS₀_pow : zS₀ ^ e = xS₀ ^ 2 + 11 * xS₀ - 1 := by
        have h : zS₀ ^ e = algebraMap T₀ S₀ (z₀ ^ e) := (map_pow _ _ _).symm
        rw [h, hz₀_pow]
        change algebraMap T₀ S₀ (algebraMap R T₀ (algebraMap (Polynomial O) R
          (Polynomial.X ^ 2 + 11 * Polynomial.X - 1))) = xS₀ ^ 2 + 11 * xS₀ - 1
        simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_one]; rfl
      simp only [P₂, map_sub, map_add, map_pow, map_mul, map_ofNat, Polynomial.aeval_X,
        Polynomial.aeval_C]
      change xS₀ ^ 2 + 11 * xS₀ - (ozToS₀ 1 + ozToS₀ Polynomial.X ^ e) = 0
      simp only [ozToS₀, map_one, Polynomial.aeval_X]
      linear_combination -hzS₀_pow
    · simp only [P₂, map_mul, map_add, map_ofNat, Polynomial.aeval_X]
      have hx_u : IsUnit xS₀ :=
        ((IsLocalization.Away.algebraMap_isUnit (S := R) Polynomial.X).map (algebraMap R T₀)).map
          (algebraMap T₀ S₀)
      have hd_u : IsUnit (2 * xS₀ + 11) := by
        simpa [xS₀, map_add, map_mul, map_ofNat] using
          IsLocalization.Away.algebraMap_isUnit (S := S₀) (2 * x₀ + 11)
      exact hx_u.mul hd_u
  let p2ToS₀ : P₂.Ring →ₐ[Polynomial O] S₀ := P₂.lift xS₀ hP₂_map
  have hP₂_u : IsUnit P₂.X ∧ IsUnit (2 * P₂.X + 11) := by
    have hg := P₂.hasMap_X.2
    simp only [P₂, Polynomial.aeval_mul, Polynomial.aeval_X, Polynomial.aeval_add, map_ofNat] at hg
    exact ⟨isUnit_of_mul_isUnit_left hg, isUnit_of_mul_isUnit_right hg⟩
  let _ : Algebra O P₂.Ring :=
    ((algebraMap (Polynomial O) P₂.Ring).comp (algebraMap O (Polynomial O))).toAlgebra
  have _ : IsScalarTower O (Polynomial O) P₂.Ring := ⟨fun o p x ↦ by
    simp only [Algebra.smul_def, map_mul, mul_assoc]; rfl⟩
  let rToP2 : R →ₐ[O] P₂.Ring := IsLocalization.Away.liftAlgHom Polynomial.X (f := Polynomial.aeval P₂.X)
    (by simpa using hP₂_u.1)
  let zP2 : P₂.Ring := algebraMap (Polynomial O) P₂.Ring Polynomial.X
  let t0ToP2 : T₀ →ₐ[O] P₂.Ring := AdjoinRoot.liftAlgHom _ rToP2 zP2 (by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    have hfx := P₂.hasMap_X.1
    simp only [P₂, Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_add,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_ofNat, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at hfx
    have hrX : rToP2 (algebraMap (Polynomial O) R Polynomial.X) = P₂.X := by
      dsimp only [rToP2]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp
    have hrf : rToP2 f2 = P₂.X ^ 2 + 11 * P₂.X - 1 := by
      have hrX' : rToP2 (algebraMap (Polynomial O) (cuspBase₂ O) Polynomial.X) = P₂.X := hrX
      simp only [f2, cuspParam₂, map_sub, map_add, map_pow, map_mul, map_ofNat, map_one, hrX']
    change zP2 ^ e = rToP2 f2
    have hzP2 : algebraMap (Polynomial O) P₂.Ring (1 + Polynomial.X ^ e) = 1 + zP2 ^ e := by
      simp only [map_add, map_one, map_pow]; rfl
    rw [hzP2] at hfx
    rw [hrf]; linear_combination -hfx)
  let s0ToP2 : S₀ →ₐ[O] P₂.Ring := IsLocalization.Away.liftAlgHom (2 * x₀ + 11) (f := t0ToP2) (by
    have hx0 : t0ToP2 x₀ = P₂.X := by
      change t0ToP2 (AdjoinRoot.of _ (algebraMap (Polynomial O) R Polynomial.X)) = _
      rw [AdjoinRoot.liftAlgHom_of]
      dsimp only [rToP2]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp
    have h2x0 : t0ToP2 (2 * x₀ + 11) = 2 * P₂.X + 11 := by
      simp only [map_add, map_mul, map_ofNat, hx0]
    rw [h2x0]; exact hP₂_u.2)
  let p2ToS₀O : P₂.Ring →ₐ[O] S₀ :=
    { toRingHom := p2ToS₀.toRingHom
      commutes' := fun o ↦ by
        change p2ToS₀ (algebraMap (Polynomial O) P₂.Ring (algebraMap O (Polynomial O) o)) =
          algebraMap O S₀ o
        rw [p2ToS₀.commutes]
        change ozToS₀ (algebraMap O (Polynomial O) o) = _
        exact ozToS₀.commutes o }
  have heS₀ : P₂.Ring ≃ₐ[O] S₀ := by
    refine AlgEquiv.ofAlgHom p2ToS₀O s0ToP2 ?_ ?_
    · apply AlgHom.toRingHom_injective; apply IsLocalization.ringHom_ext (.powers (2 * x₀ + 11))
      apply AdjoinRoot.ringHom_ext
      · apply IsLocalization.ringHom_ext (R := Polynomial O) (.powers Polynomial.X); apply Polynomial.ringHom_ext'
        · apply RingHom.ext; intro o
          have ho : algebraMap (Polynomial O) R (Polynomial.C o) = algebraMap O R o :=
            (IsScalarTower.algebraMap_apply O (Polynomial O) R o).symm
          have h1 : s0ToP2 (algebraMap T₀ S₀ (algebraMap R T₀ (algebraMap O R o))) = algebraMap O P₂.Ring o := by
            rw [← IsScalarTower.algebraMap_apply O R T₀, ← IsScalarTower.algebraMap_apply O T₀ S₀,
              AlgHom.commutes]
          change p2ToS₀ (s0ToP2 (algebraMap T₀ S₀ (algebraMap R T₀ (algebraMap (Polynomial O) R (Polynomial.C o))))) =
            algebraMap T₀ S₀ (algebraMap R T₀ (algebraMap (Polynomial O) R (Polynomial.C o)))
          rw [ho, h1]
          change p2ToS₀ (algebraMap (Polynomial O) P₂.Ring (algebraMap O (Polynomial O) o)) =
            algebraMap T₀ S₀ (algebraMap R T₀ (algebraMap O R o))
          rw [p2ToS₀.commutes]
          change ozToS₀ (algebraMap O (Polynomial O) o) = _
          rw [ozToS₀.commutes, ← IsScalarTower.algebraMap_apply O R T₀,
            ← IsScalarTower.algebraMap_apply O T₀ S₀]
        · change p2ToS₀ (s0ToP2 xS₀) = xS₀
          have hx1 : s0ToP2 xS₀ = P₂.X := by
            dsimp only [s0ToP2, xS₀]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
            change t0ToP2 (AdjoinRoot.of _ (algebraMap (Polynomial O) R Polynomial.X)) = _
            rw [AdjoinRoot.liftAlgHom_of]
            dsimp only [rToP2]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp
          rw [hx1]; exact P₂.lift_X xS₀ hP₂_map
      · change p2ToS₀ (s0ToP2 zS₀) = zS₀
        dsimp only [s0ToP2, zS₀]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        have hzP : t0ToP2 z₀ = zP2 := AdjoinRoot.liftAlgHom_root _ _ _ _
        change p2ToS₀ (t0ToP2 z₀) = zS₀
        rw [hzP]
        change p2ToS₀ (algebraMap (Polynomial O) P₂.Ring Polynomial.X) = zS₀
        rw [p2ToS₀.commutes]; change ozToS₀ Polynomial.X = zS₀; simp [ozToS₀]
    · have hpoly : (s0ToP2.toRingHom.comp p2ToS₀.toRingHom).comp (algebraMap (Polynomial O) P₂.Ring) =
          algebraMap (Polynomial O) P₂.Ring := by
        apply Polynomial.ringHom_ext'
        · apply RingHom.ext; intro o
          change s0ToP2 (p2ToS₀ (algebraMap (Polynomial O) P₂.Ring (algebraMap O (Polynomial O) o))) =
            algebraMap O P₂.Ring o
          rw [p2ToS₀.commutes]
          change s0ToP2 (ozToS₀ (algebraMap O (Polynomial O) o)) = _
          rw [ozToS₀.commutes, s0ToP2.commutes]
        · change s0ToP2 (p2ToS₀ (algebraMap (Polynomial O) P₂.Ring Polynomial.X)) = _
          rw [p2ToS₀.commutes]
          change s0ToP2 (ozToS₀ Polynomial.X) = _; dsimp only [ozToS₀]; rw [Polynomial.aeval_X]
          dsimp only [s0ToP2, zS₀]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          exact AdjoinRoot.liftAlgHom_root _ _ _ _
      let compP : P₂.Ring →ₐ[Polynomial O] P₂.Ring :=
        { toRingHom := s0ToP2.toRingHom.comp p2ToS₀.toRingHom
          commutes' := fun q ↦ RingHom.congr_fun hpoly q }
      have hcomp : compP = AlgHom.id (Polynomial O) P₂.Ring := by
        apply P₂.hom_ext
        change s0ToP2 (p2ToS₀ P₂.X) = P₂.X
        have hx : p2ToS₀ P₂.X = xS₀ := P₂.lift_X xS₀ hP₂_map
        rw [hx]
        dsimp only [s0ToP2, xS₀]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        change t0ToP2 (AdjoinRoot.of _ (algebraMap (Polynomial O) R Polynomial.X)) = _
        rw [AdjoinRoot.liftAlgHom_of]
        dsimp only [rToP2]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp
      exact AlgHom.ext fun x ↦ AlgHom.congr_fun hcomp x
  have _ : Algebra.Smooth O P₂.Ring := Algebra.Smooth.comp O (Polynomial O) P₂.Ring
  have _ : Algebra.Smooth O S₀ := Algebra.Smooth.of_equiv heS₀
  exact cusp₂_awayDeriv_tensor (S₀ := S₀) e

lemma cusp₂_tame_smooth {O : Type} [CommRing O] (h5 : IsUnit (5 : O))
    (E₀ : Type) [CommRing E₀] [Algebra O E₀] [Algebra (cuspBase₂ O) E₀]
    [IsScalarTower O (cuspBase₂ O) E₀] [Algebra.Etale (cuspBase₂ O) E₀]
    (e : ℕ) (he1 : 1 ≤ e) (he : IsUnit (e : E₀)) :
    Smooth (Spec.algebraMap O (TauCeti.standardTameCover E₀
      (algebraMap (cuspBase₂ O) E₀ (cuspParam₂ O)) e)) := by
  let R := cuspBase₂ O
  let f2 := cuspParam₂ O
  let T := TauCeti.standardTameCover E₀ (algebraMap R E₀ f2) e
  let zT : T := AdjoinRoot.root _
  let xT : T := algebraMap E₀ T (algebraMap R E₀ (algebraMap (Polynomial O) R Polynomial.X))
  rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
  refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap O T) ({zT, 2 * xT + 11} : Set T) ?_ ?_
  · rw [Ideal.eq_top_iff_one]
    have hz_pow : zT ^ e = xT ^ 2 + 11 * xT - 1 := by
      have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ e - Polynomial.C (algebraMap R E₀ f2))
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
      change zT ^ e - algebraMap E₀ T (algebraMap R E₀ f2) = 0 at hr
      rw [sub_eq_zero.mp hr]
      change algebraMap E₀ T (algebraMap R E₀ (algebraMap (Polynomial O) R
        (Polynomial.X ^ 2 + 11 * Polynomial.X - 1))) = xT ^ 2 + 11 * xT - 1
      simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_one]; rfl
    have hu125 : IsUnit (125 : T) := by
      simpa [show (5 : O) ^ 3 = 125 by norm_num, map_ofNat] using (h5.pow 3).map (algebraMap O T)
    let u := hu125.unit
    have hid : ((u⁻¹ : Tˣ) : T) * (2 * xT + 11) * (2 * xT + 11) +
        (-4 * ((u⁻¹ : Tˣ) : T) * zT ^ (e - 1)) * zT = 1 := by
      have hze : zT ^ (e - 1) * zT = zT ^ e := by rw [← pow_succ, Nat.sub_add_cancel he1]
      have hmul : ((u⁻¹ : Tˣ) : T) * 125 = 1 := u.inv_mul
      linear_combination -4 * ((u⁻¹ : Tˣ) : T) * hz_pow - 4 * ((u⁻¹ : Tˣ) : T) * hze + hmul
    rw [← hid]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · intro r
    have hsmooth : ∀ (r' : T), r' ∈ ({zT, 2 * xT + 11} : Set T) →
        RingHom.Smooth ((algebraMap T (Localization.Away r')).comp (algebraMap O T)) := by
      rintro r' (rfl | rfl)
      · rw [← IsScalarTower.algebraMap_eq O T (Localization.Away zT), RingHom.smooth_algebraMap]
        exact cusp₂_awayZ_smooth e he1 he
      · rw [← IsScalarTower.algebraMap_eq O T (Localization.Away (2 * xT + 11)),
          RingHom.smooth_algebraMap]
        exact cusp₂_awayDeriv_smooth e
    exact hsmooth r.1 r.2

end Lib.HilbertModularForms.Geometry.Classical.X1
