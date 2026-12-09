module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspCharts
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspTame13
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspChart2
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Tame-Cover Smoothness on `D(Z)` for the Second Cusp Chart (`t² + 11t - 1 = 0`)

Proves `cusp₂_awayZ_smooth` by identifying `Spec (standardTameCover E₀ f₂ e)[Z⁻¹]` with a
standard étale cover `X^e - f₂` over `E₀[f₂⁻¹]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Polynomial

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma cusp₂_awayZ_smooth {O E₀ : Type} [CommRing O] [CommRing E₀] [Algebra O E₀]
    [Algebra (cuspBase₂ O) E₀] [IsScalarTower O (cuspBase₂ O) E₀]
    [Algebra.Etale (cuspBase₂ O) E₀] (e : ℕ) (he1 : 1 ≤ e) (he : IsUnit (e : E₀)) :
    let T := TauCeti.standardTameCover E₀ (algebraMap (cuspBase₂ O) E₀ (cuspParam₂ O)) e
    Algebra.Smooth O (Localization.Away (AdjoinRoot.root
      (Polynomial.X ^ e - Polynomial.C (algebraMap (cuspBase₂ O) E₀ (cuspParam₂ O))) : T)) := by
  let R := cuspBase₂ O
  let f2 := cuspParam₂ O
  let T := TauCeti.standardTameCover E₀ (algebraMap R E₀ f2) e
  let zT : T := AdjoinRoot.root _
  let E₀' := Localization.Away (algebraMap R E₀ f2)
  have _ : Algebra.Smooth O (Polynomial O) := smooth_polynomial
  have _ : Algebra.Smooth O R := smooth_localizationAway (Polynomial.X : Polynomial O) R
  have _ : Algebra.Smooth O E₀ := Algebra.Smooth.comp O R E₀
  have _ : Algebra.Smooth O E₀' := smooth_localizationAway (algebraMap R E₀ f2) E₀'
  let f2' : E₀' := algebraMap E₀ E₀' (algebraMap R E₀ f2)
  have hf2'_unit : IsUnit f2' := IsLocalization.Away.algebraMap_isUnit (S := E₀') (algebraMap R E₀ f2)
  have he'_unit : IsUnit (e : E₀') := by simpa [map_natCast] using he.map (algebraMap E₀ E₀')
  let P₁ : StandardEtalePair E₀' :=
    { f := Polynomial.X ^ e - Polynomial.C f2'
      monic_f := Polynomial.monic_X_pow_sub_C f2' (Nat.ne_zero_of_lt he1)
      g := 1
      cond := by
        refine ⟨Polynomial.C (((he'_unit.unit⁻¹ : E₀'ˣ) : E₀') * ((hf2'_unit.unit⁻¹ : E₀'ˣ) : E₀')) *
            Polynomial.X, -Polynomial.C ((hf2'_unit.unit⁻¹ : E₀'ˣ) : E₀'), 1, ?_⟩
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, pow_one]
        have he_mul : Polynomial.C (e : E₀') * Polynomial.C ((he'_unit.unit⁻¹ : E₀'ˣ) : E₀') = 1 := by
          rw [← map_mul, he'_unit.mul_val_inv, map_one]
        have hf_mul : Polynomial.C f2' * Polynomial.C ((hf2'_unit.unit⁻¹ : E₀'ˣ) : E₀') = 1 := by
          rw [← map_mul, hf2'_unit.mul_val_inv, map_one]
        have hX : (Polynomial.X : Polynomial E₀') ^ (e - 1) * Polynomial.X = Polynomial.X ^ e := by
          rw [← pow_succ, Nat.sub_add_cancel he1]
        have hstep : (Polynomial.C (e : E₀') * Polynomial.X ^ (e - 1)) *
            (Polynomial.C ((he'_unit.unit⁻¹ : E₀'ˣ) : E₀') * Polynomial.C ((hf2'_unit.unit⁻¹ : E₀'ˣ) : E₀') *
              Polynomial.X) = Polynomial.X ^ e * Polynomial.C ((hf2'_unit.unit⁻¹ : E₀'ˣ) : E₀') := by
          calc (Polynomial.C (e : E₀') * Polynomial.X ^ (e - 1)) *
                (Polynomial.C ((he'_unit.unit⁻¹ : E₀'ˣ) : E₀') * Polynomial.C ((hf2'_unit.unit⁻¹ : E₀'ˣ) : E₀') *
                  Polynomial.X)
              = (Polynomial.C (e : E₀') * Polynomial.C ((he'_unit.unit⁻¹ : E₀'ˣ) : E₀')) *
                  ((Polynomial.X : Polynomial E₀') ^ (e - 1) * Polynomial.X) *
                    Polynomial.C ((hf2'_unit.unit⁻¹ : E₀'ˣ) : E₀') := by ring
            _ = Polynomial.X ^ e * Polynomial.C ((hf2'_unit.unit⁻¹ : E₀'ˣ) : E₀') := by rw [he_mul, hX, one_mul]
        rw [map_mul, hstep]
        linear_combination hf_mul }
  have _ : Algebra.Etale E₀' (AdjoinRoot P₁.f) := etale_adjoinRoot_of_standardEtalePair P₁ rfl
  let L := Localization.Away zT
  have hzT_pow : zT ^ e = algebraMap E₀ T (algebraMap R E₀ f2) := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ e - Polynomial.C (algebraMap R E₀ f2))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    exact sub_eq_zero.mp hr
  have hf2L_unit : IsUnit ((IsScalarTower.toAlgHom O E₀ L) (algebraMap R E₀ f2)) := by
    have hpow : (algebraMap T L zT) ^ e = algebraMap E₀ L (algebraMap R E₀ f2) := by rw [← map_pow, hzT_pow]; rfl
    change IsUnit (algebraMap E₀ L (algebraMap R E₀ f2))
    rw [← hpow]; exact (IsLocalization.Away.algebraMap_isUnit (S := L) zT).pow e
  let e0'ToL : E₀' →ₐ[O] L := IsLocalization.Away.liftAlgHom (algebraMap R E₀ f2)
    (f := IsScalarTower.toAlgHom O E₀ L) hf2L_unit
  let _ : Algebra E₀' L := e0'ToL.toRingHom.toAlgebra
  have _ : IsScalarTower O E₀' L := ⟨fun o x l ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
    change e0'ToL (algebraMap O E₀' o) * e0'ToL x * l = algebraMap O L o * (e0'ToL x * l)
    rw [e0'ToL.commutes, mul_assoc]⟩
  have hze_L : Polynomial.eval₂ (algebraMap E₀' L) (algebraMap T L zT) P₁.f = 0 := by
    simp only [P₁, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero,
      ← map_pow, hzT_pow]
    have he0 : e0'ToL (algebraMap E₀ E₀' (algebraMap R E₀ f2)) = algebraMap E₀ L (algebraMap R E₀ f2) := by
      dsimp only [e0'ToL]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
    change algebraMap T L (algebraMap E₀ T (algebraMap R E₀ f2)) =
      e0'ToL (algebraMap E₀ E₀' (algebraMap R E₀ f2))
    rw [he0]; rfl
  let fwd : AdjoinRoot P₁.f →ₐ[E₀'] L :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId E₀' L) (algebraMap T L zT) hze_L
  let root1 : AdjoinRoot P₁.f := AdjoinRoot.root P₁.f
  have hroot1_pow : root1 ^ e = algebraMap E₀' (AdjoinRoot P₁.f) f2' := by
    have hr := AdjoinRoot.eval₂_root P₁.f
    simp only [P₁, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    exact sub_eq_zero.mp hr
  have hroot1_unit : IsUnit root1 := by
    refine isUnit_of_pow_ne_zero (Nat.ne_zero_of_lt he1) ?_
    rw [hroot1_pow]; exact hf2'_unit.map (algebraMap E₀' _)
  let tToAdj : T →ₐ[O] AdjoinRoot P₁.f :=
    AdjoinRoot.liftAlgHom _ ((IsScalarTower.toAlgHom O E₀' (AdjoinRoot P₁.f)).comp
      (IsScalarTower.toAlgHom O E₀ E₀')) root1 (by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
        rw [hroot1_pow]
        change algebraMap E₀' (AdjoinRoot P₁.f) (algebraMap E₀ E₀' (algebraMap R E₀ f2)) =
          (IsScalarTower.toAlgHom O E₀' (AdjoinRoot P₁.f))
            ((IsScalarTower.toAlgHom O E₀ E₀') (algebraMap R E₀ f2))
        rfl)
  let bwd : L →ₐ[O] AdjoinRoot P₁.f := IsLocalization.Away.liftAlgHom zT (f := tToAdj) (by
    rw [show tToAdj zT = root1 from AdjoinRoot.liftAlgHom_root _ _ _ _]; exact hroot1_unit)
  have he_equiv : AdjoinRoot P₁.f ≃ₐ[O] L := by
    refine AlgEquiv.ofAlgHom (fwd.restrictScalars O) bwd ?_ ?_
    · apply AlgHom.toRingHom_injective; apply IsLocalization.ringHom_ext (.powers zT)
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro y
        have hy1 : bwd (algebraMap T L (algebraMap E₀ T y)) =
            algebraMap E₀' (AdjoinRoot P₁.f) (algebraMap E₀ E₀' y) := by
          dsimp only [bwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          exact AdjoinRoot.liftAlgHom_of _ _ _ _ y
        have he0 : e0'ToL (algebraMap E₀ E₀' y) = algebraMap E₀ L y := by
          dsimp only [e0'ToL]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
        change fwd (bwd (algebraMap T L (algebraMap E₀ T y))) = algebraMap T L (algebraMap E₀ T y)
        rw [hy1, AlgHom.commutes]; exact he0
      · change fwd (bwd (algebraMap T L zT)) = algebraMap T L zT
        dsimp only [bwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        change fwd (tToAdj zT) = _
        have ht : tToAdj zT = root1 := AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [ht]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
    · apply AlgHom.toRingHom_injective; apply AdjoinRoot.ringHom_ext
      · apply IsLocalization.ringHom_ext (.powers (algebraMap R E₀ f2))
        apply RingHom.ext; intro y
        have he0 : e0'ToL (algebraMap E₀ E₀' y) = algebraMap E₀ L y := by
          dsimp only [e0'ToL]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
        change bwd (fwd (algebraMap E₀' (AdjoinRoot P₁.f) (algebraMap E₀ E₀' y))) = _
        rw [AlgHom.commutes]; change bwd (e0'ToL (algebraMap E₀ E₀' y)) = _
        rw [he0]; change bwd (algebraMap T L (algebraMap E₀ T y)) = _
        dsimp only [bwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        exact AdjoinRoot.liftAlgHom_of _ _ _ _ y
      · change bwd (fwd root1) = root1
        have hfr : fwd root1 = algebraMap T L zT := AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [hfr]; dsimp only [bwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have _ : Algebra.Smooth O (AdjoinRoot P₁.f) := Algebra.Smooth.comp O E₀' (AdjoinRoot P₁.f)
  exact Algebra.Smooth.of_equiv he_equiv

end Lib.HilbertModularForms.Geometry.Classical.X1
