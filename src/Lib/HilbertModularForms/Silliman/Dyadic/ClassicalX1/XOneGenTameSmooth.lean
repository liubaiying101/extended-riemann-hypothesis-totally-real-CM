module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenEtale
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Smoothness of Tame Covers over `cuspBaseJ O`

Proves `algebraSmooth_standardTameCover_cuspBaseJ` via the `O`-algebra isomorphism
`standardTameCover (cuspBaseJ O) (cuspParamJ O) e ≃ₐ[O] Localization.Away (1 + 1728 * X ^ e : O[X])`,
and upgrades it to any étale `cuspBaseJ O`-algebra `E₁` (`smooth_standardTameCover_cuspJ`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial
  TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section TameSmoothCuspJ

lemma algebraSmooth_standardTameCover_cuspBaseJ (O : Type) [CommRing O] (e : ℕ) (he : 1 ≤ e) :
    Algebra.Smooth O (TauCeti.standardTameCover (cuspBaseJ O) (cuspParamJ O) e) := by
  let R := cuspBaseJ O
  let T₀ := TauCeti.standardTameCover R (cuspParamJ O) e
  let S := Localization.Away (1 + 1728 * X ^ e : Polynomial O)
  have _ : Algebra.Smooth O (Polynomial O) := ⟨inferInstance, inferInstance⟩
  have _ : Algebra.Smooth (Polynomial O) S :=
    Algebra.Smooth.of_isLocalization_Away (1 + 1728 * X ^ e : Polynomial O)
  have _ : Algebra.Smooth O S := Algebra.Smooth.comp O (Polynomial O) S
  let xS : S := algebraMap (Polynomial O) S X
  have h1728 : IsUnit (aeval (xS ^ e) (1 + 1728 * X : Polynomial O)) := by
    simp only [map_add, map_one, map_mul, map_ofNat, aeval_X]
    have h1 : (1 + 1728 * xS ^ e : S) =
        algebraMap (Polynomial O) S (1 + 1728 * X ^ e) := by
      simp only [xS, map_add, map_one, map_mul, map_pow, map_ofNat]
    rw [h1]
    exact IsLocalization.Away.algebraMap_isUnit _
  let φR : R →ₐ[O] S := IsLocalization.Away.liftAlgHom (1 + 1728 * X : Polynomial O) h1728
  let _ : Algebra R S := φR.toRingHom.toAlgebra
  have _ : IsScalarTower O R S := .of_algebraMap_eq fun r ↦ (φR.commutes r).symm
  have hrel : aeval xS (X ^ e - C (cuspParamJ O)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    change xS ^ e = φR (algebraMap (Polynomial O) R X)
    dsimp only [φR]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact (aeval_X _).symm
  let fwd : T₀ →ₐ[O] S :=
    (AdjoinRoot.liftAlgHom (X ^ e - C (cuspParamJ O)) (Algebra.ofId R S) xS hrel).restrictScalars O
  let f_poly : Polynomial O →ₐ[O] T₀ :=
    Polynomial.aeval (AdjoinRoot.root (X ^ e - C (cuspParamJ O)))
  have hz_pow : (AdjoinRoot.root (X ^ e - C (cuspParamJ O)) : T₀) ^ e =
      algebraMap R T₀ (cuspParamJ O) := by
    have h := AdjoinRoot.eval₂_root (X ^ e - C (cuspParamJ O))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
    exact sub_eq_zero.mp h
  have hf_u : IsUnit (f_poly (1 + 1728 * X ^ e : Polynomial O)) := by
    simp only [map_add, map_one, map_mul, map_pow, map_ofNat, f_poly, aeval_X, hz_pow]
    have h1 : 1 + 1728 * algebraMap R T₀ (cuspParamJ O) =
        algebraMap R T₀ (algebraMap (Polynomial O) R (1 + 1728 * X)) := by
      simp only [map_add, map_one, map_mul, map_ofNat]; rfl
    rw [h1]
    exact (IsLocalization.Away.algebraMap_isUnit (1 + 1728 * X : Polynomial O)).map _
  let bwd : S →ₐ[O] T₀ := IsLocalization.Away.liftAlgHom (1 + 1728 * X ^ e : Polynomial O) hf_u
  have hfwd_x : fwd (AdjoinRoot.root _) = xS :=
    AdjoinRoot.liftAlgHom_root (X ^ e - C (cuspParamJ O)) (Algebra.ofId R S) xS hrel
  have hbwd_x : bwd xS = AdjoinRoot.root _ := by
    dsimp only [bwd, xS]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact aeval_X _
  let e_iso : T₀ ≃ₐ[O] S :=
    AlgEquiv.ofAlgHom fwd bwd
      (by
        apply AlgHom.toRingHom_injective
        refine IsLocalization.ringHom_ext (Submonoid.powers (1 + 1728 * X ^ e : Polynomial O)) ?_
        refine Polynomial.ringHom_ext' ?_ ?_
        · ext r
          change fwd (bwd (algebraMap O S r)) = algebraMap O S r
          rw [AlgHom.commutes, AlgHom.commutes]
        · change fwd (bwd xS) = xS; rw [hbwd_x, hfwd_x])
      (by
        apply AlgHom.toRingHom_injective
        apply AdjoinRoot.ringHom_ext
        · refine IsLocalization.ringHom_ext (Submonoid.powers (1 + 1728 * X : Polynomial O)) ?_
          refine Polynomial.ringHom_ext' ?_ ?_
          · ext r
            change bwd (fwd (algebraMap O T₀ r)) = algebraMap O T₀ r
            rw [AlgHom.commutes, AlgHom.commutes]
          · change bwd (fwd (algebraMap R T₀ (cuspParamJ O))) = algebraMap R T₀ (cuspParamJ O)
            have hpow_R : algebraMap R T₀ (cuspParamJ O) = (AdjoinRoot.root _) ^ e := hz_pow.symm
            rw [hpow_R, map_pow, map_pow, hfwd_x, hbwd_x]
        · change bwd (fwd (AdjoinRoot.root _)) = AdjoinRoot.root _
          rw [hfwd_x, hbwd_x])
  have _ := he
  exact Algebra.Smooth.of_equiv e_iso.symm

theorem smooth_standardTameCover_cuspJ {O E₁ : Type} [CommRing O] [CommRing E₁]
    [Algebra O E₁] [Algebra (cuspBaseJ O) E₁] [IsScalarTower O (cuspBaseJ O) E₁]
    [Algebra.Etale (cuspBaseJ O) E₁] (e : ℕ) (he : 1 ≤ e) :
    Smooth (Spec.algebraMap O (TauCeti.standardTameCover E₁
      (algebraMap (cuspBaseJ O) E₁ (cuspParamJ O)) e)) := by
  let R := cuspBaseJ O
  let T₀ := TauCeti.standardTameCover R (cuspParamJ O) e
  let T₁ := TauCeti.standardTameCover E₁ (algebraMap R E₁ (cuspParamJ O)) e
  have _ : Algebra.Smooth O T₀ := algebraSmooth_standardTameCover_cuspBaseJ O e he
  let z₀ : T₀ := AdjoinRoot.root (X ^ e - C (cuspParamJ O))
  let z₁ : T₁ := AdjoinRoot.root (X ^ e - C (algebraMap R E₁ (cuspParamJ O)))
  have hz₁_pow : z₁ ^ e = algebraMap E₁ T₁ (algebraMap R E₁ (cuspParamJ O)) := by
    have h := AdjoinRoot.eval₂_root (X ^ e - C (algebraMap R E₁ (cuspParamJ O)))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
    exact sub_eq_zero.mp h
  have hz₀_pow : z₀ ^ e = algebraMap R T₀ (cuspParamJ O) := by
    have h := AdjoinRoot.eval₂_root (X ^ e - C (cuspParamJ O))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
    exact sub_eq_zero.mp h
  let t₀To : T₀ →ₐ[R] T₁ :=
    AdjoinRoot.liftAlgHom (X ^ e - C (cuspParamJ O)) (Algebra.ofId R T₁) z₁ (by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      change z₁ ^ e = algebraMap R T₁ (cuspParamJ O)
      rw [hz₁_pow, IsScalarTower.algebraMap_apply R E₁ T₁])
  let fwd : T₀ ⊗[R] E₁ →ₐ[R] T₁ :=
    Algebra.TensorProduct.lift t₀To (IsScalarTower.toAlgHom R E₁ T₁) fun _ _ ↦ Commute.all _ _
  let toE₁ : E₁ →ₐ[R] T₀ ⊗[R] E₁ := Algebra.TensorProduct.includeRight
  let bwd : T₁ →ₐ[R] T₀ ⊗[R] E₁ :=
    AdjoinRoot.liftAlgHom (X ^ e - C (algebraMap R E₁ (cuspParamJ O))) toE₁ (z₀ ⊗ₜ[R] 1) (by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, Algebra.TensorProduct.tmul_pow, one_pow,
        hz₀_pow, sub_eq_zero]
      change (algebraMap R T₀ (cuspParamJ O)) ⊗ₜ[R] (1 : E₁) =
        (1 : T₀) ⊗ₜ[R] (algebraMap R E₁ (cuspParamJ O))
      rw [← mul_one (algebraMap R T₀ _), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one])
  have ht₀_root : t₀To z₀ = z₁ := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hbwd_root : bwd z₁ = z₀ ⊗ₜ[R] 1 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hcomp_R : ∀ e₁ : E₁, bwd (algebraMap E₁ T₁ e₁) = 1 ⊗ₜ[R] e₁ := fun e₁ ↦ by
    change AdjoinRoot.liftAlgHom _ toE₁ _ _ (AdjoinRoot.of _ e₁) = _
    rw [AdjoinRoot.liftAlgHom_of]; rfl
  let e_iso : (T₀ ⊗[R] E₁) ≃ₐ[R] T₁ :=
    AlgEquiv.ofAlgHom fwd bwd
      (by
        apply AlgHom.toRingHom_injective
        apply AdjoinRoot.ringHom_ext
        · refine RingHom.ext fun e₁ ↦ ?_
          change fwd (bwd (algebraMap E₁ T₁ e₁)) = algebraMap E₁ T₁ e₁
          rw [hcomp_R]
          dsimp only [fwd]
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
        · change fwd (bwd z₁) = z₁
          rw [hbwd_root]
          dsimp only [fwd]
          rw [Algebra.TensorProduct.lift_tmul, ht₀_root, map_one, mul_one])
      (by
        apply Algebra.TensorProduct.ext'
        intro t e₁
        change bwd (fwd (t ⊗ₜ[R] e₁)) = t ⊗ₜ[R] e₁
        have htm : fwd (t ⊗ₜ[R] e₁) = t₀To t * algebraMap E₁ T₁ e₁ := by
          dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul]; rfl
        rw [htm, map_mul]
        have hb_t : bwd (t₀To t) = t ⊗ₜ[R] (1 : E₁) := by
          have hc : (bwd.comp t₀To) = Algebra.TensorProduct.includeLeft := by
            apply AdjoinRoot.algHom_ext
            change bwd (t₀To z₀) = z₀ ⊗ₜ[R] (1 : E₁)
            rw [ht₀_root, hbwd_root]
          exact AlgHom.congr_fun hc t
        rw [hb_t, hcomp_R, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  have _ : Algebra.Etale T₀ (T₀ ⊗[R] E₁) := Algebra.Etale.baseChange R E₁ T₀
  have _ : Algebra.Smooth T₀ (T₀ ⊗[R] E₁) := inferInstance
  have _ : IsScalarTower O T₀ (T₀ ⊗[R] E₁) :=
    .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply O R (T₀ ⊗[R] E₁),
        IsScalarTower.algebraMap_apply O R T₀, Algebra.TensorProduct.algebraMap_apply]
      rfl
  have _ : Algebra.Smooth O (T₀ ⊗[R] E₁) := Algebra.Smooth.comp O T₀ (T₀ ⊗[R] E₁)
  have _ : IsScalarTower O R T₁ :=
    .of_algebraMap_eq fun r ↦ by
      change algebraMap O T₁ r = (algebraMap E₁ T₁) (algebraMap R E₁ (algebraMap O R r))
      rw [← IsScalarTower.algebraMap_apply O R E₁]
      exact (IsScalarTower.algebraMap_apply O E₁ T₁ r).symm
  have hsm : Algebra.Smooth O T₁ := Algebra.Smooth.of_equiv (e_iso.restrictScalars O)
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr hsm)

end TameSmoothCuspJ

end Lib.HilbertModularForms.Geometry.Classical.X1
