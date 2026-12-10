module

public import Lib.BrumerStark.Selmer.Defs
import Mathlib.Tactic.Lemma

/-!
# Galois Action and Divisor Functionals on `idealsPrimeTo (smoothingModulusT F H T)`

Supporting lemmas for `Selmer.Finite` and `Selmer.ToRayDual`:

* `toFrac`, `count_rayHom_eq_placeOrd`, `hasFiniteSupport_count_idealsPrimeToT`: bridge between
  `placeOrd` on `smoothUnits F H T` and `FractionalIdeal.count` on `idealsPrimeTo`.
* `mapIdealsPrimeToHomT`, `rayClassMk_mapIdealsPrimeToHomT`, `count_mapIdealsPrimeToHomT`,
  `mapIdealsPrimeToHomT_rayHom`: covariant Galois action on fractional ideals prime to `𝔪_T`.
* `mkIdealDivisorFunctionalT`, `mkDivisorFunctional_eq_comp_mkIdealDivisorFunctionalT`: divisor
  functionals lifted to `idealsPrimeTo (smoothingModulusT F H T)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra nonZeroDivisors

namespace Lib.BrumerStark

section IdealActionT

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Underlying fractional ideal of an element of `idealsPrimeTo 𝔪`. -/
def toFrac {𝔪 : Modulus H} (I : idealsPrimeTo 𝔪) : FractionalIdeal (𝓞 H)⁰ H :=
  ((I : (FractionalIdeal (𝓞 H)⁰ H)ˣ) : FractionalIdeal (𝓞 H)⁰ H)

@[simp] lemma toFrac_one {𝔪 : Modulus H} : toFrac (1 : idealsPrimeTo 𝔪) = 1 := rfl
@[simp] lemma toFrac_mul {𝔪 : Modulus H} (I J : idealsPrimeTo 𝔪) :
    toFrac (I * J) = toFrac I * toFrac J := rfl
@[simp] lemma toFrac_div {𝔪 : Modulus H} (I J : idealsPrimeTo 𝔪) :
    toFrac (I / J) = toFrac I / toFrac J := by simp [toFrac, Units.val_div_eq_div_val]
@[simp] lemma toFrac_inv {𝔪 : Modulus H} (I : idealsPrimeTo 𝔪) :
    toFrac I⁻¹ = (toFrac I)⁻¹ := by simp [toFrac, Units.val_inv_eq_inv_val]

lemma toFrac_ne_zero {𝔪 : Modulus H} (I : idealsPrimeTo 𝔪) : toFrac I ≠ 0 :=
  Units.ne_zero (I : (FractionalIdeal (𝓞 H)⁰ H)ˣ)

lemma toFrac_integralIdealsAwayHom {𝔪 : Modulus H} (J : integralIdealsPrimeTo 𝔪) :
    toFrac (integralIdealsAwayHom H 𝔪.support J) =
      ((J : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H) := by
  simp [toFrac, coe_integralIdealsAwayHom (R := 𝓞 H) (K := H) 𝔪.support J]

lemma toFrac_rayHom (T : Finset (HeightOneSpectrum (𝓞 F))) (u : smoothUnits F H T) :
    toFrac (rayHom (smoothingModulusT F H T) u) =
      ((toPrincipalIdeal (𝓞 H) H u.1 : (FractionalIdeal (𝓞 H)⁰ H)ˣ) :
        FractionalIdeal (𝓞 H)⁰ H) :=
  congrArg (fun x : (FractionalIdeal (𝓞 H)⁰ H)ˣ ↦ (x : FractionalIdeal (𝓞 H)⁰ H))
    (coe_rayHom (smoothingModulusT F H T) u)

lemma count_rayHom_eq_placeOrd (T : Finset (HeightOneSpectrum (𝓞 F)))
    (w : HeightOneSpectrum (𝓞 H)) (u : smoothUnits F H T) :
    FractionalIdeal.count H w (toFrac (rayHom (smoothingModulusT F H T) u)) =
      placeOrd w u.1 := by
  rw [toFrac_rayHom, FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation]; rfl

lemma hasFiniteSupport_count_idealsPrimeToT (T : Finset (HeightOneSpectrum (𝓞 F)))
    (I : idealsPrimeTo (smoothingModulusT F H T)) :
    (Function.support fun w : HeightOneSpectrum (𝓞 H) ↦
      FractionalIdeal.count H w (toFrac I)).Finite := by
  obtain ⟨A, B, rfl⟩ := exists_integralIdealsAway_div (R := 𝓞 H) (K := H)
    (smoothingModulusT F H T).support I
  have hA0 : (A : Ideal (𝓞 H)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (mem_integralIdealsAway_iff.mp A.2).1
  have hB0 : (B : Ideal (𝓞 H)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (mem_integralIdealsAway_iff.mp B.2).1
  refine ((Ideal.finite_factors hA0).union (Ideal.finite_factors hB0)).subset fun w hw ↦ ?_
  rw [Function.mem_support, toFrac_div, toFrac_integralIdealsAwayHom, toFrac_integralIdealsAwayHom,
    FractionalIdeal.count_div H w
      (FractionalIdeal.coeIdeal_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hA0))
      (FractionalIdeal.coeIdeal_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hB0))] at hw
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  rw [(FractionalIdeal.count_coeIdeal_eq_zero_iff (K := H) hA0).mpr hnot.1,
    (FractionalIdeal.count_coeIdeal_eq_zero_iff (K := H) hB0).mpr hnot.2, sub_self] at hw
  exact hw rfl

/-- Galois action of `σ : Gal(H / F)` on `idealsPrimeTo (smoothingModulusT F H T)`. -/
def mapIdealsPrimeToHomT (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) :
    idealsPrimeTo (smoothingModulusT F H T) →* idealsPrimeTo (smoothingModulusT F H T) :=
  (integralIdealsAwayLocalizationMap H (smoothingModulusT F H T).support).lift
    (g := (integralIdealsAwayHom H (smoothingModulusT F H T).support).comp
      (mapIntegralIdealsPrimeToT T σ))
    (fun _ ↦ Group.isUnit _)

@[simp]
lemma mapIdealsPrimeToHomT_integral (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (J : integralIdealsPrimeTo (smoothingModulusT F H T)) :
    mapIdealsPrimeToHomT T σ
        (integralIdealsAwayHom H (smoothingModulusT F H T).support J) =
      integralIdealsAwayHom H (smoothingModulusT F H T).support
        (mapIntegralIdealsPrimeToT T σ J) := by
  dsimp only [mapIdealsPrimeToHomT]
  rw [← integralIdealsAwayLocalizationMap_apply (K := H) (smoothingModulusT F H T).support J,
    Submonoid.LocalizationMap.lift_eq]
  rfl

@[simp]
lemma rayClassMk_mapIdealsPrimeToHomT (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (I : idealsPrimeTo (smoothingModulusT F H T)) :
    rayClassMk (smoothingModulusT F H T) (mapIdealsPrimeToHomT T σ I) =
      rayClassAutT T σ (rayClassMk (smoothingModulusT F H T) I) := by
  obtain ⟨A, B, rfl⟩ := exists_integralIdealsAway_div (R := 𝓞 H) (K := H)
    (smoothingModulusT F H T).support I
  rw [map_div, map_div, map_div, map_div, mapIdealsPrimeToHomT_integral,
    mapIdealsPrimeToHomT_integral, ← idealClass_apply, ← idealClass_apply,
    ← idealClass_apply, ← idealClass_apply, rayClassAutT_idealClass, rayClassAutT_idealClass]

private lemma count_mapIntegralIdealsPrimeToT (T : Finset (HeightOneSpectrum (𝓞 F)))
    (σ : H ≃ₐ[F] H) (w : HeightOneSpectrum (𝓞 H))
    (J : integralIdealsPrimeTo (smoothingModulusT F H T)) :
    FractionalIdeal.count H (actPlace σ w)
        (toFrac (integralIdealsAwayHom H (smoothingModulusT F H T).support
          (mapIntegralIdealsPrimeToT T σ J))) =
      FractionalIdeal.count H w
        (toFrac (integralIdealsAwayHom H (smoothingModulusT F H T).support J)) := by
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hJ0 : (J : Ideal (𝓞 H)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (mem_integralIdealsAway_iff.mp J.2).1
  have hσJ0 : (mapIntegralIdealsPrimeToT T σ J : Ideal (𝓞 H)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using
      (mem_integralIdealsAway_iff.mp (mapIntegralIdealsPrimeToT T σ J).2).1
  rw [toFrac_integralIdealsAwayHom, toFrac_integralIdealsAwayHom,
    FractionalIdeal.count_coeIdeal H (actPlace σ w) hσJ0,
    FractionalIdeal.count_coeIdeal H w hJ0]
  congr 1
  have hle : ∀ k : ℕ, k ≤ (Associates.mk (actPlace σ w).asIdeal).count
      (Associates.mk (mapIntegralIdealsPrimeToT T σ J : Ideal (𝓞 H))).factors ↔
      k ≤ (Associates.mk w.asIdeal).count (Associates.mk (J : Ideal (𝓞 H))).factors := fun k ↦ by
    rw [le_count_associates_iff_le_pow _ hσJ0, le_count_associates_iff_le_pow _ hJ0,
      asIdeal_actPlace, ← Ideal.map_pow]
    change Ideal.map eO.toRingHom (J : Ideal (𝓞 H)) ≤ Ideal.map eO.toRingHom (w.asIdeal ^ k) ↔ _
    exact ⟨fun h x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective).mp
        (h (Ideal.mem_map_of_mem _ hx))
      exact eO.injective hyx ▸ hy, fun h ↦ Ideal.map_mono h⟩
  exact le_antisymm ((hle _).mp le_rfl) ((hle _).mpr le_rfl)

lemma count_mapIdealsPrimeToHomT (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (w : HeightOneSpectrum (𝓞 H)) (I : idealsPrimeTo (smoothingModulusT F H T)) :
    FractionalIdeal.count H (actPlace σ w) (toFrac (mapIdealsPrimeToHomT T σ I)) =
      FractionalIdeal.count H w (toFrac I) := by
  obtain ⟨A, B, rfl⟩ := exists_integralIdealsAway_div (R := 𝓞 H) (K := H)
    (smoothingModulusT F H T).support I
  rw [map_div, mapIdealsPrimeToHomT_integral, mapIdealsPrimeToHomT_integral, toFrac_div, toFrac_div,
    FractionalIdeal.count_div H _ (toFrac_ne_zero _) (toFrac_ne_zero _),
    FractionalIdeal.count_div H _ (toFrac_ne_zero _) (toFrac_ne_zero _),
    count_mapIntegralIdealsPrimeToT, count_mapIntegralIdealsPrimeToT]

lemma mapIdealsPrimeToHomT_rayHom (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (u : smoothUnits F H T) :
    mapIdealsPrimeToHomT T σ (rayHom (smoothingModulusT F H T) u) =
      rayHom (smoothingModulusT F H T) (mapSmoothUnit T σ u) := by
  apply Subtype.ext; apply FractionalIdeal.units_ext_count; intro w
  have h1 := count_mapIdealsPrimeToHomT T σ (actPlace σ⁻¹ w) (rayHom (smoothingModulusT F H T) u)
  rw [← actPlace_mul, mul_inv_cancel, actPlace_one] at h1
  change FractionalIdeal.count H w (toFrac (mapIdealsPrimeToHomT T σ (rayHom _ u))) =
    FractionalIdeal.count H w (toFrac (rayHom _ (mapSmoothUnit T σ u)))
  rw [h1, count_rayHom_eq_placeOrd, count_rayHom_eq_placeOrd]
  have h2 := placeOrd_actPlace σ (actPlace σ⁻¹ w) u.1
  rw [← actPlace_mul, mul_inv_cancel, actPlace_one] at h2
  exact h2.symm

/-- Divisor functional `∑_w c_w ord_w` evaluated on `idealsPrimeTo (smoothingModulusT F H T)`. -/
def mkIdealDivisorFunctionalT (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (T : Finset (HeightOneSpectrum (𝓞 F))) (c : HeightOneSpectrum (𝓞 H) → ℤ) :
    Additive (idealsPrimeTo (smoothingModulusT F H T)) →+ ℤ where
  toFun I := ∑ᶠ w : HeightOneSpectrum (𝓞 H),
    c w * FractionalIdeal.count H w (toFrac (Additive.toMul I))
  map_zero' := by
    change ∑ᶠ w, c w * FractionalIdeal.count H w (1 : FractionalIdeal (𝓞 H)⁰ H) = 0
    simp [FractionalIdeal.count_one]
  map_add' I J := by
    have hsI : (Function.support fun w ↦
        c w * FractionalIdeal.count H w (toFrac (Additive.toMul I))).Finite :=
      (hasFiniteSupport_count_idealsPrimeToT T (Additive.toMul I)).subset fun w hw h0 ↦
        hw (by simp [h0])
    have hsJ : (Function.support fun w ↦
        c w * FractionalIdeal.count H w (toFrac (Additive.toMul J))).Finite :=
      (hasFiniteSupport_count_idealsPrimeToT T (Additive.toMul J)).subset fun w hw h0 ↦
        hw (by simp [h0])
    change (∑ᶠ w, c w * FractionalIdeal.count H w
        (toFrac (Additive.toMul I * Additive.toMul J))) = _
    rw [← finsum_add_distrib hsI hsJ]
    refine finsum_congr fun w ↦ ?_
    rw [toFrac_mul, FractionalIdeal.count_mul H w (toFrac_ne_zero _) (toFrac_ne_zero _), mul_add]

@[simp]
lemma mkIdealDivisorFunctionalT_apply (T : Finset (HeightOneSpectrum (𝓞 F)))
    (c : HeightOneSpectrum (𝓞 H) → ℤ) (I : idealsPrimeTo (smoothingModulusT F H T)) :
    mkIdealDivisorFunctionalT F H T c (Additive.ofMul I) =
      ∑ᶠ w : HeightOneSpectrum (𝓞 H), c w * FractionalIdeal.count H w (toFrac I) := rfl

lemma mkDivisorFunctional_eq_comp_mkIdealDivisorFunctionalT
    (T : Finset (HeightOneSpectrum (𝓞 F))) (c : HeightOneSpectrum (𝓞 H) → ℤ) :
    mkDivisorFunctional F H T c =
      (mkIdealDivisorFunctionalT F H T c).comp (rayHom (smoothingModulusT F H T)).toAdditive := by
  refine AddMonoidHom.ext fun u ↦ ?_
  change ∑ᶠ w, c w * placeOrd w (Additive.toMul u).1 =
    ∑ᶠ w, c w * FractionalIdeal.count H w
      (toFrac (rayHom (smoothingModulusT F H T) (Additive.toMul u)))
  exact finsum_congr fun w ↦ congrArg (c w * ·) (count_rayHom_eq_placeOrd T w _).symm

end IdealActionT

end Lib.BrumerStark
