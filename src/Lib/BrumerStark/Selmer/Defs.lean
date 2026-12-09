module

public import Lib.BrumerStark.Core.Defs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# The Selmer Module `Sel_S^T(H)`

For a finite extension of number fields `H / F` and finite sets of finite primes `S, T` of `F`,
defines the Burns–Kurihara–Sano / Dasgupta–Kakde Selmer module `Sel_S^T(H)` (*Ann. of Math.* **197**
(2023), §3.1, eq. (29)):

```
Sel_S^T(H) = Hom_ℤ(H_T^×, ℤ) / { ∑_{w ∉ S_H ∪ T_H} c_w ord_w }
```

equipped with the contragredient `MonoidAlgebra ℤ (H ≃ₐ[F] H)`-module action `(σ • φ)(u) = φ(σ⁻¹ u)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra

namespace Lib.BrumerStark

section PlaceAction

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

@[simp]
lemma actPlace_one (w : HeightOneSpectrum (𝓞 H)) :
    actPlace (1 : H ≃ₐ[F] H) w = w := by
  apply HeightOneSpectrum.ext
  rw [asIdeal_actPlace]
  have h1 : (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom =
      RingHom.id (𝓞 H) := RingHom.ext fun _ ↦ Subtype.ext rfl
  rw [h1, Ideal.map_id]

@[simp]
lemma actPlace_mul (σ τ : H ≃ₐ[F] H) (w : HeightOneSpectrum (𝓞 H)) :
    actPlace (σ * τ) w = actPlace σ (actPlace τ w) := by
  apply HeightOneSpectrum.ext
  rw [asIdeal_actPlace, asIdeal_actPlace, asIdeal_actPlace, Ideal.map_map]
  congr 1

lemma valuation_actPlace (σ : H ≃ₐ[F] H) (w : HeightOneSpectrum (𝓞 H)) (x : H) :
    (actPlace σ w).valuation H (σ x) = w.valuation H x := by
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hfrac : IsFractionRing.ringEquivOfRingEquiv eO x = σ x := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) x
    rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  rw [← hfrac]
  exact HeightOneSpectrum.valuation_equivOfRingEquiv eO w x

@[simp]
lemma placeOrd_one (w : HeightOneSpectrum (𝓞 H)) : placeOrd w (1 : Hˣ) = 0 := by
  simp [placeOrd]

lemma placeOrd_mul (w : HeightOneSpectrum (𝓞 H)) (u v : Hˣ) :
    placeOrd w (u * v) = placeOrd w u + placeOrd w v := by
  simp only [placeOrd, Units.val_mul, map_mul]
  rw [WithZero.log_mul (by simp) (by simp), neg_add]

lemma placeOrd_actPlace (σ : H ≃ₐ[F] H) (w : HeightOneSpectrum (𝓞 H)) (u : Hˣ) :
    placeOrd (actPlace σ w) (Units.map σ.toMonoidHom u) = placeOrd w u := by
  change -((actPlace σ w).valuation H (σ (u : H))).log = -(w.valuation H (u : H)).log
  rw [valuation_actPlace]

lemma hasFiniteSupport_placeOrd (u : Hˣ) :
    (Function.support fun w : HeightOneSpectrum (𝓞 H) ↦ placeOrd w u).Finite := by
  obtain ⟨a, b, hb, hu⟩ := IsFractionRing.div_surjective (A := 𝓞 H) (u : H)
  have ha0 : a ≠ 0 := by
    intro h0
    have : (u : H) = 0 := by rw [← hu, h0, map_zero, zero_div]
    exact u.ne_zero this
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hfinA : Set.Finite {w : HeightOneSpectrum (𝓞 H) | w.asIdeal ∣ Ideal.span {a}} :=
    Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.mp ha0)
  have hfinB : Set.Finite {w : HeightOneSpectrum (𝓞 H) | w.asIdeal ∣ Ideal.span {b}} :=
    Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.mp hb0)
  refine (hfinA.union hfinB).subset fun w hw ↦ ?_
  rw [Function.mem_support, placeOrd, neg_ne_zero] at hw
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  have hwa : a ∉ w.asIdeal := fun hmem ↦
    hnot.1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem))
  have hwb : b ∉ w.asIdeal := fun hmem ↦
    hnot.2 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem))
  have hva : w.valuation H (algebraMap (𝓞 H) H a) = 1 := by
    rw [valuation_of_algebraMap, intValuation_eq_one_iff.mpr hwa]
  have hvb : w.valuation H (algebraMap (𝓞 H) H b) = 1 := by
    rw [valuation_of_algebraMap, intValuation_eq_one_iff.mpr hwb]
  have hvu : w.valuation H (u : H) = 1 := by rw [← hu, map_div₀, hva, hvb, div_one]
  exact hw (by simp [hvu])

lemma actPlace_mem_support_iff (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (w : HeightOneSpectrum (𝓞 H)) :
    actPlace σ w ∈ (smoothingModulusT F H T).support ↔ w ∈ (smoothingModulusT F H T).support := by
  have hdir : ∀ (τ : H ≃ₐ[F] H) (v : HeightOneSpectrum (𝓞 H)),
      v ∈ (smoothingModulusT F H T).support → actPlace τ v ∈ (smoothingModulusT F H T).support := by
    intro τ v hv
    rw [Modulus.mem_support_iff, Ideal.dvd_iff_le] at hv ⊢
    rw [asIdeal_actPlace, ← map_ringOfIntegers_smoothingModulusT T τ]
    exact Ideal.map_mono hv
  refine ⟨fun h ↦ ?_, hdir σ w⟩
  simpa [← actPlace_mul, inv_mul_cancel] using hdir σ⁻¹ (actPlace σ w) h

lemma smoothingModulusT_exponent_actPlace (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (w : HeightOneSpectrum (𝓞 H)) :
    (smoothingModulusT F H T).exponent (actPlace σ w) = (smoothingModulusT F H T).exponent w := by
  have hle : ∀ (τ : H ≃ₐ[F] H) (v : HeightOneSpectrum (𝓞 H)),
      (smoothingModulusT F H T).exponent v ≤ (smoothingModulusT F H T).exponent (actPlace τ v) := by
    intro τ v
    rw [← Modulus.pow_dvd_finitePart_iff_le_exponent, asIdeal_actPlace, ← Ideal.map_pow,
      Ideal.dvd_iff_le, ← map_ringOfIntegers_smoothingModulusT T τ]
    exact Ideal.map_mono (Ideal.dvd_iff_le.mp (Modulus.pow_exponent_dvd_finitePart _ _))
  refine le_antisymm ?_ (hle σ w)
  have h1 := hle σ⁻¹ (actPlace σ w)
  rwa [← actPlace_mul, inv_mul_cancel, actPlace_one] at h1

lemma actPlace_mem_primesOverFinset_iff (σ : H ≃ₐ[F] H)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w : HeightOneSpectrum (𝓞 H)) :
    actPlace σ w ∈ primesOverFinset F H S ↔ w ∈ primesOverFinset F H S :=
  ⟨fun h ↦ by simpa [← actPlace_mul, inv_mul_cancel] using actPlace_mem_primesOverFinset σ⁻¹ h,
    actPlace_mem_primesOverFinset σ⟩

end PlaceAction

section SelmerDef

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Smooth units `H_T^× := congruenceSubgroup (smoothingModulusT F H T)` (DK §3.1). -/
abbrev smoothUnits (T : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup Hˣ :=
  congruenceSubgroup (smoothingModulusT F H T)

lemma isCongrOne_smoothingModulusT_map (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    {x : Hˣ} (hx : IsCongrOne (smoothingModulusT F H T) x) :
    IsCongrOne (smoothingModulusT F H T) (Units.map σ.toMonoidHom x) := by
  refine isCongrOne_iff.mpr ⟨fun w hw ↦ ?_, fun w hw ↦ by simp [smoothingModulusT] at hw⟩
  have hw' : (actPlace σ⁻¹ w).asIdeal ∣ (smoothingModulusT F H T).finitePart := by
    rw [← Modulus.mem_support_iff, actPlace_mem_support_iff, Modulus.mem_support_iff]
    exact hw
  have hv := hx.valuation_sub_one_le hw'
  rw [smoothingModulusT_exponent_actPlace] at hv
  have hsub : ((Units.map σ.toMonoidHom x : Hˣ) : H) - 1 = σ ((x : H) - 1) := by simp
  have hval : w.valuation H (σ ((x : H) - 1)) = (actPlace σ⁻¹ w).valuation H ((x : H) - 1) := by
    have h := valuation_actPlace σ (actPlace σ⁻¹ w) ((x : H) - 1)
    rwa [← actPlace_mul, mul_inv_cancel, actPlace_one] at h
  rwa [hsub, hval]

/-- Galois automorphism `σ : Gal(H / F)` acting on `smoothUnits F H T`. -/
def mapSmoothUnit {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) :
    smoothUnits F H T ≃* smoothUnits F H T where
  toFun u := ⟨Units.map σ.toMonoidHom u.1,
    mem_congruenceSubgroup.mpr
      (isCongrOne_smoothingModulusT_map F H T σ (mem_congruenceSubgroup.mp u.2))⟩
  invFun u := ⟨Units.map σ⁻¹.toMonoidHom u.1,
    mem_congruenceSubgroup.mpr
      (isCongrOne_smoothingModulusT_map F H T σ⁻¹ (mem_congruenceSubgroup.mp u.2))⟩
  left_inv u := by ext; simp [AlgEquiv.symm_apply_apply]
  right_inv u := by ext; simp [AlgEquiv.apply_symm_apply]
  map_mul' u v := by ext; simp

/-- Divisor functional `∑_w c_w ord_w` evaluated on `smoothUnits F H T`. -/
def mkDivisorFunctional (T : Finset (HeightOneSpectrum (𝓞 F)))
    (c : HeightOneSpectrum (𝓞 H) → ℤ) :
    Additive (smoothUnits F H T) →+ ℤ where
  toFun u := ∑ᶠ w : HeightOneSpectrum (𝓞 H), c w * placeOrd w (Additive.toMul u).1
  map_zero' := by simp
  map_add' u v := by
    have hsu : (Function.support fun w ↦ c w * placeOrd w (Additive.toMul u).1).Finite :=
      (hasFiniteSupport_placeOrd (Additive.toMul u).1).subset fun w hw h0 ↦ hw (by simp [h0])
    have hsv : (Function.support fun w ↦ c w * placeOrd w (Additive.toMul v).1).Finite :=
      (hasFiniteSupport_placeOrd (Additive.toMul v).1).subset fun w hw h0 ↦ hw (by simp [h0])
    rw [← finsum_add_distrib hsu hsv]
    refine finsum_congr fun w ↦ ?_
    change c w * placeOrd w ((Additive.toMul u).1 * (Additive.toMul v).1) = _
    rw [placeOrd_mul, mul_add]

@[simp]
lemma mkDivisorFunctional_apply (T : Finset (HeightOneSpectrum (𝓞 F)))
    (c : HeightOneSpectrum (𝓞 H) → ℤ) (u : smoothUnits F H T) :
    mkDivisorFunctional F H T c (Additive.ofMul u) =
      ∑ᶠ w : HeightOneSpectrum (𝓞 H), c w * placeOrd w u.1 := rfl

/-- Subgroup of divisor functionals supported outside `S_H ∪ T_H`. -/
def divisorFunctionals (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    AddSubgroup (Additive (smoothUnits F H T) →+ ℤ) where
  carrier := {φ | ∃ c : HeightOneSpectrum (𝓞 H) → ℤ,
    (∀ w : HeightOneSpectrum (𝓞 H),
      (w ∈ (smoothingModulusT F H T).support ∨ w ∈ primesOverFinset F H S) → c w = 0) ∧
    φ = mkDivisorFunctional F H T c}
  zero_mem' := ⟨0, fun _ _ ↦ rfl, AddMonoidHom.ext fun u ↦ by
    change 0 = ∑ᶠ w : HeightOneSpectrum (𝓞 H), (0 : ℤ) * placeOrd w (Additive.toMul u).1
    simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ + c₂, fun w hw ↦ by simp [hc₁ w hw, hc₂ w hw], AddMonoidHom.ext fun u ↦ ?_⟩
    have hsu₁ : (Function.support fun w ↦ c₁ w * placeOrd w (Additive.toMul u).1).Finite :=
      (hasFiniteSupport_placeOrd (Additive.toMul u).1).subset fun w hw h0 ↦ hw (by simp [h0])
    have hsu₂ : (Function.support fun w ↦ c₂ w * placeOrd w (Additive.toMul u).1).Finite :=
      (hasFiniteSupport_placeOrd (Additive.toMul u).1).subset fun w hw h0 ↦ hw (by simp [h0])
    change (∑ᶠ w, c₁ w * placeOrd w (Additive.toMul u).1) +
        (∑ᶠ w, c₂ w * placeOrd w (Additive.toMul u).1) =
      ∑ᶠ w, (c₁ + c₂) w * placeOrd w (Additive.toMul u).1
    rw [← finsum_add_distrib hsu₁ hsu₂]
    exact finsum_congr fun w ↦ (add_mul _ _ _).symm
  neg_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨-c, fun w hw ↦ by simp [hc w hw], AddMonoidHom.ext fun u ↦ ?_⟩
    change -(∑ᶠ w, c w * placeOrd w (Additive.toMul u).1) =
      ∑ᶠ w, (-c) w * placeOrd w (Additive.toMul u).1
    rw [← finsum_neg_distrib]
    exact finsum_congr fun w ↦ by simp

/-- Carrier of the Selmer module `Sel_S^T(H)`. -/
abbrev SelmerCarrier (S T : Finset (HeightOneSpectrum (𝓞 F))) : Type :=
  (Additive (smoothUnits F H T) →+ ℤ) ⧸ divisorFunctionals F H S T

/-- Contragredient `G`-action on `Additive (smoothUnits F H T) →+ ℤ`: `(σ • φ)(u) = φ(σ⁻¹ u)`. -/
def rawSelmerAct (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) :
    (Additive (smoothUnits F H T) →+ ℤ) →+ (Additive (smoothUnits F H T) →+ ℤ) where
  toFun φ := φ.comp (MonoidHom.toAdditive (mapSmoothUnit T σ⁻¹).toMonoidHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp]
lemma rawSelmerAct_apply (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (φ : Additive (smoothUnits F H T) →+ ℤ) (u : smoothUnits F H T) :
    rawSelmerAct F H T σ φ (Additive.ofMul u) = φ (Additive.ofMul (mapSmoothUnit T σ⁻¹ u)) := rfl

lemma rawSelmerAct_mkDivisorFunctional (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (c : HeightOneSpectrum (𝓞 H) → ℤ) :
    rawSelmerAct F H T σ (mkDivisorFunctional F H T c) =
      mkDivisorFunctional F H T (fun w ↦ c (actPlace σ⁻¹ w)) := by
  refine AddMonoidHom.ext fun u ↦ ?_
  set u₀ := Additive.toMul u
  change mkDivisorFunctional F H T c (Additive.ofMul (mapSmoothUnit T σ⁻¹ u₀)) =
    mkDivisorFunctional F H T (fun w ↦ c (actPlace σ⁻¹ w)) (Additive.ofMul u₀)
  rw [mkDivisorFunctional_apply, mkDivisorFunctional_apply]
  have hsub : (fun w ↦ c (actPlace σ⁻¹ w) * placeOrd w u₀.1) =
      fun w ↦ c (actPlace σ⁻¹ w) * placeOrd (actPlace σ⁻¹ w) (mapSmoothUnit T σ⁻¹ u₀).1 := by
    funext w
    congr 1
    exact (placeOrd_actPlace σ⁻¹ w u₀.1).symm
  rw [hsub]
  let e : HeightOneSpectrum (𝓞 H) ≃ HeightOneSpectrum (𝓞 H) :=
    { toFun := actPlace σ⁻¹
      invFun := actPlace σ
      left_inv := fun w ↦ by rw [← actPlace_mul, mul_inv_cancel, actPlace_one]
      right_inv := fun w ↦ by rw [← actPlace_mul, inv_mul_cancel, actPlace_one] }
  exact (finsum_comp_equiv e (f := fun w ↦ c w * placeOrd w (mapSmoothUnit T σ⁻¹ u₀).1)).symm

lemma rawSelmerAct_mem_divisorFunctionals (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (σ : H ≃ₐ[F] H) {φ : Additive (smoothUnits F H T) →+ ℤ}
    (hφ : φ ∈ divisorFunctionals F H S T) :
    rawSelmerAct F H T σ φ ∈ divisorFunctionals F H S T := by
  obtain ⟨c, hc, rfl⟩ := hφ
  refine ⟨fun w ↦ c (actPlace σ⁻¹ w), fun w hw ↦ hc _ ?_,
    rawSelmerAct_mkDivisorFunctional F H T σ c⟩
  rcases hw with hw | hw
  · exact Or.inl ((actPlace_mem_support_iff T σ⁻¹ w).mpr hw)
  · exact Or.inr ((actPlace_mem_primesOverFinset_iff σ⁻¹ S w).mpr hw)

/-- The Galois representation on `SelmerCarrier F H S T`. -/
def selmerRep (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Representation ℤ (H ≃ₐ[F] H) (SelmerCarrier F H S T) where
  toFun σ :=
    (QuotientAddGroup.map (divisorFunctionals F H S T) (divisorFunctionals F H S T)
      (rawSelmerAct F H T σ) fun _ h ↦
        AddSubgroup.mem_comap.mpr (rawSelmerAct_mem_divisorFunctionals F H S T σ h)).toIntLinearMap
  map_one' := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk (rawSelmerAct F H T 1 φ) = QuotientAddGroup.mk φ
    exact congrArg QuotientAddGroup.mk (AddMonoidHom.ext fun u ↦
      congrArg φ (Additive.toMul.injective (Subtype.ext (Units.ext (by simp)))))
  map_mul' σ τ := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk (rawSelmerAct F H T (σ * τ) φ) =
      QuotientAddGroup.mk (rawSelmerAct F H T σ (rawSelmerAct F H T τ φ))
    exact congrArg QuotientAddGroup.mk (AddMonoidHom.ext fun u ↦
      congrArg φ (Additive.toMul.injective (Subtype.ext (Units.ext (by
        simp [mapSmoothUnit, mul_inv_rev])))))

/-- **The Selmer module `Sel_S^T(H)`** as a `MonoidAlgebra ℤ (H ≃ₐ[F] H)`-module
(Dasgupta–Kakde, *Ann. of Math.* **197** (2023), §3.1, eq. (29), `bs-refs/dk.txt` L874–890). -/
abbrev SelmerModule (S T : Finset (HeightOneSpectrum (𝓞 F))) : Type :=
  (selmerRep F H S T).asModule

end SelmerDef

end Lib.BrumerStark
