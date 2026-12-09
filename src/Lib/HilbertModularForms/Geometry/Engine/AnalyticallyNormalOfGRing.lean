module

public import TauCeti.RingTheory.RegularLocalRing.GRing
public import TauCeti.RingTheory.SerreCondition.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Analytical Normality of Normal Local G-Rings (Stacks 0C23, `G3` Step 4)

Proves ascent of Serre's conditions `(R_n)` and `(S_n)` along `RegularAlgebraMap R S` (using
`IsRegularLocalRing.of_hasGoingDown_of_quotient_map_maximalIdeal`, `IsLocalRing.depth_eq_add_of_flat`,
and `IsRegularLocalRing.isCohenMacaulay`), and deduces via
`TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two`
that the `𝔪`-adic completion of any normal local G-ring is an integrally closed domain.
-/

@[expose] public section

noncomputable section

open IsLocalRing TauCeti TauCeti.Excellence

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

private theorem isRegularLocalRing_quotient_map_maximalIdeal {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing S] [RegularAlgebraMap R S]
    (P : Ideal R) [P.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver P] :
    let := Localization.AtPrime.algebraOfLiesOver P Q
    IsRegularLocalRing (Localization.AtPrime Q ⧸
      (maximalIdeal (Localization.AtPrime P)).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q))) := by
  obtain ⟨q, rfl⟩ : ∃ q : PrimeSpectrum (P.Fiber S),
      q.asIdeal.comap Algebra.TensorProduct.includeRight = Q :=
    ⟨_, congr($((PrimeSpectrum.primesOverOrderIsoFiber R S P).symm_apply_apply
      ⟨Q, ‹_›, ‹_›⟩).val)⟩
  set Q := q.asIdeal.comap Algebra.TensorProduct.includeRight
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsRegularRing (P.Fiber S) := GeometricallyRegular.isRegularRing P.ResidueField
  let e : Localization.AtPrime q.asIdeal ≃+* Localization.AtPrime Q ⧸
      (maximalIdeal (Localization.AtPrime P)).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) :=
    (Ideal.Fiber.localizationAlgEquivQuotient P q.asIdeal).toRingEquiv.trans
      (Ideal.quotEquivOfEq (by rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]))
  have := isRegularRing_iff.mp ‹IsRegularRing (P.Fiber S)› q.asIdeal
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q.asIdeal)
    { toEquiv := e.toEquiv, map_mul' := e.map_mul, map_add' := e.map_add }

/-- Serre's condition `(R_n)` ascends along a regular ring map between Noetherian rings. -/
theorem satisfiesSerreR_of_regularAlgebraMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [RegularAlgebraMap R S]
    (n : ℕ) (hR : Ring.SatisfiesSerreR n R) : Ring.SatisfiesSerreR n S := by
  rw [Ring.satisfiesSerreR_iff] at hR ⊢
  intro Q _ hQ
  let P := Q.under R
  have : Q.LiesOver P := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  have := isRegularLocalRing_quotient_map_maximalIdeal P Q
  have hdim := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
    (Localization.AtPrime P) (S := Localization.AtPrime Q)
  have hPQ : P.height ≤ Q.height := by
    rw [← WithBot.coe_le_coe,
      ← IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
      ← IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q), hdim]
    exact le_add_of_nonneg_right ringKrullDim_nonneg_of_nontrivial
  have := hR P (hPQ.trans hQ)
  exact TauCeti.IsRegularLocalRing.of_hasGoingDown_of_quotient_map_maximalIdeal
    (R := Localization.AtPrime P)

/-- Serre's condition `(S_n)` ascends along a regular ring map between Noetherian rings. -/
theorem satisfiesSerreS_of_regularAlgebraMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [RegularAlgebraMap R S]
    (n : ℕ) (hS : Module.SatisfiesSerreS n R R) : Module.SatisfiesSerreS n S S := by
  rw [Module.satisfiesSerreS_self_iff] at hS ⊢
  intro Q _
  let P := Q.under R
  have : Q.LiesOver P := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  have := isRegularLocalRing_quotient_map_maximalIdeal P Q
  set F := Localization.AtPrime Q ⧸ (maximalIdeal (Localization.AtPrime P)).map
    (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q))
  have hdim := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
    (Localization.AtPrime P) (S := Localization.AtPrime Q)
  have hdepth := depth_eq_add_of_flat (R := Localization.AtPrime P) (S := Localization.AtPrime Q)
  rw [depth_eq_depth_of_surjective (R := Localization.AtPrime Q) (T := F) (M := F)
    Ideal.Quotient.mk_surjective] at hdepth
  have hF : (depth (ModuleCat.of F F) : WithBot ℕ∞) = ringKrullDim F :=
    TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim
  rw [hdepth, WithBot.coe_add, hF, hdim]
  have hSP := hS P
  rcases le_total (n : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime P)) with h | h
  · rw [min_eq_left h] at hSP
    exact (min_le_left _ _).trans
      (hSP.trans (le_add_of_nonneg_right ringKrullDim_nonneg_of_nontrivial))
  · rw [min_eq_right h] at hSP
    exact (min_le_right _ _).trans (add_le_add_left hSP (ringKrullDim F))

/-- **Stacks 0C23 (Analytical Normality of Normal Local G-Rings)**: the `𝔪`-adic completion of a
normal local G-ring is an integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing
    {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [IsIntegrallyClosed R] [IsGRing R] :
    IsDomain (AdicCompletion (maximalIdeal R) R) ∧
    IsIntegrallyClosed (AdicCompletion (maximalIdeal R) R) := by
  have hnorm : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
    fun p _ ↦ ⟨IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors,
      isIntegrallyClosed_of_isLocalization (R := R) (S := Localization.AtPrime p) p.primeCompl
        p.primeCompl_le_nonZeroDivisors⟩
  have ⟨hR1, hS2⟩ :=
    TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.1
      hnorm
  let e : Localization.AtPrime (maximalIdeal R) ≃+* R :=
    (IsLocalization.atUnits R (maximalIdeal R).primeCompl
      (S := Localization.AtPrime (maximalIdeal R))
      fun _ hx ↦ notMem_maximalIdeal.mp hx).toRingEquiv.symm
  have : RegularAlgebraMap R (AdicCompletion (maximalIdeal R) R) :=
    e.regularAlgebraMap_adicCompletion (map_ringEquiv_maximalIdeal e)
  have : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) :=
    Ideal.isNoetherianRing_adicCompletion (maximalIdeal R)
  have hR1' : Ring.SatisfiesSerreR 1 (AdicCompletion (maximalIdeal R) R) :=
    satisfiesSerreR_of_regularAlgebraMap 1 hR1
  have hS2' : Module.SatisfiesSerreS 2 (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion (maximalIdeal R) R) :=
    satisfiesSerreS_of_regularAlgebraMap 2 hS2
  obtain ⟨hdom, hic⟩ :=
    TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.2
      ⟨hR1', hS2'⟩ (maximalIdeal (AdicCompletion (maximalIdeal R) R))
  let e' : Localization.AtPrime (maximalIdeal (AdicCompletion (maximalIdeal R) R)) ≃+*
      AdicCompletion (maximalIdeal R) R :=
    (IsLocalization.atUnits (AdicCompletion (maximalIdeal R) R)
      (maximalIdeal (AdicCompletion (maximalIdeal R) R)).primeCompl
      (S := Localization.AtPrime (maximalIdeal (AdicCompletion (maximalIdeal R) R)))
      fun _ hx ↦ notMem_maximalIdeal.mp hx).toRingEquiv.symm
  exact ⟨e'.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e'⟩

end Lib.HilbertModularForms.Geometry.Engine
