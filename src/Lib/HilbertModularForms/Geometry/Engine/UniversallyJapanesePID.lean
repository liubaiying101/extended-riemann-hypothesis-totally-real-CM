module

public import TauCeti.RingTheory.UniversallyJapanese
import Lib.HilbertModularForms.Geometry.Engine.JapanesePointwiseQuasiFinite
import Lib.HilbertModularForms.Geometry.Engine.SOPLiftPIDQuasiFinite
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import TauCeti.RingTheory.IntegralClosure.MvPolynomial

/-!
# `IsUniversallyJapanese` for Characteristic-Zero PIDs, `ℤ`, `ℤ[1/N]`, and `O_N` (Discharge of `G5`)

Combines `JapanesePointwiseQuasiFinite` and `SOPLiftPIDQuasiFinite` with TauCeti's
`IsJapanese.mvPolynomial`, `IsJapanese.of_isIntegrallyClosed`, and `IsUniversallyJapanese.of_field`
to prove `TauCeti.Ring.IsUniversallyJapanese R` for every characteristic-zero PID `R`, and derives
concrete corollaries for `ℤ`, `Localization.Away a`, and every finite-type `ℤ`-algebra `O`.
-/

@[expose] public section

noncomputable section

open TauCeti.Ring

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

/-- **Discharge of `G5` for characteristic-zero PIDs**: every PID `R` of characteristic zero
(including `ℤ`, `ℤ[1/N]`, `ℤ_(p)`, and `ℤ_p`) is universally Japanese. -/
theorem isUniversallyJapanese_of_pid_charZero (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CharZero R] :
    IsUniversallyJapanese R := by
  have : IsJapanese R := IsJapanese.of_isIntegrallyClosed
  refine ⟨fun S _ _ _ _ ↦ ?_⟩
  let p := RingHom.ker (algebraMap R S)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  by_cases hp0 : p = ⊥
  · have hinj : Function.Injective (algebraMap R S) :=
      (RingHom.injective_iff_ker_eq_bot _).mpr hp0
    have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
    refine isJapanese_of_forall_maximal_exists_away fun m hm ↦ ?_
    by_cases hm0 : m.comap (algebraMap R S) = ⊥
    · exact exists_away_isJapanese_of_comap_eq_bot m hm0
    · obtain ⟨n, y, hyinj, hyqf⟩ := exists_mvPolynomial_quasiFiniteAt_of_pid m hm0
      let : Algebra (MvPolynomial (Fin n) R) S := (MvPolynomial.aeval y).toRingHom.toAlgebra
      have : FaithfulSMul (MvPolynomial (Fin n) R) S :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr hyinj
      have : IsScalarTower R (MvPolynomial (Fin n) R) S :=
        .of_algebraMap_eq fun r ↦ (MvPolynomial.aeval_C y r).symm
      have : Algebra.FiniteType (MvPolynomial (Fin n) R) S :=
        .of_restrictScalars_finiteType R _ _
      exact exists_away_isJapanese_of_quasiFiniteAt (A := MvPolynomial (Fin n) R) m
  · have : p.IsMaximal := hp.isMaximal hp0
    let : Field (R ⧸ p) := Ideal.Quotient.field p
    let f : R ⧸ p →+* S := Ideal.Quotient.lift p (algebraMap R S) fun _ h ↦ h
    let : Algebra (R ⧸ p) S := f.toAlgebra
    have : IsScalarTower R (R ⧸ p) S := .of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.FiniteType (R ⧸ p) S := .of_restrictScalars_finiteType R _ _
    exact IsUniversallyJapanese.isJapanese (R ⧸ p) S

/-- `ℤ` is universally Japanese. -/
theorem isUniversallyJapanese_int : IsUniversallyJapanese ℤ :=
  isUniversallyJapanese_of_pid_charZero ℤ

/-- Every localization `Localization.Away a` of `ℤ` (for nonzero `a : ℤ`, e.g. `ℤ[1/N]`) is
universally Japanese. -/
theorem isUniversallyJapanese_localization_away_int (a : ℤ) :
    IsUniversallyJapanese (Localization.Away a) :=
  have := isUniversallyJapanese_int
  have : Algebra.FinitePresentation ℤ (Localization.Away a) :=
    IsLocalization.Away.finitePresentation a
  IsUniversallyJapanese.of_finiteType ℤ (Localization.Away a)

/-- Every finite-type `ℤ`-algebra `O` (including `𝓞 F` and `O_N = 𝓞 F[1/N]`) is universally
Japanese. -/
theorem isUniversallyJapanese_of_finiteType_int (O : Type u) [CommRing O] [Algebra.FiniteType ℤ O] :
    IsUniversallyJapanese O :=
  have := isUniversallyJapanese_int
  IsUniversallyJapanese.of_finiteType ℤ O

end Lib.HilbertModularForms.Geometry.Engine
