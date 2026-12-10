module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.HilbertModularForms.Silliman.ConstTerm.FrontierAssembly
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1Input
public import Lib.HilbertModularForms.Silliman.Dyadic.DyadicPowerTwoProof
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SillimanAssembly
public import Lib.HilbertModularForms.Silliman.Rationality.RatModelDescent
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.Main

/-!
# End-to-End `SillimanPillar` Assembly

Combines the integral Hasse lift (`ThetaGeneric.routeCppHasseLift_unconditional`, for all primes
`p` and all `[F : ℚ] ≥ 1`), the dyadic power-of-2 theorem (`Dyadic.dyadicPowerTwo_of_classicalX1`),
odd-weight constant-term lifting in degree `g ≥ 2` (`ConstTerm.routeCppConstTermLift_ge2_of_frontier`),
integral `q`-expansion rationality in degree `g ≥ 2` (`Rationality.integralLatticeFull_of_s3RatModels`),
and the algebraic constant-term congruence assembly (`sillimanPillar_of_routeCpp_seams`) into
`sillimanPillar_of_remaining_inputs`, parameterized by `ClassicalX1Input`, `S4ConstTermLiftProp`,
`S3RatModelInputProp`, and `S7FrontierInputProp`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  TauCeti.GlobalNumberFields Lib.BrumerStark Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

/-- Remaining `S4` (`[F : ℚ] = 1`, all primes `p`) odd-weight constant-term lift input. -/
def S4ConstTermLiftProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    Module.finrank ℚ F = 1 →
    ∀ (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
      ConstTerm.PrimeToPSquarefreeProp F p 𝔫 →
      ∀ (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
      (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ),
      ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
        IsAdmissibleWeight p k 𝔫 R →
        let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
          ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
        ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
          ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
            ∀ (φ : R →+* ℂ) (f : AdelicFn F),
              f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
              qExp P k f = QExpansion.map φ G_k →
              constTermMap P p k 𝔫 f = φ ∘ v

/-- Remaining `S3` (`2 ≤ [F : ℚ]`) diamond-free cyclotomic rationality model input. -/
def S3RatModelInputProp : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    2 ≤ Module.finrank ℚ F →
    ∀ (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰),
      ∃ (m : ℕ) (_ : NeZero m) (_ : Algebra (CyclotomicField m ℚ) ℂ),
        Nonempty (Rationality.S3CyclotomicRatModelData P k 𝔫 m)

/-- Remaining `S7` (`2 ≤ [F : ℚ]`, all primes `p`) constant-term lift frontier input. -/
def S7FrontierInputProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
    ConstTerm.PrimeToPSquarefreeProp F p 𝔫 →
    IntegralLatticeFullProp → Nonempty (ConstTerm.S7RouteCppFrontier p F P 𝔫 hg)

/-- **End-to-End Route C++ `SillimanPillar` Stitch:** discharges the full
`Lib.BrumerStark.SillimanPillar` (`SillimanHMFProp`, Contract `#7`) from ONLY the 4 remaining
unmerged Route C++ inputs (`ClassicalX1Input`, `S4ConstTermLiftProp`, `S3RatModelInputProp`, and
`S7FrontierInputProp`). `RouteCppHasseLiftProp` is completely unconditional via `ThetaGen`. -/
theorem sillimanPillar_of_remaining_inputs
    (hX1 : Dyadic.ClassicalX1Input)
    (hS4Const : S4ConstTermLiftProp)
    (hS3 : S3RatModelInputProp)
    (hS7 : S7FrontierInputProp) :
    Lib.BrumerStark.SillimanPillar := by
  have hLat : IntegralLatticeFullProp :=
    Rationality.integralLatticeFull_of_s3RatModels hS3
  have hConst : RouteCppConstTermLiftProp := by
    intro p _ F _ _ _ P 𝔫 hsqf R _ _ _ _ _ ψ₀
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    by_cases h1 : Module.finrank ℚ F = 1
    · exact hS4Const p F h1 P 𝔫 hsqf R ψ₀
    · have hg : 2 ≤ Module.finrank ℚ F := by omega
      obtain ⟨Fr⟩ := hS7 p F hg P 𝔫 hsqf hLat
      exact ConstTerm.routeCppConstTermLift_ge2_of_frontier hg P 𝔫 Fr R ψ₀
  exact sillimanPillar_of_routeCpp_seams hLat ThetaGeneric.routeCppHasseLift_unconditional hConst
    (Dyadic.dyadicPowerTwo_of_classicalX1 hX1)

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
