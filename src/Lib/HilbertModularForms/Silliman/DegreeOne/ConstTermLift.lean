module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ConstTermLiftRat
public import Lib.HilbertModularForms.Silliman.DegreeOne.ConstTermLiftTransport
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts

/-!
# Odd-Weight Constant-Term Lifting for `g = 1`

Proves `routeCppConstTermLift_gOne` for every totally real number field `F` with
`Module.finrank ℚ F = 1`, every prime `p` (including `p = 2`), every polarization `P`, and every
level `𝔫` satisfying `ConstTerm.PrimeToPSquarefreeProp F p 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

/-- **Route C++ S4 (`g = 1`):** unconditional odd-weight constant-term lifting for any totally real
number field `F` of degree `1` over `ℚ` and any level `𝔫` with `PrimeToPSquarefreeProp F p 𝔫`. -/
theorem routeCppConstTermLift_gOne
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hF1 : Module.finrank ℚ F = 1) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsqf : ConstTerm.PrimeToPSquarefreeProp F p 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R),
        v ∈ C_pkChar p k 𝔫 R (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) →
        ∃ G_k ∈ formsOverChar P k 𝔫 R (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))),
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫
              ((Units.map φ.toMonoidHom).comp
                (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)))) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v :=
  routeCppConstTermLift_of_rat routeCppConstTermLift_rat p F hF1 P 𝔫 hsqf R ψ₀

end Lib.HilbertModularForms.Silliman.DegreeOne
