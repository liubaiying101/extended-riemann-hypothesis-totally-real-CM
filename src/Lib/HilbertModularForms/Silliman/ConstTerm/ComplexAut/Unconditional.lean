module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AutCTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ComplexAutExtend
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ConstTermAutC
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.DiamondAutC

/-!
# Unconditional `S7AutCTransportInput` (`g ≥ 2`, All Primes `p`)

Packages `exists_complexAut_extend`, `exists_autC_form_geTwo`, and `constTermMap_autC` into an
unconditional `S7AutCTransportInput p F P 𝔫` for every totally real field `F` of degree
`2 ≤ [F : ℚ]`, prime `p` (including `p = 2`), polarization `P`, and level `𝔫`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

open NumberField
open scoped nonZeroDivisors NumberField

/-- **Unconditional `Aut(ℂ)` Transport Contract (`g ≥ 2`, all primes `p`):**
discharges `S7AutCTransportInput p F P 𝔫` with zero external assumptions. -/
theorem s7AutCTransportInput_unconditional {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) :
    S7AutCTransportInput p F P 𝔫 where
  exists_complexAut_extend := fun {_ _ _ _ _} φ₁ φ₂ hinj hrange ↦
    exists_complexAut_extend φ₁ φ₂ hinj hrange
  exists_autC_form := fun τ {_} hk {χ} {_} hf ↦
    exists_autC_form_geTwo hF P hk 𝔫 χ hf τ
  constTermMap_autC := fun hsqf τ {_} hk hodd ψ₀ {_ _} hf hfτ hq ↦
    funext fun g ↦ (constTermMap_autC hF P p hk hodd 𝔫 hsqf ψ₀ hf hfτ τ hq g).symm

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
