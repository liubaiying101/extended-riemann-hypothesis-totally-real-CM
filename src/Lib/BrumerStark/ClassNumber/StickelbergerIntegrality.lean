module

public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.ClassNumber.StickelbergerIntegral

/-!
# Stickelberger Integrality and Fitting Ideal Equality

Exports the analytic minus class-number formula (`MinusFormulaBundle`, Dasgupta–Kakde Lemma 2.1)
together with the class-number and Fitting-ideal equality modules proving Dasgupta–Kakde (2023),
§§4–5 and culminating in:

* `Lib.BrumerStark.ClassNumber.inclusionImpliesEquality : InclusionImpliesEqualityProp`
* `Lib.BrumerStark.ClassNumber.stickelbergerIntegrality : StickelbergerIntegralityProp`
-/

@[expose] public section

namespace Lib.BrumerStark.ClassNumber

/-- **Stickelberger integrality** (`StickelbergerIntegralityProp`, DK eq. (2), `bs-refs/dk.txt`
L151–153): for every `DKSData` and `Sram = S_ram(H/F)` there is `Θ_{Sram,T}^# ∈ ℤ[G]`. Follows from
`exists_stickelbergerSharpT`, since `T` avoids `ℓ` and `H / F` is unramified outside `ℓ`. -/
theorem stickelbergerIntegrality : StickelbergerIntegralityProp := by
  intro ℓ _ F H _ _ _ _ _ _ _ _ D Sram hSram
  refine exists_stickelbergerSharpT F H Sram D.T
    (fun v hv ↦ not_not.mp ((hSram v).not.mp hv)) ?_ D.hT_cond1
  exact Finset.disjoint_left.mpr fun v hvS hvT ↦ (hSram v).mp hvS (D.hram v (D.hT_ℓ v hvT))

end Lib.BrumerStark.ClassNumber
