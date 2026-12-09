module

public import Lib.HilbertGalois.Interface.CarayolShimura
public import Lib.HilbertGalois.Rational.OddRankGlue

/-!
# `HigherDegreeOrdinaryGaloisRepProp` from `HilbertGalRepExistenceProp` and `WildOrdinarityProp`

Proves `HigherDegreeOrdinaryGaloisRepProp` (defined in `OddRankGlue.lean`) from
`HilbertGalRepExistenceProp` and `WildOrdinarityProp`.
-/

@[expose] public section

namespace Lib.HilbertGalois.Rational

/-- Discharges `HigherDegreeOrdinaryGaloisRepProp` directly from `HilbertGalRepExistenceProp`
and `WildOrdinarityProp` by dropping the `Odd ℓ` assumption when invoking the two seams and
forwarding the existence witness to `hWild`. -/
theorem higherDegreeOrdinaryGaloisRep_of_exist_wild
    (hExist : HilbertGalRepExistenceProp) (hWild : WildOrdinarityProp) :
    HigherDegreeOrdinaryGaloisRepProp := by
  intro ℓ _ _ F _ _ _ _ hF k hk_odd hk3 𝔫 hℓ_dvd O' _ _ _ _ _ ι hι ψ f hf hf0 a α hT hU hord
  obtain ⟨ρ, hcont, hss, hunram, htr, hdet, hodd⟩ :=
    hExist ℓ F hF k hk_odd hk3 𝔫 hℓ_dvd O' ι hι ψ f hf hf0 a α hT hU hord
  have hord_rep :=
    hWild ℓ F hF k hk_odd hk3 𝔫 hℓ_dvd O' ι hι ψ f hf hf0 a α hT hU hord
      ρ hcont hss hunram htr hdet
  exact ⟨ρ, hcont, hunram, htr, hdet, hodd, hord_rep⟩

end Lib.HilbertGalois.Rational
