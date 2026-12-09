module

public import Lib.BrumerStark.DyadicRibet.CascadeLemma
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicity
public import Lib.BrumerStark.DyadicRibet.ComplexExactness
public import Lib.BrumerStark.DyadicRibet.SpecializationLemma
import Lib.BrumerStark.DyadicRibet.RelationMatrix

/-!
# Dyadic Residually Indistinguishable Ribet Lemma (`IndistinguishableRibetProp`)

Assembles `ModuleSetup`, `RelationMatrix`, `SpecializationLemma`, `CascadeLemma`,
`ComplexAcyclicity`, and `ComplexExactness` to prove
`Lib.BrumerStark.DyadicRibet.indistinguishableRibet : Lib.BrumerStark.IndistinguishableRibetProp`.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace Lib.BrumerStark.DyadicRibet

/-- Vanishing of `H¹(B, J') → H¹(B, J)` for every `MatrixShape` (`BS2` §7.5–§7.6). -/
theorem borelH1_inclJ'ToJ_eq_zero (sh : MatrixShape) :
    (RationalGL2.borelCohomologyFunctor ℤ 1).map (inclJ'ToJ sh) = 0 := by
  obtain ⟨CB, DB, φB, hC0, hD0, eC, hφ0, hcomm, hImC, hImD, hD_acyc⟩ :=
    exists_borelLift_complexCD sh
  obtain ⟨N, hN⟩ := complexC_vanish_of_gt sh
  have hCB_vanish : ∀ q : ℕ, N < q → Subsingleton (CB.X q) := fun q hq ↦ by
    have := hN q hq
    exact (eC q).injective.subsingleton
  have hCB_exact : ∀ q : ℕ, CB.ExactAt (q + 1) := fun q ↦
    exactAt_bmod_of_linearEquiv CB (complexC sh) eC hcomm q (complexC_exactAt sh q)
  exact cascade_borelH1_eq_zero ℤ (RPolyBMod sh) CB DB φB N hCB_vanish hCB_exact hD_acyc
    (subcomoduleJ' sh) (subcomoduleJ sh) (subcomoduleJ'_le_subcomoduleJ sh)
    hC0 hD0 hφ0 hImC hImD

/-- Construction of an `IndistinguishableRibetDatum` for a `v₀`-adapted `RibetInput`. -/
theorem nonempty_datum_of_adapted_input (S : RibetInput) (hM0 : S.M S.v₀ = 1) :
    Nonempty (IndistinguishableRibetDatum S.𝕋 S.I S.ρ S.χ S.ψ S.𝒢v S.v₀) := by
  refine ⟨{
    N := NMod S
    finite := finite_NMod S
    lam := ribetLam S
    y := ribetY S
    cocycle := ribetCocycle_mul S
    cocycle_v₀ := ribetCocycle_v₀ S
    cocycle_local := ribetCocycle_local S
    span_eq_top := ribet_span_eq_top S
    fitting_le := mem_I_of_forall_augRelData_det S hM0 fun A ↦
      lemma711_det_mem_I hM0 A (borelH1_inclJ'ToJ_eq_zero A.shape)
  }⟩

/-- **BS2 Theorem 7.1 (`L514–528`)**: the residually indistinguishable Ribet lemma for reduced
Noetherian local `𝕋` and `𝒫 = ∅` (`IndistinguishableRibetProp`). -/
theorem indistinguishableRibet : Lib.BrumerStark.IndistinguishableRibetProp := by
  intro 𝕋 _ _ _ _ hchar I hI 𝒢 _ ρ χ ψ hres htr hdet hirr ι _ 𝒢v M η ξ hloc hξ hfin v₀
  let S : RibetInput := {
    𝕋 := 𝕋, hchar := hchar, I := I, hI := hI, 𝒢 := 𝒢, ρ := ρ, χ := χ, ψ := ψ,
    hres := hres, htr := htr, hdet := hdet, hirr := hirr, ι := ι, 𝒢v := 𝒢v, M := M,
    η := η, ξ := ξ, hloc := hloc, hξ := hξ, hfin := hfin, v₀ := v₀
  }
  exact S.nonempty_datum_of_adapted
    (nonempty_datum_of_adapted_input S.adapted S.adapted_M_v₀)

end Lib.BrumerStark.DyadicRibet
