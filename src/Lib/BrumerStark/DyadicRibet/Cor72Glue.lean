module

public import Lib.BrumerStark.Interface.IndistinguishableRibet
import Lib.BrumerStark.DyadicRibet.Cor72CocycleDescent

/-!
# Dyadic Fitting-Ideal Inclusion (`DyadicRibetTrackProp`)

Assembles `Cor72Algebra`, `Cor72GaloisSetup`, and `Cor72CocycleDescent` to prove
`Lib.BrumerStark.DyadicRibet.dyadicRibetTrack : Lib.BrumerStark.DyadicRibetTrackProp`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

/-- **BS2 Corollary 7.2 (`L530–533`)** restricted to an extension-closed base-field class `C`. -/
theorem dyadicRibetTrackFor (C : BaseFieldClass) : Lib.BrumerStark.DyadicRibetTrackFor C := by
  intro _hRW hIR hGal F H _ _ _ _ _ _ _ _ hC D Θ_sharp hΘ RW
  let : Algebra H New.Ω := (IsAlgClosed.lift (M := New.Ω) (R := ℚ) (S := H)).toRingHom.toAlgebra
  let : Algebra F New.Ω :=
    ((algebraMap H New.Ω).comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H New.Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rcases hGal F H hC D Θ_sharp hΘ with hunit | ⟨E, ⟨G⟩⟩
  · exact cor72_unit_case D Θ_sharp RW hunit
  · have : IsNoetherianRing E.Hecke := dyadicHecke_isNoetherian E
    have : IsReduced E.Hecke := E.isReduced
    obtain ⟨v₀, hv₀⟩ := dyadicS_nonempty D
    obtain ⟨htr, hdet⟩ := dyadicGalois_trace_det_congr E G
    obtain ⟨M, η, ξ, hloc, hξ⟩ := dyadicGalois_local_triangular E G
    obtain ⟨Drib⟩ := hIR E.Hecke (dyadicHecke_charZero_nonZeroDivisors E)
      (dyadicEisensteinIdeal E) (dyadicEisensteinIdeal_ne_top E)
      Gal(New.Ω/F) G.ρ (dyadicCycChar E) (dyadicTautChar E)
      (dyadicHecke_res_indistinguishable E) htr hdet G.irreducible
      (DyadicPlaceIdx D) dyadicDecompGroup M η ξ hloc hξ
      (dyadicGalois_span_finite E G) ⟨v₀, hv₀⟩
    obtain ⟨f, hf⟩ := exists_surj_nabla_to_NBarSharp E RW Drib
    exact cor72_descent_from_O₀ D Θ_sharp RW E
      (fitting_nabla_over_O₀_le E RW Drib f hf)

/-- **BS2 Corollary 7.2 (`L530–533`)**: `RitterWeissProp₂ → IndistinguishableRibetProp →
DyadicGaloisRepProp → DyadicFittingHiProp` (`DyadicRibetTrackProp`). -/
theorem dyadicRibetTrack : Lib.BrumerStark.DyadicRibetTrackProp :=
  dyadicRibetTrackFor_all_iff.mp (dyadicRibetTrackFor .all)

end Lib.BrumerStark.DyadicRibet
