module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ConsecWeightSections.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.OrbTrivTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamConvWt
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamOutput
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamRawOrb
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ComplexEmbedding
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamNormalize
import Mathlib.Tactic.Choose

/-!
# Orbit-Cusp Trivialization and Constant-Term Comparison

Proves `nonempty_optionCSeamOutput`: `S7OptionCSeamOutput P p 𝔫 hg hsqf` is inhabited for
every `(P, p, 𝔫, hg, hsqf)`:
* `exists_seam_sign` (`SeamRawOrb`) fixes the sign `s_c q`;
* `exists_normalized_triv_at_cusp` (`SeamNormalize`) gives the normalised cusp family `D`;
* `trivOrbOfCusp D hD` (`OrbTrivTransport`) is the per-orbit trivialization;
* `hconv_wt`: `exists_consec_weight_nonvanishing_sections_at` + `tateQExp_conv_data_of_normalized`
  + `hasConvCuspSection_of_tateQExp_conv`;
* `hraw_orb`: `rawConstTerm_eq_constCoeff_of_seam` + `tateTrivOfOrbit_constTerm_out_eq`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter FractionalIdeal IsLocalRing MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section Main

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **The Option-C seam output is inhabited.** -/
theorem nonempty_optionCSeamOutput (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    Nonempty (S7OptionCSeamOutput P p 𝔫 hg hsqf) := by
  let U := mkTrueSetup P p 𝔫
  obtain ⟨φO, hφO⟩ := ThetaMinorBridge.exists_complex_embedding_extending_ιO U
  choose s_c hs_c using exists_seam_sign P p 𝔫 hg hsqf
  choose D hD hN using exists_normalized_triv_at_cusp P p 𝔫 hg hsqf s_c
  choose b u Θ hb hu hmatch hΘ_ne hΘ hconv using
    fun q : Quotient (cuspDiaSetoid p 𝔫) ↦
      hN (Quotient.out q) (cuspStepG_out U 𝔫 q) q (Quotient.out_eq q)
  let τs : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
  choose k₀ hs₀ hs₁ using fun q : Quotient (cuspDiaSetoid p 𝔫) ↦
    ConsecWeightSections.exists_consec_weight_nonvanishing_sections_at P p 𝔫 hg hsqf φO hφO q τs
  let TT' := tateTrivOfOrbit P p 𝔫 hg hsqf (ι_orb_unconditional P p 𝔫 hg hsqf)
    (hι_orb_unconditional P p 𝔫 hg hsqf) (trivOrbOfCusp D hD)
  refine ⟨{ φO := φO, hφO := hφO, triv_orb := trivOrbOfCusp D hD, k₀ := k₀,
            hconv_wt := ?_, hraw_orb := ?_ }⟩
  · intro q k hk
    have hcodim := TT'.hcodim (Quotient.out q)
    rcases hk with rfl | rfl
    · obtain ⟨s₀, h₀⟩ := hs₀ q
      exact hasConvCuspSection_of_tateQExp_conv D hD q φO hφO hcodim _
        (tateQExp_conv_data_of_normalized D q φO hφO hcodim _ (Θ q) (hΘ_ne q) τs s₀ h₀
          (fun t ↦ hconv q hcodim φO hφO _ t))
    · obtain ⟨s₁, h₁⟩ := hs₁ q
      exact hasConvCuspSection_of_tateQExp_conv D hD q φO hφO hcodim _
        (tateQExp_conv_data_of_normalized D q φO hφO hcodim _ (Θ q) (hΘ_ne q) τs s₁ h₁
          (fun t ↦ hconv q hcodim φO hφO _ t))
  · intro hpos φO' hφO' q' r q_orb s
    have hcodim := TT'.hcodim (Quotient.out q_orb)
    have hR := rawConstTerm_eq_constCoeff_of_seam hg P p 𝔫 hpos hsqf φO' hφO' q' r q_orb s _
      (s_c q_orb) (b q_orb) (u q_orb) (Θ q_orb) (hb q_orb) (hu q_orb) (hmatch q_orb) (hΘ q_orb)
      (hs_c q_orb) (hconv q_orb hcodim φO' hφO' _ _)
    exact hR.trans (congrArg φO'
      (tateTrivOfOrbit_constTerm_out_eq D hD hpos q' r q_orb hcodim s).symm)

end Main

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
