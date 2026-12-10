module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitBaseNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.CuspDichotomy
import Mathlib.Tactic.HaveI

/-!
# Orbit-Cover Factor Compatibility and Cusp Dichotomy (`YOrbBaseFactor`)

Proves:
- `yOrbFactor_eq_baseProj` (**G1**): identifies `yOrbFactorμ` evaluated on `yOrbUnrToGlobal U 𝔫 o y`
  with the orbit-base projection `((orbitBaseClosure ...).proj j).left` evaluated on
  `selfNormTo ... (normUnrToNorm ... (yOrbUnrToBaseNorm U 𝔫 o y))`.
- `baseProj_mem_cuspLocus_of_yOrb` (**G2**): if `yOrbUnrToGlobal U 𝔫 o y` lands in
  `rmAugCuspLocus` on some factor `j`, then `yOrbUnrToBaseNorm U 𝔫 o y` lands in `rmAugCuspLocus`
  on every base projection `j₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section YOrbBaseFactor

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **(G1):** Factor `j` of `yOrbUnrToGlobal U 𝔫 o y` equals the `j`-projection of the normalized
orbit-base image `selfNormTo ... (normUnrToNorm U ... (yOrbUnrToBaseNorm U 𝔫 o y))`. -/
theorem yOrbFactor_eq_baseProj (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) (y : yOrbUnr U 𝔫 o) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
    yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j (yOrbUnrToGlobal U 𝔫 o y) =
      ((orbitBaseClosure U.G 𝔫 (orbitBaseClass 𝔫 o)).proj j).left
        (selfNormTo (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o))
          (normUnrToNorm U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))
            (yOrbUnrToBaseNorm U 𝔫 o y))) := by
  let _ := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
  calc yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j (yOrbUnrToGlobal U 𝔫 o y)
      = ((orbitBaseClosure U.G 𝔫 (orbitBaseClass 𝔫 o)).proj j).left
          (yOrbToBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o) (yOrbUnrToGlobal U 𝔫 o y)) := rfl
    _ = ((orbitBaseClosure U.G 𝔫 (orbitBaseClass 𝔫 o)).proj j).left
          (selfNormTo (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o))
            (yOrbToBaseNorm U.G 𝔫 (orbitBaseClass 𝔫 o) (yOrbUnrToGlobal U 𝔫 o y))) := by
        rw [← yOrbToBaseNorm_selfNormTo U.G 𝔫 (orbitBaseClass 𝔫 o), Scheme.Hom.comp_apply]
    _ = ((orbitBaseClosure U.G 𝔫 (orbitBaseClass 𝔫 o)).proj j).left
          (selfNormTo (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o))
            (normUnrToNorm U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))
              (yOrbUnrToBaseNorm U 𝔫 o y))) := by
        rw [← Scheme.Hom.comp_apply (f := yOrbUnrToGlobal U 𝔫 o),
          (isPullback_yOrbUnrToBaseNorm U 𝔫 o).w, Scheme.Hom.comp_apply]

/-- **(G2):** If `yOrbUnrToGlobal U 𝔫 o y` lands in `rmAugCuspLocus` on some factor `j`, then
`yOrbUnrToBaseNorm U 𝔫 o y` lands in `rmAugCuspLocus` on every base projection `j₀`. -/
theorem baseProj_mem_cuspLocus_of_yOrb (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (y : yOrbUnr U 𝔫 o) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
    (∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫,
      yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j (yOrbUnrToGlobal U 𝔫 o y) ∈
        rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) →
    ∀ j₀ : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫,
      ((orbitBaseClosure U.G 𝔫 (orbitBaseClass 𝔫 o)).proj j₀).left
          (selfNormTo (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o))
            (normUnrToNorm U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))
              (yOrbUnrToBaseNorm U 𝔫 o y))) ∈
        rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j₀.2)) := by
  rintro ⟨j, hj⟩ j₀
  rw [← yOrbFactor_eq_baseProj U 𝔫 o j₀ y]
  exact (yOrbμ_cusp_dichotomy U.G 𝔫 (orbitBaseClass 𝔫 o) (yOrbUnrToGlobal U 𝔫 o y)).resolve_right
    (fun hnot ↦ hnot j hj) j₀

end YOrbBaseFactor

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
