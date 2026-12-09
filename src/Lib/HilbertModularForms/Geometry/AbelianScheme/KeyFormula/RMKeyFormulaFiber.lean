module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcov
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcovAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHfree
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHker
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHpol
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaInstDefs

/-!
# RM Key Formula Fiber Input Assembly

Assembles `rm_hd`, `rm_hcov`, `rm_hfree`, `rm_hker`, and `rm_hpol` with `FieldFiberDualityInput`
into `rm_keyFormulaFiberInput_of_duality : RMKeyFormulaFiberInput X C_aug hA3`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- **`rm_keyFormulaFiberInput_of_duality`**: discharges `hd`, `hcov`, `hfree`, `hker`, and `hpol`
of `RMKeyFormulaFiberInput X C_aug hA3`, leaving only `FieldFiberDualityInput` for the RM family
over `U_K = augMinCompactOpenGenFiber X C_aug`. -/
theorem rm_keyFormulaFiberInput_of_duality
    (hg : 2 ≤ Module.finrank ℚ F)
    (hιO : Function.Injective ιO)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    [SmoothOfRelativeDimension (Module.finrank ℚ F)
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).toOver.hom]
    (hF : FieldFiberDualityInput
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3))
      (Module.finrank ℚ F)
      (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3))
      (rmThetaSections X (rmGenFiberToAbelian X C_aug hA3))) :
    RMKeyFormulaFiberInput X C_aug hA3 := by
  intro _ _ h2 _ hpar hproj
  refine ⟨rmThetaSectionCount P he hn r, rmThetaSections X (rmGenFiberToAbelian X C_aug hA3),
    rm_hd hg P he hn hr hr1,
    rm_hcov hT X (rmGenFiberToAbelian X C_aug hA3),
    rm_hfree hT X C_aug hA3 hιO h2 hpar hproj,
    rm_hker hT X C_aug hA3,
    hF,
    rm_hpol hT X C_aug hA3⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
