module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaInstDefs
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalBaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaBase
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaProj
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.RMKeyFormulaOver
import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange

/-!
# Real-Multiplication Key Formula: `CharZeroHodgeKeyUnitProp`

Derives `charZeroHodgeKeyUnitProp : CharZeroHodgeKeyUnitProp` directly from the integral key
formula `BoundaryFrame.rm_keyFormula_over_of_primeUnit_forall` over the generic fibre
`U_K = augMinCompactOpenGenFiber X C_aug` (specializing at `p = 2`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **Unconditional char-0 Hodge–theta key formula (`CharZeroHodgeKeyUnitProp`).** -/
theorem charZeroHodgeKeyUnitProp : CharZeroHodgeKeyUnitProp := by
  intro F _ _ _ hg P p0 e he n r hn hr hr1 i _ _ O _ _ _ _ ιO hιO hT C C0 X C_aug hA3
  let f := rmGenFiberToAbelian X C_aug hA3
  let φ := finiteToAbelianOfRmMinCompactAug X C_aug hA3
  let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
    Limits.pullback.fst _ _
  have hf : f = pK ≫ φ := rfl
  have := isLocallyNoetherian_augMinCompactOpenGenFiber X C_aug hA3
  have := isIntegral_augMinCompactOpenGenFiber hιO X C_aug
  have := isNormalScheme_augMinCompactOpenGenFiber X C_aug
  have h2_ne : (2 : Γ(augMinCompactOpenGenFiber X C_aug, ⊤)) ≠ 0 :=
    (isUnit_two_augMinCompactOpenGenFiber X C_aug).ne_zero
  have hunits : ∀ q : ℕ, Nat.Prime q → q ≠ 2 →
      IsUnit (q : Γ(augMinCompactOpenGenFiber X C_aug, ⊤)) :=
    fun q hq _ ↦ isUnit_natCast_augMinCompactOpenGenFiber X C_aug hq.ne_zero
  have hrel : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
    X.relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) _ f
  obtain ⟨N, hN, hiso⟩ := rm_keyFormula_over_of_primeUnit_forall hg hT X f 2 h2_ne hunits
  refine ⟨N, hN, ?_⟩
  have hω : LineBundleClass.pullback pK
        (LineBundleClass.mk (augMinCompactHodgeOpen X C_aug hA3)) =
      LineBundleClass.mk (globalHodgeLine _ (rmAbelianSchemeOver X f) (Module.finrank ℚ F)) := by
    have h1 : LineBundleClass.mk (augMinCompactHodgeOpen X C_aug hA3) =
        LineBundleClass.pullback φ (LineBundleClass.mk
          (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F))) :=
      (LineBundleClass.pullback_mk _ _).symm
    rw [h1, LineBundleClass.pullback_comp, ← hf, LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      (globalHodgeLine_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) f)
  have hL : LineBundleClass.pullback pK
        (LineBundleClass.mk (augMinCompactHalfThetaOpen X C_aug hA3)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback
        (f ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)).obj
        (projSpaceTwistingSheafOne _)) := by
    have h1 : LineBundleClass.mk (augMinCompactHalfThetaOpen X C_aug hA3) =
        LineBundleClass.pullback (φ ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)
          (LineBundleClass.mk (projSpaceTwistingSheafOne _)) :=
      (LineBundleClass.pullback_mk _ _).symm
    rw [h1, LineBundleClass.pullback_comp, ← Category.assoc, ← hf, LineBundleClass.pullback_mk]
  change Nonempty (((InvertibleSheaf.pullback pK).obj
      (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) N)).obj ≅
    ((InvertibleSheaf.pullback pK).obj
      (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * N))).obj)
  apply LineBundleClass.mk_eq_mk_iff.mp
  rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow,
    LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    hω, hL, ← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]
  exact LineBundleClass.mk_eq_mk_iff.mpr hiso

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
