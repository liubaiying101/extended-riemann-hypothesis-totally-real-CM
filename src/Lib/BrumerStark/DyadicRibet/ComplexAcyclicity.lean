module

public import Lib.BrumerStark.DyadicRibet.ComplexConstruction
public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.Main
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper19b
import Lib.General.Groups.RationalGL2.KoszulBorelAcyclicity
import Lib.General.Groups.RationalGL2.MatrixGoodFiltration

/-!
# BS2 §7.5: `B`-Module Structure on `𝒱`, `B`-Equivariant Lift of `C• ⟶ D•`, and `B`-Acyclicity

Defines the `2`-dimensional `B`-module `𝒱 = std|_B ⊗ χ(0, -1)` (matching `RationalGL2`'s
upper-triangular Borel convention where `b_i` scales by `twistChar 1 = χ(1, -1)`), verifies
`𝒱 ⊗ 𝒱∨ ≅ Ad|_B` and `𝒱 ⊗ 𝒱 ≅ Ad|_B(1)`, proves `Ad^{⊗ m} ⊗ R_poly` is `B`-acyclic via
`RationalGL2.borelCohomology_tensor_rPoly_acyclic`, and lifts `complexC ⟶ complexD` to a
`B`-equivariant chain map `CB ⟶ DB` whose positive-degree terms `DB.X q` are `B`-acyclic.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet

section BorelModules

universe u

variable (R : Type u) [CommRing R]

/-- The `2`-dimensional `B`-module `𝒱 := std|_B ⊗ χ(0, -1)` (`BS2` L738; in `RationalGL2`'s
upper-triangular Borel convention, `A := e₁ ⊗ 1` and `B := -e₀ ⊗ 1` satisfy `B`-weight
`twistChar 1 = χ(1, -1)` on `B` and `⋀² 𝒱 ≅ R(1)`). -/
def scriptV : RationalGL2.BMod R :=
  RationalGL2.tensorB R ((RationalGL2.resB R).obj (RationalGL2.stdObj R))
    (RationalGL2.charModule R 0 (-1))

/-- The dual `B`-module `𝒱∨ := std∨|_B ⊗ χ(0, 1)`. -/
def scriptVDual : RationalGL2.BMod R :=
  RationalGL2.tensorB R ((RationalGL2.resB R).obj (RationalGL2.stdDualObj R))
    (RationalGL2.charModule R 0 1)

/-- Iterated tensor power `Ad^{⊗ m}` as a rational `GL₂`-module (`BS2` L761, L764). -/
def adTensorPow : ℕ → RationalGL2.GL2Mod R
  | 0 => RationalGL2.trivialGL2 R
  | m + 1 => RationalGL2.tensorGL2 R (RationalGL2.adObj R) (adTensorPow m)

end BorelModules

section GoodAndAcyclic

/-- `Ad = std ⊗ std∨` is a good `ℤ`-module (`BS2` L642, L648). -/
theorem isGoodIntModule_adObj : RationalGL2.IsGoodIntModule (RationalGL2.adObj ℤ) :=
  ComplexAcyclicityHelper.isGoodIntModule_adObj

/-- Every tensor power `Ad^{⊗ m}` is a good `ℤ`-module (`BS2` L648, L764). -/
theorem isGoodIntModule_adTensorPow (m : ℕ) :
    RationalGL2.IsGoodIntModule (adTensorPow ℤ m) := by
  induction m with
  | zero => exact ComplexAcyclicityHelper.isGoodIntModule_adTensorPow 0
  | succ m ih => exact RationalGL2.isGoodIntModule_tensorGL2 isGoodIntModule_adObj ih

/-- `Ad^{⊗ m} ⊗ R_poly` is `B`-acyclic for all `m : ℕ` (`BS2` Cor. 7.9(2), L764). -/
theorem borelCohomology_adTensorPow_rPoly_acyclic (sh : MatrixShape) (m : ℕ) {i : ℕ} (hi : 0 < i) :
    Subsingleton (RationalGL2.borelCohomology ℤ
      (RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (adTensorPow ℤ m)) (RPolyBMod sh)) i) :=
  RationalGL2.borelCohomology_tensor_rPoly_acyclic (R0Ring sh)
    (isGoodIntModule_adTensorPow m) sh.r sh.B0 hi

/-- Canonical `B`-module isomorphism `𝒱 ⊗ 𝒱∨ ≅ Ad|_B` (`BS2` L739). -/
theorem scriptV_tensor_dual_iso_ad :
    Nonempty (RationalGL2.tensorB ℤ (scriptV ℤ) (scriptVDual ℤ) ≅
      (RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) :=
  ComplexAcyclicityHelper.scriptV_tensor_dual_iso_ad

/-- Canonical `B`-module isomorphism `𝒱 ⊗ 𝒱 ≅ Ad|_B(1)` (`BS2` L739). -/
theorem scriptV_tensor_self_iso_ad_twist :
    Nonempty (RationalGL2.tensorB ℤ (scriptV ℤ) (scriptV ℤ) ≅
      RationalGL2.bTwist ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) 1) :=
  ComplexAcyclicityHelper.scriptV_tensor_self_iso_ad_twist

/-- **BS2 §7.5 (`L737–764`)**: `B`-equivariant lift of `complexC sh ⟶ complexD sh` to a chain map
`CB ⟶ DB` in `BMod ℤ` with `CB.X 0 = DB.X 0 = RPolyBMod sh`, `im(d^C₁) = J'`, `im(d^D₁) = J`,
underlying `ℤ`-chain complex of `CB` isomorphic to `complexC sh`, and every `DB.X q` (`q ≥ 1`)
`B`-acyclic (being a finite direct sum of `Ad^{⊗ m} ⊗ R_poly`). -/
theorem exists_borelLift_complexCD (sh : MatrixShape) :
    ∃ (CB DB : ChainComplex (RationalGL2.BMod ℤ) ℕ) (φB : CB ⟶ DB)
      (hC0 : CB.X 0 = RPolyBMod sh) (hD0 : DB.X 0 = RPolyBMod sh)
      (eC : ∀ q : ℕ, (CB.X q : Type) ≃ₗ[ℤ] ((complexC sh).X q : Type)),
      (φB.f 0 = eqToHom (hC0.trans hD0.symm)) ∧
      (∀ (q : ℕ) (x : CB.X (q + 1)),
        eC q ((CB.d (q + 1) q) x) = ((complexC sh).d (q + 1) q).hom (eC (q + 1) x)) ∧
      LinearMap.range (RationalGL2.toBLinearMap ℤ (CB.d 1 0 ≫ eqToHom hC0)) =
        (idealJ' sh).restrictScalars ℤ ∧
      LinearMap.range (RationalGL2.toBLinearMap ℤ (DB.d 1 0 ≫ eqToHom hD0)) =
        (idealJ sh).restrictScalars ℤ ∧
      (∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, 1 ≤ i →
        Subsingleton (RationalGL2.borelCohomology ℤ (DB.X q) i)) :=
  ComplexAcyclicityHelper.exists_borelLift_complexCD sh

end GoodAndAcyclic

end Lib.BrumerStark.DyadicRibet
