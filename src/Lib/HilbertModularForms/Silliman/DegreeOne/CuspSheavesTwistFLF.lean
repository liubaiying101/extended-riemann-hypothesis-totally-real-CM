module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommBdry
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommCompat

/-!
# FLF-Normal-Form Twist Isomorphisms for `ℰ₀` and `𝒬_loc` (`g = 1`)

Retypes `tensorPowℒMidℰ₀Iso` and `tensorPow𝒬LocIso` using the canonical `FiniteLocallyFreeSheaf`
object `((InvertibleSheaf.toFiniteLocallyFree (yMid B (dvd_mul_left m pe))).obj
(TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q)).obj` so every object under `⊗` is
syntactically aligned with `pfTensorLeftIso`, `p_tw_inf`, `e_can_inf`, and `chart_comm_abstract`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FLFNormalForm

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem toFiniteLocallyFree_obj_eq {Y : Scheme.{0}} (L : InvertibleSheaf Y) :
    ((InvertibleSheaf.toFiniteLocallyFree Y).obj L).obj = L.obj := rfl

/-- `tensorPowℒMidℰ₀Iso` retyped with the canonical FLF object under `⊗`. -/
def tensorPowℒMidℰ₀IsoF (B : RLocCyclotomicBridge p hm hcop E) {pe w q : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * ((vgMid B (pe * m)).D * q)))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * ((vgMid B (pe * m)).D * q)))) :
    ((InvertibleSheaf.toFiniteLocallyFree (yMid B (dvd_mul_left m pe))).obj
        (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q)).obj ⊗ ℰ₀ B W ≅ ℰ₀ B W' :=
  tensorPowℒMidℰ₀Iso B W W' haFin haInf

theorem tensorPowℒMidℰ₀IsoF_hom (B : RLocCyclotomicBridge p hm hcop E) {pe w q : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * ((vgMid B (pe * m)).D * q)))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * ((vgMid B (pe * m)).D * q)))) :
    (tensorPowℒMidℰ₀IsoF B W W' haFin haInf).hom =
      (tensorPowℒMidℰ₀Iso B W W' haFin haInf).hom := rfl

/-- `tensorPow𝒬LocIso` retyped with the canonical FLF object under `⊗`. -/
def tensorPow𝒬LocIsoF {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (q : ℕ) :
    ((InvertibleSheaf.toFiniteLocallyFree (yMid B (dvd_mul_left m pe))).obj
        (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q)).obj ⊗ 𝒬_loc C hcop_pe ≅
      𝒬_loc C hcop_pe :=
  tensorPow𝒬LocIso C hcop_pe q

theorem tensorPow𝒬LocIsoF_hom {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (q : ℕ) :
    (tensorPow𝒬LocIsoF C hcop_pe q).hom = (tensorPow𝒬LocIso C hcop_pe q).hom := rfl

end FLFNormalForm

end Lib.HilbertModularForms.Silliman.DegreeOne
