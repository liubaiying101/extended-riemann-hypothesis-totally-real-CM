module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.CycAwayRingBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CuspPointCharts
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberActionMap

/-!
# Stabilizer-Invariant Formal Rings at Cusp Points

For `P : CuspPointCharts D y` and a cusp `c`:
1. `stabSub P c`: the subring of `CuspFormalRing OC c P.A` fixed by every `h ∈ L.H₁` fixing
   `(OC.chart c).section_`.
2. `stabSmallEquiv P c`: `stabSub P c ≃+* FormalRingQ0Lat (D.Lat c) … (D.U_grp c) … P.A`.
3. `stabFinalEquiv P c`: the same, followed by base change along `P.eA : P.A ≃+* cuspPointRing`.
4. `adic_mem_stabSub`: completed functions pulled back from `y` are stabilizer-invariant.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section StabRing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
  {D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H} {y : quotient (levelCoverTrue U 𝔫).σY'}

/-- Stabilizer-invariant subring of `CuspFormalRing OC c P.A`. -/
def stabSub (P : CuspPointCharts D y) (c : CuspPUnramFin p 𝔫) :
    Subring (CuspFormalRing OC c P.A) where
  carrier := {f | ∀ (h : (levelCoverTrue U 𝔫).H₁)
    (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
      (OC.chart c).section_),
    formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
      (chartPt_act_eq OC P.hz hfix) (P.e c) (P.e c) f = f}
  mul_mem' {a b} ha hb h hfix := by rw [map_mul, ha h hfix, hb h hfix]
  one_mem' h hfix := map_one _
  add_mem' {a b} ha hb h hfix := by rw [map_add, ha h hfix, hb h hfix]
  zero_mem' h hfix := map_zero _
  neg_mem' {a} ha h hfix := by
    have h0 := map_add (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
      (chartPt_act_eq OC P.hz hfix) (P.e c) (P.e c)) a (-a)
    rw [add_neg_cancel, map_zero, ha h hfix] at h0
    exact (neg_eq_of_add_eq_zero_right h0.symm).symm

/-- Stabilizer invariants `≃+*` the small-lattice formal ring over `P.A`. -/
def stabSmallEquiv (P : CuspPointCharts D y) (c : CuspPUnramFin p 𝔫) :
    stabSub P c ≃+* FormalRingQ0Lat (D.Lat c) (OC.chart c).M_hi
      ((D.hLat_le c).trans (OC.chart c).hL) (D.U_grp c) (D.hU_grp c) (D.hUL_small c) P.A where
  toFun f := ⟨⟨f.1.1.1, ((P.hstab c f.1).mp f.2).1⟩, ((P.hstab c f.1).mp f.2).2⟩
  invFun g :=
    ⟨⟨⟨g.1.1, fun u ↦ g.1.2 ⟨u.1, D.hU_le c u.2⟩⟩,
      fun ν hν ↦ g.2 ν (fun hs ↦ hν (D.hLat_le c hs))⟩,
     (P.hstab c _).mpr ⟨g.1.2, g.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Final per-cusp identification `stabSub P c ≃+* FormalRingQ0Lat (small) (cuspPointRing)`. -/
def stabFinalEquiv (P : CuspPointCharts D y) (c : CuspPUnramFin p 𝔫) :
    stabSub P c ≃+* FormalRingQ0Lat (D.Lat c) (OC.chart c).M_hi
      ((D.hLat_le c).trans (OC.chart c).hL) (D.U_grp c) (D.hU_grp c) (D.hUL_small c)
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y) :=
  (stabSmallEquiv P c).trans (formalRingQ0LatRingEquiv P.eA)

theorem stabFinalEquiv_coeff (P : CuspPointCharts D y) (c : CuspPUnramFin p 𝔫)
    (x : stabSub P c) (ν : PosSupport (OC.chart c).M_hi) :
    (stabFinalEquiv P c x).1.1.coeff ν = P.eA (x.1.1.1.coeff ν) :=
  rfl

theorem stabFinalEquiv_constCoeff (P : CuspPointCharts D y) (c : CuspPUnramFin p 𝔫)
    (x : stabSub P c) :
    FormalQSeries.constCoeffHom (stabFinalEquiv P c x).1.1 =
      P.eA (FormalRingQ0Lat.constCoeffHom P.A x.1) :=
  rfl

/-- Completed functions pulled back from `y` are stabilizer-invariant. -/
theorem adic_mem_stabSub (P : CuspPointCharts D y) (c : CuspPUnramFin p 𝔫)
    (hπ : projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ (P.z c) = y)
    (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y)) :
    P.e c (adicFiberMap (projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ) hπ a) ∈
      stabSub P c := fun h hfix ↦ by
  have := isNoetherianRing_stalk_quotient Q.toPow.toQuot y
  have := isNoetherianRing_stalk_Y' Q.toPow.toQuot (P.z c)
  rw [formalCuspRingEquivOfAut_eq, RingEquiv.symm_apply_apply,
    stalkAutAdic_comp_adicFiberMap _ _ (asIso_hom_projection Q.toPow.toQuot.hσ h.1⁻¹)]

end StabRing

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
