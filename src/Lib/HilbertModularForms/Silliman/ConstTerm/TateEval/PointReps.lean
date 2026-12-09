module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CuspPointCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberInduced
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberOrbits
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StabRing
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.TrivIrr
import Mathlib.Tactic.HaveI

/-!
# Cusp-Point Representatives and Stabilizer Correspondence

For `P : CuspPointCharts D y`:
1. `ptRep P i : ProjFiber` is the point `P.z i.1` over `y`, for `i : CuspFiberIndex`; these are
   `L.H₁`-orbit representatives (`ptRep_orb`, `ptRep_uniq`, via `cuspFiberOrbitEquiv`).
2. `ptTrivAdd P r c`: the additive cusp-stalk trivialization at `P.z c`.
3. `section_fix_of_point_fix`: point stabilizers fix the whole cusp section.
4. `mem_stabInv_iff_ptTriv`: `stabInv (fiberRho …) (ptRep P i)` corresponds to `stabSub P i.1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.InvariantQuotient
  TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section PointReps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
  {D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H} {y : quotient (levelCoverTrue U 𝔫).σY'}

theorem ptRep_proj (P : CuspPointCharts D y) (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ (P.z i.1) = y := by
  obtain ⟨pt', hpt'⟩ := i.2
  have hover : OC.toMultiCuspTateModel.sec i.1 ≫ Q.toPow.toQuot.sBase = 𝟙 _ :=
    OC.toMultiCuspTateModel.hsec_over i.1
  have h1 : pt' = P.pt := by
    rw [← P.hpt, ← hpt']
    change pt' = (OC.toMultiCuspTateModel.sec i.1 ≫ Q.toPow.toQuot.sBase) pt'
    rw [hover]; rfl
  rw [← P.hz, ← h1]
  refine Eq.trans ?_ hpt'
  rfl

/-- Representative point `P.z i.1` in the fiber over `y`. -/
abbrev ptRep (P : CuspPointCharts D y) (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    ProjFiber (levelCoverTrue U 𝔫) Q.toPow.toQuot y :=
  ⟨P.z i.1, ptRep_proj P i⟩

theorem cuspFiberOrbitEquiv_apply_ptRep (P : CuspPointCharts D y)
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)
    (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    letI := fiberH₁Action (Q := Q.toPow.toQuot) y
    cuspFiberOrbitEquiv OC y hy i = Quotient.mk _ (ptRep P i) := by
  let _inst := fiberH₁Action (Q := Q.toPow.toQuot) y
  have hz : (OC.chart i.1).section_ (Q.toPow.toQuot.sBase y) = P.z i.1 := by
    rw [P.hpt]; exact P.hz i.1
  have hmem : projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ
      ((OC.chart i.1).section_ (Q.toPow.toQuot.sBase y)) = y := by
    rw [hz]; exact ptRep_proj P i
  have key : cuspFiberOrbitEquiv OC y hy i =
      Quotient.mk (MulAction.orbitRel (levelCoverTrue U 𝔫).H₁ _)
        (⟨(OC.chart i.1).section_ (Q.toPow.toQuot.sBase y), hmem⟩ :
          ProjFiber (levelCoverTrue U 𝔫) Q.toPow.toQuot y) := rfl
  rw [key]
  exact congrArg _ (Subtype.ext hz)

theorem ptRep_orb (P : CuspPointCharts D y)
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)
    (z : ProjFiber (levelCoverTrue U 𝔫) Q.toPow.toQuot y) :
    letI := fiberH₁Action (Q := Q.toPow.toQuot) y
    ∃ i, ∃ h : (levelCoverTrue U 𝔫).H₁, h • ptRep P i = z := by
  let _inst := fiberH₁Action (Q := Q.toPow.toQuot) y
  let i := (cuspFiberOrbitEquiv OC y hy).symm (Quotient.mk _ z)
  have hi : cuspFiberOrbitEquiv OC y hy i = Quotient.mk _ z := Equiv.apply_symm_apply _ _
  rw [cuspFiberOrbitEquiv_apply_ptRep P hy] at hi
  obtain ⟨h, hh⟩ := Quotient.exact hi
  exact ⟨i, h⁻¹, by rw [← hh, inv_smul_smul]⟩

theorem ptRep_uniq (P : CuspPointCharts D y)
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)
    (i j : CuspFiberIndex OC.toMultiCuspTateModel.sec y) (h : (levelCoverTrue U 𝔫).H₁) :
    letI := fiberH₁Action (Q := Q.toPow.toQuot) y
    h • ptRep P i = ptRep P j → i = j := by
  let _inst := fiberH₁Action (Q := Q.toPow.toQuot) y
  intro hij
  apply (cuspFiberOrbitEquiv OC y hy).injective
  rw [cuspFiberOrbitEquiv_apply_ptRep P hy, cuspFiberOrbitEquiv_apply_ptRep P hy]
  exact Quotient.sound ⟨h⁻¹, show h⁻¹ • ptRep P j = ptRep P i by rw [← hij, inv_smul_smul]⟩

/-- Point stabilizers of `P.z c` fix the whole section `(OC.chart c).section_`. -/
theorem section_fix_of_point_fix (P : CuspPointCharts D y) (c : CuspPUnramFin p 𝔫)
    (g : (levelCoverTrue U 𝔫).G) (hg : ((levelCoverTrue U 𝔫).σY' g).asIso.hom (P.z c) = P.z c) :
    (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom = (OC.chart c).section_ := by
  rcases dvr_spec_eq_generic_or_closed (levelCoverTrue U 𝔫).E.O' P.pt with hgen | hcl
  · refine section_eq_of_genericPoint_eq U 𝔫 ?_ (OC.chart c).section_over ?_
    · rw [Category.assoc, (levelCoverTrue U 𝔫).hσY'_over, (OC.chart c).section_over]
    · rw [← hgen]
      change ((levelCoverTrue U 𝔫).σY' g).asIso.hom ((OC.chart c).section_ P.pt) = _
      rw [P.hz, hg]
  · refine section_eq_of_closedPoint_eq OC g ?_
    rw [← (OC.chart c).section_closedPoint, ← hcl]
    change ((levelCoverTrue U 𝔫).σY' g).asIso.hom ((OC.chart c).section_ P.pt) = _
    rw [P.hz, hg]

/-- `IsGRing` for all stalks of `(levelCoverTrue U 𝔫).Y'` (instance form). -/
instance instIsGRingStalkLevelCoverTrue (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (x : (levelCoverTrue U 𝔫).Y') :
    IsGRing ((levelCoverTrue U 𝔫).Y'.presheaf.stalk x) :=
  isGRing_stalk_levelCoverTrue U 𝔫 x

/-- Additive cusp-stalk trivialization `cuspTriv` at `P.z c` (syntax abbreviation). -/
macro:max "ptTrivAdd% " H:term:max D:term:max P:term:max r:term:max c:term:max : term =>
  `(cuspTriv $H (TrueCoverFormalHodgeTrivInput.hg $D)
    (TrueCoverFormalHodgeTrivInput.hU_fin $D $c) (TrueCoverFormalHodgeTrivInput.hL_ne $D $c)
    (CuspPointCharts.A $P) (CuspPointCharts.hIC $P $c) (CuspPointCharts.hzU $P $c)
    (CuspPointCharts.e $P $c) (CuspPointCharts.ι $P $c) (CuspPointCharts.hι $P $c)
    (CuspPointCharts.triv $P $c) (2 * (Fin.val $r) + 1))

theorem ptTrivAdd_smul (P : CuspPointCharts D y) (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
    (a : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (P.z c)))
      ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (P.z c)))
    (m : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (P.z c)))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk (P.z c))) :
    ptTrivAdd% H D P r c (a • m) = P.e c a * ptTrivAdd% H D P r c m :=
  cuspTriv_smul H D.hg (D.hU_fin c) (D.hL_ne c) P.A (P.hIC c) (P.hzU c) (P.e c)
    (P.ι c) (P.hι c) (P.triv c) (2 * r.1 + 1) a m

theorem ptTrivAdd_germ (P : CuspPointCharts D y) (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
    (W : (levelCoverTrue U 𝔫).Y'.Opens) (hzW : P.z c ∈ W)
    (s : Γ((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj, H.U'.ι ⁻¹ᵁ W)) :
    ptTrivAdd% H D P r c (AdicCompletion.of _ _
        (((Scheme.Modules.pushforward H.U'.ι).obj
          (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj).presheaf.germ W (P.z c) hzW s)) =
      pullCuspFormalSeries H D.hg (D.hU_fin c) (D.hL_ne c) P.A (P.hIC c) hzW (P.e c) (P.ι c)
        (P.hι c) (P.triv c) (2 * r.1 + 1) s :=
  cuspTriv_germ H D.hg (D.hU_fin c) (D.hL_ne c) P.A (P.hIC c) (P.hzU c) (P.e c)
    (P.ι c) (P.hι c) (P.triv c) (2 * r.1 + 1) W hzW s

end PointReps

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
