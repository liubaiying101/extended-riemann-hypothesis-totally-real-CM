module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Ring Action Data `ρ_ring` for the Stalk Identification

1. `stalkRingHom P i : Ô_y →+* FormalRingQ0Lat (small) (cuspPointRing)`: completed functions at `y`
   pulled back to `P.z i.1`, charted by `P.e i.1`, and identified via `stabFinalEquiv`.
2. `stalkIdentEquiv_smul` (`heℰ_act`), `stalkRingHom_globalO` (`hρ_ring_O`) and
   `stalkRingHom_constCoeff` (`hρ_ring_const`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section StalkIdentRing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
  {D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H} {y : quotient (levelCoverTrue U 𝔫).σY'}
  (P : CuspPointCharts D y)

/-- Ring action `ρ_ring i : Ô_y →+* FormalRingQ0Lat (small) (cuspPointRing)`. -/
def stalkRingHom (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
        ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y) →+*
      FormalRingQ0Lat (D.Lat i.1) (OC.chart i.1).M_hi ((D.hLat_le i.1).trans (OC.chart i.1).hL)
        (D.U_grp i.1) (D.hU_grp i.1) (D.hUL_small i.1)
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y) :=
  (stabFinalEquiv P i.1).toRingHom.comp (RingHom.codRestrict
    ((P.e i.1).toRingHom.comp (adicFiberMap (projection (levelCoverTrue U 𝔫).σY'
      Q.toPow.toQuot.hσ) (ptRep_proj P i))) (stabSub P i.1)
    (adic_mem_stabSub P i.1 (ptRep_proj P i)))

theorem stalkRingHom_apply (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y)) :
    stalkRingHom P i a = stabFinalEquiv P i.1 ⟨P.e i.1 (adicFiberMap
      (projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ) (ptRep_proj P i) a),
      adic_mem_stabSub P i.1 (ptRep_proj P i) a⟩ :=
  rfl

/-- `hρ_ring_const`. -/
theorem stalkRingHom_constCoeff (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y)) :
    FormalQSeries.constCoeffHom (stalkRingHom P i a).1.1 =
      secCompletedEval Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec i.1)
        (OC.toMultiCuspTateModel.hsec_over i.1) i.2 a := by
  rw [stalkRingHom_apply, stabFinalEquiv_constCoeff]
  exact P.he_const i.1 (ptRep_proj P i) i.2 a

theorem adicFiberMap_globalToCompletedStalk {X Y : Scheme.{0}} (π : Y ⟶ X) {y : X} {z : Y}
    (hz : π z = y) (t : Γ(X, ⊤)) :
    adicFiberMap π hz (globalToCompletedStalk X y t) = globalToCompletedStalk Y z (π.appTop t) := by
  subst hz
  change adicFiberMap π rfl (AdicCompletion.of _ _ (X.presheaf.germ ⊤ (π z) (by trivial) t)) =
    AdicCompletion.of _ _ (Y.presheaf.germ ⊤ z (by trivial) (π.appTop t))
  rw [adicFiberMap_of]
  congr 1
  exact Scheme.Hom.germ_stalkMap_apply π ⊤ z (by trivial) t

theorem formalQSeries_constHom_map {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {A B : Type}
    [CommRing A] [CommRing B] (e : A ≃+* B) (a : A) (ν : PosSupport M_hi) :
    e ((FormalQSeries.constHom a : FormalQSeries F M_hi A).coeff ν) =
      (FormalQSeries.constHom (e a) : FormalQSeries F M_hi B).coeff ν := by
  classical
  change e (if ν = PosSupport.zero M_hi then a else 0) =
    if ν = PosSupport.zero M_hi then e a else 0
  split_ifs <;> simp

/-- `hρ_ring_O`. -/
theorem stalkRingHom_globalO (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (c : (levelCoverTrue U 𝔫).E.O') :
    (stalkRingHom P i (globalToCompletedStalk (quotient (levelCoverTrue U 𝔫).σY') y
        (Q.toPow.toQuot.sBase.appTop
          ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv c)))).1.1 =
      FormalQSeries.constHom (algebraMap (levelCoverTrue U 𝔫).E.O'
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y) c) := by
  rw [stalkRingHom_apply]
  apply FormalQSeries.ext
  funext ν
  rw [stabFinalEquiv_coeff]
  change P.eA ((P.e i.1 (adicFiberMap _ (ptRep_proj P i) (globalToCompletedStalk _ y
    (Q.toPow.toQuot.sBase.appTop ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv c))))).1.1.coeff ν) = _
  rw [adicFiberMap_globalToCompletedStalk, ← ConcreteCategory.comp_apply,
    ← Scheme.Hom.comp_appTop, Q.hπ_over, P.he_O, formalQSeries_constHom_map, P.heA]

variable (hpos : HPosProp F p 𝔫) (r : Fin H.m)
  {V : (quotient (levelCoverTrue U 𝔫).σY').Opens} (hV : IsAffineOpen V) (hyV : y ∈ V)
  (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)

theorem u₀Scale_final_congr (c : CuspPUnramFin p 𝔫) {t t' : CuspFormalRing OC c P.A}
    (h : t ∈ stabSub P c) (h' : t' ∈ stabSub P c) (e : t = t') :
    u₀ScaleEquiv r c (stabFinalEquiv P c ⟨t, h⟩) = u₀ScaleEquiv r c (stabFinalEquiv P c ⟨t', h'⟩) := by
  subst e; rfl

theorem u₀Scale_final_mul (c : CuspPUnramFin p 𝔫) (t₁ t₂ : CuspFormalRing OC c P.A)
    (h₁ : t₁ ∈ stabSub P c) (h₂ : t₂ ∈ stabSub P c) (h₁₂ : t₁ * t₂ ∈ stabSub P c) :
    u₀ScaleEquiv r c (stabFinalEquiv P c ⟨t₁ * t₂, h₁₂⟩) =
      stabFinalEquiv P c ⟨t₁, h₁⟩ * u₀ScaleEquiv r c (stabFinalEquiv P c ⟨t₂, h₂⟩) := by
  change _ * stabFinalEquiv P c (⟨t₁, h₁⟩ * ⟨t₂, h₂⟩) = _ * (_ * _)
  rw [map_mul]
  ring

/-- `heℰ_act`. -/
theorem stalkIdentEquiv_smul
    (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
    (x : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y)) (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    (stalkIdentEquiv P hpos r hV hyV hy (a • x) i).1.1 =
      (stalkRingHom P i a).1.1 * (stalkIdentEquiv P hpos r hV hyV hy x i).1.1 := by
  rw [stalkIdentEquiv_apply, stalkIdentEquiv_apply, stalkRingHom_apply]
  have hval : ptTrivAdd% H D P r i.1 ((hodgeℰInvSubEquiv H r hV hyV (a • x)).1 (ptRep P i)) =
      P.e i.1 (adicFiberMap (projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ)
        (ptRep_proj P i) a) *
        ptTrivAdd% H D P r i.1 ((hodgeℰInvSubEquiv H r hV hyV x).1 (ptRep P i)) := by
    rw [hodgeℰInvSubEquiv_apply, hodgeℰInvSubEquiv_apply, LinearMap.map_smul, hodgeℳSplit_smul,
      ptTrivAdd_smul]
  rw [u₀Scale_final_congr P r i.1 _ (by rw [← hval]; exact stalkIdent_mem P hpos r hV hyV _ i)
    hval, u₀Scale_final_mul P r i.1 _ _ (adic_mem_stabSub P i.1 (ptRep_proj P i) a)
      (stalkIdent_mem P hpos r hV hyV x i)]
  rfl

end StalkIdentRing

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
