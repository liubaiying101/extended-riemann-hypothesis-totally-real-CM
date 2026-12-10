module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberInduced
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PointReps
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StabRing
import Mathlib.Tactic.HaveI

/-!
# Completed-Stalk Identification `eℰ` at a Boundary Point

For `P : CuspPointCharts D y`, `hpos`, `r` and an affine `V ∋ y`:
1. `mem_stabInv_iff_ptTriv`: stabilizer invariants at `ptRep P i` correspond under `ptTrivAdd`
   to `stabSub P i.1` (proved via a free-variable lemma over `t : M z ≃+ T`).
2. `stalkIdentEquiv : Ô(H.ℰ_O r)_y ≃+ ∀ i, FormalRingQ0Lat (D.Lat i) … (cuspPointRing)`, the
   composite of `hodgeℰInvSubEquiv`, `inducedInvariantsEquiv`, `ptTrivAdd`, `stabFinalEquiv` and
   the `G_dia`-invariant unit rescaling by `D.u₀ r i`.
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

section AbstractStab

private theorem eq_map_one_const {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    (f : R →+* S) (g : A →+* R) {x : S} (hx : x = 1) : x = f (g 1) := by
  rw [hx, RingHom.map_one, RingHom.map_one]

private theorem eq_of_eq_const_one_mul {A R : Type*} [CommRing A] [CommRing R]
    (g : A →+* R) {x y : R} (h : x = g 1 * y) : x = y := by
  rw [RingHom.map_one, one_mul] at h; exact h

variable {H : Type*} [Group H] {Z : Type*} [MulAction H Z] {M : Z → Type*}
  [∀ z, AddCommGroup (M z)]

/-- Abstract additive equivalence `A ≃+ S` induced by a free `t : M ≃+ T`. -/
def addSubgroupSubringEquiv {M T : Type*} [AddCommGroup M] [CommRing T]
    (t : M ≃+ T) (A : AddSubgroup M) (S : Subring T)
    (hmem : ∀ m : M, m ∈ A ↔ t m ∈ S) :
    A ≃+ S where
  toFun m := ⟨t m.1, (hmem m.1).1 m.2⟩
  invFun s := ⟨t.symm s.1,
    (hmem (t.symm s.1)).2 (by rw [AddEquiv.apply_symm_apply]; exact s.2)⟩
  left_inv m := Subtype.ext (t.symm_apply_apply m.1)
  right_inv s := Subtype.ext (t.apply_symm_apply s.1)
  map_add' a b := Subtype.ext (t.map_add a.1 b.1)

theorem addSubgroupSubringEquiv_apply {M T : Type*} [AddCommGroup M] [CommRing T]
    (t : M ≃+ T) (A : AddSubgroup M) (S : Subring T)
    (hmem : ∀ m : M, m ∈ A ↔ t m ∈ S) (m : A) :
    (addSubgroupSubringEquiv t A S hmem m).1 = t m.1 :=
  rfl

theorem invSub_eval_mem_stabInv {ρ : H → (∀ z, M z) →+ (∀ z, M z)}
    (hloc : ∀ (h : H) (f f' : ∀ z, M z) (z w : Z), h • z = w → f z = f' z → ρ h f w = ρ h f' w)
    (f : invSub ρ) (z : Z) : f.1 z ∈ stabInv ρ z := fun h hh ↦ by
  classical
  rw [hloc h _ f.1 z z hh (Pi.single_eq_same z (f.1 z))]
  exact congrFun (f.2 h) z

theorem trans_piCongrRight_apply {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {ι : Type*} {A B C D : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]
    (e₁ : G₁ ≃+ G₂) (e₂ : G₂ ≃+ ∀ i, A i)
    (e₃ : ∀ i, A i ≃+ B i) (e₄ : ∀ i, B i ≃+ C i) (e₅ : ∀ i, C i ≃+ D i)
    (x : G₁) (i : ι) :
    (e₁.trans (e₂.trans (AddEquiv.piCongrRight fun j ↦ (e₃ j).trans ((e₄ j).trans (e₅ j))))) x i =
      e₅ i (e₄ i (e₃ i (e₂ (e₁ x) i))) :=
  rfl

/-- Additive equivalence given by left multiplication by a unit in a commutative ring. -/
def unitScaleEquiv {R : Type*} [CommRing R] (u : Rˣ) : R ≃+ R where
  toFun x := (u : R) * x
  invFun x := ((u⁻¹ : Rˣ) : R) * x
  left_inv x := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' a b := mul_add (u : R) a b

end AbstractStab

section StalkIdentEquiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
  {D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H} {y : quotient (levelCoverTrue U 𝔫).σY'}
  (P : CuspPointCharts D y) (hpos : HPosProp F p 𝔫) (r : Fin H.m)
  {V : (quotient (levelCoverTrue U 𝔫).σY').Opens} (hV : IsAffineOpen V) (hyV : y ∈ V)

include hpos in
/-- `ptTrivAdd` intertwines stabilizer `fiberActMap`s with `formalCuspRingEquivOfAut`. -/
theorem ptTrivAdd_fiberActMap_stab (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (h : (levelCoverTrue U 𝔫).H₁)
    (hfix : (OC.chart i.1).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
      (OC.chart i.1).section_)
    (m : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (P.z i.1)))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk (P.z i.1))) :
    ptTrivAdd% H D P r i.1 (fiberActMap H (2 * r.1 + 1) hV h.1
        ⟨P.z i.1, projFiber_mem_preimage hyV (ptRep P i)⟩
        ⟨P.z i.1, projFiber_mem_preimage hyV (ptRep P i)⟩ (chartPt_act_eq OC P.hz hfix) m) =
      formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
        (chartPt_act_eq OC P.hz hfix) (P.e i.1) (P.e i.1) (ptTrivAdd% H D P r i.1 m) :=
  eq_of_eq_const_one_mul (FormalRingQ0Lat.constHom P.A)
    (cuspTriv_fiberActMap_pt H D.hg (2 * r.1 + 1) h.1 (D.hU_fin i.1) (D.hU_fin i.1)
      (D.hL_ne i.1) (D.hL_ne i.1) P.A (P.hIC i.1) (P.hIC i.1) hV (z := P.z i.1) (w := P.z i.1)
      (projFiber_mem_preimage hyV (ptRep P i)) (projFiber_mem_preimage hyV (ptRep P i))
      (chartPt_act_eq OC P.hz hfix)
      (P.hzU i.1) (P.hzU i.1) (P.e i.1) (P.e i.1) (P.ι i.1) (P.ι i.1) (P.hι i.1) (P.hι i.1)
      (P.triv i.1) (P.triv i.1) (P.hconst_aut i.1 i.1 h.1 hfix) 1
      (eq_map_one_const (puncturedCuspGlobalRingHom _ (FormalRingQ0Lat.augIdeal P.A))
        (FormalRingQ0Lat.constHom P.A) (P.hcoc_stab hpos r i.1 h hfix)) m)

theorem fiberRho_single_ptRep (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (h : (levelCoverTrue U 𝔫).H₁)
    (hpt : ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom (P.z i.1) = P.z i.1)
    (m : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (P.z i.1)))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk (P.z i.1))) :
    fiberRho H r hV hyV h (@Pi.single _ _ _ (Classical.decEq _) (ptRep P i) m) (ptRep P i) =
      fiberActMap H (2 * r.1 + 1) hV h.1 ⟨P.z i.1, projFiber_mem_preimage hyV (ptRep P i)⟩
        ⟨P.z i.1, projFiber_mem_preimage hyV (ptRep P i)⟩ hpt m := by
  have h1 := fiberRho_eq_fiberActMap H r hV hyV h
    (@Pi.single _ _ _ (Classical.decEq _) (ptRep P i) m) (ptRep P i) (ptRep P i) hpt
  let _instD := Classical.decEq (ProjFiber (levelCoverTrue U 𝔫) Q.toPow.toQuot y)
  rw [Pi.single_eq_same] at h1
  exact h1

theorem ptRep_smul_iff_section_fix (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (h : (levelCoverTrue U 𝔫).H₁) :
    letI := fiberH₁Action (Q := Q.toPow.toQuot) y
    h • ptRep P i = ptRep P i ↔
      (OC.chart i.1).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
        (OC.chart i.1).section_ := by
  let _inst := fiberH₁Action (Q := Q.toPow.toQuot) y
  refine ⟨fun hh ↦ section_fix_of_point_fix P i.1 h.1⁻¹
      (fiber_smul_inv_eq h (z := ptRep P i) (w := ptRep P i) hh),
    fun hfix ↦ Subtype.ext ?_⟩
  have hpt := chartPt_act_eq OC P.hz hfix
  change ((levelCoverTrue U 𝔫).σY' h.1).asIso.hom (P.z i.1) = P.z i.1
  conv_lhs => rw [← hpt]
  rw [← Scheme.Hom.comp_apply, aut_mul_asIso_hom, mul_inv_cancel, map_one]; rfl

include hpos in
theorem mem_stabInv_iff_ptTriv (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (m : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (P.z i.1)))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk (P.z i.1))) :
    letI := fiberH₁Action (Q := Q.toPow.toQuot) y
    m ∈ stabInv (fiberRho H r hV hyV) (ptRep P i) ↔ ptTrivAdd% H D P r i.1 m ∈ stabSub P i.1 := by
  let _inst := fiberH₁Action (Q := Q.toPow.toQuot) y
  have hinter : ∀ (h : (levelCoverTrue U 𝔫).H₁)
      (hfix : (OC.chart i.1).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
        (OC.chart i.1).section_)
      (m' : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (P.z i.1)))
        ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk (P.z i.1))),
      ptTrivAdd% H D P r i.1 (fiberRho H r hV hyV h
          (@Pi.single _ _ _ (Classical.decEq _) (ptRep P i) m') (ptRep P i)) =
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (chartPt_act_eq OC P.hz hfix) (P.e i.1) (P.e i.1) (ptTrivAdd% H D P r i.1 m') :=
    fun h hfix m' ↦ by
      rw [fiberRho_single_ptRep P r hV hyV i h (chartPt_act_eq OC P.hz hfix)]
      exact ptTrivAdd_fiberActMap_stab P hpos r hV hyV i h hfix m'
  refine ⟨fun hm h hfix ↦ ?_, fun ht h hh ↦ ?_⟩
  · rw [← hinter h hfix m, hm h ((ptRep_smul_iff_section_fix P i h).2 hfix)]
  · have hfix := (ptRep_smul_iff_section_fix P i h).1 hh
    apply (ptTrivAdd% H D P r i.1).injective
    rw [hinter h hfix m]
    exact ht h hfix

include hpos in
/-- Stabilizer invariants at `ptRep P i` `≃+` `stabSub P i.1`. -/
def stabInvEquiv (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    letI := fiberH₁Action (Q := Q.toPow.toQuot) y
    stabInv (fiberRho H r hV hyV) (ptRep P i) ≃+ stabSub P i.1 :=
  letI := fiberH₁Action (Q := Q.toPow.toQuot) y
  addSubgroupSubringEquiv (ptTrivAdd% H D P r i.1) (stabInv (fiberRho H r hV hyV) (ptRep P i))
    (stabSub P i.1) (mem_stabInv_iff_ptTriv P hpos r hV hyV i)

include hpos in
theorem stabInvEquiv_apply (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (m : letI := fiberH₁Action (Q := Q.toPow.toQuot) y;
      stabInv (fiberRho H r hV hyV) (ptRep P i)) :
    (stabInvEquiv P hpos r hV hyV i m).1 = ptTrivAdd% H D P r i.1 m.1 :=
  rfl

/-- `G_dia`-invariant unit rescaling `x ↦ constHom (u₀ r c) * x`. -/
def u₀ScaleEquiv (c : CuspPUnramFin p 𝔫) :
    FormalRingQ0Lat (D.Lat c) (OC.chart c).M_hi ((D.hLat_le c).trans (OC.chart c).hL) (D.U_grp c)
        (D.hU_grp c) (D.hUL_small c) (cuspPointRing (levelCoverTrue U 𝔫).E.O'
          Q.toPow.toQuot.sBase y) ≃+
      FormalRingQ0Lat (D.Lat c) (OC.chart c).M_hi ((D.hLat_le c).trans (OC.chart c).hL)
        (D.U_grp c) (D.hU_grp c) (D.hUL_small c) (cuspPointRing (levelCoverTrue U 𝔫).E.O'
          Q.toPow.toQuot.sBase y) :=
  unitScaleEquiv (Units.map ((FormalRingQ0Lat.constHom (L := D.Lat c) (M_hi := (OC.chart c).M_hi)
    (hL_hi := (D.hLat_le c).trans (OC.chart c).hL) (U := D.U_grp c) (hU := D.hU_grp c)
    (hUL := D.hUL_small c) (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y)).comp
    (algebraMap (levelCoverTrue U 𝔫).E.O' (cuspPointRing (levelCoverTrue U 𝔫).E.O'
      Q.toPow.toQuot.sBase y))).toMonoidHom (D.u₀ r c))

variable (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)

include hpos in
theorem stalkIdent_mem
    (x : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y)) (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    ptTrivAdd% H D P r i.1 ((hodgeℰInvSubEquiv H r hV hyV x).1 (ptRep P i)) ∈ stabSub P i.1 := by
  let _inst := fiberH₁Action (Q := Q.toPow.toQuot) y
  exact (mem_stabInv_iff_ptTriv P hpos r hV hyV i _).1
    (invSub_eval_mem_stabInv (fun h f f' z w hzw hf ↦ fiberRho_loc H r hV hyV h f f' z w hzw hf)
      (hodgeℰInvSubEquiv H r hV hyV x) (ptRep P i))

/-- Induced invariants equivalence at orbit representatives `ptRep P`. -/
def stalkInducedEquiv :
    letI := fiberH₁Action (Q := Q.toPow.toQuot) y
    invSub (fiberRho H r hV hyV) ≃+
      ∀ i : CuspFiberIndex OC.toMultiCuspTateModel.sec y,
        stabInv (fiberRho H r hV hyV) (ptRep P i) := by
  letI := fiberH₁Action (Q := Q.toPow.toQuot) y
  refine inducedInvariantsEquiv (fiberRho H r hV hyV) ?_ ?_ ?_ (ptRep P) ?_ ?_
  · exact fiberRho_one H r hV hyV
  · intro g h f; rw [fiberRho_mul H r hV hyV g h f]
  · exact fun h f f' z w hzw hf ↦ fiberRho_loc H r hV hyV h f f' z w hzw hf
  · exact ptRep_orb P hy
  · exact ptRep_uniq P hy

theorem stalkInducedEquiv_apply (f : invSub (fiberRho H r hV hyV))
    (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    (stalkInducedEquiv P r hV hyV hy f i).1 = f.1 (ptRep P i) :=
  rfl

/-- **Completed-stalk identification** `Ô(H.ℰ_O r)_y ≃+ ∀ i, FormalRingQ0Lat (small) (cuspPointRing)`. -/
def stalkIdentEquiv :
    AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
        ((H.ℰ_O r).presheaf.stalk y) ≃+
      ∀ i : CuspFiberIndex OC.toMultiCuspTateModel.sec y,
        FormalRingQ0Lat (D.Lat i.1) (OC.chart i.1).M_hi ((D.hLat_le i.1).trans (OC.chart i.1).hL)
          (D.U_grp i.1) (D.hU_grp i.1) (D.hUL_small i.1)
          (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y) :=
  letI := fiberH₁Action (Q := Q.toPow.toQuot) y
  (hodgeℰInvSubEquiv H r hV hyV).trans
    ((stalkInducedEquiv P r hV hyV hy).trans
      (AddEquiv.piCongrRight fun i ↦ (stabInvEquiv P hpos r hV hyV i).trans
        ((stabFinalEquiv P i.1).toAddEquiv.trans (u₀ScaleEquiv r i.1))))

theorem stalkIdentEquiv_apply
    (x : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y)) (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    stalkIdentEquiv P hpos r hV hyV hy x i =
      u₀ScaleEquiv r i.1 (stabFinalEquiv P i.1
        ⟨ptTrivAdd% H D P r i.1 ((hodgeℰInvSubEquiv H r hV hyV x).1 (ptRep P i)),
          stalkIdent_mem P hpos r hV hyV x i⟩) := by
  let _inst := fiberH₁Action (Q := Q.toPow.toQuot) y
  refine (trans_piCongrRight_apply (hodgeℰInvSubEquiv H r hV hyV)
    (stalkInducedEquiv P r hV hyV hy)
    (fun j ↦ stabInvEquiv P hpos r hV hyV j) (fun j ↦ (stabFinalEquiv P j.1).toAddEquiv)
    (fun j ↦ u₀ScaleEquiv r j.1) x i).trans ?_
  refine congrArg (u₀ScaleEquiv r i.1) (congrArg (stabFinalEquiv P i.1) (Subtype.ext ?_))
  exact (stabInvEquiv_apply P hpos r hV hyV i _).trans
    (congrArg (ptTrivAdd% H D P r i.1) (stalkInducedEquiv_apply P r hV hyV hy _ i))

end StalkIdentEquiv

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
