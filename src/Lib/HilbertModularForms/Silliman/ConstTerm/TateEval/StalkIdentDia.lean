module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentRing
import Mathlib.Tactic.LinearCombination

/-!
# Diamond Action on the Stalk Identification

1. `stalkRhoFR`: the `NarrowRayClassGroup 𝔫`-action on `∀ i, FormalRingQ0Lat (small) (cuspPointRing)`
   transported through `stalkIdentEquiv` (so `heℰ_eq` holds by construction).
2. `chartAut_constHom`: section-compatible automorphisms fix constant series (via `P.he_O`,
   `P.hA_frac`).
3. `eq_constHom_of_u₀Scale_final`: elements of `stabSub` mapping to constants are constant.
4. `stalkRhoFR_const`: `hconst_eq_rayClassMk`.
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
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

/-- Conjugation of a group representation on `Module.End R M` along an additive equiv `M ≃+ N`. -/
def conjAddMonoidEnd {G R M N : Type*} [Group G] [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N]
    (ρ : G →* Module.End R M) (e : M ≃+ N) : G →* AddMonoid.End N where
  toFun g := e.toAddMonoidHom.comp ((ρ g).toAddMonoidHom.comp e.symm.toAddMonoidHom)
  map_one' := AddMonoidHom.ext fun x ↦ by
    change e (ρ 1 (e.symm x)) = x
    rw [map_one, Module.End.one_eq_id, LinearMap.id_apply, AddEquiv.apply_symm_apply]
  map_mul' g h := AddMonoidHom.ext fun x ↦ by
    change e (ρ (g * h) (e.symm x)) = e (ρ g (e.symm (e (ρ h (e.symm x)))))
    rw [AddEquiv.symm_apply_apply, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]

theorem conjAddMonoidEnd_eq {G R M N : Type*} [Group G] [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N]
    (ρ : G →* Module.End R M) (e : M ≃+ N) (g : G) (x : M) :
    e (ρ g x) = conjAddMonoidEnd ρ e g (e x) := by
  change e (ρ g x) = e (ρ g (e.symm (e x)))
  rw [AddEquiv.symm_apply_apply]

theorem stalkAutAdic_globalToCompletedStalk {Y : Scheme.{0}} (f : Y ⟶ Y) [IsIso f] {z w : Y}
    (h : f w = z) (t : Γ(Y, ⊤)) :
    stalkAutAdic f h (globalToCompletedStalk Y z t) = globalToCompletedStalk Y w (f.appTop t) := by
  subst h
  exact stalkAutAdic_germ f rfl (W := ⊤) (by trivial) t

section StalkIdentDia

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
  {D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H} {y : quotient (levelCoverTrue U 𝔫).σY'}
  (P : CuspPointCharts D y)

theorem chartE_globalO (c : CuspPUnramFin p 𝔫) (o : (levelCoverTrue U 𝔫).E.O') :
    P.e c (globalToCompletedStalk (levelCoverTrue U 𝔫).Y' (P.z c)
      ((levelCoverTrue U 𝔫).sY'.appTop
        ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv o))) =
      FormalRingQ0Lat.constHom P.A (algebraMap (levelCoverTrue U 𝔫).E.O' P.A o) :=
  Subtype.ext (Subtype.ext (P.he_O c o))

/-- Section-compatible automorphisms fix constant series. -/
theorem chartAut_constHom {c₁ c₂ : CuspPUnramFin p 𝔫} (g : (levelCoverTrue U 𝔫).G)
    (hsec : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c₂).section_) (a : P.A) :
    formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (chartPt_act_eq OC P.hz hsec) (P.e c₁) (P.e c₂) (FormalRingQ0Lat.constHom P.A a) =
      FormalRingQ0Lat.constHom P.A a := by
  let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
    (chartPt_act_eq OC P.hz hsec) (P.e c₁) (P.e c₂)
  have hO : ∀ o : (levelCoverTrue U 𝔫).E.O',
      σ_T (FormalRingQ0Lat.constHom P.A (algebraMap _ P.A o)) =
        FormalRingQ0Lat.constHom P.A (algebraMap _ P.A o) := fun o ↦ by
    rw [← chartE_globalO P c₂, ← chartE_globalO P c₁]
    change P.e c₁ (stalkAutAdic _ (chartPt_act_eq OC P.hz hsec)
      ((P.e c₂).symm (P.e c₂ _))) = _
    rw [RingEquiv.symm_apply_apply, stalkAutAdic_globalToCompletedStalk,
      ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, (levelCoverTrue U 𝔫).hσY'_over]
  have : IsDomain (CuspFormalRing OC c₁ P.A) := isDomain_formalRingQ0Lat
  obtain ⟨o₁, o₂, ho₂, ha⟩ := P.hA_frac a
  have hcc : ∀ b : P.A, FormalRingQ0Lat.constCoeffHom (L := (OC.chart c₁).L)
      (M_hi := (OC.chart c₁).M_hi) (hL_hi := (OC.chart c₁).hL) (U := (OC.chart c₁).U)
      (hU := (OC.chart c₁).hU) (hUL := (OC.chart c₁).hUL) P.A
      (FormalRingQ0Lat.constHom P.A b) = b := fun b ↦ by
    classical
    change (if PosSupport.zero _ = PosSupport.zero _ then b else 0) = b
    simp only [↓reduceIte]
  have hne : FormalRingQ0Lat.constHom (L := (OC.chart c₁).L) (M_hi := (OC.chart c₁).M_hi)
      (hL_hi := (OC.chart c₁).hL) (U := (OC.chart c₁).U) (hU := (OC.chart c₁).hU)
      (hUL := (OC.chart c₁).hUL) P.A (algebraMap _ P.A o₂) ≠ 0 := fun h0 ↦ ho₂ (by
    have := congrArg (FormalRingQ0Lat.constCoeffHom P.A) h0
    rwa [map_zero, hcc] at this)
  apply mul_right_cancel₀ hne
  have h1 := congrArg σ_T (congrArg (FormalRingQ0Lat.constHom P.A) ha)
  rw [map_mul, map_mul, hO, hO] at h1
  rw [← map_mul, ha]
  exact h1

variable (hpos : HPosProp F p 𝔫) (r : Fin H.m)
  {V : (quotient (levelCoverTrue U 𝔫).σY').Opens} (hV : IsAffineOpen V) (hyV : y ∈ V)
  (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)

/-- `NarrowRayClassGroup 𝔫`-action transported through `stalkIdentEquiv`. -/
def stalkRhoFR : NarrowRayClassGroup 𝔫 →* AddMonoid.End
    (∀ i : CuspFiberIndex OC.toMultiCuspTateModel.sec y,
      FormalRingQ0Lat (D.Lat i.1) (OC.chart i.1).M_hi ((D.hLat_le i.1).trans (OC.chart i.1).hL)
        (D.U_grp i.1) (D.hU_grp i.1) (D.hUL_small i.1)
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y)) :=
  conjAddMonoidEnd
    (adicCompletionAction (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      (stalkAction y (H.ρℰ_O r)))
    (stalkIdentEquiv P hpos r hV hyV hy)

/-- `heℰ_eq`. -/
theorem stalkRhoFR_eq (g : NarrowRayClassGroup 𝔫)
    (x : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y)) :
    stalkIdentEquiv P hpos r hV hyV hy
        (adicCompletionAction _ (stalkAction y (H.ρℰ_O r)) g x) =
      stalkRhoFR P hpos r hV hyV hy g (stalkIdentEquiv P hpos r hV hyV hy x) :=
  conjAddMonoidEnd_eq
    (adicCompletionAction (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      (stalkAction y (H.ρℰ_O r)))
    (stalkIdentEquiv P hpos r hV hyV hy) g x

theorem formalQSeries_constHom_mul {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {A : Type} [CommRing A]
    (a b : A) : (FormalQSeries.constHom (a * b) : FormalQSeries F M_hi A) =
      FormalQSeries.constHom a * FormalQSeries.constHom b :=
  map_mul _ a b

/-- Constant series under `u₀ScaleEquiv ∘ stabFinalEquiv`. -/
theorem u₀Scale_final_constHom (c : CuspPUnramFin p 𝔫) (b : P.A)
    (hb : FormalRingQ0Lat.constHom P.A b ∈ stabSub P c) :
    (u₀ScaleEquiv r c (stabFinalEquiv P c ⟨FormalRingQ0Lat.constHom P.A b, hb⟩)).1.1 =
      FormalQSeries.constHom (algebraMap (levelCoverTrue U 𝔫).E.O' _
        (D.u₀ r c : (levelCoverTrue U 𝔫).E.O') * P.eA b) := by
  rw [formalQSeries_constHom_mul]
  change FormalQSeries.constHom _ * (stabFinalEquiv P c _).1.1 = _
  congr 1
  apply FormalQSeries.ext
  funext ν
  rw [stabFinalEquiv_coeff]
  exact formalQSeries_constHom_map P.eA b ν

/-- If `u₀ScaleEquiv ∘ stabFinalEquiv` sends `t` to a constant, then `t` is constant. -/
theorem eq_constHom_of_u₀Scale_final (c : CuspPUnramFin p 𝔫) (t : CuspFormalRing OC c P.A)
    (ht : t ∈ stabSub P c) (b : cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y)
    (h : u₀ScaleEquiv r c (stabFinalEquiv P c ⟨t, ht⟩) =
      formalRingQ0LatConstSplit (L := D.Lat c) (M_hi := (OC.chart c).M_hi)
        (hL := (D.hLat_le c).trans (OC.chart c).hL) (U := D.U_grp c) (hU := D.hU_grp c)
        (hUL := D.hUL_small c) _ b) :
    t = FormalRingQ0Lat.constHom P.A (P.eA.symm (algebraMap (levelCoverTrue U 𝔫).E.O' _
      (((D.u₀ r c)⁻¹ : (levelCoverTrue U 𝔫).E.O'ˣ) : (levelCoverTrue U 𝔫).E.O') * b)) := by
  have h' := congrArg (u₀ScaleEquiv r c).symm h
  rw [AddEquiv.symm_apply_apply] at h'
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  apply P.eA.injective
  rw [← stabFinalEquiv_coeff P c ⟨t, ht⟩ ν, h']
  change _ = P.eA ((FormalQSeries.constHom (P.eA.symm _)).coeff ν)
  rw [formalQSeries_constHom_map P.eA, RingEquiv.apply_symm_apply, formalQSeries_constHom_mul]
  rfl

include hV hyV in
theorem incl_act_eDia (g : (levelCoverTrue U 𝔫).G)
    (X : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y)) :
    AdicCompletion.map _ ((H.ℰ_O_incl r).stalkₗ y) (adicCompletionAction _
        (stalkAction y (H.ρℰ_O r)) ((levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g)) X) =
      hodgeℳAct H r y g (AdicCompletion.map _ ((H.ℰ_O_incl r).stalkₗ y) X) := by
  have h1 := (hodgeℰStalkInvariantsEquiv H r hV hyV).2.2 g X
  rw [(hodgeℰStalkInvariantsEquiv H r hV hyV).2.1,
    (hodgeℰStalkInvariantsEquiv H r hV hyV).2.1] at h1
  exact h1

include hpos in
theorem ptTrivAdd_fiberActMap_dia (𝔞 : GlobalNumberFields.idealsPrimeTo (narrowRayModulus 𝔫))
    (i i' : CuspFiberIndex OC.toMultiCuspTateModel.sec y) (hi' : i'.1 = cuspDiaAct p 𝔞 i.1)
    (g : (levelCoverTrue U 𝔫).G)
    (hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) =
      GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞)
    (hsec_g : (OC.chart i.1).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart i'.1).section_)
    (m : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (P.z i'.1)))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk (P.z i'.1))) :
    ptTrivAdd% H D P r i.1 (fiberActMap H (2 * r.1 + 1) hV g
        ⟨P.z i'.1, projFiber_mem_preimage hyV (ptRep P i')⟩
        ⟨P.z i.1, projFiber_mem_preimage hyV (ptRep P i)⟩ (chartPt_act_eq OC P.hz hsec_g) m) =
      FormalRingQ0Lat.constHom P.A (algebraMap (levelCoverTrue U 𝔫).E.O' P.A
          (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 i.1)) *
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
          (chartPt_act_eq OC P.hz hsec_g) (P.e i.1) (P.e i'.1) (ptTrivAdd% H D P r i'.1 m) := by
  obtain ⟨c', hc'⟩ := i'
  dsimp only at hi' hsec_g m ⊢
  subst hi'
  exact cuspTriv_fiberActMap_pt H D.hg (2 * r.1 + 1) g (D.hU_fin i.1)
    (D.hU_fin (cuspDiaAct p 𝔞 i.1)) (D.hL_ne i.1) (D.hL_ne (cuspDiaAct p 𝔞 i.1)) P.A (P.hIC i.1)
    (P.hIC (cuspDiaAct p 𝔞 i.1)) hV (z := P.z (cuspDiaAct p 𝔞 i.1)) (w := P.z i.1)
    (projFiber_mem_preimage hyV (ptRep P ⟨cuspDiaAct p 𝔞 i.1, hc'⟩))
    (projFiber_mem_preimage hyV (ptRep P i))
    (chartPt_act_eq OC P.hz hsec_g) (P.hzU i.1)
    (P.hzU (cuspDiaAct p 𝔞 i.1)) (P.e i.1) (P.e (cuspDiaAct p 𝔞 i.1)) (P.ι i.1)
    (P.ι (cuspDiaAct p 𝔞 i.1)) (P.hι i.1) (P.hι (cuspDiaAct p 𝔞 i.1)) (P.triv i.1)
    (P.triv (cuspDiaAct p 𝔞 i.1)) (P.hconst_aut i.1 (cuspDiaAct p 𝔞 i.1) g hsec_g)
    (algebraMap (levelCoverTrue U 𝔫).E.O' P.A (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 i.1))
    (P.hcoc_dia hpos r 𝔞 i.1 g hg_dia hsec_g) m

/-- `hconst_eq_rayClassMk`. -/
theorem stalkRhoFR_const (𝔞 : GlobalNumberFields.idealsPrimeTo (narrowRayModulus 𝔫))
    (x : CuspFiberIndex OC.toMultiCuspTateModel.sec y →
      cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y)
    (i i' : CuspFiberIndex OC.toMultiCuspTateModel.sec y) (hi' : i'.1 = cuspDiaAct p 𝔞 i.1) :
    (stalkRhoFR P hpos r hV hyV hy (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞)
        (fun j ↦ formalRingQ0LatConstSplit (L := D.Lat j.1) (M_hi := (OC.chart j.1).M_hi)
          (hL := (D.hLat_le j.1).trans (OC.chart j.1).hL) (U := D.U_grp j.1)
          (hU := D.hU_grp j.1) (hUL := D.hUL_small j.1) _ (x j)) i).1.1 =
      FormalQSeries.constHom (algebraMap (levelCoverTrue U 𝔫).E.O' _
        (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 i.1) * x i') := by
  obtain ⟨g, hg_dia, hsec_g⟩ := chart_cuspDiaAct_act OC 𝔞 i.1
  rw [← hi'] at hsec_g
  set Fc := fun j : CuspFiberIndex OC.toMultiCuspTateModel.sec y ↦
    formalRingQ0LatConstSplit (L := D.Lat j.1) (M_hi := (OC.chart j.1).M_hi)
      (hL := (D.hLat_le j.1).trans (OC.chart j.1).hL) (U := D.U_grp j.1)
      (hU := D.hU_grp j.1) (hUL := D.hUL_small j.1) _ (x j)
  obtain ⟨X, hX_all⟩ := (stalkIdentEquiv P hpos r hV hyV hy).surjective Fc
  have hX : stalkIdentEquiv P hpos r hV hyV hy X i' = Fc i' := congrFun hX_all i'
  have hstep_fn : stalkRhoFR P hpos r hV hyV hy
        (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞) Fc =
      stalkIdentEquiv P hpos r hV hyV hy (adicCompletionAction _ (stalkAction y (H.ρℰ_O r))
        (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞) X) := by
    rw [← hX_all, ← stalkRhoFR_eq]
  have hstep : (stalkRhoFR P hpos r hV hyV hy (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞)
        Fc i).1.1 =
      (stalkIdentEquiv P hpos r hV hyV hy (adicCompletionAction _ (stalkAction y (H.ρℰ_O r))
        (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞) X) i).1.1 :=
    congrArg (fun t ↦ t.1.1) (congrFun hstep_fn i)
  refine hstep.trans ?_
  rw [← hg_dia, stalkIdentEquiv_apply]
  have hval : ptTrivAdd% H D P r i.1 ((hodgeℰInvSubEquiv H r hV hyV (adicCompletionAction _
      (stalkAction y (H.ρℰ_O r)) ((levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g)) X)).1
        (ptRep P i)) =
      FormalRingQ0Lat.constHom P.A (algebraMap (levelCoverTrue U 𝔫).E.O' P.A
          (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 i.1)) *
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
          (chartPt_act_eq OC P.hz hsec_g) (P.e i.1) (P.e i'.1)
          (ptTrivAdd% H D P r i'.1 ((hodgeℰInvSubEquiv H r hV hyV X).1 (ptRep P i'))) := by
    rw [hodgeℰInvSubEquiv_apply, hodgeℰInvSubEquiv_apply, incl_act_eDia r hV hyV]
    have hsplit := hodgeℳSplit_act H r hV hyV g
      (AdicCompletion.map _ ((H.ℰ_O_incl r).stalkₗ y) X) (ptRep P i') (ptRep P i)
      (chartPt_act_eq OC P.hz hsec_g)
    erw [hsplit]
    exact ptTrivAdd_fiberActMap_dia P hpos r hV hyV 𝔞 i i' hi' g hg_dia hsec_g _
  have ht' := eq_constHom_of_u₀Scale_final P r i'.1 _ (stalkIdent_mem P hpos r hV hyV X i')
    (x i') (by rw [← stalkIdentEquiv_apply]; exact hX)
  rw [ht', chartAut_constHom P g hsec_g, ← map_mul] at hval
  rw [u₀Scale_final_congr P r i.1 _ (by rw [← hval]; exact stalkIdent_mem P hpos r hV hyV _ i)
    hval, u₀Scale_final_constHom]
  congr 1
  have hu₀ := D.hu₀_dia r 𝔞 i.1
  rw [← hi'] at hu₀
  rw [map_mul, P.heA, RingEquiv.apply_symm_apply, hu₀]
  have hu : algebraMap (levelCoverTrue U 𝔫).E.O'
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y)
        (D.u₀ r i.1 : (levelCoverTrue U 𝔫).E.O') *
      algebraMap _ _ (((D.u₀ r i.1)⁻¹ : (levelCoverTrue U 𝔫).E.O'ˣ) : (levelCoverTrue U 𝔫).E.O') = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  linear_combination (algebraMap (levelCoverTrue U 𝔫).E.O' _
    (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 i.1) * x i') * hu

end StalkIdentDia

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
