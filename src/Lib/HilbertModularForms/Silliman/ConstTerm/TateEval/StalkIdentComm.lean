module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspChartSplitO
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FactorHomGerm
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentRing
import Mathlib.Tactic.HaveI

/-!
# Compatibility of the Stalk Identification with `E.factorHom`

`stalkIdent_hcomm`: for `E := mkS7TateConstTermEvalData D hpos`, the constant term of
`stalkIdentEquiv … x i` equals `cuspFactorCompletedStalkEquiv` of the completed stalk of
`E.factorHom r i` at `y` (`hcomm_eval`), checked on germs via `P.hser` and
`cuspFactorCompletedStalkEquiv_homToCuspFactor_germ`, and extended by semilinearity.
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
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

theorem presheaf_map_eqToHom_self {X : Scheme.{0}} (M : X.Modules) {U : X.Opens} (h : U = U)
    (x : Γ(M, U)) : M.presheaf.map (eqToHom h).op x = x := by
  simp

private theorem adicStalk_addHom_eq_of_germ {X : Scheme.{0}} (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] {U : X.Opens} (hU : IsAffineOpen U)
    (x : ↥U) [IsNoetherianRing (X.presheaf.stalk x.1)]
    {N : Type*} [CommRing N]
    (ΦL ΦR : AdicCompletion (maximalIdeal (X.presheaf.stalk x.1)) (M.presheaf.stalk x.1) →+ N)
    (σ : AdicCompletion (maximalIdeal (X.presheaf.stalk x.1)) (X.presheaf.stalk x.1) →+* N)
    (hL : ∀ a (s : Γ(M, U)),
      ΦL (a • AdicCompletion.of _ _ (M.presheaf.germ U x.1 x.2 s)) =
        σ a * ΦL (AdicCompletion.of _ _ (M.presheaf.germ U x.1 x.2 s)))
    (hR : ∀ a (s : Γ(M, U)),
      ΦR (a • AdicCompletion.of _ _ (M.presheaf.germ U x.1 x.2 s)) =
        σ a * ΦR (AdicCompletion.of _ _ (M.presheaf.germ U x.1 x.2 s)))
    (hgen : ∀ (s : Γ(M, U)),
      ΦL (AdicCompletion.of _ _ (M.presheaf.germ U x.1 x.2 s)) =
        ΦR (AdicCompletion.of _ _ (M.presheaf.germ U x.1 x.2 s)))
    (z : AdicCompletion (maximalIdeal (X.presheaf.stalk x.1)) (M.presheaf.stalk x.1)) :
    ΦL z = ΦR z := by
  obtain ⟨t, rfl⟩ := (adicStalkEquivTensor M hU x).symm.surjective z
  induction t using TensorProduct.inductionOn with
  | tmul a s =>
    rw [adicStalkEquivTensor_symm_tmul, Scheme.Modules.germₗ_apply, hL a s, hR a s, hgen s]
  | add u v hu hv =>
    rw [map_add, map_add, map_add, hu, hv]

section StalkIdentComm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
  {D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H} {y : quotient (levelCoverTrue U 𝔫).σY'}
  (P : CuspPointCharts D y) (hpos : HPosProp F p 𝔫) (r : Fin H.m)

theorem pullHodgeSection_eq_incl (V : (quotient (levelCoverTrue U 𝔫).σY').Opens)
    (s : Γ(H.ℰ_O r, V)) :
    pullHodgeSection H r V s =
      ((H.ℰ_O_incl r).app V s :
        Γ((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj,
          H.U'.ι ⁻¹ᵁ (projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ ⁻¹ᵁ V))) := by
  unfold pullHodgeSection
  rw [show (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V = 𝟙 _ from
    Scheme.Modules.pushforwardComp_hom_app_app _ _ _]
  erw [ConcreteCategory.id_apply]
  exact presheaf_map_eqToHom_self _ _ _

variable {V : (quotient (levelCoverTrue U 𝔫).σY').Opens} (hV : IsAffineOpen V) (hyV : y ∈ V)
  (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)

theorem stalkIdentEquiv_constCoeff
    (x : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y)) (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    FormalQSeries.constCoeffHom (stalkIdentEquiv P hpos r hV hyV hy x i).1.1 =
      algebraMap (levelCoverTrue U 𝔫).E.O' _ (D.u₀ r i.1 : (levelCoverTrue U 𝔫).E.O') *
        P.eA (FormalRingQ0Lat.constCoeffHom P.A
          (ptTrivAdd% H D P r i.1 ((hodgeℰInvSubEquiv H r hV hyV x).1 (ptRep P i)))) := by
  rw [stalkIdentEquiv_apply]
  change FormalQSeries.constCoeffHom (FormalQSeries.constHom _ * _) = _
  rw [map_mul]
  congr 1
  classical
  change (if PosSupport.zero _ = PosSupport.zero _ then _ else 0) = _
  simp only [↓reduceIte]

/-- **`hcomm_eval`** for `E := mkS7TateConstTermEvalData D hpos`. -/
theorem stalkIdent_hcomm (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
    (hVi : cuspOrbitV U 𝔫 Q OC ⟦i.1⟧ = V)
    (x : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y)) :
    letI : IsProper Q.toPow.toQuot.sBase :=
      isProper_quotient_sBase (levelCoverTrue U 𝔫) Q.toPow.toQuot
    FormalQSeries.constCoeffHom (stalkIdentEquiv P hpos r hV hyV hy x i).1.1 =
      cuspFactorCompletedStalkEquiv Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec i.1)
        (OC.toMultiCuspTateModel.hsec_over i.1) i.2
        (AdicCompletion.map (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
          (((mkS7TateConstTermEvalData D hpos).factorHom r i.1).stalkₗ y) x) := by
  let _instP : IsProper Q.toPow.toQuot.sBase :=
    isProper_quotient_sBase (levelCoverTrue U 𝔫) Q.toPow.toQuot
  subst hVi
  have := isNoetherianRing_stalk_quotient Q.toPow.toQuot y
  let ΦL : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y) →+ cuspPointRing (levelCoverTrue U 𝔫).E.O'
        Q.toPow.toQuot.sBase y :=
    AddMonoidHom.mk' (fun z ↦ FormalQSeries.constCoeffHom (stalkIdentEquiv P hpos r hV hyV hy z i).1.1)
      (fun a b ↦ by simp only [map_add, Pi.add_apply, Subring.coe_add])
  let ΦR : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y) →+ cuspPointRing (levelCoverTrue U 𝔫).E.O'
        Q.toPow.toQuot.sBase y :=
    (cuspFactorCompletedStalkEquiv Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec i.1)
      (OC.toMultiCuspTateModel.hsec_over i.1) i.2).toAddMonoidHom.comp
        (AdicCompletion.map _ (((mkS7TateConstTermEvalData D hpos).factorHom r i.1).stalkₗ y)).toAddMonoidHom
  let σ : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y) →+*
        cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y :=
    secCompletedEval Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec i.1)
      (OC.toMultiCuspTateModel.hsec_over i.1) i.2
  have hΦL : ∀ z, ΦL z = FormalQSeries.constCoeffHom (stalkIdentEquiv P hpos r hV hyV hy z i).1.1 :=
    fun _ ↦ rfl
  have hΦR : ∀ z, ΦR z = cuspFactorCompletedStalkEquiv Q.toPow.toQuot.sBase
      (OC.toMultiCuspTateModel.sec i.1) (OC.toMultiCuspTateModel.hsec_over i.1) i.2
      (AdicCompletion.map _ (((mkS7TateConstTermEvalData D hpos).factorHom r i.1).stalkₗ y) z) :=
    fun _ ↦ rfl
  refine adicStalk_addHom_eq_of_germ (H.ℰ_O r) hV ⟨y, hyV⟩ ΦL ΦR σ
    (fun a s ↦ by
      rw [hΦL, hΦL, stalkIdentEquiv_smul, map_mul, stalkRingHom_constCoeff])
    (fun a s ↦ by
      have h1 : AdicCompletion.map (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
          (((mkS7TateConstTermEvalData D hpos).factorHom r i.1).stalkₗ y)
          (a • AdicCompletion.of _ _ ((H.ℰ_O r).presheaf.germ _ y hyV s)) =
          a • AdicCompletion.map (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
            (((mkS7TateConstTermEvalData D hpos).factorHom r i.1).stalkₗ y)
            (AdicCompletion.of _ _ ((H.ℰ_O r).presheaf.germ _ y hyV s)) :=
        LinearMap.map_smul _ a _
      exact (congrArg (cuspFactorCompletedStalkEquiv Q.toPow.toQuot.sBase
          (OC.toMultiCuspTateModel.sec i.1) (OC.toMultiCuspTateModel.hsec_over i.1) i.2) h1).trans
        (cuspFactorCompletedStalkEquiv_smul Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec i.1)
          (OC.toMultiCuspTateModel.hsec_over i.1) i.2 a _))
    (fun s ↦ ?_) x
  rw [hΦL, hΦR]
  refine (stalkIdentEquiv_constCoeff P hpos r hV hyV hy _ i).trans ?_
  rw [hodgeℰInvSubEquiv_apply, AdicCompletion.map_of,
    Scheme.Modules.Hom.stalkₗ_germ, hodgeℳStalkSplitEquiv_of_germ, AdicCompletion.map_of]
  erw [ptTrivAdd_germ P r i.1 _ (projFiber_mem_preimage hyV (ptRep P i))]
  rw [← pullHodgeSection_eq_incl, P.hser r i.1 (projFiber_mem_preimage hyV (ptRep P i)) s]
  have hf := cuspFactorCompletedStalkEquiv_homToCuspFactor_germ Q.toPow.toQuot.sBase
    (OC.toMultiCuspTateModel.sec i.1) (OC.toMultiCuspTateModel.hsec_over i.1)
    (isAffineOpen_cuspOrbitV U 𝔫 Q OC ⟦i.1⟧) (range_sec_subset_cuspOrbitV U 𝔫 Q OC i.1)
    (H.ℰ_O r) ((mkS7TateConstTermEvalData D hpos).ev r i.1) i.2 hyV s
  refine Eq.trans ?_ hf.symm
  rw [← map_mul]
  rfl

end StalkIdentComm

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
