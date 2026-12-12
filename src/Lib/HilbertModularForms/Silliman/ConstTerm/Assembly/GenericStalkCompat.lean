module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.SubopenLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspPointStalk
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CompleteLocalDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval

/-!
# Generic-Stalk Constant-Coefficient Compatibility

Connects `CompletedStalkHFracBundle D` (`he_gen_lift`, `he_gen_O`, `he_gen_const`) directly to the
`he_gen_O` and `he_gen_const` fields of `TrueCoverFormalHodgeTrivInput`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

section GenericStalkCompat

private lemma specMap_comp_fromSpec_germ' {O : Type} [CommRing O] {Y : Scheme.{0}}
    {U : Y.Opens} (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* O)
    (x : Spec (.of O)) (hx : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) x ∈ U)
    (a : Γ(Y, U)) :
    (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec).stalkMap x
        (Y.presheaf.germ U ((Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) x) hx a) =
      (Spec (.of O)).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso (.of O)).inv (φ a)) := by
  let s : Spec (.of O) ⟶ Y := Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  have hgx := Scheme.Hom.germ_stalkMap_apply s U x hx a
  change s.stalkMap x (Y.presheaf.germ U (s x) hx a) = _
  rw [hgx]
  have h1 : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec).app U = hU.fromSpec.app U ≫
      (Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U) ≫
      (Spec (.of O)).presheaf.map (eqToHom (Scheme.Hom.comp_preimage _ _ U)).op := by
    rw [Scheme.Hom.comp_app,
      show (eqToHom (Scheme.Hom.comp_preimage (Spec.map (CommRingCat.ofHom φ)) hU.fromSpec U)).op =
          𝟙 _ from Subsingleton.elim _ _]
    erw [(Spec (.of O)).presheaf.map_id, Category.comp_id]
    rfl
  have hs1 : (Spec (.of O)).presheaf.germ (s ⁻¹ᵁ U) x hx (s.app U a) =
      (Spec (.of O)).presheaf.germ (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ hU.fromSpec ⁻¹ᵁ U) x
        hx
        ((Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U) (hU.fromSpec.app U a)) := by
    have ha : s.app U a = (Spec (.of O)).presheaf.map (eqToHom (Scheme.Hom.comp_preimage _ _ U)).op
        ((Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U) (hU.fromSpec.app U a)) :=
      ConcreteCategory.congr_hom h1 a
    rw [ha]
    exact TopCat.Presheaf.germ_res_apply (Spec (.of O)).presheaf
      (eqToHom (Scheme.Hom.comp_preimage (Spec.map (CommRingCat.ofHom φ)) hU.fromSpec U)) x _ _
  have hs2 : ((Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U) (hU.fromSpec.app U a)) =
      (Spec (.of O)).presheaf.map
        ((TopologicalSpace.Opens.map (Spec.map (CommRingCat.ofHom φ)).base).map
          (eqToHom hU.fromSpec_preimage_self)).op
        ((Scheme.ΓSpecIso (.of O)).inv (φ a)) := by
    rw [hU.fromSpec_app_self]
    have hnat := ConcreteCategory.congr_hom
      ((Spec.map (CommRingCat.ofHom φ)).naturality (eqToHom hU.fromSpec_preimage_self).op)
      ((Scheme.ΓSpecIso Γ(Y, U)).inv a)
    have htop : (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso Γ(Y, U)).inv a) =
        (Scheme.ΓSpecIso (.of O)).inv (φ a) :=
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a).symm
    change ((Spec (.of Γ(Y, U))).presheaf.map (eqToHom hU.fromSpec_preimage_self).op ≫
        (Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U))
        ((Scheme.ΓSpecIso Γ(Y, U)).inv a) = _
    erw [← hnat]
    exact congrArg ((Spec (.of O)).presheaf.map _) htop
  rw [hs1, hs2]
  exact TopCat.Presheaf.germ_res_apply (Spec (.of O)).presheaf _ x _ _

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem he_gen_O_of_bundle {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) (B : CompletedStalkHFracBundle D) (o : O') :
    (B.e_gen (globalToCompletedStalk Y D.genericPoint
      (toBase.appTop ((Scheme.ΓSpecIso (.of O')).inv o)))).1.1 =
      FormalQSeries.constHom (algebraMap O' (FractionRing O') o) := by
  have hres : Y.presheaf.germ ⊤ D.genericPoint trivial
      (toBase.appTop ((Scheme.ΓSpecIso (.of O')).inv o)) =
      Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem (openBaseRingHom toBase D.W o) :=
    (Y.presheaf.germ_res_apply (homOfLE le_top) D.genericPoint D.genericPoint_mem _).symm
  change (B.e_gen (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.genericPoint))
    (Y.presheaf.stalk D.genericPoint)
    (Y.presheaf.germ ⊤ D.genericPoint trivial
      (toBase.appTop ((Scheme.ΓSpecIso (.of O')).inv o))))).1.1 = _
  rw [hres, B.he_gen_const o]
  rfl

theorem he_gen_const_of_bundle {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase)
    [IsNoetherianRing (Y.presheaf.stalk D.genericPoint)]
    (B : CompletedStalkHFracBundle D)
    (hz : toBase D.genericPoint = genericPoint (Spec (.of O')))
    (a : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
      (Y.presheaf.stalk D.genericPoint)) :
    FormalQSeries.constCoeffHom (B.e_gen a).1.1 =
      cuspGenericPointRingEquiv O' toBase D.genericPoint hz
        (secCompletedEval toBase D.section_ D.section_over (Set.mem_range_self _) a) := by
  have : IsHausdorff (maximalIdeal (FractionRing O')) (FractionRing O') := by
    rw [(eq_maximalIdeal Ideal.bot_isMaximal).symm]
    exact (isAdicComplete_bot (FractionRing O')).toIsHausdorff
  let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
  let φ₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
      (Y.presheaf.stalk D.genericPoint) →+* FractionRing O' :=
    (FormalRingQ0Lat.constCoeffHom (FractionRing O')).comp B.e_gen.toRingHom
  let φ₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
      (Y.presheaf.stalk D.genericPoint) →+* FractionRing O' :=
    (cuspGenericPointRingEquiv O' toBase D.genericPoint hz).toRingHom.comp
      (secCompletedEval toBase D.section_ D.section_over (Set.mem_range_self _))
  have hcc_loc : IsLocalHom
      (FormalRingQ0Lat.constCoeffHom (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O')) :=
    ⟨fun x hx ↦ (isUnit_iff_constCoeff_formalRingQ0Lat x).mpr hx⟩
  have hφ₁_of : φ₁.comp (algebraMap (Y.presheaf.stalk D.genericPoint) _) =
      (FormalRingQ0Lat.constCoeffHom (FractionRing O')).comp D.genericStalkHom :=
    RingHom.ext fun r ↦ congrArg (FormalRingQ0Lat.constCoeffHom (FractionRing O')) (B.he_gen_O r)
  have hφ₂_of : φ₂.comp (algebraMap (Y.presheaf.stalk D.genericPoint) _) =
      (cuspGenericPointRingEquiv O' toBase D.genericPoint hz).toRingHom.comp
        (secStalkEvalRingHom toBase D.section_ D.section_over (Set.mem_range_self _)) := by
    have : IsAdicComplete (maximalIdeal (cuspPointRing O' toBase D.genericPoint))
        (cuspPointRing O' toBase D.genericPoint) :=
      isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime O' toBase D.genericPoint)
    have : IsLocalHom (secStalkEvalRingHom toBase D.section_ D.section_over
        (⟨D.genericBasePoint, rfl⟩ : D.genericPoint ∈ Set.range D.section_.base)) :=
      instIsLocalHomSecStalkEvalRingHom toBase D.section_ D.section_over
        ⟨D.genericBasePoint, rfl⟩
    exact RingHom.ext fun r ↦ congrArg (cuspGenericPointRingEquiv O' toBase D.genericPoint hz)
      (completedRetractRingHom_of _ r)
  have _ : IsLocalHom (φ₁.comp (algebraMap (Y.presheaf.stalk D.genericPoint) _)) := by
    rw [hφ₁_of]; exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ hcc_loc inferInstance
  have _ : IsLocalHom (φ₂.comp (algebraMap (Y.presheaf.stalk D.genericPoint) _)) := by
    rw [hφ₂_of]
    have h1 : IsLocalHom (cuspGenericPointRingEquiv O' toBase D.genericPoint hz).toRingHom :=
      ⟨fun x hx ↦ by simpa using hx.map (cuspGenericPointRingEquiv O' toBase D.genericPoint hz).symm.toRingHom⟩
    exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ h1
      (instIsLocalHomSecStalkEvalRingHom toBase D.section_ D.section_over
        ⟨D.genericBasePoint, rfl⟩)
  have h_stalk_eq : φ₁.comp (algebraMap (Y.presheaf.stalk D.genericPoint) _) =
      φ₂.comp (algebraMap (Y.presheaf.stalk D.genericPoint) _) := by
    let M_η := (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl
    let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.genericPoint) :=
      (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem).hom.toAlgebra
    have _ : IsLocalization M_η (Y.presheaf.stalk D.genericPoint) :=
      D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
    rw [hφ₁_of, hφ₂_of]
    refine IsLocalization.ringHom_ext M_η (RingHom.ext fun f ↦ ?_)
    change FormalRingQ0Lat.constCoeffHom (FractionRing O')
        (D.genericStalkHom (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem f)) =
      cuspGenericPointRingEquiv O' toBase D.genericPoint hz
        (secStalkEvalRingHom toBase D.section_ D.section_over (Set.mem_range_self _)
          (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem f))
    rw [D.genericStalkHom_germ]
    have hL : FormalRingQ0Lat.constCoeffHom (FractionRing O') (D.genericChartHom f) =
        algebraMap O' (FractionRing O') (D.evalHom f) := by
      change algebraMap O' (FractionRing O') (D.evalHom f) = _; rfl
    have hxy : D.section_ (toBase D.genericPoint) = D.genericPoint :=
      sec_apply_s_eq toBase D.section_over (⟨D.genericBasePoint, rfl⟩ : D.genericPoint ∈ Set.range D.section_.base)
    have hR : secStalkEvalRingHom toBase D.section_ D.section_over (Set.mem_range_self _)
        (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem f) =
        algebraMap O' (cuspPointRing O' toBase D.genericPoint) (D.evalHom f) := by
      change (StructureSheaf.stalkIso O' (cuspPointPrime O' toBase D.genericPoint)).symm
        ((D.section_.stalkMap (toBase D.genericPoint))
          ((eqToHom (congrArg Y.presheaf.stalk hxy.symm)).hom
            (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem f))) = _
      rw [stalk_eqToHom_germ hxy.symm D.genericPoint_mem f]
      have hsp := specMap_comp_fromSpec_germ' D.hW D.evalHom (toBase D.genericPoint)
        (hxy.symm ▸ D.genericPoint_mem) f
      refine (congrArg (StructureSheaf.stalkIso O' (cuspPointPrime O' toBase D.genericPoint)).symm
        hsp).trans ?_
      rw [← (StructureSheaf.stalkIso O' (cuspPointPrime O' toBase D.genericPoint)).symm.commutes]
      congr 1
    rw [hL, hR]
    have hbot : (cuspPointPrime O' toBase D.genericPoint).asIdeal = ⊥ := by
      change (toBase D.genericPoint).asIdeal = ⊥
      rw [hz, genericPoint_eq_bot_of_affine (.of O')]
      rfl
    have hp : (cuspPointPrime O' toBase D.genericPoint).asIdeal.primeCompl = nonZeroDivisors O' := by
      ext x
      change x ∉ (cuspPointPrime O' toBase D.genericPoint).asIdeal ↔ x ∈ nonZeroDivisors O'
      rw [hbot]
      simp [mem_nonZeroDivisors_iff_ne_zero]
    have hloc : IsLocalization (nonZeroDivisors O') (cuspPointRing O' toBase D.genericPoint) := by
      rw [← hp]; infer_instance
    let _ := hloc
    exact (AlgEquiv.commutes (IsLocalization.algEquiv (nonZeroDivisors O')
      (cuspPointRing O' toBase D.genericPoint) (FractionRing O')) (D.evalHom f)).symm
  exact RingHom.congr_fun
    (adicCompletion_localRingHom_ext φ₁ φ₂ fun r ↦ RingHom.congr_fun h_stalk_eq r) a

end GenericStalkCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
