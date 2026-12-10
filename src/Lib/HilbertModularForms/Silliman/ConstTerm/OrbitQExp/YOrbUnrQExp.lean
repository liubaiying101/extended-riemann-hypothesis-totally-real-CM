module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrGeom
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExpHelpers
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameQExp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# General-`γ` Integral `q`-Expansions on `yOrbUnr U 𝔫 o` (`YOrbUnrQExp`)

Constructs the unconditional (all primes `p` including `p = 2`) general-cusp `q`-expansion
`yOrbUnrQExpO : (yOrbUnr U 𝔫 o).functionField →+* Frac(FormalQSeries F cp.M_big U.S.OUnr)` at ANY
`p`-unramified cusp `g ∈ GL2Plus F`, preserving `yOrbUnrToGlobal`, `U.S.OUnr`-constants, and
`sqCongUnitSubgroup cp.C_unit`-invariance.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section YOrbUnrGeneralQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

def yOrbUnrChartLeftAlg (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) :
    let c₀ := orbitBaseClass 𝔫 o
    letI := isIntegral_yOrbμ U.G 𝔫 c₀
    letI := openAlgebraO (yOrbBaseμ U.G 𝔫 c₀) (yOrbAffineChart U 𝔫 o).1
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F cp.M_big U.S.OUnr)) :=
      ((algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _).comp
        (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
    Γ(yOrbμ U.G 𝔫 c₀, (yOrbAffineChart U 𝔫 o).1) →ₐ[U.G.OGlob]
      FractionRing (FormalQSeries F cp.M_big U.S.OUnr) :=
  let c₀ := orbitBaseClass 𝔫 o
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  letI := openAlgebraO (yOrbBaseμ U.G 𝔫 c₀) (yOrbAffineChart U 𝔫 o).1
  letI : Nonempty (yOrbAffineChart U 𝔫 o).1 := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
  letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F cp.M_big U.G.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F cp.M_big (KUnr U)) := isDomain_formalQSeries
  letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F cp.M_big U.S.OUnr)) :=
    ((algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _).comp
      (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
  { toRingHom := (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective).comp
      (td.qExpO.comp ((yOrbμFunctionFieldEquiv U.G 𝔫 c₀).toRingHom.comp
        ((yOrbμ U.G 𝔫 c₀).germToFunctionField (yOrbAffineChart U 𝔫 o).1).hom))
    commutes' := fun a ↦ by
      change mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective
          (td.qExpO (yOrbμFunctionFieldEquiv U.G 𝔫 c₀
            (((yOrbμ U.G 𝔫 c₀).germToFunctionField (yOrbAffineChart U 𝔫 o).1).hom
              (toOpenO (yOrbBaseμ U.G 𝔫 c₀) (yOrbAffineChart U 𝔫 o).1 a)))) =
        algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _ (FormalQSeries.constHom (U.S.toUnr a))
      rw [yOrbμ_germ_toOpenO U.G 𝔫 (orbitBaseClass 𝔫 o) (yOrbAffineChart U 𝔫 o).1
        (yOrbAffineChart U 𝔫 o).2.2 a]
      apply (mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective U.S.OUnr (KUnr U))).injective
      have h1 := RingHom.congr_fun (mapFrac_oGlob_toKUnr_eq U cp.M_big)
        (td.qExpO (kGlobToTwistedField U.G 𝔫 c₀ (algebraMap _ _ a)))
      rw [RingHom.comp_apply, RingHom.comp_apply] at h1
      rw [h1, td.hqExpO_toK, td.hqExpK_const, mapFracFormalQSeriesRing_algebraMap,
        mapFracFormalQSeriesRing_algebraMap]
      congr 1; apply FormalQSeries.ext; funext ν
      change toKUnr U (if ν = PosSupport.zero _ then algebraMap U.G.OGlob U.G.KGlob a else 0) =
        algebraMap U.S.OUnr (KUnr U) (if ν = PosSupport.zero _ then U.S.toUnr a else 0)
      split_ifs
      · exact (toKUnr_algebraMap U a).symm
      · simp }

/-- Chart-level integral `q`-expansion `Γ(yOrbUnr, W_unr) →+* Frac(FormalQSeries F cp.M_big U.S.OUnr)`. -/
def yOrbUnrChartQExpO (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) :
    letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbAffineChart U 𝔫 o).1) →+*
      FractionRing (FormalQSeries F cp.M_big U.S.OUnr) :=
  let c₀ := orbitBaseClass 𝔫 o
  letI : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  letI := openAlgebraO (yOrbBaseμ U.G 𝔫 c₀) (yOrbAffineChart U 𝔫 o).1
  letI := bcOpenAlgebraO (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbAffineChart U 𝔫 o).1)
  letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F cp.M_big U.S.OUnr)) :=
    ((algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _).comp
      (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
  let fR : U.S.OUnr →ₐ[U.G.OGlob] FractionRing (FormalQSeries F cp.M_big U.S.OUnr) :=
    { toRingHom := (algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _).comp FormalQSeries.constHom
      commutes' := fun _ ↦ rfl }
  (Algebra.TensorProduct.lift (yOrbUnrChartLeftAlg U 𝔫 o td) fR fun _ _ ↦ Commute.all _ _).toRingHom.comp
    (pullbackTensorEquivOfIsAffineOpen (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr) (yOrbAffineChart U 𝔫 o).2.1).symm.toRingHom

private lemma yOrbUnrChartQExpO_left (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (s : letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o); Γ(yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o), (yOrbAffineChart U 𝔫 o).1)) :
    let c₀ := orbitBaseClass 𝔫 o
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_yOrbμ U.G 𝔫 c₀
    letI : Nonempty (yOrbAffineChart U 𝔫 o).1 := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    yOrbUnrChartQExpO U 𝔫 o td ((yOrbUnrToGlobal U 𝔫 o).app (yOrbAffineChart U 𝔫 o).1 s) =
      mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective
        (td.qExpO (yOrbμFunctionFieldEquiv U.G 𝔫 c₀
          (((yOrbμ U.G 𝔫 c₀).germToFunctionField (yOrbAffineChart U 𝔫 o).1).hom s))) :=
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F cp.M_big U.S.OUnr)) :=
    ((algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _).comp
      (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
  (lift_bcChart_left_right (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (R' := U.S.OUnr)
    (yOrbAffineChart U 𝔫 o).2.1 (yOrbUnrChartLeftAlg U 𝔫 o td)
    ⟨(algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _).comp FormalQSeries.constHom, fun _ ↦ rfl⟩).1 s

private lemma yOrbUnrChartQExpO_right (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) (r : U.S.OUnr) :
    let c₀ := orbitBaseClass 𝔫 o
    letI := isIntegral_yOrbμ U.G 𝔫 c₀
    letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    yOrbUnrChartQExpO U 𝔫 o td (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr
        (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbAffineChart U 𝔫 o).1) r) =
      algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _ (FormalQSeries.constHom r) :=
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F cp.M_big U.S.OUnr)) :=
    ((algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _).comp
      (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
  (lift_bcChart_left_right (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (R' := U.S.OUnr)
    (yOrbAffineChart U 𝔫 o).2.1 (yOrbUnrChartLeftAlg U 𝔫 o td)
    ⟨(algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _).comp FormalQSeries.constHom, fun _ ↦ rfl⟩).2 r

lemma yOrbUnrChartQExpO_injective (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) :
    Function.Injective (yOrbUnrChartQExpO U 𝔫 o td) := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme U.G 𝔫 c₀) := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbToBaseμ U.G 𝔫 c₀) := isDominant_yOrbToBaseμ U.G 𝔫 c₀
  let _ : Algebra (orbitBaseScheme U.G 𝔫 c₀).functionField (yOrbμ U.G 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ U.G 𝔫 c₀)).hom.toAlgebra
  let _ : Algebra (orbitBaseScheme U.G 𝔫 c₀).functionField (OrbitTwistedField U.G 𝔫 c₀) :=
    (kZToTwistedField U.G 𝔫 c₀).toAlgebra
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let W := (yOrbAffineChart U 𝔫 o).1
  let _ := openAlgebraO (yOrbBaseμ U.G 𝔫 c₀) W
  let _ := bcOpenAlgebraO (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W)
  let _ : Nonempty W := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.KGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (KUnr U)) := isDomain_formalQSeries
  have _ : IsFractionRing Γ(yOrbμ U.G 𝔫 c₀, W) (yOrbμ U.G 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbμ U.G 𝔫 c₀) W (yOrbAffineChart U 𝔫 o).2.1
  let e_pb := (pullbackTensorEquivOfIsAffineOpen (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr)
    (yOrbAffineChart U 𝔫 o).2.1).toRingEquiv
  let fA : Γ(yOrbμ U.G 𝔫 c₀, W) →+* OrbitTwistedField U.G 𝔫 c₀ :=
    (yOrbμFunctionFieldEquiv U.G 𝔫 c₀).toRingHom.comp ((yOrbμ U.G 𝔫 c₀).germToFunctionField W).hom
  have hfA_comm (a : U.G.OGlob) : fA (algebraMap U.G.OGlob Γ(yOrbμ U.G 𝔫 c₀, W) a) =
      kGlobToTwistedField U.G 𝔫 c₀ (algebraMap U.G.OGlob U.G.KGlob a) :=
    yOrbμ_germ_toOpenO U.G 𝔫 (orbitBaseClass 𝔫 o) (yOrbAffineChart U 𝔫 o).1 (yOrbAffineChart U 𝔫 o).2.2 a
  have hfA_inj : Function.Injective fA :=
    (yOrbμFunctionFieldEquiv U.G 𝔫 c₀).injective.comp (IsFractionRing.injective Γ(yOrbμ U.G 𝔫 c₀, W) _)
  let hK_map := unrChartQExpHom (toKUnr U) (kGlobToTwistedField U.G 𝔫 c₀) cp.M_big td.qExpK
    td.hqExpK_const e_pb fA hfA_comm (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U)
  have hK_inj : Function.Injective hK_map :=
    unrChartQExpHom_injective (toKUnr U) (kGlobToTwistedField U.G 𝔫 c₀) cp.M_big td.qExpK
      td.hqExpK_const e_pb fA hfA_comm hfA_inj (algebraMap U.S.OUnr (KUnr U))
      (toKUnr_algebraMap U) (IsFractionRing.injective U.S.OUnr (KUnr U)) U.S.flat_toUnr
  have hK_eq : mapFracFormalQSeries cp.M_big (toKUnr U).injective =
      mapFracFormalQSeriesRing cp.M_big (toKUnr U).injective :=
    IsFractionRing.ringHom_ext (A := FormalQSeries F cp.M_big U.G.KGlob)
      (K := FractionRing (FormalQSeries F cp.M_big U.G.KGlob)) fun q ↦ by
      change mapFracFormalQSeries _ _ (algebraMap _ _ q) = mapFracFormalQSeriesRing _ _ (algebraMap _ _ q)
      rw [mapFracFormalQSeries_algebraMap, mapFracFormalQSeriesRing_algebraMap]
  have hcomp : (mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective U.S.OUnr (KUnr U))).comp
      (yOrbUnrChartQExpO U 𝔫 o td) = hK_map :=
    ringHom_eq_of_bcChart (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr) (yOrbAffineChart U 𝔫 o).2.1 (fun s ↦ by
      rw [RingHom.comp_apply, yOrbUnrChartQExpO_left U 𝔫 o td s]
      have hpb := pullbackTensorHom_tmul (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W s (1 : U.S.OUnr)
      rw [map_one, mul_one] at hpb
      have hL : hK_map ((yOrbUnrToGlobal U 𝔫 o).app W s) =
          mapFracFormalQSeries cp.M_big (toKUnr U).injective (td.qExpK (fA s)) := by
        rw [← hpb]; exact unrChartQExpHom_left (toKUnr U) (kGlobToTwistedField U.G 𝔫 c₀) cp.M_big
          td.qExpK td.hqExpK_const e_pb fA hfA_comm (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U) s
      rw [hL]
      have h1 := RingHom.congr_fun (mapFrac_oGlob_toKUnr_eq U cp.M_big) (td.qExpO (fA s))
      dsimp only [RingHom.comp_apply] at h1
      change mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective U.S.OUnr (KUnr U))
          (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective (td.qExpO (fA s))) = _
      exact h1.trans (by rw [td.hqExpO_toK, ← hK_eq]) ) (fun r ↦ by
      rw [RingHom.comp_apply, yOrbUnrChartQExpO_right U 𝔫 o td r, mapFracFormalQSeriesRing_algebraMap]
      have hpb := pullbackTensorHom_tmul (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W (1 : Γ(yOrbμ U.G 𝔫 c₀, W)) r
      rw [map_one, one_mul] at hpb
      have hR : hK_map (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W) r) =
          algebraMap (FormalQSeries F cp.M_big (KUnr U)) _
            (FormalQSeries.constHom (algebraMap U.S.OUnr (KUnr U) r)) := by
        rw [← hpb]; exact unrChartQExpHom_right (toKUnr U) (kGlobToTwistedField U.G 𝔫 c₀) cp.M_big
          td.qExpK td.hqExpK_const e_pb fA hfA_comm (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U) r
      rw [hR]; congr 1; apply FormalQSeries.ext; funext ν
      change algebraMap U.S.OUnr (KUnr U) (if ν = PosSupport.zero _ then r else 0) =
        if ν = PosSupport.zero _ then algebraMap U.S.OUnr (KUnr U) r else 0
      split_ifs <;> simp)
  exact Function.Injective.of_comp (f := mapFracFormalQSeriesRing cp.M_big
    (IsFractionRing.injective U.S.OUnr (KUnr U))) (by rw [← RingHom.coe_comp, hcomp]; exact hK_inj)

/-- Function-field general-`γ` integral `q`-expansion
`(yOrbUnr U 𝔫 o).functionField →+* Frac(FormalQSeries F cp.M_big U.S.OUnr)`. -/
def yOrbUnrQExpO (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) :
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    (yOrbUnr U 𝔫 o).functionField →+* FractionRing (FormalQSeries F cp.M_big U.S.OUnr) :=
  letI := isIntegral_yOrbUnr U 𝔫 o
  letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let W := (yOrbAffineChart U 𝔫 o).1
  have hW' := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1
  have hxW' := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2
  letI : Nonempty (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W : (yOrbUnr U 𝔫 o).Opens) := ⟨⟨_, hxW'⟩⟩
  letI : Algebra Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W) (yOrbUnr U 𝔫 o).functionField :=
    ((yOrbUnr U 𝔫 o).germToFunctionField (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W)).hom.toAlgebra
  haveI : IsFractionRing Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W) (yOrbUnr U 𝔫 o).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbUnr U 𝔫 o) _ hW'
  IsFractionRing.lift (A := Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W))
    (g := yOrbUnrChartQExpO U 𝔫 o td) (yOrbUnrChartQExpO_injective U 𝔫 o td)

theorem yOrbUnrQExpO_toGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
    letI := isDominant_yOrbUnrToGlobal U 𝔫 o
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    ∀ x : (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)).functionField,
      yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom x) =
        mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective
          (td.qExpO (yOrbμFunctionFieldEquiv U.G 𝔫 (orbitBaseClass 𝔫 o) x)) := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let W := (yOrbAffineChart U 𝔫 o).1
  let _ : Nonempty W := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
  let _ : Nonempty (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W : (yOrbUnr U 𝔫 o).Opens) :=
    ⟨⟨_, (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2⟩⟩
  let _ : Algebra Γ(yOrbμ U.G 𝔫 c₀, W) (yOrbμ U.G 𝔫 c₀).functionField :=
    ((yOrbμ U.G 𝔫 c₀).germToFunctionField W).hom.toAlgebra
  have _ : IsFractionRing Γ(yOrbμ U.G 𝔫 c₀, W) (yOrbμ U.G 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbμ U.G 𝔫 c₀) W (yOrbAffineChart U 𝔫 o).2.1
  let _ : Algebra Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W) (yOrbUnr U 𝔫 o).functionField :=
    ((yOrbUnr U 𝔫 o).germToFunctionField (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W)).hom.toAlgebra
  have _ : IsFractionRing Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W) (yOrbUnr U 𝔫 o).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbUnr U 𝔫 o) _ (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1
  have hring : (yOrbUnrQExpO U 𝔫 o td).comp (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom =
      (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective).comp
        (td.qExpO.comp (yOrbμFunctionFieldEquiv U.G 𝔫 c₀).toRingHom) :=
    IsFractionRing.ringHom_ext (A := Γ(yOrbμ U.G 𝔫 c₀, W)) fun s ↦ by
      change yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
          (((yOrbμ U.G 𝔫 c₀).germToFunctionField W).hom s)) = _
      have hgerm : (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
            (((yOrbμ U.G 𝔫 c₀).germToFunctionField W).hom s) =
          ((yOrbUnr U 𝔫 o).germToFunctionField (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W)).hom
            ((yOrbUnrToGlobal U 𝔫 o).app W s) :=
        ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o) W) s
      rw [hgerm]
      change IsFractionRing.lift (A := Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W))
          (g := yOrbUnrChartQExpO U 𝔫 o td) (yOrbUnrChartQExpO_injective U 𝔫 o td)
          (algebraMap _ (yOrbUnr U 𝔫 o).functionField ((yOrbUnrToGlobal U 𝔫 o).app W s)) = _
      rw [IsFractionRing.lift_algebraMap]; exact yOrbUnrChartQExpO_left U 𝔫 o td s
  exact fun x ↦ RingHom.congr_fun hring x

theorem yOrbUnrQExpO_const (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) (r : U.S.OUnr) :
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    yOrbUnrQExpO U 𝔫 o td (toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r) =
      algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _ (FormalQSeries.constHom r) := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let W := (yOrbAffineChart U 𝔫 o).1; let W' := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W
  let _ : Nonempty W' := ⟨⟨_, (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2⟩⟩
  let _ : Algebra Γ(yOrbUnr U 𝔫 o, W') (yOrbUnr U 𝔫 o).functionField :=
    ((yOrbUnr U 𝔫 o).germToFunctionField W').hom.toAlgebra
  have _ : IsFractionRing Γ(yOrbUnr U 𝔫 o, W') (yOrbUnr U 𝔫 o).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbUnr U 𝔫 o) W' (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1
  rw [← germ_toOpenO_eq_toStalkO (yOrbUnrBase U 𝔫 o) W' (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2 r]
  change IsFractionRing.lift (A := Γ(yOrbUnr U 𝔫 o, W'))
      (g := yOrbUnrChartQExpO U 𝔫 o td) (yOrbUnrChartQExpO_injective U 𝔫 o td)
      (algebraMap _ (yOrbUnr U 𝔫 o).functionField (toOpenO (yOrbUnrBase U 𝔫 o) W' r)) = _
  rw [IsFractionRing.lift_algebraMap]; exact yOrbUnrChartQExpO_right U 𝔫 o td r

theorem yOrbUnrQExpO_unit (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (u : (𝓞 F)ˣ) (hu : (u : 𝓞 F) - 1 ∈ Ideal.span {(cp.C_unit : 𝓞 F)}) :
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    ∀ z : (yOrbUnr U 𝔫 o).functionField,
      smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u) (yOrbUnrQExpO U 𝔫 o td z) =
        yOrbUnrQExpO U 𝔫 o td z := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let W := (yOrbAffineChart U 𝔫 o).1; let W' := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W
  let _ : Nonempty W := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
  let _ : Nonempty W' := ⟨⟨_, (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2⟩⟩
  let _ : Algebra Γ(yOrbUnr U 𝔫 o, W') (yOrbUnr U 𝔫 o).functionField :=
    ((yOrbUnr U 𝔫 o).germToFunctionField W').hom.toAlgebra
  have _ : IsFractionRing Γ(yOrbUnr U 𝔫 o, W') (yOrbUnr U 𝔫 o).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbUnr U 𝔫 o) W' (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1
  have hchart : (smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u)).comp
      (yOrbUnrChartQExpO U 𝔫 o td) = yOrbUnrChartQExpO U 𝔫 o td :=
    ringHom_eq_of_bcChart (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr) (yOrbAffineChart U 𝔫 o).2.1 (fun s ↦ by
      rw [RingHom.comp_apply, yOrbUnrChartQExpO_left U 𝔫 o td s]
      have hcomm := RingHom.congr_fun (mapFracFormalQSeriesRing_comm_smulUnitFrac cp.M_big U.S.toUnr_injective
        (u ^ 2) (unitSq_mem_totallyPositive u))
        (td.qExpO (yOrbμFunctionFieldEquiv U.G 𝔫 c₀ (((yOrbμ U.G 𝔫 c₀).germToFunctionField W).hom s)))
      rw [RingHom.comp_apply, RingHom.comp_apply] at hcomm; rw [← hcomm, td.hqExpO_unit u hu]) (fun r ↦ by
      rw [RingHom.comp_apply, yOrbUnrChartQExpO_right U 𝔫 o td r, smulUnitFrac_algebraMap]
      congr 1; apply FormalQSeries.ext; funext ν
      have hzero : PosSupport.smulUnit (u ^ 2)⁻¹ (inv_mem (unitSq_mem_totallyPositive u)) ν =
          PosSupport.zero cp.M_big ↔ ν = PosSupport.zero cp.M_big := by
        constructor <;> intro h <;> apply Subtype.ext
        · have h1 := congrArg Subtype.val h
          change (((((u ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) * ν.1 = 0 at h1
          have hu0 : (((((u ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (u ^ 2)⁻¹.ne_zero
          exact (mul_eq_zero.mp h1).resolve_left hu0
        · have h1 := congrArg Subtype.val h; change _ * ν.1 = 0; rw [h1]; change _ * (0 : F) = 0; exact mul_zero _
      change (if PosSupport.smulUnit (u ^ 2)⁻¹ (inv_mem (unitSq_mem_totallyPositive u)) ν =
            PosSupport.zero cp.M_big then r else 0) = if ν = PosSupport.zero cp.M_big then r else 0
      by_cases hν : ν = PosSupport.zero cp.M_big
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hzero.mpr hν) h, ite_eq_left_iff.mpr fun h ↦ absurd hν h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hzero.mp h) hν, ite_eq_right_iff.mpr fun h ↦ absurd h hν])
  have hring : (smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u)).comp
      (yOrbUnrQExpO U 𝔫 o td) = yOrbUnrQExpO U 𝔫 o td :=
    IsFractionRing.ringHom_ext (A := Γ(yOrbUnr U 𝔫 o, W')) fun b ↦ by
      change smulUnitFrac cp.M_big (u ^ 2) _ (yOrbUnrQExpO U 𝔫 o td (algebraMap _ (yOrbUnr U 𝔫 o).functionField b)) =
        yOrbUnrQExpO U 𝔫 o td (algebraMap _ (yOrbUnr U 𝔫 o).functionField b)
      dsimp only [yOrbUnrQExpO]; rw [IsFractionRing.lift_algebraMap]
      exact RingHom.congr_fun hchart b
  exact fun z ↦ RingHom.congr_fun hring z

end YOrbUnrGeneralQExp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
