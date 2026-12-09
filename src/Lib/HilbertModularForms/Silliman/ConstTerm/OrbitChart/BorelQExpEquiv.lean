module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpK1
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Instances
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExpHelpers
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs

/-!
# Borel Equivariance of `yOrbUnrQExpO` Under `yOrbUnrAct` (`BorelQExpEquiv`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section BorelQExpEquiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem yOrbUnrQExpO_comp_yOrbUnrAct_borel (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    {γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o)} {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (hγg : (γ : GL (Fin 2) F) * g = g * b)
    {φO : U.S.OUnr →+* ℂ} (hφO_inj : Function.Injective φO) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    {M_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup)
    (hs : NumberField.IsTotallyPositive ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1))
    (hMs : ∀ ν ∈ (cp.M_big : FractionalIdeal (𝓞 F)⁰ F),
      ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) * ν ∈
        (M_sup : FractionalIdeal (𝓞 F)⁰ F)) :
    let h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) := QuotientGroup.mk γ
    let t := (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
    ∀ z : (yOrbUnr U 𝔫 o).functionField,
      formalQSeriesFracOfLe hle ℂ
        (mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrAct U 𝔫 o h).asIso.hom).hom z))) =
      borelQSeriesFracHom hs t hMs
        (mapFracFormalQSeriesRing cp.M_big hφO_inj (yOrbUnrQExpO U 𝔫 o td z)) := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_sup ℂ) := isDomain_formalQSeries
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  let h : OrbitG0 U.G 𝔫 c₀ := QuotientGroup.mk γ
  let s := (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
  let t := (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
  let ιℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  -- 1. First prove Borel equivariance on `OrbitTwistedField U.G 𝔫 c₀`.
  have htw : ∀ x : OrbitTwistedField U.G 𝔫 c₀,
      formalQSeriesFracOfLe hle ℂ (mapFracFormalQSeriesRing cp.M_big U.G.hιO
        (td.qExpO (orbitTwistedFieldAct U.G 𝔫 c₀ h x))) =
      borelQSeriesFracHom hs t hMs (mapFracFormalQSeriesRing cp.M_big U.G.hιO (td.qExpO x)) := by
    have hcomp_eq : ιℂ.comp (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) = U.G.ιO := by
      ext r
      change (ιℂ.comp (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div)) (algebraMap U.G.OGlob U.G.KGlob r) = U.G.ιO r
      rw [bigCycToComplex_comp_kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div]
      exact IsFractionRing.lift_algebraMap U.G.hιO r
    have hιOD : Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) :=
      (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective U.G.OGlob U.G.KGlob)
    have hmap_eq : mapFracFormalQSeriesRing cp.M_big U.G.hιO =
        (mapFracFormalQSeries cp.M_big ιℂ.injective).comp
          (mapFracFormalQSeriesRing (f := oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) cp.M_big hιOD) := by
      refine IsFractionRing.ringHom_ext (A := FormalQSeries F cp.M_big U.G.OGlob)
        (K := FractionRing (FormalQSeries F cp.M_big U.G.OGlob)) fun f ↦ ?_
      change mapFracFormalQSeriesRing cp.M_big U.G.hιO (algebraMap _ _ f) =
        mapFracFormalQSeries cp.M_big ιℂ.injective
          (mapFracFormalQSeriesRing cp.M_big hιOD (algebraMap _ _ f))
      rw [mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap,
        mapFracFormalQSeries_algebraMap]
      congr 1; ext ν; exact (RingHom.congr_fun hcomp_eq (f.coeff ν)).symm
    -- Prove on `OrbitCompositumRing` by `TensorProduct.inductionOn`.
    have hcomp_b (w : OrbitCompositumRing U.G 𝔫 c₀) :
        formalQSeriesFracOfLe hle ℂ (mapFracFormalQSeries cp.M_big ιℂ.injective
          (orbitCompQExp td.qd (orbitCompositumG0Aut U.G 𝔫 c₀ h w))) =
        borelQSeriesFracHom hs t hMs (mapFracFormalQSeries cp.M_big ιℂ.injective (orbitCompQExp td.qd w)) := by
      classical
      let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
      let _ := kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫); let _ := kGlobAlgOrbitEcyc U.G 𝔫
      induction w using TensorProduct.inductionOn with
      | add x y ihx ihy =>
        rw [map_add (orbitCompositumG0Aut U.G 𝔫 c₀ h), RingHom.map_add, RingHom.map_add, RingHom.map_add,
          RingHom.map_add, RingHom.map_add, RingHom.map_add, ihx, ihy]
      | tmul a c =>
        change formalQSeriesFracOfLe hle ℂ (mapFracFormalQSeries cp.M_big ιℂ.injective
            (orbitCompQExp td.qd (orbitK1G0Aut U.G 𝔫 c₀ h a ⊗ₜ[U.G.KGlob] c))) = _
        rw [orbitCompQExp_tmul, orbitCompQExp_tmul, map_mul, map_mul, map_mul, map_mul,
          orbitK1QExp_borel_equiv U.G 𝔫 c₀ hg td.qd hb hγg hle hs hMs a]
        congr 1
        rw [mapFracFormalQSeries_algebraMap, formalQSeriesFracOfLe_algebraMap, borelQSeriesFracHom_algebraMap]
        congr 1
        have hconst : TateCuspData.mapFormalQSeries ιℂ
            (FormalQSeries.constHom (M := cp.M_big) (orbitEcycToBigCyc U.G 𝔫 cp.D cp.hD_div c)) =
            FormalQSeries.constHom (ιℂ (orbitEcycToBigCyc U.G 𝔫 cp.D cp.hD_div c)) := by
          ext ν; change ιℂ (if ν = PosSupport.zero _ then _ else 0) = if ν = PosSupport.zero _ then _ else 0
          split_ifs <;> simp
        rw [hconst, borelQSeriesHom_constHom]
        ext ν
        change (if h : ν.1 ∈ (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) then
            if (⟨ν.1, h, ν.2.2⟩ : PosSupport cp.M_big) = PosSupport.zero cp.M_big then _ else 0 else 0) =
          if ν = PosSupport.zero M_sup then _ else 0
        by_cases h0 : ν = PosSupport.zero M_sup
        · subst h0
          have hm : (0 : F) ∈ (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) := (cp.M_big : FractionalIdeal (𝓞 F)⁰ F).zero_mem
          simp [PosSupport.zero, hm]
        · simp only [h0, ↓reduceIte]; split_ifs with hm h1
          · exact absurd (Subtype.ext (congrArg (fun x : PosSupport cp.M_big ↦ x.1) h1) :
              ν = PosSupport.zero M_sup) h0
          · rfl
          · rfl
    intro x
    rw [hmap_eq, RingHom.comp_apply, RingHom.comp_apply, td.hqExpO_comp, td.hqExpO_comp]
    exact hcomp_b (orbitTwistedValHom U.G 𝔫 c₀ x)
  -- 2. Extend from `Γ(yOrbUnr, yOrbUnrToGlobal ⁻¹ᵁ W)` to `K(yOrbUnr)` via `ringHom_eq_of_bcChart`.
  let W := (yOrbAffineChart U 𝔫 o).1
  let W' := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W
  have hW' := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1
  let _ : Nonempty W' := ⟨⟨_, (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2⟩⟩
  let _ : Algebra Γ(yOrbUnr U 𝔫 o, W') (yOrbUnr U 𝔫 o).functionField :=
    ((yOrbUnr U 𝔫 o).germToFunctionField W').hom.toAlgebra
  have _ : IsFractionRing Γ(yOrbUnr U 𝔫 o, W') (yOrbUnr U 𝔫 o).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbUnr U 𝔫 o) W' hW'
  let LHS : (yOrbUnr U 𝔫 o).functionField →+* FractionRing (FormalQSeries F M_sup ℂ) :=
    (formalQSeriesFracOfLe hle ℂ).comp ((mapFracFormalQSeriesRing cp.M_big hφO_inj).comp
      ((yOrbUnrQExpO U 𝔫 o td).comp (dominantFunctionFieldMap (yOrbUnrAct U 𝔫 o h).asIso.hom).hom))
  let RHS : (yOrbUnr U 𝔫 o).functionField →+* FractionRing (FormalQSeries F M_sup ℂ) :=
    (borelQSeriesFracHom hs t hMs).comp ((mapFracFormalQSeriesRing cp.M_big hφO_inj).comp
      (yOrbUnrQExpO U 𝔫 o td))
  have hring_eq : LHS.comp ((yOrbUnr U 𝔫 o).germToFunctionField W').hom =
      RHS.comp ((yOrbUnr U 𝔫 o).germToFunctionField W').hom := by
    refine ringHom_eq_of_bcChart (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr) (yOrbAffineChart U 𝔫 o).2.1
      (fun s_glob ↦ ?_) (fun r ↦ ?_)
    · let _ : Nonempty W := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
      have hgerm : ((yOrbUnr U 𝔫 o).germToFunctionField W').hom ((yOrbUnrToGlobal U 𝔫 o).app W s_glob) =
          (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
            (((yOrbμ U.G 𝔫 c₀).germToFunctionField W).hom s_glob) :=
        (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o) W) s_glob).symm
      have hact_comm : (yOrbUnrAct U 𝔫 o h).asIso.hom ≫ yOrbUnrToGlobal U 𝔫 o =
          yOrbUnrToGlobal U 𝔫 o ≫ (yOrbActμ U.G 𝔫 c₀ h).asIso.hom :=
        pullback.lift_fst _ _ _
      have hff_act (x : (yOrbμ U.G 𝔫 c₀).functionField) :
          (dominantFunctionFieldMap (yOrbUnrAct U 𝔫 o h).asIso.hom).hom
            ((dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom x) =
          (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
            ((dominantFunctionFieldMap (yOrbActμ U.G 𝔫 c₀ h).asIso.hom).hom x) := by
        change (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o) ≫
          dominantFunctionFieldMap (yOrbUnrAct U 𝔫 o h).asIso.hom) x =
          (dominantFunctionFieldMap (yOrbActμ U.G 𝔫 c₀ h).asIso.hom ≫
          dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)) x
        rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
          dominantFunctionFieldMap_congr' hact_comm]
      have hcomp_φ : (mapFracFormalQSeriesRing cp.M_big hφO_inj).comp
          (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective) =
          mapFracFormalQSeriesRing cp.M_big U.G.hιO := by
        refine IsFractionRing.ringHom_ext (A := FormalQSeries F cp.M_big U.G.OGlob)
          (K := FractionRing (FormalQSeries F cp.M_big U.G.OGlob)) fun f ↦ ?_
        change mapFracFormalQSeriesRing cp.M_big hφO_inj
            (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective (algebraMap _ _ f)) =
          mapFracFormalQSeriesRing cp.M_big U.G.hιO (algebraMap _ _ f)
        rw [mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap,
          mapFracFormalQSeriesRing_algebraMap]
        congr 1; ext ν; exact RingHom.congr_fun hφO (f.coeff ν)
      change formalQSeriesFracOfLe hle ℂ (mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrAct U 𝔫 o h).asIso.hom).hom
            (((yOrbUnr U 𝔫 o).germToFunctionField W').hom ((yOrbUnrToGlobal U 𝔫 o).app W s_glob))))) =
        borelQSeriesFracHom hs t hMs (mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td
            (((yOrbUnr U 𝔫 o).germToFunctionField W').hom ((yOrbUnrToGlobal U 𝔫 o).app W s_glob))))
      rw [hgerm, hff_act, yOrbUnrQExpO_toGlobal, yOrbUnrQExpO_toGlobal,
        ← RingHom.comp_apply (mapFracFormalQSeriesRing cp.M_big hφO_inj),
        ← RingHom.comp_apply (mapFracFormalQSeriesRing cp.M_big hφO_inj), hcomp_φ,
        yOrbμFunctionFieldEquiv_act U.G 𝔫 c₀ h]
      exact htw _
    · classical
      let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
      have hgerm_r : ((yOrbUnr U 𝔫 o).germToFunctionField W').hom
          (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W' r) =
          toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r :=
        germ_toOpenO_eq_toStalkO (yOrbUnrBase U 𝔫 o) W' (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2 r
      have hact_r : (dominantFunctionFieldMap (yOrbUnrAct U 𝔫 o h).asIso.hom).hom
          (toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r) =
          toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r := by
        have h1 := yOrbUnrAct_over U 𝔫 o h
        have htop : (yOrbUnrAct U 𝔫 o h).asIso.hom.app ⊤ ≫
            (yOrbUnr U 𝔫 o).germToFunctionField ((yOrbUnrAct U 𝔫 o h).asIso.hom ⁻¹ᵁ ⊤) =
            (yOrbUnrAct U 𝔫 o h).asIso.hom.appTop ≫ (yOrbUnr U 𝔫 o).germToFunctionField ⊤ := by
          simp [Scheme.Hom.appTop]
        change ((yOrbUnrBase U 𝔫 o).appTop ≫ (yOrbUnr U 𝔫 o).germToFunctionField ⊤ ≫
          dominantFunctionFieldMap (yOrbUnrAct U 𝔫 o h).asIso.hom).hom ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv.hom r) = _
        rw [germToFunctionField_comp_dominantFunctionFieldMap, htop, ← Category.assoc,
          ← Scheme.Hom.comp_appTop, h1]
        rfl
      change formalQSeriesFracOfLe hle ℂ (mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrAct U 𝔫 o h).asIso.hom).hom
            (((yOrbUnr U 𝔫 o).germToFunctionField W').hom (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W' r))))) =
        borelQSeriesFracHom hs t hMs (mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td
            (((yOrbUnr U 𝔫 o).germToFunctionField W').hom (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W' r))))
      rw [hgerm_r, hact_r, yOrbUnrQExpO_const, mapFracFormalQSeriesRing_algebraMap,
        formalQSeriesFracOfLe_algebraMap, borelQSeriesFracHom_algebraMap]
      congr 1
      have hconst : TateCuspData.mapFormalQSeries φO (FormalQSeries.constHom (M := cp.M_big) r) =
          FormalQSeries.constHom (φO r) := by
        ext ν; change φO (if ν = PosSupport.zero _ then r else 0) = if ν = PosSupport.zero _ then φO r else 0
        split_ifs <;> simp
      rw [hconst, borelQSeriesHom_constHom]
      ext ν
      change (if h : ν.1 ∈ (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) then
          if (⟨ν.1, h, ν.2.2⟩ : PosSupport cp.M_big) = PosSupport.zero cp.M_big then φO r else 0 else 0) =
        if ν = PosSupport.zero M_sup then φO r else 0
      by_cases h0 : ν = PosSupport.zero M_sup
      · subst h0
        have hm : (0 : F) ∈ (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) := (cp.M_big : FractionalIdeal (𝓞 F)⁰ F).zero_mem
        simp [PosSupport.zero, hm]
      · simp only [h0, ↓reduceIte]; split_ifs with hm h1
        · exact absurd (Subtype.ext (congrArg (fun x : PosSupport cp.M_big ↦ x.1) h1) :
            ν = PosSupport.zero M_sup) h0
        · rfl
        · rfl
  exact RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Γ(yOrbUnr U 𝔫 o, W'))
    (K := (yOrbUnr U 𝔫 o).functionField) (f1 := LHS) (f2 := RHS) fun s ↦ RingHom.congr_fun hring_eq s)

end BorelQExpEquiv

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
