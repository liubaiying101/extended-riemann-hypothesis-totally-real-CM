module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TwistedStdCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExpHelpers
import Mathlib.Tactic.HaveI

/-!
# Unramified Standard-`∞` Compatibility (`YOrbUnrStdCompat`)

Proves `yOrbUnrQExpO_comp_yOrbUnrToTame`: at the standard `∞`-cusp
`g = (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹`, `yOrbUnrQExpO` on `yOrbUnrToTame` matches
`(canonYTameUnrChart U hg c_q).φ` inside any common superlattice `M_hi`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section YOrbUnrStdCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Unramified standard-`∞` compatibility between `yOrbUnrQExpO` on `yOrbUnrToTame` and
`(canonYTameUnrChart U hg c_q).φ`. -/
theorem yOrbUnrQExpO_comp_yOrbUnrToTame
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2)⁻¹}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁ : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    (hM₀ : (rmLevelTorsionQLattice (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
      (U.G.he (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) odd_one
      (U.G.hr (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
      (U.G.i (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi) :
    let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_hi U.S.OUnr) := isDomain_formalQSeries
    let D_Z := canonYTameUnrChart U hg c_q
    ∀ [Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W)] (b : Γ(Y_tame_unr U c_q, D_Z.W)),
      formalQSeriesFracOfLe hM₁ U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField _).hom
            ((yOrbUnrToTame U 𝔫 o j).app D_Z.W b))) =
        algebraMap (FormalQSeries F M_hi U.S.OUnr) _
          (formalQSeriesOfLe hM₀ U.S.OUnr (D_Z.φ b).1.1) := by
  intro c_q D_Z
  let c₀ := orbitBaseClass 𝔫 o
  let M₀ := rmLevelTorsionQLattice (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q)
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (Y_tame_unr U c_q) := isIntegral_Y_tame_unr U c_q
  let _ : AlgebraicGeometry.IsIntegral (U.G.Y c_q) := isIntegral_Y_glob U.G c_q
  have _ : IsLocallyNoetherian (Y_tame_unr U c_q) :=
    have : IsProper (sY_tame_unr U c_q) := isProper_sY_tame_unr U c_q
    LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c_q)
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have _ : IsDominant (yOrbμToMinCompact U.G 𝔫 c₀ j) := isDominant_yOrbμToMinCompact U.G 𝔫 c₀ j
  have _ : IsDominant (prY_tame_unr U c_q) := isDominant_prY_tame_unr U c_q
  have _ : IsDominant (yOrbUnrToTame U 𝔫 o j) := ⟨(surjective_yOrbUnrToTame U 𝔫 o j).surj.denseRange⟩
  let _ : IsDomain (OGlob (tameMT U c_q) U.G.M_glob m_aux) := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c_q)
  let _ : IsDomain (RMLevelTorsionQ0Ring (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q)
      (OGlob (tameMT U c_q) U.G.M_glob m_aux)) := isDomain_formalRingQ0
  let _ : IsDomain (FormalQSeries F M₀ (OGlob (tameMT U c_q) U.G.M_glob m_aux)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₀ U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₀ U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (RMLevelTorsionQ0LatRing (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) U.S.OUnr) :=
    isDomain_formalRingQ0Lat
  let L_K : (Y_tame_unr U c_q).functionField →+* FractionRing (FormalQSeries F M_hi U.S.OUnr) :=
    (formalQSeriesFracOfLe hM₁ U.S.OUnr).comp
      ((yOrbUnrQExpO U 𝔫 o td).comp (dominantFunctionFieldMap (yOrbUnrToTame U 𝔫 o j)).hom)
  let rSeries : FractionRing D_Z.T →+* FractionRing (FormalQSeries F M₀ U.S.OUnr) :=
    rmLevelTorsionLatToSeries (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) U.S.OUnr
  have hr_alg (t : D_Z.T) :
      formalQSeriesFracOfLe hM₀ U.S.OUnr (rSeries (algebraMap D_Z.T (FractionRing D_Z.T) t)) =
        algebraMap (FormalQSeries F M_hi U.S.OUnr) (FractionRing (FormalQSeries F M_hi U.S.OUnr))
          (formalQSeriesOfLe hM₀ U.S.OUnr t.1.1) := by
    let t' : RMLevelTorsionQ0LatRing (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) U.S.OUnr := t
    change formalQSeriesFracOfLe hM₀ U.S.OUnr
      (rmLevelTorsionLatToSeries (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) U.S.OUnr
        (algebraMap (RMLevelTorsionQ0LatRing (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) U.S.OUnr) _ t')) = _
    dsimp only [rmLevelTorsionLatToSeries]
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, formalQSeriesFracOfLe_algebraMap]; rfl
  let R_K : (Y_tame_unr U c_q).functionField →+* FractionRing (FormalQSeries F M_hi U.S.OUnr) :=
    (formalQSeriesFracOfLe hM₀ U.S.OUnr).comp (rSeries.comp (chartFuncFieldQExp D_Z))
  have hK_eq : L_K = R_K := by
    let W := (tameAffineChart U c_q).1
    let W' := prY_tame_unr U c_q ⁻¹ᵁ W
    have hW'_aff : IsAffineOpen W' := (tameAffineChart U c_q).2.1.preimage (prY_tame_unr U c_q)
    have hW'_mem : genericPoint (Y_tame_unr U c_q) ∈ W' := by
      show prY_tame_unr U c_q (genericPoint (Y_tame_unr U c_q)) ∈ W
      rw [genericPoint_map_of_isDominant (prY_tame_unr U c_q)]; exact (tameAffineChart U c_q).2.2
    let _ : Nonempty W := ⟨⟨genericPoint (U.G.Y c_q), (tameAffineChart U c_q).2.2⟩⟩
    let _ : Nonempty W' := ⟨⟨genericPoint (Y_tame_unr U c_q), hW'_mem⟩⟩
    let _ : Algebra Γ(Y_tame_unr U c_q, W') (Y_tame_unr U c_q).functionField :=
      ((Y_tame_unr U c_q).germToFunctionField W').hom.toAlgebra
    have _ : IsFractionRing Γ(Y_tame_unr U c_q, W') (Y_tame_unr U c_q).functionField :=
      functionField_isFractionRing_of_isAffineOpen (Y_tame_unr U c_q) W' hW'_aff
    suffices hchart : L_K.comp ((Y_tame_unr U c_q).germToFunctionField W').hom =
        R_K.comp ((Y_tame_unr U c_q).germToFunctionField W').hom from
      IsFractionRing.ringHom_ext (A := Γ(Y_tame_unr U c_q, W')) (RingHom.congr_fun hchart)
    refine ringHom_eq_of_bcChart (U.G.sY c_q) (R' := U.S.OUnr) (tameAffineChart U c_q).2.1
      (f := L_K.comp ((Y_tame_unr U c_q).germToFunctionField W').hom)
      (g := R_K.comp ((Y_tame_unr U c_q).germToFunctionField W').hom) (fun s ↦ ?_) (fun r ↦ ?_)
    · let y := ((U.G.Y c_q).germToFunctionField W).hom s
      have hg1 : ((Y_tame_unr U c_q).germToFunctionField W').hom ((prY_tame_unr U c_q).app W s) =
          (dominantFunctionFieldMap (prY_tame_unr U c_q)).hom y :=
        (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap (prY_tame_unr U c_q) W) s).symm
      change L_K (((Y_tame_unr U c_q).germToFunctionField W').hom ((prY_tame_unr U c_q).app W s)) =
        R_K (((Y_tame_unr U c_q).germToFunctionField W').hom ((prY_tame_unr U c_q).app W s))
      rw [hg1]
      have hdom_sq : (dominantFunctionFieldMap (yOrbUnrToTame U 𝔫 o j)).hom
            ((dominantFunctionFieldMap (prY_tame_unr U c_q)).hom y) =
          (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
            ((dominantFunctionFieldMap (yOrbμToMinCompact U.G 𝔫 c₀ j)).hom y) := by
        have hm : yOrbUnrToTame U 𝔫 o j ≫ prY_tame_unr U c_q =
            yOrbUnrToGlobal U 𝔫 o ≫ yOrbμToMinCompact U.G 𝔫 c₀ j := yOrbUnrToTame_toGlobal U 𝔫 o j
        have hcongr : ∀ {f g : yOrbUnr U 𝔫 o ⟶ U.G.Y c_q} [IsDominant f] [IsDominant g], f = g →
            dominantFunctionFieldMap f = dominantFunctionFieldMap g := by rintro f _ _ _ rfl; rfl
        have hdom_eq := hcongr hm
        rw [dominantFunctionFieldMap_comp, dominantFunctionFieldMap_comp] at hdom_eq
        exact ConcreteCategory.congr_hom hdom_eq y
      dsimp only [L_K, R_K]
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        hdom_sq, yOrbUnrQExpO_toGlobal, yOrbμFunctionFieldEquiv_comp_toMinCompact,
        ← formalQSeriesFracOfLe_comm_mapFrac hM₁ U.S.toUnr_injective,
        twistedQExp_comp_kAugToTwistedField U hg 𝔫 c₀ j td hM₁ hM₀,
        formalQSeriesFracOfLe_comm_mapFrac hM₀ U.S.toUnr_injective,
        show rSeries (chartFuncFieldQExp D_Z ((dominantFunctionFieldMap (prY_tame_unr U c_q)).hom y)) =
            rmLevelTorsionLatToSeries (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) U.S.OUnr
              (chartFuncFieldQExp (canonYTameUnrChart U hg c_q)
                ((dominantFunctionFieldMap (prY_tame_unr U c_q)).hom y)) from rfl,
        canonYTameUnrChart_qExp_Y_glob U hg c_q y]
      congr 1
      let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c_q) (tame_dvd_left U c_q) (tame_dvd_sq U c_q)
      let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c_q) (tame_dvd_left U c_q) (tame_dvd_sq U c_q) U.S
      have heO_inj : Function.Injective eO.symm.toRingHom := eO.symm.injective
      have hι_unr : Function.Injective (eUnr.symm.toRingHom.comp (tameLocalSetupOfSetup U c_q).toUnr) :=
        eUnr.symm.injective.comp (tameLocalSetupOfSetup U c_q).toUnr_injective
      have hcomp_unr : (mapFracFormalQSeriesRing M₀ U.S.toUnr_injective).comp
          (mapFracFormalQSeriesRing M₀ heO_inj) =
          mapFracFormalQSeriesRing M₀ hι_unr := by
        rw [mapFracFormalQSeriesRing_comp]; congr 1
        apply RingHom.ext; intro a; rw [RingHom.comp_apply]
        have h := RingHom.congr_fun (oUnrEquivOfDvd_toUnr (tame_not_dvd_D U c_q)
          (tame_dvd_left U c_q) (tame_dvd_sq U c_q) U.S) (eO.symm a)
        rw [RingHom.comp_apply, RingHom.comp_apply] at h
        exact eUnr.injective (by
          change eUnr (U.S.toUnr (eO.symm a)) = eUnr (eUnr.symm ((tameLocalSetupOfSetup U c_q).toUnr a))
          rw [eUnr.apply_symm_apply]
          exact h.trans (congrArg (tameLocalSetupOfSetup U c_q).toUnr (eO.apply_symm_apply a)))
      exact (RingHom.congr_fun hcomp_unr _).trans
        (rmLevelTorsionLatToSeries_comp_fracToLat (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) hι_unr _).symm
    · change L_K (((Y_tame_unr U c_q).germToFunctionField W').hom (toOpenO (sY_tame_unr U c_q) W' r)) =
        R_K (((Y_tame_unr U c_q).germToFunctionField W').hom (toOpenO (sY_tame_unr U c_q) W' r))
      rw [germ_toOpenO_eq_toStalkO (sY_tame_unr U c_q) W' hW'_mem r]
      have hdom_const : (dominantFunctionFieldMap (yOrbUnrToTame U 𝔫 o j)).hom
            (toStalkO (sY_tame_unr U c_q) (genericPoint (Y_tame_unr U c_q)) r) =
          toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r := by
        let _ : Nonempty (yOrbUnr U 𝔫 o) := inferInstance
        rw [← germ_toOpenO_eq_toStalkO (sY_tame_unr U c_q) ⊤ trivial r,
          ← germ_toOpenO_eq_toStalkO (yOrbUnrBase U 𝔫 o) ⊤ trivial r]
        have h1 := ConcreteCategory.congr_hom
          (germToFunctionField_comp_dominantFunctionFieldMap (yOrbUnrToTame U 𝔫 o j) ⊤)
          (toOpenO (sY_tame_unr U c_q) ⊤ r)
        have h2 : (yOrbUnrToTame U 𝔫 o j).app ⊤ (toOpenO (sY_tame_unr U c_q) ⊤ r) =
            toOpenO (yOrbUnrBase U 𝔫 o) ⊤ r :=
          openBaseRingHom_comp_app (yOrbUnrToTame U 𝔫 o j) (yOrbUnrBase U 𝔫 o)
            (sY_tame_unr U c_q) (yOrbUnrToTame_base U 𝔫 o j) ⊤ r
        exact h1.trans (by rw [ConcreteCategory.comp_apply, h2]; rfl)
      have hR_const : chartFuncFieldQExp D_Z (toStalkO (sY_tame_unr U c_q) (genericPoint (Y_tame_unr U c_q)) r) =
          algebraMap D_Z.T _ (FormalRingQ0Lat.constHom U.S.OUnr r) := by
        let _ : Nonempty D_Z.W := ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
        rw [← germ_toOpenO_eq_toStalkO (sY_tame_unr U c_q) D_Z.W
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem D_Z.W) r,
          chartFuncFieldQExp_germ D_Z]
        exact congrArg (algebraMap D_Z.T _) (D_Z.hφ_base r)
      dsimp only [L_K, R_K]
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        hdom_const, yOrbUnrQExpO_const, formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_constHom,
        hR_const, hr_alg]
      exact congrArg (algebraMap (FormalQSeries F M_hi U.S.OUnr) _) (formalQSeriesOfLe_constHom hM₀ U.S.OUnr r).symm
  intro _ b
  let _ : Nonempty D_Z.W := ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  have h1 := RingHom.congr_fun hK_eq (((Y_tame_unr U c_q).germToFunctionField D_Z.W).hom b)
  have hgerm : (dominantFunctionFieldMap (yOrbUnrToTame U 𝔫 o j)).hom
        (((Y_tame_unr U c_q).germToFunctionField D_Z.W).hom b) =
      ((yOrbUnr U 𝔫 o).germToFunctionField (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W)).hom
        ((yOrbUnrToTame U 𝔫 o j).app D_Z.W b) :=
    ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap (yOrbUnrToTame U 𝔫 o j) D_Z.W) b
  dsimp only [L_K, R_K] at h1
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    hgerm, chartFuncFieldQExp_germ D_Z b, hr_alg] at h1
  exact h1

end YOrbUnrStdCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
