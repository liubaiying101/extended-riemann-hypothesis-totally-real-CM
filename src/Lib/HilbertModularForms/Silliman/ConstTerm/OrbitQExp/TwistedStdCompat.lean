module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-!
# Global Standard-`∞` Compatibility on `OrbitTwistedField` (`TwistedStdCompat`)

Proves `twistedQExp_comp_kAugToTwistedField`: at the standard `∞`-cusp
`g = (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹`, `td.qExpO ∘ kAugToTwistedField` matches
`(canonYTamePkgCuspData U hg c_q).dQ.qExpK` inside any common superlattice `M_hi`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsLocalRing Limits NumberField Over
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
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section TwistedStdCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- At the standard `∞`-cusp `g = (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹`, `td.qExpO ∘ kAugToTwistedField`
matches `(canonYTamePkgCuspData U hg c_q).dQ.qExpK` inside any common superlattice `M_hi`. -/
theorem twistedQExp_comp_kAugToTwistedField
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    {cp : OrbitCuspParams U.G 𝔫 c₀ (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹}
    (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁ : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    (hM₀ : (rmLevelTorsionQLattice (P.t (orbitClass 𝔫 c₀ j.2)) (U.G.he (orbitClass 𝔫 c₀ j.2))
      odd_one (U.G.hr (orbitClass 𝔫 c₀ j.2)) (U.G.i (orbitClass 𝔫 c₀ j.2)) :
      FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi) :
    let c_q := orbitClass 𝔫 c₀ j.2
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (OGlob (tameMT U c_q) U.G.M_glob m_aux) :=
      isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c_q)
    letI : IsNoetherianRing (OGlob (tameMT U c_q) U.G.M_glob m_aux) :=
      isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c_q)
    letI : AlgebraicGeometry.IsIntegral (U.G.C_aug c_q).scheme.left := isIntegral_C_aug_glob U.G c_q
    letI : AlgebraicGeometry.IsIntegral (tameGlobalSetupOfSetup U c_q).C_aug.scheme.left :=
      isIntegral_rmAugLevelClosure (tameGlobalSetupOfSetup U c_q).X (tameGlobalSetupOfSetup U c_q).C_aug
    letI : IsDominant (canonYTameGlobalIso U c_q).eCaug.hom :=
      isDominant_of_iso (canonYTameGlobalIso U c_q).eCaug
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_hi U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (RMLevelTorsionQ0Ring (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q)
      (OGlob (tameMT U c_q) U.G.M_glob m_aux)) := isDomain_formalRingQ0
    letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice (P.t c_q) (U.G.he c_q) odd_one
      (U.G.hr c_q) (U.G.i c_q)) (OGlob (tameMT U c_q) U.G.M_glob m_aux)) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice (P.t c_q) (U.G.he c_q) odd_one
      (U.G.hr c_q) (U.G.i c_q)) U.G.OGlob) := isDomain_formalQSeries
    let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c_q) (tame_dvd_left U c_q) (tame_dvd_sq U c_q)
    ∀ f : (U.G.C_aug c_q).scheme.left.functionField,
      formalQSeriesFracOfLe hM₁ U.G.OGlob (td.qExpO (kAugToTwistedField U.G 𝔫 c₀ j f)) =
        formalQSeriesFracOfLe hM₀ U.G.OGlob
          (mapFracFormalQSeriesRing _ (show Function.Injective eO.symm.toRingHom from eO.symm.injective)
            (rmLevelTorsionFracToSeries (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) _
              ((canonYTamePkgCuspData U hg c_q).dQ.qExpK
                ((dominantFunctionFieldMap (canonYTameGlobalIso U c_q).eCaug.hom).hom f)))) := by
  intro c_q eO
  let g := (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹
  have hg_pos : g ∈ GL2Plus F := inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ j.1 j.2)
  let Gc := tameGlobalSetupOfSetup U c_q
  let iso := canonYTameGlobalIso U c_q
  let cd := canonYTamePkgCuspData U hg c_q
  let M₀ := rmLevelTorsionQLattice (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q)
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsDomain (OGlob (tameMT U c_q) U.G.M_glob m_aux) := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c_q)
  let _ : IsNoetherianRing (OGlob (tameMT U c_q) U.G.M_glob m_aux) := isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c_q)
  let _ : AlgebraicGeometry.IsIntegral (U.G.C_aug c_q).scheme.left := isIntegral_C_aug_glob U.G c_q
  let _ : AlgebraicGeometry.IsIntegral Gc.C_aug.scheme.left := isIntegral_rmAugLevelClosure Gc.X Gc.C_aug
  let _ : AlgebraicGeometry.IsIntegral (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  have _ : IsDominant iso.eCaug.hom := isDominant_of_iso iso.eCaug
  have _ : IsDominant iso.eCaug.inv := isDominant_of_iso iso.eCaug.symm
  have _ : IsDominant (orbitK1MuToAugLevel U.G 𝔫 c₀ j) := isDominant_orbitK1MuToAugLevel U.G 𝔫 c₀ j
  let _ : Algebra U.G.KGlob (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra U.G.KGlob (OrbitEcyc U.G 𝔫) := kGlobAlgOrbitEcyc U.G 𝔫
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi ℂ) := isDomain_formalQSeries
  let _ : IsDomain (RMLevelTorsionQ0Ring (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q)
    (OGlob (tameMT U c_q) U.G.M_glob m_aux)) := isDomain_formalRingQ0
  let _ : IsDomain (FormalQSeries F M₀ (OGlob (tameMT U c_q) U.G.M_glob m_aux)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₀ U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₀ ℂ) := isDomain_formalQSeries
  let W_C := (rmAugLevelSegreBundle Gc.C_aug).opens cd.dQ.b₀
  let _ : Nonempty W_C := cd.dQ.hW_ne
  let _ : Algebra Γ(Gc.C_aug.scheme.left, W_C) Gc.C_aug.scheme.left.functionField :=
    (Gc.C_aug.scheme.left.germToFunctionField W_C).hom.toAlgebra
  have _ : IsFractionRing Γ(Gc.C_aug.scheme.left, W_C) Gc.C_aug.scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen _ W_C cd.dQ.hW_aff
  let U_K1 := orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : Nonempty td.qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.qd.ch.τ₀).left (closedPoint ℂ),
      td.qd.ch.hW_K1_pt trivial⟩⟩
  let _ : Algebra Γ(U_K1, td.qd.ch.W_K1) U_K1.functionField :=
    (U_K1.germToFunctionField td.qd.ch.W_K1).hom.toAlgebra
  have _ : IsFractionRing Γ(U_K1, td.qd.ch.W_K1) U_K1.functionField :=
    functionField_isFractionRing_of_isAffineOpen U_K1 td.qd.ch.W_K1 td.qd.ch.hW_K1_aff
  let ιℂ : CyclotomicField cp.D ℚ →+* ℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  have hιOD : Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) :=
    (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective U.G.OGlob U.G.KGlob)
  have hcomp_L : (mapFracFormalQSeriesRing cp.M_big ιℂ.injective).comp
      (mapFracFormalQSeriesRing cp.M_big hιOD) = mapFracFormalQSeriesRing cp.M_big U.G.hιO := by
    rw [mapFracFormalQSeriesRing_comp]; congr 1
    exact bigCycToComplex_comp_oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div
  have heO_inj : Function.Injective eO.symm.toRingHom := eO.symm.injective
  have hcomp_R : (mapFracFormalQSeriesRing M₀ U.G.hιO).comp
      (mapFracFormalQSeriesRing M₀ heO_inj) = mapFracFormalQSeriesRing M₀ Gc.hιO := by
    rw [mapFracFormalQSeriesRing_comp]; congr 1
    ext a; rw [RingHom.comp_apply]
    have h := RingHom.congr_fun (U.G.hιO_eq.symm ▸ cycAwayComplexHom_comp_cycAwayIsoOfDvd
      (U.G.M_glob * m_aux) (tameD U c_q) (tame_dvd_left U c_q) (tame_dvd_sq U c_q)) (eO.symm a)
    change U.G.ιO (eO.symm a) = Gc.ιO a
    rw [← h]; exact congrArg Gc.ιO (eO.apply_symm_apply a)
  have h_on_WC (x : Γ(Gc.C_aug.scheme.left, W_C)) :
      let f := (dominantFunctionFieldMap iso.eCaug.inv).hom
        ((Gc.C_aug.scheme.left.germToFunctionField W_C).hom x)
      formalQSeriesFracOfLe hM₁ U.G.OGlob (td.qExpO (kAugToTwistedField U.G 𝔫 c₀ j f)) =
        formalQSeriesFracOfLe hM₀ U.G.OGlob
          (mapFracFormalQSeriesRing M₀ heO_inj
            (rmLevelTorsionFracToSeries (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) _
              (cd.dQ.qExpK ((dominantFunctionFieldMap iso.eCaug.hom).hom f)))) := by
    intro f
    apply (mapFracFormalQSeriesRing M_hi U.G.hιO).injective
    have hf_hom : (dominantFunctionFieldMap iso.eCaug.hom).hom f =
        (Gc.C_aug.scheme.left.germToFunctionField W_C).hom x := by
      dsimp only [f]
      rw [← ConcreteCategory.comp_apply, ← dominantFunctionFieldMap_comp,
        show dominantFunctionFieldMap (iso.eCaug.hom ≫ iso.eCaug.inv) =
          dominantFunctionFieldMap (𝟙 Gc.C_aug.scheme.left) by congr 1; exact iso.eCaug.hom_inv_id,
        dominantFunctionFieldMap_id]; rfl
    have hL_eq : mapFracFormalQSeriesRing M_hi U.G.hιO
          (formalQSeriesFracOfLe hM₁ U.G.OGlob (td.qExpO (kAugToTwistedField U.G 𝔫 c₀ j f))) =
        formalQSeriesFracOfLe hM₁ ℂ (mapFracFormalQSeriesRing cp.M_big ιℂ.injective
          (td.qd.qExp ((dominantFunctionFieldMap (orbitK1MuToAugLevel U.G 𝔫 c₀ j)).hom f))) := by
      rw [formalQSeriesFracOfLe_comm_mapFrac hM₁ U.G.hιO]
      congr 1
      rw [← RingHom.congr_fun hcomp_L, RingHom.comp_apply,
        td.hqExpO_fromK1 (kAugToTwistedField U.G 𝔫 c₀ j f) _ rfl]
    have hR_eq : mapFracFormalQSeriesRing M_hi U.G.hιO
          (formalQSeriesFracOfLe hM₀ U.G.OGlob (mapFracFormalQSeriesRing M₀ heO_inj
            (rmLevelTorsionFracToSeries (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) _
              (cd.dQ.qExpK ((dominantFunctionFieldMap iso.eCaug.hom).hom f))))) =
        formalQSeriesFracOfLe hM₀ ℂ (mapFracFormalQSeriesRing M₀ Gc.hιO
          (rmLevelTorsionFracToSeries (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) _
            (cd.dQ.qExpK ((Gc.C_aug.scheme.left.germToFunctionField W_C).hom x)))) := by
      rw [hf_hom, formalQSeriesFracOfLe_comm_mapFrac hM₀ U.G.hιO, ← RingHom.congr_fun hcomp_R]; rfl
    rw [hL_eq, hR_eq]
    obtain ⟨N_x, D_x, hDx_ne, hq_x, fNx, fDx, hNx_c, hDx_c, hx_ev⟩ := cd.dQ.hqExpK_eval x
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ(U_K1, td.qd.ch.W_K1))
      ((dominantFunctionFieldMap (orbitK1MuToAugLevel U.G 𝔫 c₀ j)).hom f)
    obtain ⟨N_a, D_a, hDa_ne, -, -, hq_a, fNa, fDa, hNa_c, hDa_c, ha_ev⟩ := td.qd.hqExp_eval_W a
    obtain ⟨N_b, D_b, hDb_ne, -, -, hq_b, fNb, fDb, hNb_c, hDb_c, hb_ev⟩ := td.qd.hqExp_eval_W b
    have hNb_ne : N_b ≠ 0 := fun h0 ↦ by
      have hb_ne : ((U_K1.germToFunctionField td.qd.ch.W_K1).hom b) ≠ 0 :=
        (map_ne_zero_iff _ (U_K1.germToFunctionField_injective td.qd.ch.W_K1)).mpr (nonZeroDivisors.ne_zero hb)
      have hqb0 : td.qd.qExp ((U_K1.germToFunctionField td.qd.ch.W_K1).hom b) = 0 := by
        rw [hq_b, h0, map_zero, zero_div]
      exact hb_ne (td.qd.qExp.injective (hqb0.trans (map_zero td.qd.qExp).symm))
    let W_U : (U.G.C_aug c_q).scheme.left.Opens := iso.eCaug.inv ⁻¹ᵁ W_C
    let x_U : Γ((U.G.C_aug c_q).scheme.left, W_U) := iso.eCaug.inv.app W_C x
    have hW_U_ne : Nonempty W_U := ⟨⟨iso.eCaug.hom cd.dQ.hW_ne.some.1, by
      show iso.eCaug.inv (iso.eCaug.hom cd.dQ.hW_ne.some.1) ∈ W_C
      rw [← Scheme.Hom.comp_apply, iso.eCaug.hom_inv_id]; exact cd.dQ.hW_ne.some.2⟩⟩
    have hf_germ : f = ((U.G.C_aug c_q).scheme.left.germToFunctionField W_U).hom x_U :=
      ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap iso.eCaug.inv W_C) x
    let V : U_K1.Opens := td.qd.ch.W_K1 ⊓ (orbitK1MuToAugLevel U.G 𝔫 c₀ j ⁻¹ᵁ W_U)
    have hV_ne : Nonempty V := by
      have h1 : genericPoint U_K1 ∈ td.qd.ch.W_K1 := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
      have h2 : genericPoint U_K1 ∈ orbitK1MuToAugLevel U.G 𝔫 c₀ j ⁻¹ᵁ W_U := by
        show orbitK1MuToAugLevel U.G 𝔫 c₀ j (genericPoint U_K1) ∈ W_U
        rw [genericPoint_map_of_isDominant (orbitK1MuToAugLevel U.G 𝔫 c₀ j)]
        exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W_U
      exact ⟨⟨genericPoint U_K1, h1, h2⟩⟩
    have hsec_eq : U_K1.presheaf.map (homOfLE (show V ≤ td.qd.ch.W_K1 from inf_le_left)).op a =
        U_K1.presheaf.map (homOfLE (show V ≤ td.qd.ch.W_K1 from inf_le_left)).op b *
          (orbitK1MuToAugLevel U.G 𝔫 c₀ j).appLE W_U V inf_le_right x_U := by
      apply U_K1.germToFunctionField_injective V; rw [map_mul]
      have hres (s : Γ(U_K1, td.qd.ch.W_K1)) :
          (U_K1.germToFunctionField V).hom (U_K1.presheaf.map (homOfLE inf_le_left).op s) =
            (U_K1.germToFunctionField td.qd.ch.W_K1).hom s :=
        ConcreteCategory.congr_hom (U_K1.presheaf.germ_res (homOfLE inf_le_left) (genericPoint U_K1)
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)) s
      have happ : (U_K1.germToFunctionField V).hom ((orbitK1MuToAugLevel U.G 𝔫 c₀ j).appLE W_U V inf_le_right x_U) =
          (dominantFunctionFieldMap (orbitK1MuToAugLevel U.G 𝔫 c₀ j)).hom f := by
        rw [hf_germ]
        exact (ConcreteCategory.congr_hom (U_K1.presheaf.germ_res (homOfLE inf_le_right) (genericPoint U_K1)
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)) _).trans
          (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap _ W_U).symm x_U)
      rw [hres, hres, happ, ← hab]
      exact (mul_div_cancel₀ _ ((map_ne_zero_iff _ (U_K1.germToFunctionField_injective td.qd.ch.W_K1)).mpr
        (nonZeroDivisors.ne_zero hb))).symm
    obtain ⟨τ', hτ'_V⟩ := DenseRange.exists_mem_open (orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).isSeparatingFamily.2
      V.isOpen ⟨hV_ne.some.1, hV_ne.some.2⟩
    let τ₀ : HilbertHalfSpace F := g⁻¹ • τ'
    have hgτ₀ : g • τ₀ = τ' := by dsimp only [τ₀]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
    have hpt_comp (τ : HilbertHalfSpace F) :
        ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫ orbitK1MuToAugLevel U.G 𝔫 c₀ j =
          ((U.G.C_aug c_q).point τ).left := by
      dsimp only [orbitK1MuToAugLevel]
      rw [← Category.assoc, ← Over.comp_left, New.Variety.ReducedClosure.point_comp_proj]
      change (U.G.X c_q).ηU (orbitElem U.G 𝔫 c₀ j.1 j.2 • (g • τ)) ≫
        rmAugGraphSection (U.G.X c_q) (U.G.C_aug c_q) = _
      rw [← gl2_mul_smul, show orbitElem U.G 𝔫 c₀ j.1 j.2 * g = 1 from mul_inv_cancel _, one_smul,
        rmAugGraphSection_comp_ηU]
    have hpt_iso (τ : HilbertHalfSpace F) :
        ((U.G.C_aug c_q).point τ).left ≫ iso.eCaug.inv = (Gc.C_aug.point τ).left := by
      change rcPointLeft (U.G.C_aug c_q) τ ≫ iso.eCaug.inv = rcPointLeft Gc.C_aug τ
      rw [← iso.heCaug_pt τ, Category.assoc, iso.eCaug.hom_inv_id, Category.comp_id]
    have hτ₀_K1 : LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ₀)).left td.qd.ch.W_K1 := fun z _ ↦ by
      have hz : z = closedPoint ℂ := Subsingleton.elim (α := Spec (.of ℂ)) z (closedPoint ℂ)
      rw [hz, hgτ₀]; exact hτ'_V.1
    have hτ₀_WC : LandsIn (Gc.C_aug.point τ₀).left W_C := fun z _ ↦ by
      have hz : z = closedPoint ℂ := Subsingleton.elim (α := Spec (.of ℂ)) z (closedPoint ℂ)
      rw [hz]; show (Gc.C_aug.point τ₀).left (closedPoint ℂ) ∈ W_C
      rw [← hpt_iso τ₀, ← hpt_comp τ₀, hgτ₀]
      exact hτ'_V.2
    let lift1 (q : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) : FormalQSeries F M_hi ℂ :=
      formalQSeriesOfLe hM₁ ℂ (TateCuspData.mapFormalQSeries ιℂ q)
    let lift0 (q : RMLevelTorsionQ0Ring (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q)
        (OGlob (tameMT U c_q) U.G.M_glob m_aux)) : FormalQSeries F M_hi ℂ :=
      formalQSeriesOfLe hM₀ ℂ (TateCuspData.mapFormalQSeries Gc.ιO q.1)
    have hdiff_zero : lift1 N_a * lift1 D_b * lift0 D_x - lift1 D_a * lift1 N_b * lift0 N_x = 0 := by
      have hconv : IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ)
          (lift1 N_a * lift1 D_b * lift0 D_x - lift1 D_a * lift1 N_b * lift0 N_x))
          (fun τ ↦ fNa τ * fDb τ * fDx τ - fDa τ * fNb τ * fNx τ) := by
        rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ)
            (lift1 N_a * lift1 D_b * lift0 D_x - lift1 D_a * lift1 N_b * lift0 N_x) =
            lift1 N_a * lift1 D_b * lift0 D_x - lift1 D_a * lift1 N_b * lift0 N_x from
          FormalQSeries.ext (funext fun _ ↦ rfl)]
        exact (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul
            (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ hNa_c)
            (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ hDb_c))
            (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₀ hDx_c)).sub
          (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul
            (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ hDa_c)
            (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ hNb_c))
            (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₀ hNx_c))
      refine formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective hconv (τ₀ := τ₀) ?_
      filter_upwards [landsIn_orbitK1_g_nhd td.qd.ch hg_pos τ₀ hτ₀_K1,
        landsIn_segreOpens_nhd Gc.C_aug cd.dQ.b₀ τ₀ hτ₀_WC] with z h1 h2
      set τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hV_l : LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left V := fun pt _ ↦
        ⟨h1 trivial, by
          show iso.eCaug.inv (orbitK1MuToAugLevel U.G 𝔫 c₀ j
            (((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left pt)) ∈ W_C
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc,
            hpt_comp τ, hpt_iso τ]; exact h2 trivial⟩
      have hres_ev (s : Γ(U_K1, td.qd.ch.W_K1)) :
          ofSection (U_K1.presheaf.map (homOfLE (show V ≤ td.qd.ch.W_K1 from inf_le_left)).op s) (.of ℂ)
              ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left =
            ofSection s (.of ℂ) ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left :=
        (show Scheme.Hom.appLE (𝟙 U_K1) td.qd.ch.W_K1 V (show V ≤ (𝟙 U_K1) ⁻¹ᵁ td.qd.ch.W_K1 from inf_le_left) s =
            U_K1.presheaf.map (homOfLE (show V ≤ td.qd.ch.W_K1 from inf_le_left)).op s from
          by rw [Scheme.Hom.appLE]; exact ConcreteCategory.congr_hom (Category.id_comp _) s) ▸
          ofSection_appLE (𝟙 U_K1) (show V ≤ (𝟙 U_K1) ⁻¹ᵁ td.qd.ch.W_K1 from inf_le_left) s hV_l
      have hmul_ev : ofSection a (.of ℂ) ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left =
          ofSection b (.of ℂ) ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left *
            ofSection x (.of ℂ) (Gc.C_aug.point τ).left := by
        have h1' := congrArg (evalAtComplexPoint ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left hV_l) hsec_eq
        rw [map_mul] at h1'
        change ofSection (U_K1.presheaf.map (homOfLE inf_le_left).op a) (.of ℂ) _ =
          ofSection (U_K1.presheaf.map (homOfLE inf_le_left).op b) (.of ℂ) _ *
            ofSection ((orbitK1MuToAugLevel U.G 𝔫 c₀ j).appLE W_U V inf_le_right x_U) (.of ℂ) _ at h1'
        rw [hres_ev, hres_ev, ofSection_appLE _ inf_le_right x_U hV_l, hpt_comp τ] at h1'
        have hx_ev_iso : ofSection x_U (.of ℂ) ((U.G.C_aug c_q).point τ).left =
            ofSection x (.of ℂ) (Gc.C_aug.point τ).left := by
          have hWU_l : LandsIn ((U.G.C_aug c_q).point τ).left W_U := fun pt _ ↦ by
            show iso.eCaug.inv (((U.G.C_aug c_q).point τ).left pt) ∈ W_C
            rw [← Scheme.Hom.comp_apply, hpt_iso τ]; exact h2 trivial
          have hxU_eq : iso.eCaug.inv.appLE W_C W_U le_rfl x = x_U := by
            change (iso.eCaug.inv.app W_C ≫ (U.G.C_aug c_q).scheme.left.presheaf.map (𝟙 _)) x = x_U
            rw [CategoryTheory.Functor.map_id, Category.comp_id]
          exact (hxU_eq ▸ ofSection_appLE iso.eCaug.inv le_rfl x hWU_l).trans (by rw [hpt_iso τ])
        rwa [hx_ev_iso] at h1'
      rw [(ha_ev τ h1).2, (hb_ev τ h1).2, (hx_ev τ h2).2]
      linear_combination (fDa τ * fDb τ * fDx τ) * hmul_ev
    have hDa_neC : algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ)) (lift1 D_a) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hDa_ne <|
        mapFormalQSeries_injective ιℂ.injective ((formalQSeriesOfLe_inj hM₁ ℂ (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    have hDb_neC : algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ)) (lift1 D_b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hDb_ne <|
        mapFormalQSeries_injective ιℂ.injective ((formalQSeriesOfLe_inj hM₁ ℂ (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    have hNb_neC : algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ)) (lift1 N_b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hNb_ne <|
        mapFormalQSeries_injective ιℂ.injective ((formalQSeriesOfLe_inj hM₁ ℂ (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    have hDx_neC : algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ)) (lift0 D_x) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hDx_ne <| Subtype.ext <|
        mapFormalQSeries_injective Gc.hιO ((formalQSeriesOfLe_inj hM₀ ℂ (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    change (U_K1.germToFunctionField td.qd.ch.W_K1).hom a /
      (U_K1.germToFunctionField td.qd.ch.W_K1).hom b = _ at hab
    rw [← hab, map_div₀, map_div₀, map_div₀, hq_a, hq_b, hq_x]
    dsimp only [M₀, rmLevelTorsionFracToSeries]
    simp only [IsFractionRing.lift_algebraMap, RingHom.comp_apply, map_div₀,
      mapFracFormalQSeriesRing_algebraMap, formalQSeriesFracOfLe_algebraMap]
    rw [formalQSeriesFracOfLe_algebraMap hM₀ ℂ, formalQSeriesFracOfLe_algebraMap hM₀ ℂ]
    change (algebraMap _ _ (lift1 N_a) / algebraMap _ _ (lift1 D_a)) /
        (algebraMap _ _ (lift1 N_b) / algebraMap _ _ (lift1 D_b)) =
      algebraMap _ _ (lift0 N_x) / algebraMap _ _ (lift0 D_x)
    have hrel := congrArg (algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ)))
      (sub_eq_zero.mp hdiff_zero)
    simp only [map_mul] at hrel
    field_simp [hDa_neC, hDb_neC, hNb_neC, hDx_neC]
    linear_combination hrel
  intro f
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(Gc.C_aug.scheme.left, W_C))
    ((dominantFunctionFieldMap iso.eCaug.hom).hom f)
  have hf_eq : f = (dominantFunctionFieldMap iso.eCaug.inv).hom
      ((Gc.C_aug.scheme.left.germToFunctionField W_C).hom a) /
      (dominantFunctionFieldMap iso.eCaug.inv).hom
      ((Gc.C_aug.scheme.left.germToFunctionField W_C).hom b) := by
    change (Gc.C_aug.scheme.left.germToFunctionField W_C).hom a /
      (Gc.C_aug.scheme.left.germToFunctionField W_C).hom b = _ at hab
    rw [← map_div₀, hab, ← ConcreteCategory.comp_apply, ← dominantFunctionFieldMap_comp,
      show dominantFunctionFieldMap (iso.eCaug.inv ≫ iso.eCaug.hom) =
        dominantFunctionFieldMap (𝟙 (U.G.C_aug c_q).scheme.left) by congr 1; exact iso.eCaug.inv_hom_id,
      dominantFunctionFieldMap_id]; rfl
  rw [hf_eq, map_div₀, map_div₀, map_div₀, map_div₀, map_div₀, map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (h_on_WC a) (h_on_WC b)

end TwistedStdCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
