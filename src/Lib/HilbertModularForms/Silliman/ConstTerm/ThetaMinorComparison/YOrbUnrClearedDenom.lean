module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ComplexMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.YOrbMuFracEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitComplexClosure
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitTwistedQExpCompat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Cleared-Denominator Convergent `q`-Series for `yOrbUnr` Sections (`YOrbUnrClearedDenom`)

Defines `yOrbUnrComplexPt`, proves openness of its `LandsIn` locus, and establishes
`exists_yOrbUnr_section_cleared_denom` for any section `s ∈ Γ(yOrbUnr U 𝔫 o, V)` and any
`φO : U.S.OUnr →+* ℂ` extending `U.G.ιO`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField
  NumberField.InfinitePlace TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section YOrbUnrEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Complex point `Spec ℂ ⟶ yOrbUnr U 𝔫 o` lifting `yOrbComplexPt τ` along `φO`. -/
def yOrbUnrComplexPt (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ yOrbUnr U 𝔫 o :=
  Limits.pullback.lift (yOrbComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) τ)
    (Spec.map (CommRingCat.ofHom φO)) (by
      rw [yOrbComplexPt_base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hφO.symm)

lemma yOrbUnrComplexPt_toGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (τ : HilbertHalfSpace F) :
    yOrbUnrComplexPt U 𝔫 o φO hφO τ ≫ yOrbUnrToGlobal U 𝔫 o =
      yOrbComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) τ :=
  Limits.pullback.lift_fst _ _ _

lemma yOrbUnrComplexPt_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (τ : HilbertHalfSpace F) :
    yOrbUnrComplexPt U 𝔫 o φO hφO τ ≫ yOrbUnrBase U 𝔫 o = Spec.map (CommRingCat.ofHom φO) :=
  Limits.pullback.lift_snd _ _ _

lemma isOpen_yOrbUnrComplexPt_landsIn (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (V : (yOrbUnr U 𝔫 o).Opens) :
    IsOpen {z ∈ halfSpaceSet F |
      LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (fun w ↦ UpperHalfPlane.ofComplex (z w))) V} := by
  let c₀ := orbitBaseClass 𝔫 o
  let πC : yOrbComplexScheme U.G 𝔫 o ⟶ yOrbUnr U 𝔫 o :=
    Limits.pullback.lift (yOrbComplexProj U.G 𝔫 o ≫ (yOrbAbelianOpenμ U.G 𝔫 c₀).ι)
      (yOrbComplexBase U.G 𝔫 o ≫ Spec.map (CommRingCat.ofHom φO)) (by
        rw [Category.assoc, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        change yOrbComplexProj U.G 𝔫 o ≫ (yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀ =
          yOrbComplexBase U.G 𝔫 o ≫ Spec.map (CommRingCat.ofHom (φO.comp U.S.toUnr))
        rw [hφO]
        exact ((yOrbComplexClosure U.G 𝔫 o).proj false).w.trans
          ((yOrbComplexClosure U.G 𝔫 o).proj true).w.symm)
  have hfac (τ : HilbertHalfSpace F) :
      yOrbComplexPtC U.G 𝔫 o τ ≫ πC = yOrbUnrComplexPt U 𝔫 o φO hφO τ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, yOrbComplexPtC_proj,
        yOrbAbelianComplexPt_comp_ι, yOrbUnrComplexPt_toGlobal]
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, yOrbComplexPtC_base,
        Category.id_comp, yOrbUnrComplexPt_base]
  rw [isOpen_iff_mem_nhds]; rintro z₀ ⟨hz₀, hL₀⟩
  have hLC : LandsIn (yOrbComplexPtC U.G 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z₀ w))) (πC ⁻¹ᵁ V) :=
    landsIn_preimage.mpr (by rwa [hfac])
  have hev := (holomorphicAt_yOrbComplexPtC U.G 𝔫 o hz₀
    (isRegularOn_ofSection (0 : Γ(yOrbComplexScheme U.G 𝔫 o, πC ⁻¹ᵁ V))) hLC).1
  exact Filter.mem_of_superset (Filter.inter_mem (isOpen_halfSpaceSet.mem_nhds hz₀) hev)
    fun z ⟨hz, hL⟩ ↦ ⟨hz, by rw [← hfac]; exact landsIn_preimage.mp hL⟩

private lemma mapFracFormalQSeriesRing_comp_apply {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [IsDomain R] [IsDomain S] [IsDomain T]
    {f : R →+* S} (hf : Function.Injective f) {g : S →+* T} (hg : Function.Injective g)
    {h : R →+* T} (hh : Function.Injective h) (hcomp : g.comp f = h)
    (x : letI : IsDomain (FormalQSeries F M_q R) := isDomain_formalQSeries
      FractionRing (FormalQSeries F M_q R)) :
    letI : IsDomain (FormalQSeries F M_q R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_q S) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_q T) := isDomain_formalQSeries
    mapFracFormalQSeriesRing M_q hg (mapFracFormalQSeriesRing M_q hf x) =
      mapFracFormalQSeriesRing M_q hh x := by
  let : IsDomain (FormalQSeries F M_q R) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_q S) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_q T) := isDomain_formalQSeries
  have hr : (mapFracFormalQSeriesRing M_q hg).comp (mapFracFormalQSeriesRing M_q hf) =
      mapFracFormalQSeriesRing M_q hh := by
    refine IsLocalization.ringHom_ext (FormalQSeries F M_q R)⁰ ?_
    ext q
    simp only [RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap]
    exact congrArg (algebraMap (FormalQSeries F M_q T) _)
      (by ext μ; change g (f (q.coeff μ)) = h (q.coeff μ); rw [← hcomp]; rfl)
  exact RingHom.congr_fun hr x

lemma irr_of_int (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    IrreducibleSpace X := inferInstance

/-- Cleared-denominator convergent `q`-series representation for any section `s` of `yOrbUnr U 𝔫 o`
on an open `V`, valid on `V ⊓ π⁻¹ U_Z` for any nonempty affine open `U_Z` of `orbitBaseScheme`. -/
theorem exists_yOrbUnr_section_cleared_denom (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) (hφO_inj : Function.Injective φO)
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (U_Z : (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)).Opens) [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (V : (yOrbUnr U 𝔫 o).Opens) [Nonempty V] (s : Γ(yOrbUnr U 𝔫 o, V))
    [AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o)] :
    letI : IrreducibleSpace (yOrbUnr U 𝔫 o) := irr_of_int (yOrbUnr U 𝔫 o)
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    ∃ (N D : FormalQSeries F cp.M_big ℂ) (fN fD : HolomorphicHalfSpaceRing F),
      D ≠ 0 ∧ fD ≠ 0 ∧ IsConvergentQSeries N fN.1 ∧ IsConvergentQSeries D fD.1 ∧
      mapFracFormalQSeriesRing cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField V).hom s)) =
        algebraMap (FormalQSeries F cp.M_big ℂ) (FractionRing (FormalQSeries F cp.M_big ℂ)) N /
          algebraMap (FormalQSeries F cp.M_big ℂ) (FractionRing (FormalQSeries F cp.M_big ℂ)) D ∧
      ∀ τ : HilbertHalfSpace F,
        LandsIn (orbitBasePt U.G 𝔫 (orbitBaseClass 𝔫 o) (g • τ)) U_Z →
        LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) V →
        fN.1 τ = fD.1 τ * ofSection s (.of ℂ) (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) := by
  let c₀ := orbitBaseClass 𝔫 o
  let : IrreducibleSpace (yOrbUnr U 𝔫 o) := irr_of_int (yOrbUnr U 𝔫 o)
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have : IsFinite (yOrbToBaseμ U.G 𝔫 c₀) := isFinite_yOrbToBaseμ U.G 𝔫 c₀
  let : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let W_μ : (yOrbμ U.G 𝔫 c₀).Opens := yOrbToBaseμ U.G 𝔫 c₀ ⁻¹ᵁ U_Z
  have hW_μ : IsAffineOpen W_μ := hU_Z.preimage (yOrbToBaseμ U.G 𝔫 c₀)
  have hημ : genericPoint (yOrbμ U.G 𝔫 c₀) ∈ W_μ := genericPoint_mem_yOrbToBaseμ_preimage U.G 𝔫 c₀ U_Z
  let : Nonempty W_μ := ⟨⟨_, hημ⟩⟩
  let W_u : (yOrbUnr U 𝔫 o).Opens := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_μ
  have hW_u : IsAffineOpen W_u := hW_μ.preimage (yOrbUnrToGlobal U 𝔫 o)
  have hηu : genericPoint (yOrbUnr U 𝔫 o) ∈ W_u := by
    change yOrbUnrToGlobal U 𝔫 o (genericPoint (yOrbUnr U 𝔫 o)) ∈ W_μ
    rwa [genericPoint_map_of_isDominant]
  let : Nonempty W_u := ⟨⟨_, hηu⟩⟩
  have h_aff (r : Γ(yOrbUnr U 𝔫 o, W_u)) :
      ∃ (N D : FormalQSeries F cp.M_big ℂ) (fN fD : HolomorphicHalfSpaceRing F),
        D ≠ 0 ∧ fD ≠ 0 ∧ IsConvergentQSeries N fN.1 ∧ IsConvergentQSeries D fD.1 ∧
        mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom r)) =
          algebraMap _ _ N / algebraMap _ _ D ∧
        ∀ τ : HilbertHalfSpace F, LandsIn (orbitBasePt U.G 𝔫 c₀ (g • τ)) U_Z →
          fN.1 τ = fD.1 τ * ofSection r (.of ℂ) (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) := by
    let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    let : Module U.G.OGlob U.S.OUnr := Algebra.toModule
    let _ := openAlgebraO (yOrbBaseμ U.G 𝔫 c₀) W_μ
    let _ := bcOpenAlgebraO (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_u
    let e_w := pullbackTensorEquivOfIsAffineOpen (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr) hW_μ
    obtain ⟨t, rfl⟩ := e_w.surjective r
    induction t using TensorProduct.inductionOn with
    | add u v hu hv =>
      obtain ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hcN₁, hcD₁, hq₁, he₁⟩ := hu
      obtain ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hcN₂, hcD₂, hq₂, he₂⟩ := hv
      refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, fN₁ * fD₂ + fN₂ * fD₁, fD₁ * fD₂,
        mul_ne_zero hD₁ hD₂, mul_ne_zero hfD₁ hfD₂,
        (hasSum_formalQSeries_mul hcN₁ hcD₂).add (hasSum_formalQSeries_mul hcN₂ hcD₁),
        hasSum_formalQSeries_mul hcD₁ hcD₂, ?_, fun τ hτZ ↦ ?_⟩
      · rw [map_add e_w, RingHom.map_add, RingHom.map_add, RingHom.map_add, hq₁, hq₂,
          div_add_div _ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD₁)
            ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD₂),
          map_add, map_mul, map_mul, map_mul, mul_comm (algebraMap _ _ D₁) (algebraMap _ _ N₂)]
      · have hLu : LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) W_u :=
          landsIn_preimage.mpr (by rw [yOrbUnrComplexPt_toGlobal]
                                   exact landsIn_yOrbComplexPt_preimage U.G 𝔫 c₀ hU_Z hτZ)
        rw [map_add e_w, ofSection_eq hLu, map_add, ← ofSection_eq hLu, ← ofSection_eq hLu]
        change fN₁.1 τ * fD₂.1 τ + fN₂.1 τ * fD₁.1 τ = (fD₁.1 τ * fD₂.1 τ) * (_ + _)
        rw [he₁ τ hτZ, he₂ τ hτZ]; ring
    | tmul b c =>
      have hm : e_w (b ⊗ₜ[U.G.OGlob] c) =
          (yOrbUnrToGlobal U 𝔫 o).app W_μ b * toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_u c :=
        pullbackTensorHom_tmul (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_μ b c
      let xb : OrbitTwistedField U.G 𝔫 c₀ := yOrbSecToL U.G 𝔫 c₀ U_Z b
      obtain ⟨N, D, fN, fD, hD, hfD, hcN, hcD, hq, hu⟩ := td_qExpO_compat U.G 𝔫 c₀ hg td xb
      let gN := (gl2SmulHol hg).symm fN; let gD := (gl2SmulHol hg).symm fD
      have hgD : gD ≠ 0 := (map_ne_zero_iff _ (gl2SmulHol hg).symm.injective).mpr hfD
      have hxb_eq : orbitTwistedToFracℂ U.G 𝔫 c₀ xb =
          algebraMap (HolomorphicHalfSpaceRing F) _ gN / algebraMap _ _ gD := by
        apply (gl2SmulFracℂ hg).injective
        rw [hu, map_div₀, gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap,
          RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      let cH : HolomorphicHalfSpaceRing F := algebraMap ℂ _ (φO c)
      refine ⟨N * FormalQSeries.constHom (φO c), D, fN * cH, fD, hD, hfD,
        hasSum_formalQSeries_mul hcN (isConvergentQSeries_constHom (φO c)), hcD, ?_, fun τ hτZ ↦ ?_⟩
      · have hg_l : ((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom ((yOrbUnrToGlobal U 𝔫 o).app W_μ b) =
            (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
              (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom b) :=
          (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap
            (yOrbUnrToGlobal U 𝔫 o) W_μ) b).symm
        have hg_r : ((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom
              (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_u c) =
            toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) c := by
          change ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE le_top).op ≫
              (yOrbUnr U 𝔫 o).presheaf.germ W_u (genericPoint _) hηu)
              (toGlobalO (yOrbUnrBase U 𝔫 o) c) = _
          rw [(yOrbUnr U 𝔫 o).presheaf.germ_res]; rfl
        rw [hm, map_mul, hg_l, hg_r, map_mul, yOrbUnrQExpO_toGlobal, yOrbUnrQExpO_const, map_mul,
          mapFracFormalQSeriesRing_comp_apply U.S.toUnr_injective hφO_inj U.G.hιO hφO,
          yOrbμFunctionFieldEquiv_eq_yOrbFuncFieldToL,
          show (yOrbFuncFieldToL U.G 𝔫 c₀).hom (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom b) = xb from rfl,
          hq, mapFracFormalQSeriesRing_algebraMap, OrbitQExp.mapFormalQSeries_constHom,
          div_mul_eq_mul_div, ← map_mul]
      · have hLμ : LandsIn (yOrbComplexPt U.G 𝔫 c₀ (g • τ)) W_μ :=
          landsIn_yOrbComplexPt_preimage U.G 𝔫 c₀ hU_Z hτZ
        have hLu : LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) W_u :=
          landsIn_preimage.mpr (by rwa [yOrbUnrComplexPt_toGlobal])
        have hb_ev := orbitTwistedToFracℂ_yOrbSecToL_eval U.G 𝔫 c₀ hU_Z b hgD hxb_eq hτZ
        have hgN_τ : gN.1 (g • τ) = fN.1 τ := congrArg fN.1 (by rw [← gl2_mul_smul, inv_mul_cancel, one_smul])
        have hgD_τ : gD.1 (g • τ) = fD.1 τ := congrArg fD.1 (by rw [← gl2_mul_smul, inv_mul_cancel, one_smul])
        rw [hgN_τ, hgD_τ] at hb_ev
        have hsec_b : ofSection ((yOrbUnrToGlobal U 𝔫 o).app W_μ b) (.of ℂ)
              (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) =
            ofSection b (.of ℂ) (yOrbComplexPt U.G 𝔫 c₀ (g • τ)) := by
          have happ : (yOrbUnrToGlobal U 𝔫 o).app W_μ b =
              (yOrbUnrToGlobal U 𝔫 o).appLE W_μ W_u le_rfl b := by
            rw [Scheme.Hom.appLE,
              show (homOfLE (le_rfl : W_u ≤ yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_μ)).op =
                  𝟙 (Opposite.op W_u) from Subsingleton.elim _ _]
            erw [(yOrbUnr U 𝔫 o).presheaf.map_id, Category.comp_id]
          rw [happ, ofSection_appLE _ le_rfl b hLu, yOrbUnrComplexPt_toGlobal]
        have hsec_c : ofSection (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_u c) (.of ℂ)
              (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) = φO c := by
          change ofSection ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE le_top).op
            ((yOrbUnrBase U 𝔫 o).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv c))) (.of ℂ) _ = φO c
          rw [ofSection_map _ (homOfLE le_top).op hLu, ofSection_eq landsIn_top]
          have hcomp : (yOrbUnrBase U 𝔫 o).appTop ≫ (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)).appTop =
              (Spec.map (CommRingCat.ofHom φO)).appTop := by
            rw [← Scheme.Hom.comp_appTop, yOrbUnrComplexPt_base]
          have h1 := ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv c)
          change (Scheme.ΓSpecIso (.of ℂ)).hom
            (((yOrbUnrBase U 𝔫 o).appTop ≫ (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)).appTop)
              ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv c)) = φO c
          rw [h1, ← ConcreteCategory.comp_apply, Scheme.ΓSpecIso_naturality,
            ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]; rfl
        rw [hm, ofSection_eq hLu, map_mul, ← ofSection_eq hLu, ← ofSection_eq hLu, hsec_b, hsec_c]
        change fN.1 τ * φO c = fD.1 τ * (_ * φO c)
        rw [hb_ev, mul_assoc]
  let : Algebra Γ(yOrbUnr U 𝔫 o, W_u) (yOrbUnr U 𝔫 o).functionField :=
    ((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom.toAlgebra
  have : IsFractionRing Γ(yOrbUnr U 𝔫 o, W_u) (yOrbUnr U 𝔫 o).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ W_u hW_u
  obtain ⟨r₁, r₂, hr₂, hdiv⟩ := IsFractionRing.div_surjective (A := Γ(yOrbUnr U 𝔫 o, W_u))
    (((yOrbUnr U 𝔫 o).germToFunctionField V).hom s)
  obtain ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hcN₁, hcD₁, hq₁, he₁⟩ := h_aff r₁
  obtain ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hcN₂, hcD₂, hq₂, he₂⟩ := h_aff r₂
  have hr₂_germ : ((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom r₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Γ(yOrbUnr U 𝔫 o, W_u) _)).mpr
      (nonZeroDivisors.ne_zero hr₂)
  have hN₂ : N₂ ≠ 0 := fun h0 ↦ by
    have hq0 : mapFracFormalQSeriesRing cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom r₂)) = 0 := by
      rw [hq₂, h0, map_zero, zero_div]
    exact hr₂_germ ((yOrbUnrQExpO U 𝔫 o td).injective
      ((mapFracFormalQSeriesRing cp.M_big hφO_inj).injective (by rw [hq0, map_zero, map_zero])))
  have hfN₂ : fN₂ ≠ 0 := fun h0 ↦
    hN₂ (formalQSeries_eq_zero_of_isConvergentQSeries_zero (by rwa [h0] at hcN₂))
  refine ⟨N₁ * D₂, D₁ * N₂, fN₁ * fD₂, fD₁ * fN₂, mul_ne_zero hD₁ hN₂, mul_ne_zero hfD₁ hfN₂,
    hasSum_formalQSeries_mul hcN₁ hcD₂, hasSum_formalQSeries_mul hcD₁ hcN₂, ?_, fun τ hτZ hτV ↦ ?_⟩
  · rw [← hdiv, map_div₀, map_div₀]
    change mapFracFormalQSeriesRing cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom r₁)) /
      mapFracFormalQSeriesRing cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom r₂)) = _
    rw [hq₁, hq₂, div_div_div_eq, ← map_mul, ← map_mul]
  · have hLu : LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) W_u :=
      landsIn_preimage.mpr (by rw [yOrbUnrComplexPt_toGlobal]
                               exact landsIn_yOrbComplexPt_preimage U.G 𝔫 c₀ hU_Z hτZ)
    let VW : (yOrbUnr U 𝔫 o).Opens := V ⊓ W_u
    have hLVW : LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) VW :=
      landsIn_iff_mem.mpr ⟨landsIn_iff_mem.mp hτV, landsIn_iff_mem.mp hLu⟩
    have : Nonempty VW := ⟨⟨_, landsIn_iff_mem.mp hLVW⟩⟩
    have hres_eq : (yOrbUnr U 𝔫 o).presheaf.map (homOfLE (inf_le_left : VW ≤ V)).op s *
          (yOrbUnr U 𝔫 o).presheaf.map (homOfLE (inf_le_right : VW ≤ W_u)).op r₂ =
        (yOrbUnr U 𝔫 o).presheaf.map (homOfLE (inf_le_right : VW ≤ W_u)).op r₁ := by
      apply (yOrbUnr U 𝔫 o).germToFunctionField_injective VW
      rw [map_mul]
      have h1 : ((yOrbUnr U 𝔫 o).germToFunctionField VW).hom
            ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE (inf_le_left : VW ≤ V)).op s) =
          ((yOrbUnr U 𝔫 o).germToFunctionField V).hom s :=
        ConcreteCategory.congr_hom ((yOrbUnr U 𝔫 o).presheaf.germ_res (homOfLE inf_le_left)
          (genericPoint _) (Scheme.genericPoint_mem VW)) s
      have h2 (x : Γ(yOrbUnr U 𝔫 o, W_u)) : ((yOrbUnr U 𝔫 o).germToFunctionField VW).hom
            ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE (inf_le_right : VW ≤ W_u)).op x) =
          ((yOrbUnr U 𝔫 o).germToFunctionField W_u).hom x :=
        ConcreteCategory.congr_hom ((yOrbUnr U 𝔫 o).presheaf.germ_res (homOfLE inf_le_right)
          (genericPoint _) (Scheme.genericPoint_mem VW)) x
      rw [h1, h2 r₂, h2 r₁, ← hdiv]
      exact div_mul_cancel₀ _ hr₂_germ
    have hpt := congrArg (fun x ↦ ofSection x (.of ℂ) (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ))) hres_eq
    dsimp only at hpt
    rw [ofSection_eq hLVW, map_mul, ← ofSection_eq hLVW, ← ofSection_eq hLVW,
      ofSection_map _ (homOfLE inf_le_left).op hLVW,
      ofSection_map _ (homOfLE inf_le_right).op hLVW,
      ofSection_map _ (homOfLE inf_le_right).op hLVW] at hpt
    change fN₁.1 τ * fD₂.1 τ = (fD₁.1 τ * fN₂.1 τ) * _
    rw [he₁ τ hτZ, he₂ τ hτZ, ← hpt]; ring

end YOrbUnrEval

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
