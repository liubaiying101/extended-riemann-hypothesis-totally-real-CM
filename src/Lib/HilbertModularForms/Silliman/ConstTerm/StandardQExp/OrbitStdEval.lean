module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.OrbitCompEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLocCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherHelpers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Cleared-Denominator Complex Evaluation on `yOrbUnr` (`OrbitStdEval`)

Proves `yOrbUnr_open_cleared_denom` for any section `f ∈ Γ(yOrbUnr U 𝔫 o, W)` on a nonempty open `W`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section OrbitEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma yOrbμ_sec_cleared_denom (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} (hg_pos : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (U_Z : (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)).Opens) [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (s_μ : Γ(yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o), yOrbToBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o) ⁻¹ᵁ U_Z)) :
    let c₀ := orbitBaseClass 𝔫 o
    let W_Z := yOrbToBaseμ U.G 𝔫 c₀ ⁻¹ᵁ U_Z
    let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_Z
    haveI : Nonempty W_unr := by
      let _ := isIntegral_yOrbUnr U 𝔫 o
      let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
        @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
      let _ := isIntegral_yOrbμ U.G 𝔫 c₀
      have _ := isDominant_yOrbUnrToGlobal U 𝔫 o
      exact ⟨⟨genericPoint (yOrbUnr U 𝔫 o), by
        change yOrbUnrToGlobal U 𝔫 o (genericPoint _) ∈ W_Z
        rw [genericPoint_map_of_isDominant]; exact genericPoint_mem_yOrbToBaseμ_preimage U.G 𝔫 c₀ U_Z⟩⟩
    YOrbUnrClearedDenomPred U 𝔫 o td φO hφO U_Z W_unr ((yOrbUnrToGlobal U 𝔫 o).app W_Z s_μ) := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme U.G 𝔫 c₀) := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
  let _ : AlgebraicGeometry.IsIntegral (orbitK1μ U.G 𝔫 c₀) :=
    isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  have _ : IsDominant (yOrbToBaseμ U.G 𝔫 c₀) := isDominant_yOrbToBaseμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let W_Z := yOrbToBaseμ U.G 𝔫 c₀ ⁻¹ᵁ U_Z
  let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_Z
  have _ : Nonempty W_Z := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), genericPoint_mem_yOrbToBaseμ_preimage U.G 𝔫 c₀ U_Z⟩⟩
  have _ : Nonempty W_unr := ⟨⟨genericPoint (yOrbUnr U 𝔫 o), by
    change yOrbUnrToGlobal U 𝔫 o (genericPoint _) ∈ W_Z
    rw [genericPoint_map_of_isDominant]; exact genericPoint_mem_yOrbToBaseμ_preimage U.G 𝔫 c₀ U_Z⟩⟩
  let W_K1 := td.qd.ch.W_K1
  have _ : Nonempty W_K1 := ⟨⟨orbitK1Pt U.G 𝔫 c₀ td.qd.ch.τ₀ (closedPoint ℂ), td.qd.ch.hW_K1_pt trivial⟩⟩
  let x_L := yOrbSecToL U.G 𝔫 c₀ U_Z s_μ
  obtain ⟨d, hd, N, D, hD, fN, fD, hcN, hcD, hq, hev⟩ :=
    orbitCompQExp_cleared_denom U.G 𝔫 c₀ td.qd (orbitTwistedValHom U.G 𝔫 c₀ x_L)
  refine ⟨N, D, hD, ?_, fN, fD, hcN, hcD, fun τ hτW hτZ hτU ↦ ?_⟩
  · have hgerm : ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom ((yOrbUnrToGlobal U 𝔫 o).app W_Z s_μ) =
        (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
          (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_Z).hom s_μ) :=
      (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap
        (yOrbUnrToGlobal U 𝔫 o) W_Z) s_μ).symm
    have hL_eq : yOrbμFunctionFieldEquiv U.G 𝔫 c₀
        (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_Z).hom s_μ) = x_L :=
      yOrbμFunctionFieldEquiv_eq_yOrbFuncFieldToL U.G 𝔫 c₀ _
    rw [hgerm, yOrbUnrQExpO_toGlobal, hL_eq]
    let ιℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
    have hφ_inj := oUnr_hom_injective U φO
    have hιOD : Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) :=
      (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective U.G.OGlob U.G.KGlob)
    have h1 := RingHom.congr_fun (mapFracFormalQSeriesRing_comp cp.M_big U.S.toUnr_injective hφ_inj)
      (td.qExpO x_L)
    have h2 := RingHom.congr_fun (mapFracFormalQSeriesRing_comp cp.M_big hιOD ιℂ.injective)
      (td.qExpO x_L)
    rw [RingHom.comp_apply] at h1 h2
    rw [h1, mapFrac_congr cp.M_big (f₁ := φO.comp U.S.toUnr)
      (f₂ := ιℂ.comp (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div))
      (hφ_inj.comp U.S.toUnr_injective) (ιℂ.injective.comp hιOD)
      (hφO.trans (bigCycToComplex_comp_oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).symm),
      ← h2, td.hqExpO_comp x_L]
    exact hq
  · have hpt : PointFn.ofSection ((yOrbUnrToGlobal U 𝔫 o).app W_Z s_μ) (.of ℂ)
        (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) =
        PointFn.ofSection s_μ (.of ℂ) (yOrbComplexPt U.G 𝔫 c₀ (g • τ)) := by
      rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE (yOrbUnrToGlobal U 𝔫 o) le_rfl s_μ hτU,
        yOrbUnrComplexPt_toGlobal]
    rw [hpt, ofSection_yOrbComplexPt U.G 𝔫 c₀ hU_Z hτZ s_μ]
    let pV := (orbitK1ToBase U.G 𝔫 c₀ (muLine P 𝔫)).left
    have hmem : orbitK1Pt U.G 𝔫 c₀ (g • τ) specCPt ∈ W_K1 ⊓ pV ⁻¹ᵁ U_Z :=
      ⟨landsIn_iff_mem.mp hτW, landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage U.G 𝔫 c₀ U_Z hτZ)⟩
    obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset hmem
    have hUV_W : U_V ≤ W_K1 := hUV.trans inf_le_left
    have hUV_Z : U_V ≤ pV ⁻¹ᵁ U_Z := hUV.trans inf_le_right
    have _ : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
    have hτV : LandsIn (orbitK1Pt U.G 𝔫 c₀ (g • τ)) U_V := landsIn_iff_mem.mpr hτV_mem
    change fD τ * yOrbSecEval U.G 𝔫 c₀ U_Z hU_Z s_μ (g • τ) hτZ = fN τ
    rw [yOrbSecEval_eq_local U.G 𝔫 c₀ U_Z hU_Z U_V hU_V hUV_Z s_μ hτV hτZ]
    set ex := exists_yOrbSecEval_local U.G 𝔫 c₀ U_Z hU_Z U_V hU_V hUV_Z s_μ
    let d_res : Γ(orbitK1μ U.G 𝔫 c₀, U_V) := (orbitK1μ U.G 𝔫 c₀).presheaf.map (homOfLE hUV_W).op d
    have hd_res : d_res ≠ 0 := fun h0 ↦ hd ((orbitK1μ U.G 𝔫 c₀).germToFunctionField_injective W_K1 (by
      have hg := TopCat.Presheaf.germ_res_apply (orbitK1μ U.G 𝔫 c₀).presheaf (homOfLE hUV_W)
        (genericPoint (orbitK1μ U.G 𝔫 c₀)) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_V) d
      change ((orbitK1μ U.G 𝔫 c₀).germToFunctionField U_V).hom d_res =
        ((orbitK1μ U.G 𝔫 c₀).germToFunctionField W_K1).hom d at hg
      rw [← hg, h0, map_zero, map_zero]))
    have hd_prod : d_res * ex.choose_spec.2.choose ≠ 0 := mul_ne_zero hd_res ex.choose_spec.2.choose_spec.1
    let Ω' := orbitK1HalfSpaceDomain U.G 𝔫 c₀ U_V
    have hΩ'_sub : Ω' ⊆ halfSpaceSet F := fun _ hz ↦ hz.1
    let f₁ : (InfinitePlace F → ℂ) → ℂ := fun z ↦
      fD (g⁻¹ • fun w ↦ UpperHalfPlane.ofComplex (z w)) * ex.choose z
    let f₂ : (InfinitePlace F → ℂ) → ℂ := fun z ↦
      fN (g⁻¹ • fun w ↦ UpperHalfPlane.ofComplex (z w))
    have hf₁ : ContinuousOn f₁ Ω' :=
      ((continuousOn_comp_mobius hcD (inv_mem hg_pos)).mono hΩ'_sub).mul ex.choose_spec.1.continuousOn
    have hf₂ : ContinuousOn f₂ Ω' :=
      (continuousOn_comp_mobius hcN (inv_mem hg_pos)).mono hΩ'_sub
    let z₀ : InfinitePlace F → ℂ := fun w ↦ ((g • τ) w : ℂ)
    have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = g • τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((g • τ) w).im_pos
    have hinv_g : g⁻¹ • (g • τ) = τ := by rw [← gl2_mul_smul, inv_mul_cancel, one_smul]
    have hres := eqOn_of_eqOn_section_ne_zero U.G 𝔫 c₀ U_V hU_V hd_prod
      (isOpen_orbitK1HalfSpaceDomain U.G 𝔫 c₀ U_V) Set.Subset.rfl hf₁ hf₂ (fun z hz hdz ↦ by
        let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        have hτ'V : LandsIn (orbitK1Pt U.G 𝔫 c₀ τ') U_V := hz.2
        have hmul : PointFn.ofSection (d_res * ex.choose_spec.2.choose) (.of ℂ) (orbitK1Pt U.G 𝔫 c₀ τ') =
            PointFn.ofSection d_res (.of ℂ) (orbitK1Pt U.G 𝔫 c₀ τ') *
              PointFn.ofSection ex.choose_spec.2.choose (.of ℂ) (orbitK1Pt U.G 𝔫 c₀ τ') := by
          rw [ofSection_eq hτ'V, map_mul, ← ofSection_eq hτ'V, ← ofSection_eq hτ'V]
        rw [hmul] at hdz
        have hd_ne' : PointFn.ofSection d (.of ℂ) (orbitK1Pt U.G 𝔫 c₀ τ') ≠ 0 := by
          rw [← ofSection_map (s := d) (homOfLE hUV_W).op hτ'V]; exact left_ne_zero_of_mul hdz
        have hg_inv : g • (g⁻¹ • τ') = τ' := by rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
        have hτ'W : LandsIn (orbitK1Pt U.G 𝔫 c₀ (g • (g⁻¹ • τ'))) W_K1 := by
          rw [hg_inv]; exact hτ'V.mono hUV_W
        obtain ⟨xA, hxA_inc, hxA_ev⟩ := hev (g⁻¹ • τ') hτ'W (by rwa [hg_inv])
        obtain ⟨xA', hxA'_inc, hxA'_ev⟩ := ex.choose_spec.2.choose_spec.2 τ' hτ'V (right_ne_zero_of_mul hdz)
        have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
          funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
        rw [hz_eq] at hxA'_ev
        have heval_eq : orbitK1LocTensorEval U.G 𝔫 c₀ W_K1 (g • (g⁻¹ • τ')) hτ'W xA =
            orbitK1LocTensorEval U.G 𝔫 c₀ U_V τ' hτ'V xA' := by
          generalize_proofs at xA hxA_inc ⊢
          revert hτ'W xA hxA_inc
          rw [hg_inv]
          intro hτ'W xA hxA_inc _
          exact orbitK1LocTensorEval_eq_of_le U.G 𝔫 c₀ hU_V td.qd.ch.hW_K1_aff hUV_W hτ'V xA xA'
            (hxA_inc.trans hxA'_inc.symm)
        change fD (g⁻¹ • τ') * ex.choose z = fN (g⁻¹ • τ')
        rw [hxA'_ev, ← heval_eq, hxA_ev]) ⟨fun w ↦ ((g • τ) w).im_pos, by rwa [hz₀_of]⟩
    dsimp only [f₁, f₂] at hres
    rw [show (fun w ↦ UpperHalfPlane.ofComplex ((g • τ) w : ℂ)) = g • τ from hz₀_of, hinv_g] at hres
    exact hres

private lemma yOrbUnr_affine_cleared_denom (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} (hg_pos : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (U_Z : (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)).Opens) [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (a : Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbToBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o) ⁻¹ᵁ U_Z))) :
    let c₀ := orbitBaseClass 𝔫 o
    let W_Z := yOrbToBaseμ U.G 𝔫 c₀ ⁻¹ᵁ U_Z
    let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_Z
    haveI : Nonempty W_unr := by
      let _ := isIntegral_yOrbUnr U 𝔫 o
      let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
        @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
      let _ := isIntegral_yOrbμ U.G 𝔫 c₀
      have _ := isDominant_yOrbUnrToGlobal U 𝔫 o
      exact ⟨⟨genericPoint (yOrbUnr U 𝔫 o), by
        change yOrbUnrToGlobal U 𝔫 o (genericPoint _) ∈ W_Z
        rw [genericPoint_map_of_isDominant]; exact genericPoint_mem_yOrbToBaseμ_preimage U.G 𝔫 c₀ U_Z⟩⟩
    YOrbUnrClearedDenomPred U 𝔫 o td φO hφO U_Z W_unr a := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have _ : IsFinite (yOrbToBaseμ U.G 𝔫 c₀) := isFinite_yOrbToBaseμ U.G 𝔫 c₀
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let W_Z := yOrbToBaseμ U.G 𝔫 c₀ ⁻¹ᵁ U_Z
  let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_Z
  have hW_Z_aff : IsAffineOpen W_Z := hU_Z.preimage (yOrbToBaseμ U.G 𝔫 c₀)
  have hη_unr : genericPoint (yOrbUnr U 𝔫 o) ∈ W_unr := by
    change yOrbUnrToGlobal U 𝔫 o (genericPoint _) ∈ W_Z
    rw [genericPoint_map_of_isDominant]; exact genericPoint_mem_yOrbToBaseμ_preimage U.G 𝔫 c₀ U_Z
  have _ : Nonempty W_unr := ⟨⟨_, hη_unr⟩⟩
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, W_unr) :=
    (openBaseRingHom (yOrbUnrBase U 𝔫 o) W_unr).toAlgebra
  have hspan := affinePullback_mem_span_range U.S.toUnr
    (IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 c₀) (gUnr U)) hW_Z_aff a
  have hneK (q : FormalQSeries F cp.M_big ℂ) (hq : q ≠ 0) :
      algebraMap (FormalQSeries F cp.M_big ℂ) (FractionRing (FormalQSeries F cp.M_big ℂ)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  refine Submodule.span_induction (p := fun s _ ↦ YOrbUnrClearedDenomPred U 𝔫 o td φO hφO U_Z W_unr s)
    ?_ ?_ ?_ ?_ hspan
  · rintro _ ⟨s_μ, rfl⟩; exact yOrbμ_sec_cleared_denom U 𝔫 o hg_pos td φO hφO U_Z hU_Z s_μ
  · refine ⟨0, 1, one_ne_zero, by simp, fun _ ↦ 0, fun _ ↦ 1,
      isConvergentQSeries_zero, isConvergentQSeries_one, fun τ _ _ hτU ↦ ?_⟩
    rw [ofSection_eq hτU, map_zero, mul_zero]
  · rintro s₁ s₂ - - ⟨N₁, D₁, hD₁, hq₁, fN₁, fD₁, hcN₁, hcD₁, hev₁⟩
      ⟨N₂, D₂, hD₂, hq₂, fN₂, fD₂, hcN₂, hcD₂, hev₂⟩
    refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, mul_ne_zero hD₁ hD₂, ?_,
      fun τ ↦ fN₁ τ * fD₂ τ + fN₂ τ * fD₁ τ, fun τ ↦ fD₁ τ * fD₂ τ,
      (hasSum_formalQSeries_mul hcN₁ hcD₂).add (hasSum_formalQSeries_mul hcN₂ hcD₁),
      hasSum_formalQSeries_mul hcD₁ hcD₂, fun τ hτW hτZ hτU ↦ ?_⟩
    · rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, hq₁, hq₂,
        div_add_div _ _ (hneK _ hD₁) (hneK _ hD₂),
        ← map_mul, ← map_mul, ← map_add, ← map_mul, mul_comm D₁ N₂]
    · rw [ofSection_eq hτU, map_add, ← ofSection_eq hτU, ← ofSection_eq hτU, mul_add]
      linear_combination fD₂ τ * hev₁ τ hτW hτZ hτU + fD₁ τ * hev₂ τ hτW hτZ hτU
  · rintro r s₁ - ⟨N₁, D₁, hD₁, hq₁, fN₁, fD₁, hcN₁, hcD₁, hev₁⟩
    refine ⟨FormalQSeries.constHom (φO r) * N₁, D₁, hD₁, ?_,
      fun τ ↦ φO r * fN₁ τ, fD₁,
      hasSum_formalQSeries_mul (isConvergentQSeries_constHom (φO r)) hcN₁, hcD₁,
      fun τ hτW hτZ hτU ↦ ?_⟩
    · change mapFracFormalQSeriesRing cp.M_big (oUnr_hom_injective U φO)
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom
            (openBaseRingHom (yOrbUnrBase U 𝔫 o) W_unr r * s₁))) = _
      have hgerm_r : ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom
            (openBaseRingHom (yOrbUnrBase U 𝔫 o) W_unr r) =
          toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r :=
        germ_toOpenO_eq_toStalkO (yOrbUnrBase U 𝔫 o) W_unr hη_unr r
      rw [map_mul, map_mul, map_mul, hgerm_r, yOrbUnrQExpO_const,
        mapFracFormalQSeriesRing_algebraMap, mapFormalQSeries_constHom_eq, hq₁, map_mul,
        mul_div_assoc]
    · change fD₁ τ * PointFn.ofSection (openBaseRingHom (yOrbUnrBase U 𝔫 o) W_unr r * s₁) (.of ℂ) _ = _
      rw [ofSection_eq hτU, map_mul, ← ofSection_eq hτU, ← ofSection_eq hτU]
      have hpt_r : PointFn.ofSection (openBaseRingHom (yOrbUnrBase U 𝔫 o) W_unr r) (.of ℂ)
            (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) = φO r := by
        change PointFn.ofSection ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE le_top).op
            ((yOrbUnrBase U 𝔫 o).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv r))) (.of ℂ) _ = _
        rw [ofSection_map _ (homOfLE le_top).op hτU, ofSection_appTop, yOrbUnrComplexPt_base,
          ofSection_eq (show LandsIn (Spec.map (CommRingCat.ofHom φO)) ⊤ from fun _ _ ↦ trivial)]
        change (((Spec.map (CommRingCat.ofHom φO)).appLE ⊤ ⊤ _ ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom)
          ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv.hom r) = φO r
        rw [show (Spec.map (CommRingCat.ofHom φO)).appLE ⊤ ⊤ _ =
            (Spec.map (CommRingCat.ofHom φO)).appTop from Scheme.Hom.appLE_eq_app _,
          Scheme.ΓSpecIso_naturality]; simp
      rw [hpt_r, ← mul_assoc, mul_comm (fD₁ τ), mul_assoc, hev₁ τ hτW hτZ hτU]

/-- Cleared-denominator complex `q`-series evaluation for ANY section `f ∈ Γ(yOrbUnr U 𝔫 o, W)` on
any nonempty open `W ⊆ yOrbUnr U 𝔫 o`, relative to any nonempty affine open `U_Z ⊆ orbitBaseScheme`. -/
theorem yOrbUnr_open_cleared_denom (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} (hg_pos : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (U_Z : (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)).Opens) [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (W : (yOrbUnr U 𝔫 o).Opens) [Nonempty W] (f : Γ(yOrbUnr U 𝔫 o, W)) :
    YOrbUnrClearedDenomPred U 𝔫 o td φO hφO U_Z W f := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have _ : IsFinite (yOrbToBaseμ U.G 𝔫 c₀) := isFinite_yOrbToBaseμ U.G 𝔫 c₀
  have _ : IsAffineHom (yOrbUnrToGlobal U 𝔫 o) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 c₀) (gUnr U)).flip inferInstance
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let W_Z := yOrbToBaseμ U.G 𝔫 c₀ ⁻¹ᵁ U_Z
  let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_Z
  have hW_unr_aff : IsAffineOpen W_unr := (hU_Z.preimage (yOrbToBaseμ U.G 𝔫 c₀)).preimage _
  have hη_unr : genericPoint (yOrbUnr U 𝔫 o) ∈ W_unr := by
    change yOrbUnrToGlobal U 𝔫 o (genericPoint _) ∈ W_Z
    rw [genericPoint_map_of_isDominant]; exact genericPoint_mem_yOrbToBaseμ_preimage U.G 𝔫 c₀ U_Z
  have _ : Nonempty W_unr := ⟨⟨_, hη_unr⟩⟩
  have _ : IsFractionRing Γ(yOrbUnr U 𝔫 o, W_unr) (yOrbUnr U 𝔫 o).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ W_unr hW_unr_aff
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(yOrbUnr U 𝔫 o, W_unr))
    (((yOrbUnr U 𝔫 o).germToFunctionField W).hom f)
  have hb_ne : ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom b.1 ≠ 0 :=
    (IsLocalization.map_units _ b).ne_zero
  have hf_div : ((yOrbUnr U 𝔫 o).germToFunctionField W).hom f =
      ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom a /
        ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom b.1 :=
    eq_div_of_mul_eq hb_ne hab
  obtain ⟨Na, Da, hDa, hqa, fNa, fDa, hcNa, hcDa, heva⟩ :=
    yOrbUnr_affine_cleared_denom U 𝔫 o hg_pos td φO hφO U_Z hU_Z a
  obtain ⟨Nb, Db, hDb, hqb, fNb, fDb, hcNb, hcDb, hevb⟩ :=
    yOrbUnr_affine_cleared_denom U 𝔫 o hg_pos td φO hφO U_Z hU_Z b.1
  have hNb : Nb ≠ 0 := fun h0 ↦ hb_ne ((yOrbUnrQExpO U 𝔫 o td).injective
    ((mapFracFormalQSeriesRing cp.M_big (oUnr_hom_injective U φO)).injective
      (by rw [hqb, h0, map_zero, zero_div, map_zero, map_zero])))
  have hneK (q : FormalQSeries F cp.M_big ℂ) (hq : q ≠ 0) :
      algebraMap (FormalQSeries F cp.M_big ℂ) (FractionRing (FormalQSeries F cp.M_big ℂ)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  let V := W ⊓ W_unr
  have _ : Nonempty V :=
    ⟨⟨genericPoint (yOrbUnr U 𝔫 o), TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W, hη_unr⟩⟩
  have hsec_eq : (yOrbUnr U 𝔫 o).presheaf.map (homOfLE (inf_le_left : V ≤ W)).op f *
        (yOrbUnr U 𝔫 o).presheaf.map (homOfLE (inf_le_right : V ≤ W_unr)).op b.1 =
      (yOrbUnr U 𝔫 o).presheaf.map (homOfLE (inf_le_right : V ≤ W_unr)).op a := by
    apply (yOrbUnr U 𝔫 o).germToFunctionField_injective V
    rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply]
    exact hab
  refine ⟨Na * Db, Da * Nb, mul_ne_zero hDa hNb, ?_,
    fun τ ↦ fNa τ * fDb τ, fun τ ↦ fDa τ * fNb τ,
    hasSum_formalQSeries_mul hcNa hcDb, hasSum_formalQSeries_mul hcDa hcNb,
    fun τ hτW hτZ hτf ↦ ?_⟩
  · rw [hf_div, map_div₀, map_div₀, hqa, hqb, map_mul, map_mul]
    field_simp [hneK _ hDa, hneK _ hNb, hneK _ hDb]
  · let q_pt := yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)
    have hτU : LandsIn q_pt W_unr := fun w hw ↦ by
      change (q_pt ≫ yOrbUnrToGlobal U 𝔫 o) w ∈ W_Z
      rw [yOrbUnrComplexPt_toGlobal]; exact landsIn_yOrbComplexPt_preimage U.G 𝔫 c₀ hU_Z hτZ hw
    have hτV : LandsIn q_pt V := fun w hw ↦ ⟨hτf hw, hτU hw⟩
    have hrel := congrArg (fun s ↦ PointFn.ofSection s (.of ℂ) q_pt) hsec_eq
    rw [ofSection_eq hτV, map_mul, ← ofSection_eq hτV, ← ofSection_eq hτV,
      ofSection_map _ (homOfLE inf_le_left).op hτV,
      ofSection_map _ (homOfLE inf_le_right).op hτV,
      ofSection_map _ (homOfLE inf_le_right).op hτV] at hrel
    have ha' := heva τ hτW hτZ hτU
    have hb' := hevb τ hτW hτZ hτU
    linear_combination fDa τ * PointFn.ofSection f (.of ℂ) q_pt * hb'.symm +
      fDa τ * fDb τ * hrel + fDb τ * ha'

end OrbitEval

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
