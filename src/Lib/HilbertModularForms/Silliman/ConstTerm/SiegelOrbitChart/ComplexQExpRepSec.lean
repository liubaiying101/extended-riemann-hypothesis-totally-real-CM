module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartRingHom
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexQExpRepAux
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Unramified Chart-Section Convergent Fractional `q`-Series (`ComplexQExpRepSec`)

Lifts the `yOrbUnr` affine-chart section convergent representation (`unramified_sec_convergentFracRep`)
and generic field/constant-series helpers out of `ComplexQExpRep`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ComplexQExpRepSec

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma mapFormalQSeries_constHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (r : R) :
    TateCuspData.mapFormalQSeries f (FormalQSeries.constHom (F := F) (M := M) r) =
      FormalQSeries.constHom (f r) := by
  classical
  ext ν
  change f (if ν = PosSupport.zero M then r else 0) = if ν = PosSupport.zero M then f r else 0
  split_ifs
  · rfl
  · exact map_zero f

lemma frac_mul_div_eq {K : Type*} [Field K] {n1 d1 n2 d2 z : K}
    (hd1 : d1 ≠ 0) (hn2 : n2 ≠ 0) (hd2 : d2 ≠ 0)
    (hz : z = (n1 / d1) / (n2 / d2)) :
    (d1 * n2) * z = n1 * d2 := by
  rw [hz]
  field_simp

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma mapFracFormalQSeriesRing_congr {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {f g : R →+* S} (hf : Function.Injective f) (hg : Function.Injective g) (h : f = g)
    (x : letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
         FractionRing (FormalQSeries F M R)) :
    letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M S) := isDomain_formalQSeries
    mapFracFormalQSeriesRing (F := F) M hf x = mapFracFormalQSeriesRing (F := F) M hg x := by
  subst h; rfl

private lemma unramified_tmul_convergentFracRep
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    {g_q : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g_q}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (htd_comp :
      letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
      letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
      ∀ x : OrbitTwistedField U.G 𝔫 (orbitBaseClass 𝔫 o),
        mapFracFormalQSeriesRing (f := oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) cp.M_big
          (show Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) from
            (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp
              (IsFractionRing.injective U.G.OGlob U.G.KGlob))
          (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom U.G 𝔫 (orbitBaseClass 𝔫 o) x))
    (φO : U.S.OUnr →+* ℂ) (hφO_inj : Function.Injective φO)
    (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (s₀ : letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
      Γ(yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o), (yOrbAffineChart U 𝔫 o).1))
    (r : U.S.OUnr) :
    let c₀ := orbitBaseClass 𝔫 o
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI := isIntegral_yOrbμ U.G 𝔫 c₀
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    let W_μ := (yOrbAffineChart U 𝔫 o).1
    let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_μ
    letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    letI : Nonempty W_unr := ⟨⟨genericPoint (yOrbUnr U 𝔫 o), (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2⟩⟩
    HasConvergentFracRep (F := F) cp.M_big
      (mapFracFormalQSeriesRing cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom
          ((yOrbUnrToGlobal U 𝔫 o).app W_μ s₀ *
            toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr r)))) := by
  let c₀ := orbitBaseClass 𝔫 o
  have _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  have _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  have _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  have _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  have _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let ιℂ : CyclotomicField cp.D ℚ →+* ℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  let W_μ := (yOrbAffineChart U 𝔫 o).1
  let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_μ
  have hW_unr_mem := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2
  have _ : Nonempty W_μ := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
  have _ : Nonempty W_unr := ⟨⟨genericPoint (yOrbUnr U 𝔫 o), hW_unr_mem⟩⟩
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  change HasConvergentFracRep (F := F) cp.M_big
    (mapFracFormalQSeriesRing cp.M_big hφO_inj
      (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom
        ((yOrbUnrToGlobal U 𝔫 o).app W_μ s₀ * toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr r))))
  rw [map_mul, map_mul, map_mul]
  have hg_l : ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom ((yOrbUnrToGlobal U 𝔫 o).app W_μ s₀) =
      (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
        (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom s₀) :=
    (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap
      (yOrbUnrToGlobal U 𝔫 o) W_μ) s₀).symm
  have hg_r : ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom
      (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr r) =
      toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r := by
    change ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE le_top).op ≫
        (yOrbUnr U 𝔫 o).presheaf.germ W_unr (genericPoint _) hW_unr_mem)
        (toGlobalO (yOrbUnrBase U 𝔫 o) r) = _
    rw [(yOrbUnr U 𝔫 o).presheaf.germ_res]; rfl
  rw [hg_l, hg_r, yOrbUnrQExpO_toGlobal, yOrbUnrQExpO_const]
  obtain ⟨Nz, Dz, fNz, fDz, hDz0, hcNz, hcDz, hcompz⟩ :=
    exists_convergent_qExp_rep_compositum U 𝔫 o td
      (orbitTwistedValHom U.G 𝔫 c₀ (yOrbμFunctionFieldEquiv U.G 𝔫 c₀
        (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom s₀)))
  have hι_eq : mapFracFormalQSeriesRing cp.M_big hφO_inj
      (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective
        (td.qExpO (yOrbμFunctionFieldEquiv U.G 𝔫 c₀
          (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom s₀)))) =
      algebraMap _ _ Nz / algebraMap _ _ Dz := by
    let x₀ := td.qExpO (yOrbμFunctionFieldEquiv U.G 𝔫 c₀
      (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom s₀))
    have h1 := RingHom.congr_fun (mapFracFormalQSeriesRing_comp cp.M_big
      U.S.toUnr_injective hφO_inj) x₀
    have hιOD : Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) :=
      (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp
        (IsFractionRing.injective U.G.OGlob U.G.KGlob)
    have h2 := RingHom.congr_fun (mapFracFormalQSeriesRing_comp cp.M_big hιOD ιℂ.injective) x₀
    have hbig_comp : ιℂ.comp (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) = U.G.ιO :=
      bigCycToComplex_comp_oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div
    have hφ_comp_inj : Function.Injective (φO.comp U.S.toUnr) :=
      hφO_inj.comp U.S.toUnr_injective
    have hι_comp_inj : Function.Injective (ιℂ.comp (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div)) :=
      ιℂ.injective.comp hιOD
    have hsame := mapFracFormalQSeriesRing_congr cp.M_big hφ_comp_inj hι_comp_inj
      (hφO.trans hbig_comp.symm) x₀
    rw [RingHom.comp_apply] at h1 h2
    rw [h1, hsame, ← h2, htd_comp]
    exact hcompz
  rw [hι_eq, mapFracFormalQSeriesRing_algebraMap, mapFormalQSeries_constHom]
  refine ⟨Nz * FormalQSeries.constHom (φO r), Dz, fun τ ↦ fNz τ * φO r, fDz, hDz0,
    hasSum_formalQSeries_mul hcNz (isConvergentQSeries_constHom (φO r)), hcDz, ?_⟩
  rw [map_mul, div_mul_eq_mul_div]

theorem unramified_sec_convergentFracRep
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    {g_q : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g_q}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (htd_comp :
      letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
      letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
      ∀ x : OrbitTwistedField U.G 𝔫 (orbitBaseClass 𝔫 o),
        mapFracFormalQSeriesRing (f := oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) cp.M_big
          (show Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) from
            (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp
              (IsFractionRing.injective U.G.OGlob U.G.KGlob))
          (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom U.G 𝔫 (orbitBaseClass 𝔫 o) x))
    (φO : U.S.OUnr →+* ℂ) (hφO_inj : Function.Injective φO)
    (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (s : letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
      Γ(yOrbUnr U 𝔫 o, yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbAffineChart U 𝔫 o).1)) :
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbAffineChart U 𝔫 o).1
    letI : Nonempty W_unr := ⟨⟨genericPoint (yOrbUnr U 𝔫 o), (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2⟩⟩
    HasConvergentFracRep (F := F) cp.M_big
      (mapFracFormalQSeriesRing cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom s))) := by
  let c₀ := orbitBaseClass 𝔫 o
  have _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  have _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let W_μ := (yOrbAffineChart U 𝔫 o).1
  let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_μ
  have _ : Nonempty W_unr := ⟨⟨genericPoint (yOrbUnr U 𝔫 o), (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2⟩⟩
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let _ : Module U.G.OGlob U.S.OUnr := Algebra.toModule
  let _ := openAlgebraO (yOrbBaseμ U.G 𝔫 c₀) W_μ
  let _ := bcOpenAlgebraO (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr
  let e_w := (pullbackTensorEquivOfIsAffineOpen (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr)
    (yOrbAffineChart U 𝔫 o).2.1).symm
  obtain ⟨t, rfl⟩ := e_w.symm.surjective s
  have he_inv : ∀ t,
      HasConvergentFracRep (F := F) cp.M_big
        (mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom (e_w.symm t)))) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add u v hu hv =>
      rw [map_add, map_add, (yOrbUnrQExpO U 𝔫 o td).map_add,
        (mapFracFormalQSeriesRing cp.M_big hφO_inj).map_add]
      exact hasConvergentFracRep_add hu hv
    | tmul s₀ r =>
      have hm : e_w.symm (s₀ ⊗ₜ[U.G.OGlob] r) =
          (yOrbUnrToGlobal U 𝔫 o).app W_μ s₀ * toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr r :=
        pullbackTensorHom_tmul (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_μ s₀ r
      rw [hm]
      exact unramified_tmul_convergentFracRep U 𝔫 o td htd_comp φO hφO_inj hφO s₀ r
  exact he_inv t

end ComplexQExpRepSec

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
