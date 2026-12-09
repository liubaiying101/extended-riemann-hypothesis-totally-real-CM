module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoordHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPull
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Mathlib.Tactic.HaveI

/-!
# Unramified-Curve Local Coordinate `exists_localPowCoord_unr`

Constructs `g_m ∈ Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ ctx.V')` matching
`formalHodgePowTriv_of_unramified` algebraically and `kConstRatioUnrAt * eval_m ^ N` analytically.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section LocalPowCoordUnr

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma localPowCoord_complex_aux
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (N : ℕ)
    (e_unr : TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmHodgeLine (U.G.X c))) N ≅
      TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmThetaNullLine (U.G.X c))) (2 * N))
    (m₀ : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (g_m : Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀))
    (hg_m : e_unr.hom.hom.app ((unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀)
        (sectionTensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmHodgeLine (U.G.X c))) N
          ((unramifiedToUab U c).pullbackSectionsLE (rmHodgeLine (U.G.X c)).obj
            (rmThetaOpen (U.G.X c) m₀) ((unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀)
            le_rfl (gluedLocalMinor (U.G.X c) m₀ m))) =
      g_m • sectionTensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmThetaNullLine (U.G.X c))) (2 * N)
        (((InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmThetaNullLine (U.G.X c))).obj.presheaf.map
          (homOfLE ((unramifiedToUab U c).preimage_mono (le_top : rmThetaOpen (U.G.X c) m₀ ≤ ⊤))).op
          ((unramifiedToUab U c).pullbackSectionsLE (rmThetaNullLine (U.G.X c)).obj ⊤
            ((unramifiedToUab U c) ⁻¹ᵁ ⊤) le_rfl
            (thetaNullCoordSection (rmThetaNullProj (U.G.X c)) m₀))))
    (τ : HilbertHalfSpace F) (hτ : New.LandsIn ((U.G.X c).ηU τ) (rmThetaOpen (U.G.X c) m₀))
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ)
    (k_val : ℂ)
    (h_spec :
      let X := U.G.X c
      let iso_unr := unramifiedPullPowIso U c (rmHodgeLine X) N q_unr hq_ab ≪≫
        (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
        (unramifiedPullPowIso U c (rmThetaNullLine X) (2 * N) q_unr hq_ab).symm
      letI : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
          (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
        Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
      iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
          (by have := U.G.hr3 c; omega) (U.G.i c) X τ N) =
        k_val • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
          (rmThetaNull_isHomogeneousCoords X τ) (2 * N)) :
    let X := U.G.X c
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
    let eval_m : ℂ :=
      hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ)
        (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
            (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
            (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
            ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X m₀) ⊤
              ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge
              (gluedLocalMinor X m₀ m))))
    ofSection g_m (.of ℂ) q_unr *
        rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ m₀ 0 ^ (2 * N) =
      k_val * eval_m ^ N := by
  intro X instAdd instRel instBC eval_m
  let p_u := unramifiedToUab U c
  let V'_unr := p_u ⁻¹ᵁ rmThetaOpen X m₀
  let L_H := rmHodgeLine X; let L_θ := rmThetaNullLine X
  let L_H_unr := (InvertibleSheaf.pullback p_u).obj L_H
  let L_θ_unr := (InvertibleSheaf.pullback p_u).obj L_θ
  let t₀ := thetaNullCoordSection (rmThetaNullProj X) m₀
  let t₀_unr : Γ(L_θ_unr.obj, p_u ⁻¹ᵁ ⊤) := p_u.pullbackSectionsLE L_θ.obj ⊤ (p_u ⁻¹ᵁ ⊤) le_rfl t₀
  let s_m_unr : Γ(L_H_unr.obj, V'_unr) :=
    p_u.pullbackSectionsLE L_H.obj (rmThetaOpen X m₀) V'_unr le_rfl (gluedLocalMinor X m₀ m)
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj (TauCeti.tensorPow L_H N)).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj (TauCeti.tensorPow L_θ (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q_unr).obj (TauCeti.tensorPow L_θ_unr (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  have hVq : (⊤ : (Spec (.of ℂ)).Opens) ≤ (X.ηU τ) ⁻¹ᵁ rmThetaOpen X m₀ :=
    ((landsIn_iff_preimage_eq_top _ _).mp hτ).ge
  have hWq : (⊤ : (Spec (.of ℂ)).Opens) ≤ q_unr ⁻¹ᵁ V'_unr := by
    have : q_unr ⁻¹ᵁ V'_unr = (q_unr ≫ p_u) ⁻¹ᵁ rmThetaOpen X m₀ := rfl
    rw [this, hq_ab]; exact hVq
  have h_pull_H : (X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_H N).obj (rmThetaOpen X m₀) ⊤ hVq
        (sectionTensorPow L_H N (gluedLocalMinor X m₀ m)) =
      eval_m ^ N • hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
        (by have := U.G.hr3 c; omega) (U.G.i c) X τ N :=
    @pull_hodgePow_direct_unr F _ _ X.U_ab.toScheme (rmAbelianScheme X)
      (Module.finrank ℚ F) instRel (rmCardInfinitePlace F) N
      (rmThetaOpen X m₀) (gluedLocalMinor X m₀ m) (X.ηU τ) hVq instAdd (X.u τ) (rmZeroSectionEq X τ)
  let iso_H := unramifiedPullPowIso U c L_H N q_unr hq_ab
  let iso_θ := unramifiedPullPowIso U c L_θ (2 * N) q_unr hq_ab
  let iso_unr := iso_H ≪≫ (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫ iso_θ.symm
  have h_lhs : iso_unr.hom.app ⊤
        ((X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_H N).obj (rmThetaOpen X m₀) ⊤ hVq
          (sectionTensorPow L_H N (gluedLocalMinor X m₀ m))) =
      (eval_m ^ N * k_val) •
        thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ) (rmThetaNull_isHomogeneousCoords X τ) (2 * N) := by
    rw [h_pull_H, hom_app_smul_specC]
    calc eval_m ^ N • iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
          (by have := U.G.hr3 c; omega) (U.G.i c) X τ N)
        = eval_m ^ N • (k_val • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
            (rmThetaNull_isHomogeneousCoords X τ) (2 * N)) := by rw [← h_spec]
      _ = (eval_m ^ N * k_val) • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
            (rmThetaNull_isHomogeneousCoords X τ) (2 * N) := smul_smul _ _ _
  have h_lhs_eq : iso_unr.hom.app ⊤
        ((X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_H N).obj (rmThetaOpen X m₀) ⊤ hVq
          (sectionTensorPow L_H N (gluedLocalMinor X m₀ m))) =
      iso_θ.inv.app ⊤
        (((Scheme.Modules.pullback q_unr).map e_unr.hom.hom).app ⊤
          (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj V'_unr ⊤ hWq
            (sectionTensorPow L_H_unr N s_m_unr))) := by
    have hu := congrArg (iso_H.hom.app ⊤)
      (unramifiedPullPowIso_inv_app_pullbackSectionsLE U c L_H N q_unr hq_ab hVq (gluedLocalMinor X m₀ m))
    have hc : iso_H.hom.app ⊤ (iso_H.inv.app ⊤
          (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj V'_unr ⊤ hWq
            (sectionTensorPow L_H_unr N s_m_unr))) =
        q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj V'_unr ⊤ hWq
          (sectionTensorPow L_H_unr N s_m_unr) :=
      iso_hom_inv_app_cancel iso_H ⊤ _
    dsimp only [iso_H] at hc
    rw [hc] at hu
    have hcomp : iso_unr.hom.app ⊤
          ((X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_H N).obj (rmThetaOpen X m₀) ⊤ hVq
            (sectionTensorPow L_H N (gluedLocalMinor X m₀ m))) =
        iso_θ.inv.app ⊤ (((Scheme.Modules.pullback q_unr).map e_unr.hom.hom).app ⊤ (iso_H.hom.app ⊤
          ((X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_H N).obj (rmThetaOpen X m₀) ⊤ hVq
            (sectionTensorPow L_H N (gluedLocalMinor X m₀ m))))) := rfl
    exact hcomp.trans (congrArg (fun z ↦ iso_θ.inv.app ⊤
      (((Scheme.Modules.pullback q_unr).map e_unr.hom.hom).app ⊤ z)) hu.symm)
  have hnat_q : ((Scheme.Modules.pullback q_unr).map e_unr.hom.hom).app ⊤
        (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj V'_unr ⊤ hWq
          (sectionTensorPow L_H_unr N s_m_unr)) =
      q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ hWq
        (e_unr.hom.hom.app V'_unr (sectionTensorPow L_H_unr N s_m_unr)) := by
    erw [(Scheme.Hom.pullbackSectionsLE_naturality q_unr (TauCeti.tensorPow L_H_unr N).obj
      V'_unr ⊤ hWq e_unr.hom.hom (sectionTensorPow L_H_unr N s_m_unr)).symm]
  have hV'_top : V'_unr ≤ p_u ⁻¹ᵁ ⊤ := p_u.preimage_mono le_top
  let t₀_V' : Γ(L_θ_unr.obj, V'_unr) := L_θ_unr.obj.presheaf.map (homOfLE hV'_top).op t₀_unr
  have hsm1 := pullbackSectionsLE_smul_ofSection (TauCeti.tensorPow L_θ_unr (2 * N)).obj
    q_unr hWq g_m (sectionTensorPow L_θ_unr (2 * N) t₀_V')
  have hsm2 := hom_app_smul_specC iso_θ.inv (ofSection g_m (.of ℂ) q_unr)
    (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ hWq
      (sectionTensorPow L_θ_unr (2 * N) t₀_V'))
  have hθ_res : sectionTensorPow L_θ_unr (2 * N) t₀_V' =
      (TauCeti.tensorPow L_θ_unr (2 * N)).obj.presheaf.map (homOfLE hV'_top).op
        (sectionTensorPow L_θ_unr (2 * N) t₀_unr) := (map_sectionTensorPow L_θ_unr (2 * N) _ t₀_unr).symm
  have h_top_q : (⊤ : (Spec (.of ℂ)).Opens) ≤ q_unr ⁻¹ᵁ (p_u ⁻¹ᵁ ⊤) := by
    have : (q_unr ≫ p_u) ⁻¹ᵁ ⊤ = q_unr ⁻¹ᵁ (p_u ⁻¹ᵁ ⊤) := rfl
    rw [← this, hq_ab]; simp
  have h_map := Scheme.Hom.pullbackSectionsLE_map q_unr (TauCeti.tensorPow L_θ_unr (2 * N)).obj
    (p_u ⁻¹ᵁ ⊤) ⊤ h_top_q (homOfLE hV'_top) hWq (sectionTensorPow L_θ_unr (2 * N) t₀_unr)
  have h_inv_pull := unramifiedPullPowIso_inv_app_pullbackSectionsLE U c L_θ (2 * N) q_unr
    hq_ab (by simp) t₀
  have h_th := pullback_sectionTensorPow_thetaNullCoord (rmThetaNullProj X) (X.ηU τ)
    (rmThetaNull_isHomogeneousCoords X τ) (2 * N) m₀
  have h_core : iso_θ.inv.app ⊤
        (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ hWq
          (sectionTensorPow L_θ_unr (2 * N) t₀_V')) =
      rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ m₀ 0 ^ (2 * N) •
        thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ) (rmThetaNull_isHomogeneousCoords X τ) (2 * N) := by
    rw [hθ_res, h_map, h_inv_pull]
    exact h_th
  have h_pull_θ_unr : iso_θ.inv.app ⊤
        (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ hWq
          (g_m • sectionTensorPow L_θ_unr (2 * N) t₀_V')) =
      (ofSection g_m (.of ℂ) q_unr *
          rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ m₀ 0 ^ (2 * N)) •
        thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ) (rmThetaNull_isHomogeneousCoords X τ) (2 * N) := by
    calc iso_θ.inv.app ⊤
          (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ hWq
            (g_m • sectionTensorPow L_θ_unr (2 * N) t₀_V'))
        = iso_θ.inv.app ⊤ (ofSection g_m (.of ℂ) q_unr •
            q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ hWq
              (sectionTensorPow L_θ_unr (2 * N) t₀_V')) := by rw [hsm1]
      _ = ofSection g_m (.of ℂ) q_unr • iso_θ.inv.app ⊤
            (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ hWq
              (sectionTensorPow L_θ_unr (2 * N) t₀_V')) := hsm2
      _ = ofSection g_m (.of ℂ) q_unr •
            (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ m₀ 0 ^ (2 * N) •
              thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ) (rmThetaNull_isHomogeneousCoords X τ) (2 * N)) := by
            rw [h_core]
      _ = (ofSection g_m (.of ℂ) q_unr *
            rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ m₀ 0 ^ (2 * N)) •
            thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ) (rmThetaNull_isHomogeneousCoords X τ) (2 * N) :=
          smul_smul _ _ _
  have h_step2 : iso_θ.inv.app ⊤
        (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ hWq
          (e_unr.hom.hom.app V'_unr (sectionTensorPow L_H_unr N s_m_unr))) =
      (eval_m ^ N * k_val) •
        thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ) (rmThetaNull_isHomogeneousCoords X τ) (2 * N) := by
    erw [← hnat_q]; exact h_lhs_eq.symm.trans h_lhs
  rw [hg_m, h_pull_θ_unr] at h_step2
  have hsub := sub_eq_zero.mpr h_step2
  rw [← sub_smul] at hsub
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
    (thetaNullCanPowSection_ne_zero _ _ _ _))).trans (mul_comm _ _)

private lemma localPowCoord_complex_inst (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (m₀ : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (g_m : Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀))
    (hg_m : (unramifiedPullbackHodgeThetaIso hg U c).hom.hom.app
        ((unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀)
        (sectionTensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmHodgeLine (U.G.X c)))
          (unramifiedHodgeThetaExp hg U c)
          ((unramifiedToUab U c).pullbackSectionsLE (rmHodgeLine (U.G.X c)).obj
            (rmThetaOpen (U.G.X c) m₀) ((unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀)
            le_rfl (gluedLocalMinor (U.G.X c) m₀ m))) =
      g_m • sectionTensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmThetaNullLine (U.G.X c)))
        (2 * unramifiedHodgeThetaExp hg U c)
        (((InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmThetaNullLine (U.G.X c))).obj.presheaf.map
          (homOfLE ((unramifiedToUab U c).preimage_mono (le_top : rmThetaOpen (U.G.X c) m₀ ≤ ⊤))).op
          ((unramifiedToUab U c).pullbackSectionsLE (rmThetaNullLine (U.G.X c)).obj ⊤
            ((unramifiedToUab U c) ⁻¹ᵁ ⊤) le_rfl
            (thetaNullCoordSection (rmThetaNullProj (U.G.X c)) m₀))))
    (τ : HilbertHalfSpace F) (hτ : New.LandsIn ((U.G.X c).ηU τ) (rmThetaOpen (U.G.X c) m₀))
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ) :
    let X := U.G.X c
    let N := unramifiedHodgeThetaExp hg U c
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
    let eval_m : ℂ :=
      hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ)
        (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
            (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
            (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
            ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X m₀) ⊤
              ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge
              (gluedLocalMinor X m₀ m))))
    ofSection g_m (.of ℂ) q_unr *
        rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ m₀ 0 ^ (2 * N) =
      kConstRatioUnrAt hg U c q_unr τ hq_ab * eval_m ^ N :=
  localPowCoord_complex_aux U c (unramifiedHodgeThetaExp hg U c)
    (unramifiedPullbackHodgeThetaIso hg U c) m₀ m g_m hg_m τ hτ q_unr hq_ab
    (kConstRatioUnrAt hg U c q_unr τ hq_ab) (kConstRatioUnrAt_spec hg U c q_unr τ hq_ab)

/-- Local coordinate `g_m ∈ Γ(unramifiedCurve U c, p_u ⁻¹ᵁ ctx.V')` comparing `e_unr` of
`ctx.localMinor m` against `(thetaNullCoordSection ctx.m₀)^{⊗ (2N)}` on `unramifiedCurve U c`. -/
theorem exists_localPowCoord_unr (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    {U_f : Scheme.{0}} (ι_unr : U_f ⟶ unramifiedCurve U c)
    {ι_f : U_f ⟶ (U.G.X c).U_ab.toScheme} (hfac : ι_unr ≫ unramifiedToUab U c = ι_f)
    (ctx : RMThetaChartCtx (U.G.X c) ι_f)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) :
    let p_u := unramifiedToUab U c
    let V'_unr := p_u ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀
    let htop_unr : ⊤ ≤ ι_unr ⁻¹ᵁ V'_unr := by
      have : ι_unr ⁻¹ᵁ V'_unr = ι_f ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀ := by
        rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀) hfac
      rw [this]; exact ctx.htop_Dθ
    let N := unramifiedHodgeThetaExp hg U c
    ∃ g_m : Γ(unramifiedCurve U c, V'_unr),
      Scheme.Modules.Hom.app (formalHodgePowTriv_of_unramified_thetaCtx hg U c ι_unr hfac ctx).hom ⊤
          (Scheme.Modules.tensorPowSection (ctx.globalMinor m) N) =
        (ι_unr.appLE V'_unr ⊤ htop_unr).hom g_m ∧
      ∀ (τ : HilbertHalfSpace F) (hτ : New.LandsIn ((U.G.X c).ηU τ) (rmThetaOpen (U.G.X c) ctx.m₀))
        (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
        (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ),
        let X := U.G.X c
        let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
        have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
        have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
        let eval_m : ℂ :=
          hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ)
            (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
            (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
                (Module.finrank ℚ F))).inv.hom.app ⊤)
              ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
                ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀) ⊤
                  ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge
                  (gluedLocalMinor X ctx.m₀ m))))
        ofSection g_m (.of ℂ) q_unr *
            rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ ctx.m₀ 0 ^ (2 * N) =
          kConstRatioUnrAt hg U c q_unr τ hq_ab * eval_m ^ N := by
  intro p_u V'_unr htop_unr N
  let X := U.G.X c
  let L_H := rmHodgeLine X; let L_θ := rmThetaNullLine X
  let L_H_unr := (InvertibleSheaf.pullback p_u).obj L_H
  let L_θ_unr := (InvertibleSheaf.pullback p_u).obj L_θ
  let e_unr := unramifiedPullbackHodgeThetaIso hg U c
  let t₀ := thetaNullCoordSection (rmThetaNullProj X) ctx.m₀
  have hV'_le : rmThetaOpen X ctx.m₀ ≤ L_θ.obj.nonvanishingLocus t₀ := by
    rw [nonvanishingLocus_thetaNullCoordSection]; exact le_rfl
  let t₀_unr : Γ(L_θ_unr.obj, p_u ⁻¹ᵁ ⊤) := p_u.pullbackSectionsLE L_θ.obj ⊤ (p_u ⁻¹ᵁ ⊤) le_rfl t₀
  have hV'_unr_le : V'_unr ≤ L_θ_unr.obj.nonvanishingLocus t₀_unr := by
    have hnv := p_u.nonvanishingLocus_pullbackSectionsLE (le_rfl : p_u ⁻¹ᵁ ⊤ ≤ p_u ⁻¹ᵁ ⊤) t₀
    change L_θ_unr.obj.nonvanishingLocus t₀_unr = _ at hnv
    rw [hnv, inf_of_le_right (p_u.preimage_mono le_top)]
    exact p_u.preimage_mono hV'_le
  let s_m_unr : Γ(L_H_unr.obj, V'_unr) :=
    p_u.pullbackSectionsLE L_H.obj (rmThetaOpen X ctx.m₀) V'_unr le_rfl (gluedLocalMinor X ctx.m₀ m)
  obtain ⟨g_m, hg_m⟩ := exists_smul_sectionTensorPow L_θ_unr t₀_unr hV'_unr_le (2 * N)
    (e_unr.hom.hom.app V'_unr (sectionTensorPow L_H_unr N s_m_unr))
  refine ⟨g_m, ?_, fun τ hτ q_unr hq_ab ↦ ?_⟩
  · exact localPowCoord_scheme_abstract p_u ι_unr hfac L_H L_θ N e_unr ctx.htop_Dθ
      (gluedLocalMinor X ctx.m₀ m) t₀ (formalThetaNull_nonvanishing_thetaCtx ctx) g_m hg_m
  · exact localPowCoord_complex_inst hg U c ctx.m₀ m g_m hg_m τ hτ q_unr hq_ab

end LocalPowCoordUnr

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
