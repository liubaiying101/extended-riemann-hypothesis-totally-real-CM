module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPull
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Mathlib.Tactic.HaveI

/-!
# Local Affine Ratio Formula for `kConstRatioUnrAt` (`UnramifiedKoecherPullFormula`)

Proves `kConstRatioUnrAt_local_formula` via an abstract-`(N, e_unr, k_val)` helper
`kConstRatio_local_formula_aux` so `TauCeti.tensorPow _ N` never unfolds during unification.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section LocalPullFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma kConstRatio_local_formula_aux
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (N : ℕ)
    (e_unr :
      TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj
          (rmHodgeLine (U.G.X c))) N ≅
        TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj
          (rmThetaNullLine (U.G.X c))) (2 * N))
    (V' : (U.G.X c).U_ab.toScheme.Opens) (σ_S : Γ((rmHodgeLine (U.G.X c)).obj, V'))
    (s₀ : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (W : (U.G.X c).U_ab.toScheme.Opens)
    (hW_H : W ≤ (rmHodgeLine (U.G.X c)).obj.nonvanishingLocus σ_S)
    (hW_θ : W ≤ (rmThetaNullLine (U.G.X c)).obj.nonvanishingLocus
      (thetaNullCoordSection (rmThetaNullProj (U.G.X c)) s₀))
    (a_unr : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ W))
    (ha_unr :
      let X := U.G.X c; let p_unr := unramifiedToUab U c
      let L_H := rmHodgeLine X; let L_θ := rmThetaNullLine X
      let L_H_unr := (InvertibleSheaf.pullback p_unr).obj L_H
      let L_θ_unr := (InvertibleSheaf.pullback p_unr).obj L_θ
      let σ_W : Γ(L_H.obj, W) :=
        L_H.obj.presheaf.map (homOfLE (hW_H.trans (L_H.obj.nonvanishingLocus_le σ_S))).op σ_S
      let σ_unr : Γ(L_H_unr.obj, p_unr ⁻¹ᵁ W) :=
        p_unr.pullbackSectionsLE L_H.obj W (p_unr ⁻¹ᵁ W) le_rfl σ_W
      let θ_glob := thetaNullCoordSection (rmThetaNullProj X) s₀
      let θ_W : Γ(L_θ.obj, W) :=
        L_θ.obj.presheaf.map (homOfLE (hW_θ.trans (L_θ.obj.nonvanishingLocus_le θ_glob))).op θ_glob
      let θ_unr : Γ(L_θ_unr.obj, p_unr ⁻¹ᵁ W) :=
        p_unr.pullbackSectionsLE L_θ.obj W (p_unr ⁻¹ᵁ W) le_rfl θ_W
      e_unr.hom.hom.app (p_unr ⁻¹ᵁ W) (sectionTensorPow L_H_unr N σ_unr) =
        a_unr • sectionTensorPow L_θ_unr (2 * N) θ_unr)
    {z : InfinitePlace F → ℂ}
    (hzW : New.LandsIn ((U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) W)
    {det_z : ℂ} (hdetz : det_z ≠ 0)
    (h_ev1 :
      let X := U.G.X c
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      let q := X.ηU τ
      letI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
      letI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) q
      letI : New.AddObj ((rmAbelianScheme X).baseChange q).toOver := liftAddObjRM X q
      have hVq : New.LandsIn q ((rmHodgeLine X).obj.nonvanishingLocus σ_S) := fun _ hx ↦ hW_H (hzW hx)
      have hVq_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ V' :=
        ((landsIn_iff_preimage_eq_top q V').mp fun _ hx ↦
          (rmHodgeLine X).obj.nonvanishingLocus_le σ_S (hVq hx)).ge
      hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
        (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
              (Module.finrank ℚ F) ℂ q).hom.app ⊤
            (q.pullbackSectionsLE (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X)
              (Module.finrank ℚ F)).obj V' ⊤ hVq_le σ_S))) = det_z)
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)))
    (k_val : ℂ)
    (h_spec :
      let X := U.G.X c
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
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
    let hτ (y : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (y w)
    k_val =
      ofSection a_unr (.of ℂ) q_unr *
        (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^ (2 * N) /
        det_z ^ N := by
  let X := U.G.X c; let p_unr := unramifiedToUab U c
  let L_H := rmHodgeLine X; let L_θ := rmThetaNullLine X
  let L_H_unr := (InvertibleSheaf.pullback p_unr).obj L_H
  let L_θ_unr := (InvertibleSheaf.pullback p_unr).obj L_θ
  let θ_glob := thetaNullCoordSection (rmThetaNullProj X) s₀
  let σ_W : Γ(L_H.obj, W) :=
    L_H.obj.presheaf.map (homOfLE (hW_H.trans (L_H.obj.nonvanishingLocus_le σ_S))).op σ_S
  let θ_W : Γ(L_θ.obj, W) :=
    L_θ.obj.presheaf.map (homOfLE (hW_θ.trans (L_θ.obj.nonvanishingLocus_le θ_glob))).op θ_glob
  let σ_unr : Γ(L_H_unr.obj, p_unr ⁻¹ᵁ W) :=
    p_unr.pullbackSectionsLE L_H.obj W (p_unr ⁻¹ᵁ W) le_rfl σ_W
  let θ_unr : Γ(L_θ_unr.obj, p_unr ⁻¹ᵁ W) :=
    p_unr.pullbackSectionsLE L_θ.obj W (p_unr ⁻¹ᵁ W) le_rfl θ_W
  let hτ (y : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (y w)
  let q := X.ηU (hτ z)
  have hWq : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ W := ((landsIn_iff_preimage_eq_top q W).mp hzW).ge
  have hWq_unr : (⊤ : (Spec (.of ℂ)).Opens) ≤ q_unr ⁻¹ᵁ (p_unr ⁻¹ᵁ W) := by
    have : (q_unr ≫ p_unr) ⁻¹ᵁ W = q_unr ⁻¹ᵁ (p_unr ⁻¹ᵁ W) := rfl
    rw [← this, hq_ab]; exact hWq
  have hVq : New.LandsIn q (L_H.obj.nonvanishingLocus σ_S) := fun x hx ↦ hW_H (hzW hx)
  have hVq_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ V' :=
    ((landsIn_iff_preimage_eq_top q V').mp fun _ hx ↦ L_H.obj.nonvanishingLocus_le σ_S (hVq hx)).ge
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L_θ (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L_H N)).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q_unr).obj (TauCeti.tensorPow L_θ_unr (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let iso_H := unramifiedPullPowIso U c L_H N q_unr hq_ab
  let iso_θ := unramifiedPullPowIso U c L_θ (2 * N) q_unr hq_ab
  let iso_unr :=
    iso_H ≪≫ (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫ iso_θ.symm
  have h_pull_H : iso_H.inv.app ⊤ (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj (p_unr ⁻¹ᵁ W) ⊤
      hWq_unr (sectionTensorPow L_H_unr N σ_unr)) =
      det_z ^ N • hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
        (by have := U.G.hr3 c; omega) (U.G.i c) X (hτ z) N := by
    have h_inv_H := unramifiedPullPowIso_inv_app_pullbackSectionsLE U c L_H N q_unr hq_ab hWq σ_W
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    let _ : New.AddObj ((rmAbelianScheme X).baseChange q).toOver := liftAddObjRM X q
    have h_pow_H := pull_hodgePow_of_evalOne (rmAbelianScheme X) (Module.finrank ℚ F) (rmCardInfinitePlace F) N
      (hW_H.trans (L_H.obj.nonvanishingLocus_le σ_S)) σ_S q hVq_le hWq
      (X.u (hτ z)) (rmZeroSectionEq X (hτ z)) det_z h_ev1
    exact h_inv_H.trans h_pow_H
  have h_pull_θ : iso_θ.inv.app ⊤ (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj
      (p_unr ⁻¹ᵁ W) ⊤ hWq_unr (a_unr • sectionTensorPow L_θ_unr (2 * N) θ_unr)) =
      (ofSection a_unr (.of ℂ) q_unr *
        (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^ (2 * N)) •
        thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) := by
    have hsm1 := pullbackSectionsLE_smul_ofSection (TauCeti.tensorPow L_θ_unr (2 * N)).obj
      q_unr hWq_unr a_unr (sectionTensorPow L_θ_unr (2 * N) θ_unr)
    have hsm2 := hom_app_smul_specC iso_θ.inv (ofSection a_unr (.of ℂ) q_unr)
      (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj (p_unr ⁻¹ᵁ W) ⊤
        hWq_unr (sectionTensorPow L_θ_unr (2 * N) θ_unr))
    have h_inv_pull := unramifiedPullPowIso_inv_app_pullbackSectionsLE U c L_θ (2 * N) q_unr
      hq_ab hWq θ_W
    have hθ_res : sectionTensorPow L_θ (2 * N) θ_W =
        (TauCeti.tensorPow L_θ (2 * N)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op
          (sectionTensorPow L_θ (2 * N) θ_glob) := (map_sectionTensorPow L_θ (2 * N) _ θ_glob).symm
    have h_map := Scheme.Hom.pullbackSectionsLE_map q (TauCeti.tensorPow L_θ (2 * N)).obj ⊤ ⊤
      (by simp) (homOfLE le_top : W ⟶ ⊤) hWq (sectionTensorPow L_θ (2 * N) θ_glob)
    have h_th := pullback_sectionTensorPow_thetaNullCoord (rmThetaNullProj X) q
      (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) s₀
    have h_core : iso_θ.inv.app ⊤ (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj
        (p_unr ⁻¹ᵁ W) ⊤ hWq_unr (sectionTensorPow L_θ_unr (2 * N) θ_unr)) =
        (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^ (2 * N) •
          thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) := by
      rw [h_inv_pull, hθ_res, h_map]
      exact h_th
    calc iso_θ.inv.app ⊤ (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj
          (p_unr ⁻¹ᵁ W) ⊤ hWq_unr (a_unr • sectionTensorPow L_θ_unr (2 * N) θ_unr))
        = iso_θ.inv.app ⊤ (ofSection a_unr (.of ℂ) q_unr •
            q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj (p_unr ⁻¹ᵁ W) ⊤
              hWq_unr (sectionTensorPow L_θ_unr (2 * N) θ_unr)) := by rw [hsm1]
      _ = ofSection a_unr (.of ℂ) q_unr •
            iso_θ.inv.app ⊤ (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj
              (p_unr ⁻¹ᵁ W) ⊤ hWq_unr (sectionTensorPow L_θ_unr (2 * N) θ_unr)) := hsm2
      _ = ofSection a_unr (.of ℂ) q_unr •
            ((rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^ (2 * N) •
              thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N)) := by
            rw [h_core]
      _ = (ofSection a_unr (.of ℂ) q_unr *
            (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^ (2 * N)) •
            thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) :=
          smul_smul _ _ _
  have heq_LHS : iso_unr.hom.app ⊤ (det_z ^ N • hodgeCanPowSection c (U.G.he c) odd_one
        (U.G.hr c) (by have := U.G.hr3 c; omega) (U.G.i c) X (hτ z) N) =
      (ofSection a_unr (.of ℂ) q_unr *
        (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^ (2 * N)) •
        thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) := by
    have h_canc : iso_unr.hom.app ⊤ (iso_H.inv.app ⊤
          (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
            (sectionTensorPow L_H_unr N σ_unr))) =
        iso_θ.inv.app ⊤ (((Scheme.Modules.pullback q_unr).map e_unr.hom.hom).app ⊤
          (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
            (sectionTensorPow L_H_unr N σ_unr))) := by
      dsimp only [iso_unr]
      rw [Iso.trans_hom, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
        Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      have hc : iso_H.hom.app ⊤ (iso_H.inv.app ⊤
            (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
              (sectionTensorPow L_H_unr N σ_unr))) =
          q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
            (sectionTensorPow L_H_unr N σ_unr) := by
        have hcomp := congrArg (fun α : ((InvertibleSheaf.pullback q_unr).obj
            (TauCeti.tensorPow L_H_unr N)).obj ⟶ ((InvertibleSheaf.pullback q_unr).obj
            (TauCeti.tensorPow L_H_unr N)).obj ↦ α.app ⊤
            (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
              (sectionTensorPow L_H_unr N σ_unr))) iso_H.inv_hom_id
        rw [Scheme.Modules.Hom.comp_app] at hcomp
        erw [ConcreteCategory.comp_apply] at hcomp
        rw [Scheme.Modules.Hom.id_app] at hcomp
        exact hcomp.trans (ConcreteCategory.id_apply _)
      erw [hc]; rfl
    have h_nat := Scheme.Hom.pullbackSectionsLE_naturality q_unr (TauCeti.tensorPow L_H_unr N).obj
      (p_unr ⁻¹ᵁ W) ⊤ hWq_unr e_unr.hom.hom (sectionTensorPow L_H_unr N σ_unr)
    calc iso_unr.hom.app ⊤ (det_z ^ N • hodgeCanPowSection c (U.G.he c) odd_one
          (U.G.hr c) (by have := U.G.hr3 c; omega) (U.G.i c) X (hτ z) N)
        = iso_unr.hom.app ⊤ (iso_H.inv.app ⊤ (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj
            (p_unr ⁻¹ᵁ W) ⊤ hWq_unr (sectionTensorPow L_H_unr N σ_unr))) := by rw [← h_pull_H]
      _ = iso_θ.inv.app ⊤ (((Scheme.Modules.pullback q_unr).map e_unr.hom.hom).app ⊤
            (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
              (sectionTensorPow L_H_unr N σ_unr))) := h_canc
      _ = iso_θ.inv.app ⊤ (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj
            (p_unr ⁻¹ᵁ W) ⊤ hWq_unr (e_unr.hom.hom.app (p_unr ⁻¹ᵁ W)
              (sectionTensorPow L_H_unr N σ_unr))) := by rw [h_nat]
      _ = iso_θ.inv.app ⊤ (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj
            (p_unr ⁻¹ᵁ W) ⊤ hWq_unr (a_unr • sectionTensorPow L_θ_unr (2 * N) θ_unr)) := by
            rw [ha_unr]
      _ = _ := h_pull_θ
  have hsm_LHS := hom_app_smul_specC iso_unr.hom (det_z ^ N)
    (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
      (U.G.i c) X (hτ z) N)
  have h_lhs_eq : (det_z ^ N * k_val) •
        thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) =
      (ofSection a_unr (.of ℂ) q_unr *
        (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^ (2 * N)) •
        thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) := by
    calc (det_z ^ N * k_val) •
          thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N)
        = det_z ^ N • (k_val •
            thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N)) :=
          (smul_smul _ _ _).symm
      _ = det_z ^ N • iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
            (by have := U.G.hr3 c; omega) (U.G.i c) X (hτ z) N) := by rw [← h_spec]
      _ = iso_unr.hom.app ⊤ (det_z ^ N • hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
            (by have := U.G.hr3 c; omega) (U.G.i c) X (hτ z) N) := hsm_LHS.symm
      _ = _ := heq_LHS
  have hsub : (det_z ^ N * k_val - ofSection a_unr (.of ℂ) q_unr *
        (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^ (2 * N)) •
      thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact h_lhs_eq
  have h_scal := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (thetaNullCanPowSection_ne_zero _ _ _ _))
  rw [eq_div_iff (pow_ne_zero N hdetz), mul_comm]; exact h_scal

lemma kConstRatioUnrAt_local_formula (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (V' : (U.G.X c).U_ab.toScheme.Opens) (σ_S : Γ((rmHodgeLine (U.G.X c)).obj, V'))
    (s₀ : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (W : (U.G.X c).U_ab.toScheme.Opens)
    (hW_H : W ≤ (rmHodgeLine (U.G.X c)).obj.nonvanishingLocus σ_S)
    (hW_θ : W ≤ (rmThetaNullLine (U.G.X c)).obj.nonvanishingLocus
      (thetaNullCoordSection (rmThetaNullProj (U.G.X c)) s₀))
    (a_unr : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ W))
    (ha_unr :
      let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
      let e_unr := unramifiedPullbackHodgeThetaIso hg U c
      let p_unr := unramifiedToUab U c
      let L_H := rmHodgeLine X; let L_θ := rmThetaNullLine X
      let L_H_unr := (InvertibleSheaf.pullback p_unr).obj L_H
      let L_θ_unr := (InvertibleSheaf.pullback p_unr).obj L_θ
      let σ_W : Γ(L_H.obj, W) :=
        L_H.obj.presheaf.map (homOfLE (hW_H.trans (L_H.obj.nonvanishingLocus_le σ_S))).op σ_S
      let σ_unr : Γ(L_H_unr.obj, p_unr ⁻¹ᵁ W) :=
        p_unr.pullbackSectionsLE L_H.obj W (p_unr ⁻¹ᵁ W) le_rfl σ_W
      let θ_glob := thetaNullCoordSection (rmThetaNullProj X) s₀
      let θ_W : Γ(L_θ.obj, W) :=
        L_θ.obj.presheaf.map (homOfLE (hW_θ.trans (L_θ.obj.nonvanishingLocus_le θ_glob))).op θ_glob
      let θ_unr : Γ(L_θ_unr.obj, p_unr ⁻¹ᵁ W) :=
        p_unr.pullbackSectionsLE L_θ.obj W (p_unr ⁻¹ᵁ W) le_rfl θ_W
      e_unr.hom.hom.app (p_unr ⁻¹ᵁ W) (sectionTensorPow L_H_unr N σ_unr) =
        a_unr • sectionTensorPow L_θ_unr (2 * N) θ_unr)
    {z : InfinitePlace F → ℂ}
    (hzW : New.LandsIn ((U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) W)
    {det_z : ℂ} (hdetz : det_z ≠ 0)
    (h_ev1 :
      let X := U.G.X c
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      let q := X.ηU τ
      letI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
      letI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) q
      letI : New.AddObj ((rmAbelianScheme X).baseChange q).toOver := liftAddObjRM X q
      have hVq : New.LandsIn q ((rmHodgeLine X).obj.nonvanishingLocus σ_S) := fun _ hx ↦ hW_H (hzW hx)
      have hVq_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ V' :=
        ((landsIn_iff_preimage_eq_top q V').mp fun _ hx ↦
          (rmHodgeLine X).obj.nonvanishingLocus_le σ_S (hVq hx)).ge
      hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
        (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
              (Module.finrank ℚ F) ℂ q).hom.app ⊤
            (q.pullbackSectionsLE (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X)
              (Module.finrank ℚ F)).obj V' ⊤ hVq_le σ_S))) = det_z)
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) :
    let hτ (y : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (y w)
    kConstRatioUnrAt hg U c q_unr (hτ z) hq_ab =
      ofSection a_unr (.of ℂ) q_unr *
        (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0) ^
          (2 * unramifiedHodgeThetaExp hg U c) /
        det_z ^ unramifiedHodgeThetaExp hg U c :=
  kConstRatio_local_formula_aux U c (unramifiedHodgeThetaExp hg U c)
    (unramifiedPullbackHodgeThetaIso hg U c) V' σ_S s₀ W hW_H hW_θ a_unr ha_unr hzW hdetz h_ev1
    q_unr hq_ab (kConstRatioUnrAt hg U c q_unr _ hq_ab) (kConstRatioUnrAt_spec hg U c q_unr _ hq_ab)

end LocalPullFormula

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
