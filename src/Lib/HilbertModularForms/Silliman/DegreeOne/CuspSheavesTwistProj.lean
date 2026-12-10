module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistZero
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistZeroBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.ProjectionFormulaComp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

/-!
# ChartBundle Pullback Twist Isomorphism on `yZero` (`g = 1`)

Proves `isIso_absColimTwistHom` and `absColimTwistIso`, then specializes `absColimTwistIso` to
`colimF B pe` and `νColim B` to construct `colimTwistIso` and `twistPullbackProj1Iso` on `yZero`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractGluedTwistIso

variable {R_base A_fin A_inf A_ov K : Type}
  [CommRing R_base] [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K] [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K] (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
  (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K) (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))] [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]

lemma isIso_absColimTwistHom (uFin : A_fin) (hlocFin : @IsLocalization A_fin _ (.powers uFin) A_ov _ rFin.toAlgebra)
    (uInf : A_inf) (hlocInf : @IsLocalization A_inf _ (.powers uInf) A_ov _ rInf.toAlgebra)
    (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_ov1 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n))
    (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n))
    (hcoord_ov : (colimit.ι _ .zero ≫ ν).appLE
        (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
        ⊤ hpre_ov0.ge (projectiveLine.affineCoordinate R_base 0) = (Scheme.ΓSpecIso (.of A_ov)).inv j_ov) :
    IsIso (absColimTwistHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin'
      aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov) := by
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
  let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
  let L := (Scheme.Modules.pullback ν).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let hL_qc : L.IsQuasicoherent := by
    let E₀ := (InvertibleSheaf.toFiniteLocallyFree (projectiveLine R_base)).obj (𝒪_proj1 R_base (n : ℤ))
    have _ : (𝒪_proj1 R_base (n : ℤ)).obj.IsQuasicoherent :=
      ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveLine R_base)).obj E₀).property
    exact Scheme.Modules.isQuasicoherent_pullback _ _
  have hD_map : ∀ {i₁ i₂ : WalkingSpan} (g : i₁ ⟶ i₂) (V : (F.obj i₂).Opens),
      V ≤ (F.map g).opensRange → Function.Bijective ((D.map g).app V) :=
    fun g V hV ↦ chartGlueData_map_bijective rFin rInf hFin hInf uFin hlocFin uInf hlocInf aFin aInf _ g V hV
  have hsup : (⊤ : (colimit F).Opens) = (colimit.ι F .left).opensRange ⊔ (colimit.ι F .right).opensRange :=
    (Scheme.opensRange_pushout_inl_sup_opensRange_pushout_inr _ _).symm
  let Ucov : Fin 2 → (colimit F).Opens := ![(colimit.ι F .left).opensRange, (colimit.ι F .right).opensRange]
  have hUcov : ⨆ i, Ucov i = ⊤ := le_antisymm le_top <| hsup ▸ sup_le (le_iSup Ucov 0) (le_iSup Ucov 1)
  have hD_qc : D.glued.IsQuasicoherent := by
    have hqc_open : ∀ {Z : Scheme} (g : Z ⟶ colimit F) [IsOpenImmersion g]
        [(D.glued.restrict g).IsQuasicoherent], (D.glued.restrict g.opensRange.ι).IsQuasicoherent :=
      fun g _ _ ↦ (SheafOfModules.isQuasicoherent _).prop_of_iso
        (((Scheme.Modules.restrictFunctorComp g.isoOpensRange.inv g).symm.app _) ≪≫
          (Scheme.Modules.restrictFunctorCongr g.isoOpensRange_inv_comp).app _)
        (Scheme.Modules.isQuasicoherent_restrictFunctor g.isoOpensRange.inv _)
    have _ : (D.glued.restrict (colimit.ι F .left)).IsQuasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso
      (D.restrictGluedIso hD_map .left).symm (inferInstanceAs (tilde (R := CommRingCat.of A_fin) _).IsQuasicoherent)
    have _ : (D.glued.restrict (colimit.ι F .right)).IsQuasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso
      (D.restrictGluedIso hD_map .right).symm (inferInstanceAs (tilde (R := CommRingCat.of A_inf) _).IsQuasicoherent)
    exact (D.glued.isQuasicoherent_iff_of_iSup_eq_top Ucov hUcov).2 fun i ↦ by
      fin_cases i <;> [exact hqc_open (colimit.ι F .left); exact hqc_open (colimit.ι F .right)]
  have hiso_j : ∀ (j : WalkingSpan) [IsOpenImmersion (colimit.ι F j)],
      IsIso ((Scheme.Modules.pullback (colimit.ι F j)).map
        (absColimTwistHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin'
          aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov)) := fun j _ ↦ by
    have hD' : ∀ {i₁ i₂ : WalkingSpan} (g : i₁ ⟶ i₂) (V : (F.obj i₂).Opens),
        V ≤ (F.map g).opensRange → Function.Bijective ((D'.map g).app V) :=
      fun g V hV ↦ chartGlueData_map_bijective rFin rInf hFin hInf uFin hlocFin uInf hlocInf aFin' aInf' _ g V hV
    have _ : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv _ _).symm (D.π j)) :=
      Scheme.Modules.isIso_pullbackPushforwardAdjunction_homEquiv_symm_of_bijective (colimit.ι F j) _ _ (D.π j)
        fun V hV ↦ D.bijective_π_app hD_map hV
    have _ : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv _ _).symm (D'.π j)) :=
      Scheme.Modules.isIso_pullbackPushforwardAdjunction_homEquiv_symm_of_bijective (colimit.ι F j) _ _ (D'.π j)
        fun V hV ↦ D'.bijective_π_app hD' hV
    have hpi := absColimTwistHom_pi rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin'
      aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov j
    have hfac : (Scheme.Modules.pullback (colimit.ι F j)).map
          (absColimTwistHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin'
            aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov) ≫
          (((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv _ _).symm (D'.π j)) =
        absTwistChartHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf'
          j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf j := by
      rw [← (Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv_naturality_left_symm,
        hpi, Equiv.symm_apply_apply]
    have hδ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (colimit.ι F j)) L D.glued) := by
      rw [← Scheme.Modules.pullbackToModules_δ (colimit.ι F j) ⟨L, hL_qc⟩ ⟨D.glued, hD_qc⟩]; infer_instance
    have _ : IsIso ((Scheme.Modules.pullbackComp (colimit.ι F j) ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj) :=
      inferInstance
    have hten : IsIso ((Scheme.Modules.pullbackComp (colimit.ι F j) ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ⊗ₘ
        ((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv _ _).symm (D.π j)) :=
      inferInstance
    have hiso : IsIso ((Scheme.Modules.pullback (colimit.ι F j)).map
          (absColimTwistHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin'
            aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov) ≫
          (((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv _ _).symm (D'.π j))) := by
      rw [hfac]; dsimp only [absTwistChartHom]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hδ
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hten (Iso.isIso_hom _))
    exact IsIso.of_isIso_comp_right _
      (((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv _ _).symm (D'.π j))
  let f := fun b : Bool ↦ colimit.ι F (Bool.rec .left .right b)
  have hf_open : ∀ b : Bool, IsOpenImmersion (f b) := fun b ↦ by cases b <;> dsimp only [f] <;> infer_instance
  have hcov : TopologicalSpace.IsOpenCover fun b ↦ @Scheme.Hom.opensRange _ _ (f b) (hf_open b) :=
    le_antisymm le_top <| hsup ▸ sup_le (le_iSup (fun b ↦ @Scheme.Hom.opensRange _ _ (f b) (hf_open b)) false)
      (le_iSup (fun b ↦ @Scheme.Hom.opensRange _ _ (f b) (hf_open b)) true)
  refine (@Scheme.Modules.isIso_iff_of_isOpenCover_opensRange _ _ _ f hf_open hcov _ _ _).2 fun b ↦ ?_
  cases b <;> [exact hiso_j .left; exact hiso_j .right]

def absColimTwistIso (uFin : A_fin) (hlocFin : @IsLocalization A_fin _ (.powers uFin) A_ov _ rFin.toAlgebra)
    (uInf : A_inf) (hlocInf : @IsLocalization A_inf _ (.powers uInf) A_ov _ rInf.toAlgebra)
    (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_ov1 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n))
    (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n))
    (hcoord_ov : (colimit.ι _ .zero ≫ ν).appLE
        (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
        ⊤ hpre_ov0.ge (projectiveLine.affineCoordinate R_base 0) = (Scheme.ΓSpecIso (.of A_ov)).inv j_ov) :
    let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
    ((Scheme.Modules.pullback ν).obj (𝒪_proj1 R_base (n : ℤ)).obj) ⊗ D.glued ≅ D'.glued :=
  have _ := isIso_absColimTwistHom rFin rInf hFin hInf uFin hlocFin uInf hlocInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1
    aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov
  asIso (absColimTwistHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin' aInf aInf' j_ov j_ovInv w n
    hj_mul hrel hrel' haFin haInf hcoord_ov)

end AbstractGluedTwistIso

section ChartBundleTwist

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def colimTwistIso (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * n))) :
    let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.crInf; let _ := C.crOv
    have _ := C.openFin; have _ := C.openInf
    (Scheme.Modules.pullback (νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj ⊗
        (chartGlueDataW B W).glued ≅ (chartGlueDataW B W').glued := by
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf
  let _ := C.icInf; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
  let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf; let _ := C.fracInf
  let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
  have hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
  have hcoord : (colimit.ι (colimF B pe) .zero ≫ νColim B).appLE
      (Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)) (projectiveLine.coord B.RLoc 0))
      ⊤ hpre.2.2.1.ge (projectiveLine.affineCoordinate B.RLoc 0) =
      (Scheme.ΓSpecIso (.of C.A_ov)).inv (C.rFin C.uFin) := by
    let _ := C.algBaseFin
    let _ : Algebra B.RLoc C.A_ov := (C.rFin.comp (algebraMap B.RLoc C.A_fin)).toAlgebra
    have hfac := colimit_ι_zero_comp_νColim_fin B (pe := pe)
    have hpre_pt := polynomialPoint_preimage_basicOpen (algebraMap B.RLoc C.A_ov) 0 (C.rFin C.uFin)
    have hpt := polynomialPoint_appLE_affineCoordinate (algebraMap B.RLoc C.A_ov) (C.rFin C.uFin) hpre_pt
    have hp : ∀ {f g : Spec (.of C.A_ov) ⟶ projectiveLine B.RLoc} (U : (projectiveLine B.RLoc).Opens) (h : f = g)
        (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U), f.appLE U ⊤ hf = g.appLE U ⊤ hg := by
      rintro _ _ _ rfl _ _; rfl
    exact (congrArg (fun φ : Γ(projectiveLine B.RLoc, _) ⟶ Γ(Spec (.of C.A_ov), _) ↦
        φ (projectiveLine.affineCoordinate B.RLoc 0))
      (hp _ hfac hpre.2.2.1.ge hpre_pt.ge)).trans hpt
  have haInf_C : algebraMap C.A_inf C.K W'.aInf =
      algebraMap C.A_inf C.K W.aInf * (algebraMap C.A_ov C.K (C.rInf C.uInf)) ^ (12 * n) := by
    have hu : (algebraMap C.A_ov C.K) (C.rInf C.uInf) =
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe))) := by
      let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      change ((projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)
        (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) : _) : LOneK (pe * m) m hmN) = _
      rw [projectiveLineNormalization.coe_infinityChartRestriction, Units.coe_integralClosureAdjoinGen]
    change (W'.aInf.1 : LOneK (pe * m) m (dvd_mul_left m pe)) = _
    rw [haInf, hu]; rfl
  exact @absColimTwistIso B.RLoc C.A_fin C.A_inf C.A_ov C.K inferInstance C.crFin C.domFin C.icFin
    C.crInf C.domInf C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf
    C.algOv C.fracOv C.rFin C.rInf C.hFin C.hInf C.openFin C.openInf C.uFin C.locFin C.uInf C.locInf
    (νColim B) hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2 W.aFin W'.aFin W.aInf W'.aInf
    (C.rFin C.uFin) (C.rInf C.uInf) w n (hj_mul_aux B (pe := pe)) (hrel_aux B W) (hrel_aux B W')
    haFin haInf_C hcoord

def twistPullbackProj1Iso (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * n))) :
    (Scheme.Modules.pullback (yZeroProj B (dvd_mul_left m pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj ⊗
        ℱ₀ B W ≅
      ℱ₀ B W' :=
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crInf; let _ := C.crOv; have _ := C.openFin; have _ := C.openInf
  let E₀ : FiniteLocallyFreeSheaf (projectiveLine B.RLoc) :=
    (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
  let E_y0 : FiniteLocallyFreeSheaf (yZero B (dvd_mul_left m pe)) :=
    (FiniteLocallyFreeSheaf.pullback (yZeroProj B (dvd_mul_left m pe))).obj E₀
  let e_ey0 : (Scheme.Modules.pullback (yZeroProj B (dvd_mul_left m pe))).obj
      (𝒪_proj1 B.RLoc (n : ℤ)).obj ≅ E_y0.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ E₀).symm
  let e_pf := (pfTensorLeftIso C.isoY0.inv E_y0).app (chartGlueDataW B W).glued
  let e_comp : ((FiniteLocallyFreeSheaf.pullback C.isoY0.inv).obj E_y0).obj ≅
      (Scheme.Modules.pullback (νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj C.isoY0.inv E_y0) ≪≫
      (Scheme.Modules.pullback C.isoY0.inv).mapIso e_ey0.symm ≪≫
      (Scheme.Modules.pullbackComp C.isoY0.inv (yZeroProj B (dvd_mul_left m pe))).app _
  (e_ey0 ⊗ᵢ Iso.refl (ℱ₀ B W)) ≪≫ e_pf ≪≫
    (Scheme.Modules.pushforward C.isoY0.inv).mapIso
      ((e_comp ⊗ᵢ Iso.refl (chartGlueDataW B W).glued) ≪≫ colimTwistIso B W W' haFin haInf)

end ChartBundleTwist

end Lib.HilbertModularForms.Silliman.DegreeOne
