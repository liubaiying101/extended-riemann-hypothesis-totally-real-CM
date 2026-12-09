module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitBaseFracEmb
import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullbackBase
import Mathlib.Algebra.CharP.Pi
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-!
# Evaluation of Segre Base Ratios in `K(Z_{c₀})` (`OrbitSegreRatioEval`)

1. `ofSection_segreRatioSection`: evaluates `segreRatioSection s₂ s₁` on
   `((orbitBaseClosure M 𝔫 c₀).point τ).left` to `(segreThetaForm s₁).1 τ / (segreThetaForm s₂).1 τ`.
2. `segreThetaForm_div_eq_orbitBaseToFracℂ`: identifies `segreThetaForm s₁ / segreThetaForm s₂`
   (`segreThetaForm s₂ ≠ 0`) with the image under `orbitBaseToFracℂ` of the function-field
   germ of `segreRatioSection s₂ s₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter HomogeneousLocalization Limits
  MvPolynomial NumberField NumberField.InfinitePlace Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
  TauCeti.MvPolynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section SegreRatioEval

private lemma ofSection_projSpaceProdSpecIso (R T : Type) [CommRing R] (t₂ t₁ : T)
    {C : CommRingCat.{0}} (p : Spec C ⟶ ProjSpace T ⨯ Spec (.of R))
    (hp : New.LandsIn p ((Limits.prod.fst : ProjSpace T ⨯ Spec (.of R) ⟶ ProjSpace T) ⁻¹ᵁ
      (ProjSpace.hyperplaneBundle T).opens t₂)) :
    New.PointFn.ofSection (Proj.awayToSection (homogeneousSubmodule T R) (X t₂)
        (Away.isLocalizationElem (mem_X R t₂) (mem_X R t₁)))
        C (p ≫ (projSpaceProdSpecIsoProjMvPoly R T).hom) =
      New.PointFn.ofSection (ProjSpace.coordSection t₂ t₁) C (p ≫ Limits.prod.fst) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule.{0} T ℤ
  let u := p ≫ (projSpaceProdSpecIsoProjMvPoly R T).hom
  let w := u ≫ (mvPolyBaseChangeIso R T).inv
  have hm1 (t : T) :
      mvPolyBaseChangeGradedHom R T (TensorProduct.tmul ℤ (1 : R) (X t)) = X t := by
    change (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R) (TensorProduct.tmul ℤ 1 (X t)) = X t
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]
  have hmv_inv : (mvPolyBaseChangeIso R T).inv =
      Proj.map (mvPolyBaseChangeGradedHom R T)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).surjective) :=
    Proj.mapIso_inv (mvPolyBaseChangeGradedHomSymm R T) (mvPolyBaseChangeGradedHom R T)
      (mvPolyBaseChangeGradedHom_rightInverse R T) (mvPolyBaseChangeGradedHom_leftInverse R T)
  have hw_bc : w ≫ Proj.baseChangeProjection 𝒜 R = p ≫ Limits.prod.fst := by
    dsimp only [w, u, projSpaceProdSpecIsoProjMvPoly, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Proj.baseChangeIso_hom_fst, Iso.inv_hom_id_assoc,
      (isPullback_projSpace_prod_spec R T).isoPullback_hom_fst]
  have hu_mv : New.LandsIn u (Proj.basicOpen (homogeneousSubmodule T R) (X t₂)) :=
    landsIn_preimage.mp ((projSpaceProdSpecIsoProjMvPoly_preimage_basicOpen R T t₂).symm ▸ hp)
  have hw_lands : New.LandsIn w (Proj.basicOpen (fun n ↦ (𝒜 n).baseChange R)
      (TauCeti.GradedAlgebra.baseChangeMap R 𝒜 (X t₂))) := by
    have hbc_pre : Proj.baseChangeProjection 𝒜 R ⁻¹ᵁ Proj.basicOpen 𝒜 (X t₂) =
        Proj.basicOpen (fun n ↦ (𝒜 n).baseChange R) (TauCeti.GradedAlgebra.baseChangeMap R 𝒜 (X t₂)) := by
      rw [Proj.baseChangeProjection_def 𝒜 R, Proj.map_preimage_basicOpen]
    rw [← hbc_pre]; exact landsIn_preimage.mpr (hw_bc.symm ▸ landsIn_preimage.mp hp)
  have hstep2 := ofSection_awayToSection_comp_projMap (mvPolyBaseChangeGradedHom R T)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).surjective)
    (Submodule.tmul_mem_baseChange_of_mem (1 : R) (mem_X ℤ t₂))
    (Submodule.tmul_mem_baseChange_of_mem (1 : R) (mem_X ℤ t₁))
    u (by rw [hm1]; exact hu_mv)
  rw [← hmv_inv] at hstep2
  change _ = New.PointFn.ofSection (Proj.awayToSection 𝒜 (X t₂)
    (Away.isLocalizationElem (mem_X ℤ t₂) (mem_X ℤ t₁))) C (p ≫ Limits.prod.fst)
  rw [← hw_bc, Proj.baseChangeProjection_def 𝒜 R,
    ofSection_awayToSection_comp_projMap _ _ (mem_X ℤ t₂) (mem_X ℤ t₁) w hw_lands]
  exact ((ofSection_awayToSection_congr (hm1 t₂) (hm1 t₁) _ _ u).symm).trans hstep2.symm

private lemma ofSection_factor_eq (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (τ : HilbertHalfSpace F)
    (c₂ c₁ : OrbitBaseFactorCoord M 𝔫 c₀)
    (hc₂ : New.LandsIn (((orbitBaseClosure M 𝔫 c₀).point τ).left ≫
        ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫ orbitBaseFactorProjHom M 𝔫 c₀ j)
      (Proj.basicOpen (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob) (X c₂))) :
    New.PointFn.ofSection
        (Proj.awayToSection (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob) (X c₂)
          (Away.isLocalizationElem (mem_X M.OGlob c₂) (mem_X M.OGlob c₁)))
        (.of ℂ) (((orbitBaseClosure M 𝔫 c₀).point τ).left ≫
          ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫ orbitBaseFactorProjHom M 𝔫 c₀ j) =
      (factorAugForm M 𝔫 c₀ j c₁).1 τ / (factorAugForm M 𝔫 c₀ j c₂).1 τ := by
  let c_j := orbitClass 𝔫 c₀ j.2
  let τ' := orbitElem M 𝔫 c₀ j.1 j.2 • τ
  let p_aug : Spec (.of ℂ) ⟶ ProjSpace (OrbitBaseFactorType M 𝔫 c₀ j.2) ⨯ Spec (.of M.OGlob) :=
    (rmAugNullCoordPoint (P.t c_j) (M.he c_j) odd_one (M.hr c_j)
      (by have := M.hr3 c_j; omega) M.ιO τ').left
  let _ : DecidableEq (OrbitQ 𝔫) := Classical.decEq _
  have h₂_ne : (factorAugForm M 𝔫 c₀ j c₂).1 τ ≠ 0 :=
    (augFactorMap_preimage M 𝔫 c₀ j τ c₂).mp hc₂
  have h₂ : c₂.1 = j.2 := by
    by_contra hne; exact h₂_ne (by simp [factorAugForm, hne])
  let u := p_aug ≫ (projSpaceProdSpecIsoProjMvPoly M.OGlob (OrbitBaseFactorType M 𝔫 c₀ j.2)).hom
  have hu_comp : u ≫ (projSigmaCoordIncl M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2) =
      ((orbitBaseClosure M 𝔫 c₀).point τ).left ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫
        orbitBaseFactorProjHom M 𝔫 c₀ j := (augFactorMap_eq M 𝔫 c₀ j τ).symm
  have hu_lands : New.LandsIn u (Proj.basicOpen (homogeneousSubmodule (OrbitBaseFactorType M 𝔫 c₀ j.2) M.OGlob)
      (projSigmaCoordGradedHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2 (X c₂))) := by
    rw [← Proj.map_preimage_basicOpen _ (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (projSigmaCoordAlgHom_surjective M.OGlob _ j.2)), ← projSigmaCoordIncl]
    exact landsIn_preimage.mpr (hu_comp.symm ▸ hc₂)
  rw [← hu_comp]
  have hf_c2 : projSigmaCoordGradedHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2 (X c₂) = X (h₂ ▸ c₂.2) := by
    change projSigmaCoordAlgHom M.OGlob _ j.2 (X c₂) = _; simp [projSigmaCoordAlgHom, h₂]
  have hstep1 := ofSection_awayToSection_comp_projMap
    (projSigmaCoordGradedHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (projSigmaCoordAlgHom_surjective M.OGlob _ j.2))
    (mem_X M.OGlob c₂) (mem_X M.OGlob c₁) u hu_lands
  rw [← projSigmaCoordIncl] at hstep1; rw [hstep1]
  by_cases h₁ : c₁.1 = j.2
  · let t₁ : OrbitBaseFactorType M 𝔫 c₀ j.2 := h₁ ▸ c₁.2
    let t₂ : OrbitBaseFactorType M 𝔫 c₀ j.2 := h₂ ▸ c₂.2
    have hf_c1 : projSigmaCoordGradedHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2 (X c₁) = X t₁ := by
      change projSigmaCoordAlgHom M.OGlob _ j.2 (X c₁) = _; simp [projSigmaCoordAlgHom, h₁, t₁]
    have h₂_rm : rmAugNullCoords (P.t c_j) (M.e c_j) 1 (M.r c_j) τ' t₂ ≠ 0 := by
      intro h0; apply h₂_ne; simp only [factorAugForm, h₂, ↓reduceDIte]
      change automorphyFactor _ _ τ * rmAugNullCoords _ _ _ _ τ' t₂ = 0; rw [h0, mul_zero]
    have hhc := rmAugNullCoordPoint_isHomogeneousCoords (P.t c_j) (M.he c_j) odd_one (M.hr c_j)
      (by have := M.hr3 c_j; omega) M.ιO τ'
    have hp_lands : New.LandsIn p_aug ((Limits.prod.fst : ProjSpace (OrbitBaseFactorType M 𝔫 c₀ j.2) ⨯
        Spec (.of M.OGlob) ⟶ _) ⁻¹ᵁ (ProjSpace.hyperplaneBundle _).opens t₂) := by
      have h := (hhc.landsIn_iff_isUnit t₂).mpr h₂_rm.isUnit
      rwa [LineBundle.pull_opens] at h
    have hconv := ofSection_awayToSection_congr (show _ = X t₂ from hf_c2) hf_c1
      ((projSigmaCoordGradedHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2).map_mem (mem_X M.OGlob c₂))
      ((projSigmaCoordGradedHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2).map_mem (mem_X M.OGlob c₁)) u
    refine hconv.trans ((ofSection_projSpaceProdSpecIso M.OGlob _ t₂ t₁ p_aug hp_lands).trans ?_)
    have htr := hhc.transition_eq_mul_inverse h₂_rm.isUnit t₁
    have htr_lhs : ((ProjSpace.hyperplaneBundle (OrbitBaseFactorType M 𝔫 c₀ j.2)).pull prod.fst).transition
        t₂ t₁ (.of ℂ) p_aug =
        New.PointFn.ofSection (ProjSpace.coordSection t₂ t₁) (.of ℂ) (p_aug ≫ prod.fst) := rfl
    rw [← htr_lhs, htr, Ring.inverse_eq_inv', ← div_eq_mul_inv]
    simp only [factorAugForm, h₁, h₂, ↓reduceDIte, gl2SlashHol]
    change rmAugNullCoords _ _ _ _ τ' t₁ / rmAugNullCoords _ _ _ _ τ' t₂ =
      (automorphyFactor _ _ τ * rmAugNullCoords _ _ _ _ τ' t₁) /
        (automorphyFactor _ _ τ * rmAugNullCoords _ _ _ _ τ' t₂)
    rw [mul_div_mul_left _ _ (haf_ne_zero M 𝔫 c₀ j τ)]
  · have hf_c10 : projSigmaCoordGradedHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2 (X c₁) = 0 := by
      change projSigmaCoordAlgHom M.OGlob _ j.2 (X c₁) = 0; simp [projSigmaCoordAlgHom, h₁]
    have halem0 : Away.isLocalizationElem ((projSigmaCoordGradedHom _ _ j.2).map_mem (mem_X M.OGlob c₂))
        ((projSigmaCoordGradedHom _ _ j.2).map_mem (mem_X M.OGlob c₁)) = 0 :=
      HomogeneousLocalization.val_injective _ (by simp [Away.isLocalizationElem, hf_c10, Localization.mk_zero])
    rw [halem0, map_zero, map_zero]
    change (0 : ℂ) = _; simp [factorAugForm, h₁]

theorem ofSection_segreRatioSection (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (s₂ s₁ : OrbitBaseSegreCoord M 𝔫 c₀) (τ : HilbertHalfSpace F)
    (hτ : (segreThetaForm M 𝔫 c₀ s₂).1 τ ≠ 0) :
    New.PointFn.ofSection (segreRatioSection M 𝔫 c₀ s₂ s₁) (.of ℂ)
        ((orbitBaseClosure M 𝔫 c₀).point τ).left =
      (segreThetaForm M 𝔫 c₀ s₁).1 τ / (segreThetaForm M 𝔫 c₀ s₂).1 τ := by
  let _ : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let φ : orbitBaseScheme M 𝔫 c₀ ⟶
      (piProj M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (OrbitBaseFactorCoord M 𝔫 c₀)).left :=
    (Pi.lift fun j ↦ (orbitBaseClosure M 𝔫 c₀).proj j ≫ orbitBaseFactorProj M 𝔫 c₀ j).left
  let P_τ := ((orbitBaseClosure M 𝔫 c₀).point τ).left
  have hP_lands := (landsIn_orbitBaseBasicOpen_iff M 𝔫 c₀ s₂ τ).mpr hτ
  have hP_pre : New.LandsIn P_τ (orbitBaseProjMap M 𝔫 c₀ ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) (X s₂)) := hP_lands
  have h_app : New.PointFn.ofSection (segreRatioSection M 𝔫 c₀ s₂ s₁) (.of ℂ) P_τ =
      New.PointFn.ofSection (Proj.awayToSection (homogeneousSubmodule _ M.OGlob) (X s₂)
        (Away.isLocalizationElem (mem_XI M.OGlob s₂) (mem_XI M.OGlob s₁))) (.of ℂ)
        ((P_τ ≫ φ) ≫ piSegre M.OGlob _ _) := by
    rw [segreRatioSection]
    erw [ofSection_appLE (orbitBaseProjMap M 𝔫 c₀)
      (le_rfl : orbitBaseBasicOpen M 𝔫 c₀ s₂ ≤ _) _ hP_lands]
    rw [orbitBaseProjMap, Category.assoc]
  let t := P_τ ≫ φ
  have ht_open : New.LandsIn t ((piSegreCover M.OGlob _ _).f s₂).opensRange := by
    rw [opensRange_piSegreCoverF]
    have h1 : New.LandsIn P_τ (φ ⁻¹ᵁ piSegreChartOpen M.OGlob s₂) := by
      rwa [orbitBaseProjMap, show (φ ≫ piSegre _ _ _) ⁻¹ᵁ _ =
        φ ⁻¹ᵁ piSegreChartOpen M.OGlob s₂ from by
          rw [Scheme.Hom.comp_preimage, piSegre_preimage_basicOpen]] at hP_pre
    exact landsIn_preimage.mp h1
  let t' : Spec (.of ℂ) ⟶ (piSegreChart M.OGlob s₂).left :=
    IsOpenImmersion.lift ((piSegreCover M.OGlob _ _).f s₂) t (by
      rintro _ ⟨x, rfl⟩; exact ht_open (Set.mem_univ x))
  have ht'_fac : t' ≫ (piSegreCover M.OGlob _ _).f s₂ = t :=
    IsOpenImmersion.lift_fac ((piSegreCover M.OGlob _ _).f s₂) t _
  have hu_i : IsUnit (piSegreChartEval M.OGlob s₂ (X s₂)) := by simp [piSegreChartEval]
  have hcomp_seg : t ≫ piSegre M.OGlob _ _ =
      (t' ≫ (piSegreChart M.OGlob s₂).left.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule _ M.OGlob)
          (piSegreChartEval M.OGlob s₂) (f := X s₂) hu_i))) ≫
        Proj.awayι (homogeneousSubmodule _ M.OGlob) (X s₂) (mem_XI M.OGlob s₂) one_pos := by
    rw [← ht'_fac, Category.assoc, piSegreCover_f_piSegre, piSegreChartHom]
    simpa [Category.assoc] using congrArg (t' ≫ ·)
      (Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := homogeneousSubmodule _ M.OGlob)
        (piSegreChartEval M.OGlob s₂) (piSegreChartEval_irrelevant M.OGlob s₂) one_pos (mem_XI M.OGlob s₂) hu_i)
  have hlhs : New.PointFn.ofSection (Proj.awayToSection (homogeneousSubmodule _ M.OGlob) (X s₂)
        (Away.isLocalizationElem (mem_XI M.OGlob s₂) (mem_XI M.OGlob s₁))) (.of ℂ) (t ≫ piSegre M.OGlob _ _) =
      ((t'.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom) (piSegreChartSection M.OGlob s₂ s₁) := by
    rw [hcomp_seg, ofSection_awayToSection_comp_awayι]
    have hspec : (Scheme.ΓSpecIso _).inv ≫
          (t' ≫ (piSegreChart M.OGlob s₂).left.toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule _ M.OGlob)
              (piSegreChartEval M.OGlob s₂) (f := X s₂) hu_i))).appTop ≫
          (Scheme.ΓSpecIso (.of ℂ)).hom =
        CommRingCat.ofHom (Away.lift (homogeneousSubmodule _ M.OGlob)
          (piSegreChartEval M.OGlob s₂) (f := X s₂) hu_i) ≫
          t'.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom := by
      simp only [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc,
        Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
    rw [hspec]
    change (t'.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom
      (Away.lift (homogeneousSubmodule _ M.OGlob) (piSegreChartEval M.OGlob s₂) (f := X s₂) hu_i
        (Away.isLocalizationElem (mem_XI M.OGlob s₂) (mem_XI M.OGlob s₁))) = _
    rw [isLocalizationElem_X (R := M.OGlob) s₂ s₁, awayXRatio_def, Away.lift_mk]
    simp [piSegreChartEval]
  have hpi_j (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      t ≫ (Pi.π (fun _ ↦ Over.mk (Proj.toSpecCoeff
          (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob))) j).left =
        P_τ ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫ orbitBaseFactorProjHom M 𝔫 c₀ j := by
    change P_τ ≫ ((Pi.lift fun j ↦ (orbitBaseClosure M 𝔫 c₀).proj j ≫ orbitBaseFactorProj M 𝔫 c₀ j) ≫
      Pi.π _ j).left = _; simp [orbitBaseFactorProj]
  have hrhs : ∏ j ∈ orbitSegreFinset M 𝔫 c₀, (factorAugForm M 𝔫 c₀ j (s₁ j)).1 τ /
        (factorAugForm M 𝔫 c₀ j (s₂ j)).1 τ =
      ((t'.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom) (piSegreChartSection M.OGlob s₂ s₁) := by
    rw [piSegreChartSection, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hc₂ : New.LandsIn (t ≫ (Pi.π (fun _ ↦ Over.mk (Proj.toSpecCoeff
          (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob))) j).left)
        (Proj.basicOpen (homogeneousSubmodule _ M.OGlob) (X (s₂ j))) := by
      have h1 : New.LandsIn P_τ (φ ⁻¹ᵁ piSegreChartOpen M.OGlob s₂) := by
        rwa [orbitBaseProjMap, show (φ ≫ piSegre M.OGlob _ _) ⁻¹ᵁ _ = φ ⁻¹ᵁ piSegreChartOpen M.OGlob s₂ from by
          rw [Scheme.Hom.comp_preimage, piSegre_preimage_basicOpen]] at hP_pre
      intro x _; exact (mem_piSegreChartOpen_iff M.OGlob s₂ _).mp (landsIn_preimage.mp h1 trivial) j
    rw [hpi_j j] at hc₂
    rw [← ofSection_factor_eq M 𝔫 c₀ j τ (s₂ j) (s₁ j) hc₂, ← hpi_j j]
    have hcomp_j : t ≫ (Pi.π (fun _ ↦ Over.mk (Proj.toSpecCoeff
          (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob))) j).left =
        (t' ≫ (Pi.π _ j : piSegreChart M.OGlob s₂ ⟶ _).left) ≫
          Proj.awayι (homogeneousSubmodule _ M.OGlob) (X (s₂ j)) (mem_X M.OGlob (s₂ j)) one_pos := by
      rw [← ht'_fac, Category.assoc, Category.assoc]; congr 1
      change ((piSegreCoverF M.OGlob s₂) ≫ Pi.π _ j).left = _; simp [piSegreCoverF]
    rw [hcomp_j, ofSection_awayToSection_comp_awayι, isLocalizationElem_X]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [h_app, hlhs, ← hrhs, segreThetaForm_apply, segreThetaForm_apply, Finset.prod_div_distrib]

theorem segreThetaForm_div_eq_orbitBaseToFracℂ (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (s₂ s₁ : OrbitBaseSegreCoord M 𝔫 c₀) (hs₂ : segreThetaForm M 𝔫 c₀ s₂ ≠ 0) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    ∃ _ : Nonempty (orbitBaseBasicOpen M 𝔫 c₀ s₂),
      orbitBaseToFracℂ M 𝔫 c₀
          ((orbitBaseScheme M 𝔫 c₀).germToFunctionField (orbitBaseBasicOpen M 𝔫 c₀ s₂)
            (segreRatioSection M 𝔫 c₀ s₂ s₁)) =
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
            (segreThetaForm M 𝔫 c₀ s₁) /
          algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
            (segreThetaForm M 𝔫 c₀ s₂) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  obtain ⟨τ_nz, hτ_nz⟩ : ∃ τ, (segreThetaForm M 𝔫 c₀ s₂).1 τ ≠ 0 := by
    by_contra! hall; exact hs₂ (Subtype.ext (funext hall))
  have hne : Nonempty (orbitBaseBasicOpen M 𝔫 c₀ s₂) :=
    ⟨⟨((orbitBaseClosure M 𝔫 c₀).point τ_nz).left (IsLocalRing.closedPoint ℂ),
      (landsIn_orbitBaseBasicOpen_iff M 𝔫 c₀ s₂ τ_nz).mpr hτ_nz trivial⟩⟩
  refine ⟨hne, ?_⟩
  let qd := stdBaseQD M 𝔫 c₀; let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let Z := orbitBaseScheme M 𝔫 c₀; let π := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
  let : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  let : Nonempty (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂) :=
    ⟨⟨genericPoint U', by
      change π (genericPoint U') ∈ orbitBaseBasicOpen M 𝔫 c₀ s₂
      rw [genericPoint_map_of_isDominant]
      exact Scheme.genericPoint_mem (orbitBaseBasicOpen M 𝔫 c₀ s₂)⟩⟩
  have hτ₀_Z : New.LandsIn ((orbitBaseClosure M 𝔫 c₀).point qd.ch.τ₀).left (orbitBaseBasicOpen M 𝔫 c₀ s₂) := by
    intro (x : Spec (.of ℂ)) _
    have hpt : ((orbitBaseClosure M 𝔫 c₀).point qd.ch.τ₀).left =
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left ≫ π :=
      (congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) qd.ch.τ₀)).symm
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    change ((orbitBaseClosure M 𝔫 c₀).point qd.ch.τ₀).left x ∈ orbitBaseBasicOpen M 𝔫 c₀ s₂
    rw [hpt, Scheme.Hom.comp_apply, hx, qd.ch.hτ₀_gen, genericPoint_map_of_isDominant]
    exact Scheme.genericPoint_mem (orbitBaseBasicOpen M 𝔫 c₀ s₂)
  have hs₂_τ₀ : (segreThetaForm M 𝔫 c₀ s₂).1 qd.ch.τ₀ ≠ 0 :=
    (landsIn_orbitBaseBasicOpen_iff M 𝔫 c₀ s₂ qd.ch.τ₀).mp hτ₀_Z
  let : IsDomain Γ(U', qd.ch.W_K1) :=
    Function.Injective.isDomain (orbitK1ChartToFracℂ M 𝔫 c₀) (orbitK1ChartToFracℂ_injective M 𝔫 c₀)
  let : Algebra Γ(U', qd.ch.W_K1) U'.functionField := (U'.germToFunctionField qd.ch.W_K1).hom.toAlgebra
  let : IsFractionRing Γ(U', qd.ch.W_K1) U'.functionField :=
    functionField_isFractionRing_of_isAffineOpen U' qd.ch.W_K1 qd.ch.hW_K1_aff
  let r_sec := π.appLE (orbitBaseBasicOpen M 𝔫 c₀ s₂) (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂)
    le_rfl (segreRatioSection M 𝔫 c₀ s₂ s₁)
  have h_dom : (dominantFunctionFieldMap π).hom
      ((Z.germToFunctionField (orbitBaseBasicOpen M 𝔫 c₀ s₂)).hom (segreRatioSection M 𝔫 c₀ s₂ s₁)) =
      (U'.germToFunctionField (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂)).hom r_sec := by
    have h := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap π
      (orbitBaseBasicOpen M 𝔫 c₀ s₂)) (segreRatioSection M 𝔫 c₀ s₂ s₁)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE] at h
    exact h
  obtain ⟨⟨a, s⟩, hab⟩ := IsLocalization.mk'_surjective (Γ(U', qd.ch.W_K1))⁰
    ((U'.germToFunctionField (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂)).hom r_sec)
  have hgb : (U'.germToFunctionField (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂)).hom r_sec =
      (U'.germToFunctionField qd.ch.W_K1).hom a / (U'.germToFunctionField qd.ch.W_K1).hom s.1 := by
    rw [← hab]; exact IsFractionRing.mk'_eq_div s
  have hres_eq : (U'.presheaf.map (homOfLE (inf_le_left :
        (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂) ⊓ qd.ch.W_K1 ≤ π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂)).op) r_sec *
      (U'.presheaf.map (homOfLE inf_le_right).op) s.1 =
      (U'.presheaf.map (homOfLE inf_le_right).op) a := by
    let V := (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂) ⊓ qd.ch.W_K1
    have : Nonempty V := ⟨⟨genericPoint U', ⟨Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩⟩⟩
    apply U'.germToFunctionField_injective V
    have hs0 : (U'.germToFunctionField qd.ch.W_K1).hom s.1 ≠ 0 :=
      (map_ne_zero_iff _ (U'.germToFunctionField_injective qd.ch.W_K1)).mpr (nonZeroDivisors.ne_zero s.2)
    have hrl : (U'.germToFunctionField V).hom ((U'.presheaf.map (homOfLE (inf_le_left : V ≤ _)).op) r_sec) =
        (U'.germToFunctionField (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂)).hom r_sec :=
      ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE (inf_le_left : V ≤ _))
        (genericPoint U') (Scheme.genericPoint_mem V)) r_sec
    have hrr (x) : (U'.germToFunctionField V).hom ((U'.presheaf.map (homOfLE (inf_le_right : V ≤ _)).op) x) =
        (U'.germToFunctionField qd.ch.W_K1).hom x :=
      ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE (inf_le_right : V ≤ _))
        (genericPoint U') (Scheme.genericPoint_mem V)) x
    rw [map_mul, hrl, hrr, hrr, hgb, div_mul_cancel₀ _ hs0]
  let aN := chartHolNum M 𝔫 c₀ a; let aD := chartHolDen M 𝔫 c₀ a
  let sN := chartHolNum M 𝔫 c₀ s.1; let sD := chartHolDen M 𝔫 c₀ s.1
  have haD := chartHolDen_ne_zero M 𝔫 c₀ a
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  have hsN : sN ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero s.2 (orbitK1ChartToFracℂ_injective M 𝔫 c₀ (by
    have hval : orbitK1ChartToFracℂ M 𝔫 c₀ s.1 = ιH sN / ιH sD := rfl
    rw [hval, h0, ιH.map_zero, zero_div, map_zero]))
  change orbitK1ToFracℂ M 𝔫 c₀ ((dominantFunctionFieldMap π).hom _) = _
  rw [h_dom, hgb, map_div₀, orbitK1ToFracℂ_germ, orbitK1ToFracℂ_germ]
  change (ιH aN / ιH aD) / (ιH sN / ιH sD) = ιH (segreThetaForm M 𝔫 c₀ s₁) / ιH (segreThetaForm M 𝔫 c₀ s₂)
  rw [show (ιH aN / ιH aD) / (ιH sN / ιH sD) = ιH (aN * sD) / ιH (aD * sN) by
    simp only [map_mul, div_eq_mul_inv, mul_inv, inv_inv]; ring]
  have hden1 : ιH (aD * sN) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mul_ne_zero haD hsN)
  have hden2 : ιH (segreThetaForm M 𝔫 c₀ s₂) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hs₂
  rw [div_eq_div_iff hden1 hden2, ← ιH.map_mul, ← ιH.map_mul]; congr 1; rw [← sub_eq_zero]
  have hs₂_nhd : ∀ᶠ z : InfinitePlace F → ℂ in 𝓝 (fun w ↦ (qd.ch.τ₀ w : ℂ)),
      (segreThetaForm M 𝔫 c₀ s₂).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≠ 0 :=
    (((segreThetaForm M 𝔫 c₀ s₂).2.continuousOn _ fun w ↦ (qd.ch.τ₀ w).im_pos).continuousAt
      (isOpen_halfSpaceSet.mem_nhds fun w ↦ (qd.ch.τ₀ w).im_pos)).tendsto.eventually
      (isOpen_ne.mem_nhds (by
        change (segreThetaForm M 𝔫 c₀ s₂).1 (fun w ↦ UpperHalfPlane.ofComplex (qd.ch.τ₀ w : ℂ)) ≠ 0
        rwa [show (fun w ↦ UpperHalfPlane.ofComplex (qd.ch.τ₀ w : ℂ)) = qd.ch.τ₀ from
          funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (qd.ch.τ₀ w).im_pos]))
  refine holomorphic_eq_zero_of_nhd (τ₀ := qd.ch.τ₀) ?_
  filter_upwards [qd.ch.hW_K1_nhd qd.ch.τ₀ qd.ch.hW_K1_pt, hs₂_nhd] with z hzW hzs2
  let τz := fun w ↦ UpperHalfPlane.ofComplex (z w)
  have hzZ : New.LandsIn ((orbitBaseClosure M 𝔫 c₀).point τz).left (orbitBaseBasicOpen M 𝔫 c₀ s₂) :=
    (landsIn_orbitBaseBasicOpen_iff M 𝔫 c₀ s₂ τz).mpr hzs2
  have hzπ : New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τz).left
      (π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂) := by
    rw [landsIn_preimage]; change New.LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τz) ≫
      orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left _
    rwa [orbitK1ToBase_point]
  have hinf : New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τz).left
      ((π ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s₂) ⊓ qd.ch.W_K1) := landsIn_inf.2 ⟨hzπ, hzW⟩
  have h_pt := congrArg (fun u ↦ New.PointFn.ofSection u (.of ℂ)
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τz).left) hres_eq
  rw [map_mul] at h_pt
  change New.PointFn.ofSection _ (.of ℂ) _ * New.PointFn.ofSection _ (.of ℂ) _ = _ at h_pt
  rw [PointFn.ofSection_map _ (homOfLE inf_le_left).op hinf,
    PointFn.ofSection_map _ (homOfLE inf_le_right).op hinf,
    PointFn.ofSection_map _ (homOfLE inf_le_right).op hinf] at h_pt
  have hr_ev : New.PointFn.ofSection r_sec (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τz).left =
      (segreThetaForm M 𝔫 c₀ s₁).1 τz / (segreThetaForm M 𝔫 c₀ s₂).1 τz := by
    rw [show r_sec = π.appLE _ _ le_rfl (segreRatioSection M 𝔫 c₀ s₂ s₁) from rfl,
      PointFn.ofSection_appLE π le_rfl _ hzπ, ← Over.comp_left, orbitK1ToBase_point]
    exact ofSection_segreRatioSection M 𝔫 c₀ s₂ s₁ τz hzs2
  change aN.1 τz * sD.1 τz * (segreThetaForm M 𝔫 c₀ s₂).1 τz -
      (segreThetaForm M 𝔫 c₀ s₁).1 τz * (aD.1 τz * sN.1 τz) = 0
  rw [(chartHol_eval M 𝔫 c₀ a τz hzW).2, (chartHol_eval M 𝔫 c₀ s.1 τz hzW).2, ← h_pt, hr_ev]
  dsimp only [aD, sD, qd, τz] at hzs2 ⊢; field_simp [hzs2]; ring

end SegreRatioEval

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
