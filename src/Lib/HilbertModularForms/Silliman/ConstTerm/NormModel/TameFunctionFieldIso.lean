module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullFiniteCriterion
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Birational Function-Field Equivalence `K(M.Y c) ≃+* K((M.X c).U_ab)` (`TameFunctionFieldIso`)

Proves:
1. `finiteDimensional_C_aug_over_C0_aug`: `FiniteDimensional K(M.C0_aug c) K(M.C_aug c)`.
2. `bijective_ψ_Y_to_C_aug`: `Function.Bijective (ψ_Y_to_C_aug M c).hom`.
3. `bijective_ψ_Y_to_Uab`: `Function.Bijective (ψ_Y_to_Uab M c)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section TameFunctionFieldIso

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma finiteDimensional_of_fractionRing_aux (R S K L : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] [Field K] [Field L] [Algebra R K] [Algebra S L]
    [IsFractionRing S L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [IsScalarTower R S L] : FiniteDimensional K L := by
  obtain ⟨t, ht⟩ := Module.finite_def.mp ‹Module.Finite R S›
  set A := Algebra.adjoin K (Set.range (algebraMap S L))
  have hfg : A.toSubmodule.FG := by
    suffices A.toSubmodule = Submodule.span K (algebraMap S L '' t) from
      this ▸ Submodule.fg_span (t.finite_toSet.image _)
    refine le_antisymm ((Algebra.adjoin_toSubmodule_le K).mpr ?_)
      (Submodule.span_le.mpr ((Set.image_subset_range _ _).trans Algebra.subset_adjoin))
    rw [← MonoidHom.coe_mrange, Submonoid.closure_eq]
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_subset_span R K _
      (Submodule.map_mem_span_algebraMap_image x _ (ht ▸ Submodule.mem_top))
  have htop : A = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have hb : algebraMap S L b ∈ A := Algebra.subset_adjoin ⟨b, rfl⟩
    rw [div_eq_mul_inv]
    exact A.mul_mem (Algebra.subset_adjoin ⟨a, rfl⟩) <| Algebra.adjoin_le
      (Set.singleton_subset_iff.mpr hb) (IsIntegral.of_mem_of_fg A hfg _ hb).inv_mem_adjoin
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact Module.finite_def.mpr hfg

lemma isIntegral_C_aug (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left :=
  (rmAugMinCompactData (M.X c) (M.C_aug c)).integral_up

lemma isIntegral_C0_aug (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (M.C0_aug c).scheme.left :=
  (rmAugMinCompactData (M.X c) (M.C_aug c)).integral_lo

lemma isDominant_tame_rmAugProjNull (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) : IsDominant (rmAugProjNull (M.C_aug c)).left :=
  (rmAugMinCompactData (M.X c) (M.C_aug c)).dominant_π

theorem finiteDimensional_C_aug_over_C0_aug (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug M c
    letI : AlgebraicGeometry.IsIntegral (M.C0_aug c).scheme.left := isIntegral_C0_aug M c
    letI : IsDominant (rmAugProjNull (M.C_aug c)).left := isDominant_tame_rmAugProjNull M c
    letI : Algebra (M.C0_aug c).scheme.left.functionField
        (M.C_aug c).scheme.left.functionField :=
      (dominantFunctionFieldMap (rmAugProjNull (M.C_aug c)).left).hom.toAlgebra
    FiniteDimensional (M.C0_aug c).scheme.left.functionField
      (M.C_aug c).scheme.left.functionField := by
  have : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug M c
  have : AlgebraicGeometry.IsIntegral (M.C0_aug c).scheme.left := isIntegral_C0_aug M c
  have : IsDominant (rmAugProjNull (M.C_aug c)).left := isDominant_tame_rmAugProjNull M c
  let D := rmAugMinCompactData (M.X c) (M.C_aug c)
  have : AlgebraicGeometry.IsIntegral D.X_up.left := isIntegral_C_aug M c
  have : AlgebraicGeometry.IsIntegral D.X_lo.left := isIntegral_C0_aug M c
  have : IsDominant D.π.left := isDominant_tame_rmAugProjNull M c
  have h_eq := D.U_eq_preimage_compl (M.hA3 c)
  have h_fin_res := D.isFinite_resLE (M.hA3 c)
  let g := D.π.left.resLE D.C_finCompl D.U h_eq.le
  let x₀ : D.U.toScheme := D.ηU (IsLocalRing.closedPoint ℂ)
  obtain ⟨W, hW, hv₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : D.C_finCompl.toScheme.Opens)) (Set.mem_univ (g x₀))
  let W₀ : D.X_lo.left.Opens := D.C_finCompl.ι ''ᵁ W
  let U₀ : D.X_up.left.Opens := D.U.ι ''ᵁ (g ⁻¹ᵁ W)
  have hW₀ : IsAffineOpen W₀ := hW.image_of_isOpenImmersion D.C_finCompl.ι
  have hU₀ : IsAffineOpen U₀ := (hW.preimage g).image_of_isOpenImmersion D.U.ι
  have : Nonempty W₀ := ⟨⟨D.C_finCompl.ι (g x₀), ⟨g x₀, hv₀, rfl⟩⟩⟩
  have : Nonempty U₀ := ⟨⟨D.U.ι x₀, ⟨x₀, hv₀, rfl⟩⟩⟩
  have h_res : g ≫ D.C_finCompl.ι = D.U.ι ≫ D.π.left :=
    Scheme.Hom.resLE_comp_ι D.π.left h_eq.le
  have h_sub : U₀ ≤ D.π.left ⁻¹ᵁ W₀ := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨g u, hu, ?_⟩
    have hpt := congrArg (fun m : D.U.toScheme ⟶ D.X_lo.left ↦ m u) h_res
    simpa [Scheme.Hom.comp_apply] using hpt
  have h_app : D.π.left.appLE W₀ U₀ h_sub =
      (D.C_finCompl.ι.appIso W).hom ≫ g.app W ≫ (D.U.ι.appIso (g ⁻¹ᵁ W)).inv := by
    rw [← cancel_mono (D.U.ι.appIso (g ⁻¹ᵁ W)).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom',
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE, Scheme.Hom.appLE, Scheme.Hom.congr_app h_res.symm W₀, Category.assoc,
      ← Functor.map_comp, ← op_comp]
    rfl
  let : Algebra Γ(D.X_lo.left, W₀) Γ(D.X_up.left, U₀) :=
    (D.π.left.appLE W₀ U₀ h_sub).hom.toAlgebra
  have h_fin_ring : (D.π.left.appLE W₀ U₀ h_sub).hom.Finite := by
    rw [h_app, CommRingCat.hom_comp, CommRingCat.hom_comp]
    refine RingHom.Finite.comp ?_
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (D.C_finCompl.ι.appIso W).hom).2)
    exact RingHom.Finite.comp
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (D.U.ι.appIso (g ⁻¹ᵁ W)).inv).2)
      (g.finite_app W hW)
  have : Module.Finite Γ(D.X_lo.left, W₀) Γ(D.X_up.left, U₀) :=
    RingHom.finite_algebraMap.mp h_fin_ring
  let φ := dominantFunctionFieldMap (rmAugProjNull (M.C_aug c)).left
  let : Algebra D.X_lo.left.functionField D.X_up.left.functionField := φ.hom.toAlgebra
  let : Algebra Γ(D.X_lo.left, W₀) D.X_up.left.functionField :=
    (D.π.left.appLE W₀ U₀ h_sub ≫ D.X_up.left.germToFunctionField U₀).hom.toAlgebra
  have : IsScalarTower Γ(D.X_lo.left, W₀) Γ(D.X_up.left, U₀) D.X_up.left.functionField :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(D.X_lo.left, W₀) D.X_lo.left.functionField
      D.X_up.left.functionField := by
    refine .of_algebraMap_eq' ?_
    have h_germ : D.π.left.appLE W₀ U₀ h_sub ≫ D.X_up.left.germToFunctionField U₀ =
        D.X_lo.left.germToFunctionField W₀ ≫ φ := by
      have : Nonempty (D.π.left ⁻¹ᵁ W₀) := ⟨⟨D.U.ι x₀, h_sub ⟨x₀, hv₀, rfl⟩⟩⟩
      have h_res_germ : D.π.left.appLE W₀ U₀ h_sub ≫ D.X_up.left.germToFunctionField U₀ =
          D.π.left.app W₀ ≫ D.X_up.left.germToFunctionField (D.π.left ⁻¹ᵁ W₀) := by
        simp only [Scheme.germToFunctionField, Scheme.Hom.appLE, Category.assoc]
        rw [D.X_up.left.presheaf.germ_res]
      rw [h_res_germ]
      exact (germToFunctionField_comp_dominantFunctionFieldMap D.π.left W₀).symm
    change (D.π.left.appLE W₀ U₀ h_sub ≫ D.X_up.left.germToFunctionField U₀).hom =
      φ.hom.comp (D.X_lo.left.germToFunctionField W₀).hom
    exact congrArg CommRingCat.Hom.hom h_germ
  have := functionField_isFractionRing_of_isAffineOpen D.X_lo.left W₀ hW₀
  have := functionField_isFractionRing_of_isAffineOpen D.X_up.left U₀ hU₀
  exact finiteDimensional_of_fractionRing_aux Γ(D.X_lo.left, W₀) Γ(D.X_up.left, U₀)
    D.X_lo.left.functionField D.X_up.left.functionField

theorem bijective_ψ_Y_to_C_aug (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) : Function.Bijective (ψ_Y_to_C_aug M c).hom := by
  let D := rmAugMinCompactData (M.X c) (M.C_aug c)
  have : AlgebraicGeometry.IsIntegral D.X_up.left := isIntegral_C_aug M c
  have : AlgebraicGeometry.IsIntegral D.X_lo.left := isIntegral_C0_aug M c
  have : IsDominant D.π.left := isDominant_tame_rmAugProjNull M c
  have : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let K₀ := D.X_lo.left.functionField
  let K_aug := D.X_up.left.functionField
  let φ := dominantFunctionFieldMap D.π.left
  have h_gen_eq : Spec.map φ ≫ D.X_lo.left.fromSpecStalk (genericPoint D.X_lo.left) = D.genMap := by
    dsimp [MinCompactData.genMap, φ, dominantFunctionFieldMap]
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  obtain ⟨W₀, hW₀_aff, hW₀_pt⟩ := exists_isAffineOpen_landsIn D.genMap
  have hW₀_ne : Nonempty W₀ := ⟨⟨D.genMap (IsLocalRing.closedPoint K_aug), hW₀_pt trivial⟩⟩
  have hpre_gen : D.genMap ⁻¹ᵁ W₀ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K_aug)]
    exact hW₀_pt trivial
  let e_top : Γ(Spec (.of K_aug), D.genMap ⁻¹ᵁ W₀) ≅ .of K_aug :=
    (Spec (.of K_aug)).presheaf.mapIso (eqToIso hpre_gen.symm).op ≪≫ Scheme.ΓSpecIso (.of K_aug)
  let e_K : Γ(Spec (.of K_aug), D.genMap ⁻¹ᵁ W₀) ≃+* K_aug := e_top.commRingCatIsoToRingEquiv
  have h_app_comp : D.genMap.app W₀ ≫ e_top.hom = D.X_lo.left.germToFunctionField W₀ ≫ φ := by
    have h_le : D.genMap.app W₀ ≫ e_top.hom =
        D.genMap.appLE W₀ ⊤ hpre_gen.ge ≫ (Scheme.ΓSpecIso (.of K_aug)).hom := rfl
    have hpre_st : D.X_lo.left.fromSpecStalk (genericPoint D.X_lo.left) ⁻¹ᵁ W₀ = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ by
        change (D.X_lo.left.fromSpecStalk (genericPoint D.X_lo.left)) x ∈ W₀
        rw [Subsingleton.elim x (IsLocalRing.closedPoint _), Scheme.fromSpecStalk_closedPoint]
        exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W₀
    rw [h_le, show D.genMap.appLE W₀ ⊤ hpre_gen.ge =
        (Spec.map φ ≫ D.X_lo.left.fromSpecStalk (genericPoint D.X_lo.left)).appLE W₀ ⊤ (by
          rw [h_gen_eq]; exact hpre_gen.ge) from by congr 1; exact h_gen_eq.symm,
      ← Scheme.Hom.appLE_comp_appLE (Spec.map φ) _ W₀ ⊤ ⊤ hpre_st.ge le_top]
    have h_st := Scheme.fromSpecStalk_app (X := D.X_lo.left)
      (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W₀)
    have h1 : (D.X_lo.left.fromSpecStalk (genericPoint D.X_lo.left)).appLE W₀ ⊤ hpre_st.ge =
        D.X_lo.left.germToFunctionField W₀ ≫ (Scheme.ΓSpecIso (.of K₀)).inv := by
      change _ ≫ (Spec _).presheaf.map _ = _
      rw [h_st, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
    have h2 : (Spec.map φ).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (.of K_aug)).hom =
        (Scheme.ΓSpecIso (.of K₀)).hom ≫ φ := by
      simp [Scheme.Hom.appLE]
      exact Scheme.ΓSpecIso_naturality φ
    rw [Category.assoc, h2, h1, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso (.of K₀)).inv,
      Iso.inv_hom_id, Category.id_comp]
  let : Algebra Γ(D.X_lo.left, W₀) K_aug :=
    (e_K.toRingHom.comp (D.genMap.app W₀).hom).toAlgebra
  let : Algebra K₀ K_aug := φ.hom.toAlgebra
  let : Algebra Γ(D.X_lo.left, W₀) K₀ := (D.X_lo.left.germToFunctionField W₀).hom.toAlgebra
  have : IsScalarTower Γ(D.X_lo.left, W₀) K₀ K_aug := .of_algebraMap_eq' <| by
    change (D.genMap.app W₀ ≫ e_top.hom).hom =
      φ.hom.comp (D.X_lo.left.germToFunctionField W₀).hom
    exact congrArg CommRingCat.Hom.hom h_app_comp
  have : FiniteDimensional K₀ K_aug := by
    dsimp only [K₀, K_aug, D, rmAugMinCompactData]
    exact finiteDimensional_C_aug_over_C0_aug M c
  have : IsFractionRing Γ(D.X_lo.left, W₀) K₀ :=
    functionField_isFractionRing_of_isAffineOpen D.X_lo.left W₀ hW₀_aff
  have : IsFractionRing (integralClosure Γ(D.X_lo.left, W₀) K_aug) K_aug :=
    integralClosure.isFractionRing_of_finite_extension K₀ K_aug
  let ψ_norm : D.genMap.normalization.functionField ⟶ .of K_aug := ψ_Y_to_C_aug M c
  have : AlgebraicGeometry.IsIntegral D.genMap.normalization :=
    by change AlgebraicGeometry.IsIntegral (M.Y c); infer_instance
  let V_norm : D.genMap.normalization.Opens := D.genMap.fromNormalization ⁻¹ᵁ W₀
  have hpre_toNorm : D.genMap.toNormalization ⁻¹ᵁ V_norm = D.genMap ⁻¹ᵁ W₀ := by
    simp [V_norm, ← Scheme.Hom.comp_preimage]
  have hV_ne : Nonempty V_norm := ⟨⟨D.genMap.toNormalization (IsLocalRing.closedPoint K_aug), by
    change (D.genMap.toNormalization ≫ D.genMap.fromNormalization)
      (IsLocalRing.closedPoint K_aug) ∈ W₀
    rw [D.genMap.toNormalization_fromNormalization]; exact hW₀_pt trivial⟩⟩
  have h_gen_norm : D.genMap.normalization.germToFunctionField V_norm ≫ ψ_norm =
      D.genMap.toNormalization.appLE V_norm (D.genMap ⁻¹ᵁ W₀) hpre_toNorm.ge ≫ e_top.hom := by
    have hspec : D.genMap.toNormalization =
        Spec.map ψ_norm ≫
          D.genMap.normalization.fromSpecStalk (genericPoint D.genMap.normalization) :=
      (ψ_Y_to_C_aug_spec M c).symm
    have hV_gen : genericPoint D.genMap.normalization ∈ V_norm :=
      TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V_norm
    have h_st := Scheme.fromSpecStalk_app (X := D.genMap.normalization) hV_gen
    have h_lhs : D.genMap.toNormalization.appLE V_norm (D.genMap ⁻¹ᵁ W₀) hpre_toNorm.ge ≫ e_top.hom =
        D.genMap.toNormalization.appLE V_norm ⊤ (hpre_gen.symm.le.trans hpre_toNorm.symm.le) ≫
          (Scheme.ΓSpecIso (.of K_aug)).hom := by
      simp only [e_top, Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appLE, Category.assoc]
      rfl
    have hpre_st_Y : D.genMap.normalization.fromSpecStalk
        (genericPoint D.genMap.normalization) ⁻¹ᵁ V_norm = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ by
        change (D.genMap.normalization.fromSpecStalk (genericPoint D.genMap.normalization)) x ∈ V_norm
        rw [Subsingleton.elim x (IsLocalRing.closedPoint _), Scheme.fromSpecStalk_closedPoint]
        exact hV_gen
    rw [h_lhs]
    have happ_eq : D.genMap.toNormalization.appLE V_norm ⊤ (hpre_gen.symm.le.trans hpre_toNorm.symm.le) =
        (Spec.map ψ_norm ≫
          D.genMap.normalization.fromSpecStalk (genericPoint D.genMap.normalization)).appLE V_norm ⊤
          (by rw [← hspec]; exact hpre_gen.symm.le.trans hpre_toNorm.symm.le) := by
      congr 1
    rw [happ_eq, ← Scheme.Hom.appLE_comp_appLE (Spec.map ψ_norm) _ V_norm ⊤ ⊤ hpre_st_Y.ge le_top]
    have h1 : (D.genMap.normalization.fromSpecStalk
          (genericPoint D.genMap.normalization)).appLE V_norm ⊤ hpre_st_Y.ge =
        D.genMap.normalization.germToFunctionField V_norm ≫
          (Scheme.ΓSpecIso (.of D.genMap.normalization.functionField)).inv := by
      change _ ≫ (Spec _).presheaf.map _ = _
      rw [h_st, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
    have h2 : (Spec.map ψ_norm).appLE ⊤ ⊤ le_top ≫
          (Scheme.ΓSpecIso (.of K_aug)).hom =
        (Scheme.ΓSpecIso (.of D.genMap.normalization.functionField)).hom ≫ ψ_norm := by
      simp [Scheme.Hom.appLE]
      exact Scheme.ΓSpecIso_naturality ψ_norm
    rw [Category.assoc, h2, h1, Category.assoc,
      ← Category.assoc (Scheme.ΓSpecIso (.of D.genMap.normalization.functionField)).inv,
      Iso.inv_hom_id, Category.id_comp]
  let : Algebra Γ(D.X_lo.left, W₀) Γ(Spec (.of K_aug), D.genMap ⁻¹ᵁ W₀) :=
    (D.genMap.app W₀).hom.toAlgebra
  have hnorm := D.genMap.normalizationObjIso_hom_val hW₀_aff
  have h_range_int : ∀ x ∈ integralClosure Γ(D.X_lo.left, W₀) K_aug,
      x ∈ Set.range ψ_norm.hom := by
    intro x hx
    have hx' : e_K.symm x ∈ integralClosure Γ(D.X_lo.left, W₀) Γ(Spec (.of K_aug), D.genMap ⁻¹ᵁ W₀) := by
      rw [mem_integralClosure_iff] at hx ⊢
      obtain ⟨p, hp_mon, hp_ev⟩ := hx
      refine ⟨p, hp_mon, ?_⟩
      have h_hom := Polynomial.hom_eval₂ p
        (algebraMap Γ(D.X_lo.left, W₀) K_aug) e_K.symm.toRingHom x
      rw [hp_ev, map_zero] at h_hom
      rw [show e_K.symm.toRingHom x = e_K.symm x from rfl] at h_hom
      convert h_hom.symm using 2
      ext a; exact (e_K.symm_apply_apply ((D.genMap.app W₀).hom a)).symm
    let y : Γ(D.genMap.normalization, V_norm) := (D.genMap.normalizationObjIso hW₀_aff).inv ⟨e_K.symm x, hx'⟩
    refine ⟨D.genMap.normalization.germToFunctionField V_norm y, ?_⟩
    have hy := ConcreteCategory.congr_hom hnorm y
    have hy' : (D.genMap.toNormalization.appLE V_norm (D.genMap ⁻¹ᵁ W₀) hpre_toNorm.ge) y = e_K.symm x := by
      simpa [y] using hy.symm
    change (D.genMap.normalization.germToFunctionField V_norm ≫ ψ_norm) y = x
    rw [h_gen_norm]
    exact (congrArg e_K hy').trans (e_K.apply_symm_apply x)
  have hsurj : Function.Surjective ψ_norm.hom := fun z ↦ by
    let z' : K_aug := z
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure Γ(D.X_lo.left, W₀) K_aug) z'
    obtain ⟨u, hu⟩ := h_range_int a.1 a.2
    obtain ⟨v, hv⟩ := h_range_int b.1 b.2
    refine ⟨u / v, ?_⟩
    rw [map_div₀, hu, hv]; rfl
  exact ⟨(ψ_Y_to_C_aug M c).hom.injective, hsurj⟩

private lemma isIso_dominantFunctionFieldMap_of_isOpenImmersion {U Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral Z] (j : U ⟶ Z)
    [IsOpenImmersion j] : IsIso (dominantFunctionFieldMap j) := by
  have hgen : j (genericPoint U) = genericPoint Z := genericPoint_eq_of_isOpenImmersion j
  let e_sp : Z.functionField ≅ Z.presheaf.stalk (j (genericPoint U)) :=
    { hom := Z.presheaf.stalkSpecializes (specializes_of_eq hgen)
      inv := Z.presheaf.stalkSpecializes (specializes_of_eq hgen.symm)
      hom_inv_id := by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
      inv_hom_id := by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl] }
  let e : Z.functionField ≅ U.functionField := e_sp ≪≫ asIso (j.stalkMap (genericPoint U))
  change IsIso e.hom
  infer_instance

theorem bijective_ψ_Y_to_Uab (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) : Function.Bijective (ψ_Y_to_Uab M c) := by
  have : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug M c
  have : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := by
    have : Countable M.OGlob := M.countable_OGlob
    have : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_rmLevelClosure (M.C c)
    have : Nonempty (M.X c).U_ab := ⟨⟨(M.X c).U_ab.ι ((M.X c).ηU (M.X c).τ₀ (IsLocalRing.closedPoint ℂ)), by
      have h := Set.mem_range_self (f := (M.X c).U_ab.ι) ((M.X c).ηU (M.X c).τ₀ (IsLocalRing.closedPoint ℂ))
      rwa [Scheme.Opens.range_ι] at h⟩⟩
    exact isIntegral_of_isOpenImmersion (M.X c).U_ab.ι
  have hgraph_eq : rmAugGraphSection (M.X c) (M.C_aug c) =
      (rmAugOpenAbelianIso (M.X c) (M.C_aug c)).inv ≫ (rmAugOpenAbelianLocus (M.X c) (M.C_aug c)).ι :=
    (IsOpenImmersion.lift_fac _ _ _).symm
  have : IsOpenImmersion (rmAugGraphSection (M.X c) (M.C_aug c)) := by
    rw [hgraph_eq]; infer_instance
  have : IsIso (dominantFunctionFieldMap (rmAugGraphSection (M.X c) (M.C_aug c))) :=
    isIso_dominantFunctionFieldMap_of_isOpenImmersion _
  have hbij2 : Function.Bijective
      (dominantFunctionFieldMap (rmAugGraphSection (M.X c) (M.C_aug c))).hom :=
    ConcreteCategory.bijective_of_isIso _
  exact hbij2.comp (bijective_ψ_Y_to_C_aug M c)

end TameFunctionFieldIso

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
