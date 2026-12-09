module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.GlobalMinCompactSectionHom
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.CycAwayRingBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.ChartTransferHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonTameCuspChart
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Functoriality Helpers for `chartFuncFieldQExp` (`FormalChartQExpHelpers`)

Abstract transport lemmas for `chartFuncFieldQExp` (avoiding kernel ζ-expansion on concrete schemes):
1. `chartFuncFieldQExp_chartOfIso`: invariance under `chartOfOpenImmersion` along a scheme iso.
2. `chartFuncFieldQExp_chartMapBaseRing`: functoriality under `chartMapBaseRing` along a DVR iso.
3. `genMapAppPreimageEquivAny_eq_germ`: identifies `genMapAppPreimageEquivAny` on `W₀` with
   `ψ₂ ∘ germToFunctionField`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section FormalChartQExpHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Any scheme isomorphism is dominant. -/
lemma isDominant_of_iso {X Y : Scheme.{0}} (e : X ≅ Y) : IsDominant e.hom :=
  ⟨e.hom.homeomorph.surjective.denseRange⟩

/-- Function-field `q`-expansion of any `FormalCuspChartData` on an integral scheme. -/
def chartFuncFieldQExp {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    {toBase : Y ⟶ Spec (.of O)} (D : FormalCuspChartData (F := F) O toBase) :
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    Y.functionField →+* FractionRing D.T :=
  letI : IsDomain D.T := isDomain_formalRingQ0Lat
  letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  letI : Algebra Γ(Y, D.W) Y.functionField := (Y.germToFunctionField D.W).hom.toAlgebra
  haveI : IsFractionRing Γ(Y, D.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y D.W D.hW
  IsFractionRing.lift (A := Γ(Y, D.W)) (g := (algebraMap D.T _).comp D.φ)
    ((IsFractionRing.injective D.T _).comp D.hφ_inj)

lemma chartFuncFieldQExp_germ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    {toBase : Y ⟶ Spec (.of O)} (D : FormalCuspChartData (F := F) O toBase)
    [Nonempty D.W] (b : Γ(Y, D.W)) :
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    chartFuncFieldQExp D ((Y.germToFunctionField D.W).hom b) = algebraMap D.T _ (D.φ b) := by
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let _ : Algebra Γ(Y, D.W) Y.functionField := (Y.germToFunctionField D.W).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, D.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y D.W D.hW
  exact IsFractionRing.lift_algebraMap (A := Γ(Y, D.W)) (K := Y.functionField)
    (g := (algebraMap D.T _).comp D.φ) ((IsFractionRing.injective D.T _).comp D.hφ_inj) b

/-- Abstract invariance of `chartFuncFieldQExp` under `chartOfOpenImmersion` along an iso. -/
lemma chartFuncFieldQExp_chartOfIso {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y₁ Y₂ : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y₁] [IsLocallyNoetherian Y₁]
    [AlgebraicGeometry.IsIntegral Y₂] [IsLocallyNoetherian Y₂]
    {toBase₁ : Y₁ ⟶ Spec (.of O)} {toBase₂ : Y₂ ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase₁) (e : Y₁ ≅ Y₂)
    (he : e.hom ≫ toBase₂ = toBase₁) :
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    letI : IsDominant e.inv := isDominant_of_iso e.symm
    ∀ z : Y₁.functionField,
      chartFuncFieldQExp (chartOfOpenImmersion D e.hom he)
          ((dominantFunctionFieldMap e.inv).hom z) =
        chartFuncFieldQExp D z := by
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  have _ : IsDominant e.inv := isDominant_of_iso e.symm
  let D₂ := chartOfOpenImmersion D e.hom he
  let _ : IsDomain D₂.T := isDomain_formalRingQ0Lat
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let _ : Nonempty D₂.W := ⟨⟨D₂.c, D₂.hc_mem⟩⟩
  let _ : Algebra Γ(Y₁, D.W) Y₁.functionField := (Y₁.germToFunctionField D.W).hom.toAlgebra
  have _ : IsFractionRing Γ(Y₁, D.W) Y₁.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y₁ D.W D.hW
  have hpre : e.hom ⁻¹ᵁ D₂.W = D.W := openImmersion_preimage_opensRange e.hom D.hW
  have hpre_inv : e.inv ⁻¹ᵁ D.W = D₂.W := by
    ext z; change e.inv z ∈ D.W ↔ z ∈ D₂.W
    rw [← hpre]; change e.hom (e.inv z) ∈ D₂.W ↔ z ∈ D₂.W
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  have h_on_W (b : Γ(Y₁, D.W)) :
      chartFuncFieldQExp D₂ ((dominantFunctionFieldMap e.inv).hom ((Y₁.germToFunctionField D.W).hom b)) =
        chartFuncFieldQExp D ((Y₁.germToFunctionField D.W).hom b) := by
    let b₂ : Γ(Y₂, D₂.W) := e.inv.appLE D.W D₂.W hpre_inv.ge b
    have hb_pull : (e.hom.appLE D₂.W D.W hpre.ge) b₂ = b := by
      have hid : ∀ {f : Y₁ ⟶ Y₁} (hf : f = 𝟙 Y₁) (h : D.W ≤ f ⁻¹ᵁ D.W), f.appLE D.W D.W h = 𝟙 _ := by
        rintro _ rfl h
        have heq : (homOfLE h).op = 𝟙 (Opposite.op D.W) := Subsingleton.elim _ _
        change 𝟙 Γ(Y₁, D.W) ≫ Y₁.presheaf.map (homOfLE h).op = 𝟙 Γ(Y₁, D.W)
        rw [Category.id_comp, heq, CategoryTheory.Functor.map_id]
      dsimp only [b₂]
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE, hid (Iso.hom_inv_id e)]; rfl
    have hgerm : (dominantFunctionFieldMap e.inv).hom ((Y₁.germToFunctionField D.W).hom b) =
        (Y₂.germToFunctionField D₂.W).hom b₂ := by
      have h1 : (dominantFunctionFieldMap e.inv).hom ((Y₁.germToFunctionField D.W).hom b) =
          (Y₂.germToFunctionField (e.inv ⁻¹ᵁ D.W)).hom (e.inv.app D.W b) :=
        ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap e.inv D.W) b
      rw [h1]
      exact (TopCat.Presheaf.germ_res_apply Y₂.presheaf (homOfLE hpre_inv.ge)
        (genericPoint Y₂) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _) (e.inv.app D.W b)).symm
    rw [hgerm, chartFuncFieldQExp_germ D₂ b₂, chartFuncFieldQExp_germ D b]
    change algebraMap D₂.T (FractionRing D₂.T) (D.φ ((e.hom.appLE D₂.W D.W hpre.ge) b₂)) =
      algebraMap D₂.T (FractionRing D₂.T) (D.φ b)
    rw [hb_pull]
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Y₁, D.W)) z
  rw [map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (h_on_W a) (h_on_W b)

/-- Abstract functoriality of `chartFuncFieldQExp` along `chartMapBaseRing`. -/
lemma chartFuncFieldQExp_chartMapBaseRing
    {O₁ O₂ : Type} [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁]
    [IsAdicComplete (maximalIdeal O₁) O₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂]
    [IsAdicComplete (maximalIdeal O₂) O₂]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    {toBase₁ : Y ⟶ Spec (.of O₁)} {toBase₂ : Y ⟶ Spec (.of O₂)}
    (D : FormalCuspChartData (F := F) O₁ toBase₁) (e : O₁ ≃+* O₂)
    (hto : toBase₂ = toBase₁ ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)) :
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    letI : IsDomain (chartMapBaseRing D e hto).T := isDomain_formalRingQ0Lat
    let eT : D.T ≃+* (chartMapBaseRing D e hto).T := formalRingQ0LatRingEquiv e
    let eTFrac : FractionRing D.T →+* FractionRing (chartMapBaseRing D e hto).T :=
      IsFractionRing.lift (A := D.T)
        (g := (algebraMap (chartMapBaseRing D e hto).T _).comp eT.toRingHom)
        ((IsFractionRing.injective (chartMapBaseRing D e hto).T _).comp eT.injective)
    ∀ z : Y.functionField,
      chartFuncFieldQExp (chartMapBaseRing D e hto) z = eTFrac (chartFuncFieldQExp D z) := by
  intro eT eTFrac
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let _ : IsDomain (chartMapBaseRing D e hto).T := isDomain_formalRingQ0Lat
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let _ : Nonempty (chartMapBaseRing D e hto).W := ⟨⟨D.c, D.hc_mem⟩⟩
  let _ : Algebra Γ(Y, D.W) Y.functionField := (Y.germToFunctionField D.W).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, D.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y D.W D.hW
  have hring : chartFuncFieldQExp (chartMapBaseRing D e hto) = eTFrac.comp (chartFuncFieldQExp D) :=
    IsFractionRing.ringHom_ext (A := Γ(Y, D.W)) fun b ↦ by
      change chartFuncFieldQExp (chartMapBaseRing D e hto)
          ((Y.germToFunctionField (chartMapBaseRing D e hto).W).hom b) =
        eTFrac (chartFuncFieldQExp D ((Y.germToFunctionField D.W).hom b))
      rw [chartFuncFieldQExp_germ (chartMapBaseRing D e hto) b, chartFuncFieldQExp_germ D b]
      change algebraMap (chartMapBaseRing D e hto).T _ (eT (D.φ b)) = eTFrac (algebraMap D.T _ (D.φ b))
      dsimp only [eTFrac]; rw [IsFractionRing.lift_algebraMap]; rfl
  exact fun z ↦ RingHom.congr_fun hring z

/-- Abstract identification of `genMapAppPreimageEquivAny` with `ψ₂ ∘ germToFunctionField` on `W₀`. -/
lemma genMapAppPreimageEquivAny_eq_germ
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hfin : IsFinite (rmMinCompactAugToNull X C_aug))
    (ψ₂ : letI := isIntegral_rmMinCompactAug X C_aug; letI := isIntegral_rmAugLevelClosure X C_aug
      (rmMinCompactAug X C_aug).functionField ⟶ C_aug.scheme.left.functionField)
    (hψ₂ : letI := isIntegral_rmMinCompactAug X C_aug; letI := isIntegral_rmAugLevelClosure X C_aug
      Spec.map ψ₂ ≫ (rmMinCompactAug X C_aug).fromSpecStalk (genericPoint _) =
        (rmAugMinCompactData X C_aug).genMap.toNormalization) :
    letI : AlgebraicGeometry.IsIntegral (rmMinCompactAug X C_aug) := isIntegral_rmMinCompactAug X C_aug
    letI : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
    let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
    let hV₀ : IsAffineOpen V₀ := Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
    let W₀ := (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ V₀
    ∀ [Nonempty W₀] (x₀ : Γ(rmMinCompactAug X C_aug, W₀)),
      genMapAppPreimageEquivAny X C_aug (((rmAugMinCompactData X C_aug).genMap.normalizationObjIso hV₀).hom x₀).1 =
        ψ₂.hom (((rmMinCompactAug X C_aug).germToFunctionField W₀).hom x₀) := by
  let _ : AlgebraicGeometry.IsIntegral (rmMinCompactAug X C_aug) := isIntegral_rmMinCompactAug X C_aug
  let _ : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  have _ : IsFinite (rmMinCompactAugToNull X C_aug) := hfin
  let D₂ := rmAugMinCompactData X C_aug
  intro V₀ hV₀ W₀ _ x₀
  have hpre_toNorm : D₂.genMap.toNormalization ⁻¹ᵁ W₀ = D₂.genMap ⁻¹ᵁ V₀ := by
    change (D₂.genMap.toNormalization ≫ D₂.genMap.fromNormalization) ⁻¹ᵁ V₀ = _
    rw [D₂.genMap.toNormalization_fromNormalization]
  have hpre_gen : D₂.genMap ⁻¹ᵁ V₀ = ⊤ := genMap_preimage_rmAugC0Bundle_eq_top_any X C_aug
  have hW₀_gen : genericPoint (rmMinCompactAug X C_aug) ∈ W₀ :=
    TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W₀
  have hpre_st : (rmMinCompactAug X C_aug).fromSpecStalk (genericPoint _) ⁻¹ᵁ W₀ = ⊤ :=
    Scheme.fromSpecStalk_preimage_eq_top hW₀_gen
  have hnorm : ((D₂.genMap.normalizationObjIso hV₀).hom x₀).1 =
      D₂.genMap.toNormalization.appLE W₀ (D₂.genMap ⁻¹ᵁ V₀) hpre_toNorm.ge x₀ :=
    ConcreteCategory.congr_hom (D₂.genMap.normalizationObjIso_hom_val hV₀) x₀
  change (genMapAppPreimageEquivAny X C_aug) ((D₂.genMap.normalizationObjIso hV₀).hom x₀).1 = _
  rw [hnorm]
  let e_top := ((Spec C_aug.scheme.left.functionField).presheaf.mapIso (eqToIso hpre_gen.symm).op) ≪≫
    Scheme.ΓSpecIso C_aug.scheme.left.functionField
  change (D₂.genMap.toNormalization.appLE W₀ (D₂.genMap ⁻¹ᵁ V₀) hpre_toNorm.ge ≫ e_top.hom) x₀ = _
  have h_lhs : D₂.genMap.toNormalization.appLE W₀ (D₂.genMap ⁻¹ᵁ V₀) hpre_toNorm.ge ≫ e_top.hom =
      D₂.genMap.toNormalization.appLE W₀ ⊤ (hpre_gen.symm.le.trans hpre_toNorm.symm.le) ≫
        (Scheme.ΓSpecIso C_aug.scheme.left.functionField).hom := by
    simp only [e_top, Scheme.Hom.appLE]; rfl
  rw [h_lhs]
  have happ_eq : D₂.genMap.toNormalization.appLE W₀ ⊤ (hpre_gen.symm.le.trans hpre_toNorm.symm.le) =
      (Spec.map ψ₂ ≫ (rmMinCompactAug X C_aug).fromSpecStalk (genericPoint _)).appLE W₀ ⊤
        (by rw [hψ₂]; exact hpre_gen.symm.le.trans hpre_toNorm.symm.le) := by congr 1; exact hψ₂.symm
  have h1 : ((rmMinCompactAug X C_aug).fromSpecStalk (genericPoint _)).appLE W₀ ⊤ hpre_st.ge =
      (rmMinCompactAug X C_aug).germToFunctionField W₀ ≫
        (Scheme.ΓSpecIso (rmMinCompactAug X C_aug).functionField).inv := by
    change _ ≫ (Spec _).presheaf.map _ = _
    rw [Scheme.fromSpecStalk_app hW₀_gen, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
  have h2 : (Spec.map ψ₂).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso C_aug.scheme.left.functionField).hom =
      (Scheme.ΓSpecIso (rmMinCompactAug X C_aug).functionField).hom ≫ ψ₂ := by
    simp only [Scheme.Hom.appLE]; exact (Category.id_comp _).trans (Scheme.ΓSpecIso_naturality ψ₂)
  have hmor : D₂.genMap.toNormalization.appLE W₀ ⊤ (hpre_gen.symm.le.trans hpre_toNorm.symm.le) ≫
      (Scheme.ΓSpecIso C_aug.scheme.left.functionField).hom =
      (rmMinCompactAug X C_aug).germToFunctionField W₀ ≫ ψ₂ := by
    have hstep : (Spec.map ψ₂ ≫ (rmMinCompactAug X C_aug).fromSpecStalk (genericPoint _)).appLE W₀ ⊤
          (by rw [hψ₂]; exact hpre_gen.symm.le.trans hpre_toNorm.symm.le) =
        ((rmMinCompactAug X C_aug).fromSpecStalk (genericPoint _)).appLE W₀ ⊤ hpre_st.ge ≫
          (Spec.map ψ₂).appLE ⊤ ⊤ le_top :=
      (Scheme.Hom.appLE_comp_appLE (Spec.map ψ₂)
        ((rmMinCompactAug X C_aug).fromSpecStalk (genericPoint _)) W₀ ⊤ ⊤ hpre_st.ge le_top).symm
    have hmor' : ((rmMinCompactAug X C_aug).fromSpecStalk (genericPoint _)).appLE W₀ ⊤ hpre_st.ge ≫
          (Spec.map ψ₂).appLE ⊤ ⊤ le_top ≫
          (Scheme.ΓSpecIso C_aug.scheme.left.functionField).hom =
        (rmMinCompactAug X C_aug).germToFunctionField W₀ ≫ ψ₂ := by
      rw [h2, h1, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).inv,
        Iso.inv_hom_id, Category.id_comp]
    exact (congrArg (· ≫ (Scheme.ΓSpecIso C_aug.scheme.left.functionField).hom)
      (happ_eq.trans hstep)).trans ((Category.assoc _ _ _).trans hmor')
  exact ConcreteCategory.congr_hom hmor x₀

end FormalChartQExpHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
