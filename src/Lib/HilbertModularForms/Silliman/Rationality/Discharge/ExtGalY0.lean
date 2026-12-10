module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalC
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Galois Lift `galY0Ext` on Normalization `Y0Ext_O` (`ExtGalY0`)

1. Lifts `φ_V0 ep σ` to the function field automorphism `φ_K ep σ`, proves
   `specPhiK ep σ ≫ genMap = genMap ≫ galCExt ep σ`, and constructs
   `galY0Ext ep σ : Y0Ext_O ep ⟶ Y0Ext_O ep`.
2. Proves `galY0Ext_comp_ν0`, `galY0Ext_comp_sY0`, `galY0Ext_preimage_W0`, `galY0Ext_appLE_base`,
   and `qO_V0_ext_galY0Ext`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits New New.LineBundle NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GaloisOnY0Ext

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

private lemma appLE_congr_y0 {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by
  subst h; rfl

/-- Function-field automorphism `φ_K ep σ` lifting `φ_V0 ep σ`. -/
def φ_K (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    (C_ext_O ep).scheme.left.functionField →+* (C_ext_O ep).scheme.left.functionField :=
  letI : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
    ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep)).hom.toAlgebra
  have : IsFractionRing Γ((C_ext_O ep).scheme.left, V0_ext ep)
      (C_ext_O ep).scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen _ (V0_ext ep) (isAffineOpen_V0_ext ep)
  have hinj : Function.Injective (((C_ext_O ep).scheme.left.germToFunctionField
      (V0_ext ep)).hom.comp (φ_V0 ep σ)) :=
    (IsFractionRing.injective Γ((C_ext_O ep).scheme.left, V0_ext ep) _).comp
      (Function.HasLeftInverse.injective ⟨φ_V0 ep σ⁻¹, fun x ↦
        congrArg (fun f : _ →+* _ ↦ f x) (φ_V0_inv_comp ep σ)⟩)
  IsFractionRing.lift hinj

lemma φ_K_germ (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (b : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
    φ_K ep σ ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) b) =
      (C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) (φ_V0 ep σ b) := by
  let : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
    ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep)).hom.toAlgebra
  have : IsFractionRing Γ((C_ext_O ep).scheme.left, V0_ext ep)
      (C_ext_O ep).scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen _ (V0_ext ep) (isAffineOpen_V0_ext ep)
  dsimp only [φ_K]
  exact IsFractionRing.lift_algebraMap _ b

/-- `Spec` morphism on the generic-point stalk induced by `φ_K ep σ`. -/
def specPhiK (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    Spec ((C_ext_O ep).scheme.left.presheaf.stalk (genericPoint (C_ext_O ep).scheme.left)) ⟶
      Spec ((C_ext_O ep).scheme.left.presheaf.stalk (genericPoint (C_ext_O ep).scheme.left)) :=
  Spec.map (CommRingCat.ofHom (φ_K ep σ) :
    (C_ext_O ep).scheme.left.presheaf.stalk (genericPoint (C_ext_O ep).scheme.left) ⟶
      (C_ext_O ep).scheme.left.presheaf.stalk (genericPoint (C_ext_O ep).scheme.left))

private lemma specPhiK_comp_genMap (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
    specPhiK ep σ ≫ genMap = genMap ≫ galCExt ep σ := by
  intro genMap
  have hη : genericPoint (C_ext_O ep).scheme.left ∈ V0_ext ep :=
    TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V0_ext ep)
  have htop : genMap ⁻¹ᵁ V0_ext ep = ⊤ :=
    TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hη
  have hgen_in : LandsIn genMap (V0_ext ep) := htop.ge
  have h_in1 : LandsIn (specPhiK ep σ ≫ genMap) (V0_ext ep) := hgen_in.comp _
  have h_in2 : LandsIn (genMap ≫ galCExt ep σ) (V0_ext ep) := by
    rw [← landsIn_preimage, galCExt_preimage_V0]; exact hgen_in
  refine PointFn.point_eq_of_ofSection_eq (V0_ext_isAffineOpen ep) h_in1 h_in2 fun s ↦ ?_
  have hgen : ∀ b : Γ((C_ext_O ep).scheme.left, V0_ext ep),
      PointFn.ofSection b (C_ext_O ep).scheme.left.functionField genMap =
        (C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) b := fun b ↦ by
    have : IsIso ((Spec (C_ext_O ep).scheme.left.functionField).presheaf.map
        (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op) := by
      rw [show homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤) = eqToHom htop from Subsingleton.elim _ _,
        eqToHom_op, eqToHom_map]; infer_instance
    have key := Scheme.fromSpecStalk_app hη
    rw [PointFn.ofSection_eq hgen_in]
    dsimp only [PointFn.evalSection]
    have h_appLE : genMap.appLE (V0_ext ep) ⊤ hgen_in ≫
        (Scheme.ΓSpecIso (C_ext_O ep).scheme.left.functionField).hom =
        (C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) := by
      dsimp only [Scheme.Hom.appLE]
      let K := (C_ext_O ep).scheme.left.functionField
      have key' : genMap.app (V0_ext ep) =
          (C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) ≫
            (Scheme.ΓSpecIso K).inv ≫
            (Spec K).presheaf.map (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op := key
      have hm : (Spec K).presheaf.map (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op ≫
          (Spec K).presheaf.map (homOfLE (hgen_in : ⊤ ≤ genMap ⁻¹ᵁ V0_ext ep)).op = 𝟙 _ := by
        change (Spec K).presheaf.map _ ≫ (Spec K).presheaf.map _ = 𝟙 _
        rw [← Functor.map_comp, ← op_comp,
          Subsingleton.elim (homOfLE (hgen_in : ⊤ ≤ genMap ⁻¹ᵁ V0_ext ep) ≫ homOfLE le_top) (𝟙 _)]
        exact CategoryTheory.Functor.map_id _ _
      change genMap.app (V0_ext ep) ≫
          (Spec K).presheaf.map (homOfLE hgen_in).op ≫ (Scheme.ΓSpecIso K).hom = _
      rw [key', Category.assoc, Category.assoc, ← Category.assoc _ _ (Scheme.ΓSpecIso K).hom,
        hm, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    exact ConcreteCategory.congr_hom h_appLE b
  have hL : PointFn.ofSection s _ (specPhiK ep σ ≫ genMap) =
      φ_K ep σ ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) s) := by
    change PointFn.ofSection s _ (Spec.map (CommRingCat.ofHom (φ_K ep σ)) ≫ genMap) = _
    exact (PointFn.isRegularOn_ofSection s (CommRingCat.ofHom (φ_K ep σ)) genMap hgen_in).trans
      (congrArg (φ_K ep σ) (hgen s))
  have hR : PointFn.ofSection s _ (genMap ≫ galCExt ep σ) =
      (C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) (φ_V0 ep σ s) := by
    rw [← PointFn.ofSection_appLE (galCExt ep σ) (galCExt_preimage_V0 ep σ).ge s hgen_in]
    change PointFn.ofSection (((galCExt ep σ).appLE (V0_ext ep) (V0_ext ep)
        (galCExt_preimage_V0 ep σ).ge).hom s) (C_ext_O ep).scheme.left.functionField genMap = _
    rw [galCExt_appLE_V0, hgen (φ_V0 ep σ s)]
  exact hL.trans ((φ_K_germ ep σ s).trans hR.symm)

lemma isIntegralHom_ν0Ext_comp_galCExt (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    IsIntegralHom (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
  have : IsFinite (ν0Ext (C_ext_O ep)) := isFinite_ν0Ext (C_ext_O ep)
  have : IsIso (galCExt ep σ⁻¹) := isIso_galCExt ep σ⁻¹
  have h1 : IsIntegralHom (ν0Ext (C_ext_O ep)) := inferInstance
  have h2 : IsIntegralHom (galCExt ep σ⁻¹) := inferInstance
  exact MorphismProperty.comp_mem @IsIntegralHom _ _ h1 h2

abbrev genMap_ext (ep : ExtParams P 𝔫 cl) :
    Spec ((C_ext_O ep).scheme.left.presheaf.stalk (genericPoint (C_ext_O ep).scheme.left)) ⟶
      (C_ext_O ep).scheme.left :=
  (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)

def toNorm_ext (ep : ExtParams P 𝔫 cl) :
    Spec ((C_ext_O ep).scheme.left.presheaf.stalk (genericPoint (C_ext_O ep).scheme.left)) ⟶
      Y0Ext_O ep :=
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left :=
    isIntegral_rmExtNullClosure (C_ext_O ep)
  (genMap_ext ep).toNormalization

lemma toNorm_ext_comp_ν0 (ep : ExtParams P 𝔫 cl) :
    toNorm_ext ep ≫ ν0Ext (C_ext_O ep) = genMap_ext ep := by
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left :=
    isIntegral_rmExtNullClosure (C_ext_O ep)
  exact (genMap_ext ep).toNormalization_fromNormalization

lemma specPhiK_toNorm_cancel (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    (specPhiK ep σ ≫ toNorm_ext ep) ≫ (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) = genMap_ext ep := by
  have hcancel : galCExt ep σ ≫ galCExt ep σ⁻¹ = 𝟙 _ := by
    simpa only [inv_inv] using galCExt_inv_comp ep σ⁻¹
  rw [Category.assoc, ← Category.assoc (toNorm_ext ep), toNorm_ext_comp_ν0,
    ← Category.assoc]
  dsimp only [genMap_ext]
  rw [specPhiK_comp_genMap, Category.assoc, hcancel, Category.comp_id]

/-- Galois lift `galY0Ext ep σ : Y0Ext_O ep ⟶ Y0Ext_O ep` on `Y0Ext_O ep`. -/
def galY0Ext (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) : Y0Ext_O ep ⟶ Y0Ext_O ep :=
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left := isIntegral_rmExtNullClosure (C_ext_O ep)
  have : IsIntegralHom (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) :=
    isIntegralHom_ν0Ext_comp_galCExt ep σ
  (genMap_ext ep).normalizationDesc (specPhiK ep σ ≫ toNorm_ext ep)
    (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) (specPhiK_toNorm_cancel ep σ).symm

@[reassoc]
theorem galY0Ext_comp_ν0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galY0Ext ep σ ≫ ν0Ext (C_ext_O ep) = ν0Ext (C_ext_O ep) ≫ galCExt ep σ := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left := isIntegral_rmExtNullClosure (C_ext_O ep)
  have : IsIntegralHom (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) :=
    isIntegralHom_ν0Ext_comp_galCExt ep σ
  have hcomp : galY0Ext ep σ ≫ ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹ = ν0Ext (C_ext_O ep) := by
    change (genMap_ext ep).normalizationDesc (specPhiK ep σ ≫ toNorm_ext ep)
        (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) (specPhiK_toNorm_cancel ep σ).symm ≫
        ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹ = (genMap_ext ep).fromNormalization
    exact (genMap_ext ep).normalizationDesc_comp (specPhiK ep σ ≫ toNorm_ext ep)
      (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) (specPhiK_toNorm_cancel ep σ).symm
  have hcancel : galCExt ep σ⁻¹ ≫ galCExt ep σ = 𝟙 _ := galCExt_inv_comp ep σ
  calc galY0Ext ep σ ≫ ν0Ext (C_ext_O ep)
      = (galY0Ext ep σ ≫ ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) ≫ galCExt ep σ := by
          rw [Category.assoc, Category.assoc, hcancel, Category.comp_id]
    _ = ν0Ext (C_ext_O ep) ≫ galCExt ep σ := by rw [hcomp]

@[reassoc]
theorem galY0Ext_comp_sY0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galY0Ext ep σ ≫ sY0Ext (C_ext_O ep) =
      sY0Ext (C_ext_O ep) ≫ Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom) := by
  rw [sY0Ext, reassoc_of% galY0Ext_comp_ν0, galCExt_comp_hom, ← Category.assoc]

lemma galY0Ext_preimage_W0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galY0Ext ep σ ⁻¹ᵁ W0_ext ep = W0_ext ep := by
  change galY0Ext ep σ ⁻¹ᵁ ν0Ext (C_ext_O ep) ⁻¹ᵁ V0_ext ep = ν0Ext (C_ext_O ep) ⁻¹ᵁ V0_ext ep
  rw [← Scheme.Hom.comp_preimage, galY0Ext_comp_ν0, Scheme.Hom.comp_preimage, galCExt_preimage_V0]

theorem galY0Ext_appLE_base (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    {U V : (Y0Ext_O ep).Opens} (hUV : V ≤ galY0Ext ep σ ⁻¹ᵁ U) (o : O_ext ep) :
    ((galY0Ext ep σ).appLE U V hUV).hom (((sY0Ext (C_ext_O ep)).appLE ⊤ U le_top).hom
        ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)) =
      ((sY0Ext (C_ext_O ep)).appLE ⊤ V le_top).hom
        ((Scheme.ΓSpecIso (.of (O_ext ep))).inv (ringOfIntegersAlgEquiv σ o)) := by
  rw [← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE (galY0Ext ep σ) (sY0Ext (C_ext_O ep)) ⊤ U V le_top hUV,
    appLE_congr_y0 (galY0Ext_comp_sY0 ep σ) ⊤ V le_top le_top,
    ← Scheme.Hom.appLE_comp_appLE (sY0Ext (C_ext_O ep))
      (Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom)) ⊤ ⊤ V le_top le_top,
    CommRingCat.comp_apply]
  congr 1
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom)
  have h_app : (Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom)).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom)).appTop := by
    dsimp [Scheme.Hom.appLE, Scheme.Hom.appTop]; simp; exact Category.comp_id _
  rw [h_app]
  exact congrArg (fun φ : CommRingCat.of (O_ext ep) ⟶ _ ↦ φ o) hnat.symm

private lemma toNorm_ext_galY0Ext (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    toNorm_ext ep ≫ galY0Ext ep σ = specPhiK ep σ ≫ toNorm_ext ep := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left := isIntegral_rmExtNullClosure (C_ext_O ep)
  have : IsIntegralHom (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) :=
    isIntegralHom_ν0Ext_comp_galCExt ep σ
  change (genMap_ext ep).toNormalization ≫
      (genMap_ext ep).normalizationDesc (specPhiK ep σ ≫ toNorm_ext ep)
        (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) (specPhiK_toNorm_cancel ep σ).symm =
      specPhiK ep σ ≫ toNorm_ext ep
  exact (genMap_ext ep).toNormalization_normalizationDesc (specPhiK ep σ ≫ toNorm_ext ep)
    (ν0Ext (C_ext_O ep) ≫ galCExt ep σ⁻¹) (specPhiK_toNorm_cancel ep σ).symm

private lemma genMapAppEquiv_specPhiK (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    {hle : _} (x : Γ(Spec (C_ext_O ep).scheme.left.functionField,
      ((C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)) ⁻¹ᵁ V0_ext ep)) :
    genMapAppEquiv_ext ep (((specPhiK ep σ).appLE _ _ hle).hom x) =
      φ_K ep σ (genMapAppEquiv_ext ep x) := by
  let K := (C_ext_O ep).scheme.left.presheaf.stalk (genericPoint (C_ext_O ep).scheme.left)
  let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
  have htop : genMap ⁻¹ᵁ V0_ext ep = ⊤ :=
    TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top
      (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V0_ext ep))
  let res : Γ(Spec K, ⊤) ⟶ Γ(Spec K, genMap ⁻¹ᵁ V0_ext ep) :=
    (Spec K).presheaf.map (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op
  have : IsIso res := by
    dsimp only [res]
    rw [show homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤) = eqToHom htop from Subsingleton.elim _ _,
      eqToHom_op, eqToHom_map]; infer_instance
  let ι := (Scheme.ΓSpecIso K).inv ≫ res
  let φK : K ⟶ K := CommRingCat.ofHom (φ_K ep σ)
  have h_inv_eq : ∀ y, genMapAppEquiv_ext ep y = (inv ι) y := fun _ ↦ rfl
  have h_comm : ι ≫ (specPhiK ep σ).appLE (genMap ⁻¹ᵁ V0_ext ep) (genMap ⁻¹ᵁ V0_ext ep) hle =
      φK ≫ ι := by
    have hnat : (Scheme.ΓSpecIso K).inv ≫ (specPhiK ep σ).appTop = φK ≫ (Scheme.ΓSpecIso K).inv :=
      (Scheme.ΓSpecIso_inv_naturality φK).symm
    have hres : (specPhiK ep σ).appTop ≫ res =
        res ≫ (specPhiK ep σ).appLE (genMap ⁻¹ᵁ V0_ext ep) (genMap ⁻¹ᵁ V0_ext ep) hle := by
      let U₀ : (Spec K).Opens := genMap ⁻¹ᵁ V0_ext ep
      have h_app : (specPhiK ep σ).appTop = (specPhiK ep σ).appLE ⊤ ⊤ le_top := by
        dsimp [Scheme.Hom.appLE, Scheme.Hom.appTop]; simp; exact (Category.comp_id _).symm
      have hl : (specPhiK ep σ).appTop ≫ res =
          (specPhiK ep σ).appLE ⊤ U₀ (le_top.trans le_top) := by
        rw [h_app]; exact Scheme.Hom.appLE_map _ le_top (homOfLE (le_top : U₀ ≤ ⊤)).op
      have hr : res ≫ (specPhiK ep σ).appLE U₀ U₀ hle =
          (specPhiK ep σ).appLE ⊤ U₀ (hle.trans (Scheme.Hom.preimage_mono _ le_top)) :=
        Scheme.Hom.map_appLE _ hle (homOfLE (le_top : U₀ ≤ ⊤)).op
      exact hl.trans hr.symm
    rw [Category.assoc, ← hres, ← Category.assoc, hnat, Category.assoc]
  have h_conj : (specPhiK ep σ).appLE (genMap ⁻¹ᵁ V0_ext ep) (genMap ⁻¹ᵁ V0_ext ep) hle ≫ inv ι =
      inv ι ≫ φK := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← h_comm, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [h_inv_eq, h_inv_eq]
  exact ConcreteCategory.congr_hom h_conj x

theorem qO_V0_ext_galY0Ext (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (hle : W0_ext ep ≤ galY0Ext ep σ ⁻¹ᵁ W0_ext ep) (a : Γ(Y0Ext_O ep, W0_ext ep)) :
    qO_V0_ext ep (((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle).hom a) =
      mapQ0_ext ep σ (qO_V0_ext ep a) := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : IsIntegrallyClosed (Q0_ext ep) := isIntegrallyClosed_formalRingQ0_of_dedekind
  let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
  let : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep)
      Γ(Spec (C_ext_O ep).scheme.left.functionField, genMap ⁻¹ᵁ V0_ext ep) :=
    (genMap.app (V0_ext ep)).hom.toAlgebra
  have h_injQ0 : Function.Injective ((algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep))).comp
      (mapQ0_ext ep σ)) :=
    (IsFractionRing.injective (Q0_ext ep) _).comp
      (Function.HasLeftInverse.injective ⟨mapQ0_ext ep σ⁻¹, mapQ0_ext_inv_comp ep σ⟩)
  let mapKQ0 : FractionRing (Q0_ext ep) →+* FractionRing (Q0_ext ep) :=
    IsFractionRing.lift h_injQ0
  have h_qExpK (x : (C_ext_O ep).scheme.left.functionField) :
      qExpK_ext ep (φ_K ep σ x) = mapKQ0 (qExpK_ext ep x) := by
    let : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
      ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep)).hom.toAlgebra
    have : IsFractionRing Γ((C_ext_O ep).scheme.left, V0_ext ep)
        (C_ext_O ep).scheme.left.functionField :=
      functionField_isFractionRing_of_isAffineOpen _ (V0_ext ep) (isAffineOpen_V0_ext ep)
    have h_eq : (qExpK_ext ep).comp (φ_K ep σ) = mapKQ0.comp (qExpK_ext ep) :=
      IsLocalization.ringHom_ext (nonZeroDivisors Γ((C_ext_O ep).scheme.left, V0_ext ep)) <| by
        ext b
        change qExpK_ext ep (φ_K ep σ ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) b)) =
          mapKQ0 (qExpK_ext ep ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) b))
        rw [φ_K_germ]
        change qExpK_ext ep (algebraMap _ _ (φ_V0 ep σ b)) =
          mapKQ0 (qExpK_ext ep (algebraMap _ _ b))
        rw [qExpK_ext, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
        change algebraMap (Q0_ext ep) _ (chartQ0 ep (φ_V0 ep σ b)) =
          mapKQ0 (algebraMap (Q0_ext ep) _ (chartQ0 ep b))
        rw [chartQ0_φ_V0, IsFractionRing.lift_algebraMap]
        rfl
    exact RingHom.congr_fun h_eq x
  refine IsFractionRing.injective (Q0_ext ep) (FractionRing (Q0_ext ep)) ?_
  have hs1 := liftIntegralClosureHom_spec _ ((qExpK_ext ep).comp (genMapAppEquiv_ext ep).toRingHom)
    (qExpK_ext_comp ep) ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom
      (((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle).hom a))
  have hs2 := liftIntegralClosureHom_spec _ ((qExpK_ext ep).comp (genMapAppEquiv_ext ep).toRingHom)
    (qExpK_ext_comp ep) ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom a)
  change algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep)) (qO_V0_ext ep _) =
    algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep)) (mapQ0_ext ep σ (qO_V0_ext ep a))
  have hm : algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep)) (mapQ0_ext ep σ (qO_V0_ext ep a)) =
      mapKQ0 (algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep)) (qO_V0_ext ep a)) :=
    (IsFractionRing.lift_algebraMap h_injQ0 (qO_V0_ext ep a)).symm
  rw [hm]
  have hq1 : algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep))
      (qO_V0_ext ep (((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle).hom a)) =
      qExpK_ext ep (genMapAppEquiv_ext ep ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom
        (((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle).hom a)).1) := hs1
  have hq2 : algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep)) (qO_V0_ext ep a) =
      qExpK_ext ep (genMapAppEquiv_ext ep ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom a).1) :=
    hs2
  rw [hq1, hq2, ← h_qExpK]
  congr 1
  have hval := genMap.normalizationObjIso_hom_val (isAffineOpen_V0_ext ep)
  have hval1 := ConcreteCategory.congr_hom hval
    (((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle).hom a)
  have hval2 := ConcreteCategory.congr_hom hval a
  change ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom
      (((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle).hom a)).1 =
    ((toNorm_ext ep).appLE (W0_ext ep) (genMap ⁻¹ᵁ V0_ext ep)
      (by rw [← Scheme.Hom.comp_preimage, toNorm_ext_comp_ν0])).hom
      (((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle).hom a) at hval1
  change ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom a).1 =
    ((toNorm_ext ep).appLE (W0_ext ep) (genMap ⁻¹ᵁ V0_ext ep)
      (by rw [← Scheme.Hom.comp_preimage, toNorm_ext_comp_ν0])).hom a at hval2
  rw [hval1, hval2]
  have h_pre_to : genMap ⁻¹ᵁ V0_ext ep ≤ toNorm_ext ep ⁻¹ᵁ W0_ext ep := by
    rw [← Scheme.Hom.comp_preimage, toNorm_ext_comp_ν0]
  have htop : genMap ⁻¹ᵁ V0_ext ep = ⊤ :=
    TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top
      (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V0_ext ep))
  have hle_spec : genMap ⁻¹ᵁ V0_ext ep ≤ specPhiK ep σ ⁻¹ᵁ (genMap ⁻¹ᵁ V0_ext ep) := by
    rw [htop]; exact le_top
  have h_pre_comp : genMap ⁻¹ᵁ V0_ext ep ≤ (specPhiK ep σ ≫ toNorm_ext ep) ⁻¹ᵁ W0_ext ep := by
    rw [Scheme.Hom.comp_preimage]
    have h_eq : toNorm_ext ep ⁻¹ᵁ W0_ext ep = ⊤ := eq_top_iff.mpr (htop ▸ h_pre_to)
    change genMap ⁻¹ᵁ V0_ext ep ≤ specPhiK ep σ ⁻¹ᵁ (toNorm_ext ep ⁻¹ᵁ W0_ext ep)
    rw [h_eq]; exact le_top
  have h_pre_l : genMap ⁻¹ᵁ V0_ext ep ≤ (toNorm_ext ep ≫ galY0Ext ep σ) ⁻¹ᵁ W0_ext ep := by
    rw [Scheme.Hom.comp_preimage, galY0Ext_preimage_W0]; exact h_pre_to
  have h_nat : ((toNorm_ext ep).appLE (W0_ext ep) (genMap ⁻¹ᵁ V0_ext ep) h_pre_to).hom
      (((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle).hom a) =
      ((specPhiK ep σ).appLE (genMap ⁻¹ᵁ V0_ext ep) (genMap ⁻¹ᵁ V0_ext ep) hle_spec).hom
        (((toNorm_ext ep).appLE (W0_ext ep) (genMap ⁻¹ᵁ V0_ext ep) h_pre_to).hom a) := by
    have h_l := Scheme.Hom.appLE_comp_appLE (toNorm_ext ep) (galY0Ext ep σ)
      (W0_ext ep) (W0_ext ep) (genMap ⁻¹ᵁ V0_ext ep) hle h_pre_to
    have h_r := Scheme.Hom.appLE_comp_appLE (specPhiK ep σ)
      (toNorm_ext ep) (W0_ext ep) (genMap ⁻¹ᵁ V0_ext ep) (genMap ⁻¹ᵁ V0_ext ep)
      h_pre_to hle_spec
    have hc := appLE_congr_y0 (toNorm_ext_galY0Ext ep σ) (W0_ext ep) (genMap ⁻¹ᵁ V0_ext ep)
      h_pre_l h_pre_comp
    change ((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) hle ≫
        (toNorm_ext ep).appLE _ _ _).hom a =
      (((toNorm_ext ep).appLE _ _ _) ≫ (specPhiK ep σ).appLE _ _ _).hom a
    rw [h_l, h_r, hc]
  rw [h_nat, genMapAppEquiv_specPhiK]

end GaloisOnY0Ext

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
