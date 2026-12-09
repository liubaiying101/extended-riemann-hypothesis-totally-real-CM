module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartSetup
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Normalization Integrality and Denominator Clearing on `W_ℂ` (`ExtChartNorm`)

Proves `exists_integral_and_denom_W_ℂ`: every `s ∈ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)` is integral
over `Γ(C_ext_ℂ ep, V_ℂ ep j.1)` and satisfies `(ν0ℂ.app (q ⊗ 1)) * s = ν0ℂ.app p` for some
`q ∈ Γ((C_ext_O ep).scheme.left, V_O ep j.1) \ {0}` and `p ∈ Γ(C_ext_ℂ ep, V_ℂ ep j.1)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section NormalizationRelations

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

private lemma exists_integral_and_denom_W_ext (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (b : Γ(Y0Ext_O ep, W_ext ep j.1)) :
    letI := ((ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1)
      (W_ext_eq_preimage_V_O ep j.1).le).hom.toAlgebra
    IsIntegral Γ((C_ext_O ep).scheme.left, V_O ep j.1) b ∧
      ∃ (q p : Γ((C_ext_O ep).scheme.left, V_O ep j.1)), q ≠ 0 ∧
        ((ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1)
          (W_ext_eq_preimage_V_O ep j.1).le).hom q * b =
          ((ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1)
            (W_ext_eq_preimage_V_O ep j.1).le).hom p := by
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left :=
    isIntegral_rmExtNullClosure (C_ext_O ep)
  let C := (C_ext_O ep).scheme.left
  let f := C.fromSpecStalk (genericPoint C)
  have hV_ne : Nonempty (V_O ep j.1) := nonempty_V_O_of_nonempty_W_ℂ ep j.1 j.2
  have hgenV : genericPoint C ∈ V_O ep j.1 := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
  have htop : f ⁻¹ᵁ V_O ep j.1 = ⊤ := TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hgenV
  let eW : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ V_O ep j.1) ≅ Γ(f.normalization, W_ext ep j.1) :=
    f.normalization.presheaf.mapIso (eqToIso (by rw [W_ext_eq_preimage_V_O]; rfl)).op
  have heW_app : f.fromNormalization.app (V_O ep j.1) ≫ eW.hom =
      (ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1) (W_ext_eq_preimage_V_O ep j.1).le := by
    dsimp only [eW, Scheme.Hom.appLE, ν0Ext, CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
    congr 2
  let b' : Γ(f.normalization, W_ext ep j.1) := b
  let b₀ : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ V_O ep j.1) := eW.inv.hom b'
  have hb_int : letI := ((ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1)
      (W_ext_eq_preimage_V_O ep j.1).le).hom.toAlgebra
      IsIntegral Γ(C, V_O ep j.1) b := by
    have : IsIntegralHom f.fromNormalization := inferInstance
    let _ := (f.fromNormalization.app (V_O ep j.1)).hom.toAlgebra
    obtain ⟨P, hPm, hPb⟩ := (f.fromNormalization.isIntegral_app (V_O ep j.1)
      (isAffineOpen_V_O ep j.1)) b₀
    let _ := ((ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1)
      (W_ext_eq_preimage_V_O ep j.1).le).hom.toAlgebra
    refine ⟨P, hPm, ?_⟩
    have hcomp : ((ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1)
        (W_ext_eq_preimage_V_O ep j.1).le).hom =
        eW.hom.hom.comp (f.fromNormalization.app (V_O ep j.1)).hom := by
      rw [← heW_app]; rfl
    have hb_eq : eW.hom.hom b₀ = b := ConcreteCategory.congr_hom eW.inv_hom_id b'
    rw [← hb_eq]
    change Polynomial.eval₂ _ (eW.hom.hom b₀) P = 0
    rw [show algebraMap Γ(C, V_O ep j.1) Γ(Y0Ext_O ep, W_ext ep j.1) =
        eW.hom.hom.comp (f.fromNormalization.app (V_O ep j.1)).hom from hcomp,
      ← Polynomial.hom_eval₂ P (f.fromNormalization.app (V_O ep j.1)).hom eW.hom.hom b₀, hPb, map_zero]
  refine ⟨hb_int, ?_⟩
  let isoN := f.normalizationObjIso (isAffineOpen_V_O ep j.1)
  have htop_norm : f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ V_O ep j.1 = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, f.toNormalization_fromNormalization, htop]
  let toK : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ V_O ep j.1) →+* C.functionField :=
    (f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ V_O ep j.1) ⊤ htop_norm.ge ≫
      (Scheme.ΓSpecIso C.functionField).hom).hom
  have htoK_inj : Function.Injective toK := by
    let _ := (f.app (V_O ep j.1)).hom.toAlgebra
    have : IsIso ((Spec C.functionField).presheaf.map (homOfLE htop.ge).op) := by
      rw [show homOfLE htop.ge = eqToHom htop.symm from Subsingleton.elim _ _, eqToHom_op, eqToHom_map]
      infer_instance
    have h1 : f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ V_O ep j.1) ⊤ htop_norm.ge =
        isoN.hom ≫ CommRingCat.ofHom (integralClosure Γ(C, V_O ep j.1)
          Γ(Spec C.functionField, f ⁻¹ᵁ V_O ep j.1)).val.toRingHom ≫
          (Spec C.functionField).presheaf.map (homOfLE htop.ge).op := by
      dsimp only [Scheme.Hom.appLE]
      rw [f.toNormalization_app_preimage ⟨V_O ep j.1, isAffineOpen_V_O ep j.1⟩, Category.assoc, Category.assoc]
      congr 2
    intro x y hxy
    refine isoN.commRingCatIsoToRingEquiv.injective (Subtype.ext
      ((ConcreteCategory.bijective_of_isIso ((Spec C.functionField).presheaf.map (homOfLE htop.ge).op)).1
        ((Scheme.ΓSpecIso C.functionField).commRingCatIsoToRingEquiv.injective ?_)))
    dsimp only [toK] at hxy; rw [h1] at hxy; exact hxy
  have hcomm (a : Γ(C, V_O ep j.1)) :
      toK ((f.fromNormalization.app (V_O ep j.1)).hom a) = C.germToFunctionField (V_O ep j.1) a := by
    have hcomp : f.fromNormalization.app (V_O ep j.1) ≫
        f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ V_O ep j.1) ⊤ htop_norm.ge =
        f.appLE (V_O ep j.1) ⊤ htop.ge := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      congr 1; exact f.toNormalization_fromNormalization
    have happ := ConcreteCategory.congr_hom (hcomp =≫ (Scheme.ΓSpecIso C.functionField).hom) a
    have hm : (Spec C.functionField).presheaf.map (homOfLE (le_top : f ⁻¹ᵁ V_O ep j.1 ≤ ⊤)).op ≫
        (Spec C.functionField).presheaf.map (homOfLE htop.ge).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 _)]
      exact CategoryTheory.Functor.map_id _ _
    have hfapp : (f.appLE (V_O ep j.1) ⊤ htop.ge ≫ (Scheme.ΓSpecIso C.functionField).hom).hom a =
        C.germToFunctionField (V_O ep j.1) a := by
      dsimp only [Scheme.Hom.appLE]
      dsimp only [C] at hm ⊢
      rw [Scheme.fromSpecStalk_app hgenV, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc ((Spec _).presheaf.map (homOfLE _).op) _ (Scheme.ΓSpecIso _).hom,
        hm, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    exact happ.trans hfapp
  let _ : Algebra Γ(C, V_O ep j.1) C.functionField := (C.germToFunctionField (V_O ep j.1)).hom.toAlgebra
  have : IsFractionRing Γ(C, V_O ep j.1) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C (V_O ep j.1) (isAffineOpen_V_O ep j.1)
  obtain ⟨p, q, hq0, hpq⟩ := IsFractionRing.div_surjective (A := Γ(C, V_O ep j.1)) (toK b₀)
  have hq_ne : (q : Γ(C, V_O ep j.1)) ≠ 0 := nonZeroDivisors.ne_zero hq0
  have hmul₀ : (f.fromNormalization.app (V_O ep j.1)).hom q * b₀ =
      (f.fromNormalization.app (V_O ep j.1)).hom p := htoK_inj <| by
    rw [map_mul, hcomm, hcomm]
    change algebraMap Γ(C, V_O ep j.1) C.functionField q * toK b₀ =
      algebraMap Γ(C, V_O ep j.1) C.functionField p
    rw [← hpq, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀
      ((map_ne_zero_iff (algebraMap Γ(C, V_O ep j.1) C.functionField)
        (IsFractionRing.injective Γ(C, V_O ep j.1) C.functionField)).mpr hq_ne), mul_one]
  refine ⟨q, p, hq_ne, ?_⟩
  have hcongr := congrArg eW.hom.hom hmul₀
  rw [map_mul] at hcongr
  have h1 : eW.hom.hom ((f.fromNormalization.app (V_O ep j.1)).hom q) =
      ((ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1)
        (W_ext_eq_preimage_V_O ep j.1).le).hom q :=
    ConcreteCategory.congr_hom heW_app q
  have h2 : eW.hom.hom ((f.fromNormalization.app (V_O ep j.1)).hom p) =
      ((ν0Ext (C_ext_O ep)).appLE (V_O ep j.1) (W_ext ep j.1)
        (W_ext_eq_preimage_V_O ep j.1).le).hom p :=
    ConcreteCategory.congr_hom heW_app p
  have hb_eq : eW.hom.hom b₀ = b := ConcreteCategory.congr_hom eW.inv_hom_id b'
  rwa [h1, h2, hb_eq] at hcongr

lemma exists_integral_and_denom_W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (s : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) :
    letI := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
    IsIntegral Γ(C_ext_ℂ ep, V_ℂ ep j.1) s ∧
      ∃ (q : Γ((C_ext_O ep).scheme.left, V_O ep j.1)) (p : Γ(C_ext_ℂ ep, V_ℂ ep j.1)),
        q ≠ 0 ∧ algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)
          ((pC_extℂ ep).app (V_O ep j.1) q) * s =
          algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) p := by
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
  let C := (C_ext_O ep).scheme.left
  let ν := ν0Ext (C_ext_O ep)
  let _ := openAlgebraO (C_ext_O ep).scheme.hom (V_O ep j.1)
  let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j.1)
  let _ := openAlgebraO (sY0Ext (C_ext_O ep)) (W_ext ep j.1)
  let _ := bcOpenAlgebraO (sY0Ext (C_ext_O ep)) ℂ (W_ℂ ep j.1)
  let eA := pullbackTensorEquivOfIsAffineOpen (s := (C_ext_O ep).scheme.hom) (R' := ℂ) (isAffineOpen_V_O ep j.1)
  let eB := pullbackTensorEquivOfIsAffineOpen (s := sY0Ext (C_ext_O ep)) (R' := ℂ) (isAffineOpen_W_ext ep j.1)
  let νO := (ν.appLE (V_O ep j.1) (W_ext ep j.1) (W_ext_eq_preimage_V_O ep j.1).le).hom
  have hcomp_tens (a : Γ(C, V_O ep j.1)) (c : ℂ) :
      algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)
        (eA (a ⊗ₜ[O_ext ep] c)) = eB (νO a ⊗ₜ[O_ext ep] c) := by
    change ((ν0ℂ ep).appLE _ _ _).hom (pullbackTensorHom _ ℂ (V_O ep j.1) (a ⊗ₜ c)) =
      pullbackTensorHom _ ℂ (W_ext ep j.1) (νO a ⊗ₜ c)
    rw [pullbackTensorHom_tmul, pullbackTensorHom_tmul, map_mul]
    congr 1
    · have hL : (pC_extℂ ep).app (V_O ep j.1) ≫
          (ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le =
          ν.appLE (V_O ep j.1) (W_ext ep j.1) (W_ext_eq_preimage_V_O ep j.1).le ≫
            (pY0ℂ ep).app (W_ext ep j.1) := by
        rw [Scheme.Hom.app_eq_appLE (pC_extℂ ep), Scheme.Hom.app_eq_appLE (pY0ℂ ep),
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        congr 1; exact ν0ℂ_fst ep
      exact ConcreteCategory.congr_hom hL a
    · have h1 : toOpenR' (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j.1) c =
          (sC_extℂ ep).appLE ⊤ (V_ℂ ep j.1) (le_top : V_ℂ ep j.1 ≤ sC_extℂ ep ⁻¹ᵁ ⊤)
            ((Scheme.ΓSpecIso (.of ℂ)).inv c) := rfl
      have h2 : toOpenR' (sY0Ext (C_ext_O ep)) ℂ (W_ℂ ep j.1) c =
          (sY0ℂ ep).appLE ⊤ (W_ℂ ep j.1) (le_top : W_ℂ ep j.1 ≤ sY0ℂ ep ⁻¹ᵁ ⊤)
            ((Scheme.ΓSpecIso (.of ℂ)).inv c) := rfl
      rw [h1, h2]
      have hR : (sC_extℂ ep).appLE ⊤ (V_ℂ ep j.1) (le_top : V_ℂ ep j.1 ≤ sC_extℂ ep ⁻¹ᵁ ⊤) ≫
          (ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le =
          (sY0ℂ ep).appLE ⊤ (W_ℂ ep j.1) (le_top : W_ℂ ep j.1 ≤ sY0ℂ ep ⁻¹ᵁ ⊤) := by
        have hcomp := Scheme.Hom.appLE_comp_appLE (ν0ℂ ep) (sC_extℂ ep) ⊤ (V_ℂ ep j.1)
          (W_ℂ ep j.1) (le_top : V_ℂ ep j.1 ≤ sC_extℂ ep ⁻¹ᵁ ⊤) (W_ℂ_eq_preimage_V_ℂ ep j.1).le
        refine hcomp.trans ?_; congr 1; exact ν0ℂ_snd ep
      exact ConcreteCategory.congr_hom hR ((Scheme.ΓSpecIso (.of ℂ)).inv c)
  let s_tens := eB.symm s
  have hs_props : IsIntegral Γ(C_ext_ℂ ep, V_ℂ ep j.1) (eB s_tens) ∧
      ∃ (q : Γ(C, V_O ep j.1)) (p : Γ(C_ext_ℂ ep, V_ℂ ep j.1)),
        q ≠ 0 ∧ algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)
          (((pC_extℂ ep).app (V_O ep j.1)).hom q) * (eB s_tens) =
          algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) p := by
    induction s_tens using TensorProduct.inductionOn with
    | tmul b c =>
      obtain ⟨hb_int, q, p, hq, hqp⟩ := exists_integral_and_denom_W_ext ep j b
      have hint_bc : IsIntegral Γ(C_ext_ℂ ep, V_ℂ ep j.1) (eB (b ⊗ₜ[O_ext ep] c)) := by
        let _ := νO.toAlgebra
        obtain ⟨P, hPm, hPb⟩ := hb_int
        let incA : Γ(C, V_O ep j.1) →+* Γ(C_ext_ℂ ep, V_ℂ ep j.1) :=
          ((pC_extℂ ep).app (V_O ep j.1)).hom
        have hb_int' : IsIntegral Γ(C_ext_ℂ ep, V_ℂ ep j.1) (eB (b ⊗ₜ[O_ext ep] (1 : ℂ))) :=
          ⟨P.map incA, hPm.map incA, by
            have h1 : eB (b ⊗ₜ[O_ext ep] (1 : ℂ)) = ((pY0ℂ ep).app (W_ext ep j.1)).hom b := by
              change pullbackTensorHom _ ℂ (W_ext ep j.1) (b ⊗ₜ 1) = _
              rw [pullbackTensorHom_tmul, map_one, mul_one]
            have h2 : (algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)).comp incA =
                ((pY0ℂ ep).app (W_ext ep j.1)).hom.comp νO := by
              ext a
              have ha1 : incA a = eA (a ⊗ₜ[O_ext ep] (1 : ℂ)) := by
                change _ = pullbackTensorHom _ ℂ (V_O ep j.1) (a ⊗ₜ 1)
                rw [pullbackTensorHom_tmul, map_one, mul_one]
              have hb1 : ((pY0ℂ ep).app (W_ext ep j.1)).hom (νO a) = eB (νO a ⊗ₜ[O_ext ep] (1 : ℂ)) := by
                change _ = pullbackTensorHom _ ℂ (W_ext ep j.1) (νO a ⊗ₜ 1)
                rw [pullbackTensorHom_tmul, map_one, mul_one]
              change (algebraMap _ _) (incA a) = ((pY0ℂ ep).app (W_ext ep j.1)).hom (νO a)
              rw [ha1, hb1, hcomp_tens a 1]
            rw [Polynomial.eval₂_map, h1, h2,
              ← Polynomial.hom_eval₂ P νO ((pY0ℂ ep).app (W_ext ep j.1)).hom b]
            change ((pY0ℂ ep).app (W_ext ep j.1)).hom (Polynomial.eval₂ (algebraMap _ _) b P) = 0
            rw [hPb, map_zero]⟩
        have hc_eq : eB (b ⊗ₜ[O_ext ep] c) = eB (b ⊗ₜ 1) *
            algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) (eA (1 ⊗ₜ c)) := by
          rw [hcomp_tens 1 c, map_one, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hc_eq]; exact hb_int'.mul isIntegral_algebraMap
      refine ⟨hint_bc, q, eA (p ⊗ₜ c), hq, ?_⟩
      have hq1 : ((pC_extℂ ep).app (V_O ep j.1)).hom q = eA (q ⊗ₜ 1) := by
        change _ = pullbackTensorHom _ ℂ (V_O ep j.1) (q ⊗ₜ 1)
        rw [pullbackTensorHom_tmul, map_one, mul_one]
      rw [hq1, hcomp_tens q 1, hcomp_tens p c, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, hqp]
    | add x y hx hy =>
      obtain ⟨hx_int, q₁, p₁, hq₁, hrel₁⟩ := hx
      obtain ⟨hy_int, q₂, p₂, hq₂, hrel₂⟩ := hy
      have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left :=
        isIntegral_rmExtNullClosure (C_ext_O ep)
      have : Nonempty (V_O ep j.1) := nonempty_V_O_of_nonempty_W_ℂ ep j.1 j.2
      have : IsDomain Γ(C, V_O ep j.1) :=
        Function.Injective.isDomain (C.germToFunctionField (V_O ep j.1)).hom
          (C.germToFunctionField_injective (V_O ep j.1))
      refine ⟨by rw [map_add]; exact hx_int.add hy_int, q₁ * q₂,
          ((pC_extℂ ep).app (V_O ep j.1)).hom q₂ * p₁ +
          ((pC_extℂ ep).app (V_O ep j.1)).hom q₁ * p₂, mul_ne_zero hq₁ hq₂, ?_⟩
      let φ := algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)
      have hadd : φ (((pC_extℂ ep).app (V_O ep j.1)).hom (q₁ * q₂)) * eB (x + y) =
          φ (((pC_extℂ ep).app (V_O ep j.1)).hom q₂) * (φ (((pC_extℂ ep).app (V_O ep j.1)).hom q₁) * eB x) +
          φ (((pC_extℂ ep).app (V_O ep j.1)).hom q₁) * (φ (((pC_extℂ ep).app (V_O ep j.1)).hom q₂) * eB y) := by
        rw [map_add (eB), map_mul ((pC_extℂ ep).app (V_O ep j.1)).hom, map_mul φ]; ring
      change φ (((pC_extℂ ep).app (V_O ep j.1)).hom (q₁ * q₂)) * eB (x + y) = _
      rw [hadd, hrel₁, hrel₂, map_add, map_mul, map_mul]
  have hss : eB s_tens = s := eB.apply_symm_apply s
  rwa [hss] at hs_props

end NormalizationRelations

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
