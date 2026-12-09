module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GaloisQSeriesDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GlobCompositumField
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionAction
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.CompositumExtension
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExpEquiv
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Global Unit Action on `K_ext(c)` Commuting with Galois (`GlobL1Descent`)

Builds:
1. `K_ext_unitAct M c : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →* (↥(K_ext M c) ≃ₐ[M.KGlob] ↥(K_ext M c))`,
   extending `act_U1` and fixing `E_cyc_qExp M c` pointwise.
2. `K_ext_unitAct_apply_qExp` and `K_ext_unitAct_apply_constEcyc`.
3. `K_ext_unitAct_comm_galAct`: commutativity of `K_ext_unitAct` and `K_ext_galAct`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section GlobL1Descent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

lemma dominantFunctionFieldMap_eq_of_eq {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst h; rfl

lemma isIso_muTorsActScheme_left
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    IsIso (muTorsActScheme M c a).left :=
  ⟨⟨(muTorsActScheme M c a⁻¹).left,
    by change (muTorsActScheme M c a ≫ muTorsActScheme M c a⁻¹).left = _
       rw [muTorsActScheme_comp, mul_inv_cancel, muTorsActScheme_one]; rfl,
    by change (muTorsActScheme M c a⁻¹ ≫ muTorsActScheme M c a).left = _
       rw [muTorsActScheme_comp, inv_mul_cancel, muTorsActScheme_one]; rfl⟩⟩

/-- Automorphism of `K(U_1 c)` over `M.KGlob` induced by `muTorsActScheme M c a`. -/
def unitAut_KU1
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
    (U_1 M 𝔫 c).functionField ≃ₐ[M.KGlob] (U_1 M 𝔫 c).functionField := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let α : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (muTorsActScheme M c a).left
  let α_inv : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (muTorsActScheme M c a⁻¹).left
  have hα_inv_hom : α_inv ≫ α = 𝟙 (U_1 M 𝔫 c) := by
    change (muTorsActScheme M c a⁻¹ ≫ muTorsActScheme M c a).left = _
    rw [muTorsActScheme_comp, inv_mul_cancel, muTorsActScheme_one]; rfl
  have hα_hom_inv : α ≫ α_inv = 𝟙 (U_1 M 𝔫 c) := by
    change (muTorsActScheme M c a ≫ muTorsActScheme M c a⁻¹).left = _
    rw [muTorsActScheme_comp, mul_inv_cancel, muTorsActScheme_one]; rfl
  have : IsIso α := ⟨⟨α_inv, hα_hom_inv, hα_inv_hom⟩⟩
  have : IsIso α_inv := ⟨⟨α, hα_inv_hom, hα_hom_inv⟩⟩
  have hcomm_uab (g : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c) [IsDominant g]
      (hg : g ≫ u1ToUab M 𝔫 c = u1ToUab M 𝔫 c) (k : M.KGlob) :
      (dominantFunctionFieldMap g).hom
          ((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom (ψ_Y_to_Uab M c (φK_Y_glob M c k))) =
        (dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom (ψ_Y_to_Uab M c (φK_Y_glob M c k)) := by
    have hc := ConcreteCategory.congr_hom (dominantFunctionFieldMap_comp g (u1ToUab M 𝔫 c))
      (ψ_Y_to_Uab M c (φK_Y_glob M c k))
    rw [ConcreteCategory.comp_apply] at hc
    rw [← hc, dominantFunctionFieldMap_eq_of_eq hg]
  have hα_uab : α ≫ u1ToUab M 𝔫 c = u1ToUab M 𝔫 c := by
    change (act_U1 M c a).asIso.hom.left ≫ u1ToUab M 𝔫 c = u1ToUab M 𝔫 c
    exact act_U1_comp_u1ToUab M c a
  refine
    { toRingEquiv :=
        { toFun := (dominantFunctionFieldMap α).hom
          invFun := (dominantFunctionFieldMap α_inv).hom
          left_inv := fun z ↦ by
            have hc := ConcreteCategory.congr_hom (dominantFunctionFieldMap_comp α_inv α) z
            rw [ConcreteCategory.comp_apply] at hc
            rw [← hc, dominantFunctionFieldMap_eq_of_eq hα_inv_hom, dominantFunctionFieldMap_id]; rfl
          right_inv := fun z ↦ by
            have hc := ConcreteCategory.congr_hom (dominantFunctionFieldMap_comp α α_inv) z
            rw [ConcreteCategory.comp_apply] at hc
            rw [← hc, dominantFunctionFieldMap_eq_of_eq hα_hom_inv, dominantFunctionFieldMap_id]; rfl
          map_mul' := (dominantFunctionFieldMap α).hom.map_mul
          map_add' := (dominantFunctionFieldMap α).hom.map_add }
      commutes' := fun k ↦ hcomm_uab α hα_uab k }

/-- Transported `(𝓞 F / 𝔓)ˣ` automorphism on `K1_qExp M c`. -/
def K1_unitAut
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    ↥(K1_qExp M c) ≃ₐ[M.KGlob] ↥(K1_qExp M c) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  let e : (U_1 M 𝔫 c).functionField ≃ₐ[M.KGlob] ↥(K1_qExp M c) :=
    (AlgEquiv.ofInjectiveField (qExpU1AlgHom M c)).trans (Subalgebra.equivOfEq _ _ rfl)
  (e.symm.trans (unitAut_KU1 M c a)).trans e

lemma K1_unitAut_apply_qExp
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (y : (U_1 M 𝔫 c).functionField) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    haveI : IsIso (muTorsActScheme M c a).left :=
      ⟨⟨(muTorsActScheme M c a⁻¹).left,
        by change (muTorsActScheme M c a ≫ muTorsActScheme M c a⁻¹).left = _; rw [muTorsActScheme_comp, mul_inv_cancel, muTorsActScheme_one]; rfl,
        by change (muTorsActScheme M c a⁻¹ ≫ muTorsActScheme M c a).left = _; rw [muTorsActScheme_comp, inv_mul_cancel, muTorsActScheme_one]; rfl⟩⟩
    (K1_unitAut M c a ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩).1 =
      qExp_U1 M c (dominantFunctionFieldMap (muTorsActScheme M c a).left y) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  let e : (U_1 M 𝔫 c).functionField ≃ₐ[M.KGlob] ↥(K1_qExp M c) :=
    (AlgEquiv.ofInjectiveField (qExpU1AlgHom M c)).trans (Subalgebra.equivOfEq _ _ rfl)
  have he_symm : e.symm ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩ = y := e.symm_apply_eq.mpr rfl
  change (e (unitAut_KU1 M c a (e.symm ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩))).1 = _
  rw [he_symm]
  rfl

/-- Underlying `M.KGlob`-automorphism of `K_ext(c)` extending `K1_unitAut M c a`. -/
def K_ext_unitAut
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    ↥(K_ext M c) ≃ₐ[M.KGlob] ↥(K_ext M c) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  let : FiniteDimensional M.KGlob ↥(E_cyc_qExp M c) := finiteDimensional_E_cyc_qExp M c
  let : IsGalois M.KGlob ↥(E_cyc_qExp M c) := isGalois_E_cyc_qExp M c
  (extendAlgEquiv_of_disjoint (K1_qExp M c) (E_cyc_qExp M c)
    (K1_qExp_inf_E_cyc_qExp M c) (K1_unitAut M c a)).choose

lemma K_ext_unitAut_apply_K1
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    ∀ x : ↥(K1_qExp M c),
      K_ext_unitAut M c a ⟨x.1, (le_sup_left : K1_qExp M c ≤ K_ext M c) x.2⟩ =
        ⟨(K1_unitAut M c a x).1, (le_sup_left : K1_qExp M c ≤ K_ext M c) (K1_unitAut M c a x).2⟩ :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  let : FiniteDimensional M.KGlob ↥(E_cyc_qExp M c) := finiteDimensional_E_cyc_qExp M c
  let : IsGalois M.KGlob ↥(E_cyc_qExp M c) := isGalois_E_cyc_qExp M c
  (extendAlgEquiv_of_disjoint (K1_qExp M c) (E_cyc_qExp M c)
    (K1_qExp_inf_E_cyc_qExp M c) (K1_unitAut M c a)).choose_spec.1

lemma K_ext_unitAut_apply_Ecyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    ∀ e : ↥(E_cyc_qExp M c),
      K_ext_unitAut M c a ⟨e.1, (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) e.2⟩ =
        ⟨e.1, (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) e.2⟩ :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  let : FiniteDimensional M.KGlob ↥(E_cyc_qExp M c) := finiteDimensional_E_cyc_qExp M c
  let : IsGalois M.KGlob ↥(E_cyc_qExp M c) := isGalois_E_cyc_qExp M c
  (extendAlgEquiv_of_disjoint (K1_qExp M c) (E_cyc_qExp M c)
    (K1_qExp_inf_E_cyc_qExp M c) (K1_unitAut M c a)).choose_spec.2

/-- Algebraic `(𝓞 F / 𝔓)ˣ`-action on `K_ext(c)` extending `act_U1` and fixing `E_cyc_qExp M c`
pointwise. -/
def K_ext_unitAct
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →* (↥(K_ext M c) ≃ₐ[M.KGlob] ↥(K_ext M c)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  { toFun := K_ext_unitAut M c
    map_one' := K_ext_algEquiv_ext M c
      (fun x ↦ by
        rw [K_ext_unitAut_apply_K1]
        obtain ⟨y, hy⟩ := (AlgHom.mem_fieldRange.mp x.2 : ∃ y, qExp_U1 M c y = x.1)
        have hx : x = ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
        rw [hx]
        refine Subtype.ext ?_
        have := isIso_muTorsActScheme_left M c 1
        change (K1_unitAut M c 1 ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩).1 = qExp_U1 M c y
        rw [K1_unitAut_apply_qExp]
        have hid : (muTorsActScheme M c 1).left = 𝟙 (U_1 M 𝔫 c) := by
          rw [muTorsActScheme_one]; rfl
        rw [dominantFunctionFieldMap_eq_of_eq hid]
        exact congrArg (qExp_U1 M c) (ConcreteCategory.congr_hom (dominantFunctionFieldMap_id (U_1 M 𝔫 c)) y))
      (fun e ↦ K_ext_unitAut_apply_Ecyc M c 1 e)
    map_mul' := fun a b ↦ K_ext_algEquiv_ext M c
      (fun x ↦ by
        simp only [AlgEquiv.mul_apply]
        rw [K_ext_unitAut_apply_K1, K_ext_unitAut_apply_K1, K_ext_unitAut_apply_K1]
        obtain ⟨y, hy⟩ := (AlgHom.mem_fieldRange.mp x.2 : ∃ y, qExp_U1 M c y = x.1)
        have hx : x = ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
        rw [hx]
        refine Subtype.ext ?_
        have := isIso_muTorsActScheme_left M c a
        have := isIso_muTorsActScheme_left M c b
        have := isIso_muTorsActScheme_left M c (a * b)
        change (K1_unitAut M c (a * b) ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩).1 =
          (K1_unitAut M c a (K1_unitAut M c b ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩)).1
        rw [K1_unitAut_apply_qExp]
        have hsub : K1_unitAut M c b ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩ =
            ⟨qExp_U1 M c (dominantFunctionFieldMap (muTorsActScheme M c b).left y), ⟨_, rfl⟩⟩ :=
          Subtype.ext (K1_unitAut_apply_qExp M c b y)
        rw [hsub, K1_unitAut_apply_qExp]
        have hc := ConcreteCategory.congr_hom (dominantFunctionFieldMap_comp
          (muTorsActScheme M c a).left (muTorsActScheme M c b).left) y
        rw [ConcreteCategory.comp_apply] at hc
        have hact : (muTorsActScheme M c a).left ≫ (muTorsActScheme M c b).left =
            (muTorsActScheme M c (a * b)).left := by
          change (muTorsActScheme M c a ≫ muTorsActScheme M c b).left = _
          rw [muTorsActScheme_comp]
        rw [← hc, dominantFunctionFieldMap_eq_of_eq hact])
      (fun e ↦ by
        simp only [AlgEquiv.mul_apply]
        rw [K_ext_unitAut_apply_Ecyc, K_ext_unitAut_apply_Ecyc, K_ext_unitAut_apply_Ecyc]) }

lemma K_ext_unitAct_apply_qExp
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (y : (U_1 M 𝔫 c).functionField) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    haveI : IsIso (muTorsActScheme M c a).left := isIso_muTorsActScheme_left M c a
    (K_ext_unitAct M c a ⟨qExp_U1 M c y, (le_sup_left : K1_qExp M c ≤ K_ext M c) ⟨y, rfl⟩⟩).1 =
      qExp_U1 M c (dominantFunctionFieldMap (muTorsActScheme M c a).left y) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  change (K_ext_unitAut M c a ⟨qExp_U1 M c y, (le_sup_left : K1_qExp M c ≤ K_ext M c) ⟨y, rfl⟩⟩).1 = _
  rw [K_ext_unitAut_apply_K1 M c a ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩]
  exact K1_unitAut_apply_qExp M c a y

lemma K_ext_unitAct_apply_constEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) (e : E_cyc M) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    K_ext_unitAct M c a ⟨constEcycHom M c e, (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) ⟨e, rfl⟩⟩ =
      ⟨constEcycHom M c e, (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) ⟨e, rfl⟩⟩ :=
  K_ext_unitAut_apply_Ecyc M c a ⟨constEcycHom M c e, ⟨e, rfl⟩⟩

lemma K_ext_unitAct_comm_galAct
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
      E_cyc M ≃ₐ[M.KGlob] E_cyc M) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    K_ext_galAct M c σ * K_ext_unitAct M c a = K_ext_unitAct M c a * K_ext_galAct M c σ := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  refine K_ext_algEquiv_ext M c (fun x ↦ ?_) (fun e ↦ ?_)
  · obtain ⟨y, hy⟩ := (AlgHom.mem_fieldRange.mp x.2 : ∃ y, qExp_U1 M c y = x.1)
    have hx : x = ⟨qExp_U1 M c y, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
    rw [hx]
    obtain ⟨u_σ, hσ⟩ := sigma_qExp_U1 M c σ
    have hIso_a : IsIso (muTorsActScheme M c a).left := ⟨⟨(muTorsActScheme M c a⁻¹).left,
      by change (muTorsActScheme M c a ≫ muTorsActScheme M c a⁻¹).left = _; rw [muTorsActScheme_comp, mul_inv_cancel, muTorsActScheme_one]; rfl,
      by change (muTorsActScheme M c a⁻¹ ≫ muTorsActScheme M c a).left = _; rw [muTorsActScheme_comp, inv_mul_cancel, muTorsActScheme_one]; rfl⟩⟩
    have hIso_σ : IsIso (muTorsActScheme M c u_σ).left := ⟨⟨(muTorsActScheme M c u_σ⁻¹).left,
      by change (muTorsActScheme M c u_σ ≫ muTorsActScheme M c u_σ⁻¹).left = _; rw [muTorsActScheme_comp, mul_inv_cancel, muTorsActScheme_one]; rfl,
      by change (muTorsActScheme M c u_σ⁻¹ ≫ muTorsActScheme M c u_σ).left = _; rw [muTorsActScheme_comp, inv_mul_cancel, muTorsActScheme_one]; rfl⟩⟩
    refine Subtype.ext ?_
    change mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective
        (K_ext_unitAct M c a ⟨qExp_U1 M c y, (le_sup_left : K1_qExp M c ≤ K_ext M c) ⟨y, rfl⟩⟩).1 =
      (K_ext_unitAct M c a ⟨mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective
        (qExp_U1 M c y), _⟩).1
    rw [K_ext_unitAct_apply_qExp]
    have h1 := RingHom.congr_fun hσ (dominantFunctionFieldMap (muTorsActScheme M c a).left y)
    have h2 := RingHom.congr_fun hσ y
    simp only [RingHom.comp_apply] at h1 h2
    have hσ' : mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective
          (qExp_U1 M c (dominantFunctionFieldMap (muTorsActScheme M c a).left y)) =
        qExp_U1 M c (dominantFunctionFieldMap (muTorsActScheme M c u_σ).left
          (dominantFunctionFieldMap (muTorsActScheme M c a).left y)) := by
      simpa [act_U1_hom_left] using h1
    rw [hσ']
    have hs : (⟨mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective (qExp_U1 M c y),
        (K_ext_galAct M c σ ⟨qExp_U1 M c y, (le_sup_left : K1_qExp M c ≤ K_ext M c) ⟨y, rfl⟩⟩).2⟩ :
          ↥(K_ext M c)) =
        ⟨qExp_U1 M c (dominantFunctionFieldMap (muTorsActScheme M c u_σ).left y),
          (le_sup_left : K1_qExp M c ≤ K_ext M c) ⟨_, rfl⟩⟩ :=
      Subtype.ext (by simpa [act_U1_hom_left] using h2)
    rw [hs, K_ext_unitAct_apply_qExp]
    have hcomp1 := ConcreteCategory.congr_hom (dominantFunctionFieldMap_comp
      (muTorsActScheme M c u_σ).left (muTorsActScheme M c a).left) y
    have hcomp2 := ConcreteCategory.congr_hom (dominantFunctionFieldMap_comp
      (muTorsActScheme M c a).left (muTorsActScheme M c u_σ).left) y
    rw [ConcreteCategory.comp_apply] at hcomp1 hcomp2
    have hcomm : (muTorsActScheme M c u_σ).left ≫ (muTorsActScheme M c a).left =
        (muTorsActScheme M c a).left ≫ (muTorsActScheme M c u_σ).left := by
      change (muTorsActScheme M c u_σ ≫ muTorsActScheme M c a).left =
        (muTorsActScheme M c a ≫ muTorsActScheme M c u_σ).left
      rw [muTorsActScheme_comp, muTorsActScheme_comp, mul_comm u_σ a]
    rw [← hcomp1, ← hcomp2, dominantFunctionFieldMap_eq_of_eq hcomm]
  · obtain ⟨z, hz⟩ := (AlgHom.mem_fieldRange.mp e.2 : ∃ z, constEcycHom M c z = e.1)
    have he : e = ⟨constEcycHom M c z, ⟨z, rfl⟩⟩ := Subtype.ext hz.symm
    rw [he]
    refine Subtype.ext ?_
    change mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective
        (K_ext_unitAct M c a ⟨constEcycHom M c z, (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) ⟨z, rfl⟩⟩).1 =
      (K_ext_unitAct M c a ⟨mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective
        (constEcycHom M c z), _⟩).1
    rw [K_ext_unitAct_apply_constEcyc]
    have heq : mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective (constEcycHom M c z) =
        constEcycHom M c (σ z) := by
      dsimp only [constEcycHom]
      rw [RingHom.comp_apply, mapFracFormalQSeries_algebraMap]
      refine congrArg (algebraMap _ _) (FormalQSeries.ext (funext fun ν ↦ ?_))
      classical
      change σ (if ν = PosSupport.zero _ then z else 0) = if ν = PosSupport.zero _ then σ z else 0
      split_ifs <;> simp
    have hs : (⟨mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective (constEcycHom M c z),
        (K_ext_galAct M c σ ⟨constEcycHom M c z, (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) ⟨z, rfl⟩⟩).2⟩ :
          ↥(K_ext M c)) =
        ⟨constEcycHom M c (σ z), (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) ⟨σ z, rfl⟩⟩ :=
      Subtype.ext heq
    rw [hs, K_ext_unitAct_apply_constEcyc, heq]

end GlobL1Descent

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
