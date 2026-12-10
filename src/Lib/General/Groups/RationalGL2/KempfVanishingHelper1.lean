module

public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.NablaSLProperties
public import Lib.General.Groups.RationalGL2.TensorCofree
import Lib.General.Groups.RationalGL2.KempfVanishingCore
import Lib.General.Groups.RationalGL2.RightDerivedLES
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives

/-!
# Tensor, twist and dual-comodule helpers for `KempfVanishing`

Split off from `KempfVanishing` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

namespace KempfVanishingHelper

lemma tensorGL2_isZero_right (V W : GL2Mod R) (hW : Limits.IsZero W) :
    Limits.IsZero (tensorGL2 R V W) := by
  have hsubW : Subsingleton W := ⟨fun w₁ w₂ ↦ by
    have hz : ∀ w : W, w = 0 := fun w ↦ by
      have hid : (𝟙 W : W ⟶ W) = 0 := hW.eq_of_src (𝟙 W) 0
      exact congrArg (fun φ : W ⟶ W ↦ φ w) hid
    rw [hz w₁, hz w₂]⟩
  have hsub : Subsingleton (tensorGL2 R V W) := ⟨fun x y ↦ by
    have hx : ∀ z : V ⊗[R] W, z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul v w => rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
    exact (hx x).trans (hx y).symm⟩
  exact isZero_of_equiv_subsingleton R (Equiv.refl (tensorGL2 R V W))

noncomputable def tensorGL2_rid (A : GL2Mod R) :
    tensorGL2 R A (trivialGL2 R) ≅ A := by
  dsimp only [tensorGL2, trivialGL2]
  letI : TauCeti.Comodule R (OGL2 R) R := TauCeti.Comodule.trivial
  letI := TauCeti.Comodule.tensor R (OGL2 R) A R
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) (TensorProduct.rid R A)
    (LinearMap.ext fun z ↦ ?_)
  induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
  | tmul a r =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    rw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
      TauCeti.Comodule.trivial_coact_apply, TauCeti.Comodule.tensorCombine_rid, map_smul]

noncomputable def tensorB_assoc (A B C : BMod R) :
    tensorB R (tensorB R A B) C ≅ tensorB R A (tensorB R B C) := by
  dsimp only [tensorB]
  letI := TauCeti.Comodule.tensor R (OB R) A B
  letI := TauCeti.Comodule.tensor R (OB R) B C
  letI := TauCeti.Comodule.tensor R (OB R) (A ⊗[R] B) C
  letI := TauCeti.Comodule.tensor R (OB R) A (B ⊗[R] C)
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) (TensorProduct.assoc R A B C)
    (LinearMap.ext fun z ↦ ?_)
  induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
  | tmul x c => induction x using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul a b =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
      rw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
        TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
        TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
        TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
      exact TauCeti.Comodule.tensorCombine_assoc (R := R) (C := OB R) _ _ _

noncomputable def tensorB_lid (A : BMod R) : tensorB R (trivialB R) A ≅ A := by
  dsimp only [tensorB, trivialB]
  letI : TauCeti.Comodule R (OB R) R := TauCeti.Comodule.trivial
  letI := TauCeti.Comodule.tensor R (OB R) R A
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) (TensorProduct.lid R A)
    (LinearMap.ext fun z ↦ ?_)
  induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
  | tmul r a =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    rw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
      TauCeti.Comodule.trivial_coact_apply, TauCeti.Comodule.tensorCombine_lid, map_smul]

noncomputable def tensorB_charModule_iso (a₁ b₁ a₂ b₂ : ℤ) :
    tensorB R (charModule R a₁ b₁) (charModule R a₂ b₂) ≅
      charModule R (a₁ + a₂) (b₁ + b₂) := by
  let e : (tensorB R (charModule R a₁ b₁) (charModule R a₂ b₂) : Type u) ≃ₗ[R]
      (charModule R (a₁ + a₂) (b₁ + b₂) : Type u) :=
    TensorProduct.lid R R
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) e
    (TensorProduct.ext' fun (r : charModule R a₁ b₁) (s : charModule R a₂ b₂) ↦ ?_)
  let r' : R := r
  let s' : R := s
  have h1 : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a₁ b₁) r =
      r ⊗ₜ[R] (weightChar R a₁ b₁ : OB R) :=
    TauCeti.Comodule.groupLike_coact_apply (weightChar R a₁ b₁) r'
  have h2 : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a₂ b₂) s =
      s ⊗ₜ[R] (weightChar R a₂ b₂ : OB R) :=
    TauCeti.Comodule.groupLike_coact_apply (weightChar R a₂ b₂) s'
  have h3 : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R (a₁ + a₂) (b₁ + b₂))
        (r' • s') =
      (r' • s') ⊗ₜ[R] (weightChar R (a₁ + a₂) (b₁ + b₂) : OB R) :=
    TauCeti.Comodule.groupLike_coact_apply (weightChar R (a₁ + a₂) (b₁ + b₂)) (r' • s')
  have htc : TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorB R (charModule R a₁ b₁) (charModule R a₂ b₂)) (r ⊗ₜ[R] s) =
      TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a₁ b₁) r ⊗ₜ[R]
          TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a₂ b₂) s) :=
    TauCeti.Comodule.tensorCoact_tmul r s
  change TensorProduct.map e.toLinearMap LinearMap.id
      (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorB R (charModule R a₁ b₁) (charModule R a₂ b₂)) (r ⊗ₜ[R] s)) =
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R (a₁ + a₂) (b₁ + b₂)) (r' • s')
  have hL : TensorProduct.map e.toLinearMap LinearMap.id
      (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorB R (charModule R a₁ b₁) (charModule R a₂ b₂)) (r ⊗ₜ[R] s)) =
      (r' • s') ⊗ₜ[R] ((weightChar R a₁ b₁ : OB R) * (weightChar R a₂ b₂ : OB R)) := by
    rw [htc]
    have htm : TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a₁ b₁) r ⊗ₜ[R]
            TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a₂ b₂) s) =
        (r ⊗ₜ[R] s) ⊗ₜ[R] ((weightChar R a₁ b₁ : OB R) * (weightChar R a₂ b₂ : OB R)) := by
      rw [h1, h2]
      exact TauCeti.Comodule.tensorCombine_tmul_tmul r _ s _
    have he : e (r ⊗ₜ[R] s) = r' * s' := by
      change (TensorProduct.lid R R) (r' ⊗ₜ[R] s') = r' * s'
      rw [TensorProduct.lid_tmul, smul_eq_mul]
    rw [htm]
    exact (TensorProduct.map_tmul e.toLinearMap LinearMap.id (r ⊗ₜ[R] s) _).trans
      (congrArg (· ⊗ₜ[R] _) he)
  rw [hL, h3, ← GroupLike.val_mul, ← weightChar_add]

noncomputable def tensorMapIsoB {A₁ A₂ B₁ B₂ : BMod R} (e₁ : A₁ ≅ A₂) (e₂ : B₁ ≅ B₂) :
    tensorB R A₁ B₁ ≅ tensorB R A₂ B₂ where
  hom := tensorMapB R e₁.hom e₂.hom
  inv := tensorMapB R e₁.inv e₂.inv
  hom_inv_id := TauCeti.Comodule.Hom.toLinearMap_injective (by
    change TensorProduct.map e₁.inv.toLinearMap e₂.inv.toLinearMap ∘ₗ
        TensorProduct.map e₁.hom.toLinearMap e₂.hom.toLinearMap =
      LinearMap.id
    have h1 : e₁.inv.toLinearMap ∘ₗ e₁.hom.toLinearMap = LinearMap.id :=
      congrArg TauCeti.Comodule.Hom.toLinearMap e₁.hom_inv_id
    have h2 : e₂.inv.toLinearMap ∘ₗ e₂.hom.toLinearMap = LinearMap.id :=
      congrArg TauCeti.Comodule.Hom.toLinearMap e₂.hom_inv_id
    rw [← TensorProduct.map_comp, h1, h2, TensorProduct.map_id])
  inv_hom_id := TauCeti.Comodule.Hom.toLinearMap_injective (by
    change TensorProduct.map e₁.hom.toLinearMap e₂.hom.toLinearMap ∘ₗ
        TensorProduct.map e₁.inv.toLinearMap e₂.inv.toLinearMap =
      LinearMap.id
    have h1 : e₁.hom.toLinearMap ∘ₗ e₁.inv.toLinearMap = LinearMap.id :=
      congrArg TauCeti.Comodule.Hom.toLinearMap e₁.inv_hom_id
    have h2 : e₂.hom.toLinearMap ∘ₗ e₂.inv.toLinearMap = LinearMap.id :=
      congrArg TauCeti.Comodule.Hom.toLinearMap e₂.inv_hom_id
    rw [← TensorProduct.map_comp, h1, h2, TensorProduct.map_id])

lemma tensorB_right_comp_zero (M : BMod R) {A B C : BMod R}
    {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0) :
    tensorMapB R f (𝟙 M) ≫ tensorMapB R g (𝟙 M) = 0 :=
  TauCeti.Comodule.Hom.toLinearMap_injective (by
    change TensorProduct.map g.toLinearMap (LinearMap.id : M →ₗ[R] M) ∘ₗ
        TensorProduct.map f.toLinearMap (LinearMap.id : M →ₗ[R] M) = 0
    rw [← TensorProduct.map_comp,
      show g.toLinearMap ∘ₗ f.toLinearMap = 0 from congrArg TauCeti.Comodule.Hom.toLinearMap hfg,
      TensorProduct.map_zero_left])

lemma tensorB_right_shortExact (M : BMod R) [Module.Flat R M]
    {S : ShortComplex (BMod R)} (hS : S.ShortExact) :
    (ShortComplex.mk (tensorMapB R S.f (𝟙 M)) (tensorMapB R S.g (𝟙 M))
      (tensorB_right_comp_zero R M S.zero)).ShortExact := by
  refine TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · change Function.Exact (S.f.toLinearMap.rTensor M) (S.g.toLinearMap.rTensor M)
    exact rTensor_exact M (S.comoduleCat_exact_iff_function_exact.1 hS.exact)
      hS.comoduleCat_surjective_g
  · change Function.Injective (S.f.toLinearMap.rTensor M)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ hS.comoduleCat_injective_f
  · change Function.Surjective (S.g.toLinearMap.rTensor M)
    exact LinearMap.rTensor_surjective M hS.comoduleCat_surjective_g

lemma iso_of_rightDerived_one_of_zero_flank {S : ShortComplex (BMod R)}
    (hS : S.ShortExact)
    (h0 : Limits.IsZero ((rightDerivedInd R 0).obj S.X₃))
    (h1 : Limits.IsZero ((rightDerivedInd R 1).obj S.X₃)) :
    Nonempty ((rightDerivedInd R 1).obj S.X₁ ≅ (rightDerivedInd R 1).obj S.X₂) := by
  obtain ⟨δ, _, _, _, hδex₂⟩ := exists_rightDerived_connecting (indBToGL2 R) hS 0
  obtain ⟨hfg, hex₂⟩ := rightDerived_shortExact_exact₂ (indBToGL2 R) hS 1
  have hδ0 : δ = 0 := h0.eq_of_src δ 0
  have hg0 : (rightDerivedInd R 1).map S.g = 0 := h1.eq_of_tgt _ 0
  have hmono : Mono ((rightDerivedInd R 1).map S.f) :=
    (ShortComplex.exact_iff_mono _ hδ0).1 hδex₂
  have hepi : Epi ((rightDerivedInd R 1).map S.f) :=
    (ShortComplex.exact_iff_epi _ hg0).1 hex₂
  have : IsIso ((rightDerivedInd R 1).map S.f) := isIso_of_mono_of_epi _
  exact ⟨asIso ((rightDerivedInd R 1).map S.f)⟩

noncomputable def detPowModule_zero_iso : detPowModule R 0 ≅ trivialGL2 R := by
  dsimp only [detPowModule, trivialGL2]
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) (LinearEquiv.refl R R)
    (LinearMap.ext fun (r : R) ↦ ?_)
  have h0 : @TauCeti.Comodule.coact R (OGL2 R) R _ _ _ _ _ _
      (TauCeti.Comodule.groupLike (detGroupLike R ^ (0 : ℤ))) r = r ⊗ₜ[R] (1 : OGL2 R) :=
    (TauCeti.Comodule.groupLike_coact_apply (detGroupLike R ^ (0 : ℤ)) r).trans
      (by rw [zpow_zero, GroupLike.val_one])
  have ht : @TauCeti.Comodule.coact R (OGL2 R) R _ _ _ _ _ _ TauCeti.Comodule.trivial r =
      r ⊗ₜ[R] (1 : OGL2 R) :=
    @TauCeti.Comodule.trivial_coact_apply R (OGL2 R) R _ _ _ _ _ r
  simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap,
    TensorProduct.map_id, LinearMap.id_apply]
  exact h0.trans ht.symm

lemma gl2ToB_detGroupLike_zpow (m : ℤ) :
    (gl2ToB R).hom ((detGroupLike R ^ m : GroupLike R (OGL2 R)) : OGL2 R) =
      (weightChar R m m : OB R) := by
  have h1 : (gl2ToB R).hom (detGroupLike R : OGL2 R) = (weightChar R 1 1 : OB R) :=
    map_detGroupLike_gl2ToB R
  have hinv : (gl2ToB R).hom (((detGroupLike R)⁻¹ : GroupLike R (OGL2 R)) : OGL2 R) =
      (weightChar R (-1) (-1) : OB R) := by
    have hu : IsUnit (weightChar R 1 1 : OB R) :=
      ⟨⟨weightChar R 1 1, (weightChar R (-1) (-1) : OB R),
        by rw [← GroupLike.val_mul, ← weightChar_add]; simp [weightChar_zero],
        by rw [← GroupLike.val_mul, ← weightChar_add]; simp [weightChar_zero]⟩, rfl⟩
    refine hu.mul_right_cancel ?_
    calc (gl2ToB R).hom (((detGroupLike R)⁻¹ : GroupLike R (OGL2 R)) : OGL2 R) *
          (weightChar R 1 1 : OB R)
        = (gl2ToB R).hom (((detGroupLike R)⁻¹ : GroupLike R (OGL2 R)) : OGL2 R) *
            (gl2ToB R).hom (detGroupLike R : OGL2 R) := by rw [h1]
      _ = 1 := by
          rw [← map_mul, ← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one, map_one]
      _ = (weightChar R (-1) (-1) : OB R) * (weightChar R 1 1 : OB R) := by
          rw [← GroupLike.val_mul, ← weightChar_add]; simp [weightChar_zero]
  refine Int.induction_on m (by simp [weightChar_zero])
    (fun k ih ↦ by
      rw [zpow_add, zpow_one, GroupLike.val_mul, map_mul, ih, h1, ← GroupLike.val_mul,
        ← weightChar_add])
    (fun k ih ↦ by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, GroupLike.val_mul, map_mul, ih, hinv,
        ← GroupLike.val_mul, ← weightChar_add])

lemma resB_coact_apply (R : Type u) [CommRing R] (M : GL2Mod R) (m : (resB R).obj M) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj M) m =
      TensorProduct.map LinearMap.id (gl2ToB R).hom.toLinearMap
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := M) m) :=
  rfl

noncomputable def resB_detPowModule_iso (m : ℤ) :
    (resB R).obj (detPowModule R m) ≅ charModule R m m := by
  let e : ((resB R).obj (detPowModule R m) : Type u) ≃ₗ[R] (charModule R m m : Type u) :=
    LinearEquiv.refl R R
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) e (LinearMap.ext fun r ↦ ?_)
  let r' : R := r
  have hL : TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := (resB R).obj (detPowModule R m)) r =
      r ⊗ₜ[R] (weightChar R m m : OB R) := by
    have hD : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := detPowModule R m) r =
        r' ⊗ₜ[R] ((detGroupLike R ^ m : GroupLike R (OGL2 R)) : OGL2 R) :=
      TauCeti.Comodule.groupLike_coact_apply ((detGroupLike R) ^ m) r'
    rw [resB_coact_apply R (detPowModule R m) r, hD]
    change TensorProduct.map (LinearMap.id : R →ₗ[R] R) (gl2ToB R).hom.toLinearMap
        (r' ⊗ₜ[R] ((detGroupLike R ^ m : GroupLike R (OGL2 R)) : OGL2 R)) =
      r' ⊗ₜ[R] (weightChar R m m : OB R)
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact congrArg (r' ⊗ₜ[R] ·) (gl2ToB_detGroupLike_zpow R m)
  have hR : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R m m) (e r) =
      (e r) ⊗ₜ[R] (weightChar R m m : OB R) :=
    TauCeti.Comodule.groupLike_coact_apply (weightChar R m m) r'
  change TensorProduct.map e.toLinearMap LinearMap.id
      (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := (resB R).obj (detPowModule R m)) r) =
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R m m) (e r)
  rw [hL, TensorProduct.map_tmul, LinearMap.id_apply, hR]; rfl

noncomputable def dualG (V : GL2Mod R) [Module.Finite R V] [Module.Projective R V] :
    GL2Mod R :=
  letI := TauCeti.Comodule.dual R (OGL2 R) V
  TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R V)

lemma antipode_weightChar (a b : ℤ) :
    HopfAlgebra.antipode R (weightChar R a b : OB R) = (weightChar R (-a) (-b) : OB R) := by
  have hm := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) (weightChar R a b : OB R)
  rw [(weightChar R a b).isGroupLikeElem_val.comul_eq_tmul_self,
    (weightChar R a b).isGroupLikeElem_val.counit_eq_one,
    LinearMap.lTensor_tmul, LinearMap.mul'_apply, map_one] at hm
  calc HopfAlgebra.antipode R (weightChar R a b : OB R)
      = (weightChar R a b : OB R) * HopfAlgebra.antipode R (weightChar R a b : OB R) *
          (weightChar R (-a) (-b) : OB R) := by
          rw [mul_assoc, mul_comm (HopfAlgebra.antipode R _), ← mul_assoc,
            ← GroupLike.val_mul, ← weightChar_add]
          simp [weightChar_zero]
    _ = (weightChar R (-a) (-b) : OB R) := by rw [hm, one_mul]

lemma gl2ToB_antipode (x : OGL2 R) :
    (gl2ToB R).hom (HopfAlgebra.antipode R x) =
      HopfAlgebra.antipode R ((gl2ToB R).hom x) := by
  let f : OGL2 R →ₗ[R] OB R := (gl2ToB R).hom.toLinearMap
  have hconv : WithConv.toConv (HopfAlgebra.antipode R ∘ₗ f) =
      WithConv.toConv (f ∘ₗ HopfAlgebra.antipode R) := by
    apply left_inv_eq_right_inv (a := WithConv.toConv f)
    · apply WithConv.ext; ext a
      change LinearMap.mul' R (OB R)
          (TensorProduct.map (HopfAlgebra.antipode R ∘ₗ f) f (Coalgebra.comul (R := R) a)) =
        algebraMap R (OB R) (Coalgebra.counit (R := R) a)
      have hmap1 : TensorProduct.map (HopfAlgebra.antipode R ∘ₗ f) f =
          (HopfAlgebra.antipode R).rTensor (OB R) ∘ₗ TensorProduct.map f f :=
        TensorProduct.ext' fun _ _ ↦ rfl
      have hcm : TensorProduct.map f f (Coalgebra.comul (R := R) a) =
          Coalgebra.comul (R := R) (f a) :=
        LinearMap.congr_fun (gl2ToB R).hom.toCoalgHom.map_comp_comul a
      rw [hmap1, LinearMap.comp_apply, hcm,
        ← LinearMap.comp_apply (f := LinearMap.mul' R (OB R))]
      simp [f]
    · apply WithConv.ext; ext a
      change LinearMap.mul' R (OB R)
          (TensorProduct.map f (f ∘ₗ HopfAlgebra.antipode R) (Coalgebra.comul (R := R) a)) =
        algebraMap R (OB R) (Coalgebra.counit (R := R) a)
      have hmul : LinearMap.mul' R (OB R) ∘ₗ TensorProduct.map f f = f ∘ₗ LinearMap.mul' R (OGL2 R) := by
        ext u v; exact (map_mul (gl2ToB R).hom u v).symm
      have hmap2 : TensorProduct.map f (f ∘ₗ HopfAlgebra.antipode R) =
          TensorProduct.map f f ∘ₗ (HopfAlgebra.antipode R).lTensor (OGL2 R) :=
        TensorProduct.ext' fun _ _ ↦ rfl
      rw [hmap2, LinearMap.comp_apply, ← LinearMap.comp_apply (f := LinearMap.mul' R (OB R)), hmul]
      simp [f]
      exact (gl2ToB R).hom.toAlgHom.commutes _
  exact (LinearMap.congr_fun (congrArg WithConv.ofConv hconv) x).symm

lemma dualTensorHom_lTensor {V : Type u} [AddCommGroup V] [Module R V]
    (h : OGL2 R →ₗ[R] OB R) (x : Module.Dual R V ⊗[R] OGL2 R) (v : V) :
    dualTensorHom R V (OB R) (h.lTensor (Module.Dual R V) x) v =
      h (dualTensorHom R V (OGL2 R) x v) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul φ a => simp [dualTensorHom_apply]

lemma resB_dualG_coact {V : GL2Mod R} [Module.Finite R V] [Module.Projective R V]
    (φ : (resB R).obj (dualG R V)) (v : V) :
    dualTensorHom R V (OB R)
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R V)) φ) v =
      HopfAlgebra.antipode R
        (TensorProduct.lid R (OB R) (((φ : Module.Dual R V).rTensor (OB R))
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v))) := by
  let φ' : Module.Dual R V := φ
  have hco : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R V)) φ =
      (gl2ToB R).hom.toLinearMap.lTensor (Module.Dual R V)
        (TauCeti.Comodule.dualCoact (R := R) (H := OGL2 R) (M := V) φ') := by
    rw [resB_coact_apply R (dualG R V) φ]
    have hdual : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := dualG R V) φ =
        TauCeti.Comodule.dualCoact (R := R) (H := OGL2 R) (M := V) φ' := by
      let _inst := TauCeti.Comodule.dual R (OGL2 R) V
      dsimp only [dualG]
      change (TauCeti.Comodule.coact (R := R) (C := OGL2 R)
          (M := TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R V))) φ' = _
      rw [TauCeti.ComoduleCat.of_coact, TauCeti.Comodule.dual_coact]
    rw [hdual, LinearMap.lTensor_def]; rfl
  rw [hco, dualTensorHom_lTensor, TauCeti.Comodule.dualTensorHom_dualCoact_apply,
    TauCeti.Comodule.matrixCoefficient_def]
  change (gl2ToB R).hom (HopfAlgebra.antipode R _) = _
  rw [gl2ToB_antipode]
  congr 1
  change _ = TensorProduct.lid R (OB R) ((φ'.rTensor (OB R))
    (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v))
  rw [resB_coact_apply R V v]
  generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v = cv
  induction cv using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul v' h =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      LinearMap.id_apply, LinearMap.id_apply, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      map_smul]; rfl

end KempfVanishingHelper

end RationalGL2
