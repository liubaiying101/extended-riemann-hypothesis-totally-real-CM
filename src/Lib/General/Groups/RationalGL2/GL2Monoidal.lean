module

public import Lib.General.Groups.RationalGL2.BorelSchemeBridge
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Coalgebra.Comodule.Abelian

/-!
# Monoidal structure on `GL2Mod R`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

lemma gl2Mod_hom_map_add {X Y : GL2Mod R} (f : X ⟶ Y) (x y : X) :
    f (x + y) = f x + f y :=
  map_add f.toLinearMap x y

lemma trivialGL2_coact (r : trivialGL2 R) :
    TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := trivialGL2 R) r = r ⊗ₜ[R] (1 : OGL2 R) :=
  letI : TauCeti.Comodule R (OGL2 R) R := TauCeti.Comodule.trivial
  TauCeti.Comodule.trivial_coact_apply (R := R) (C := OGL2 R) (M := R) r

noncomputable def trivialHomEquivFixed (M : GL2Mod R) :
    (trivialGL2 R ⟶ M) ≃+ TauCeti.Comodule.fixedSubcomodule R (OGL2 R) M where
  toFun f := ⟨f ((1 : R) : trivialGL2 R), by
    rw [TauCeti.Comodule.mem_fixedSubcomodule]
    let one : trivialGL2 R := (1 : R)
    exact (f.map_coact_apply one).symm.trans
      (by rw [trivialGL2_coact R one, TensorProduct.map_tmul, LinearMap.id_apply]; rfl)⟩
  invFun v := by
    letI : TauCeti.Comodule R (OGL2 R) R := TauCeti.Comodule.trivial
    exact TauCeti.ComoduleCat.ofHom R (OGL2 R)
      ({ toLinearMap := (LinearMap.ringLmapEquivSelf R R M).symm v.1
         map_coact := LinearMap.ext fun (r : R) ↦ by
           rw [LinearMap.comp_apply, LinearMap.comp_apply,
             TauCeti.Comodule.trivial_coact_apply, TensorProduct.map_tmul, LinearMap.id_apply]
           have hv := TauCeti.Comodule.mem_fixedSubcomodule.1 v.2
           change (r • v.1) ⊗ₜ[R] (1 : OGL2 R) =
             TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := M) (r • v.1)
           rw [map_smul, hv, TensorProduct.smul_tmul'] } :
        TauCeti.Comodule.Hom R (OGL2 R) R M)
  left_inv f := by
    ext x
    let r : R := x
    let one : trivialGL2 R := (1 : R)
    change r • f.toLinearMap one = f.toLinearMap x
    rw [← map_smul]
    congr 1
    exact (smul_eq_mul r (1 : R)).trans (mul_one r)
  right_inv v := by
    ext; exact one_smul R v.1
  map_add' _ _ := rfl

lemma trivialHomEquivFixed_symm_one (M : GL2Mod R)
    (v : TauCeti.Comodule.fixedSubcomodule R (OGL2 R) M) :
    (trivialHomEquivFixed R M).symm v ((1 : R) : trivialGL2 R) = v.1 :=
  one_smul R v.1

section TensorHelpers
attribute [local instance] TauCeti.Comodule.tensor

lemma comodule_tensor_coact_tmul {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    [TauCeti.Comodule R (OGL2 R) M] [TauCeti.Comodule R (OGL2 R) N] (m : M) (n : N) :
    TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := M ⊗[R] N) (m ⊗ₜ[R] n) =
      TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := M) m ⊗ₜ[R]
          TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := N) n) :=
  TauCeti.Comodule.tensorCoact_tmul m n

lemma tensor_hom_ext {A B C : GL2Mod R} {f g : tensorGL2 R A B ⟶ C}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ[R] b) = g (a ⊗ₜ[R] b)) : f = g := by
  ext x
  let f' : (A ⊗[R] B) →ₗ[R] C := f.toLinearMap
  let g' : (A ⊗[R] B) →ₗ[R] C := g.toLinearMap
  change f' x = g' x
  change A ⊗[R] B at x
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => exact h a b

lemma tensorGL2_coact_tmul (A B : GL2Mod R) (a : A) (b : B) :
    TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := tensorGL2 R A B) (a ⊗ₜ[R] b) =
      TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := A) a ⊗ₜ[R]
          TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := B) b) :=
  TauCeti.Comodule.tensorCoact_tmul a b

noncomputable def tensorMapGL2 {A A' B B' : GL2Mod R} (f : A ⟶ A') (g : B ⟶ B') :
    tensorGL2 R A B ⟶ tensorGL2 R A' B' :=
  TauCeti.ComoduleCat.ofHom R (OGL2 R) (TauCeti.Comodule.Hom.tensorMap f g)

lemma tensorMapGL2_tmul {A A' B B' : GL2Mod R} (f : A ⟶ A') (g : B ⟶ B') (a : A) (b : B) :
    tensorMapGL2 R f g (a ⊗ₜ[R] b) = f a ⊗ₜ[R] g b := rfl

noncomputable def tensorRightGL2 (M : GL2Mod R) : GL2Mod R ⥤ GL2Mod R where
  obj X := tensorGL2 R X M
  map f := tensorMapGL2 R f (𝟙 M)
  map_id _ := tensor_hom_ext R fun _ _ ↦ rfl
  map_comp _ _ := tensor_hom_ext R fun _ _ ↦ rfl

lemma tensorRightGL2_map_tmul (M : GL2Mod R) {X Y : GL2Mod R} (f : X ⟶ Y) (x : X) (m : M) :
    (tensorRightGL2 R M).map f (x ⊗ₜ[R] m) = f x ⊗ₜ[R] m := rfl

instance (M : GL2Mod R) : (tensorRightGL2 R M).Additive where
  map_add {_ _ f g} := tensor_hom_ext R fun a b ↦ by
    change (f a + g a) ⊗ₜ[R] b = f a ⊗ₜ[R] b + g a ⊗ₜ[R] b
    exact TensorProduct.add_tmul (f a) (g a) b

lemma tensorRightGL2_exact (M : GL2Mod R) [Module.Flat R M]
    (S : ShortComplex (GL2Mod R)) (hS : S.ShortExact) : (S.map (tensorRightGL2 R M)).ShortExact :=
  TauCeti.ComoduleCat.shortComplex_shortExact _
    (rTensor_exact M (S.comoduleCat_exact_iff_function_exact.1 hS.exact) hS.comoduleCat_surjective_g)
    (Module.Flat.rTensor_preserves_injective_linearMap _ hS.comoduleCat_injective_f)
    (LinearMap.rTensor_surjective M hS.comoduleCat_surjective_g)

instance (M : GL2Mod R) [Module.Flat R M] : Limits.PreservesFiniteLimits (tensorRightGL2 R M) :=
  (((tensorRightGL2 R M).exact_tfae.out 1 4 rfl rfl).mp (tensorRightGL2_exact R M)).1

instance (M : GL2Mod R) [Module.Flat R M] : Limits.PreservesFiniteColimits (tensorRightGL2 R M) :=
  (((tensorRightGL2 R M).exact_tfae.out 1 4 rfl rfl).mp (tensorRightGL2_exact R M)).2

noncomputable def tensorAssocIso (A B C : GL2Mod R) :
    tensorGL2 R (tensorGL2 R A B) C ≅ tensorGL2 R A (tensorGL2 R B C) := by
  dsimp only [tensorGL2]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) (TensorProduct.assoc R A B C)
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
      | tmul x c => induction x using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul a b =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
          rw [comodule_tensor_coact_tmul, comodule_tensor_coact_tmul,
            comodule_tensor_coact_tmul, comodule_tensor_coact_tmul]
          exact TauCeti.Comodule.tensorCombine_assoc (R := R) (C := OGL2 R) _ _ _)

lemma tensorAssocIso_hom_tmul (A B C : GL2Mod R) (a : A) (b : B) (c : C) :
    (tensorAssocIso R A B C).hom ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = a ⊗ₜ[R] (b ⊗ₜ[R] c) := rfl

lemma tensorAssocIso_inv_tmul (A B C : GL2Mod R) (a : A) (b : B) (c : C) :
    (tensorAssocIso R A B C).inv (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = (a ⊗ₜ[R] b) ⊗ₜ[R] c := rfl

noncomputable def tensorCommIso (A B : GL2Mod R) : tensorGL2 R A B ≅ tensorGL2 R B A := by
  dsimp only [tensorGL2]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) (TensorProduct.comm R A B)
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
      | tmul a b =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
        rw [comodule_tensor_coact_tmul, comodule_tensor_coact_tmul]
        exact TauCeti.Comodule.tensorCombine_comm (R := R) (C := OGL2 R) _ _)

lemma tensorCommIso_hom_tmul (A B : GL2Mod R) (a : A) (b : B) :
    (tensorCommIso R A B).hom (a ⊗ₜ[R] b) = b ⊗ₜ[R] a := rfl

noncomputable def tensorRidIso (A : GL2Mod R) : tensorGL2 R A (trivialGL2 R) ≅ A := by
  dsimp only [tensorGL2, trivialGL2]
  letI : TauCeti.Comodule R (OGL2 R) R := TauCeti.Comodule.trivial
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) (TensorProduct.rid R A)
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
      | tmul a r =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
        rw [comodule_tensor_coact_tmul, TauCeti.Comodule.trivial_coact_apply,
          TauCeti.Comodule.tensorCombine_rid, map_smul])

lemma tensorRidIso_hom_tmul (A : GL2Mod R) (a : A) (r : R) :
    (tensorRidIso R A).hom (a ⊗ₜ[R] (r : trivialGL2 R)) = r • a := rfl

lemma tensorRidIso_inv_apply (A : GL2Mod R) (a : A) :
    (tensorRidIso R A).inv a = a ⊗ₜ[R] ((1 : R) : trivialGL2 R) := rfl

noncomputable def tensorLidIso (A : GL2Mod R) : tensorGL2 R (trivialGL2 R) A ≅ A :=
  (tensorCommIso R (trivialGL2 R) A).trans (tensorRidIso R A)

lemma tensorLidIso_hom_tmul (A : GL2Mod R) (r : R) (a : A) :
    (tensorLidIso R A).hom ((r : trivialGL2 R) ⊗ₜ[R] a) = r • a := rfl

noncomputable def tensorMapIso {A A' B B' : GL2Mod R} (e₁ : A ≅ A') (e₂ : B ≅ B') :
    tensorGL2 R A B ≅ tensorGL2 R A' B' where
  hom := tensorMapGL2 R e₁.hom e₂.hom
  inv := tensorMapGL2 R e₁.inv e₂.inv
  hom_inv_id := tensor_hom_ext R fun a b ↦ by
    change e₁.inv (e₁.hom a) ⊗ₜ[R] e₂.inv (e₂.hom b) = a ⊗ₜ[R] b
    have h1 : e₁.inv (e₁.hom a) = a :=
      congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₁.hom_inv_id) a
    have h2 : e₂.inv (e₂.hom b) = b :=
      congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₂.hom_inv_id) b
    rw [h1, h2]
  inv_hom_id := tensor_hom_ext R fun a b ↦ by
    change e₁.hom (e₁.inv a) ⊗ₜ[R] e₂.hom (e₂.inv b) = a ⊗ₜ[R] b
    have h1 : e₁.hom (e₁.inv a) = a :=
      congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₁.inv_hom_id) a
    have h2 : e₂.hom (e₂.inv b) = b :=
      congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₂.inv_hom_id) b
    rw [h1, h2]

noncomputable def isoOfBijectiveHom {A B : GL2Mod R} (φ : A ⟶ B)
    (hbij : Function.Bijective φ) : A ≅ B :=
  haveI : IsIso ((forget (GL2Mod R)).map φ) := (isIso_iff_bijective _).mpr hbij
  haveI : IsIso φ := isIso_of_reflects_iso φ (forget (GL2Mod R))
  asIso φ

end TensorHelpers

end RationalGL2
