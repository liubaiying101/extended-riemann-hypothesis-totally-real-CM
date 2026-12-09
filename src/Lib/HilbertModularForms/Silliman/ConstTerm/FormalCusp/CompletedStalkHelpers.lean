module

public import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Linear and Pullback Helpers for Completed-Stalk Equivalence

Provides `adicTensorEquivLeft`, `isPullback_of_vert_iso`, `order_coheight_of_isOpenImmersion`,
`pullbackSectionsEquivOfIso`, and `restrictOpenSectionsEquiv` for `CompletedStalkEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Order TauCeti TauCeti.AlgebraicGeometry
open scoped Classical TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp

/-- `T`-linear equivalence `T ⊗[R_z] M ≃ₗ[T] R_hat ⊗[R_z] M` induced by an `R_z`-algebra
ring isomorphism `e : R_hat ≃+* T`. -/
def adicTensorEquivLeft {R_z R_hat T M : Type*} [CommRing R_z] [CommRing R_hat]
    [CommRing T] [AddCommMonoid M] [Module R_z M] [Algebra R_z R_hat] [Algebra R_z T]
    (e : R_hat ≃+* T) (he : ∀ r : R_z, e (algebraMap R_z R_hat r) = algebraMap R_z T r) :
    letI : Module T (R_hat ⊗[R_z] M) := Module.compHom _ e.symm.toRingHom
    T ⊗[R_z] M ≃ₗ[T] R_hat ⊗[R_z] M := by
  letI : Module T (R_hat ⊗[R_z] M) := Module.compHom _ e.symm.toRingHom
  let f : T →ₗ[R_z] M →ₗ[R_z] R_hat ⊗[R_z] M :=
    { toFun := fun t ↦ TensorProduct.mk R_z R_hat M (e.symm t)
      map_add' := fun t₁ t₂ ↦ by ext m; simp [map_add]
      map_smul' := fun (r : R_z) (t : T) ↦ by
        ext m
        change (e.symm (r • t)) ⊗ₜ[R_z] m = r • ((e.symm t) ⊗ₜ[R_z] m)
        rw [Algebra.smul_def, map_mul, ← he r, e.symm_apply_apply,
          ← Algebra.smul_def, TensorProduct.smul_tmul'] }
  let g : R_hat →ₗ[R_z] M →ₗ[R_z] T ⊗[R_z] M :=
    { toFun := fun s ↦ TensorProduct.mk R_z T M (e s)
      map_add' := fun s₁ s₂ ↦ by ext m; simp [map_add]
      map_smul' := fun (r : R_z) (s : R_hat) ↦ by
        ext m
        change (e (r • s)) ⊗ₜ[R_z] m = r • ((e s) ⊗ₜ[R_z] m)
        rw [Algebra.smul_def, map_mul, he r, ← Algebra.smul_def, TensorProduct.smul_tmul'] }
  refine
    { toFun := TensorProduct.lift f
      invFun := TensorProduct.lift g
      left_inv := fun x ↦ by
        refine TensorProduct.inductionOn x (fun t m ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp [f, g]
        · simp only [map_add, hx, hy]
      right_inv := fun x ↦ by
        refine TensorProduct.inductionOn x (fun r m ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp [f, g]
        · simp only [map_add, hx, hy]
      map_add' := map_add _
      map_smul' := fun (t : T) x ↦ by
        refine TensorProduct.inductionOn x (fun t' m ↦ ?_) (fun x y hx hy ↦ ?_)
        · change TensorProduct.lift f ((t • t') ⊗ₜ[R_z] m) =
            (e.symm t) • TensorProduct.lift f (t' ⊗ₜ[R_z] m)
          simp only [TensorProduct.lift.tmul, f, LinearMap.coe_mk, AddHom.coe_mk,
            TensorProduct.mk_apply, smul_eq_mul, map_mul, TensorProduct.smul_tmul']
        · simp only [smul_add, map_add, hx, hy] }

lemma isPullback_of_vert_iso {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W)
    (k : Z ⟶ W) [IsIso g] [IsIso h] (w : f ≫ h = g ≫ k) :
    IsPullback f g h k :=
  (IsPullback.of_horiz_isIso (⟨w.symm⟩ : CommSq g f k h)).flip

lemma order_coheight_of_isOpenImmersion {U X : Scheme.{0}} (j : U ⟶ X)
    [IsOpenImmersion j] (u : U) : Order.coheight (j u) = Order.coheight u := by
  have h1 := ringKrullDim_stalk_eq_coheight u
  have h2 := ringKrullDim_stalk_eq_coheight (j u)
  have h3 : ringKrullDim (X.presheaf.stalk (j u)) = ringKrullDim (U.presheaf.stalk u) :=
    ringKrullDim_eq_of_ringEquiv (asIso (j.stalkMap u)).commRingCatIsoToRingEquiv
  exact WithBot.coe_injective (h2.symm.trans (h3.trans h1))

def pullbackSectionsEquivOfIso {X : Scheme.{0}} (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    letI : Module R Γ(M, U) := Scheme.Modules.sectionsBaseModule R M U
    letI : Module R Γ(N, U) := Scheme.Modules.sectionsBaseModule R N U
    Γ(M, U) ≃ₗ[R] Γ(N, U) :=
  letI : Module R Γ(M, U) := Scheme.Modules.sectionsBaseModule R M U
  letI : Module R Γ(N, U) := Scheme.Modules.sectionsBaseModule R N U
  { toFun := e.hom.app U
    invFun := e.inv.app U
    left_inv := fun m ↦ ConcreteCategory.congr_hom (congrArg (fun φ : M ⟶ M ↦ φ.app U) e.hom_inv_id) m
    right_inv := fun n ↦ ConcreteCategory.congr_hom (congrArg (fun φ : N ⟶ N ↦ φ.app U) e.inv_hom_id) n
    map_add' := map_add _
    map_smul' := fun _ m ↦ Scheme.Modules.Hom.app_smul e.hom _ m }

def restrictOpenSectionsEquiv {X U' : Scheme.{0}} (R : Type) [CommRing R]
    [X.Over (Spec (.of R))] [U'.Over (Spec (.of R))]
    (j : U' ⟶ X) [IsOpenImmersion j] (hj : j ≫ (X ↘ Spec (.of R)) = (U' ↘ Spec (.of R)))
    {M : X.Modules} {W_U : U'.Opens} {W_X : X.Opens} (himg : j ''ᵁ W_U = W_X) :
    letI : Module R Γ(M, W_X) := Scheme.Modules.sectionsBaseModule R M W_X
    letI : Module R Γ((Scheme.Modules.pullback j).obj M, W_U) :=
      Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback j).obj M) W_U
    Γ(M, W_X) ≃ₗ[R] Γ((Scheme.Modules.pullback j).obj M, W_U) := by
  letI : Module R Γ(M, W_X) := Scheme.Modules.sectionsBaseModule R M W_X
  letI : Module R Γ(M.restrict j, W_U) := Scheme.Modules.sectionsBaseModule R (M.restrict j) W_U
  letI : Module R Γ((Scheme.Modules.pullback j).obj M, W_U) :=
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback j).obj M) W_U
  let e_iso : Γ(M, W_X) ≅ Γ(M.restrict j, W_U) :=
    M.presheaf.mapIso (eqToIso himg).op ≪≫ (M.restrictAppIso j W_U).symm
  let e_img : Γ(M, W_X) ≃ₗ[R] Γ(M.restrict j, W_U) :=
    { toFun := e_iso.hom
      invFun := e_iso.inv
      left_inv := fun m ↦ e_iso.hom_inv_id_apply m
      right_inv := fun m ↦ e_iso.inv_hom_id_apply m
      map_add' := map_add _
      map_smul' := fun r m ↦ by
        dsimp only [e_iso, Iso.trans_hom, Functor.mapIso_hom, ConcreteCategory.comp_apply,
          Iso.symm_hom]
        change (M.restrictAppIso j W_U).inv (M.presheaf.map (eqToHom himg).op
            (((X.baseRingToStructurePresheaf R).app (op W_X)) r • m)) =
          ((U'.baseRingToStructurePresheaf R).app (op W_U)) r •
            (M.restrictAppIso j W_U).inv (M.presheaf.map (eqToHom himg).op m)
        rw [Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul R M (eqToHom himg) r m]
        have hsmul2 := ConcreteCategory.congr_hom
          (Scheme.Modules.smul_restrictAppIso_inv (f := j) M W_U
            (((X.baseRingToStructurePresheaf R).app (op (j ''ᵁ W_U))) r))
          (M.presheaf.map (eqToHom himg).op m)
        have happ : (j.appIso W_U).hom (((X.baseRingToStructurePresheaf R).app (op (j ''ᵁ W_U))) r) =
            ((U'.baseRingToStructurePresheaf R).app (op W_U)) r := by
          rw [Scheme.Hom.appIso_hom, Scheme.baseRingToStructurePresheaf_app_eq_appLE,
            Scheme.baseRingToStructurePresheaf_app_eq_appLE]
          have happ_hom : (X ↘ Spec (.of R)).appLE ⊤ (j ''ᵁ W_U) le_top ≫
                j.appLE (j ''ᵁ W_U) W_U (j.preimage_image_eq W_U).ge =
              (U' ↘ Spec (.of R)).appLE ⊤ W_U le_top := by
            rw [← hj]
            simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, Category.assoc]
            rw [← Category.assoc (X.presheaf.map _), j.naturality, Category.assoc,
              ← U'.presheaf.map_comp, ← op_comp]
            rfl
          exact ConcreteCategory.congr_hom happ_hom ((Scheme.ΓSpecIso (.of R)).inv r)
        exact hsmul2.trans (by rw [happ]; rfl) }
  exact e_img.trans (pullbackSectionsEquivOfIso R ((Scheme.Modules.restrictFunctorIsoPullback j).app M) W_U)

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
