module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetTensorAlg
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma

/-!
# Stalk and Section Helpers for Tensor Powers of Line Bundles

Bridges `TauCeti.tensorPow L r` with `modTensorPow` on sections and stalks, stated uniformly on
`SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)` so all monoidal sheafification
and stalk lemmas rewrite cleanly at implicit transparency.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Abbrev for `SheafOfModules (ringCatSheaf S.sheaf)` (definitionally `S.Modules`). -/
abbrev SMod (S : Scheme.{0}) :=
  SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)

/-- Stalk of `𝟙_ (SMod S)` at `x : S` is canonically `𝒪_{S,x}`-linearly equivalent to `𝒪_{S,x}`. -/
def unitStalkEquiv (S : Scheme.{0}) (x : S) :
    ↑(TopCat.Presheaf.stalk (𝟙_ (SMod S)).val.presheaf x) ≃ₗ[↑(TopCat.Presheaf.stalk S.sheaf.obj x)]
      ↑(TopCat.Presheaf.stalk S.sheaf.obj x) := by
  let Rx := ↑(TopCat.Presheaf.stalk S.sheaf.obj x)
  let Ux := ↑(TopCat.Presheaf.stalk (𝟙_ (SMod S)).val.presheaf x)
  let g₁ : Ux :=
    TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf ⊤ x trivial (1 : S.sheaf.obj.obj (op ⊤))
  let φ : Rx →ₗ[Rx] Ux := LinearMap.toSpanSingleton Rx Ux g₁
  have hφ_germ : ∀ (U : S.Opens) (hxU : x ∈ U) (a : S.sheaf.obj.obj (op U)),
      φ (TopCat.Presheaf.germ S.sheaf.obj U x hxU a) =
        TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf U x hxU a := by
    intro U hxU a
    change TopCat.Presheaf.germ S.sheaf.obj U x hxU a • g₁ =
      TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf U x hxU a
    have h1 : g₁ = TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf U x hxU
        (1 : S.sheaf.obj.obj (op U)) := by
      have hres := (TopCat.Presheaf.germ_res_apply (𝟙_ (SMod S)).val.presheaf U.leTop x hxU
        (1 : S.sheaf.obj.obj (op ⊤))).symm
      have hmap : (𝟙_ (SMod S)).val.presheaf.map U.leTop.op (1 : S.sheaf.obj.obj (op ⊤)) =
          (1 : S.sheaf.obj.obj (op U)) := map_one (S.sheaf.obj.map U.leTop.op).hom
      rw [hmap] at hres; exact hres
    rw [h1]
    erw [← (𝟙_ S.Modules).germ_smul x U hxU a (1 : S.sheaf.obj.obj (op U))]
    congr 1; exact mul_one a
  have hbij : Function.Bijective φ := by
    constructor
    · intro r₁ r₂ hr
      obtain ⟨U₁, hx₁, a₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.sheaf.obj r₁
      obtain ⟨U₂, hx₂, a₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.sheaf.obj r₂
      rw [hφ_germ, hφ_germ] at hr
      obtain ⟨W, hxW, hW₁, hW₂, hW⟩ := TopCat.Presheaf.germ_eq _ _ _ _ _ _ hr
      have h1 : TopCat.Presheaf.germ S.sheaf.obj U₁ x hx₁ a₁ =
          TopCat.Presheaf.germ S.sheaf.obj W x hxW (S.sheaf.obj.map hW₁.op a₁) :=
        (TopCat.Presheaf.germ_res_apply S.sheaf.obj hW₁ x hxW a₁).symm
      have h2 : TopCat.Presheaf.germ S.sheaf.obj U₂ x hx₂ a₂ =
          TopCat.Presheaf.germ S.sheaf.obj W x hxW (S.sheaf.obj.map hW₂.op a₂) :=
        (TopCat.Presheaf.germ_res_apply S.sheaf.obj hW₂ x hxW a₂).symm
      rw [h1, h2]; exact congrArg (TopCat.Presheaf.germ S.sheaf.obj W x hxW) hW
    · intro z
      obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq (𝟙_ (SMod S)).val.presheaf z
      exact ⟨TopCat.Presheaf.germ S.sheaf.obj U x hxU a, hφ_germ U hxU a⟩
  exact (LinearEquiv.ofBijective φ hbij).symm

lemma unitStalkEquiv_germ (S : Scheme.{0}) (x : S) (U : S.Opens) (hxU : x ∈ U)
    (a : S.sheaf.obj.obj (op U)) :
    unitStalkEquiv S x (TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf U x hxU a) =
      TopCat.Presheaf.germ S.sheaf.obj U x hxU a := by
  apply (unitStalkEquiv S x).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf U x hxU a =
    TopCat.Presheaf.germ S.sheaf.obj U x hxU a •
      TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf ⊤ x trivial (1 : S.sheaf.obj.obj (op ⊤))
  have h1 : TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf ⊤ x trivial
        (1 : S.sheaf.obj.obj (op ⊤)) =
      TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf U x hxU (1 : S.sheaf.obj.obj (op U)) := by
    have hres := (TopCat.Presheaf.germ_res_apply (𝟙_ (SMod S)).val.presheaf U.leTop x hxU
      (1 : S.sheaf.obj.obj (op ⊤))).symm
    have hmap : (𝟙_ (SMod S)).val.presheaf.map U.leTop.op (1 : S.sheaf.obj.obj (op ⊤)) =
        (1 : S.sheaf.obj.obj (op U)) := map_one (S.sheaf.obj.map U.leTop.op).hom
    rw [hmap] at hres; exact hres
  rw [h1]
  erw [← (𝟙_ S.Modules).germ_smul x U hxU a (1 : S.sheaf.obj.obj (op U))]
  congr 1; exact (mul_one a).symm

/-- Presheaf-level `r`-fold tensor power `L.val^{⊗ r}` matches `TauCeti.tensorPow L r` after
sheafification. -/
def sheafifyTensorPowIso {S : Scheme.{0}} (L : SMod S) :
    ∀ r : ℕ, (PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S.sheaf).obj)).obj
        (TauCeti.tensorPow L.val r) ≅ TauCeti.tensorPow L r
  | 0 => TauCeti.SheafOfModules.sheafificationUnitIso S.sheaf
  | n + 1 =>
    let F := PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S.sheaf).obj)
    (Functor.Monoidal.μIso F L.val (TauCeti.tensorPow L.val n)).symm ≪≫
      ((TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf S.sheaf) L) ⊗ᵢ
        sheafifyTensorPowIso L n)

/-- On an open `U : S.Opens`, `(TauCeti.tensorPow L.val r).obj (op U)` is linearly equivalent to
`modTensorPow (S.sheaf.obj.obj (op U)) (L.val.obj (op U)) r`. -/
def tensorPowValObjEquiv {S : Scheme.{0}} (L : SMod S) (U : S.Opens) :
    ∀ r : ℕ, ↑((TauCeti.tensorPow L.val r).obj (op U)) ≃ₗ[S.sheaf.obj.obj (op U)]
      modTensorPow (S.sheaf.obj.obj (op U)) (L.val.obj (op U)) r
  | 0 => LinearEquiv.refl (S.sheaf.obj.obj (op U)) (S.sheaf.obj.obj (op U))
  | n + 1 =>
    (LinearEquiv.refl (S.sheaf.obj.obj (op U))
        (L.val.obj (op U) ⊗[S.sheaf.obj.obj (op U)] ↑((TauCeti.tensorPow L.val n).obj (op U)))).trans
      (TensorProduct.congr (LinearEquiv.refl _ _) (tensorPowValObjEquiv L U n))

/-- Stalk of `TauCeti.tensorPow L r` at `x : S` is linearly equivalent to
`modTensorPow (𝒪_{S,x}) (L_x) r`. -/
def tensorPowStalkEquiv {S : Scheme.{0}} (L : SMod S) (x : S) :
    ∀ r : ℕ, ↑(TopCat.Presheaf.stalk (TauCeti.tensorPow L r).val.presheaf x) ≃ₗ[
        ↑(TopCat.Presheaf.stalk S.sheaf.obj x)]
      modTensorPow ↑(TopCat.Presheaf.stalk S.sheaf.obj x) ↑(TopCat.Presheaf.stalk L.val.presheaf x) r
  | 0 => unitStalkEquiv S x
  | n + 1 =>
    (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf L (TauCeti.tensorPow L n) x).trans
      (TensorProduct.congr (LinearEquiv.refl _ _) (tensorPowStalkEquiv L x n))

/-- Pure tensor section `M(U) → N(U) → (M ⊗ N)(U)` induced by `forget_μ`. -/
def sheafTensorMk {S : Scheme.{0}} (M N : SMod S) (U : S.Opens)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) : (M ⊗ N).val.obj (op U) :=
  (Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf S.sheaf))
    M N).app (op U) (m ⊗ₜ[S.sheaf.obj.obj (op U)] n)

lemma sheafTensorMk_add_left {S : Scheme.{0}} (M N : SMod S) (U : S.Opens)
    (m₁ m₂ : M.val.obj (op U)) (n : N.val.obj (op U)) :
    sheafTensorMk M N U (m₁ + m₂) n = sheafTensorMk M N U m₁ n + sheafTensorMk M N U m₂ n := by
  dsimp only [sheafTensorMk]
  change ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf S.sheaf))
    M N).app (op U)) ((m₁ + m₂) ⊗ₜ[S.sheaf.obj.obj (op U)] n) = _
  erw [TensorProduct.add_tmul]
  exact map_add _ _ _

lemma sheafTensorMk_add_right {S : Scheme.{0}} (M N : SMod S) (U : S.Opens)
    (m : M.val.obj (op U)) (n₁ n₂ : N.val.obj (op U)) :
    sheafTensorMk M N U m (n₁ + n₂) = sheafTensorMk M N U m n₁ + sheafTensorMk M N U m n₂ := by
  dsimp only [sheafTensorMk]
  erw [TensorProduct.tmul_add]
  exact map_add _ _ _

lemma sheafTensorMk_smul_left {S : Scheme.{0}} (M N : SMod S) (U : S.Opens)
    (c : S.sheaf.obj.obj (op U)) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    sheafTensorMk M N U (c • m) n = c • sheafTensorMk M N U m n := by
  let f := ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf S.sheaf))
    M N).app (op U)).hom
  have h : (c • m) ⊗ₜ[S.sheaf.obj.obj (op U)] n = c • (m ⊗ₜ[S.sheaf.obj.obj (op U)] n) :=
    TensorProduct.smul_tmul' c m n
  exact (congrArg f h).trans (f.map_smul c (m ⊗ₜ[S.sheaf.obj.obj (op U)] n))

lemma sheafTensorMk_smul_right {S : Scheme.{0}} (M N : SMod S) (U : S.Opens)
    (c : S.sheaf.obj.obj (op U)) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    sheafTensorMk M N U m (c • n) = c • sheafTensorMk M N U m n := by
  let f := ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf S.sheaf))
    M N).app (op U)).hom
  have h : m ⊗ₜ[S.sheaf.obj.obj (op U)] (c • n) = c • (m ⊗ₜ[S.sheaf.obj.obj (op U)] n) :=
    TensorProduct.tmul_smul c m n
  exact (congrArg f h).trans (f.map_smul c (m ⊗ₜ[S.sheaf.obj.obj (op U)] n))

/-- Pure `r`-fold tensor section in `TauCeti.tensorPow L r`. -/
def sheafTensorPowMk {S : Scheme.{0}} (L : SMod S) (U : S.Opens) :
    ∀ {r : ℕ}, (Fin r → L.val.obj (op U)) → (TauCeti.tensorPow L r).val.obj (op U)
  | 0, _ => (1 : S.sheaf.obj.obj (op U))
  | _ + 1, l => sheafTensorMk L (TauCeti.tensorPow L _) U (l 0)
      (sheafTensorPowMk L U (fun i ↦ l i.succ))

/-- Monoidal adjunction identity for sheafification:
`unit (P ⊗ Q) ≫ G(μ_F⁻¹) = (unit P ⊗ unit Q) ≫ μ_G`. -/
lemma sheafification_unit_comp_μ_inv {S : Scheme.{0}}
    (P Q : PresheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf S.sheaf).obj) :
    let R := TauCeti.SheafOfModules.ringCatSheaf S.sheaf
    let F := PresheafOfModules.sheafification (𝟙 R.obj)
    let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf
    let G := SheafOfModules.forget R
    adj.unit.app (P ⊗ Q) ≫ G.map (Functor.Monoidal.μIso F P Q).inv =
      (adj.unit.app P ⊗ₘ adj.unit.app Q) ≫ Functor.LaxMonoidal.μ G (F.obj P) (F.obj Q) := by
  let R := TauCeti.SheafOfModules.ringCatSheaf S.sheaf
  let F := PresheafOfModules.sheafification (𝟙 R.obj)
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf
  let G := SheafOfModules.forget R
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
  simp only [Functor.map_comp, Category.assoc]
  have hcounit := adj.counit.naturality (Functor.Monoidal.μIso F P Q).inv
  dsimp only [Functor.comp_map, Functor.id_map] at hcounit
  rw [hcounit, ← Category.assoc]
  have htri : F.map (adj.unit.app (P ⊗ Q)) ≫ adj.counit.app (F.obj (P ⊗ Q)) = 𝟙 _ :=
    adj.left_triangle_components (P ⊗ Q)
  rw [htri, Category.id_comp]
  have hμ : F.map (Functor.LaxMonoidal.μ G (F.obj P) (F.obj Q)) ≫
      adj.counit.app (F.obj P ⊗ F.obj Q) =
      (Functor.Monoidal.μIso F (G.obj (F.obj P)) (G.obj (F.obj Q))).inv ≫
        (adj.counit.app (F.obj P) ⊗ₘ adj.counit.app (F.obj Q)) := by
    change (adj.homEquiv _ _).symm (Functor.LaxMonoidal.μ G (F.obj P) (F.obj Q)) = _
    rw [TauCeti.SheafOfModules.forgetLaxMonoidal, Adjunction.rightAdjointLaxMonoidal_μ]
    exact (adj.homEquiv _ _).symm_apply_apply _
  rw [hμ]
  have hnat : F.map (adj.unit.app P ⊗ₘ adj.unit.app Q) ≫
      (Functor.Monoidal.μIso F (G.obj (F.obj P)) (G.obj (F.obj Q))).inv =
      (Functor.Monoidal.μIso F P Q).inv ≫
        (F.map (adj.unit.app P) ⊗ₘ F.map (adj.unit.app Q)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Functor.LaxMonoidal.μ_natural F (adj.unit.app P) (adj.unit.app Q)).symm
  rw [← Category.assoc, hnat, Category.assoc, tensorHom_comp_tensorHom,
    adj.left_triangle_components, adj.left_triangle_components, id_tensorHom_id, Category.comp_id]

lemma sheafifyTensorPowIso_hom_unit_mk {S : Scheme.{0}} (L : SMod S)
    (U : S.Opens) : ∀ (r : ℕ) (l : Fin r → L.val.obj (op U)),
    ((TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf).unit.app
        (TauCeti.tensorPow L.val r) ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)).map
        (sheafifyTensorPowIso L r).hom).app (op U)
      ((tensorPowValObjEquiv L U r).symm (modTensorPowMk l)) =
    sheafTensorPowMk L U l
  | 0, _ => by
    let R := TauCeti.SheafOfModules.ringCatSheaf S.sheaf
    let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf
    let G := SheafOfModules.forget R
    have htri : adj.unit.app (G.obj (𝟙_ (SMod S))) ≫
        G.map (TauCeti.SheafOfModules.sheafificationUnitIso S.sheaf).hom = 𝟙 _ := by
      have hc : (TauCeti.SheafOfModules.sheafificationUnitIso S.sheaf).hom =
          adj.counit.app (𝟙_ (SMod S)) :=
        (TauCeti.SheafOfModules.sheafificationUnitIso_hom S.sheaf).trans
          ((TauCeti.SheafOfModules.sheafificationIso_hom R (𝟙_ (SMod S))).symm.trans
            (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app S.sheaf (𝟙_ (SMod S))).symm)
      rw [hc]
      exact adj.right_triangle_components (𝟙_ (SMod S))
    have h1 := congrArg (fun (φ : G.obj (𝟙_ (SMod S)) ⟶ G.obj (𝟙_ (SMod S))) ↦
      φ.app (op U) (1 : S.sheaf.obj.obj (op U))) htri
    exact h1
  | n + 1, l => by
    let R := TauCeti.SheafOfModules.ringCatSheaf S.sheaf
    let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf
    let G := SheafOfModules.forget R
    have hnat : adj.unit.app (L.val ⊗ TauCeti.tensorPow L.val n) ≫
        G.map (sheafifyTensorPowIso L (n + 1)).hom =
        ((adj.unit.app L.val ≫ G.map (TauCeti.SheafOfModules.sheafificationIso R L).hom) ⊗ₘ
          (adj.unit.app (TauCeti.tensorPow L.val n) ≫ G.map (sheafifyTensorPowIso L n).hom)) ≫
          Functor.LaxMonoidal.μ G L (TauCeti.tensorPow L n) := by
      simp only [sheafifyTensorPowIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
        Functor.map_comp, ← Category.assoc]
      dsimp only [adj, G, R]
      rw [sheafification_unit_comp_μ_inv L.val (TauCeti.tensorPow L.val n), Category.assoc,
        ← Functor.LaxMonoidal.μ_natural (SheafOfModules.forget R), ← Category.assoc,
        tensorHom_comp_tensorHom]
    have hL_id : adj.unit.app L.val ≫
        G.map (TauCeti.SheafOfModules.sheafificationIso R L).hom = 𝟙 L.val := by
      have hc : (TauCeti.SheafOfModules.sheafificationIso R L).hom = adj.counit.app L :=
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app S.sheaf L).symm
      rw [hc]; exact adj.right_triangle_components L
    rw [hnat, hL_id]
    change sheafTensorMk L (TauCeti.tensorPow L n) U (l 0) _ =
      sheafTensorMk L (TauCeti.tensorPow L n) U (l 0) (sheafTensorPowMk L U (fun i ↦ l i.succ))
    congr 1
    exact sheafifyTensorPowIso_hom_unit_mk L U n (fun i ↦ l i.succ)

lemma tensorPowStalkEquiv_germ_mk {S : Scheme.{0}} (L : SMod S) (x : S)
    (U : S.Opens) (hxU : x ∈ U) : ∀ (r : ℕ) (l : Fin r → L.val.obj (op U)),
    tensorPowStalkEquiv L x r (TopCat.Presheaf.germ (TauCeti.tensorPow L r).val.presheaf U x hxU
      (sheafTensorPowMk L U l)) =
    modTensorPowMk (A := ↑(TopCat.Presheaf.stalk S.sheaf.obj x))
      (fun i ↦ TopCat.Presheaf.germ L.val.presheaf U x hxU (l i))
  | 0, _ => by
    change unitStalkEquiv S x (TopCat.Presheaf.germ (𝟙_ (SMod S)).val.presheaf U x hxU
      (1 : S.sheaf.obj.obj (op U))) = 1
    rw [unitStalkEquiv_germ]; exact map_one _
  | n + 1, l => by
    have hg := TauCeti.SheafOfModules.tensorStalkEquivMonoidal_germ S.sheaf L
      (TauCeti.tensorPow L n) x U hxU (l 0) (sheafTensorPowMk L U (fun i ↦ l i.succ))
    change (TensorProduct.congr (LinearEquiv.refl _ _) (tensorPowStalkEquiv L x n))
      ((TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf L (TauCeti.tensorPow L n) x)
        (TopCat.Presheaf.germ (L ⊗ TauCeti.tensorPow L n).val.presheaf U x hxU
          (sheafTensorMk L (TauCeti.tensorPow L n) U (l 0)
            (sheafTensorPowMk L U (fun i ↦ l i.succ))))) = _
    have hg' : (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf L (TauCeti.tensorPow L n) x)
        (TopCat.Presheaf.germ (L ⊗ TauCeti.tensorPow L n).val.presheaf U x hxU
          (sheafTensorMk L (TauCeti.tensorPow L n) U (l 0)
            (sheafTensorPowMk L U (fun i ↦ l i.succ)))) =
        TopCat.Presheaf.germ L.val.presheaf U x hxU (l 0) ⊗ₜ[↑(TopCat.Presheaf.stalk S.sheaf.obj x)]
          TopCat.Presheaf.germ (TauCeti.tensorPow L n).val.presheaf U x hxU
            (sheafTensorPowMk L U (fun i ↦ l i.succ)) := hg
    rw [hg']
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    congr 1
    exact tensorPowStalkEquiv_germ_mk L x U hxU n (fun i ↦ l i.succ)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
