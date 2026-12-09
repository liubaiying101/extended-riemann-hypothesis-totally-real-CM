module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1ExternalCup
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1TotalIso
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1BicomplexExact
import Mathlib.Tactic.Lemma

/-!
# Quasi-Isomorphism for `externalCupMap`

For compact separated schemes `X, Y` over `Spec (.of K)` (`K` a field) with finite affine covers
`U, V`, this file:
1. Proves compatibility of `(tensorIsoTot ...).hom ≫ cupZMap ... ≫ (cechProdCovIso ...).hom`
   with `(modGrp K).map (externalCupMap K U V)`.
2. Deduces `QuasiIso (cupZMap ... (prodAlgGrp K X Y))` via `quasiIso_cupZMap` and affine vanishing.
3. Deduces `QuasiIso (externalCupMap K U V)` in `CochainComplex (ModuleCat.{u} K) ℕ`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

section QuasiIso

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens)

private lemma prodCover_map_le {n : ℕ} (p q : ℕ) (hpq : p + q = n) (c : Fin (n + 1) → ι × κ) :
    (∏ᶜ fun m : Fin (n + 1) ↦ prodCover K U V (c m)) ≤ prodInterOpen K U V
      (fun i ↦ (c (Fin.castLE (Nat.succ_le_succ (Nat.le.intro hpq)) i)).1)
      (fun j ↦ (c (Fin.cast (Nat.add_assoc p q 1 ▸ congrArg (· + 1) hpq) (Fin.natAdd p j))).2) := by
  rw [prodInterOpen_eq]
  exact leOfHom (Limits.prod.lift
    (Pi.lift fun i ↦ Pi.π (fun m ↦ prodCover K U V (c m))
      (Fin.castLE (Nat.succ_le_succ (Nat.le.intro hpq)) i) ≫ homOfLE inf_le_left)
    (Pi.lift fun j ↦ Pi.π (fun m ↦ prodCover K U V (c m))
      (Fin.cast (Nat.add_assoc p q 1 ▸ congrArg (· + 1) hpq) (Fin.natAdd p j)) ≫
      homOfLE inf_le_right))

private def cechCompToGrpHom (n : ℕ) :
    (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (cechAlgebraComplex (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y)))).X n ⟶
      ((cechComplexFunctor (prodCover K U V)).obj (prodAlgGrp K X Y)).X n :=
  Pi.lift (fun a ↦ (modGrp K).map (ModuleCat.ofHom (cechComponent (U := prodCover K U V)
      (F := structureAlgPresheaf K (prodScheme K X Y)) a))) ≫
    (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).inv

private def cechCompToGrpInvHom (n : ℕ) :
    ((cechComplexFunctor (prodCover K U V)).obj (prodAlgGrp K X Y)).X n ⟶
      (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (cechAlgebraComplex (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y)))).X n :=
  AddCommGrpCat.ofHom
    { toFun := fun y ↦ cechOfComponents (U := prodCover K U V)
        (F := structureAlgPresheaf K (prodScheme K X Y)) fun a ↦
          ((cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ a) y
      map_zero' := cechCochain_ext fun a ↦ by
        rw [cechComponent_cechOfComponents, map_zero]
        exact ((cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ a).hom.map_zero
      map_add' := fun y₁ y₂ ↦ cechCochain_ext fun a ↦ by
        rw [map_add, cechComponent_cechOfComponents, cechComponent_cechOfComponents,
          cechComponent_cechOfComponents]
        exact ((cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ a).hom.map_add y₁ y₂ }

private lemma cechCompToGrpHom_π (n : ℕ) (a : Fin (n + 1) → ι × κ) :
    cechCompToGrpHom K U V n ≫
        (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ a =
      (modGrp K).map (ModuleCat.ofHom (cechComponent (U := prodCover K U V)
        (F := structureAlgPresheaf K (prodScheme K X Y)) a)) := by
  dsimp only [cechCompToGrpHom]; rw [Category.assoc, Iso.inv_hom_id_assoc]; exact Pi.lift_comp_π _ a

private def cechCompToGrpX (n : ℕ) :
    (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (cechAlgebraComplex (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y)))).X n ≅
      ((cechComplexFunctor (prodCover K U V)).obj (prodAlgGrp K X Y)).X n where
  hom := cechCompToGrpHom K U V n
  inv := cechCompToGrpInvHom K U V n
  hom_inv_id := by
    ext x; refine cechCochain_ext fun a ↦ ?_
    change cechComponent (U := prodCover K U V) (F := structureAlgPresheaf K (prodScheme K X Y)) a
        (cechOfComponents fun a' ↦
          ((cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ a')
            (cechCompToGrpHom K U V n x)) = cechComponent a x
    rw [cechComponent_cechOfComponents]
    exact congrArg (fun φ ↦ φ.hom x) (cechCompToGrpHom_π K U V n a)
  inv_hom_id := by
    rw [← cancel_mono (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom]
    refine Pi.hom_ext _ _ fun a ↦ ?_; ext y
    rw [Category.assoc, Category.assoc, Category.id_comp, cechCompToGrpHom_π]
    change cechComponent a (cechOfComponents fun a' ↦
      ((cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ a') y) = _
    rw [cechComponent_cechOfComponents]

private lemma cechCompToGrpHom_comp_d (n : ℕ) :
    cechCompToGrpHom K U V n ≫
        ((cechComplexFunctor (prodCover K U V)).obj (prodAlgGrp K X Y)).d n (n + 1) =
      (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (cechAlgebraComplex (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y)))).d n (n + 1) ≫
        cechCompToGrpHom K U V (n + 1) := by
  rw [← cancel_mono (cechXIso (prodCover K U V) (prodAlgGrp K X Y) (n + 1)).hom]
  refine Pi.hom_ext _ _ fun k ↦ ?_
  let g (m : Fin (n + 2)) :
      (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (cechAlgebraComplex (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y)))).X n ⟶
      (prodAlgGrp K X Y).obj (op (∏ᶜ fun j ↦ prodCover K U V (k j))) :=
    (modGrp K).map (ModuleCat.ofHom (cechComponent (U := prodCover K U V)
      (F := structureAlgPresheaf K (prodScheme K X Y)) (k ∘ m.succAbove))) ≫
      (prodAlgGrp K X Y).map (Pi.lift fun j ↦ Pi.π _ (m.succAbove j)).op
  have hL : cechCompToGrpHom K U V n ≫
      ((cechComplexFunctor (prodCover K U V)).obj (prodAlgGrp K X Y)).d n (n + 1) ≫
      (cechXIso (prodCover K U V) (prodAlgGrp K X Y) (n + 1)).hom ≫ Pi.π _ k =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • g m := by
    rw [cechXIso_hom_π]
    refine (congrArg (cechCompToGrpHom K U V n ≫ ·)
      (cechComplexFunctor_obj_d_comp_π (prodCover K U V) (prodAlgGrp K X Y) n k)).trans ?_
    erw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    erw [Preadditive.comp_zsmul]
    congr 1
    erw [← Category.assoc, (congrArg (cechCompToGrpHom K U V n ≫ ·)
      (cechXIso_hom_π (prodCover K U V) (prodAlgGrp K X Y) n (k ∘ m.succAbove))).symm.trans
      (cechCompToGrpHom_π K U V n (k ∘ m.succAbove))]
    rfl
  have hR : (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (cechAlgebraComplex (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y)))).d n (n + 1) ≫
      cechCompToGrpHom K U V (n + 1) ≫
      (cechXIso (prodCover K U V) (prodAlgGrp K X Y) (n + 1)).hom ≫ Pi.π _ k =
      ((modGrp K).map ((cechAlgebraComplex (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y))).d n (n + 1))) ≫
        (modGrp K).map (ModuleCat.ofHom (cechComponent (U := prodCover K U V)
          (F := structureAlgPresheaf K (prodScheme K X Y)) k)) := by
    rw [cechCompToGrpHom_π]; rfl
  simp only [Category.assoc] at hL hR ⊢
  rw [hL, hR]; ext x
  have hsum (s : Finset (Fin (n + 2))) :
      (∑ m ∈ s, (-1 : ℤ) ^ (m : ℕ) • g m) x = ∑ m ∈ s, ((-1 : ℤ) ^ (m : ℕ) • g m) x := by
    classical induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha, AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ih]
  rw [hsum]
  trans cechComponent k (((cechAlgebraComplex (prodCover K U V)
      (structureAlgPresheaf K (prodScheme K X Y))).d n (n + 1)).hom x)
  · rw [cechComponent_d]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (AddCommGrpCat.Hom.hom ((-1 : ℤ) ^ (m : ℕ) • g m)) x = _
    rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
    exact congrArg ((-1 : ℤ) ^ (m : ℕ) • ·) (cechFace_apply k m.succAbove x).symm
  · rfl

private lemma cechComponent_cechPullbackChain {Z₁ Z₂ : Scheme.{u}}
    [Z₁.Over (Spec (.of K))] [Z₂.Over (Spec (.of K))] (f : Z₁ ⟶ Z₂) [f.IsOver (Spec (.of K))]
    {α : Type u} (W : α → Z₂.Opens) {m : ℕ} (k : Fin (m + 1) → α)
    (w : (cechAlgebraComplex W (structureAlgPresheaf K Z₂)).X m) :
    cechComponent k (((cechPullbackChain K f W).f m).hom w) =
      ((structureAlgPresheaf K Z₁).map (inv (piComparison (Opens.map f.base)
        fun j ↦ W (k j))).op).hom
        ((f.app (∏ᶜ fun j ↦ W (k j))).hom (cechComponent k w)) := by
  let e := cechComplexCompIso (Opens.map f.base) W
    (structureAlgPresheaf K Z₁ ⋙ forget₂ (AlgCat.{u} K) (ModuleCat.{u} K)) (fun _ _ ↦ inferInstance)
  let y : (cechAlgebraComplex W ((Opens.map f.base).op ⋙ structureAlgPresheaf K Z₁)).X m :=
    (((cechComplexFunctor W).map (structureAlgComapMod K f)).f m).hom w
  have he : ((cechPullbackChain K f W).f m).hom w = (e.inv.f m).hom y := by
    simp only [cechPullbackChain, TopCat.Hom.cechComplexPullback_def,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]; rfl
  have hcomp : ((structureAlgPresheaf K Z₁).map
      (piComparison (Opens.map f.base) fun j ↦ W (k j)).op).hom
      (cechComponent k ((e.inv.f m).hom y)) = cechComponent k y :=
    (cechComponent_cechComplexCompIso_hom (Opens.map f.base) (U := W)
      (Q := structureAlgPresheaf K Z₁) (fun _ _ ↦ inferInstance) k ((e.inv.f m).hom y)).symm.trans
      (congrArg (cechComponent k) ((HomologicalComplex.Hom.isoApp e m).inv_hom_id_apply y))
  have hinv := congrArg ((structureAlgPresheaf K Z₁).map
    (inv (piComparison (Opens.map f.base) fun j ↦ W (k j))).op).hom hcomp
  rw [← AlgCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, IsIso.inv_hom_id, op_id,
    CategoryTheory.Functor.map_id, AlgCat.id_apply] at hinv
  rw [he, hinv]
  exact congrArg _ (cechComponent_cechComplexFunctor_map (structureAlgComap K f) k w)

private lemma algPresheaf_map₃_eq_presheaf_map₂ {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    {U₁ U₂ U₃ U₃' U₄ : Z.Opens} (h₁ : U₁ ⟶ U₂) (h₂ : U₂ ⟶ U₃) (h₃ : U₃ ⟶ U₄)
    (g₁ : U₁ ⟶ U₃') (g₂ : U₃' ⟶ U₄) (s : Γ(Z, U₄)) :
    ((structureAlgPresheaf K Z).map h₁.op).hom (((structureAlgPresheaf K Z).map h₂.op).hom
      (((structureAlgPresheaf K Z).map h₃.op).hom s)) =
      (Z.presheaf.map g₁.op).hom ((Z.presheaf.map g₂.op).hom s) := by
  change (Z.presheaf.map h₁.op).hom ((Z.presheaf.map h₂.op).hom ((Z.presheaf.map h₃.op).hom s)) = _
  simp only [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
  congr 3

def cechCompToGrp :
    ((modGrp K).mapHomologicalComplex (.up ℕ)).obj (cechAlgebraComplex (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y))) ≅
      (cechComplexFunctor (prodCover K U V)).obj (prodAlgGrp K X Y) :=
  HomologicalComplex.Hom.isoOfComponents (cechCompToGrpX K U V) fun n _ h ↦ by
    obtain rfl : n + 1 = _ := h
    exact cechCompToGrpHom_comp_d K U V n

theorem tensorIsoTot_hom_comp_cupZMap [Fintype ι] [Fintype κ]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) :
    (tensorIsoTot K U V hU hV).hom ≫ cupZMap (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) ≫
        (cechProdCovIso K U V).hom =
      ((modGrp K).mapHomologicalComplex (.up ℕ)).map (externalCupMap K U V) ≫
        (cechCompToGrp K U V).hom := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ← Category.id_comp ((tensorIsoTot K U V hU hV).hom.f n ≫ _),
    ← Category.id_comp ((((modGrp K).mapHomologicalComplex (.up ℕ)).map
      (externalCupMap K U V)).f n ≫ _),
    ← sum_piTen_comp_ιTensorObj K U V n, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Category.assoc, Category.assoc]; congr 1
  let hpq : x.1.1 + x.1.2 = n := Finset.mem_antidiagonal.mp x.2
  refine (cancel_mono (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom).1
    (Pi.hom_ext _ _ fun c ↦ ?_)
  ext z; refine TensorProduct.inductionOn z (fun u v ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
  · let p := x.1.1; let q := x.1.2
    let σ₁ : Fin (p + 1) → Fin (n + 1) := Fin.castLE (Nat.succ_le_succ (Nat.le.intro hpq))
    let σ₂ : Fin (q + 1) → Fin (n + 1) :=
      fun j ↦ Fin.cast (Nat.add_assoc p q 1 ▸ congrArg (· + 1) hpq) (Fin.natAdd p j)
    let a : Fin (p + 1) → ι := fun i ↦ (c (σ₁ i)).1
    let b : Fin (q + 1) → κ := fun j ↦ (c (σ₂ j)).2
    have hle_lhs := prodCover_map_le K U V p q hpq c
    have hLHS : (((modGrp K).map (HomologicalComplex.ιTensorObj
          (cechAlgebraComplex U (structureAlgPresheaf K X))
          (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq) ≫
        (tensorIsoTot K U V hU hV).hom.f n ≫
        (cupZMap (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).f n ≫
        (cechProdCovIso K U V).hom.f n) ≫
        (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ c) (u ⊗ₜ[K] v) =
        ((prodScheme K X Y).presheaf.map (homOfLE hle_lhs).op).hom
          (((prodFst K X Y).appLE _ (prodInterOpen K U V a b) inf_le_left).hom
            (cechComponent a u) *
          ((prodSnd K X Y).appLE _ (prodInterOpen K U V a b) inf_le_right).hom
            (cechComponent b v)) := by
      have hcup : (cupZMap (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).f n ≫
          (cechProdCovIso K U V).hom.f n ≫
          (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ c =
          (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).totalDesc
            fun p' q' hpq' ↦
              cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)
                (fun i ↦ (c (Fin.castLE (Nat.succ_le_succ (Nat.le.intro hpq')) i)).1)
                (fun j ↦ (c (Fin.cast (Nat.add_assoc p' q' 1 ▸
                  congrArg (· + 1) hpq') (Fin.natAdd p' j))).2) ≫
              (prodAlgGrp K X Y).map (homOfLE (by
                refine le_trans (leOfHom (Limits.Pi.map fun m ↦ homOfLE
                  (prodCover_le_prodCov K U V (c m)))) ?_
                exact leOfHom (Limits.prod.lift
                  (Pi.lift fun i ↦ Pi.π _ (Fin.castLE (Nat.succ_le_succ (Nat.le.intro hpq')) i) ≫
                    homOfLE inf_le_left)
                  (Pi.lift fun j ↦ Pi.π _ (Fin.cast (Nat.add_assoc p' q' 1 ▸
                    congrArg (· + 1) hpq') (Fin.natAdd p' j)) ≫ homOfLE inf_le_right)))).op := by
        apply HomologicalComplex₂.total.hom_ext; intro p' q' hpq'
        rw [HomologicalComplex₂.ι_totalDesc]; erw [cechProdCovIso_hom_f_π]; unfold cupZMap
        erw [HomologicalComplex₂.ι_totalDesc_assoc, cechXIso_hom_π_assoc, Pi.lift_comp_π_assoc,
          Category.assoc, ← (prodAlgGrp K X Y).map_comp, ← op_comp]
        congr 2
      conv_lhs => rw [← Category.assoc _ (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom]
      simp only [Category.assoc]
      rw [← Category.assoc ((modGrp K).map _), ι_tensorIsoTot_hom K U V hU hV hpq]
      simp only [Category.assoc]
      rw [hcup, HomologicalComplex₂.ι_totalDesc]
      change ((prodAlgGrp K X Y).map (homOfLE _).op) (cechBiComp (fstCov K X Y U) (sndCov K X Y V)
        (prodAlgGrp K X Y) a b ((cechBiAddIso K U V hU hV p q).hom (u ⊗ₜ[K] v))) = _
      rw [cechBiAddIso_hom_tmul K U V hU hV u v a b]
      change ((prodAlgGrp K X Y).map (homOfLE _).op)
        (((prodAlgGrp K X Y).map (homOfLE (prodInterOpen_eq K U V a b).ge).op) _) = _
      erw [← AddCommGrpCat.comp_apply, ← (prodAlgGrp K X Y).map_comp, ← op_comp, homOfLE_comp]; rfl
    have hRHS : (((modGrp K).map (HomologicalComplex.ιTensorObj
          (cechAlgebraComplex U (structureAlgPresheaf K X))
          (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq) ≫
        (((modGrp K).mapHomologicalComplex (.up ℕ)).map (externalCupMap K U V)).f n ≫
        (cechCompToGrp K U V).hom.f n) ≫
        (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ c) (u ⊗ₜ[K] v) =
        ((prodScheme K X Y).presheaf.map (homOfLE hle_lhs).op).hom
          (((prodFst K X Y).appLE _ (prodInterOpen K U V a b) inf_le_left).hom
            (cechComponent a u) *
          ((prodSnd K X Y).appLE _ (prodInterOpen K U V a b) inf_le_right).hom
            (cechComponent b v)) := by
      rw [Category.assoc, Category.assoc, show (cechCompToGrp K U V).hom.f n ≫
          (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ c =
          (modGrp K).map (ModuleCat.ofHom (cechComponent (U := prodCover K U V)
            (F := structureAlgPresheaf K (prodScheme K X Y)) c)) from
          cechCompToGrpHom_π K U V n c]
      change cechComponent c (((externalCupMap K U V).f n).hom
          ((HomologicalComplex.ιTensorObj (cechAlgebraComplex U (structureAlgPresheaf K X))
            (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq).hom (u ⊗ₜ[K] v))) = _
      rw [externalCupMap_f_ιTensorObj_tmul K U V hpq u v, cechComponent_cechCup, map_mul]
      congr 1
      · rw [cechFace_apply]; dsimp only [prodFstPull]
        rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
        erw [cechComponent_cechComplexMap, cechComponent_cechPullbackChain K (prodFst K X Y) U a u]
        dsimp only [Scheme.Hom.appLE]
        exact algPresheaf_map₃_eq_presheaf_map₂ K _ _ _ _ _ _
      · rw [cechFace_apply]; dsimp only [prodSndPull]
        rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
        erw [cechComponent_cechComplexMap, cechComponent_cechPullbackChain K (prodSnd K X Y) V b v]
        dsimp only [Scheme.Hom.appLE]
        exact algPresheaf_map₃_eq_presheaf_map₂ K _ _ _ _ _ _
    exact hLHS.trans hRHS.symm
  · simp only [map_add] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂

theorem quasiIso_cupZMap_prod [Finite ι] [Finite κ]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    (hUcov : ⨆ i, U i = ⊤) :
    QuasiIso (cupZMap (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)) := by
  let M : (prodScheme K X Y).Modules := SheafOfModules.unit (prodScheme K X Y).ringCatSheaf
  let F : Sheaf (Opens.grothendieckTopology (prodScheme K X Y)) AddCommGrpCat.{u} :=
    (SheafOfModules.toSheaf (prodScheme K X Y).ringCatSheaf).obj M
  let eM : prodAlgGrp K X Y ≅ F.obj :=
    Functor.isoWhiskerRight (structureAlgPresheafForgetIso K (prodScheme K X Y)) (modGrp K) ≪≫
      sectionsBasePresheafCompForget₂Iso K M
  have hBiLeray : IsBiLeray (fstCov K X Y U) (sndCov K X Y V) F := by
    intro p q a b k
    have hAff : IsAffineOpen (prodInterOpen K U V a b) :=
      isAffineOpen_preimage_inf K (isAffineOpen_pi_of_finset hU a) (isAffineOpen_pi_of_finset hV b)
    rw [prodInterOpen_eq K U V a b] at hAff
    exact subsingleton_cohomologyOn_succ_of_isAffineOpen M hAff k
  have hq := quasiIso_cupZMap (fstCov K X Y U) (sndCov K X Y V) (fstCov_iSup K U hUcov) F hBiLeray
  have hnat := cupZMap_naturality (fstCov K X Y U) (sndCov K X Y V) eM.hom
  rw [quasiIso_iff] at hq ⊢; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (.up ℕ) n
  have hcomp : HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map (cechBiMap (fstCov K X Y U) (sndCov K X Y V) eM.hom) (.up ℕ))
      n ≫ HomologicalComplex.homologyMap (cupZMap (fstCov K X Y U) (sndCov K X Y V) F.obj) n =
      HomologicalComplex.homologyMap (cupZMap (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y))
        n ≫ HomologicalComplex.homologyMap
        ((cechComplexFunctor (prodCov (fstCov K X Y U) (sndCov K X Y V))).map eM.hom) n := by
    rw [← HomologicalComplex.homologyMap_comp, hnat, HomologicalComplex.homologyMap_comp]
  have : IsIso (HomologicalComplex.homologyMap (HomologicalComplex₂.total.map
      (cechBiMap (fstCov K X Y U) (sndCov K X Y V) eM.hom) (.up ℕ)) n) :=
    (H.mapIso ((cechBiTotFunctor (fstCov K X Y U) (sndCov K X Y V)).mapIso eM)).isIso_hom
  have : IsIso (HomologicalComplex.homologyMap
      ((cechComplexFunctor (prodCov (fstCov K X Y U) (sndCov K X Y V))).map eM.hom) n) :=
    (H.mapIso ((cechComplexFunctor (prodCov (fstCov K X Y U) (sndCov K X Y V))).mapIso eM)).isIso_hom
  have : IsIso (HomologicalComplex.homologyMap (cupZMap (fstCov K X Y U) (sndCov K X Y V) F.obj)
      n) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hq n)
  have h12 : IsIso (HomologicalComplex.homologyMap
      (cupZMap (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)) n ≫
      HomologicalComplex.homologyMap
        ((cechComplexFunctor (prodCov (fstCov K X Y U) (sndCov K X Y V))).map eM.hom) n) :=
    hcomp ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap
    ((cechComplexFunctor (prodCov (fstCov K X Y U) (sndCov K X Y V))).map eM.hom) n)

theorem quasiIso_externalCupMap [Fintype ι] [Fintype κ]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) (hUcov : ⨆ i, U i = ⊤) :
    QuasiIso (externalCupMap K U V) := by
  rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (.up ℕ) n
  have hcomp : HomologicalComplex.homologyMap (tensorIsoTot K U V hU hV).hom n ≫
      HomologicalComplex.homologyMap (cupZMap (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)) n ≫
      HomologicalComplex.homologyMap (cechProdCovIso K U V).hom n =
      HomologicalComplex.homologyMap (((modGrp K).mapHomologicalComplex (.up ℕ)).map (externalCupMap K U V)) n ≫
      HomologicalComplex.homologyMap (cechCompToGrp K U V).hom n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      tensorIsoTot_hom_comp_cupZMap, HomologicalComplex.homologyMap_comp]
  have : IsIso (HomologicalComplex.homologyMap (tensorIsoTot K U V hU hV).hom n) :=
    (H.mapIso (tensorIsoTot K U V hU hV)).isIso_hom
  have : IsIso (HomologicalComplex.homologyMap (cupZMap (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (quasiIso_cupZMap_prod K U V hU hV hUcov) n)
  have : IsIso (HomologicalComplex.homologyMap (cechProdCovIso K U V).hom n) :=
    (H.mapIso (cechProdCovIso K U V)).isIso_hom
  have : IsIso (HomologicalComplex.homologyMap (cechCompToGrp K U V).hom n) :=
    (H.mapIso (cechCompToGrp K U V)).isIso_hom
  have h12 : IsIso (HomologicalComplex.homologyMap
      (((modGrp K).mapHomologicalComplex (.up ℕ)).map (externalCupMap K U V)) n ≫
      HomologicalComplex.homologyMap (cechCompToGrp K U V).hom n) := hcomp.symm ▸ inferInstance
  have hmap : IsIso (HomologicalComplex.homologyMap
      (((modGrp K).mapHomologicalComplex (.up ℕ)).map (externalCupMap K U V)) n) :=
    IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap (cechCompToGrp K U V).hom n)
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} K) (.up ℕ) n).map
    (externalCupMap K U V)
  have hnat := ShortComplex.mapHomologyIso_inv_naturality (F := modGrp K) (φ := φ)
  have hiso : IsIso ((modGrp K).map (HomologicalComplex.homologyMap (externalCupMap K U V) n)) := by
    have heq : (modGrp K).map (HomologicalComplex.homologyMap (externalCupMap K U V) n) =
        (((HomologicalComplex.tensorObj _ _).sc n).mapHomologyIso (modGrp K)).inv ≫
          HomologicalComplex.homologyMap
            (((modGrp K).mapHomologicalComplex (.up ℕ)).map (externalCupMap K U V)) n ≫
          (((cechAlgebraComplex (prodCover K U V) _).sc n).mapHomologyIso (modGrp K)).hom := by
      change (modGrp K).map (ShortComplex.homologyMap φ) =
        ((((HomologicalComplex.shortComplexFunctor _ (.up ℕ) n).obj _).mapHomologyIso
          (modGrp K)).inv ≫ ShortComplex.homologyMap ((modGrp K).mapShortComplex.map φ)) ≫
          (((HomologicalComplex.shortComplexFunctor _ (.up ℕ) n).obj _).mapHomologyIso
          (modGrp K)).hom
      rw [← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [heq]; infer_instance
  exact isIso_of_reflects_iso (HomologicalComplex.homologyMap (externalCupMap K U V) n) (modGrp K)

end QuasiIso

end Lib.HilbertModularForms.Geometry.Crystalline
