module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Basic
import Mathlib.Tactic.Lemma

/-!
# `cechComponent` Is the Product Projection

TauCeti's `cechComponent` (the factor of an algebra-valued Čech cochain) is not exposed, so it
cannot be unfolded to the product projection `Pi.π` outside TauCeti. This file derives the
identification `cechComponent_eq_π` from the exported API only:

1. `cechComponent k` kills every cochain in the image of a map `f` with `f ≫ π_k = 0`
   (`cechComponent_eq_sum_of_comp_π_eq` with an empty sum), so it depends only on `π_k`.
2. On cochains restricted from a global section both sides are known
   (`cechFace_cechAugmentation_f_zero`, `cechAugmentation_f_zero_comp_π`).
3. Naturality in the presheaf (`cechComponent_cechComplexFunctor_map`,
   `cechComplexFunctor_map_f_π`) along `F ⟶ F(- ⊓ T)` reduces to the case where every section over
   `T = U (k 0) ⊓ ⋯ ⊓ U (k m)` is the restriction of a global section.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open TauCeti TauCeti.CategoryTheory

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section CechComponentPi

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens)

/-- The presheaf of `R`-modules underlying a presheaf of `R`-algebras. -/
abbrev algPresheafModules (F : X.Opensᵒᵖ ⥤ AlgCat.{0} R) : X.Opensᵒᵖ ⥤ ModuleCat.{0} R :=
  F ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)

/-- The presheaf of algebras `V ↦ F (V ⊓ T)`. -/
def infPresheaf (F : X.Opensᵒᵖ ⥤ AlgCat.{0} R) (T : X.Opens) : X.Opensᵒᵖ ⥤ AlgCat.{0} R where
  obj V := F.obj (op (V.unop ⊓ T))
  map i := F.map (homOfLE (inf_le_inf_right T (leOfHom i.unop))).op
  map_id _ := (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id _)
  map_comp _ _ := (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)

/-- The restriction morphism `F ⟶ F (- ⊓ T)`. -/
def toInfPresheaf (F : X.Opensᵒᵖ ⥤ AlgCat.{0} R) (T : X.Opens) : F ⟶ infPresheaf F T where
  app V := F.map (homOfLE (inf_le_left : V.unop ⊓ T ≤ V.unop)).op
  naturality _ _ _ := (F.map_comp _ _).symm.trans
    ((congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _))

private lemma cechComponent_eq_π_of_section (F : X.Opensᵒᵖ ⥤ AlgCat.{0} R) {m : ℕ}
    (k : Fin (m + 1) → ι)
    (θ : (algPresheafModules F).obj (op (∏ᶜ fun j ↦ U (k j))) ⟶
      (algPresheafModules F).obj (op ⊤))
    (hθ : θ ≫ (algPresheafModules F).map (isTerminalTop.from (∏ᶜ fun j ↦ U (k j))).op = 𝟙 _)
    (c : (cechAlgebraComplex U F).X m) :
    cechComponent k c =
      (Pi.π (fun a : Fin (m + 1) → ι ↦
        (algPresheafModules F).obj (op (∏ᶜ fun j ↦ U (a j)))) k).hom c := by
  let P := algPresheafModules F
  let σ₀ : Fin 1 → Fin (m + 1) := fun _ ↦ 0
  let πk := Pi.π (fun a : Fin (m + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) k
  let f₀ : (cechAlgebraComplex U F).X 0 ⟶ (cechAlgebraComplex U F).X m :=
    Pi.lift (fun a : Fin (m + 1) → ι ↦
      Pi.π (fun b : Fin 1 → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (b j)))) (a ∘ σ₀) ≫
        P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (a j)) (σ₀ x)).op)
  have hf₀ : f₀ ≫ πk =
      Pi.π (fun b : Fin 1 → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (b j)))) (k ∘ σ₀) ≫
        P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (σ₀ x)).op :=
    Pi.lift_comp_π _ _
  have haug : (cechAugmentation U isTerminalTop P).f 0 ≫ f₀ ≫ πk =
      P.map (isTerminalTop.from (∏ᶜ fun j ↦ U (k j))).op :=
    (whisker_eq _ hf₀).trans ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (cechAugmentation_f_zero_comp_π U isTerminalTop P (k ∘ σ₀)) _).trans
        ((P.map_comp _ _).symm.trans
          (congrArg P.map (congrArg Quiver.Hom.op (isTerminalTop.hom_ext _ _))))))
  let h : (cechAlgebraComplex U F).X m ⟶ (cechAlgebraComplex U F).X m :=
    πk ≫ θ ≫ (cechAugmentation U isTerminalTop P).f 0 ≫ f₀
  have hh : h ≫ πk = πk :=
    (Category.assoc _ _ _).trans ((whisker_eq πk ((Category.assoc _ _ _).trans
      ((whisker_eq θ ((Category.assoc _ _ _).trans haug)).trans hθ))).trans
        (Category.comp_id _))
  -- Step 1: on the image of `h` both sides agree.
  have h1 : cechComponent k (h.hom c) = πk.hom c := by
    have hsum : f₀ ≫ πk = ∑ i ∈ ({()} : Finset Unit), (fun _ : Unit ↦ (1 : ℤ)) i •
        (Pi.π (fun b : Fin 1 → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (b j)))) (k ∘ (fun _ : Unit ↦ σ₀) i) ≫
          P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) ((fun _ : Unit ↦ σ₀) i x)).op) := by
      rw [Finset.sum_singleton, one_smul]; exact hf₀
    have hc := cechComponent_eq_sum_of_comp_π_eq (f := f₀) (k := k) (s := ({()} : Finset Unit))
      (z := fun _ ↦ 1) (σ := fun _ ↦ σ₀) hsum
      (((cechAugmentation U isTerminalTop P).f 0).hom (θ.hom (πk.hom c)))
    rw [Finset.sum_singleton, one_smul,
      cechFace_cechAugmentation_f_zero isTerminalTop k σ₀ (θ.hom (πk.hom c))] at hc
    exact hc.trans (congrArg (fun g ↦ g.hom (πk.hom c)) hθ)
  -- Step 2: `cechComponent k` vanishes on the image of `𝟙 - h`.
  have hzero : (𝟙 _ - h) ≫ πk = ∑ i ∈ (∅ : Finset Unit), (fun _ : Unit ↦ (1 : ℤ)) i •
      (Pi.π (fun a : Fin (m + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j))))
          (k ∘ (fun _ : Unit ↦ (id : Fin (m + 1) → Fin (m + 1))) i) ≫
        P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j))
          ((fun _ : Unit ↦ (id : Fin (m + 1) → Fin (m + 1))) i x)).op) :=
    ((Preadditive.sub_comp _ _ _).trans ((congrArg₂ (· - ·) (Category.id_comp _) hh).trans
      (sub_self _))).trans Finset.sum_empty.symm
  have h0 := cechComponent_eq_sum_of_comp_π_eq (f := 𝟙 _ - h) (k := k) (s := (∅ : Finset Unit))
    (z := fun _ ↦ 1) (σ := fun _ ↦ id) hzero c
  rw [Finset.sum_empty, ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub] at h0
  exact (sub_eq_zero.mp h0).trans h1

/-- **`cechComponent` is the product projection** of the Čech complex. -/
theorem cechComponent_eq_π (F : X.Opensᵒᵖ ⥤ AlgCat.{0} R) {m : ℕ} (k : Fin (m + 1) → ι)
    (c : (cechAlgebraComplex U F).X m) :
    cechComponent k c =
      (Pi.π (fun a : Fin (m + 1) → ι ↦
        (algPresheafModules F).obj (op (∏ᶜ fun j ↦ U (a j)))) k).hom c := by
  let T : X.Opens := ∏ᶜ fun j ↦ U (k j)
  let G := infPresheaf F T
  let α : F ⟶ G := toInfPresheaf F T
  have hle1 : (⊤ : X.Opens) ⊓ T ≤ T ⊓ T := le_inf inf_le_right inf_le_right
  have hle2 : T ⊓ T ≤ (⊤ : X.Opens) ⊓ T := le_inf le_top inf_le_right
  let θ : (algPresheafModules G).obj (op T) ⟶ (algPresheafModules G).obj (op ⊤) :=
    (algPresheafModules F).map (homOfLE hle1).op
  have hθ : θ ≫ (algPresheafModules G).map (isTerminalTop.from T).op = 𝟙 _ := by
    change (algPresheafModules F).map (homOfLE hle1).op ≫
      (algPresheafModules F).map (homOfLE hle2).op = 𝟙 _
    rw [← (algPresheafModules F).map_comp]
    exact (congrArg (algPresheafModules F).map (Subsingleton.elim _ _)).trans
      ((algPresheafModules F).map_id _)
  have hinj : Function.Injective (α.app (op T)).hom := by
    refine Function.LeftInverse.injective
      (g := (F.map (homOfLE (le_inf le_rfl le_rfl) : T ⟶ T ⊓ T).op).hom) fun x ↦ ?_
    change (F.map (homOfLE inf_le_left : T ⊓ T ⟶ T).op ≫
      F.map (homOfLE (le_inf le_rfl le_rfl) : T ⟶ T ⊓ T).op).hom x = x
    rw [← F.map_comp, show ((homOfLE inf_le_left : T ⊓ T ⟶ T).op ≫
      (homOfLE (le_inf le_rfl le_rfl) : T ⟶ T ⊓ T).op) = 𝟙 _ from Subsingleton.elim _ _,
      F.map_id]
    rfl
  apply hinj
  have h1 := cechComponent_cechComplexFunctor_map (U := U) α k c
  have h2 := congrArg (fun f ↦ f.hom c) (cechComplexFunctor_map_f_π U (algPresheafModules F)
    (Functor.whiskerRight α (forget₂ (AlgCat.{0} R) (ModuleCat.{0} R))) m k)
  refine h1.symm.trans ?_
  rw [cechComponent_eq_π_of_section U G k θ hθ]
  exact h2

end CechComponentPi

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
