module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertConstantDim
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageAux
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDim
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Affine-Open Morphism Gluing, Projective Nakayama, and `R¹ π_* 𝒪_A`

1. `homOfAffineOpens` and `homOfAffineOpens_app`: glue compatible `Γ(S, U)`-linear maps
   `Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U)` on affine opens `U ⊆ S` to a global morphism `F₁ ⟶ F₂` in
   `S.Modules`.
2. `bijective_of_residueField_baseChange_injective_proj`: a linear map between finite projective
   `R`-modules of equal rank at every prime whose base change to every residue field `κ(p)` is
   injective is bijective.
3. `firstDirectImageUnit` and `firstDirectImageUnit_rank`: for an abelian scheme `A → S` of
   relative dimension `g` over a reduced locally Noetherian base `S`, `R¹ π_* 𝒪_A` is finite
   locally free of constant rank `g`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section AffineOpenGluing

variable {S : Scheme.{0}} {F₁ F₂ : S.Modules}

lemma existsUnique_gluing_affineOpens
    (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U))
    (hcompat : ∀ {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
      (s : Γ(F₁, U)),
      F₂.presheaf.map (homOfLE hVU).op (ψ U hU s) = ψ V hV (F₁.presheaf.map (homOfLE hVU).op s))
    (W : S.Opens) (s : Γ(F₁, W)) :
    ∃! t : Γ(F₂, W),
      ∀ (U : S.Opens) (hU : IsAffineOpen U) (hUW : U ≤ W),
        F₂.presheaf.map (homOfLE hUW).op t = ψ U hU (F₁.presheaf.map (homOfLE hUW).op s) := by
  let I := { U : S.Opens // IsAffineOpen U ∧ U ≤ W }
  let cov : I → S.Opens := fun i ↦ i.1
  have hcov : W ≤ ⨆ i : I, cov i := by
    intro x hxW
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, hUW⟩, hxU⟩
  let sf : ∀ i : I, Γ(F₂, cov i) := fun i ↦ ψ i.1 i.2.1 (F₁.presheaf.map (homOfLE i.2.2).op s)
  have hcomp : TopCat.Presheaf.IsCompatible F₂.presheaf cov sf := by
    intro i j
    apply TopCat.Presheaf.section_ext ⟨F₂.presheaf, F₂.isSheaf⟩ (cov i ⊓ cov j)
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVij⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hx (cov i ⊓ cov j).isOpen
    have hVij' : V ≤ cov i ⊓ cov j := hVij
    have hVi : V ≤ cov i := hVij'.trans inf_le_left
    have hVj : V ≤ cov j := hVij'.trans inf_le_right
    have hL : F₂.presheaf.map (homOfLE hVij').op
          (F₂.presheaf.map (Opens.infLELeft (cov i) (cov j)).op (sf i)) =
        ψ V hV (F₁.presheaf.map (homOfLE (hVi.trans i.2.2)).op s) := by
      rw [← ConcreteCategory.comp_apply, ← F₂.presheaf.map_comp]
      dsimp only [sf]
      rw [show (Opens.infLELeft (cov i) (cov j)).op ≫ (homOfLE hVij').op =
        (homOfLE hVi).op from rfl, hcompat hV i.2.1 hVi,
        ← ConcreteCategory.comp_apply, ← F₁.presheaf.map_comp]; rfl
    have hR : F₂.presheaf.map (homOfLE hVij').op
          (F₂.presheaf.map (Opens.infLERight (cov i) (cov j)).op (sf j)) =
        ψ V hV (F₁.presheaf.map (homOfLE (hVj.trans j.2.2)).op s) := by
      rw [← ConcreteCategory.comp_apply, ← F₂.presheaf.map_comp]
      dsimp only [sf]
      rw [show (Opens.infLERight (cov i) (cov j)).op ≫ (homOfLE hVij').op =
        (homOfLE hVj).op from rfl, hcompat hV j.2.1 hVj,
        ← ConcreteCategory.comp_apply, ← F₁.presheaf.map_comp]; rfl
    rw [← TopCat.Presheaf.germ_res_apply F₂.presheaf (homOfLE hVij') x hxV,
      ← TopCat.Presheaf.germ_res_apply F₂.presheaf (homOfLE hVij') x hxV, hL, hR]
  obtain ⟨t, ht, huniq⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F₂.presheaf, F₂.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat S) cov W
    (fun i ↦ homOfLE i.2.2) hcov sf hcomp
  exact ⟨t, fun U hU hUW ↦ ht ⟨U, hU, hUW⟩, fun t' ht' ↦ huniq t' fun i ↦ ht' i.1 i.2.1 i.2.2⟩

/-- Underlying section map of `homOfAffineOpens` over an open `W : S.Opens`. -/
def homOfAffineOpensFun
    (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U))
    (hcompat : ∀ {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
      (s : Γ(F₁, U)),
      F₂.presheaf.map (homOfLE hVU).op (ψ U hU s) = ψ V hV (F₁.presheaf.map (homOfLE hVU).op s))
    (W : S.Opens) (s : Γ(F₁, W)) : Γ(F₂, W) :=
  (existsUnique_gluing_affineOpens ψ hcompat W s).choose

lemma homOfAffineOpensFun_res
    (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U))
    (hcompat : ∀ {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
      (s : Γ(F₁, U)),
      F₂.presheaf.map (homOfLE hVU).op (ψ U hU s) = ψ V hV (F₁.presheaf.map (homOfLE hVU).op s))
    (W : S.Opens) (s : Γ(F₁, W)) (U : S.Opens) (hU : IsAffineOpen U) (hUW : U ≤ W) :
    F₂.presheaf.map (homOfLE hUW).op (homOfAffineOpensFun ψ hcompat W s) =
      ψ U hU (F₁.presheaf.map (homOfLE hUW).op s) :=
  (existsUnique_gluing_affineOpens ψ hcompat W s).choose_spec.1 U hU hUW

lemma homOfAffineOpensFun_add
    (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U))
    (hcompat : ∀ {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
      (s : Γ(F₁, U)),
      F₂.presheaf.map (homOfLE hVU).op (ψ U hU s) = ψ V hV (F₁.presheaf.map (homOfLE hVU).op s))
    (W : S.Opens) (s₁ s₂ : Γ(F₁, W)) :
    homOfAffineOpensFun ψ hcompat W (s₁ + s₂) =
      homOfAffineOpensFun ψ hcompat W s₁ + homOfAffineOpensFun ψ hcompat W s₂ :=
  (existsUnique_gluing_affineOpens ψ hcompat W (s₁ + s₂)).unique
    (homOfAffineOpensFun_res ψ hcompat W (s₁ + s₂)) fun U hU hUW ↦ by
      rw [map_add, homOfAffineOpensFun_res ψ hcompat W s₁ U hU hUW,
        homOfAffineOpensFun_res ψ hcompat W s₂ U hU hUW, ← map_add, ← map_add]

lemma homOfAffineOpensFun_smul
    (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U))
    (hcompat : ∀ {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
      (s : Γ(F₁, U)),
      F₂.presheaf.map (homOfLE hVU).op (ψ U hU s) = ψ V hV (F₁.presheaf.map (homOfLE hVU).op s))
    (W : S.Opens) (r : Γ(S, W)) (s : Γ(F₁, W)) :
    homOfAffineOpensFun ψ hcompat W (r • s) = r • homOfAffineOpensFun ψ hcompat W s :=
  (existsUnique_gluing_affineOpens ψ hcompat W (r • s)).unique
    (homOfAffineOpensFun_res ψ hcompat W (r • s)) fun U hU hUW ↦ by
      rw [F₂.map_smul, homOfAffineOpensFun_res ψ hcompat W s U hU hUW, F₁.map_smul,
        ← LinearMap.map_smul]

/-- Glue a compatible family of `Γ(S, U)`-linear maps `ψ U hU : Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U)` on
affine opens `U ⊆ S` to a global morphism `F₁ ⟶ F₂` of `𝒪_S`-modules. -/
def homOfAffineOpens
    (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U))
    (hcompat : ∀ {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
      (s : Γ(F₁, U)),
      F₂.presheaf.map (homOfLE hVU).op (ψ U hU s) = ψ V hV (F₁.presheaf.map (homOfLE hVU).op s)) :
    F₁ ⟶ F₂ := by
  refine ⟨⟨fun W ↦ ModuleCat.ofHom
    { toFun := homOfAffineOpensFun ψ hcompat W.unop
      map_add' := homOfAffineOpensFun_add ψ hcompat W.unop
      map_smul' := fun r s ↦ homOfAffineOpensFun_smul ψ hcompat W.unop r s },
    fun {W W'} i ↦ ?_⟩⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro (s : Γ(F₁, W.unop))
  have hle : W'.unop ≤ W.unop := leOfHom i.unop
  change homOfAffineOpensFun ψ hcompat W'.unop (F₁.presheaf.map i s) =
    F₂.presheaf.map i (homOfAffineOpensFun ψ hcompat W.unop s)
  refine (existsUnique_gluing_affineOpens ψ hcompat W'.unop (F₁.presheaf.map i s)).unique
    (homOfAffineOpensFun_res ψ hcompat W'.unop (F₁.presheaf.map i s)) fun U hU hUW' ↦ ?_
  change F₂.presheaf.map (homOfLE hUW').op (F₂.presheaf.map i (homOfAffineOpensFun ψ hcompat W.unop s)) = _
  rw [← ConcreteCategory.comp_apply, ← F₂.presheaf.map_comp,
    show i ≫ (homOfLE hUW').op = (homOfLE (hUW'.trans hle)).op from rfl,
    homOfAffineOpensFun_res ψ hcompat W.unop s U hU (hUW'.trans hle),
    ← ConcreteCategory.comp_apply, ← F₁.presheaf.map_comp]; rfl

/-- Over an affine open `U`, `homOfAffineOpens` evaluates to the given `ψ U hU`. -/
lemma homOfAffineOpens_app
    (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), Γ(F₁, U) →ₗ[Γ(S, U)] Γ(F₂, U))
    (hcompat : ∀ {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
      (s : Γ(F₁, U)),
      F₂.presheaf.map (homOfLE hVU).op (ψ U hU s) = ψ V hV (F₁.presheaf.map (homOfLE hVU).op s))
    (U : S.Opens) (hU : IsAffineOpen U) (s : Γ(F₁, U)) :
    (homOfAffineOpens ψ hcompat).app U s = ψ U hU s := by
  have h := homOfAffineOpensFun_res ψ hcompat U s U hU le_rfl
  have hid : (homOfLE (le_refl U)).op = 𝟙 (op U) := rfl
  rw [hid, F₁.presheaf.map_id, F₂.presheaf.map_id, ConcreteCategory.id_apply,
    ConcreteCategory.id_apply] at h
  exact h

end AffineOpenGluing

section AffineOpenGluingAlt

private lemma map_update_eq {α β : Type*} {g : ℕ} [DecidableEq (Fin g)] (f : α → β)
    (m : Fin g → α) (i : Fin g) (x : α) :
    (fun j ↦ f (Function.update m i x j)) = Function.update (fun j ↦ f (m j)) i (f x) := by
  ext j; by_cases hj : j = i <;> simp [hj]

variable {S : Scheme.{0}} {E G : S.Modules} {g : ℕ}
  (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), (Γ(E, U)) [⋀^Fin g]→ₗ[Γ(S, U)] Γ(G, U))
  (hcompat : ∀ {V U : S.Opens} (_ : IsAffineOpen V) (_ : IsAffineOpen U) (hVU : V ≤ U)
    (m : Fin g → Γ(E, U)), G.presheaf.map (homOfLE hVU).op (ψ U ‹_› m) =
      ψ V ‹_› (fun i ↦ E.presheaf.map (homOfLE hVU).op (m i)))

section
include ψ hcompat

lemma existsUnique_gluing_affineOpens_alt (W : S.Opens) (m : Fin g → Γ(E, W)) :
    ∃! t : Γ(G, W),
      ∀ (U : S.Opens) (hU : IsAffineOpen U) (hUW : U ≤ W),
        G.presheaf.map (homOfLE hUW).op t =
          ψ U hU (fun i ↦ E.presheaf.map (homOfLE hUW).op (m i)) := by
  let I := { U : S.Opens // IsAffineOpen U ∧ U ≤ W }
  let cov : I → S.Opens := fun i ↦ i.1
  have hcov : W ≤ ⨆ i : I, cov i := by
    intro x hxW
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, hUW⟩, hxU⟩
  let sf : ∀ i : I, Γ(G, cov i) :=
    fun i ↦ ψ i.1 i.2.1 (fun k ↦ E.presheaf.map (homOfLE i.2.2).op (m k))
  have hcomp : TopCat.Presheaf.IsCompatible G.presheaf cov sf := by
    intro i j
    apply TopCat.Presheaf.section_ext ⟨G.presheaf, G.isSheaf⟩ (cov i ⊓ cov j)
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVij⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hx (cov i ⊓ cov j).isOpen
    have hVij' : V ≤ cov i ⊓ cov j := hVij
    have hVi : V ≤ cov i := hVij'.trans inf_le_left
    have hVj : V ≤ cov j := hVij'.trans inf_le_right
    have hL : G.presheaf.map (homOfLE hVij').op
          (G.presheaf.map (Opens.infLELeft (cov i) (cov j)).op (sf i)) =
        ψ V hV (fun k ↦ E.presheaf.map (homOfLE (hVi.trans i.2.2)).op (m k)) := by
      rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
      dsimp only [sf]
      rw [show (Opens.infLELeft (cov i) (cov j)).op ≫ (homOfLE hVij').op =
        (homOfLE hVi).op from rfl, hcompat hV i.2.1 hVi]
      congr 1; ext k
      rw [← ConcreteCategory.comp_apply, ← E.presheaf.map_comp]; rfl
    have hR : G.presheaf.map (homOfLE hVij').op
          (G.presheaf.map (Opens.infLERight (cov i) (cov j)).op (sf j)) =
        ψ V hV (fun k ↦ E.presheaf.map (homOfLE (hVj.trans j.2.2)).op (m k)) := by
      rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
      dsimp only [sf]
      rw [show (Opens.infLERight (cov i) (cov j)).op ≫ (homOfLE hVij').op =
        (homOfLE hVj).op from rfl, hcompat hV j.2.1 hVj]
      congr 1; ext k
      rw [← ConcreteCategory.comp_apply, ← E.presheaf.map_comp]; rfl
    rw [← TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hVij') x hxV,
      ← TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hVij') x hxV, hL, hR]
  obtain ⟨t, ht, huniq⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨G.presheaf, G.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat S) cov W
    (fun i ↦ homOfLE i.2.2) hcov sf hcomp
  exact ⟨t, fun U hU hUW ↦ ht ⟨U, hU, hUW⟩, fun t' ht' ↦ huniq t' fun i ↦ ht' i.1 i.2.1 i.2.2⟩

def altMapOfAffineOpensFun (W : S.Opens) (m : Fin g → Γ(E, W)) : Γ(G, W) :=
  (existsUnique_gluing_affineOpens_alt ψ hcompat W m).choose

lemma altMapOfAffineOpensFun_res (W : S.Opens) (m : Fin g → Γ(E, W))
    (U : S.Opens) (hU : IsAffineOpen U) (hUW : U ≤ W) :
    G.presheaf.map (homOfLE hUW).op (altMapOfAffineOpensFun ψ hcompat W m) =
      ψ U hU (fun i ↦ E.presheaf.map (homOfLE hUW).op (m i)) :=
  (existsUnique_gluing_affineOpens_alt ψ hcompat W m).choose_spec.1 U hU hUW

lemma altMapOfAffineOpensFun_update_add (W : S.Opens) {inst : DecidableEq (Fin g)}
    (m : Fin g → Γ(E, W)) (i : Fin g) (x y : Γ(E, W)) :
    altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i (x + y)) =
      altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i x) +
        altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i y) :=
  letI := inst
  (existsUnique_gluing_affineOpens_alt ψ hcompat W (Function.update m i (x + y))).unique
    (altMapOfAffineOpensFun_res ψ hcompat W (Function.update m i (x + y))) fun U hU hUW ↦ by
      rw [map_add, altMapOfAffineOpensFun_res ψ hcompat W _ U hU hUW,
        altMapOfAffineOpensFun_res ψ hcompat W _ U hU hUW,
        map_update_eq, map_update_eq, map_update_eq, map_add, AlternatingMap.map_update_add]

lemma altMapOfAffineOpensFun_update_smul (W : S.Opens) {inst : DecidableEq (Fin g)}
    (m : Fin g → Γ(E, W)) (i : Fin g) (r : Γ(S, W)) (x : Γ(E, W)) :
    altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i (r • x)) =
      r • altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i x) :=
  letI := inst
  (existsUnique_gluing_affineOpens_alt ψ hcompat W (Function.update m i (r • x))).unique
    (altMapOfAffineOpensFun_res ψ hcompat W (Function.update m i (r • x))) fun U hU hUW ↦ by
      rw [G.map_smul, altMapOfAffineOpensFun_res ψ hcompat W _ U hU hUW,
        map_update_eq, map_update_eq, E.map_smul, AlternatingMap.map_update_smul]

lemma altMapOfAffineOpensFun_eq_zero (W : S.Opens) (m : Fin g → Γ(E, W)) {i j : Fin g} (hij : m i = m j) (hm : i ≠ j) :
    altMapOfAffineOpensFun ψ hcompat W m = 0 :=
  (existsUnique_gluing_affineOpens_alt ψ hcompat W m).unique (altMapOfAffineOpensFun_res ψ hcompat W m) fun U hU hUW ↦ by
    rw [map_zero]; exact ((ψ U hU).map_eq_zero_of_eq _ (by simp [hij]) hm).symm

/-- Glue a compatible family of `Γ(S, U)`-alternating maps on affine opens to an alternating map
`(E.val.obj W) [⋀^Fin g]→ₗ[S.sheaf.obj.obj W] G.val.obj W` on every open `W : S.Opensᵒᵖ`. -/
def altMapOfAffineOpens (W : S.Opensᵒᵖ) :
    (E.val.obj W) [⋀^Fin g]→ₗ[S.sheaf.obj.obj W] G.val.obj W where
  toFun m := altMapOfAffineOpensFun ψ hcompat W.unop m
  map_update_add' := fun {inst} m i x y ↦ @altMapOfAffineOpensFun_update_add S E G g ψ hcompat W.unop inst m i x y
  map_update_smul' := fun {inst} m i r x ↦ @altMapOfAffineOpensFun_update_smul S E G g ψ hcompat W.unop inst m i r x
  map_eq_zero_of_eq' := fun m {_ _} hij hm ↦ altMapOfAffineOpensFun_eq_zero ψ hcompat W.unop m hij hm

lemma altMapOfAffineOpens_res {W₁ W₂ : S.Opensᵒᵖ} (f : W₁ ⟶ W₂) (m : Fin g → E.val.obj W₁) :
    G.val.map f (altMapOfAffineOpens ψ hcompat W₁ m) =
      altMapOfAffineOpens ψ hcompat W₂ (fun i ↦ E.val.map f (m i)) := by
  have hle : W₂.unop ≤ W₁.unop := leOfHom f.unop
  refine (existsUnique_gluing_affineOpens_alt ψ hcompat W₂.unop
    (fun i ↦ E.val.map f (m i))).unique ?_ (altMapOfAffineOpensFun_res ψ hcompat W₂.unop _)
  intro U hU hUW₂
  change G.presheaf.map (homOfLE hUW₂).op
      (G.presheaf.map f (altMapOfAffineOpensFun ψ hcompat W₁.unop m)) = _
  rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp,
    show f ≫ (homOfLE hUW₂).op = (homOfLE (hUW₂.trans hle)).op from rfl,
    altMapOfAffineOpensFun_res ψ hcompat W₁.unop m U hU (hUW₂.trans hle)]
  congr 1; ext i
  let x : Γ(E, W₁.unop) := m i
  have hi : E.presheaf.map (homOfLE hUW₂).op (E.presheaf.map f x) =
      E.presheaf.map (homOfLE (hUW₂.trans hle)).op x := by
    rw [← ConcreteCategory.comp_apply, ← E.presheaf.map_comp]; rfl
  exact hi.symm

lemma altMapOfAffineOpens_eq (U : S.Opens) (hU : IsAffineOpen U) (m : Fin g → Γ(E, U)) :
    altMapOfAffineOpens ψ hcompat (op U) m = ψ U hU m := by
  have h := altMapOfAffineOpensFun_res ψ hcompat U m U hU le_rfl
  rw [show (homOfLE (le_refl U)).op = 𝟙 (op U) from rfl, G.presheaf.map_id,
    ConcreteCategory.id_apply] at h
  change altMapOfAffineOpensFun ψ hcompat U m = _; rw [h]; congr 1; ext i
  rw [E.presheaf.map_id, ConcreteCategory.id_apply]

end
end AffineOpenGluingAlt

section ProjectiveNakayama

/-- An `R`-linear map between finite projective `R`-modules of the same rank at every prime whose
base change to every residue field `κ(p)` is injective is bijective. -/
theorem bijective_of_residueField_baseChange_injective_proj {R P Q : Type} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q]
    (φ : P →ₗ[R] Q)
    (hrk : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) P p = Module.rankAtStalk (R := R) Q p)
    (hinj : ∀ p : PrimeSpectrum R, Function.Injective (φ.baseChange p.asIdeal.ResidueField)) :
    Function.Bijective φ := by
  refine bijective_of_surjective_same_rank φ ?_ hrk
  let C := Q ⧸ LinearMap.range φ
  have : Module.Finite R C := Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hsub : Subsingleton C := by
    refine (Module.support_eq_empty_iff (R := R)).mp (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
    let K := p.asIdeal.ResidueField
    have hfin : Module.finrank K (K ⊗[R] P) = Module.finrank K (K ⊗[R] Q) := by
      rw [← Module.rankAtStalk_eq (M := P) p, ← Module.rankAtStalk_eq (M := Q) p, hrk p]
    have hsurjK : Function.Surjective (φ.baseChange K) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp (hinj p)
    have hsubK : Subsingleton (K ⊗[R] C) := by
      refine subsingleton_of_forall_eq 0 fun z ↦ ?_
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul k c =>
        obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range φ) c
        obtain ⟨w, hw⟩ := hsurjK (k ⊗ₜ[R] q)
        have hcomp : ((Submodule.mkQ (LinearMap.range φ)).baseChange K).comp (φ.baseChange K) = 0 := by
          apply LinearMap.ext; intro z
          induction z using TensorProduct.inductionOn with
          | tmul a x =>
            simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.zero_apply]
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
              (LinearMap.mem_range.mpr ⟨x, rfl⟩), TensorProduct.tmul_zero]
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [LinearMap.comp_apply, map_add, LinearMap.zero_apply] at hz₁ hz₂ ⊢
            rw [hz₁, hz₂, add_zero]
        have h0 := congrArg ((Submodule.mkQ (LinearMap.range φ)).baseChange K) hw
        rw [← LinearMap.comp_apply, hcomp, LinearMap.zero_apply, LinearMap.baseChange_tmul] at h0
        exact h0.symm
    exact not_nontrivial_iff_subsingleton.mpr hsubK hp
  intro q
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mp (Subsingleton.elim _ 0)

end ProjectiveNakayama

section FirstDirectImage

lemma finrank_fiber_one_trivial {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (K : Type) [Field K] (x : Spec (.of K) ⟶ S) :
    letI : (Limits.pullback A.toOver.hom x).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
    Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom x)).obj
      ((InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj
        (InvertibleSheaf.trivial A.toScheme)).obj) 1) = g := by
  let Ax := A.baseChange x
  let : (Limits.pullback A.toOver.hom x).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  have hsm : SmoothOfRelativeDimension g Ax.toOver.hom := by
    rw [AbelianScheme.smoothOfRelativeDimension_iff]
    intro q; rw [AbelianScheme.relativeDimension_baseChange]
    exact (AbelianScheme.smoothOfRelativeDimension_iff (A := A) (n := g)).mp ‹_› _
  let U : (Limits.pullback A.toOver.hom x).Modules :=
    SheafOfModules.unit (Limits.pullback A.toOver.hom x).ringCatSheaf
  let e1 : (Scheme.Modules.pullback (pullback.fst A.toOver.hom x)).obj
        ((InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj
          (InvertibleSheaf.trivial A.toScheme)).obj ≅ U :=
    (Scheme.Modules.pullback (pullback.fst A.toOver.hom x)).mapIso
      (eqToIso (InvertibleSheaf.trivial_obj A.toScheme) ≪≫
        TauCeti.SheafOfModules.freePUnitIsoUnit A.toScheme.ringCatSheaf) ≪≫
      Scheme.Modules.pullbackObjUnitIso (pullback.fst A.toOver.hom x)
  let : Module K (Cohomology U 1) := cohomologyBaseModule K (Limits.pullback A.toOver.hom x) U 1
  exact (cohomologyBaseLinearEquivOfIso K e1 1).finrank_eq.trans
    (finrank_cohomology_one_abelian_field K Ax g)

/-- For an abelian scheme `A → S` of relative dimension `g` over a reduced locally Noetherian
base `S`, `R¹ π_* 𝒪_A` is finite locally free of constant rank `g`. -/
def firstDirectImageUnit {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    FiniteLocallyFreeSheaf S :=
  ⟨(A.toOver.hom.higherDirectImage 1).obj (SheafOfModules.unit A.toScheme.ringCatSheaf),
    (Scheme.Modules.isFiniteLocallyFree S).prop_of_iso
      ((A.toOver.hom.higherDirectImage 1).mapIso
        (eqToIso (InvertibleSheaf.trivial_obj A.toScheme) ≪≫
          TauCeti.SheafOfModules.freePUnitIsoUnit A.toScheme.ringCatSheaf))
      (higherDirectImage_of_constant_fiber_dim A
        ((InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj (InvertibleSheaf.trivial A.toScheme))
        1 g (fun K _ x ↦ finrank_fiber_one_trivial A g K x)).1⟩

lemma firstDirectImageUnit_rank {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] (x : S) :
    (firstDirectImageUnit A g).rank x = g := by
  let T := (InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj (InvertibleSheaf.trivial A.toScheme)
  have hG := higherDirectImage_of_constant_fiber_dim A T 1 g
    (fun K _ f ↦ finrank_fiber_one_trivial A g K f)
  let G : FiniteLocallyFreeSheaf S := ⟨_, hG.1⟩
  let e : (firstDirectImageUnit A g).obj ≅ G.obj :=
    ((A.toOver.hom.higherDirectImage 1).mapIso
      (eqToIso (InvertibleSheaf.trivial_obj A.toScheme) ≪≫
        TauCeti.SheafOfModules.freePUnitIsoUnit A.toScheme.ringCatSheaf)).symm
  exact (DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso e) x).trans (hG.2.1 x)

end FirstDirectImage

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
