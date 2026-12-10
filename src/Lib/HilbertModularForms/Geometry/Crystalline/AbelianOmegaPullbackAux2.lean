module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Auxiliary Lemmas for AbelianOmegaPullback (Part 2)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma algebraMap_bijective_of_linearEquiv {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (e : R ≃ₗ[R] B) : Function.Bijective (algebraMap R B) := by
  let c := e 1; let r₀ := e.symm 1; let t := e.symm (c * c)
  have he (s : R) : e s = algebraMap R B s * c := by
    rw [← Algebra.smul_def, ← e.map_smul, smul_eq_mul, _root_.mul_one]
  have hr₀ : algebraMap R B r₀ * c = 1 := by rw [← he, e.apply_symm_apply]
  have hc : algebraMap R B t = c := by
    calc algebraMap R B t = algebraMap R B t * (algebraMap R B r₀ * c) := by rw [hr₀, _root_.mul_one]
      _ = algebraMap R B r₀ * (algebraMap R B t * c) := by ring
      _ = algebraMap R B r₀ * (c * c) := by rw [← he, e.apply_symm_apply]
      _ = c := by rw [← _root_.mul_assoc, hr₀, _root_.one_mul]
  have hrt : r₀ * t = 1 := e.injective <| by
    rw [he, map_mul, _root_.mul_assoc, hc, ← _root_.mul_assoc, hr₀, _root_.one_mul]
  refine ⟨fun x y h ↦ ?_, fun b ↦ ⟨t * e.symm b, ?_⟩⟩
  · have hxy : e (x * r₀) = e (y * r₀) := by simp only [he, map_mul, h]
    simpa [_root_.mul_assoc, hrt] using congrArg (· * t) (e.injective hxy)
  · calc algebraMap R B (t * e.symm b) =
          (algebraMap R B r₀ * c) * (algebraMap R B t * algebraMap R B (e.symm b)) := by
          rw [hr₀, _root_.one_mul, map_mul]
      _ = (algebraMap R B r₀ * algebraMap R B t) * (algebraMap R B (e.symm b) * c) := by ring
      _ = b := by rw [← map_mul, hrt, map_one, _root_.one_mul, ← he, e.apply_symm_apply]

lemma sum_app_top {Y : Scheme.{u}} {M N : Y.Modules} {J : Type*} [Fintype J]
    (g : J → (M ⟶ N)) (z : Γ(M, ⊤)) :
    (∑ j, g j).app ⊤ z = ∑ j, (g j).app ⊤ z := by
  classical
  suffices ∀ s : Finset J, (∑ j ∈ s, g j).app ⊤ z = ∑ j ∈ s, (g j).app ⊤ z from this _
  intro s; induction s using Finset.induction_on with
  | empty => simp [Scheme.Modules.Hom.zero_app]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    change (g j).app ⊤ z + (∑ i ∈ s, g i).app ⊤ z = _
    rw [ih]

instance instAdditiveTildeFunctor (R : Type u) [CommRing R] :
    (tilde.functor (.of R)).Additive where
  map_add {M N} {φ ψ} := tilde_hom_ext fun m ↦ by
    have h1 := tilde_map_val_app_toOpen (φ + ψ) ⊤ m
    have h2 := tilde_map_val_app_toOpen φ ⊤ m
    have h3 := tilde_map_val_app_toOpen ψ ⊤ m
    refine h1.trans ?_
    have hsum : (φ + ψ) m = φ m + ψ m := rfl
    change tilde.toOpen N ⊤ ((φ + ψ) m) =
      (tilde.map φ).val.app (op ⊤) (tilde.toOpen M ⊤ m) +
        (tilde.map ψ).val.app (op ⊤) (tilde.toOpen M ⊤ m)
    rw [hsum, _root_.map_add, h2, h3]; rfl

lemma finiteProjective_retract {R : Type u} [CommRing R] (N₀ : ModuleCat.{u} R)
    [Module.Finite R N₀] [Module.Projective R N₀] :
    ∃ (k : ℕ) (a : Fin k → (N₀ ⟶ ModuleCat.of R R)) (b : Fin k → (ModuleCat.of R R ⟶ N₀)),
      ∑ j, a j ≫ b j = 𝟙 N₀ := by
  obtain ⟨k, p, s, -, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective R N₀
  let inc (j : Fin k) : R →ₗ[R] (Fin k → R) :=
    { toFun := fun c i ↦ if i = j then c else 0
      map_add' := fun a b ↦ funext fun i ↦ by by_cases h : i = j <;> simp [h]
      map_smul' := fun r a ↦ funext fun i ↦ by by_cases h : i = j <;> simp [h, smul_eq_mul] }
  refine ⟨k, fun j ↦ ModuleCat.ofHom ((LinearMap.proj j).comp s),
    fun j ↦ ModuleCat.ofHom (p.comp (inc j)), ?_⟩
  ext x
  simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.sum_apply, LinearMap.coe_comp,
    Function.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply, ← map_sum]
  have hsum : (∑ j : Fin k, inc j (s x j)) = s x := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by dsimp [inc]; simp [hj.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    dsimp [inc]; simp
  change p (∑ j : Fin k, inc j (s x j)) = x
  rw [hsum]
  exact LinearMap.congr_fun hps x

lemma hom_ext_pullback_tilde {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (N₀ : ModuleCat.{u} R) [Module.Finite R N₀] [Module.Projective R N₀]
    {M : X.Modules} {φ ψ : (Scheme.Modules.pullback f).obj (tilde (R := .of R) N₀) ⟶ M}
    (h : φ.app ⊤ = ψ.app ⊤) : φ = ψ := by
  obtain ⟨k, a, b, hab⟩ := finiteProjective_retract N₀
  let F := Scheme.Modules.pullback f
  let e₀ := Scheme.Modules.pullbackObjUnitIso f
  let U0 : (Spec (.of R)).Modules := 𝟙_ (Spec (.of R)).Modules
  let UX : X.Modules := 𝟙_ X.Modules
  let tH : tilde (R := .of R) (ModuleCat.of R R) ⟶ U0 := (tildeSelf (R := .of R)).hom
  let tI : U0 ⟶ tilde (R := .of R) (ModuleCat.of R R) := (tildeSelf (R := .of R)).inv
  let a' (j) : F.obj (tilde (R := .of R) N₀) ⟶ UX :=
    F.map (tilde.map (R := .of R) (a j) ≫ tH) ≫ e₀.hom
  let b' (j) : UX ⟶ F.obj (tilde (R := .of R) N₀) :=
    e₀.inv ≫ F.map (tI ≫ tilde.map (R := .of R) (b j))
  have hsum : ∑ j, a' j ≫ b' j = 𝟙 (F.obj (tilde (R := .of R) N₀)) := by
    have hti : tH ≫ tI = 𝟙 _ := (tildeSelf (R := .of R)).hom_inv_id
    have he0 : e₀.hom ≫ e₀.inv = 𝟙 _ := e₀.hom_inv_id
    have h1 (j) : a' j ≫ b' j = F.map ((tilde.functor (.of R)).map (a j ≫ b j)) := by
      dsimp [a', b']
      rw [Category.assoc, ← Category.assoc e₀.hom e₀.inv, he0, Category.id_comp, ← F.map_comp]
      congr 1
      rw [Category.assoc, ← Category.assoc tH tI, hti, Category.id_comp]
      exact ((tilde.functor (.of R)).map_comp (a j) (b j)).symm
    have h2 : ∑ j, F.map ((tilde.functor (.of R)).map (a j ≫ b j)) =
        𝟙 (F.obj (tilde (R := .of R) N₀)) := by
      rw [← F.map_sum, ← (tilde.functor (.of R)).map_sum, hab,
        (tilde.functor (.of R)).map_id, F.map_id]; rfl
    exact (Finset.sum_congr rfl fun j _ ↦ h1 j).trans h2
  have hb (j) : b' j ≫ φ = b' j ≫ ψ := by
    let b'' : SheafOfModules.unit X.ringCatSheaf ⟶ F.obj (tilde (R := .of R) N₀) := b' j
    exact (Scheme.Modules.unitHomEquivTop M).injective <| by
      change (Scheme.Modules.unitHomEquivTop M) (b'' ≫ φ) =
        (Scheme.Modules.unitHomEquivTop M) (b'' ≫ ψ)
      rw [Scheme.Modules.unitHomEquivTop_comp, Scheme.Modules.unitHomEquivTop_comp, h]
  calc φ = (∑ j, a' j ≫ b' j) ≫ φ := by rw [hsum, Category.id_comp]
    _ = ∑ j, a' j ≫ (b' j ≫ φ) := by simp only [Preadditive.sum_comp, Category.assoc]
    _ = ∑ j, a' j ≫ (b' j ≫ ψ) := by simp only [hb]
    _ = ψ := by simp only [← Category.assoc, ← Preadditive.sum_comp, hsum, Category.id_comp]

def pullbackSectionsTildeLinear {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (f : X ⟶ Spec (.of R)) [f.IsOver (Spec (.of R))]
    (N₀ : ModuleCat.{u} R) :
    Γ(tilde (R := .of R) N₀, ⊤) →ₗ[R]
      Γ((Scheme.Modules.pullback f).obj (tilde (R := .of R) N₀), ⊤) :=
  let tN : (Spec (.of R)).Modules := tilde (R := .of R) N₀
  { toFun := f.pullbackSectionsLE tN ⊤ ⊤ f.preimage_top.ge
    map_add' := _root_.map_add _
    map_smul' r s := by
      rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
        base_smul_globalSections_eq_baseRingToStructurePresheaf_smul, LinearMap.map_smulₛₗ]
      refine congrArg (· • f.pullbackSectionsLE tN ⊤ ⊤ f.preimage_top.ge s) ?_
      change X.presheaf.map (homOfLE f.preimage_top.ge).op
        (f.app ⊤ (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤) r)) =
        (X.baseRingToStructurePresheaf R).app (op ⊤) r
      rw [app_baseRingToStructurePresheaf, ← CommRingCat.comp_apply,
        ← (X.baseRingToStructurePresheaf R).naturality (homOfLE f.preimage_top.ge).op]
      rfl }

lemma bijective_pullbackSectionsTildeLinear {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (f : X ⟶ Spec (.of R)) [f.IsOver (Spec (.of R))] [IsIso f.appTop]
    (N₀ : ModuleCat.{u} R) [Module.Finite R N₀] [Module.Projective R N₀] :
    Function.Bijective (pullbackSectionsTildeLinear f N₀) := by
  let tN : (Spec (.of R)).Modules := tilde (R := .of R) N₀
  have hbij_unit :
      Function.Bijective (f.pullbackSectionsLE (𝟙_ (Spec (.of R)).Modules) ⊤ ⊤ f.preimage_top.ge) := by
    let e₀ := Scheme.Modules.pullbackObjUnitIso f
    have hcomp : (fun s : Γ(Spec (.of R), ⊤) ↦
        e₀.hom.app ⊤ (f.pullbackSectionsLE (𝟙_ (Spec (.of R)).Modules) ⊤ ⊤ f.preimage_top.ge s)) =
        f.appTop := by
      ext s
      rw [Scheme.Hom.pullbackSectionsLE_top f (𝟙_ (Spec (.of R)).Modules) s]
      have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε f (U := ⊤) s
      simp only [Scheme.Modules.sectionsFunctor_ε] at hε
      exact hε
    have h1 : Function.Bijective (f.appTop : _ → _) := ConcreteCategory.bijective_of_isIso f.appTop
    have h2 : Function.Bijective (e₀.hom.app ⊤ : _ → _) :=
      ConcreteCategory.bijective_of_isIso (e₀.hom.app ⊤)
    rw [← hcomp] at h1
    exact (Function.Bijective.of_comp_iff' h2 _).mp h1
  let e_unit := Equiv.ofBijective _ hbij_unit
  let u_inv := e_unit.symm
  obtain ⟨k, a, b, hab⟩ := finiteProjective_retract N₀
  let F := Scheme.Modules.pullback f
  let U0 : (Spec (.of R)).Modules := 𝟙_ (Spec (.of R)).Modules
  let tH : tilde (R := .of R) (ModuleCat.of R R) ⟶ U0 := (tildeSelf (R := .of R)).hom
  let tI : U0 ⟶ tilde (R := .of R) (ModuleCat.of R R) := (tildeSelf (R := .of R)).inv
  let α (j) : tN ⟶ U0 := tilde.map (R := .of R) (a j) ≫ tH
  let β (j) : U0 ⟶ tN := tI ≫ tilde.map (R := .of R) (b j)
  have hsum : ∑ j, α j ≫ β j = 𝟙 tN := by
    have hti : tH ≫ tI = 𝟙 _ := (tildeSelf (R := .of R)).hom_inv_id
    have h1 (j) : α j ≫ β j = (tilde.functor (.of R)).map (a j ≫ b j) := by
      dsimp [α, β]
      rw [Category.assoc, ← Category.assoc tH tI, hti, Category.id_comp]
      exact ((tilde.functor (.of R)).map_comp (a j) (b j)).symm
    have h2 : ∑ j, (tilde.functor (.of R)).map (a j ≫ b j) = 𝟙 tN := by
      rw [← (tilde.functor (.of R)).map_sum, hab, (tilde.functor (.of R)).map_id]; rfl
    exact (Finset.sum_congr rfl fun j _ ↦ h1 j).trans h2
  let invFun (y : Γ(F.obj tN, ⊤)) : Γ(tN, ⊤) :=
    ∑ j, (β j).app ⊤ (u_inv ((F.map (α j)).app ⊤ y))
  have hleft : Function.LeftInverse invFun (pullbackSectionsTildeLinear f N₀) := fun x ↦ by
    dsimp [invFun, pullbackSectionsTildeLinear]
    have h1 (j) : u_inv ((F.map (α j)).app ⊤ (f.pullbackSectionsLE tN ⊤ ⊤ f.preimage_top.ge x)) =
        (α j).app ⊤ x := by
      rw [Scheme.Hom.pullbackSectionsLE_naturality]
      exact e_unit.symm_apply_apply _
    have h2 (j) : (β j).app ⊤ (u_inv ((F.map (α j)).app ⊤
        (f.pullbackSectionsLE tN ⊤ ⊤ f.preimage_top.ge x))) = (α j ≫ β j).app ⊤ x := by
      rw [h1 j, ← ConcreteCategory.comp_apply ((α j).app ⊤) ((β j).app ⊤),
        ← Scheme.Modules.Hom.comp_app (α j) (β j)]
    refine (Finset.sum_congr rfl fun j _ ↦ h2 j).trans ?_
    rw [← sum_app_top (fun j ↦ α j ≫ β j) x, hsum, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply]
  have hright : Function.RightInverse invFun (pullbackSectionsTildeLinear f N₀) := fun y ↦ by
    dsimp [invFun, pullbackSectionsTildeLinear]
    rw [_root_.map_sum]
    have h1 (j) : f.pullbackSectionsLE tN ⊤ ⊤ f.preimage_top.ge
        ((β j).app ⊤ (u_inv ((F.map (α j)).app ⊤ y))) =
        (F.map (α j ≫ β j)).app ⊤ y := by
      rw [← Scheme.Hom.pullbackSectionsLE_naturality f U0 ⊤ ⊤ f.preimage_top.ge (β j)]
      have he : f.pullbackSectionsLE U0 ⊤ ⊤ f.preimage_top.ge
          (u_inv ((F.map (α j)).app ⊤ y)) = (F.map (α j)).app ⊤ y :=
        e_unit.apply_symm_apply _
      rw [he, ← ConcreteCategory.comp_apply ((F.map (α j)).app ⊤) ((F.map (β j)).app ⊤),
        ← Scheme.Modules.Hom.comp_app (F.map (α j)) (F.map (β j)), ← F.map_comp]
    refine (Finset.sum_congr rfl fun j _ ↦ h1 j).trans ?_
    rw [← sum_app_top (fun j ↦ F.map (α j ≫ β j)) y, ← F.map_sum, hsum, F.map_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact ⟨hleft.injective, hright.surjective⟩

def pullbackSectionsTildeEquiv {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (f : X ⟶ Spec (.of R)) [f.IsOver (Spec (.of R))] [IsIso f.appTop]
    (N₀ : ModuleCat.{u} R) [Module.Finite R N₀] [Module.Projective R N₀] :
    Γ(tilde (R := .of R) N₀, ⊤) ≃ₗ[R]
      Γ((Scheme.Modules.pullback f).obj (tilde (R := .of R) N₀), ⊤) :=
  LinearEquiv.ofBijective _ (bijective_pullbackSectionsTildeLinear f N₀)


lemma isZero_relativeDifferentials_spec (R : Type u) [CommRing R] :
    IsZero ((Spec (.of R)).relativeDifferentials R) := by
  have hz1 : IsZero (tilde (R := .of R) (ModuleCat.of R Ω[R⁄R])) := by
    rw [IsZero.iff_id_eq_zero]
    refine tilde_hom_ext fun m ↦ ?_
    rw [Subsingleton.elim m 0, _root_.map_zero]; exact (_root_.map_zero _).trans (_root_.map_zero _).symm
  exact hz1.of_iso (TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R (.of R))

lemma finite_projective_exteriorPower {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    Module.Finite R (M.exteriorPower n) ∧ Module.Projective R (M.exteriorPower n) := by
  have h1 : Scheme.Modules.isFiniteLocallyFree (Spec (.of R)) (tilde (R := .of R) M) :=
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff (R := .of R) M).mpr ⟨‹_›, ‹_›⟩
  let F : (Spec (.of R)).Modules ⥤ (Spec (.of R)).Modules :=
    SheafOfModules.exteriorPower (Spec (.of R)).sheaf n
  have h2 : Scheme.Modules.isFiniteLocallyFree (Spec (.of R)) (F.obj (tilde (R := .of R) M)) :=
    SheafOfModules.isFiniteLocallyFree_exteriorPower (tilde (R := .of R) M) n h1
  exact (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff
      (R := .of R) (M.exteriorPower n)).mp
    ((Scheme.Modules.isFiniteLocallyFree (Spec (.of R))).prop_of_iso
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := .of R) n M).symm h2)

lemma isIso_appTop_abelian_of_h0 {R : Type u} [CommRing R]
    (A : AbelianScheme (Spec (.of R)))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R)) :
    IsIso A.toOver.hom.appTop := by
  let X := A.toScheme
  let _ : X.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  obtain ⟨eH0⟩ := h0
  let _ : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let eΓ : R ≃ₗ[R] Γ(X, ⊤) :=
    eH0.symm.trans ((Scheme.Modules.cohomologyZeroBaseLinearEquiv R X
      (SheafOfModules.unit X.ringCatSheaf)).trans
      (Scheme.Modules.structureSheafSectionsBaseLinearEquiv R X))
  have hbij1 : Function.Bijective ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom :=
    algebraMap_bijective_of_linearEquiv eΓ
  have heq : (X.baseRingToStructurePresheaf R).app (op ⊤) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appTop := by
    rw [Scheme.baseRingToStructurePresheaf_app_top]
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦
      Scheme.Modules.baseRingToGlobalSections_apply R X r)
  have hcomp : IsIso ((Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appTop) := by
    rw [← heq]; exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij1
  exact IsIso.of_isIso_fac_left (rfl : (Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appTop = _)

def isoLinearEquivTop {R : Type u} [CommRing R] (Y : Scheme.{u})
    [Y.Over (Spec (.of R))] {M N : Y.Modules} (e : M ≅ N) : Γ(M, ⊤) ≃ₗ[R] Γ(N, ⊤) where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  left_inv x := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  right_inv x := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  map_add' := _root_.map_add _
  map_smul' r x := by
    rw [RingHom.id_apply, base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
    exact Scheme.Modules.Hom.app_smul e.hom ((Y.baseRingToStructurePresheaf R).app (op ⊤) r) x


def specΓTopEquiv {R : Type u} [CommRing R] (M : (Spec (.of R)).Modules) :
    ((modulesSpecToSheaf (R := .of R)).obj M).presheaf.obj (op ⊤) ≃ₗ[R] Γ(M, ⊤) where
  toFun x := (x : Γ(M, ⊤))
  invFun x := (x : ((modulesSpecToSheaf (R := .of R)).obj M).presheaf.obj (op ⊤))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
    let y : Γ(M, ⊤) := x
    have h1 : (r • y : Γ(M, ⊤)) = Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r • y :=
      Scheme.Modules.base_smul_globalSections R (Spec (.of R)) M r y
    have h2 : Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r =
        (Scheme.ΓSpecIso (.of R)).inv r := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    rw [RingHom.id_apply]
    erw [h1, h2]; rfl

def tildeToTopEquiv {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    M ≃ₗ[R] Γ(tilde (R := .of R) M, ⊤) :=
  (tilde.isoTop (R := .of R) M).toLinearEquiv.trans (specΓTopEquiv (tilde (R := .of R) M))

end Lib.HilbertModularForms.Geometry.Crystalline
