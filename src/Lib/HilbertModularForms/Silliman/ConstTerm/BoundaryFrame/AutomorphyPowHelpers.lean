module

public import Lib.HilbertModularForms.Analytic.Components
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeWeightLiftO
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.GlobalHodgePullback
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitGroup
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Automorphy Power, Diamond-of-Components, and Monoidal Tensor Helpers

1. `automorphyFactor_natCast_eq_pow` & `automorphyFactor_one_ne_zero`.
2. `ofComponents_diamond_eq_of_component_slash`: reduces `diamond 𝔫 𝔞 (ofComponents P k 𝔫 f₁) =
   ofComponents P k 𝔫 f₂` to pointwise componentwise slash compatibility.
3. `monoidalTensorPowIso_natural_hom`, `monoidalTensorPowIso_natIso_inv`, `unitEndPowSpec`,
   `tensorPowUnitIso_conj_smul`, `fromUnitSpecℂ_unitEndPowSpec`.
4. `pullbackSections_top_naturality`, `pullbackSections_top_comp`, `pullbackSections_top_comp_hom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section AutomorphyAndDiamond

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `automorphyFactor (k : ℤ) γ z = (automorphyFactor 1 γ z) ^ k` for all `k : ℕ`. -/
lemma automorphyFactor_natCast_eq_pow (k : ℕ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    automorphyFactor (k : ℤ) γ z = (automorphyFactor 1 γ z) ^ k := by
  dsimp only [automorphyFactor, detNormFactor]
  rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast _ k,
    ← Real.rpow_mul (abs_nonneg _), ← Finset.prod_pow]
  congr 1
  · congr 1; push_cast; ring_nf
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [zpow_neg_one, zpow_neg, zpow_natCast, inv_pow]

/-- `automorphyFactor 1 γ z ≠ 0` for any `γ : GL (Fin 2) F` and `z ∈ ℍ^F`. -/
lemma automorphyFactor_one_ne_zero (γ : GL (Fin 2) F)
    (z : HilbertHalfSpace F) : automorphyFactor 1 γ z ≠ 0 := by
  dsimp only [automorphyFactor, detNormFactor]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)
  · have hnorm : (Algebra.norm ℚ (γ.det : F) : ℝ) ≠ 0 := by
      have h0 : Algebra.norm ℚ (γ.det : F) ≠ 0 :=
        (Algebra.norm_ne_zero_iff_of_basis (Module.Free.chooseBasis ℚ F)).mpr γ.det.ne_zero
      exact_mod_cast h0
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hnorm) _).ne'
  · rw [zpow_neg_one]
    exact inv_ne_zero (UpperHalfPlane.denom_ne_zero (toGLReal w γ) (z w))

/-- Reduces `diamond 𝔫 𝔞 (ofComponents P k 𝔫 f₁) = ofComponents P k 𝔫 f₂` for `Gamma P 𝔫`-invariant
component tuples `f₁, f₂` to a single componentwise slash relation per narrow class `c`. -/
theorem ofComponents_diamond_eq_of_component_slash (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) {f₁ f₂ : NarrowClassGroup F → HilbertHalfSpace F → ℂ}
    (hinv₁ : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (f₁ c) = f₁ c)
    (hinv₂ : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (f₂ c) = f₂ c)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (hcomp : ∀ c : NarrowClassGroup F,
      ∃ (c' : NarrowClassGroup F) (γ : GL (Fin 2) F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
        γ ∈ GL2Plus F ∧ u ∈ K1 𝔫 ∧
        componentRep P c * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb γ * componentRep P c' * u ∧
        slash k γ⁻¹ (f₁ c') = f₂ c) :
    diamond 𝔫 𝔞 (ofComponents P k 𝔫 f₁) = ofComponents P k 𝔫 f₂ := by
  ext z g
  obtain ⟨hγ₀, hu₀, hg⟩ := componentDecomp_spec P 𝔫 g
  set c := (componentDecomp P 𝔫 g).1
  set γ₀ := (componentDecomp P 𝔫 g).2.1
  set u₀ := (componentDecomp P 𝔫 g).2.2
  obtain ⟨c', γ, u, hγ, hu, hrep, hslash⟩ := hcomp c
  have hmul : g * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb (γ₀ * γ) * componentRep P c' * (u * u₀) := by
    calc g * scalarGL (primeToIdele 𝔫 𝔞)
        = diagEmb γ₀ * componentRep P c * u₀ * scalarGL (primeToIdele 𝔫 𝔞) := by rw [hg]
      _ = diagEmb γ₀ * (componentRep P c * scalarGL (primeToIdele 𝔫 𝔞)) * u₀ := by
          rw [mul_assoc, mul_assoc, scalarGL_comm (primeToIdele 𝔫 𝔞) u₀]; simp only [mul_assoc]
      _ = diagEmb γ₀ * (diagEmb γ * componentRep P c' * u) * u₀ := by rw [hrep]
      _ = diagEmb (γ₀ * γ) * componentRep P c' * (u * u₀) := by
          rw [map_mul]; simp only [mul_assoc]
  change ofComponents P k 𝔫 f₁ z (g * scalarGL (primeToIdele 𝔫 𝔞)) = ofComponents P k 𝔫 f₂ z g
  rw [ofComponents_eq_of_eq_mul P hinv₁ (mul_mem hγ₀ hγ) (mul_mem hu hu₀) hmul z,
    mul_inv_rev, slash_mul k (inv_mem hγ) (inv_mem hγ₀), hslash,
    ofComponents_eq_of_eq_mul P hinv₂ hγ₀ hu₀ hg z]

end AutomorphyAndDiamond

section MonoidalTensorPowHelpers

lemma monoidalTensorPowIso_natural_hom {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {L K : C} (φ : L ⟶ K) (k : ℕ) :
    F.map (TauCeti.tensorPowMap φ k) ≫ (monoidalTensorPowIso F K k).hom =
      (monoidalTensorPowIso F L k).hom ≫ TauCeti.tensorPowMap (F.map φ) k := by
  induction k with
  | zero =>
    simp only [monoidalTensorPowIso, Iso.symm_hom, TauCeti.tensorPowMap_zero, Category.comp_id]
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  | succ k ih =>
    simp only [monoidalTensorPowIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      TauCeti.tensorPowMap_succ, tensorIso_hom, Iso.refl_hom]
    have h1 : F.map (φ ⊗ₘ TauCeti.tensorPowMap φ k) ≫
        Functor.OplaxMonoidal.δ F K (TauCeti.tensorPow K k) =
        Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L k) ≫
          (F.map φ ⊗ₘ F.map (TauCeti.tensorPowMap φ k)) :=
      (Functor.OplaxMonoidal.δ_natural F φ (TauCeti.tensorPowMap φ k)).symm
    rw [reassoc_of% h1, tensorHom_comp_tensorHom, Category.comp_id, ih]
    nth_rw 1 [← Category.id_comp (F.map φ)]
    rw [← tensorHom_comp_tensorHom, Category.assoc]

lemma monoidalTensorPowIso_natIso_inv {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (α : F ≅ G) [NatTrans.IsMonoidal α.hom] (L : C) (k : ℕ) :
    α.inv.app (TauCeti.tensorPow L k) ≫ (monoidalTensorPowIso F L k).hom =
      (monoidalTensorPowIso G L k).hom ≫ (TauCeti.tensorPowMapIso ((α.app L).symm) k).hom := by
  have h := monoidalTensorPowIso_natIso α L k
  rw [← cancel_epi (α.hom.app (TauCeti.tensorPow L k)), Iso.hom_inv_id_app_assoc, reassoc_of% h]
  simp only [TauCeti.tensorPowMapIso_hom, ← TauCeti.tensorPowMap_comp, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Iso.hom_inv_id_app]
  erw [TauCeti.tensorPowMap_id, Category.comp_id]

def unitEndPowSpec (c : ℂ) :
    ℕ → (𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
  | 0 => 𝟙 _
  | k + 1 =>
    ObjectProperty.homMk
        ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)) ≫
      unitEndPowSpec c k

lemma tensorPowUnitIso_conj_smul (c : ℂ) (k : ℕ) :
    let φ : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
      ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c))
    TauCeti.tensorPowMap φ k ≫ (TauCeti.tensorPowUnitIso k).hom =
      (TauCeti.tensorPowUnitIso k).hom ≫ unitEndPowSpec c k := by
  intro φ
  induction k with
  | zero =>
    simp only [TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_zero, Iso.refl_hom,
      unitEndPowSpec, Category.comp_id]
  | succ k ih =>
    rw [TauCeti.tensorPowMap_succ, TauCeti.tensorPowUnitIso_succ_hom, unitEndPowSpec,
      MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc]
    have hL := leftUnitor_naturality (TauCeti.tensorPowMap φ k)
    have hR : (λ_ (TauCeti.tensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k)).hom ≫
          (TauCeti.tensorPowUnitIso k).hom =
        𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ◁ (TauCeti.tensorPowUnitIso k).hom ≫ (λ_ _).hom :=
      (leftUnitor_naturality (TauCeti.tensorPowUnitIso k).hom).symm
    have hunit : (φ ▷ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) ≫ (λ_ _).hom = (λ_ _).hom ≫ φ := by
      rw [unitors_equal, rightUnitor_naturality]
    calc (φ ▷ _) ≫ (_ ◁ TauCeti.tensorPowMap φ k) ≫ (λ_ _).hom ≫ (TauCeti.tensorPowUnitIso k).hom
        = (φ ▷ _) ≫ (λ_ _).hom ≫ TauCeti.tensorPowMap φ k ≫ (TauCeti.tensorPowUnitIso k).hom := by
          simp only [reassoc_of% hL]
      _ = ((φ ▷ _) ≫ (λ_ _).hom ≫ (TauCeti.tensorPowUnitIso k).hom) ≫ unitEndPowSpec c k := by
          rw [ih, Category.assoc, Category.assoc]
      _ = ((φ ▷ _) ≫ (_ ◁ (TauCeti.tensorPowUnitIso k).hom) ≫ (λ_ _).hom) ≫ unitEndPowSpec c k := by
          rw [hR]
      _ = ((_ ◁ (TauCeti.tensorPowUnitIso k).hom) ≫ (φ ▷ _) ≫ (λ_ _).hom) ≫ unitEndPowSpec c k := by
          rw [← Category.assoc (φ ▷ _), ← whisker_exchange]; simp only [Category.assoc]
      _ = ((_ ◁ (TauCeti.tensorPowUnitIso k).hom) ≫ (λ_ _).hom ≫ φ) ≫ unitEndPowSpec c k := by
          rw [hunit]
      _ = ((λ_ _).hom ≫ (TauCeti.tensorPowUnitIso k).hom) ≫ φ ≫ unitEndPowSpec c k := by
          rw [← Category.assoc (_ ◁ _), ← hR]; simp only [Category.assoc]

lemma fromUnitSpecℂ_unitEndPowSpec (c : ℂ) (k : ℕ) (x : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) :
    fromUnitSpecℂ ((unitEndPowSpec c k).hom.app ⊤ x) = c ^ k * fromUnitSpecℂ x := by
  induction k generalizing x with
  | zero => simp [unitEndPowSpec, Scheme.Modules.Hom.id_app]
  | succ k ih =>
    change fromUnitSpecℂ ((((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)) ≫
        (unitEndPowSpec c k).hom).app ⊤ x) = _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ih, pow_succ', mul_assoc,
      mul_left_comm]
    congr 1
    rw [Scheme.Modules.globalSectionsSmul_app]
    have hmap : ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom (toSpecℂ ⊤ c) =
        toSpecℂ ⊤ c := by
      rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id,
        (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
    change fromUnitSpecℂ ((((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
        (toSpecℂ ⊤ c)) • x) = _
    rw [hmap, fromUnitSpecℂ_toSpecℂ_smul]

end MonoidalTensorPowHelpers

section PullbackSectionsTop

lemma pullbackSections_top_naturality {X Y : Scheme.{0}} (g : Y ⟶ X) {M N : X.Modules}
    (f : M ⟶ N) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback g).map f).app ⊤ (g.pullbackSections M ⊤ s) =
      g.pullbackSections N ⊤ (f.app ⊤ s) :=
  Scheme.Hom.pullbackSections_naturality g M ⊤ f s

lemma pullbackSections_top_comp {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (M : X.Modules)
    (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤ ((f ≫ g).pullbackSections M ⊤ s) =
      f.pullbackSections ((Scheme.Modules.pullback g).obj M) ⊤ (g.pullbackSections M ⊤ s) :=
  Scheme.Hom.pullbackSections_comp g M ⊤ f s

lemma pullbackSections_top_comp_hom {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (M : X.Modules)
    (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤
        (f.pullbackSections ((Scheme.Modules.pullback g).obj M) ⊤ (g.pullbackSections M ⊤ s)) =
      (f ≫ g).pullbackSections M ⊤ s := by
  rw [← pullbackSections_top_comp f g M s]
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ : (Scheme.Modules.pullback (f ≫ g)).obj M ⟶
        (Scheme.Modules.pullback (f ≫ g)).obj M ↦ φ.app ⊤)
      ((Scheme.Modules.pullbackComp f g).inv_hom_id_app M)) _

end PullbackSectionsTop

section LinearizationTensorPowHom

/-- Weight-1 `InvertibleSheaf` morphism underlying `linω.β g`. -/
def linωInvHom {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (linω : SheafLinearization σU ω.obj) (g : G) :
    (InvertibleSheaf.pullback (σU g⁻¹).asIso.hom).obj ω ⟶ ω :=
  ObjectProperty.homMk
    (eqToHom (InvertibleSheaf.pullback_obj_obj (σU g⁻¹).asIso.hom ω) ≫ linω.β g)

lemma linω_tensorPow_β_eq {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (linω : SheafLinearization σU ω.obj) (g : G) (k : ℕ) :
    (linω.tensorPow k).β g =
      eqToHom (InvertibleSheaf.pullback_obj_obj (σU g⁻¹).asIso.hom (TauCeti.tensorPow ω k)).symm ≫
        ((monoidalTensorPowIso (InvertibleSheaf.pullback (σU g⁻¹).asIso.hom) ω k).hom ≫
          TauCeti.tensorPowMap (linωInvHom linω g) k).hom := by
  induction k with
  | zero =>
    simp only [SheafLinearization.tensorPow, SheafLinearization.unit, monoidalTensorPowIso,
      Iso.symm_hom, Functor.Monoidal.εIso_inv, TauCeti.tensorPowMap_zero, Category.comp_id,
      InvertibleSheaf.pullback_η_hom]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  | succ k ih =>
    let t := (σU g⁻¹).asIso.hom
    let F := InvertibleSheaf.pullback t
    rw [TauCeti.tensorPowMap_succ]
    dsimp only [SheafLinearization.tensorPow, SheafLinearization.tensor, monoidalTensorPowIso,
      Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
    rw [Functor.Monoidal.μIso_inv, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_δ_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [ih]
    change linω.β g ⊗ₘ (eqToHom _ ≫ ((monoidalTensorPowIso F ω k).hom ≫
        TauCeti.tensorPowMap (linωInvHom linω g) k).hom) =
      (eqToHom (InvertibleSheaf.pullback_obj_obj t ω).symm ⊗ₘ
          eqToHom (InvertibleSheaf.pullback_obj_obj t (TauCeti.tensorPow ω k)).symm) ≫
        (𝟙 (F.obj ω).obj ⊗ₘ (monoidalTensorPowIso F ω k).hom.hom) ≫
          ((linωInvHom linω g).hom ⊗ₘ (TauCeti.tensorPowMap (linωInvHom linω g) k).hom)
    rw [← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id,
      tensorHom_comp_tensorHom]
    congr 1

end LinearizationTensorPowHom

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
