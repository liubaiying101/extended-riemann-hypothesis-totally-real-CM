module

public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Basic

/-!
# Uniqueness of Rigidified Line-Bundle Isomorphisms and Automatic Descent Cocycle

Uses `TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms` (`globalSectionsAction_bijective`,
`pullback_map_globalSectionsSmul`) to show that whenever `s : T ⟶ Y` induces an injective map on
global sections `Γ(Y, ⊤) → Γ(T, ⊤)`, any two isomorphisms of `RigidifiedLineBundle s` coincide.
As a corollary, rigidified transition isomorphisms automatically satisfy the fpqc descent cocycle
condition.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

/-- If `f : Y ⟶ T` has a section `s` and surjective `f.appTop`, then `s.appTop` is injective. -/
theorem injective_appTop_of_section_of_surjective {T Y : Scheme.{u}} (f : Y ⟶ T) (s : T ⟶ Y)
    (hs : s ≫ f = 𝟙 T) (hf : Function.Surjective f.appTop.hom) :
    Function.Injective s.appTop.hom := by
  intro y₁ y₂ hy
  obtain ⟨x₁, rfl⟩ := hf y₁
  obtain ⟨x₂, rfl⟩ := hf y₂
  have hcomp : f.appTop ≫ s.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hs, Scheme.Hom.id_appTop]
  have h1 := ConcreteCategory.congr_hom hcomp x₁
  have h2 := ConcreteCategory.congr_hom hcomp x₂
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1 h2
  rw [← h1, hy, h2]

/-- Every endomorphism of an invertible sheaf that pulls back to the identity along `s : T ⟶ Y`
with injective `s.appTop` is the identity. -/
theorem eq_id_of_pullback_map_eq_id {T Y : Scheme.{u}} (s : T ⟶ Y)
    (hs : Function.Injective s.appTop.hom) (L : InvertibleSheaf Y) (φ : L.obj ⟶ L.obj)
    (hφ : (Scheme.Modules.pullback s).map φ = 𝟙 _) : φ = 𝟙 L.obj := by
  obtain ⟨r, hr, -⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq L.obj φ
  have hr1 : ((Scheme.Modules.pullback s).obj L.obj).globalSectionsSmul (s.appTop r) =
      ((Scheme.Modules.pullback s).obj L.obj).globalSectionsSmul 1 := by
    rw [← Scheme.Modules.pullback_map_globalSectionsSmul, hr, hφ,
      Scheme.Modules.globalSectionsSmul_one]
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T
      ((Scheme.Modules.pullback s).obj L.obj) :=
    ((InvertibleSheaf.pullback s).obj L).property
  have hs_eq : s.appTop r = 1 :=
    Scheme.Modules.globalSectionsSmul_injective ((Scheme.Modules.pullback s).obj L.obj) hr1
  have hr_eq : r = 1 := hs (hs_eq.trans (map_one s.appTop.hom).symm)
  rw [← hr, hr_eq, Scheme.Modules.globalSectionsSmul_one]

/-- **Uniqueness of rigidified line-bundle isomorphisms**: when `s.appTop` is injective, two
isomorphisms between `RigidifiedLineBundle s` commuting with the rigidifications are equal. -/
theorem rigidifiedLineBundle_iso_unique_of_injective_appTop {T Y : Scheme.{u}} (s : T ⟶ Y)
    (hs : Function.Injective s.appTop.hom) (L₁ L₂ : RigidifiedLineBundle s)
    (e₁ e₂ : L₁.lineBundle.obj ≅ L₂.lineBundle.obj)
    (he₁ : (Scheme.Modules.pullback s).map e₁.hom ≫ L₂.rigidification.hom = L₁.rigidification.hom)
    (he₂ : (Scheme.Modules.pullback s).map e₂.hom ≫ L₂.rigidification.hom = L₁.rigidification.hom) :
    e₁ = e₂ := by
  have hpull : (Scheme.Modules.pullback s).map (e₁.hom ≫ e₂.inv) ≫ L₁.rigidification.hom =
      𝟙 _ ≫ L₁.rigidification.hom := by
    rw [Functor.map_comp, Category.assoc, Category.id_comp]
    have hinv : (Scheme.Modules.pullback s).map e₂.inv ≫ L₁.rigidification.hom =
        L₂.rigidification.hom := by
      rw [← he₂, ← Category.assoc, ← Functor.map_comp, e₂.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hinv, he₁]
  have hid : e₁.hom ≫ e₂.inv = 𝟙 L₁.lineBundle.obj :=
    eq_id_of_pullback_map_eq_id s hs L₁.lineBundle (e₁.hom ≫ e₂.inv)
      ((cancel_mono L₁.rigidification.hom).mp hpull)
  exact Iso.ext ((Iso.comp_inv_eq e₂).mp hid |>.trans (Category.id_comp _))

/-- **Automatic cocycle condition for rigidified line bundles**: if three rigidified bundles over a
triple overlap have rigidified transition isomorphisms `φ₁₂`, `φ₂₃`, `φ₁₃`, then `φ₁₂ ≫ φ₂₃ = φ₁₃`
automatically as soon as the section induces an injection on global sections. -/
theorem rigidified_cocycle_of_injective_appTop {T Y : Scheme.{u}} (s : T ⟶ Y)
    (hs : Function.Injective s.appTop.hom) (L₁ L₂ L₃ : RigidifiedLineBundle s)
    (φ₁₂ : L₁.lineBundle.obj ≅ L₂.lineBundle.obj)
    (φ₂₃ : L₂.lineBundle.obj ≅ L₃.lineBundle.obj)
    (φ₁₃ : L₁.lineBundle.obj ≅ L₃.lineBundle.obj)
    (h₁₂ : (Scheme.Modules.pullback s).map φ₁₂.hom ≫ L₂.rigidification.hom = L₁.rigidification.hom)
    (h₂₃ : (Scheme.Modules.pullback s).map φ₂₃.hom ≫ L₃.rigidification.hom = L₂.rigidification.hom)
    (h₁₃ : (Scheme.Modules.pullback s).map φ₁₃.hom ≫ L₃.rigidification.hom = L₁.rigidification.hom) :
    φ₁₂ ≪≫ φ₂₃ = φ₁₃ :=
  rigidifiedLineBundle_iso_unique_of_injective_appTop s hs L₁ L₃ (φ₁₂ ≪≫ φ₂₃) φ₁₃
    (by simp [h₂₃, h₁₂]) h₁₃

end Lib.HilbertModularForms.Geometry.Engine
