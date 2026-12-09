module

public import Lib.HilbertModularForms.Silliman.IsotypicAlgebra
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Sheaf `ψ`-Isotypic Subsheaves and Stalk-Completion Epimorphism Criterion

Sheaf-theoretic layer for Silliman's equivariant surjectivity (`Sil24 Prop 8.2`):
- `epi_of_surjective_stalkₗ`: converse of `Hom.stalkₗ_surjective_of_epi`.
- `isotypicSheaf G ψ ℰ ρ`: iterated-kernel construction of the `ψ`-isotypic subsheaf `ℰ^ψ` on a
  scheme `Y`, preserving quasi-coherence and (on locally Noetherian `Y`) finite type.
- `isotypicSheafSectionsEquiv`: `Γ(ℰ^ψ, U) ≃ₗ[Γ(Y, U)] Γ(ℰ, U)^{ψ|_U}` for every open `U`.
- `epi_isotypicSheafMap_of_stalk_completion`: surjectivity of completed stalk maps on `ψ_y`-isotypic
  submodules (e.g. from `G`-equivariant splittings) implies `Epi (ℰ^ψ ⟶ 𝒬^ψ)` without inverting
  `|G|` or `2`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Scheme.Modules Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman

universe u

variable {Y : Scheme.{u}} {G : Type*} [Monoid G]

/-- Converse of `Hom.stalkₗ_surjective_of_epi`: surjectivity on every stalk implies `Epi`. -/
theorem epi_of_surjective_stalkₗ {M N : Y.Modules} (φ : M ⟶ N)
    (h : ∀ y : Y, Function.Surjective (φ.stalkₗ y)) : Epi φ := by
  have hloc : TopCat.Presheaf.IsLocallySurjective
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf Y).map φ).hom := by
    rw [TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf_map_hom]
    exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr fun y ↦ by
      have hy := h y; rw [Hom.coe_stalkₗ] at hy; exact hy
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf Y).epi_of_epi_map
    ((TopCat.Sheaf.isLocallySurjective_iff_epi _).mp hloc)

/-- A sheaf morphism `φ : ℰ ⟶ 𝒬` is `G`-equivariant with respect to `ρℰ, ρ𝒬 : G →* End`. -/
def SheafEquivariant {ℰ 𝒬 : Y.Modules} (ρℰ : G →* End ℰ) (ρ𝒬 : G →* End 𝒬) (φ : ℰ ⟶ 𝒬) : Prop :=
  ∀ g : G, (ρℰ g).asHom ≫ φ = φ ≫ (ρ𝒬 g).asHom

/-- The `Γ(Y, U)`-linear `G`-action on `Γ(ℰ, U)` induced by `ρ : G →* End ℰ`. -/
noncomputable def sectionsAction (U : Y.Opens) {ℰ : Y.Modules} (ρ : G →* End ℰ) :
    G →* Module.End Γ(Y, U) Γ(ℰ, U) where
  toFun g := ((sectionsFunctor U).map (ρ g).asHom).hom
  map_one' := by rw [map_one, End.one_asHom, CategoryTheory.Functor.map_id]; rfl
  map_mul' g h := by
    rw [map_mul, End.mul_asHom, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]; rfl

/-- The `𝒪_{Y, y}`-linear `G`-action on the stalk `ℰ_y` induced by `ρ : G →* End ℰ`. -/
noncomputable def stalkAction (y : Y) {ℰ : Y.Modules} (ρ : G →* End ℰ) :
    G →* Module.End (Y.presheaf.stalk y) (ℰ.presheaf.stalk y) where
  toFun g := (ρ g).asHom.stalkₗ y
  map_one' := by rw [map_one, End.one_asHom]; exact Hom.stalkₗ_id y
  map_mul' g h := by rw [map_mul, End.mul_asHom, Hom.stalkₗ_comp]; rfl

/-- Tensoring a `G`-action on `ℰ` on the left with a sheaf `E` (trivial `G`-action on `E`). -/
noncomputable def tensorLeftAction (E : Y.Modules) {ℰ : Y.Modules} (ρ : G →* End ℰ) :
    G →* End (E ⊗ ℰ) where
  toFun g := End.of ((tensorLeft E).map (ρ g).asHom)
  map_one' := by
    apply End.ext
    change (tensorLeft E).map (ρ 1).asHom = 𝟙 (E ⊗ ℰ)
    rw [map_one, End.one_asHom, CategoryTheory.Functor.map_id]; rfl
  map_mul' g h := by
    apply End.ext
    change (tensorLeft E).map (ρ (g * h)).asHom =
      (tensorLeft E).map (ρ h).asHom ≫ (tensorLeft E).map (ρ g).asHom
    rw [map_mul, End.mul_asHom, CategoryTheory.Functor.map_comp]

lemma sections_isEquivariant (U : Y.Opens) {ℰ 𝒬 : Y.Modules} {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬}
    {φ : ℰ ⟶ 𝒬} (hφ : SheafEquivariant ρℰ ρ𝒬 φ) :
    IsEquivariant (sectionsAction U ρℰ) (sectionsAction U ρ𝒬) (((sectionsFunctor U).map φ).hom) :=
  fun g ↦ by
    change ((sectionsFunctor U).map φ).hom ∘ₗ ((sectionsFunctor U).map (ρℰ g).asHom).hom =
      ((sectionsFunctor U).map (ρ𝒬 g).asHom).hom ∘ₗ ((sectionsFunctor U).map φ).hom
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, hφ g]

lemma stalk_isEquivariant (y : Y) {ℰ 𝒬 : Y.Modules} {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬}
    {φ : ℰ ⟶ 𝒬} (hφ : SheafEquivariant ρℰ ρ𝒬 φ) :
    IsEquivariant (stalkAction y ρℰ) (stalkAction y ρ𝒬) (φ.stalkₗ y) := fun g ↦ by
  change φ.stalkₗ y ∘ₗ (ρℰ g).asHom.stalkₗ y = (ρ𝒬 g).asHom.stalkₗ y ∘ₗ φ.stalkₗ y
  rw [← Hom.stalkₗ_comp, ← Hom.stalkₗ_comp, hφ g]

lemma tensorLeft_sheafEquivariant (E : Y.Modules) {ℰ 𝒬 : Y.Modules} {ρℰ : G →* End ℰ}
    {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬} (hφ : SheafEquivariant ρℰ ρ𝒬 φ) :
    SheafEquivariant (tensorLeftAction E ρℰ) (tensorLeftAction E ρ𝒬) ((tensorLeft E).map φ) :=
  fun g ↦ by
    change (tensorLeft E).map (ρℰ g).asHom ≫ (tensorLeft E).map φ =
      (tensorLeft E).map φ ≫ (tensorLeft E).map (ρ𝒬 g).asHom
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hφ g]

/-- Restriction of a character `ψ : G →* Γ(Y, ⊤)ˣ` to an open `U`. -/
noncomputable def restrictChar (ψ : G →* Γ(Y, ⊤)ˣ) (U : Y.Opens) : G →* Γ(Y, U)ˣ :=
  (Units.map (Y.presheaf.map U.leTop.op).hom.toMonoidHom).comp ψ

/-- Restriction of a character `ψ : G →* Γ(Y, ⊤)ˣ` to the stalk `𝒪_{Y, y}`. -/
noncomputable def stalkChar (ψ : G →* Γ(Y, ⊤)ˣ) (y : Y) : G →* (Y.presheaf.stalk y)ˣ :=
  (Units.map (Y.presheaf.germ ⊤ y (Opens.mem_top y)).hom.toMonoidHom).comp ψ

/-- Canonical ring map `Γ(Y, ⊤) →+* Ô_{Y,y}` from global sections to the completed stalk. -/
noncomputable def globalToCompletedStalk (Y : Scheme.{u}) (y : Y) : Γ(Y, ⊤) →+*
    AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y) :=
  (algebraMap (Y.presheaf.stalk y) _).comp (Y.presheaf.germ ⊤ y (Opens.mem_top y)).hom

lemma globalToCompletedStalk_comp_char (ψ : G →* Γ(Y, ⊤)ˣ) (y : Y) :
    (Units.map (globalToCompletedStalk Y y).toMonoidHom).comp ψ =
      (Units.map (algebraMap (Y.presheaf.stalk y) (AdicCompletion
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y)) : _ →* _)).comp
        (stalkChar ψ y) := by ext g; rfl

/-- Iterated-kernel construction of the `ψ`-isotypic subsheaf along a list `l : List G`. -/
noncomputable def isotypicSubsheafAux (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules) (ρ : G →* End ℰ) :
    List G → Σ K : Y.Modules, K ⟶ ℰ
  | [] => ⟨ℰ, 𝟙 ℰ⟩
  | g :: l =>
      let prev := isotypicSubsheafAux ψ ℰ ρ l
      ⟨kernel (prev.2 ≫ ((ρ g).asHom - ℰ.globalSectionsSmul (ψ g : Γ(Y, ⊤)))),
        kernel.ι _ ≫ prev.2⟩

lemma isotypicSubsheafAux_mono (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules) (ρ : G →* End ℰ) :
    ∀ l : List G, Mono (isotypicSubsheafAux ψ ℰ ρ l).2
  | [] => by dsimp [isotypicSubsheafAux]; infer_instance
  | g :: l => by
      have := isotypicSubsheafAux_mono ψ ℰ ρ l
      dsimp [isotypicSubsheafAux]; exact mono_comp _ _

lemma isotypicSubsheafAux_isQuasicoherent (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules)
    [ℰ.IsQuasicoherent] (ρ : G →* End ℰ) :
    ∀ l : List G, (isotypicSubsheafAux ψ ℰ ρ l).1.IsQuasicoherent
  | [] => by dsimp [isotypicSubsheafAux]; infer_instance
  | g :: l => by
      have := isotypicSubsheafAux_isQuasicoherent ψ ℰ ρ l
      dsimp [isotypicSubsheafAux]; exact Scheme.Modules.isQuasicoherent_kernel _

lemma isotypicSubsheafAux_mem_range_app (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules)
    (ρ : G →* End ℰ) (U : Y.Opens) :
    ∀ (l : List G) (s : Γ(ℰ, U)),
      (∃ x : Γ((isotypicSubsheafAux ψ ℰ ρ l).1, U), (isotypicSubsheafAux ψ ℰ ρ l).2.app U x = s) ↔
        ∀ g ∈ l, (ρ g).asHom.app U s = Y.presheaf.map U.leTop.op (ψ g : Γ(Y, ⊤)) • s
  | [], s => ⟨fun _ _ h ↦ (List.not_mem_nil h).elim, fun _ ↦ ⟨s, rfl⟩⟩
  | g :: l, s => by
      let prev := isotypicSubsheafAux ψ ℰ ρ l
      let d : ℰ ⟶ ℰ := (ρ g).asHom - ℰ.globalSectionsSmul (ψ g : Γ(Y, ⊤))
      let f : prev.1 ⟶ ℰ := prev.2 ≫ d
      let T := sectionsFunctor U
      have : PreservesFiniteLimits T := inferInstance
      have : T.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
      let K : ShortComplex Y.Modules := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
      have hK : (K.map T).Exact :=
        (ShortComplex.exact_of_f_is_kernel K (kernelIsKernel f)).map_of_mono_of_preservesKernel T
          (inferInstanceAs (Mono (kernel.ι f))) inferInstance
      have hex := (ShortComplex.moduleCat_exact_iff (K.map T)).mp hK
      have ih := isotypicSubsheafAux_mem_range_app ψ ℰ ρ U l s
      have hd_app : ∀ t : Γ(ℰ, U), d.app U t = 0 ↔
          (ρ g).asHom.app U t = Y.presheaf.map U.leTop.op (ψ g : Γ(Y, ⊤)) • t := fun t ↦ by
        change (ρ g).asHom.app U t - (ℰ.globalSectionsSmul (ψ g : Γ(Y, ⊤))).app U t = 0 ↔ _
        rw [globalSectionsSmul_app]; exact sub_eq_zero
      constructor
      · rintro ⟨x, rfl⟩ h hh
        rcases List.mem_cons.mp hh with rfl | hl
        · refine (hd_app _).mp ?_
          have h0 := ConcreteCategory.congr_hom (congrArg (Hom.app · U) (kernel.condition f)) x
          rw [Hom.comp_app, Hom.comp_app, Hom.zero_app] at h0
          exact h0
        · exact ih.mp ⟨(kernel.ι f).app U x, rfl⟩ h hl
      · intro hs
        obtain ⟨z, hz⟩ := ih.mpr fun h hl ↦ hs h (List.mem_cons_of_mem g hl)
        have hfz : (K.map T).g z = 0 := by
          change f.app U z = 0
          rw [Hom.comp_app, ConcreteCategory.comp_apply, hz]
          exact (hd_app s).mpr (hs g List.mem_cons_self)
        obtain ⟨x, hx⟩ := hex z hfz
        exact ⟨x, (congrArg (prev.2.app U) hx).trans hz⟩

/-- Functorial lift of a `G`-equivariant morphism on `isotypicSubsheafAux`. -/
noncomputable def isotypicSubsheafAuxMap (ψ : G →* Γ(Y, ⊤)ˣ) {ℰ 𝒬 : Y.Modules}
    {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬} (hφ : SheafEquivariant ρℰ ρ𝒬 φ) :
    ∀ l : List G,
      { m : (isotypicSubsheafAux ψ ℰ ρℰ l).1 ⟶ (isotypicSubsheafAux ψ 𝒬 ρ𝒬 l).1 //
        m ≫ (isotypicSubsheafAux ψ 𝒬 ρ𝒬 l).2 = (isotypicSubsheafAux ψ ℰ ρℰ l).2 ≫ φ }
  | [] => ⟨φ, by simp [isotypicSubsheafAux]⟩
  | g :: l =>
      let prev := isotypicSubsheafAuxMap ψ hφ l
      have hsq : prev.1 ≫ ((isotypicSubsheafAux ψ 𝒬 ρ𝒬 l).2 ≫
            ((ρ𝒬 g).asHom - 𝒬.globalSectionsSmul (ψ g : Γ(Y, ⊤)))) =
          ((isotypicSubsheafAux ψ ℰ ρℰ l).2 ≫
            ((ρℰ g).asHom - ℰ.globalSectionsSmul (ψ g : Γ(Y, ⊤)))) ≫ φ := by
        rw [← Category.assoc, prev.2, Preadditive.comp_sub, Preadditive.comp_sub,
          Category.assoc, Category.assoc, ← hφ g, ← globalSectionsSmul_naturality φ,
          ← Category.assoc, ← Category.assoc, ← Preadditive.sub_comp]
      let m := kernel.lift _ (kernel.ι _ ≫ prev.1) (by
        rw [Category.assoc, hsq, ← Category.assoc, kernel.condition, zero_comp])
      ⟨m, by
        dsimp [isotypicSubsheafAux, m]
        rw [← Category.assoc, kernel.lift_ι, Category.assoc, prev.2, ← Category.assoc]⟩

section FiniteG

variable [Finite G]

/-- The `ψ`-isotypic subsheaf `ℰ^ψ` of a `G`-equivariant `𝒪_Y`-module `ℰ` (for finite `G`). -/
noncomputable def isotypicSheaf (G : Type*) [Monoid G] [Finite G] (ψ : G →* Γ(Y, ⊤)ˣ)
    (ℰ : Y.Modules) (ρ : G →* End ℰ) : Y.Modules :=
  (isotypicSubsheafAux ψ ℰ ρ (@Finset.univ G (Fintype.ofFinite G)).toList).1

/-- The canonical monomorphism `ℰ^ψ ↪ ℰ`. -/
noncomputable def isotypicSheafIncl (G : Type*) [Monoid G] [Finite G] (ψ : G →* Γ(Y, ⊤)ˣ)
    (ℰ : Y.Modules) (ρ : G →* End ℰ) : isotypicSheaf G ψ ℰ ρ ⟶ ℰ :=
  (isotypicSubsheafAux ψ ℰ ρ (@Finset.univ G (Fintype.ofFinite G)).toList).2

instance mono_isotypicSheafIncl (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules) (ρ : G →* End ℰ) :
    Mono (isotypicSheafIncl G ψ ℰ ρ) := isotypicSubsheafAux_mono ψ ℰ ρ _

instance isQuasicoherent_isotypicSheaf (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules) [ℰ.IsQuasicoherent]
    (ρ : G →* End ℰ) : (isotypicSheaf G ψ ℰ ρ).IsQuasicoherent :=
  isotypicSubsheafAux_isQuasicoherent ψ ℰ ρ _

/-- Functorial map `ℰ^ψ ⟶ 𝒬^ψ` induced by a `G`-equivariant morphism `φ : ℰ ⟶ 𝒬`. -/
noncomputable def isotypicSheafMap (G : Type*) [Monoid G] [Finite G] (ψ : G →* Γ(Y, ⊤)ˣ)
    {ℰ 𝒬 : Y.Modules} {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬}
    (hφ : SheafEquivariant ρℰ ρ𝒬 φ) :
    isotypicSheaf G ψ ℰ ρℰ ⟶ isotypicSheaf G ψ 𝒬 ρ𝒬 :=
  (isotypicSubsheafAuxMap ψ hφ (@Finset.univ G (Fintype.ofFinite G)).toList).1

lemma isotypicSheafMap_comp_incl (ψ : G →* Γ(Y, ⊤)ˣ) {ℰ 𝒬 : Y.Modules}
    {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬} (hφ : SheafEquivariant ρℰ ρ𝒬 φ) :
    isotypicSheafMap G ψ hφ ≫ isotypicSheafIncl G ψ 𝒬 ρ𝒬 = isotypicSheafIncl G ψ ℰ ρℰ ≫ φ :=
  (isotypicSubsheafAuxMap ψ hφ _).2

/-- On any open `U`, `Γ(ℰ^ψ, U) ≃ₗ[Γ(Y, U)] Γ(ℰ, U)^{ψ|_U}`. -/
noncomputable def isotypicSheafSectionsEquiv (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules)
    (ρ : G →* End ℰ) (U : Y.Opens) :
    Γ(isotypicSheaf G ψ ℰ ρ, U) ≃ₗ[Γ(Y, U)]
      isotypicSubmodule G (restrictChar ψ U) (sectionsAction U ρ) := by
  let _ : Fintype G := Fintype.ofFinite G
  let f : Γ(isotypicSheaf G ψ ℰ ρ, U) →ₗ[Γ(Y, U)] Γ(ℰ, U) :=
    ((sectionsFunctor U).map (isotypicSheafIncl G ψ ℰ ρ)).hom
  have hinj : Function.Injective f :=
    (ModuleCat.mono_iff_injective ((sectionsFunctor U).map (isotypicSheafIncl G ψ ℰ ρ))).mp
      inferInstance
  have hmem : ∀ x, f x ∈ isotypicSubmodule G (restrictChar ψ U) (sectionsAction U ρ) := fun x ↦ by
    rw [mem_isotypicSubmodule_iff]
    intro g
    exact (isotypicSubsheafAux_mem_range_app ψ ℰ ρ U _ (f x)).mp ⟨x, rfl⟩ g
      (Finset.mem_toList.mpr (Finset.mem_univ g))
  refine LinearEquiv.ofBijective (f.codRestrict _ hmem)
    ⟨fun x₁ x₂ h ↦ hinj (congrArg Subtype.val h), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := (isotypicSubsheafAux_mem_range_app ψ ℰ ρ U _ y.1).mpr fun g _ ↦
    (mem_isotypicSubmodule_iff _ _).mp y.2 g
  exact ⟨x, Subtype.ext hx⟩

instance isFiniteType_isotypicSheaf [IsLocallyNoetherian Y] (ψ : G →* Γ(Y, ⊤)ˣ)
    (ℰ : Y.Modules) [ℰ.IsQuasicoherent] [ℰ.IsFiniteType] (ρ : G →* End ℰ) :
    (isotypicSheaf G ψ ℰ ρ).IsFiniteType :=
  isFiniteType_of_finite_sections _ fun U hU ↦ by
    have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have : Module.Finite Γ(Y, U) Γ(ℰ, U) := ℰ.finite_sections_of_isAffineOpen U hU
    exact Module.Finite.equiv (isotypicSheafSectionsEquiv ψ ℰ ρ U).symm

lemma isotypicSheafSectionsEquiv_natural (ψ : G →* Γ(Y, ⊤)ˣ) {ℰ 𝒬 : Y.Modules}
    {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬} (hφ : SheafEquivariant ρℰ ρ𝒬 φ)
    (U : Y.Opens) (x : Γ(isotypicSheaf G ψ ℰ ρℰ, U)) :
    isotypicSheafSectionsEquiv ψ 𝒬 ρ𝒬 U ((isotypicSheafMap G ψ hφ).app U x) =
      isotypicMap (restrictChar ψ U) (sections_isEquivariant U hφ)
        (isotypicSheafSectionsEquiv ψ ℰ ρℰ U x) := by
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom
    (congrArg (Hom.app · U) (isotypicSheafMap_comp_incl ψ hφ)) x
  rw [Hom.comp_app, Hom.comp_app] at h
  exact h

private noncomputable def baseChangeLinearEquiv {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    S ⊗[R] M ≃ₗ[S] S ⊗[R] N :=
  LinearEquiv.ofLinearMap (e.toLinearMap.baseChange S) (e.symm.toLinearMap.baseChange S)
    (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp)
    (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp)

/-- **Stalk-level epimorphism criterion for `ℰ^ψ ⟶ 𝒬^ψ`**: if at every `y : Y` the `𝔪_y`-adic
completion of `φ.stalkₗ y` is surjective on `ψ_y`-isotypic submodules, then `ℰ^ψ ⟶ 𝒬^ψ` is an
epimorphism (without inverting `|G|` or `2`). -/
theorem epi_isotypicSheafMap_of_stalk_completion [IsLocallyNoetherian Y]
    (ψ : G →* Γ(Y, ⊤)ˣ) {ℰ 𝒬 : Y.Modules} [ℰ.IsQuasicoherent] [ℰ.IsFiniteType]
    [𝒬.IsQuasicoherent] [𝒬.IsFiniteType] {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬}
    (hφ : SheafEquivariant ρℰ ρ𝒬 φ)
    (hstalk : ∀ y : Y, Function.Surjective
      (isotypicMap ((Units.map (algebraMap (Y.presheaf.stalk y)
          (AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y)) :
          _ →* _)).comp (stalkChar ψ y))
        (adicCompletion_isEquivariant (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
          (stalk_isEquivariant y hφ)))) :
    Epi (isotypicSheafMap G ψ hφ) := by
  suffices haff : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (yU : U),
      Function.Surjective ((isotypicSheafMap G ψ hφ).stalkₗ yU) by
    refine epi_of_surjective_stalkₗ _ fun y ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_top y) (⊤ : Y.Opens).is_open'
    exact haff U hU ⟨y, hyU⟩
  intro U hU yU
  have : IsLocalization (hU.primeIdealOf yU).asIdeal.primeCompl (Y.presheaf.stalk yU) :=
    hU.isLocalization_stalk yU
  have : Module.Flat Γ(Y, U) (Y.presheaf.stalk yU) :=
    IsLocalization.flat (Y.presheaf.stalk yU) (hU.primeIdealOf yU).asIdeal.primeCompl
  have : Module.Finite Γ(Y, U) Γ(ℰ, U) := ℰ.finite_sections_of_isAffineOpen U hU
  have : Module.Finite Γ(Y, U) Γ(𝒬, U) := 𝒬.finite_sections_of_isAffineOpen U hU
  let bℰ := (ℰ.isBaseChange_germₗ yU hU).equiv
  let b𝒬 := (𝒬.isBaseChange_germₗ yU hU).equiv
  let bℰψ := ((isotypicSheaf G ψ ℰ ρℰ).isBaseChange_germₗ yU hU).equiv
  let b𝒬ψ := ((isotypicSheaf G ψ 𝒬 ρ𝒬).isBaseChange_germₗ yU hU).equiv
  have : Module.Finite (Y.presheaf.stalk yU) (ℰ.presheaf.stalk yU) := Module.Finite.equiv bℰ
  have : Module.Finite (Y.presheaf.stalk yU) (𝒬.presheaf.stalk yU) := Module.Finite.equiv b𝒬
  have hsurj : Function.Surjective (isotypicMap (stalkChar ψ yU) (stalk_isEquivariant yU hφ)) :=
    surjective_isotypicMap_of_adicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk yU))
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge (stalkChar ψ yU)
      (stalk_isEquivariant yU hφ) (hstalk yU)
  have hchar : (Units.map (algebraMap Γ(Y, U) (Y.presheaf.stalk yU) : _ →* _)).comp
      (restrictChar ψ U) = stalkChar ψ yU := by
    ext g; exact Y.presheaf.germ_res_apply U.leTop yU yU.2 (ψ g : Γ(Y, ⊤))
  have hb_nat : ∀ {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
      (z : Y.presheaf.stalk yU ⊗[Γ(Y, U)] Γ(M, U)),
      f.stalkₗ yU ((M.isBaseChange_germₗ yU hU).equiv z) =
        (N.isBaseChange_germₗ yU hU).equiv
          (LinearMap.baseChange (Y.presheaf.stalk yU)
            (((sectionsFunctor U).map f).hom : Γ(M, U) →ₗ[Γ(Y, U)] Γ(N, U)) z) := by
    intro M N _ _ f z
    have hlin : f.stalkₗ yU ∘ₗ (M.isBaseChange_germₗ yU hU).equiv.toLinearMap =
        (N.isBaseChange_germₗ yU hU).equiv.toLinearMap ∘ₗ
          LinearMap.baseChange (Y.presheaf.stalk yU)
            (((sectionsFunctor U).map f).hom : Γ(M, U) →ₗ[Γ(Y, U)] Γ(N, U)) :=
      TensorProduct.AlgebraTensorModule.ext fun r m ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, IsBaseChange.equiv_tmul,
          _root_.map_smul, germₗ_apply, Hom.stalkₗ_germ]
        change r • N.presheaf.germ U yU yU.2 (f.app U m) =
          (N.isBaseChange_germₗ yU hU).equiv (r ⊗ₜ f.app U m)
        rw [IsBaseChange.equiv_tmul, germₗ_apply]
    exact LinearMap.congr_fun hlin z
  have hbℰ : IsEquivariant (baseChangeAction (Y.presheaf.stalk yU) (sectionsAction U ρℰ))
      (stalkAction yU ρℰ) bℰ.toLinearMap := fun g ↦
    LinearMap.ext fun z ↦ (hb_nat (ρℰ g).asHom z).symm
  have hb𝒬 : IsEquivariant (baseChangeAction (Y.presheaf.stalk yU) (sectionsAction U ρ𝒬))
      (stalkAction yU ρ𝒬) b𝒬.toLinearMap := fun g ↦
    LinearMap.ext fun z ↦ (hb_nat (ρ𝒬 g).asHom z).symm
  let eℰ := bℰψ.symm.trans <|
    (baseChangeLinearEquiv (isotypicSheafSectionsEquiv ψ ℰ ρℰ U)).trans <|
      (isotypicBaseChangeEquiv (Y.presheaf.stalk yU) (restrictChar ψ U) (sectionsAction U ρℰ)).trans <|
        (LinearEquiv.ofEq _ _ (by rw [hchar])).trans (isotypicEquiv (stalkChar ψ yU) bℰ hbℰ)
  let e𝒬 := b𝒬ψ.symm.trans <|
    (baseChangeLinearEquiv (isotypicSheafSectionsEquiv ψ 𝒬 ρ𝒬 U)).trans <|
      (isotypicBaseChangeEquiv (Y.presheaf.stalk yU) (restrictChar ψ U) (sectionsAction U ρ𝒬)).trans <|
        (LinearEquiv.ofEq _ _ (by rw [hchar])).trans (isotypicEquiv (stalkChar ψ yU) b𝒬 hb𝒬)
  have hcomm : ∀ z : (isotypicSheaf G ψ ℰ ρℰ).presheaf.stalk yU,
      e𝒬 ((isotypicSheafMap G ψ hφ).stalkₗ yU z) =
        isotypicMap (stalkChar ψ yU) (stalk_isEquivariant yU hφ) (eℰ z) := fun z ↦ by
    obtain ⟨t, rfl⟩ := bℰψ.surjective z
    induction t using TensorProduct.inductionOn with
    | tmul r m =>
      apply Subtype.ext
      have h1 : b𝒬ψ.symm ((isotypicSheafMap G ψ hφ).stalkₗ yU (bℰψ (r ⊗ₜ m))) =
          r ⊗ₜ ((isotypicSheafMap G ψ hφ).app U m) := by
        rw [hb_nat (isotypicSheafMap G ψ hφ)]
        exact b𝒬ψ.symm_apply_apply _
      have h2 := isotypicSheafSectionsEquiv_natural ψ hφ U m
      have h3 := hb_nat φ (r ⊗ₜ (isotypicSheafSectionsEquiv ψ ℰ ρℰ U m : Γ(ℰ, U)))
      calc (e𝒬 ((isotypicSheafMap G ψ hφ).stalkₗ yU (bℰψ (r ⊗ₜ m))) : 𝒬.presheaf.stalk yU)
          = b𝒬 (r ⊗ₜ (φ.app U (isotypicSheafSectionsEquiv ψ ℰ ρℰ U m : Γ(ℰ, U)))) := by
            simp only [e𝒬, LinearEquiv.trans_apply, h1]
            change b𝒬 (r ⊗ₜ (isotypicSheafSectionsEquiv ψ 𝒬 ρ𝒬 U
              ((isotypicSheafMap G ψ hφ).app U m) : Γ(𝒬, U))) = _
            rw [h2]; rfl
        _ = φ.stalkₗ yU (bℰ (r ⊗ₜ (isotypicSheafSectionsEquiv ψ ℰ ρℰ U m : Γ(ℰ, U)))) := h3.symm
        _ = (isotypicMap (stalkChar ψ yU) (stalk_isEquivariant yU hφ)
              (eℰ (bℰψ (r ⊗ₜ m))) : 𝒬.presheaf.stalk yU) := by
            simp only [eℰ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl
    | add t₁ t₂ h₁ h₂ => simp only [_root_.map_add, h₁, h₂]
  intro w
  obtain ⟨x, hx⟩ := hsurj (e𝒬 w)
  exact ⟨eℰ.symm x, e𝒬.injective (by rw [hcomm, LinearEquiv.apply_symm_apply, hx])⟩

end FiniteG

end Lib.HilbertModularForms.Silliman
