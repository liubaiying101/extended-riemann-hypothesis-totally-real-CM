module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic

/-!
# Relative Dualizing Sheaf `ω^!` Definitions and Action Laws

Defines `pushℰ`, `relℱ`, `dualizingSheaf`, and `dualizingComparison` for any morphism
`f : X ⟶ P` and `ω : P.Modules`, establishes quasicoherence and finite-type instances, and
proves the monoidal unit and associativity laws for the `f_* 𝒪_X`-action `actℱ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
open MonoidalClosed Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

section Definition

variable {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)

/-- Pushforward of the structure sheaf `f_* 𝒪_X` on `P`. -/
abbrev pushℰ : P.Modules :=
  (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)

/-- Internal Hom sheaf `ℱ := 𝓗om_{𝒪_P}(f_* 𝒪_X, ω)` on `P`. -/
abbrev relℱ : P.Modules :=
  (ihom (pushℰ f)).obj ω

/-- Multiplication morphism `ℰ ⊗ ℰ ⟶ ℰ` from the pushforward structure algebra. -/
def mulℰ : pushℰ f ⊗ pushℰ f ⟶ pushℰ f :=
  MonObj.mul (X := f.pushforwardStructureAlgebra.X)

/-- Unit morphism `𝒪_P ⟶ ℰ` from the pushforward structure algebra. -/
def oneℰ : 𝟙_ P.Modules ⟶ pushℰ f :=
  MonObj.one (X := f.pushforwardStructureAlgebra.X)

/-- `ℰ`-module action on `ℱ = 𝓗om(ℰ, ω)` via precomposition with multiplication. -/
def actℱ : pushℰ f ⊗ relℱ f ω ⟶ relℱ f ω :=
  ((ihom.adjunction (pushℰ f)).homEquiv (pushℰ f ⊗ relℱ f ω) ω)
    ((α_ (pushℰ f) (pushℰ f) (relℱ f ω)).inv ≫ (mulℰ f ▷ relℱ f ω) ≫
      (ihom.ev (pushℰ f)).app ω)

/-- Pulled-back `ℰ`-action `f^* ℰ ⊗ f^* ℱ ⟶ f^* ℱ`. -/
def act₁ : (Scheme.Modules.pullback f).obj (pushℰ f) ⊗
    (Scheme.Modules.pullback f).obj (relℱ f ω) ⟶
    (Scheme.Modules.pullback f).obj (relℱ f ω) :=
  inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (pushℰ f) (relℱ f ω)) ≫
    (Scheme.Modules.pullback f).map (actℱ f ω)

/-- Scalar action `f^* ℰ ⊗ f^* ℱ ⟶ 𝒪_X ⊗ f^* ℱ ⟶ f^* ℱ` via adjunction counit. -/
def act₂ : (Scheme.Modules.pullback f).obj (pushℰ f) ⊗
    (Scheme.Modules.pullback f).obj (relℱ f ω) ⟶
    (Scheme.Modules.pullback f).obj (relℱ f ω) :=
  (((pullbackPushforwardAdjunction f).counit.app (𝟙_ X.Modules)) ▷
      (Scheme.Modules.pullback f).obj (relℱ f ω)) ≫
    (λ_ ((Scheme.Modules.pullback f).obj (relℱ f ω))).hom

/-- The relative dualizing sheaf `ω^! := f^! ω` on `X`, cut out from `f^* ℱ` by equating the
`f^* ℰ`-action with scalar multiplication. -/
def dualizingSheaf : X.Modules :=
  Limits.cokernel (act₁ f ω - act₂ f ω)

/-- Canonical comparison `ℱ ⟶ f_* ω^!` adjoint to `cokernel.π (act₁ - act₂)`. -/
def dualizingComparison : relℱ f ω ⟶ (pushforward f).obj (dualizingSheaf f ω) :=
  (pullbackPushforwardAdjunction f).homEquiv (relℱ f ω) (dualizingSheaf f ω)
    (Limits.cokernel.π (act₁ f ω - act₂ f ω))

/-- Trace functional `ℱ ⟶ ω` evaluating at `1 ∈ ℰ`. -/
def trℱ : relℱ f ω ⟶ ω :=
  (λ_ (relℱ f ω)).inv ≫ (oneℰ f ▷ relℱ f ω) ≫ (ihom.ev (pushℰ f)).app ω

end Definition

section AffineProperties

variable {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) [IsFinite f]

instance isQuasicoherent_pushℰ : (pushℰ f).IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_pushforward (𝟙_ X.Modules) f

instance isQuasicoherent_relℱ [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFiniteType]
    [ω.IsQuasicoherent] : (relℱ f ω).IsQuasicoherent :=
  _root_.SheafOfModules.isQuasicoherent_ihom_of_isLocallyFree
    (R := P.sheaf) (pushℰ f) ω

instance isQuasicoherent_dualizingSheaf [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFiniteType]
    [ω.IsQuasicoherent] : (dualizingSheaf f ω).IsQuasicoherent :=
  letI : (relℱ f ω).IsQuasicoherent := isQuasicoherent_relℱ f ω
  Scheme.Modules.isQuasicoherent_cokernel (act₁ f ω - act₂ f ω)

instance isFiniteType_relℱ [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation]
    [ω.IsLocallyFree] [ω.IsFinitePresentation] :
    (relℱ f ω).IsFiniteType := by
  let E : FiniteLocallyFreeSheaf P := ⟨pushℰ f, ⟨inferInstance, inferInstance⟩⟩
  let W : FiniteLocallyFreeSheaf P := ⟨ω, ⟨inferInstance, inferInstance⟩⟩
  let F : _root_.SheafOfModules P.ringCatSheaf := (ihom E).obj W |>.obj
  have : F.IsFinitePresentation := ((ihom E).obj W).property.2
  exact inferInstanceAs F.IsFiniteType

instance isFiniteType_dualizingSheaf [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation]
    [ω.IsLocallyFree] [ω.IsFinitePresentation] :
    (dualizingSheaf f ω).IsFiniteType := by
  let E : _root_.SheafOfModules P.ringCatSheaf := pushℰ f
  have : E.IsFiniteType := inferInstance
  have : (relℱ f ω).IsFiniteType := isFiniteType_relℱ f ω
  have : ((Scheme.Modules.pullback f).obj (relℱ f ω)).IsFiniteType := inferInstance
  have : CategoryTheory.Epi (C := X.Modules) (Limits.cokernel.π (act₁ f ω - act₂ f ω)) :=
    inferInstance
  exact @isFiniteType_of_epi X ((Scheme.Modules.pullback f).obj (relℱ f ω))
    (dualizingSheaf f ω) (Limits.cokernel.π (act₁ f ω - act₂ f ω)) ‹_› ‹_›

end AffineProperties

section ActionLaws

variable {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)

lemma actℱ_one :
    (λ_ (relℱ f ω)).inv ≫ (oneℰ f ▷ relℱ f ω) ≫ actℱ f ω = 𝟙 (relℱ f ω) := by
  let E := pushℰ f; let F := relℱ f ω
  apply ((ihom.adjunction E).homEquiv F ω).symm.injective
  have hev (A : P.Modules) (g : A ⟶ F) :
      ((ihom.adjunction E).homEquiv A ω).symm g = E ◁ g ≫ (ihom.ev E).app ω := by
    rw [Adjunction.homEquiv_counit]; rfl
  rw [hev, hev]
  have hact : E ◁ actℱ f ω ≫ (ihom.ev E).app ω =
      (α_ E E F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω := by
    have := ((ihom.adjunction E).homEquiv (E ⊗ F) ω).symm_apply_apply
      ((α_ E E F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω)
    rw [Adjunction.homEquiv_counit] at this
    exact this
  simp only [whiskerLeft_comp, Category.assoc, hact]
  have hnat : E ◁ (oneℰ f ▷ F) ≫ (α_ E E F).inv =
      (α_ E (𝟙_ _) F).inv ≫ ((E ◁ oneℰ f) ▷ F) :=
    associator_inv_naturality_middle E (oneℰ f) F
  have htri : E ◁ (λ_ F).inv ≫ (α_ E (𝟙_ _) F).inv = (ρ_ E).inv ▷ F := by
    rw [← triangle_assoc_comp_right_inv E F]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc (E ◁ (λ_ F).inv ≫ E ◁ (oneℰ f ▷ F) ≫ (α_ E E F).inv) ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω
      = ((E ◁ (λ_ F).inv ≫ (α_ E (𝟙_ _) F).inv) ≫ ((E ◁ oneℰ f) ▷ F)) ≫
          (mulℰ f ▷ F) ≫ (ihom.ev E).app ω := by
          rw [hnat]; simp only [Category.assoc]
    _ = (((ρ_ E).inv ≫ (E ◁ oneℰ f) ≫ mulℰ f) ▷ F) ≫ (ihom.ev E).app ω := by
          rw [htri]; simp only [Category.assoc, comp_whiskerRight]
    _ = E ◁ 𝟙 (relℱ f ω) ≫ (ihom.ev E).app ω := by
          rw [show E ◁ oneℰ f ≫ mulℰ f = (ρ_ E).hom from
            MonObj.mul_one (X := f.pushforwardStructureAlgebra.X),
            Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]

lemma actℱ_assoc :
    (pushℰ f ◁ actℱ f ω) ≫ actℱ f ω =
      (α_ (pushℰ f) (pushℰ f) (relℱ f ω)).inv ≫ (mulℰ f ▷ relℱ f ω) ≫ actℱ f ω := by
  let E := pushℰ f; let F := relℱ f ω
  apply ((ihom.adjunction E).homEquiv (E ⊗ (E ⊗ F)) ω).symm.injective
  have hev (A : P.Modules) (g : A ⟶ F) :
      ((ihom.adjunction E).homEquiv A ω).symm g = E ◁ g ≫ (ihom.ev E).app ω := by
    rw [Adjunction.homEquiv_counit]; rfl
  rw [hev, hev]
  have hact : E ◁ actℱ f ω ≫ (ihom.ev E).app ω =
      (α_ E E F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω := by
    have := ((ihom.adjunction E).homEquiv (E ⊗ F) ω).symm_apply_apply
      ((α_ E E F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω)
    rw [Adjunction.homEquiv_counit] at this
    exact this
  simp only [whiskerLeft_comp, Category.assoc, hact]
  have h1 : E ◁ (E ◁ actℱ f ω) ≫ (α_ E E F).inv =
      (α_ E E (E ⊗ F)).inv ≫ ((E ⊗ E) ◁ actℱ f ω) :=
    associator_inv_naturality_right E E (actℱ f ω)
  have h2 : ((E ⊗ E) ◁ actℱ f ω) ≫ (mulℰ f ▷ F) =
      (mulℰ f ▷ (E ⊗ F)) ≫ (E ◁ actℱ f ω) :=
    whisker_exchange (mulℰ f) (actℱ f ω)
  have h3 : (α_ E E (E ⊗ F)).inv ≫ (α_ (E ⊗ E) E F).inv =
      (E ◁ (α_ E E F).inv) ≫ (α_ E (E ⊗ E) F).inv ≫ ((α_ E E E).inv ▷ F) := by
    simpa only [Category.assoc] using (pentagon_inv (W := E) (X := E) (Y := E) (Z := F)).symm
  have h4 : E ◁ (mulℰ f ▷ F) ≫ (α_ E E F).inv =
      (α_ E (E ⊗ E) F).inv ≫ ((E ◁ mulℰ f) ▷ F) :=
    associator_inv_naturality_middle E (mulℰ f) F
  have hex : (mulℰ f ▷ (E ⊗ F)) ≫ (α_ E E F).inv =
      (α_ (E ⊗ E) E F).inv ≫ ((mulℰ f ▷ E) ▷ F) :=
    associator_inv_naturality_left (mulℰ f) E F
  have hmul : (α_ E E E).inv ≫ (mulℰ f ▷ E) ≫ mulℰ f = (E ◁ mulℰ f) ≫ mulℰ f := by
    rw [show mulℰ f ▷ E ≫ mulℰ f = (α_ E E E).hom ≫ (E ◁ mulℰ f) ≫ mulℰ f from
      MonObj.mul_assoc (X := f.pushforwardStructureAlgebra.X), Iso.inv_hom_id_assoc]
  calc E ◁ (E ◁ actℱ f ω) ≫ (α_ E E F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω
      = (α_ E E (E ⊗ F)).inv ≫ (((E ⊗ E) ◁ actℱ f ω) ≫ (mulℰ f ▷ F)) ≫ (ihom.ev E).app ω := by
          rw [← Category.assoc (E ◁ (E ◁ actℱ f ω)), h1]; simp only [Category.assoc]
    _ = (α_ E E (E ⊗ F)).inv ≫ (mulℰ f ▷ (E ⊗ F)) ≫ (E ◁ actℱ f ω ≫ (ihom.ev E).app ω) := by
          rw [h2]; simp only [Category.assoc]
    _ = ((α_ E E (E ⊗ F)).inv ≫ (α_ (E ⊗ E) E F).inv) ≫
          (((mulℰ f ▷ E) ≫ mulℰ f) ▷ F) ≫ (ihom.ev E).app ω := by
          rw [hact, ← Category.assoc (mulℰ f ▷ (E ⊗ F)) (α_ E E F).inv, hex]
          simp only [Category.assoc, comp_whiskerRight]
    _ = (E ◁ (α_ E E F).inv) ≫ (α_ E (E ⊗ E) F).inv ≫
          (((E ◁ mulℰ f) ≫ mulℰ f) ▷ F) ≫ (ihom.ev E).app ω := by
          rw [h3]; simp only [Category.assoc, ← comp_whiskerRight_assoc, hmul]
    _ = E ◁ (α_ E E F).inv ≫ E ◁ (mulℰ f ▷ F) ≫ (α_ E E F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω := by
          rw [comp_whiskerRight, Category.assoc, ← Category.assoc (α_ E (E ⊗ E) F).inv, ← h4]
          simp only [Category.assoc]

end ActionLaws

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
