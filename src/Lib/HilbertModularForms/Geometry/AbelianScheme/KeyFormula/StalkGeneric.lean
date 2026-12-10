module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Generic-Stalk Specialization and Base Change on Integral Schemes (Link 6)

For a quasicoherent `𝒪_S`-module `M` on an integral scheme `S`:
- `stalkToGeneric M y : M_y →ₗ[𝒪_{S,y}] M_η` is the specialization map to the generic point;
- `isBaseChange_stalkToGeneric` proves `M_η` is the base change `S.functionField ⊗[𝒪_{S,y}] M_y`;
- `baseChangeStalkEquiv M y : K ⊗[𝒪_{S,y}] M_y ≃ₗ[K] M_η` is natural in `φ : M ⟶ N`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {S : Scheme.{0}} [IsIntegral S]

/-- Every nonempty open subset of an irreducible scheme contains the generic point. -/
lemma genericPoint_mem_of_nonempty (U : S.Opens) [Nonempty U] : genericPoint S ∈ U :=
  let x : U := Classical.arbitrary U
  (genericPoint_specializes x.1).mem_open U.isOpen x.2

/-- On an integral scheme `S`, the specialization map `M_y → M_η` as an `𝒪_{S,y}`-linear map. -/
def stalkToGeneric (M : S.Modules) (y : S) :
    letI : Module (S.presheaf.stalk y) (M.presheaf.stalk (genericPoint S)) :=
      Module.compHom _ (algebraMap (S.presheaf.stalk y) S.functionField)
    M.presheaf.stalk y →ₗ[S.presheaf.stalk y] M.presheaf.stalk (genericPoint S) :=
  letI : Module (S.presheaf.stalk y) (M.presheaf.stalk (genericPoint S)) :=
    Module.compHom _ (algebraMap (S.presheaf.stalk y) S.functionField)
  { toFun := M.presheaf.stalkSpecializes (genericPoint_specializes y)
    map_add' := map_add _
    map_smul' := fun r m ↦ by
      obtain ⟨U, hyU, a, rfl⟩ := S.presheaf.exists_germ_eq r
      obtain ⟨V, hyV, b, rfl⟩ := M.presheaf.exists_germ_eq m
      have hyW : y ∈ U ⊓ V := ⟨hyU, hyV⟩
      have hηW : genericPoint S ∈ U ⊓ V := (genericPoint_specializes y).mem_open (U ⊓ V).isOpen hyW
      rw [← S.presheaf.germ_res_apply (homOfLE inf_le_left) y hyW a,
        ← M.presheaf.germ_res_apply (homOfLE inf_le_right) y hyW b, ← M.germ_smul,
        RingHom.id_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
        M.germ_smul (genericPoint S) (U ⊓ V) hηW]
      change _ = (algebraMap (S.presheaf.stalk y) S.functionField
          (S.presheaf.germ (U ⊓ V) y hyW (S.presheaf.map (homOfLE inf_le_left).op a))) •
        M.presheaf.stalkSpecializes (genericPoint_specializes y)
          (M.presheaf.germ (U ⊓ V) y hyW (M.presheaf.map (homOfLE inf_le_right).op b))
      rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
      congr 1
      exact (TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf hyW
        (genericPoint_specializes y) _).symm }

@[simp]
lemma stalkToGeneric_germ (M : S.Modules) (U : S.Opens) (y : S) (hyU : y ∈ U) (s : Γ(M, U)) :
    stalkToGeneric M y (M.presheaf.germ U y hyU s) =
      M.presheaf.germ U (genericPoint S) ((genericPoint_specializes y).mem_open U.isOpen hyU) s :=
  TopCat.Presheaf.germ_stalkSpecializes_apply M.presheaf hyU (genericPoint_specializes y) s

lemma stalkToGeneric_naturality {M N : S.Modules} (φ : M ⟶ N) (y : S) (m : M.presheaf.stalk y) :
    stalkToGeneric N y (φ.stalkₗ y m) =
      φ.stalkₗ (genericPoint S) (stalkToGeneric M y m) := by
  obtain ⟨U, hyU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [Hom.stalkₗ_germ, stalkToGeneric_germ, stalkToGeneric_germ, Hom.stalkₗ_germ]

/-- For a quasicoherent `𝒪_S`-module `M`, `M_η` is the base change `K ⊗[𝒪_{S,y}] M_y`. -/
theorem isBaseChange_stalkToGeneric (M : S.Modules) [M.IsQuasicoherent] (y : S) :
    letI : Module (S.presheaf.stalk y) (M.presheaf.stalk (genericPoint S)) :=
      Module.compHom _ (algebraMap (S.presheaf.stalk y) S.functionField)
    letI : IsScalarTower (S.presheaf.stalk y) S.functionField (M.presheaf.stalk (genericPoint S)) :=
      IsScalarTower.of_compHom _ _ _
    IsBaseChange S.functionField (stalkToGeneric M y) := by
  let : Module (S.presheaf.stalk y) (M.presheaf.stalk (genericPoint S)) :=
    Module.compHom _ (algebraMap (S.presheaf.stalk y) S.functionField)
  let : IsScalarTower (S.presheaf.stalk y) S.functionField (M.presheaf.stalk (genericPoint S)) :=
    IsScalarTower.of_compHom _ _ _
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have hηU : genericPoint S ∈ U := (genericPoint_specializes y).mem_open U.isOpen hyU
  let := S.presheaf.algebra_section_stalk ⟨y, hyU⟩
  let := S.presheaf.algebra_section_stalk ⟨genericPoint S, hηU⟩
  let := M.moduleSectionStalk ⟨y, hyU⟩
  let := M.moduleSectionStalk ⟨genericPoint S, hηU⟩
  have := M.isScalarTower_sectionStalk ⟨y, hyU⟩
  have := M.isScalarTower_sectionStalk ⟨genericPoint S, hηU⟩
  have hBCy : IsBaseChange (S.presheaf.stalk y) (M.germₗ ⟨y, hyU⟩) := M.isBaseChange_germₗ ⟨y, hyU⟩ hU
  have hBCη : IsBaseChange S.functionField (M.germₗ ⟨genericPoint S, hηU⟩) :=
    M.isBaseChange_germₗ ⟨genericPoint S, hηU⟩ hU
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk y) S.functionField :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf hyU
        (genericPoint_specializes y) r).symm
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk y) (M.presheaf.stalk (genericPoint S)) :=
    ⟨fun r s m ↦ by
      change algebraMap (S.presheaf.stalk y) S.functionField (algebraMap Γ(S, U) (S.presheaf.stalk y) r * s) • m =
        algebraMap Γ(S, U) S.functionField r • (algebraMap (S.presheaf.stalk y) S.functionField s • m)
      rw [map_mul, ← IsScalarTower.algebraMap_apply Γ(S, U) (S.presheaf.stalk y) S.functionField,
        mul_smul]⟩
  have hcomp : (stalkToGeneric M y).restrictScalars Γ(S, U) ∘ₗ M.germₗ ⟨y, hyU⟩ =
      M.germₗ ⟨genericPoint S, hηU⟩ :=
    LinearMap.ext fun s ↦ by
      change stalkToGeneric M y (M.germₗ ⟨y, hyU⟩ s) = M.germₗ ⟨genericPoint S, hηU⟩ s
      rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact stalkToGeneric_germ M U y hyU s
  exact hBCy.of_comp (h := stalkToGeneric M y) (by rwa [hcomp])

/-- Canonical `S.functionField`-linear equivalence `K ⊗[𝒪_{S,y}] M_y ≃ₗ[K] M_η`. -/
def baseChangeStalkEquiv (M : S.Modules) [M.IsQuasicoherent] (y : S) :
    S.functionField ⊗[S.presheaf.stalk y] M.presheaf.stalk y ≃ₗ[S.functionField]
      M.presheaf.stalk (genericPoint S) :=
  letI : Module (S.presheaf.stalk y) (M.presheaf.stalk (genericPoint S)) :=
    Module.compHom _ (algebraMap (S.presheaf.stalk y) S.functionField)
  letI : IsScalarTower (S.presheaf.stalk y) S.functionField (M.presheaf.stalk (genericPoint S)) :=
    IsScalarTower.of_compHom _ _ _
  (isBaseChange_stalkToGeneric M y).equiv

@[simp]
lemma baseChangeStalkEquiv_tmul (M : S.Modules) [M.IsQuasicoherent] (y : S)
    (c : S.functionField) (m : M.presheaf.stalk y) :
    baseChangeStalkEquiv M y (c ⊗ₜ[S.presheaf.stalk y] m) = c • stalkToGeneric M y m := by
  let : Module (S.presheaf.stalk y) (M.presheaf.stalk (genericPoint S)) :=
    Module.compHom _ (algebraMap (S.presheaf.stalk y) S.functionField)
  let : IsScalarTower (S.presheaf.stalk y) S.functionField (M.presheaf.stalk (genericPoint S)) :=
    IsScalarTower.of_compHom _ _ _
  exact (isBaseChange_stalkToGeneric M y).equiv_tmul c m

lemma baseChangeStalkEquiv_naturality {M N : S.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N) (y : S) (z : S.functionField ⊗[S.presheaf.stalk y] M.presheaf.stalk y) :
    baseChangeStalkEquiv N y ((φ.stalkₗ y).baseChange S.functionField z) =
      φ.stalkₗ (genericPoint S) (baseChangeStalkEquiv M y z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    rw [LinearMap.baseChange_tmul, baseChangeStalkEquiv_tmul, baseChangeStalkEquiv_tmul,
      _root_.map_smul, stalkToGeneric_naturality]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
