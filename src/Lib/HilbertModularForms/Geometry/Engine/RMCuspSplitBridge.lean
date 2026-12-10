module

public import Lib.HilbertModularForms.Geometry.Engine.CuspOrbitAlgebra
public import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
public import Lib.HilbertModularForms.Geometry.Engine.Sil24GeomBuilder
import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
import Lib.HilbertModularForms.Geometry.Engine.TateCuspFormalChart
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Cusp Stalk Splitting & Boundary `C_pkSpace` Skyscraper Bridge (`LevelOneMinimalData`)

Builders for `Sil24GeomBuilder.LevelOneMinimalData`:
1. `exists_hsplit_cusp_of_constSection`, `exists_hsplit_cusp_of_formalModuleQk_equiv` (`hsplit_cusp`)
2. `nonempty_tensorPow_pushforward_sections_equiv_of_trivBdry`, `exists_equivariant_eB_of_trivBdry` (`eB`, `heB`)
3. `diamondCuspAction`, `tildeAction`, `cuspBoundaryModule_equiv_C_pkSpace` (`eB_cusp`, `eB_smul`, `eB_diamond`)
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  Limits MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Silliman
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-! ### 1. SA-1 Cusp Completed-Stalk Splitting Builders (`hsplit_cusp`) -/
section CuspSplit

/-- Transport a `G`-equivariant `Γ(Y, ⊤)`-linear section on `f : E →ₗ[Γ(Y, ⊤)] Q` into
`LevelOneMinimalData.hsplit_cusp` at `y ∈ Set.range iBdry.base`. -/
theorem exists_hsplit_cusp_of_constSection {Z Y : Scheme.{0}} {G : Type*} [Monoid G]
    (iBdry : Z ⟶ Y) {ℰ : Y.Modules} {MBdry : Z.Modules}
    (ρℰ : G →* CategoryTheory.End ℰ) (ρMBdry : G →* CategoryTheory.End MBdry)
    (φ : ℰ ⟶ (pushforward iBdry).obj MBdry) (y : Y) (_hy : y ∈ Set.range iBdry.base)
    {E Q : Type*} [AddCommGroup E] [Module Γ(Y, ⊤) E] [AddCommGroup Q] [Module Γ(Y, ⊤) Q]
    (ρE : G →* Module.End Γ(Y, ⊤) E) (ρQ : G →* Module.End Γ(Y, ⊤) Q) (f : E →ₗ[Γ(Y, ⊤)] Q)
    (eℰ : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y) ≃+ E)
    (e𝒬 : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
      (((pushforward iBdry).obj MBdry).presheaf.stalk y) ≃+ Q)
    (heℰ_smul : ∀ (a : Γ(Y, ⊤)) x, eℰ (globalToCompletedStalk Y y a • x) = a • eℰ x)
    (he𝒬_smul : ∀ (a : Γ(Y, ⊤)) x, e𝒬 (globalToCompletedStalk Y y a • x) = a • e𝒬 x)
    (heℰ_eq : ∀ g x, eℰ (adicCompletionAction _ (stalkAction y ρℰ) g x) = ρE g (eℰ x))
    (he𝒬_eq : ∀ g x, e𝒬 (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry ρMBdry)) g x) = ρQ g (e𝒬 x))
    (hcomm : ∀ x, f (eℰ x) = e𝒬 (AdicCompletion.map _ (φ.stalkₗ y) x))
    (s : Q →ₗ[Γ(Y, ⊤)] E) (hs : IsEquivariant ρQ ρE s) (hfs : f ∘ₗ s = LinearMap.id) :
    ∃ s' : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (((pushforward iBdry).obj MBdry).presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s' (globalToCompletedStalk Y y a • x) = globalToCompletedStalk Y y a • s' x) ∧
      (∀ g x, s' (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry ρMBdry)) g x) =
        adicCompletionAction _ (stalkAction y ρℰ) g (s' x)) ∧
      ∀ x, AdicCompletion.map _ (φ.stalkₗ y) (s' x) = x := by
  let s' := eℰ.symm.toAddMonoidHom.comp (s.toAddMonoidHom.comp e𝒬.toAddMonoidHom)
  refine ⟨s', fun a x ↦ eℰ.injective ?_, fun g x ↦ eℰ.injective ?_, fun x ↦ e𝒬.injective ?_⟩
  · change eℰ (eℰ.symm (s (e𝒬 (globalToCompletedStalk Y y a • x)))) = _
    rw [eℰ.apply_symm_apply, he𝒬_smul, heℰ_smul, s.map_smul, show eℰ (s' x) = s (e𝒬 x) from eℰ.apply_symm_apply _]
  · change eℰ (eℰ.symm (s (e𝒬 _))) = eℰ (adicCompletionAction _ (stalkAction y ρℰ) g (eℰ.symm _))
    rw [eℰ.apply_symm_apply, he𝒬_eq, heℰ_eq, eℰ.apply_symm_apply]; exact LinearMap.congr_fun (hs g) (e𝒬 x)
  · change e𝒬 (AdicCompletion.map _ (φ.stalkₗ y) (eℰ.symm (s (e𝒬 x)))) = e𝒬 x
    rw [← hcomm, eℰ.apply_symm_apply]; exact LinearMap.congr_fun hfs (e𝒬 x)
/-- Build `LevelOneMinimalData.hsplit_cusp` at `y ∈ Set.range iBdry.base` from a `Γ(Y, ⊤)`-linear
`G`-equivariant identification with a product of `FormalModuleQk` and constant-term spaces `R_i`. -/
theorem exists_hsplit_cusp_of_formalModuleQk_equiv
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {Z Y : Scheme.{0}} {G : Type*} [Monoid G] (iBdry : Z ⟶ Y) {ℰ : Y.Modules} {MBdry : Z.Modules}
    (ρℰ : G →* CategoryTheory.End ℰ) (ρMBdry : G →* CategoryTheory.End MBdry)
    (φ : ℰ ⟶ (pushforward iBdry).obj MBdry) (y : Y) (_hy : y ∈ Set.range iBdry.base)
    {I : Type*} (M : I → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : I → Subgroup (𝓞 F)ˣ)
    (hU : ∀ i, U i ≤ NumberField.totallyPositiveIntegerUnits (K := F)) (ε : ∀ i, U i →* ℤˣ) (k : ℤ)
    (R_i : I → Type*) [∀ i, CommRing (R_i i)]
    (hadm : ∀ i (u : U i), ((ε i u ^ k : ℤˣ) : R_i i) = 1)
    (σ : ∀ i, Γ(Y, ⊤) →+* R_i i)
    (ρFM : G →* AddMonoid.End (∀ i, FormalModuleQk (M i) (U i) (hU i) (ε i) k (R_i i)))
    (ρR : G →* AddMonoid.End (∀ i, R_i i))
    (hconst_eq : ∀ g (x : ∀ i, R_i i) i,
      (ρFM g (fun j ↦ ⟨FormalQSeries.constHom (x j),
        constHom_mem_formalModuleQk (M j) (U j) (hU j) (hadm j) (x j)⟩) i).1 =
        FormalQSeries.constHom ((ρR g x) i))
    (eℰ : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y) ≃+
      (∀ i, FormalModuleQk (M i) (U i) (hU i) (ε i) k (R_i i)))
    (e𝒬 : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
      (((pushforward iBdry).obj MBdry).presheaf.stalk y) ≃+ (∀ i, R_i i))
    (heℰ_smul : ∀ (a : Γ(Y, ⊤)) x i,
      (eℰ (globalToCompletedStalk Y y a • x) i).1 = FormalQSeries.constHom (σ i a) * (eℰ x i).1)
    (he𝒬_smul : ∀ (a : Γ(Y, ⊤)) x i, e𝒬 (globalToCompletedStalk Y y a • x) i = σ i a * e𝒬 x i)
    (heℰ_eq : ∀ g x, eℰ (adicCompletionAction _ (stalkAction y ρℰ) g x) = ρFM g (eℰ x))
    (he𝒬_eq : ∀ g x, e𝒬 (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry ρMBdry)) g x) = ρR g (e𝒬 x))
    (hcomm : ∀ x i, formalQSeriesConstEval (M i) (R_i i) (eℰ x i).1 = e𝒬 (AdicCompletion.map _ (φ.stalkₗ y) x) i) :
    ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (((pushforward iBdry).obj MBdry).presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) = globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry ρMBdry)) g x) =
        adicCompletionAction _ (stalkAction y ρℰ) g (s x)) ∧
      ∀ x, AdicCompletion.map _ (φ.stalkₗ y) (s x) = x := by
  let s₀ : (∀ i, R_i i) →+ ∀ i, FormalModuleQk (M i) (U i) (hU i) (ε i) k (R_i i) :=
    { toFun := fun r i ↦ ⟨FormalQSeries.constHom (r i), constHom_mem_formalModuleQk (M i) (U i) (hU i) (hadm i) (r i)⟩
      map_zero' := by ext i ν; exact congrArg (fun q : FormalQSeries F (M i) (R_i i) ↦ q.coeff ν) (map_zero _)
      map_add' := fun r₁ r₂ ↦ by
        ext i ν; exact congrArg (fun q : FormalQSeries F (M i) (R_i i) ↦ q.coeff ν) (map_add _ (r₁ i) (r₂ i)) }
  let s := eℰ.symm.toAddMonoidHom.comp (s₀.comp e𝒬.toAddMonoidHom)
  refine ⟨s, fun a x ↦ eℰ.injective ?_, fun g x ↦ eℰ.injective ?_, fun x ↦ e𝒬.injective ?_⟩
  · ext i ν
    change (eℰ (eℰ.symm (s₀ (e𝒬 (globalToCompletedStalk Y y a • x)))) i).1.coeff ν =
      (eℰ (globalToCompletedStalk Y y a • s x) i).1.coeff ν
    rw [eℰ.apply_symm_apply, heℰ_smul]
    change (FormalQSeries.constHom (e𝒬 (globalToCompletedStalk Y y a • x) i)).coeff ν =
      (FormalQSeries.constHom (σ i a) * (eℰ (eℰ.symm (s₀ (e𝒬 x))) i).1).coeff ν
    rw [he𝒬_smul, eℰ.apply_symm_apply, map_mul]; rfl
  · funext i; apply Subtype.ext
    change (eℰ (eℰ.symm (s₀ (e𝒬 _))) i).1 = (eℰ (adicCompletionAction _ (stalkAction y ρℰ) g (eℰ.symm (s₀ (e𝒬 x)))) i).1
    rw [eℰ.apply_symm_apply, he𝒬_eq, heℰ_eq, eℰ.apply_symm_apply]; exact (hconst_eq g (e𝒬 x) i).symm
  · funext i; rw [← hcomm]
    change formalQSeriesConstEval (M i) (R_i i) (eℰ (eℰ.symm (s₀ (e𝒬 x))) i).1 = e𝒬 x i
    rw [eℰ.apply_symm_apply]; exact LinearMap.congr_fun (formalQSeriesConstEval_comp_split (M i) (R_i i)) (e𝒬 x i)
end CuspSplit
/-! ### 2. Projection-Formula Global Sections Equivalence (`eB`, `heB`) -/
section PushforwardSections
/-- Restrict a `G`-action on `M : Z.Modules` to a `Γ(Y, ⊤)`-linear action on `Γ(M, ⊤)` along `i : Z ⟶ Y`. -/
def restrictSectionsAction {Z Y : Scheme.{0}} {G : Type*} [Monoid G] (i : Z ⟶ Y)
    (M : Z.Modules) (ρM : G →* CategoryTheory.End M) :
    letI : Module Γ(Y, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) i.appTop.hom
    G →* Module.End Γ(Y, ⊤) Γ(M, ⊤) :=
  letI : Module Γ(Y, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) i.appTop.hom
  { toFun := fun g ↦
      { toFun := ((sectionsFunctor ⊤).map (ρM g).asHom).hom,
        map_add' := map_add ((sectionsFunctor ⊤).map (ρM g).asHom).hom,
        map_smul' := fun a x ↦ ((sectionsFunctor ⊤).map (ρM g).asHom).hom.map_smul (i.appTop a) x }
    map_one' := by ext x; change ((sectionsFunctor ⊤).map (ρM 1).asHom).hom x = x; rw [map_one, End.one_asHom, CategoryTheory.Functor.map_id]; rfl
    map_mul' := fun g h ↦ by
      ext x; change ((sectionsFunctor ⊤).map (ρM (g * h)).asHom).hom x =
        ((sectionsFunctor ⊤).map (ρM g).asHom).hom (((sectionsFunctor ⊤).map (ρM h).asHom).hom x)
      rw [map_mul, End.mul_asHom, CategoryTheory.Functor.map_comp]; rfl }
/-- Canonical `Γ(Y, ⊤)`-linear equivalence `Γ((pushforward i).obj M, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ(M, ⊤)`. -/
def pushforwardSectionsEquiv {Z Y : Scheme.{0}} (i : Z ⟶ Y) (M : Z.Modules) :
    letI : Module Γ(Y, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) i.appTop.hom
    Γ((pushforward i).obj M, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ(M, ⊤) :=
  letI : Module Γ(Y, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) i.appTop.hom
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
lemma pushforwardSectionsEquiv_sectionsAction {Z Y : Scheme.{0}} (i : Z ⟶ Y)
    (M : Z.Modules) (f : M ⟶ M) (b : Γ((pushforward i).obj M, ⊤)) :
    pushforwardSectionsEquiv i M (((sectionsFunctor ⊤).map ((pushforward i).map f)).hom b) =
      ((sectionsFunctor ⊤).map f).hom (pushforwardSectionsEquiv i M b) := rfl

/-- When `iBdry^* ℒ ≅ 𝒪_Z`, `Γ(ℒ^{⊗q} ⊗ (iBdry)_* M, ⊤)` is `Γ(Y, ⊤)`-linearly and
`G`-equivariantly isomorphic to `Γ(M, ⊤)` for every `q : ℕ`. -/
theorem nonempty_tensorPow_pushforward_sections_equiv_of_trivBdry {Z Y : Scheme.{0}}
    {G : Type*} [Monoid G] (iBdry : Z ⟶ Y) [IsClosedImmersion iBdry] (ℒ : InvertibleSheaf Y)
    (htriv : Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial Z))
    (M : Z.Modules) (ρM : G →* CategoryTheory.End M) (q : ℕ) :
    letI : Module Γ(Y, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) iBdry.appTop.hom
    ∃ e : Γ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward iBdry).obj M, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ(M, ⊤),
      IsEquivariant (sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry ρM)))
        (restrictSectionsAction iBdry M ρM) e.toLinearMap := by
  let _ : Module Γ(Y, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) iBdry.appTop.hom
  obtain ⟨e_proj, he_proj⟩ := exists_equivariant_globalSections_tensorPow_pushforward iBdry ℒ htriv M ρM q
  change IsEquivariant (sectionsAction ⊤ (pushforwardAction iBdry ρM))
    (sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry ρM))) e_proj.toLinearMap at he_proj
  let e_pf := pushforwardSectionsEquiv iBdry M
  refine ⟨e_proj.symm.trans e_pf, fun g ↦ LinearMap.ext fun x ↦ ?_⟩
  have h1 : e_proj.symm (sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry ρM)) g x) =
      sectionsAction ⊤ (pushforwardAction iBdry ρM) g (e_proj.symm x) := e_proj.injective <| by
    have h := LinearMap.congr_fun (he_proj g) (e_proj.symm x)
    exact (e_proj.apply_symm_apply _).trans
      (by simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e_proj.apply_symm_apply] using h.symm)
  exact congrArg e_pf h1

/-- Direct discharger for `LevelOneMinimalData.eB` and `heB` for all `q : ℕ` from `e₀ : B ≃+ Γ(M, ⊤)`. -/
theorem exists_equivariant_eB_of_trivBdry {Z Y : Scheme.{0}} {G : Type*} [Monoid G]
    (iBdry : Z ⟶ Y) [IsClosedImmersion iBdry] (ℒ : InvertibleSheaf Y)
    (htriv : Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial Z))
    (M : Z.Modules) (ρM : G →* CategoryTheory.End M)
    {B : Type} [AddCommGroup B] [Module Γ(Y, ⊤) B] (ρB : G →* Module.End Γ(Y, ⊤) B)
    (e₀ : B ≃+ Γ(M, ⊤)) (he₀_smul : ∀ (a : Γ(Y, ⊤)) b, e₀ (a • b) = iBdry.appTop a • e₀ b)
    (he₀_eq : ∀ g b, e₀ (ρB g b) = ((sectionsFunctor ⊤).map (ρM g).asHom).hom (e₀ b)) (q : ℕ) :
    ∃ e : B ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward iBdry).obj M, ⊤),
      IsEquivariant ρB (sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry ρM))) e.toLinearMap := by
  let _ : Module Γ(Y, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) iBdry.appTop.hom
  obtain ⟨e₁, he₁⟩ := nonempty_tensorPow_pushforward_sections_equiv_of_trivBdry iBdry ℒ htriv M ρM q
  let e₀L : B ≃ₗ[Γ(Y, ⊤)] Γ(M, ⊤) := { e₀ with map_smul' := fun a b ↦ he₀_smul a b }
  refine ⟨e₀L.trans e₁.symm, fun g ↦ LinearMap.ext fun b ↦ ?_⟩
  have h1 : e₁.symm (restrictSectionsAction iBdry M ρM g (e₀ b)) =
      sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry ρM)) g (e₁.symm (e₀ b)) :=
    e₁.injective <| by
      have h := LinearMap.congr_fun (he₁ g) (e₁.symm (e₀ b))
      exact (e₁.apply_symm_apply _).trans
        (by simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e₁.apply_symm_apply] using h.symm)
  exact (congrArg e₁.symm (he₀_eq g b)).trans h1

end PushforwardSections

/-! ### 3. `NarrowRayClassGroup 𝔫` Action on `C_pkSpace` and Boundary `tilde` Bridge -/
variable {F : Type} [Field F] [NumberField F]

private theorem scalarGL_mul_idele (x y : 𝔸ᶠ[𝓞 F, F]ˣ) : scalarGL (x * y) = scalarGL x * scalarGL y := by
  apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two]

private theorem C_pkSpace_act_eq_of_kernel {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {R : Type*} [CommRing R] {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R} (hφ : φ ∈ C_pkSpace p k 𝔫 R)
    {x y : 𝔸ᶠ[𝓞 F, F]ˣ} (hxy : ∃ γ : Fˣ, IsCongrOne (narrowRayModulus 𝔫) γ ∧
      toPrincipalIdeal (𝓞 F) F γ = toFractionalIdeal x * (toFractionalIdeal y)⁻¹)
    (hx_one : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (x : 𝔸ᶠ[𝓞 F, F]) v = 1)
    (hy_one : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (y : 𝔸ᶠ[𝓞 F, F]) v = 1) :
    (fun g ↦ φ (g * scalarGL x)) = (fun g ↦ φ (g * scalarGL y)) := by
  obtain ⟨γ, hγ, hγ_id⟩ := hxy
  let γ_𝔸 := unitEmbedding (𝓞 F) F γ; let u := (y * γ_𝔸)⁻¹ * x
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul, toFractionalIdeal_unitEmbedding, hγ_id]
    simp [mul_comm, mul_left_comm]
  have hu_int := (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v
    rw [FiniteAdeleRing.mul_apply, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hγ_inv := mem_congruenceSubgroup.mp ((congruenceSubgroup (narrowRayModulus 𝔫)).inv_mem (mem_congruenceSubgroup.mpr hγ))
      have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (γ⁻¹ : Fˣ) := by
        simp only [u, γ_𝔸, mul_inv_rev, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, hx_one v hv, hy_one v hv, inv_one, mul_one]
        rw [← coe_units_inv_apply, ← map_inv, unitEmbedding_apply]; rfl
      have hval := hγ_inv.valuation_sub_one_le (by simpa using hv)
      simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval
      have hsub : Valued.v (((⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ - 1 : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v) ≤
          WithZero.exp (-(FractionalIdeal.count F v 𝔫.1 : ℤ)) := by
        change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _
        rw [huv, ← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]
        change Valued.v ((((γ⁻¹ : Fˣ) : F) - 1 : F) : v.adicCompletion F) ≤ _
        rwa [v.valuedAdicCompletion_eq_valuation', FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2)]
      have hord := count_coe_toFractionalIdeal t v; rw [ht, FractionalIdeal.coe_mk0, adicOrd_def] at hord
      have hne : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 := (Valued.v).zero_iff.not.mpr (coe_units_apply_ne_zero t v)
      rw [valued_coe_units_inv_apply, ← WithZero.exp_log hne, ← neg_neg (Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v)).log, ← hord, WithZero.exp_neg, inv_inv]
      exact (mul_le_mul_of_nonneg_left hsub zero_le).trans (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one, one_mul]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp (Subtype.prop _) v)
  let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) γ
  have hγ_borel : γ_mat ∈ BorelPlus F := ⟨by rw [mem_GL2Plus_iff]; simp [γ_mat, sq], by simp [γ_mat]⟩
  have hnp : 0 < Algebra.norm ℚ (γ : F) := NumberField.norm_pos_of_isTotallyPositive γ.ne_zero
    (NumberField.isTotallyPositive_iff.mpr fun w hw ↦ hγ.pos (show ⟨w, hw⟩ ∈ (narrowRayModulus 𝔫).infinitePart from mem_narrowModulus_infinitePart _))
  have hdiag : diagEmb γ_mat = scalarGL γ_𝔸 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, γ_𝔸, unitEmbedding_apply]
  have hcomm_gl : ∀ z (a : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), a * scalarGL z = scalarGL z * a := fun z a ↦ by
    apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  ext g
  rw [show x = y * γ_𝔸 * u by simp [u, mul_assoc], scalarGL_mul_idele, scalarGL_mul_idele,
    ← mul_assoc, hφ.2.1 _ (scalarGL u) (scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem),
    show g * (scalarGL y * scalarGL γ_𝔸) = diagEmb γ_mat * (g * scalarGL y) by
      rw [hdiag, hcomm_gl γ_𝔸 (scalarGL y), ← mul_assoc, hcomm_gl γ_𝔸 g, mul_assoc],
    hφ.2.2 _ γ_mat hγ_borel, show borelSign k R γ_mat = 1 by unfold borelSign; simp [γ_mat, hnp], one_mul]

/-- `diamondCusp` on `C_pkSpace p k 𝔫 R` depends only on the narrow ray class of `𝔞`. -/
theorem diamondCusp_eq_of_rayClassMk_eq {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {R : Type*} [CommRing R] {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)}
    (heq : rayClassMk (narrowRayModulus 𝔫) 𝔞₁ = rayClassMk (narrowRayModulus 𝔫) 𝔞₂)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R} (hφ : φ ∈ C_pkSpace p k 𝔫 R) :
    diamondCusp 𝔫 𝔞₁ R φ = diamondCusp 𝔫 𝔞₂ R φ := by
  obtain ⟨γ, hγ, hγ_id⟩ := mem_ray_iff.mp ((rayClassMk_eq_one_iff (I := 𝔞₁ * 𝔞₂⁻¹)).mp (by rw [map_mul, map_inv, heq, mul_inv_cancel]))
  exact C_pkSpace_act_eq_of_kernel hφ ⟨γ, hγ, by rw [hγ_id, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele]; simp⟩
    (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 𝔞₁ hv) (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 𝔞₂ hv)

/-- Well-defined `NarrowRayClassGroup 𝔫`-representation on `C_pkSpace p k 𝔫 R` via `diamondCusp`. -/
def diamondCuspAction (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (R : Type*) [CommRing R] :
    NarrowRayClassGroup 𝔫 →* Module.End R (C_pkSpace p k 𝔫 R) where
  toFun g :=
    let 𝔞 := Classical.choose (rayClassMk_surjective (narrowRayModulus 𝔫) g)
    { toFun := fun φ ↦ ⟨diamondCusp 𝔫 𝔞 R φ.1, diamondCusp_mem_C_pkSpace 𝔞 φ.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r φ ↦ Subtype.ext (LinearMap.map_smul _ r _) }
  map_one' := by
    ext φ g
    have h1 := diamondCusp_eq_of_rayClassMk_eq (p := p) (k := k) (R := R)
      ((Classical.choose_spec (rayClassMk_surjective (narrowRayModulus 𝔫) 1)).trans (map_one (rayClassMk (narrowRayModulus 𝔫))).symm) φ.2
    have h0 := C_pkSpace_act_eq_of_kernel (x := primeToIdele 𝔫 1) (y := 1) φ.2
      ⟨1, mem_congruenceSubgroup.mp (congruenceSubgroup (narrowRayModulus 𝔫)).one_mem, by rw [map_one, toFractionalIdeal_primeToIdele]; simp⟩
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv) (fun _ _ ↦ by simp)
    have hact : diamondCusp 𝔫 (1 : idealsPrimeTo (narrowRayModulus 𝔫)) R φ.1 g = φ.1 g := by
      change φ.1 (g * scalarGL (primeToIdele 𝔫 1)) = φ.1 g
      rw [congrFun h0 g, show scalarGL (F := F) 1 = 1 from map_one _, mul_one]
    exact (congrFun h1 g).trans hact
  map_mul' g₁ g₂ := by
    ext φ g
    let 𝔞₁ := Classical.choose (rayClassMk_surjective (narrowRayModulus 𝔫) g₁)
    let 𝔞₂ := Classical.choose (rayClassMk_surjective (narrowRayModulus 𝔫) g₂)
    have heq := diamondCusp_eq_of_rayClassMk_eq (p := p) (k := k) (R := R)
      ((Classical.choose_spec (rayClassMk_surjective (narrowRayModulus 𝔫) (g₁ * g₂))).trans
        (by rw [← Classical.choose_spec (rayClassMk_surjective (narrowRayModulus 𝔫) g₁),
          ← Classical.choose_spec (rayClassMk_surjective (narrowRayModulus 𝔫) g₂), ← map_mul])) φ.2
    have hxy := C_pkSpace_act_eq_of_kernel (x := primeToIdele 𝔫 (𝔞₁ * 𝔞₂))
      (y := primeToIdele 𝔫 𝔞₁ * primeToIdele 𝔫 𝔞₂) φ.2
      ⟨1, mem_congruenceSubgroup.mp (congruenceSubgroup (narrowRayModulus 𝔫)).one_mem,
        by rw [map_one, toFractionalIdeal_primeToIdele, map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele]; simp⟩
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 (𝔞₁ * 𝔞₂) hv)
      (fun v hv ↦ by simp [primeToIdele_apply_eq_one 𝔫 𝔞₁ hv, primeToIdele_apply_eq_one 𝔫 𝔞₂ hv])
    refine (congrFun heq g).trans ?_
    change φ.1 (g * scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))) = φ.1 (g * scalarGL (primeToIdele 𝔫 𝔞₁) * scalarGL (primeToIdele 𝔫 𝔞₂))
    rw [congrFun hxy g, scalarGL_mul_idele, mul_assoc]

@[simp]
theorem diamondCuspAction_rayClassMk {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {R : Type*} [CommRing R] (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (φ : C_pkSpace p k 𝔫 R) :
    (diamondCuspAction p k 𝔫 R (rayClassMk (narrowRayModulus 𝔫) 𝔞) φ).1 = diamondCusp 𝔫 𝔞 R φ.1 :=
  diamondCusp_eq_of_rayClassMk_eq (Classical.choose_spec
    (rayClassMk_surjective (narrowRayModulus 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞))) φ.2

/-- Induced `G`-action on `tilde (ModuleCat.of A M)` from a `G`-representation on `M`. -/
def tildeAction {A : Type} [CommRing A] {G : Type*} [Monoid G]
    {M : Type} [AddCommGroup M] [Module A M] (ρM : G →* Module.End A M) :
    G →* CategoryTheory.End (tilde (R := .of A) (ModuleCat.of A M)) where
  toFun g := CategoryTheory.End.of (tilde.map (ModuleCat.ofHom (ρM g)))
  map_one' := CategoryTheory.End.ext <| by
    rw [CategoryTheory.End.one_asHom]
    have hid : ModuleCat.ofHom (ρM 1) = 𝟙 (ModuleCat.of A M) := by rw [map_one]; rfl
    exact (congrArg (tilde.map (R := .of A)) hid).trans tilde.map_id
  map_mul' g h := CategoryTheory.End.ext <| by
    rw [CategoryTheory.End.mul_asHom]
    have hcomp : ModuleCat.ofHom (ρM (g * h)) = ModuleCat.ofHom (ρM h) ≫ ModuleCat.ofHom (ρM g) := by
      rw [map_mul]; rfl
    exact (congrArg (tilde.map (R := .of A)) hcomp).trans (tilde.map_comp _ _)

theorem tilde_C_pkSpace_isQuasicoherent_and_isFiniteType [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (R : Type) [CommRing R] [IsNoetherianRing R] :
    (tilde (R := .of R) (ModuleCat.of R (C_pkSpace p k 𝔫 R))).IsQuasicoherent ∧
      (tilde (R := .of R) (ModuleCat.of R (C_pkSpace p k 𝔫 R))).IsFiniteType :=
  ⟨inferInstance, @ModuleCat.isFiniteType_tilde (.of R) _ (moduleFinite_C_pkSpace P p k 𝔫 R)⟩

theorem exists_cusp_finite_orbit_tilde_mono [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (R : Type) [CommRing R] :
    ∃ (I : Type) (_ : Fintype I) (ι : tilde (R := .of R) (ModuleCat.of R (C_pkSpace p k 𝔫 R)) ⟶
      tilde (R := .of R) (ModuleCat.of R (I → R))), Mono ι := by
  obtain ⟨I, hI, e, he⟩ := exists_cusp_finite_orbit_equiv_C_pkSpace P p k 𝔫 R
  have : Mono (ModuleCat.ofHom e) := (ModuleCat.mono_iff_injective _).mpr he
  exact ⟨I, hI, tilde.map (ModuleCat.ofHom e), inferInstance⟩
/-- Connect a boundary `A`-module `M` (on `Spec (.of A)`) isomorphic to `C_pkSpace p k 𝔫 R`
to `Γ((iBdry)_* (M^~), ⊤)`, discharging `LevelOneMinimalData.eB_cusp`, `eB_smul`, `eB_diamond`. -/
def cuspBoundaryModule_equiv_C_pkSpace {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    (ρM : NarrowRayClassGroup 𝔫 →* Module.End A M) (eM : M ≃ₗ[R] C_pkSpace p k 𝔫 R)
    (heM : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (m : M),
      (eM (ρM (rayClassMk (narrowRayModulus 𝔫) 𝔞) m)).1 = diamondCusp 𝔫 𝔞 R (eM m).1)
    {Y : Scheme.{0}} (iBdry : Spec (.of A) ⟶ Y) (eR : R →+* Γ(Y, ⊤))
    (hiR : ∀ r : R, iBdry.appTop (eR r) = (Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r)) :
    let B := Γ((pushforward iBdry).obj (tilde (R := .of A) (ModuleCat.of A M)), ⊤)
    { eB_cusp : B ≃ C_pkSpace p k 𝔫 R //
      (∀ (r : R) (b : B), eB_cusp (eR r • b) = r • eB_cusp b) ∧
      (∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (b : B),
        (eB_cusp (sectionsAction ⊤ (pushforwardAction iBdry (tildeAction ρM))
          (rayClassMk (narrowRayModulus 𝔫) 𝔞) b)).1 = diamondCusp 𝔫 𝔞 R (eB_cusp b).1) } := by
  let N := tilde (R := .of A) (ModuleCat.of A M)
  let _ : Module Γ(Y, ⊤) Γ(N, ⊤) := Module.compHom Γ(N, ⊤) iBdry.appTop.hom
  let e_pf := pushforwardSectionsEquiv iBdry N
  let e_top := tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A M)
  let e_M : Γ(N, ⊤) ≃+ M :=
    { toFun := e_top.inv.hom, invFun := e_top.hom.hom,
      left_inv := ConcreteCategory.congr_hom e_top.inv_hom_id,
      right_inv := ConcreteCategory.congr_hom e_top.hom_inv_id, map_add' := map_add e_top.inv.hom }
  refine ⟨(e_pf.toAddEquiv.trans e_M).toEquiv.trans eM.toEquiv, fun r b ↦ ?_, fun 𝔞 b ↦ ?_⟩
  · have hid : (Spec (.of A)).presheaf.map (⊤ : (Spec (.of A)).Opens).leTop.op = 𝟙 _ := by rw [show (⊤ : (Spec (.of A)).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _]; exact (Spec (.of A)).presheaf.map_id _
    have h1 : eR r • e_pf b = ((Spec (.of A)).presheaf.map (⊤ : (Spec (.of A)).Opens).leTop.op)
        ((Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r)) • e_pf b := by
      rw [hid, CategoryTheory.id_apply, ← hiR r]; rfl
    have hm : e_top.inv.hom (eR r • e_pf b) = r • e_top.inv.hom (e_pf b) := by
      rw [h1, ← Scheme.Modules.smul_Spec_def (M := N) (U := ⊤) (algebraMap R A r) (e_pf b)]
      exact (e_top.inv.hom.map_smul (algebraMap R A r) (e_pf b)).trans (algebraMap_smul A r _)
    exact (congrArg (fun z ↦ eM (e_top.inv.hom z)) (e_pf.map_smul (eR r) b)).trans
      ((congrArg eM hm).trans (eM.map_smul r _))
  · set g := rayClassMk (narrowRayModulus 𝔫) 𝔞
    let f : ModuleCat.of A M ⟶ ModuleCat.of A M := ModuleCat.ofHom (ρM g)
    have h0 : sectionsAction ⊤ (pushforwardAction iBdry (tildeAction ρM)) g b =
        ((sectionsFunctor ⊤).map ((pushforward iBdry).map (tilde.map f))).hom b := rfl
    have hpf := pushforwardSectionsEquiv_sectionsAction iBdry N (tilde.map f) b
    have hinj : Function.Injective e_top.hom.hom := fun u v huv ↦
      (ConcreteCategory.congr_hom e_top.hom_inv_id u).symm.trans
        ((congrArg e_top.inv.hom huv).trans (ConcreteCategory.congr_hom e_top.hom_inv_id v))
    have h2 (m : M) : e_top.hom.hom m = tilde.toOpen (R := .of A) (ModuleCat.of A M) ⊤ m :=
      ConcreteCategory.congr_hom (tilde.isoTop_hom (R := .of A) (ModuleCat.of A M)) m
    have h_l : e_top.hom.hom (e_M (((sectionsFunctor ⊤).map (tilde.map f)).hom (e_pf b))) =
        ((tilde.map f).val.app (.op ⊤)) (e_pf b) := ConcreteCategory.congr_hom e_top.inv_hom_id _
    have h_x : e_pf b = e_top.hom.hom (e_M (e_pf b)) := (ConcreteCategory.congr_hom e_top.inv_hom_id (e_pf b)).symm
    have htop : e_M (((sectionsFunctor ⊤).map (tilde.map f)).hom (e_pf b)) = ρM g (e_M (e_pf b)) :=
      hinj <| h_l.trans ((congrArg ((tilde.map f).val.app (.op ⊤)) (h_x.trans (h2 (e_M (e_pf b))))).trans
        ((tilde_map_val_app_toOpen (R := .of A) f ⊤ (e_M (e_pf b))).trans (h2 (ρM g (e_M (e_pf b)))).symm))
    change (eM (e_M (e_pf (sectionsAction ⊤ (pushforwardAction iBdry (tildeAction ρM)) g b)))).1 = _
    rw [h0, hpf, htop]; exact heM 𝔞 (e_M (e_pf b))
end Lib.HilbertModularForms.Geometry.Engine
