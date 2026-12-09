module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
public import Lib.HilbertModularForms.Silliman.IsotypicSheaf
import Mathlib.Tactic.TypeStar

/-!
# `G`-Equivariant Splittings of Formal `q`-Series Constant-Term Maps (`Sil24Prop82Geom.hsplit`)

Constructs the canonical constant-series splittings of `FormalQSeries`, `FormalRingQ0`, and
`FormalModuleQk`, establishes `G`-equivariant splitting lemmas for finite-product cusp bundles,
subsingleton (non-cusp) stalks, and transport along ring and semilinear module equivalences.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry NumberField Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Silliman
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section FormalSeriesSplit
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical `R`-algebra structure on `FormalQSeries F M R` via `FormalQSeries.constHom`. -/
instance instAlgebraFormalQSeries (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (R : Type*) [CommRing R] :
    Algebra R (FormalQSeries F M R) :=
  (FormalQSeries.constHom (F := F) (M := M)).toAlgebra

/-- `R`-linear constant-term evaluation `f ↦ f(0)` on `FormalQSeries F M R`. -/
def formalQSeriesConstEval (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (R : Type*) [CommRing R] :
    FormalQSeries F M R →ₗ[R] R where
  toFun := FormalQSeries.constCoeffHom
  map_add' := map_add _
  map_smul' r f := by
    change FormalQSeries.constCoeffHom (FormalQSeries.constHom r * f) =
      r * FormalQSeries.constCoeffHom f
    rw [map_mul]
    have hc : FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) r) = r := by
      classical exact ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn
    rw [hc]

/-- `R`-linear constant-series section `r ↦ r · q^0` into `FormalQSeries F M R`. -/
def formalQSeriesConstSplit (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (R : Type*) [CommRing R] :
    R →ₗ[R] FormalQSeries F M R where
  toFun := FormalQSeries.constHom
  map_add' := map_add _
  map_smul' r x := map_mul (FormalQSeries.constHom (F := F) (M := M)) r x

theorem constHom_mem_formalRingQ0 (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {R : Type*} [CommRing R] (r : R) :
    FormalQSeries.constHom (F := F) (M := M) r ∈ FormalRingQ0 M U hU R := by
  classical
  intro u
  ext ν
  have hi : PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν = PosSupport.zero M ↔
      ν = PosSupport.zero M := by
    simp [Subtype.ext_iff, PosSupport.smulUnit, PosSupport.zero, Units.ne_zero]
  change (if PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν = PosSupport.zero M then r else 0) =
    if ν = PosSupport.zero M then r else 0
  simp [hi]

theorem constHom_mem_formalModuleQk (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {ε : U →* ℤˣ} {k : ℤ} {R : Type*} [CommRing R]
    (hadm : ∀ u : U, ((ε u ^ k : ℤˣ) : R) = 1) (r : R) :
    FormalQSeries.constHom (F := F) (M := M) r ∈ FormalModuleQk M U hU ε k R := by
  intro u
  rw [constHom_mem_formalRingQ0 M U hU r u]
  ext ν
  simp [hadm u]

omit [NumberField F] [NumberField.IsTotallyReal F] in
theorem cast_zpow_eq_one_of_isKAdmissible {U : Subgroup (𝓞 F)ˣ} {ε : U →* ℤˣ} {k : ℤ}
    (hadm : IsKAdmissible k ε) (R : Type*) [CommRing R] (u : U) :
    ((ε u ^ k : ℤˣ) : R) = 1 := by
  simp [hadm u]

omit [NumberField F] [NumberField.IsTotallyReal F] in
theorem cast_zpow_eq_one_of_two_zsmul_eq_zero {U : Subgroup (𝓞 F)ˣ} (ε : U →* ℤˣ) (k : ℤ)
    {R : Type*} [CommRing R] (h2 : ∀ r : R, (2 : ℤ) • r = 0) (u : U) :
    ((ε u ^ k : ℤˣ) : R) = 1 := by
  have h2' : (2 : R) = 0 := by simpa using h2 1
  rcases Int.isUnit_iff.mp (ε u ^ k).isUnit with h | h
  · simp [show ε u ^ k = 1 from Units.ext h]
  · have hneg : ε u ^ k = -1 := Units.ext h
    rw [hneg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2']

theorem formalQSeriesConstEval_comp_split (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (R : Type*) [CommRing R] :
    formalQSeriesConstEval M R ∘ₗ formalQSeriesConstSplit M R = LinearMap.id := by
  refine LinearMap.ext fun r ↦ ?_
  change FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) r) = r
  classical exact ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn

end FormalSeriesSplit

section EquivariantSplit
variable {A : Type*} [CommRing A] {G : Type*} [Monoid G]

theorem exists_equivariant_split_of_subsingleton {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Subsingleton N]
    (ρM : G →* Module.End A M) (ρN : G →* Module.End A N) (f : M →ₗ[A] N) :
    ∃ s : N →ₗ[A] M, IsEquivariant ρN ρM s ∧ f ∘ₗ s = LinearMap.id :=
  ⟨0, fun _ ↦ by simp, by ext x; exact Subsingleton.elim _ _⟩

theorem exists_equivariant_split_pi {I : Type*} {M N : I → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
    (ρM : G →* Module.End A (∀ i, M i)) (ρN : G →* Module.End A (∀ i, N i))
    (f : ∀ i, M i →ₗ[A] N i) (s : ∀ i, N i →ₗ[A] M i) (hfs : ∀ i, f i ∘ₗ s i = LinearMap.id)
    (heq : ∀ g (x : ∀ i, N i) i, s i ((ρN g x) i) = (ρM g (fun j ↦ s j (x j))) i) :
    ∃ S : (∀ i, N i) →ₗ[A] (∀ i, M i), IsEquivariant ρN ρM S ∧
      (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)) ∘ₗ S = LinearMap.id :=
  ⟨LinearMap.pi fun i ↦ (s i).comp (LinearMap.proj i),
    fun g ↦ LinearMap.ext fun x ↦ funext fun i ↦ heq g x i,
    LinearMap.ext fun x ↦ funext fun i ↦ LinearMap.congr_fun (hfs i) (x i)⟩

theorem exists_equivariant_split_of_equiv {M₁ N₁ M₂ N₂ : Type*}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup N₁] [Module A N₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup N₂] [Module A N₂]
    {ρM₁ : G →* Module.End A M₁} {ρN₁ : G →* Module.End A N₁}
    {ρM₂ : G →* Module.End A M₂} {ρN₂ : G →* Module.End A N₂}
    {f₁ : M₁ →ₗ[A] N₁} {f₂ : M₂ →ₗ[A] N₂}
    (eM : M₁ ≃ₗ[A] M₂) (eN : N₁ ≃ₗ[A] N₂)
    (heM : IsEquivariant ρM₁ ρM₂ eM.toLinearMap) (heN : IsEquivariant ρN₁ ρN₂ eN.toLinearMap)
    (hcomm : f₂ ∘ₗ eM.toLinearMap = eN.toLinearMap ∘ₗ f₁)
    (hsplit : ∃ s₁ : N₁ →ₗ[A] M₁, IsEquivariant ρN₁ ρM₁ s₁ ∧ f₁ ∘ₗ s₁ = LinearMap.id) :
    ∃ s₂ : N₂ →ₗ[A] M₂, IsEquivariant ρN₂ ρM₂ s₂ ∧ f₂ ∘ₗ s₂ = LinearMap.id := by
  obtain ⟨s₁, hs₁, hfs₁⟩ := hsplit
  refine ⟨eM.toLinearMap ∘ₗ s₁ ∘ₗ eN.symm.toLinearMap, fun g ↦ LinearMap.ext fun y ↦ ?_,
    LinearMap.ext fun y ↦ ?_⟩
  · have hy : eN.symm (ρN₂ g y) = ρN₁ g (eN.symm y) := eN.injective <| by
      have h := LinearMap.congr_fun (heN g) (eN.symm y)
      simpa using h.symm
    have h1 := LinearMap.congr_fun (hs₁ g) (eN.symm y)
    have h2 := LinearMap.congr_fun (heM g) (s₁ (eN.symm y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
    rw [hy, h1, h2]
  · have hc := LinearMap.congr_fun hcomm (s₁ (eN.symm y))
    have hs := LinearMap.congr_fun hfs₁ (eN.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at hc hs ⊢
    rw [hc, hs, eN.apply_symm_apply]

theorem exists_equivariant_split_of_ringEquiv {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    {M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module A₁ M₁] [AddCommGroup N₁] [Module A₁ N₁]
    [AddCommGroup M₂] [Module A₂ M₂] [AddCommGroup N₂] [Module A₂ N₂] (e : A₁ ≃+* A₂)
    {ρM₁ : G →* Module.End A₁ M₁} {ρN₁ : G →* Module.End A₁ N₁}
    {ρM₂ : G →* Module.End A₂ M₂} {ρN₂ : G →* Module.End A₂ N₂}
    {f₁ : M₁ →ₗ[A₁] N₁} {f₂ : M₂ →ₗ[A₂] N₂} (eM : M₁ ≃+ M₂) (eN : N₁ ≃+ N₂)
    (heM_smul : ∀ r x, eM (r • x) = e r • eM x) (heN_smul : ∀ r y, eN (r • y) = e r • eN y)
    (heM : ∀ g x, eM (ρM₁ g x) = ρM₂ g (eM x)) (heN : ∀ g y, eN (ρN₁ g y) = ρN₂ g (eN y))
    (hcomm : ∀ x, f₂ (eM x) = eN (f₁ x))
    (hsplit : ∃ s₁ : N₁ →ₗ[A₁] M₁, IsEquivariant ρN₁ ρM₁ s₁ ∧ f₁ ∘ₗ s₁ = LinearMap.id) :
    ∃ s₂ : N₂ →ₗ[A₂] M₂, IsEquivariant ρN₂ ρM₂ s₂ ∧ f₂ ∘ₗ s₂ = LinearMap.id := by
  obtain ⟨s₁, hs₁, hfs₁⟩ := hsplit
  let s₂ : N₂ →ₗ[A₂] M₂ :=
    { toFun := fun y ↦ eM (s₁ (eN.symm y))
      map_add' := fun x y ↦ by simp
      map_smul' := fun r y ↦ by
        obtain ⟨r₁, rfl⟩ := e.surjective r
        have hy : eN.symm (e r₁ • y) = r₁ • eN.symm y := eN.injective (by simp [heN_smul])
        simp [hy, heM_smul] }
  refine ⟨s₂, fun g ↦ LinearMap.ext fun y ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
  · have hy : eN.symm (ρN₂ g y) = ρN₁ g (eN.symm y) :=
      eN.injective (by simp [heN])
    have h1 := LinearMap.congr_fun (hs₁ g) (eN.symm y)
    simp only [LinearMap.comp_apply] at h1
    change eM (s₁ (eN.symm (ρN₂ g y))) = ρM₂ g (eM (s₁ (eN.symm y)))
    rw [hy, h1, heM]
  · have hs : f₁ (s₁ (eN.symm y)) = eN.symm y := LinearMap.congr_fun hfs₁ (eN.symm y)
    simp [s₂, hcomm, hs]

theorem exists_equivariant_split_adicCompletion_of_subsingleton {Y : Scheme.{0}}
    {ℰ 𝒬 : Y.Modules} (ρℰ : G →* CategoryTheory.End ℰ) (ρ𝒬 : G →* CategoryTheory.End 𝒬)
    (φ : ℰ ⟶ 𝒬) (y : Y) [Subsingleton (𝒬.presheaf.stalk y)] :
    ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (𝒬.presheaf.stalk y) →ₗ[
        AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y)]
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
      IsEquivariant (adicCompletionAction _ (stalkAction y ρ𝒬))
        (adicCompletionAction _ (stalkAction y ρℰ)) s ∧
      AdicCompletion.map (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (φ.stalkₗ y) ∘ₗ s =
        LinearMap.id := by
  have : Subsingleton
      (AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (𝒬.presheaf.stalk y)) :=
    ⟨fun _ _ ↦ AdicCompletion.ext fun _ ↦ Subsingleton.elim _ _⟩
  exact exists_equivariant_split_of_subsingleton _ _ _

end EquivariantSplit

end Lib.HilbertModularForms.Geometry.Engine
