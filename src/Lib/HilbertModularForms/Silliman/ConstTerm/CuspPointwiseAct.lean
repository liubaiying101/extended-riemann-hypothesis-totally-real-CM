module

public import Lib.HilbertModularForms.Geometry.Engine.CuspPUnramBasis
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspSplitBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspStabilizerInvariants
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Pointwise Cusp Action `cuspPointwiseAct` and Global Module `cuspGlobalModule`

Constructs the pointwise `R`-algebra action of `(CuspPUnramFin p 𝔫 → R)` on `C_pkSpace p k 𝔫 R`
and its `Γ(Y, ⊤)`-module structure `cuspGlobalModule` along `iBdry : Spec A ⟶ Y`, together with
the odd-weight linear equivalence `C_pkSpace_odd_linearEquiv` and `diamondCuspAction` equivariance.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section CuspPointwise

variable {F : Type} [Field F] [NumberField F]

/-- Equivalence `C_pkSpace p k₁ 𝔫 R ≃ₗ[R] C_pkSpace p k₂ 𝔫 R` between any two odd weights. -/
def C_pkSpace_odd_linearEquiv (p : ℕ) {k₁ k₂ : ℤ} (h₁ : ¬ Even k₁) (h₂ : ¬ Even k₂)
    (𝔫 : (Ideal (𝓞 F))⁰) (R : Type*) [CommRing R] :
    C_pkSpace p k₁ 𝔫 R ≃ₗ[R] C_pkSpace p k₂ 𝔫 R :=
  LinearEquiv.ofEq _ _ (C_pkSpace_odd_eq p h₁ h₂ 𝔫 R)

/-- `C_pkSpace_odd_linearEquiv` is `NarrowRayClassGroup 𝔫`-equivariant for `diamondCuspAction`. -/
theorem C_pkSpace_odd_linearEquiv_diamond (p : ℕ) {k₁ k₂ : ℤ} (h₁ : ¬ Even k₁) (h₂ : ¬ Even k₂)
    (𝔫 : (Ideal (𝓞 F))⁰) (R : Type*) [CommRing R] (g : NarrowRayClassGroup 𝔫)
    (x : C_pkSpace p k₁ 𝔫 R) :
    C_pkSpace_odd_linearEquiv p h₁ h₂ 𝔫 R (diamondCuspAction p k₁ 𝔫 R g x) =
      diamondCuspAction p k₂ 𝔫 R g (C_pkSpace_odd_linearEquiv p h₁ h₂ 𝔫 R x) := by
  obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
  apply Subtype.ext
  change (diamondCuspAction p k₁ 𝔫 R (rayClassMk (narrowRayModulus 𝔫) 𝔞) x).1 =
    (diamondCuspAction p k₂ 𝔫 R (rayClassMk (narrowRayModulus 𝔫) 𝔞)
      (C_pkSpace_odd_linearEquiv p h₁ h₂ 𝔫 R x)).1
  rw [diamondCuspAction_rayClassMk, diamondCuspAction_rayClassMk]
  rfl

private lemma mkAdelicCusp_mul_K1 {𝔫 : (Ideal (𝓞 F))⁰} (g u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hu : u ∈ K1 𝔫) : mkAdelicCusp 𝔫 (g * u) = mkAdelicCusp 𝔫 g :=
  Quotient.sound ⟨1, one_mem _, u⁻¹, inv_mem hu, by
    rw [map_one, one_mul, mul_assoc, mul_inv_cancel, mul_one]⟩

private lemma mkAdelicCusp_borel_mul {𝔫 : (Ideal (𝓞 F))⁰} (b : GL (Fin 2) F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hb : b ∈ BorelPlus F) :
    mkAdelicCusp 𝔫 (diagEmb b * g) = mkAdelicCusp 𝔫 g :=
  Quotient.sound ⟨b⁻¹, inv_mem hb, 1, one_mem _, by
    rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_one]⟩

/-- Pointwise `R`-algebra action of `(CuspPUnramFin p 𝔫 → R)` on `C_pkSpace p k 𝔫 R` for ANY
weight `k : ℤ` (works even when `Y_base` has multiple connected components). -/
def cuspPointwiseAct {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {R : Type*} [CommRing R] :
    (CuspPUnramFin p 𝔫 → R) →ₐ[R] Module.End R (C_pkSpace p k 𝔫 R) where
  toFun f :=
    { toFun := fun φ ↦
        ⟨fun g ↦ open Classical in
            if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then f ⟨mkAdelicCusp 𝔫 g, h⟩ * φ.1 g else 0,
          fun g hg ↦ by classical simp [hg],
          fun g u hu ↦ by
            classical
            dsimp only
            have hm := mkAdelicCusp_mul_K1 g u hu
            by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
            · have hg' : mkAdelicCusp 𝔫 (g * u) ∈ CuspPUnram p 𝔫 := hm.symm ▸ hg
              simp only [hg, hg', ↓reduceDIte, φ.2.2.1 g u hu]
              congr 2; exact Subtype.ext hm
            · have hg' : mkAdelicCusp 𝔫 (g * u) ∉ CuspPUnram p 𝔫 := by rwa [hm]
              simp only [hg, hg', ↓reduceDIte],
          fun g b hb ↦ by
            classical
            dsimp only
            have hm := mkAdelicCusp_borel_mul (𝔫 := 𝔫) b g hb
            by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
            · have hg' : mkAdelicCusp 𝔫 (diagEmb b * g) ∈ CuspPUnram p 𝔫 := hm.symm ▸ hg
              simp only [hg, hg', ↓reduceDIte, φ.2.2.2 g b hb]
              have hsub : (⟨mkAdelicCusp 𝔫 (diagEmb b * g), hg'⟩ : CuspPUnramFin p 𝔫) =
                  ⟨mkAdelicCusp 𝔫 g, hg⟩ := Subtype.ext hm
              rw [hsub]; ring
            · have hg' : mkAdelicCusp 𝔫 (diagEmb b * g) ∉ CuspPUnram p 𝔫 := by rwa [hm]
              simp only [hg, hg', ↓reduceDIte, mul_zero]⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext <| funext fun g ↦ by
        classical
        change (if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then f ⟨_, h⟩ * (φ₁.1 g + φ₂.1 g) else 0) =
          (if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then f ⟨_, h⟩ * φ₁.1 g else 0) +
          (if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then f ⟨_, h⟩ * φ₂.1 g else 0)
        split_ifs <;> [exact mul_add _ _ _; exact (add_zero 0).symm]
      map_smul' := fun r φ ↦ Subtype.ext <| funext fun g ↦ by
        classical
        change (if h : _ then _ else 0) = r * (if h : _ then _ else 0)
        split_ifs
        · change _ * (r * _) = _; ring
        · simp }
  map_one' := by
    ext φ g; classical
    change (if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then 1 * φ.1 g else 0) = φ.1 g
    split_ifs with hg
    · exact one_mul _
    · exact (φ.2.1 g hg).symm
  map_mul' f₁ f₂ := by
    ext φ g; classical
    change (if h : _ then (f₁ _ * f₂ _) * φ.1 g else 0) =
      if h : _ then f₁ _ * (if h' : _ then f₂ _ * φ.1 g else 0) else 0
    split_ifs <;> [ring; rfl]
  map_zero' := by ext φ g; classical simp
  map_add' f₁ f₂ := by
    ext φ g; classical
    change (if h : _ then (f₁ _ + f₂ _) * φ.1 g else 0) =
      (if h : _ then f₁ _ * φ.1 g else 0) + (if h : _ then f₂ _ * φ.1 g else 0)
    split_ifs <;> [exact add_mul _ _ _; exact (add_zero 0).symm]
  commutes' r := by
    ext φ g; classical
    change (if h : _ then r * φ.1 g else 0) = r * φ.1 g
    split_ifs with hg
    · rfl
    · rw [φ.2.1 g hg, mul_zero]

/-- Ring homomorphism `Γ(Y, ⊤) →+* A` induced by `iBdry : Spec (.of A) ⟶ Y`. -/
def iBdryGlobalToA {A : Type} [CommRing A] {Y : Scheme.{0}} (iBdry : Spec (.of A) ⟶ Y) :
    Γ(Y, ⊤) →+* A :=
  ((Scheme.ΓSpecIso (.of A)).hom.hom).comp iBdry.appTop.hom

/-- `Γ(Y, ⊤)`-module structure on `C_pkSpace p k 𝔫 R` induced by `iBdry : Spec (.of A) ⟶ Y` and
`σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R)` (handles arbitrary disconnected `Y_base`). -/
@[instance_reducible]
def cuspGlobalModule {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] {Y : Scheme.{0}} (iBdry : Spec (.of A) ⟶ Y)
    (σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R)) : Module Γ(Y, ⊤) (C_pkSpace p k 𝔫 R) :=
  Module.compHom _ (((cuspPointwiseAct k).comp σ_cusp).toRingHom.comp (iBdryGlobalToA iBdry))

/-- A `NarrowRayClassGroup 𝔫`-invariant function `f : CuspPUnramFin p 𝔫 → R` commutes with
`diamondCuspAction` under `cuspPointwiseAct`. -/
theorem cuspPointwiseAct_diamond {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {R : Type*} [CommRing R]
    (f : CuspPUnramFin p 𝔫 → R)
    (hf : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      f ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = f ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (g : NarrowRayClassGroup 𝔫) (φ : C_pkSpace p k 𝔫 R) :
    cuspPointwiseAct k f (diamondCuspAction p k 𝔫 R g φ) =
      diamondCuspAction p k 𝔫 R g (cuspPointwiseAct k f φ) := by
  classical
  obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
  apply Subtype.ext; funext x
  change (if h : mkAdelicCusp 𝔫 x ∈ CuspPUnram p 𝔫 then
      f ⟨mkAdelicCusp 𝔫 x, h⟩ * (diamondCuspAction p k 𝔫 R (rayClassMk (narrowRayModulus 𝔫) 𝔞) φ).1 x
    else 0) = (diamondCuspAction p k 𝔫 R (rayClassMk (narrowRayModulus 𝔫) 𝔞)
      (cuspPointwiseAct k f φ)).1 x
  rw [diamondCuspAction_rayClassMk, diamondCuspAction_rayClassMk]
  change (if h : mkAdelicCusp 𝔫 x ∈ CuspPUnram p 𝔫 then
      f ⟨mkAdelicCusp 𝔫 x, h⟩ * φ.1 (x * scalarGL (primeToIdele 𝔫 𝔞)) else 0) =
    (if h' : mkAdelicCusp 𝔫 (x * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫 then
      f ⟨mkAdelicCusp 𝔫 (x * scalarGL (primeToIdele 𝔫 𝔞)), h'⟩ *
        φ.1 (x * scalarGL (primeToIdele 𝔫 𝔞)) else 0)
  have hiff : mkAdelicCusp 𝔫 (x * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫 ↔
      mkAdelicCusp 𝔫 x ∈ CuspPUnram p 𝔫 :=
    mem_CuspPUnram_mul_scalarGL_iff p 𝔫 (primeToIdele 𝔫 𝔞) x
  by_cases hg : mkAdelicCusp 𝔫 x ∈ CuspPUnram p 𝔫
  · have hg' : mkAdelicCusp 𝔫 (x * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫 := hiff.mpr hg
    simp only [hg, hg', ↓reduceDIte, hf 𝔞 x hg hg']
  · have hg' : mkAdelicCusp 𝔫 (x * scalarGL (primeToIdele 𝔫 𝔞)) ∉ CuspPUnram p 𝔫 :=
      mt hiff.mp hg
    simp only [hg, hg', ↓reduceDIte]

end CuspPointwise

end Lib.HilbertModularForms.Silliman.ConstTerm
