module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.Tactic.Lemma

/-!
# Valuation Sandwich at a Codimension-One Point

Let `L` be an invertible sheaf on an integral scheme `X`, `ϖ` a nonzero global function, and `η`
a point with `ϖ(η) = 0`. In the application `X = U_formal`, `ϖ = p` and `η` is the generic point
of the special fibre `V(p) ⊂ U_formal`. Relations `ϖ^a • s = (ϖ^b * h) • σ` between global
sections are compared at the stalk of `η`:

* `le_of_smul_eq_of_mem_nonvanishingLocus`: if `s` generates `L` at `η`, then `b ≤ a`.
* `le_of_smul_eq_of_isUnit`: if `σ` generates `L` at `η` and `h(η) ≠ 0`, then `a ≤ b`.
* `smul_eq_of_sandwich`: both together give `s = h • σ`, so the trivialising section `σ` equals
  `s / h` with no `ϖ`-power factor.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

universe u

variable {X : Scheme.{u}} [IsIntegral X] (L : X.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

omit [IsIntegral X] [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] in
/-- Germs at `η` of a relation `ϖ^a • s = (ϖ^b * h) • σ` of global sections. -/
private lemma germ_rel {s σ : Γ(L, ⊤)} {ϖ h : Γ(X, ⊤)} {a b : ℕ}
    (hrel : ϖ ^ a • s = (ϖ ^ b * h) • σ) (η : X) :
    X.presheaf.germ ⊤ η trivial ϖ ^ a • L.presheaf.germ ⊤ η trivial s =
      (X.presheaf.germ ⊤ η trivial ϖ ^ b * X.presheaf.germ ⊤ η trivial h) •
        L.presheaf.germ ⊤ η trivial σ := by
  have := congrArg (L.presheaf.germ ⊤ η trivial) hrel
  rw [Scheme.Modules.germ_smul L η ⊤ trivial, Scheme.Modules.germ_smul L η ⊤ trivial] at this
  rw [map_mul, map_pow, map_pow] at this
  exact this

private lemma germ_ne_zero {ϖ : Γ(X, ⊤)} (hϖ : ϖ ≠ 0) (η : X) :
    X.presheaf.germ ⊤ η trivial ϖ ≠ 0 := fun h0 ↦
  hϖ (germ_injective_of_isIntegral X η trivial (h0.trans (map_zero _).symm))

omit [IsIntegral X] in
private lemma germ_not_isUnit {ϖ : Γ(X, ⊤)} {η : X} (hϖη : η ∉ X.basicOpen ϖ) :
    ¬ IsUnit (X.presheaf.germ ⊤ η trivial ϖ) := fun hu ↦
  hϖη ((X.mem_basicOpen ϖ η trivial).mpr hu)

/-- **P4 (abstract):** if `ϖ^a • s = (ϖ^b * h) • σ`, `s` generates `L` at `η`, `ϖ ≠ 0` and
`ϖ(η) = 0`, then `b ≤ a`. -/
theorem le_of_smul_eq_of_mem_nonvanishingLocus {s σ : Γ(L, ⊤)} {ϖ h : Γ(X, ⊤)} {a b : ℕ}
    (hrel : ϖ ^ a • s = (ϖ ^ b * h) • σ) (hϖ : ϖ ≠ 0) {η : X}
    (hs : η ∈ L.nonvanishingLocus s) (hϖη : η ∉ X.basicOpen ϖ) : b ≤ a := by
  by_contra hlt
  push Not at hlt
  have hgen := (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (M := L)
    (show η ∈ (⊤ : X.Opens) from trivial)).mp hs
  obtain ⟨ε, hε⟩ := (Submodule.mem_span_singleton (R := X.presheaf.stalk η)).mp
    (hgen ▸ Submodule.mem_top : L.presheaf.germ ⊤ η trivial σ ∈
      Submodule.span (X.presheaf.stalk η) {L.presheaf.germ ⊤ η trivial s})
  have hrel' := germ_rel L hrel η
  rw [← hε, smul_smul] at hrel'
  have hinj := (Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top L η hgen).1
  have hcoef : X.presheaf.germ ⊤ η trivial ϖ ^ a =
      X.presheaf.germ ⊤ η trivial ϖ ^ b * X.presheaf.germ ⊤ η trivial h * ε := by
    apply hinj
    simpa only [LinearMap.toSpanSingleton_apply] using hrel'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hne : X.presheaf.germ ⊤ η trivial ϖ ^ a ≠ 0 := pow_ne_zero _ (germ_ne_zero hϖ η)
  have h1 : (1 : X.presheaf.stalk η) = X.presheaf.germ ⊤ η trivial ϖ *
      (X.presheaf.germ ⊤ η trivial ϖ ^ k * X.presheaf.germ ⊤ η trivial h * ε) := by
    apply mul_left_cancel₀ hne
    linear_combination hcoef
  exact germ_not_isUnit hϖη (isUnit_of_mul_isUnit_left (h1 ▸ isUnit_one))

/-- **P5 (abstract):** if `ϖ^a • s = (ϖ^b * h) • σ`, `σ` generates `L` at `η`, `h(η)` is a unit,
`ϖ ≠ 0` and `ϖ(η) = 0`, then `a ≤ b`. -/
theorem le_of_smul_eq_of_isUnit {s σ : Γ(L, ⊤)} {ϖ h : Γ(X, ⊤)} {a b : ℕ}
    (hrel : ϖ ^ a • s = (ϖ ^ b * h) • σ) (hϖ : ϖ ≠ 0) {η : X}
    (hσ : η ∈ L.nonvanishingLocus σ) (hh : η ∈ X.basicOpen h) (hϖη : η ∉ X.basicOpen ϖ) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hgen := (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (M := L)
    (show η ∈ (⊤ : X.Opens) from trivial)).mp hσ
  obtain ⟨f, hf⟩ := (Submodule.mem_span_singleton (R := X.presheaf.stalk η)).mp
    (hgen ▸ Submodule.mem_top : L.presheaf.germ ⊤ η trivial s ∈
      Submodule.span (X.presheaf.stalk η) {L.presheaf.germ ⊤ η trivial σ})
  have hrel' := germ_rel L hrel η
  rw [← hf, smul_smul] at hrel'
  have hinj := (Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top L η hgen).1
  have hcoef : X.presheaf.germ ⊤ η trivial ϖ ^ a * f =
      X.presheaf.germ ⊤ η trivial ϖ ^ b * X.presheaf.germ ⊤ η trivial h := by
    apply hinj
    simpa only [LinearMap.toSpanSingleton_apply] using hrel'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hne : X.presheaf.germ ⊤ η trivial ϖ ^ b ≠ 0 := pow_ne_zero _ (germ_ne_zero hϖ η)
  have h2 : X.presheaf.germ ⊤ η trivial h = X.presheaf.germ ⊤ η trivial ϖ *
      (X.presheaf.germ ⊤ η trivial ϖ ^ k * f) := by
    apply mul_left_cancel₀ hne
    linear_combination -hcoef
  have hu : IsUnit (X.presheaf.germ ⊤ η trivial h) := (X.mem_basicOpen h η trivial).mp hh
  rw [h2] at hu
  exact germ_not_isUnit hϖη (isUnit_of_mul_isUnit_left hu)

/-- Cancellation of `ϖ^a` on sections of an invertible sheaf on an integral scheme. -/
theorem smul_left_cancel_of_ne_zero {ϖ : Γ(X, ⊤)} (hϖ : ϖ ≠ 0) (a : ℕ) {m m' : Γ(L, ⊤)}
    (hm : ϖ ^ a • m = ϖ ^ a • m') : m = m' := by
  refine TopCat.Presheaf.section_ext (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    ⊤ m m' fun η _ ↦ ?_
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L η
  have h := congrArg (L.presheaf.germ ⊤ η trivial) hm
  rw [Scheme.Modules.germ_smul L η ⊤ trivial, Scheme.Modules.germ_smul L η ⊤ trivial] at h
  have h2 := congrArg e.symm h
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul, smul_eq_mul, smul_eq_mul, map_pow] at h2
  show L.presheaf.germ ⊤ η trivial m = L.presheaf.germ ⊤ η trivial m'
  exact e.symm.injective (mul_left_cancel₀ (pow_ne_zero _ (germ_ne_zero hϖ η)) h2)

/-- **Valuation sandwich.** Let `σ` be a global generator of `L`. Suppose `ϖ^a • s₂ = (ϖ^b * h₂) • σ`
with `s₂` generating at `η`, and `ϖ^a • s₃ = (ϖ^b * h₃) • σ` with `h₃(η) ≠ 0`. Then `a = b`, so
`s₂ = h₂ • σ` and `s₃ = h₃ • σ`: the normalised generator is `σ = s / h`. -/
theorem smul_eq_of_sandwich {σ s₂ s₃ : Γ(L, ⊤)} {ϖ h₂ h₃ : Γ(X, ⊤)} {a b : ℕ}
    (hσ : L.nonvanishingLocus σ = ⊤) (hϖ : ϖ ≠ 0) {η : X} (hϖη : η ∉ X.basicOpen ϖ)
    (hrel₂ : ϖ ^ a • s₂ = (ϖ ^ b * h₂) • σ) (hs₂ : η ∈ L.nonvanishingLocus s₂)
    (hrel₃ : ϖ ^ a • s₃ = (ϖ ^ b * h₃) • σ) (hh₃ : η ∈ X.basicOpen h₃) :
    a = b ∧ s₂ = h₂ • σ ∧ s₃ = h₃ • σ := by
  have hba := le_of_smul_eq_of_mem_nonvanishingLocus L hrel₂ hϖ hs₂ hϖη
  have hab := le_of_smul_eq_of_isUnit L hrel₃ hϖ (by rw [hσ]; trivial) hh₃ hϖη
  have hab' : a = b := le_antisymm hab hba
  subst hab'
  refine ⟨rfl, smul_left_cancel_of_ne_zero L hϖ a ?_, smul_left_cancel_of_ne_zero L hϖ a ?_⟩
  · rw [hrel₂, smul_smul]
  · rw [hrel₃, smul_smul]

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
