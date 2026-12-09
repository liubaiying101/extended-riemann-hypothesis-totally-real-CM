module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Pointwise Transfer of Polynomial Identities among Ratios `u / f₀^r` (`PrimitiveFormTransfer`)

For a nonzero holomorphic `f₀` on `ℍ^F` the ring `S = 𝒪(ℍ^F)[1/f₀]` (`Localization.Away f₀`)
embeds into the fraction field `L = Frac 𝒪(ℍ^F)` (`ratioLocToFrac`, injective) and, at every point
`τ` with `f₀(τ) ≠ 0`, has the evaluation `ℂ`-algebra homomorphism `ratioLocEval : S →ₐ[ℂ] ℂ`,
`u / f₀^r ↦ u(τ) / f₀(τ)^r`. Consequently every polynomial identity over `ℂ` among ratios
`u / f₀^r` which holds in `L` holds pointwise at `τ`:

* `eval_ratio_eq_zero_of_aeval_eq_zero`: the `MvPolynomial` form;
* `eval_ratio_relation_at_halfSpace`: the two-level form `D(x) · v = N(x; α)` with
  `D ∈ ℂ[X]`, `N ∈ ℂ[X][T]`, `x = f / f₀`, `v = v / f₀^s`, `α = num / f₀^t`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F]

/-- Evaluation at a point `τ ∈ ℍ^F` as a `ℂ`-algebra homomorphism `𝒪(ℍ^F) → ℂ`. -/
def halfSpaceEvalAlgHom (τ : HilbertHalfSpace F) : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : HilbertHalfSpace F ↦ ℂ) τ).comp (holomorphicHalfSpaceSubalgebra F).val

@[simp]
theorem halfSpaceEvalAlgHom_apply (τ : HilbertHalfSpace F) (f : HolomorphicHalfSpaceRing F) :
    halfSpaceEvalAlgHom τ f = f.1 τ := rfl

/-- The ratio `u / f₀^r` as an element of `𝒪(ℍ^F)[1/f₀]`. -/
def ratioMk (f₀ u : HolomorphicHalfSpaceRing F) (r : ℕ) : Localization.Away f₀ :=
  IsLocalization.mk' (Localization.Away f₀) u (⟨f₀ ^ r, r, rfl⟩ : Submonoid.powers f₀)

/-- A ring homomorphism from `𝒪(ℍ^F)[1/f₀]` to a field sends `u / f₀^r` to the quotient of the
images. -/
theorem map_ratioMk {T : Type*} [Field T] {f₀ : HolomorphicHalfSpaceRing F}
    (ψ : Localization.Away f₀ →+* T) (hψ : ψ (algebraMap _ _ f₀) ≠ 0)
    (u : HolomorphicHalfSpaceRing F) (r : ℕ) :
    ψ (ratioMk f₀ u r) = ψ (algebraMap _ _ u) / ψ (algebraMap _ _ f₀) ^ r := by
  rw [eq_div_iff (pow_ne_zero _ hψ), ← map_pow, ← map_pow, ← map_mul]
  exact congrArg ψ (IsLocalization.mk'_spec (Localization.Away f₀) u
    (⟨f₀ ^ r, r, rfl⟩ : Submonoid.powers f₀))

/-- Evaluation `u / f₀^r ↦ u(τ) / f₀(τ)^r` on `𝒪(ℍ^F)[1/f₀]` at a point with `f₀(τ) ≠ 0`. -/
def ratioLocEval {f₀ : HolomorphicHalfSpaceRing F} {τ : HilbertHalfSpace F} (hτ : f₀.1 τ ≠ 0) :
    Localization.Away f₀ →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom (x := f₀) (f := halfSpaceEvalAlgHom τ) (IsUnit.mk0 _ hτ)

theorem ratioLocEval_algebraMap {f₀ : HolomorphicHalfSpaceRing F} {τ : HilbertHalfSpace F}
    (hτ : f₀.1 τ ≠ 0) (u : HolomorphicHalfSpaceRing F) :
    ratioLocEval hτ (algebraMap _ _ u) = u.1 τ :=
  IsLocalization.Away.lift_eq f₀ (g := (halfSpaceEvalAlgHom τ).toRingHom) (IsUnit.mk0 _ hτ) u

theorem ratioLocEval_ratioMk {f₀ : HolomorphicHalfSpaceRing F} {τ : HilbertHalfSpace F}
    (hτ : f₀.1 τ ≠ 0) (u : HolomorphicHalfSpaceRing F) (r : ℕ) :
    ratioLocEval hτ (ratioMk f₀ u r) = u.1 τ / f₀.1 τ ^ r := by
  have h := map_ratioMk (ratioLocEval hτ).toRingHom
    (by simpa [ratioLocEval_algebraMap] using hτ) u r
  simpa [ratioLocEval_algebraMap] using h

section Frac

attribute [local instance] isDomain_holomorphicHalfSpaceRing

/-- The embedding `𝒪(ℍ^F)[1/f₀] → Frac 𝒪(ℍ^F)` for `f₀ ≠ 0`. -/
def ratioLocToFrac {f₀ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0) :
    Localization.Away f₀ →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
  IsLocalization.Away.liftAlgHom (x := f₀)
    (f := IsScalarTower.toAlgHom ℂ (HolomorphicHalfSpaceRing F)
      (FractionRing (HolomorphicHalfSpaceRing F)))
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf₀))

theorem ratioLocToFrac_algebraMap {f₀ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0)
    (u : HolomorphicHalfSpaceRing F) :
    ratioLocToFrac hf₀ (algebraMap _ _ u) =
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) u :=
  IsLocalization.Away.lift_eq f₀
    (g := (IsScalarTower.toAlgHom ℂ (HolomorphicHalfSpaceRing F)
      (FractionRing (HolomorphicHalfSpaceRing F))).toRingHom)
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf₀)) u

theorem ratioLocToFrac_ratioMk {f₀ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0)
    (u : HolomorphicHalfSpaceRing F) (r : ℕ) :
    ratioLocToFrac hf₀ (ratioMk f₀ u r) =
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) u /
        algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ r) := by
  have hne : algebraMap (HolomorphicHalfSpaceRing F)
      (FractionRing (HolomorphicHalfSpaceRing F)) f₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf₀
  have h := map_ratioMk (ratioLocToFrac hf₀).toRingHom
    (by simpa [ratioLocToFrac_algebraMap] using hne) u r
  simpa [ratioLocToFrac_algebraMap] using h

theorem ratioLocToFrac_injective {f₀ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0) :
    Function.Injective (ratioLocToFrac hf₀) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨u, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f₀) z
  have hs := IsLocalization.mk'_spec (Localization.Away f₀) u s
  have h2 : ratioLocToFrac hf₀ (algebraMap _ _ u) = 0 := by
    rw [← hs, map_mul, hz, zero_mul]
  rw [ratioLocToFrac_algebraMap, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h2
  rw [h2, IsLocalization.mk'_zero]

/-- **Pointwise transfer (`MvPolynomial` form).** A polynomial identity over `ℂ` among ratios
`u_j / f₀^{r_j}` in `Frac 𝒪(ℍ^F)` holds pointwise at every `τ` with `f₀(τ) ≠ 0`. -/
theorem eval_ratio_eq_zero_of_aeval_eq_zero {f₀ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0)
    {κ : Type*} (q : MvPolynomial κ ℂ) (u : κ → HolomorphicHalfSpaceRing F) (r : κ → ℕ)
    (hq : MvPolynomial.aeval (fun j ↦
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (u j) /
          algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ r j)) q = 0)
    {τ : HilbertHalfSpace F} (hτ : f₀.1 τ ≠ 0) :
    MvPolynomial.eval (fun j ↦ (u j).1 τ / f₀.1 τ ^ r j) q = 0 := by
  have h1 : ratioLocToFrac hf₀ (MvPolynomial.aeval (fun j ↦ ratioMk f₀ (u j) (r j)) q) = 0 := by
    rw [MvPolynomial.comp_aeval_apply]
    simpa only [ratioLocToFrac_ratioMk] using hq
  have h2 := ratioLocToFrac_injective hf₀ (h1.trans (map_zero _).symm)
  have h3 := congrArg (ratioLocEval hτ) h2
  rw [MvPolynomial.comp_aeval_apply, map_zero] at h3
  simpa only [ratioLocEval_ratioMk, MvPolynomial.aeval_eq_eval] using h3

/-- **Pointwise transfer (two-level form).** A relation `D(x) · (v / f₀^s) = N(x; num / f₀^t)`
in `Frac 𝒪(ℍ^F)`, with `x = f / f₀`, `D ∈ ℂ[X]` and `N ∈ ℂ[X][T]`, holds pointwise at every `τ`
with `f₀(τ) ≠ 0`. -/
theorem eval_ratio_relation_at_halfSpace {f₀ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0)
    {κ : Type*} (f : κ → HolomorphicHalfSpaceRing F) (v num : HolomorphicHalfSpaceRing F)
    (s t : ℕ) (D : MvPolynomial κ ℂ) (N : (MvPolynomial κ ℂ)[X])
    (hrel : MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
          (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f k) /
            algebraMap (HolomorphicHalfSpaceRing F) _ f₀) D *
        (algebraMap (HolomorphicHalfSpaceRing F) _ v /
          algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ s)) =
      N.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
          (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f k) /
            algebraMap (HolomorphicHalfSpaceRing F) _ f₀))
        (algebraMap (HolomorphicHalfSpaceRing F) _ num /
          algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ t)))
    {τ : HilbertHalfSpace F} (hτ : f₀.1 τ ≠ 0) :
    MvPolynomial.eval (fun k ↦ (f k).1 τ / f₀.1 τ) D * (v.1 τ / f₀.1 τ ^ s) =
      (N.map (MvPolynomial.eval (fun k ↦ (f k).1 τ / f₀.1 τ))).eval (num.1 τ / f₀.1 τ ^ t) := by
  let j : Localization.Away f₀ →+* FractionRing (HolomorphicHalfSpaceRing F) :=
    (ratioLocToFrac hf₀).toRingHom
  let ev : Localization.Away f₀ →+* ℂ := (ratioLocEval hτ).toRingHom
  let φ' : MvPolynomial κ ℂ →+* Localization.Away f₀ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ _) (fun k ↦ ratioMk f₀ (f k) 1)
  have hjφ : j.comp φ' =
      MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ', j]
    · intro k
      simp [φ', j, ratioLocToFrac_ratioMk]
  have hevφ : ev.comp φ' = MvPolynomial.eval (fun k ↦ (f k).1 τ / f₀.1 τ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ', ev]
    · intro k
      simp [φ', ev, ratioLocEval_ratioMk]
  have hjv : j (ratioMk f₀ v s) = algebraMap (HolomorphicHalfSpaceRing F) _ v /
      algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ s) := ratioLocToFrac_ratioMk hf₀ v s
  have hjn : j (ratioMk f₀ num t) = algebraMap (HolomorphicHalfSpaceRing F) _ num /
      algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ t) := ratioLocToFrac_ratioMk hf₀ num t
  have h1 : j (φ' D * ratioMk f₀ v s) = j (N.eval₂ φ' (ratioMk f₀ num t)) := by
    rw [map_mul, Polynomial.hom_eval₂, ← RingHom.comp_apply, hjφ, hjv, hjn]
    exact hrel
  have h2 := congrArg ev (ratioLocToFrac_injective hf₀ h1)
  have hevv : ev (ratioMk f₀ v s) = v.1 τ / f₀.1 τ ^ s := ratioLocEval_ratioMk hτ v s
  have hevn : ev (ratioMk f₀ num t) = num.1 τ / f₀.1 τ ^ t := ratioLocEval_ratioMk hτ num t
  rw [map_mul, Polynomial.hom_eval₂, ← RingHom.comp_apply, hevφ, hevv, hevn] at h2
  rw [Polynomial.eval_map]
  exact h2

end Frac

end Lib.HilbertModularForms.Silliman.Rationality
