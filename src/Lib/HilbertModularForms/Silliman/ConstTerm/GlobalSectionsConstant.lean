module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-!
# Properness Forces Global Sections to Act as Constants at Every Cusp

Establishes that on a projective scheme `Y / Spec O` over a Noetherian domain `O`:
1. `isIntegral_formalQSeries_eq_const`: in `FormalQSeries F M O` (`O` a domain), every element
   integral over `O` is a constant series `FormalQSeries.constHom (constCoeffHom f)`.
2. `moduleFinite_globalSections_of_isProjectiveOver`: `Γ(Y, ⊤)` is finite (hence integral) over `O`.
3. `globalSection_map_formalQSeries_eq_const` & `globalSection_baseChange_formalQSeries_eq_const`:
   every `a ∈ Γ(Y, ⊤)` (and every element of `R' ⊗_O Γ(Y, ⊤)` for any `O`-algebra `R'`) maps to a
   constant series in `FormalQSeries`, making constant-term evaluation automatically
   `Γ(Y, ⊤)`-linear in `AbstractEquivSurj.hsplit`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField Opposite Polynomial
  TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section IntegralQSeriesConstant

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `FormalQSeries.constCoeffHom` is left-inverse to `FormalQSeries.constHom`. -/
@[simp]
theorem constCoeffHom_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (r : R) :
    FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) r) = r := by
  classical
  change (if PosSupport.zero M = PosSupport.zero M then r else 0) = r
  simp

/-- In `FormalQSeries F M R` over ANY integral domain `R`, an element `g` with zero constant term
that is integral over `R` must be `0`. -/
theorem eq_zero_of_isIntegral_of_constCoeffHom_eq_zero {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] [IsDomain R] {g : FormalQSeries F M R}
    (hint : IsIntegral R g) (h0 : FormalQSeries.constCoeffHom g = 0) : g = 0 := by
  have : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries (F := F) (M := M) (R := R)
  by_contra hg
  obtain ⟨p, hp_monic, hp_eval⟩ := hint
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  let k : ℕ := p.natTrailingDegree
  let q : R[X] := ∑ i ∈ p.support, Polynomial.monomial (i - k) (p.coeff i)
  have hq : p = X ^ k * q := by
    ext n
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      have hsum : q.coeff (n - k) =
          ∑ i ∈ p.support, (Polynomial.monomial (i - k) (p.coeff i)).coeff (n - k) := by
        change (Polynomial.lcoeff R (n - k)) q = _
        rw [map_sum]
        rfl
      rw [hsum]
      by_cases hn : n ∈ p.support
      · rw [Finset.sum_eq_single n]
        · simp [Polynomial.coeff_monomial]
        · intro i hi hin
          have hik : k ≤ i :=
            Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hi)
          have hne : i - k ≠ n - k := fun h ↦ hin (by omega)
          simp [Polynomial.coeff_monomial, hne]
        · intro h; exact absurd hn h
      · rw [Polynomial.notMem_support_iff.mp hn]
        symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : k ≤ i :=
          Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hi)
        have hne : i - k ≠ n - k := fun h ↦ hn (by
          have : i = n := by omega
          exact this ▸ hi)
        simp [Polynomial.coeff_monomial, hne]
    · simp only [hkn, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.lt_of_not_ge hkn)
  have hq0 : q.coeff 0 ≠ 0 := by
    intro hc0
    have hcoeff : p.coeff k = q.coeff 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']; simp
    rw [hc0] at hcoeff
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp_ne) hcoeff
  have hmul0 : g ^ k * Polynomial.aeval g q = 0 := by
    have h1 := congrArg (Polynomial.aeval g) hq
    rw [map_mul, map_pow, Polynomial.aeval_X] at h1
    rw [← h1]
    exact hp_eval
  have haeval0 : Polynomial.aeval g q = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero k hg)
  have hconst_aeval : ∀ r : R[X], FormalQSeries.constCoeffHom (Polynomial.aeval g r) = r.coeff 0 := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, Polynomial.coeff_add, ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, h0]
      change FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) a) * 0 ^ n = _
      rw [constCoeffHom_constHom, Polynomial.coeff_monomial]
      cases n with
      | zero => simp
      | succ m => simp
  have h0' := hconst_aeval q
  rw [haeval0, map_zero] at h0'
  exact hq0 h0'.symm

/-- In `FormalQSeries F M R` over ANY integral domain `R`, every element `f` integral over `R`
is a constant series `FormalQSeries.constHom (constCoeffHom f)`. -/
theorem isIntegral_formalQSeries_eq_const {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] [IsDomain R] {f : FormalQSeries F M R}
    (hint : IsIntegral R f) :
    f = FormalQSeries.constHom (FormalQSeries.constCoeffHom f) := by
  let c : R := FormalQSeries.constCoeffHom f
  let g : FormalQSeries F M R := f - FormalQSeries.constHom c
  have hg_int : IsIntegral R g := hint.sub isIntegral_algebraMap
  have hg0 : FormalQSeries.constCoeffHom g = 0 := by
    rw [map_sub, constCoeffHom_constHom, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_isIntegral_of_constCoeffHom_eq_zero hg_int hg0)

/-- Corollary for `FormalRingQ0Lat`: over ANY integral domain `R`, every element of
`FormalRingQ0Lat ... R` integral over `R` has underlying series equal to `constHom`. -/
theorem isIntegral_formalRingQ0Lat_eq_const
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R : Type*} [CommRing R] [IsDomain R]
    {f : FormalRingQ0Lat L M_hi hL U hU hUL R}
    (hint : IsIntegral R (f.1.1 : FormalQSeries F M_hi R)) :
    f.1.1 = FormalQSeries.constHom (FormalQSeries.constCoeffHom f.1.1) :=
  isIntegral_formalQSeries_eq_const hint

end IntegralQSeriesConstant

section ProjectiveGlobalSections

/-- On any projective scheme `Y / Spec R` over a Noetherian ring `R`, global sections `Γ(Y, ⊤)`
form a finite `R`-module (and hence an integral `R`-algebra). -/
theorem moduleFinite_globalSections_of_isProjectiveOver (R : Type) [CommRing R]
    [IsNoetherianRing R] (Y : Scheme.{0}) [Y.Over (Spec (.of R))] [Y.IsProjectiveOver R] :
    letI : Algebra R Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    Module.Finite R Γ(Y, ⊤) := by
  let _ : Algebra R Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  have : Module.Finite R (Scheme.Modules.Cohomology (𝟙_ Y.Modules) 0) :=
    Scheme.Modules.finite_cohomology_of_isProjectiveOver R (𝟙_ Y.Modules) 0
  exact Module.Finite.equiv ((Scheme.Modules.cohomologyZeroBaseLinearEquiv R Y
    (𝟙_ Y.Modules)).trans (Scheme.Modules.structureSheafSectionsBaseLinearEquiv R Y))

/-- Every global section `a ∈ Γ(Y, ⊤)` of a projective scheme `Y / Spec O` (`O` Noetherian domain)
maps to a constant series under ANY `O`-compatible ring hom `φ : Γ(Y, ⊤) →+* FormalQSeries F M O`. -/
theorem globalSection_map_formalQSeries_eq_const
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    (Y : Scheme.{0}) [Y.Over (Spec (.of O))] [Y.IsProjectiveOver O]
    (φ : Γ(Y, ⊤) →+* FormalQSeries F M O)
    (hφO : ∀ r : O, φ (((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom r) =
      FormalQSeries.constHom r)
    (a : Γ(Y, ⊤)) :
    φ a = FormalQSeries.constHom (FormalQSeries.constCoeffHom (φ a)) := by
  let _ : Algebra O Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom.toAlgebra
  have : Module.Finite O Γ(Y, ⊤) := moduleFinite_globalSections_of_isProjectiveOver O Y
  have hint_a : IsIntegral O a := (Algebra.IsIntegral.of_finite O Γ(Y, ⊤)).isIntegral a
  let φAlg : Γ(Y, ⊤) →ₐ[O] FormalQSeries F M O :=
    { φ with commutes' := fun r ↦ hφO r }
  exact isIntegral_formalQSeries_eq_const (hint_a.map φAlg)

/-- Base-change extension of `globalSection_map_formalQSeries_eq_const`: for ANY `O`-algebra `R'`
(not necessarily a domain!), if a ring hom `ψ : R' ⊗[O] Γ(Y, ⊤) →+* FormalQSeries F M R'` acts on
`R'` by `constHom` and on `Γ(Y, ⊤)` by base-changing `φ : Γ(Y, ⊤) →+* FormalQSeries F M O`, then
EVERY `x : R' ⊗[O] Γ(Y, ⊤)` maps to `FormalQSeries.constHom (constCoeffHom (ψ x))`. -/
theorem globalSection_baseChange_formalQSeries_eq_const
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    (Y : Scheme.{0}) [Y.Over (Spec (.of O))] [Y.IsProjectiveOver O]
    [Algebra O Γ(Y, ⊤)]
    (halg : algebraMap O Γ(Y, ⊤) = ((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom)
    {R' : Type} [CommRing R'] [Algebra O R']
    (φ : Γ(Y, ⊤) →+* FormalQSeries F M O)
    (hφO : ∀ r : O, φ (algebraMap O Γ(Y, ⊤) r) = FormalQSeries.constHom r)
    (ψ : (R' ⊗[O] Γ(Y, ⊤)) →+* FormalQSeries F M R')
    (hψ_tmul : ∀ (r' : R') (a : Γ(Y, ⊤)),
      ψ (r' ⊗ₜ[O] a) =
        FormalQSeries.constHom r' * FormalQSeries.constHom (algebraMap O R'
          (FormalQSeries.constCoeffHom (φ a))))
    (x : R' ⊗[O] Γ(Y, ⊤)) :
    ψ x = FormalQSeries.constHom (FormalQSeries.constCoeffHom (ψ x)) := by
  have _ := globalSection_map_formalQSeries_eq_const Y φ (fun r ↦ by rw [← halg]; exact hφO r)
  induction x using TensorProduct.inductionOn with
  | tmul r' a =>
    rw [hψ_tmul r' a, ← map_mul, constCoeffHom_constHom]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, map_add, map_add, ← hx₁, ← hx₂]

end ProjectiveGlobalSections

end Lib.HilbertModularForms.Silliman.ConstTerm
