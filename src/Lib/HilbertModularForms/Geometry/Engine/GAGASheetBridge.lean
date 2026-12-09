module

public import Lib.HilbertModularForms.Geometry.Compactification.SheetedCoverLagrange
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipal
import Mathlib.Tactic.TypeStar

/-!
# Sheeted-Cover Lagrange Rationality & Normal-Domain Algebraic Hartogs Bridge for GAGA

Connects `RMThetaModularity.exists_classicalPrincipalGradedModularRing`,
`SheetedCoverLagrange.lagrange_sheets_rational`, and `LagrangeSturmGAGA.regular_of_codimOne_regular`
to produce the `ℂ`-linear isomorphism `H⁰(Y_ℂ, ℒ_k) ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c` on each
normal connected minimal-compactification component `Y_ℂ = M_𝒫(m, ζ)_ℂ^{min}`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Bundled algebraic-analytic component data feeding elementary Lagrange–Sturm GAGA: a normal
integral affine chart `Spec A` with fraction field `K`, an `e`-sheeted cover realizing `x_i = f_i/f_0`
and primitive element `α`, and codimension-1 regularity of holomorphic functions in `K`. -/
structure ComponentGAGAData (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) : Type 1 where
  AlgSections : Type
  [instAdd : AddCommGroup AlgSections]
  [instMod : Module ℂ AlgSections]
  an : AlgSections →ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c
  an_injective : Function.Injective an
  w : ℕ
  hw : 0 < w
  f₀ : HolomorphicHalfSpaceRing F
  hf₀_mem : f₀ ∈ classicalPrincipalSubmodule P w 𝔪 c
  hf₀_ne : f₀ ≠ 0
  f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F
  hf_basis_mem : ∀ i, f_basis i ∈ classicalPrincipalSubmodule P w 𝔪 c
  exists_shift : ∃ (r : ℕ) (h : HolomorphicHalfSpaceRing F),
    0 < r ∧ h ∈ classicalPrincipalSubmodule P ((r * w : ℕ) - k) 𝔪 c ∧ h ≠ 0
  sheet_to_global :
    ∀ (f : ClassicalPrincipalForms P k 𝔪 c) (r : ℕ) (h : HolomorphicHalfSpaceRing F),
      0 < r → h ∈ classicalPrincipalSubmodule P ((r * w : ℕ) - k) 𝔪 c → h ≠ 0 →
      (∃ (Q : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X]), Q ≠ 0 ∧
        letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
        Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
          (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis i) /
            algebraMap (HolomorphicHalfSpaceRing F) _ f₀))
          (algebraMap (HolomorphicHalfSpaceRing F) _ (⟨f.1, f.2.1.2⟩ * h) /
            algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ r)) = 0) →
      ∃ s : AlgSections, an s = f

attribute [instance] ComponentGAGAData.instAdd ComponentGAGAData.instMod

/-- From a `SheetedCoverData g e`, `D.h` satisfies a polynomial relation
`Q₀(x) · h = ∑_r A_r(x) · α^r` with `Q₀ ≠ 0` off `V(D.P)`. -/
theorem exists_rational_sheet_expr {g e : ℕ} (D : SheetedCoverData g e) :
    ∃ (Q₀ : MvPolynomial (Fin g) ℂ) (A : Fin e → MvPolynomial (Fin g) ℂ),
      Q₀ ≠ 0 ∧
      ∀ x, MvPolynomial.eval x D.P ≠ 0 →
        MvPolynomial.eval x Q₀ ≠ 0 ∧
        ∀ i : Fin e,
          MvPolynomial.eval x Q₀ * D.h x i =
            ∑ r : Fin e, MvPolynomial.eval x (A r) * (D.α x i) ^ (r : ℕ) := by
  rcases lagrange_sheets_rational D with ⟨Q₀, A, hQ₀, hQ₀_eval, h_eq⟩
  exact ⟨Q₀, A, hQ₀, fun x hx ↦ ⟨hQ₀_eval x hx, h_eq x hx⟩⟩

/-- On a normal Noetherian domain `R`, if `z ∈ Frac(R)` is regular at every height-1 prime of `R`
(expressed via existence of `s ∉ P` with `s * z ∈ R`), then `z ∈ R`, and moreover if `z` is
already given as `a / b` with `b ≠ 0`, `b ∣ a` in `R`. -/
theorem dvd_of_codimOne_regular {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] {a b : R} (hb : b ≠ 0)
    (hreg : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ s ∉ P, ∃ r : R, s * a = b * r) :
    b ∣ a := by
  let K := FractionRing R
  let ι := algebraMap R K
  have hbK : ι b ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hb
  have hz : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ s ∉ P, ι s * (ι a / ι b) ∈ ι.range := by
    intro P hP hht
    rcases hreg P hP hht with ⟨s, hs, r, hsr⟩
    refine ⟨s, hs, r, ?_⟩
    rw [mul_div_assoc', ← map_mul, hsr, map_mul, mul_div_cancel_left₀ _ hbK]
  rcases regular_of_codimOne_regular hz with ⟨c, hc⟩
  refine ⟨c, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hc, mul_div_cancel₀ _ hbK]

/-- On a normal Noetherian domain `R`, a fraction `a / b` that is regular at every height-1 prime
outside a subset `S` of primes (none of which have height 1) lies in `R`. -/
theorem mem_range_of_codimOne_regular_outside_codimTwo {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (Z : Set (Ideal R)) (hZ : ∀ P ∈ Z, P.IsPrime → 2 ≤ P.height) {z : K}
    (hz : ∀ P : Ideal R, P.IsPrime → P ∉ Z → P.height = 1 →
      ∃ s ∉ P, algebraMap R K s * z ∈ (algebraMap R K).range) :
    z ∈ (algebraMap R K).range := by
  refine regular_of_codimOne_regular fun P hP hht ↦ hz P hP (fun hPZ ↦ ?_) hht
  have h2 := hZ P hPZ hP
  rw [hht] at h2
  exact absurd h2 (by decide)

/-- **Elementary Lagrange–Sturm GAGA Bijectivity for `ClassicalPrincipalForms`:**
turns `ComponentGAGAData F P k 𝔪 c` into a `ℂ`-linear equivalence
`D.AlgSections ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c`. -/
theorem exists_lagrangeSturmGAGA_equiv {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} (D : ComponentGAGAData F P k 𝔪 c) :
    ∃ e : D.AlgSections ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c,
      ∀ s, e s = D.an s := by
  have hsurj : Function.Surjective D.an := by
    intro f
    let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let G : GradedModularRing (Fintype.card (InfinitePlace F)) :=
      { Ring := HolomorphicHalfSpaceRing F
        isDomain := isDomain_holomorphicHalfSpaceRing
        M := fun j ↦ classicalPrincipalSubmodule P j 𝔪 c
        one_mem := classicalPrincipalForms_one_mem P 𝔪 c
        mul_mem := fun hx hy ↦ classicalPrincipalForms_mul_mem P hx hy
        finiteDim := fun N ↦ by
          have := finiteDimensional_classicalPrincipalForms P (N : ℤ) 𝔪 c
          let eqv : classicalPrincipalSubmodule P (N : ℤ) 𝔪 c ≃ₗ[ℂ]
              ClassicalPrincipalForms P (N : ℤ) 𝔪 c :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun y ↦ ⟨⟨y.1, y.2.1.2⟩, y.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          exact eqv.symm.finiteDimensional
        dim_subpoly := by
          simpa [finrank_classicalPrincipalSubmodule_eq] using
            finrank_classicalPrincipalForms_isLittleO P 𝔪 c }
    rcases D.exists_shift with ⟨r, h, hr, hh, hh_ne⟩
    have hf_mem : (⟨f.1, f.2.1.2⟩ : HolomorphicHalfSpaceRing F) ∈ G.M k := f.2
    have hnum : (⟨f.1, f.2.1.2⟩ * h : HolomorphicHalfSpaceRing F) ∈ G.M ((r * D.w : ℕ) : ℤ) :=
      weight_shift_mem G hf_mem hh
    exact D.sheet_to_global f r h hr hh hh_ne
      (exists_algDep_of_subpoly_dim G D.hw hr D.hf₀_mem D.hf₀_ne D.f_basis D.hf_basis_mem hnum)
  exact ⟨LinearEquiv.ofBijective D.an ⟨D.an_injective, hsurj⟩, fun _ ↦ rfl⟩

end Lib.HilbertModularForms.Geometry.Engine
