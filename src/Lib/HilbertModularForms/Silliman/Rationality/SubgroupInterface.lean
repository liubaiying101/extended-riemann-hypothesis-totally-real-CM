module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.OpenHolomorphic
public import Lib.HilbertModularForms.Silliman.Rationality.Interface
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupForms
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import Mathlib.Tactic.HaveI

/-!
# Subgroup Variant of `S3ComplexModelData`

`S3ComplexModelData P k 𝔪 c` is specialized to `GammaPrincipal P 𝔪 c`, whereas the theta model is
uniformised up to a finite-index subgroup `Γ_alg` (whenever `U⁺ ≠ U²`). This file restates the
interface for an arbitrary subgroup `Γ ≤ GL₂(F)`:

* `S3SubgroupModelData Γ k`: the same geometric data as `S3ComplexModelData`, with
  `ClassicalSubgroupForms Γ k` and `classicalSubgroupSubmodule Γ` in place of the principal forms
  and sheet lifts taken up to `Γ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits NumberField NumberField.InfinitePlace Polynomial TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality

section SubgroupUniformisedModel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Subgroup variant of `S3ComplexModelData`: a concrete complex uniformized model on a normal
integral `ℂ`-scheme `Y` of dimension `g = [F : ℚ]` whose sections analytify to
`ClassicalSubgroupForms Γ k` for an arbitrary subgroup `Γ ≤ GL₂(F)` (the exact invariance group
`Γ_alg` of the uniformisation), with all sheet data taken up to `Γ`. -/
structure S3SubgroupModelData (Γ : Subgroup (GL (Fin 2) F)) (k : ℤ) : Type 2 where
  Y : Scheme.{0}
  [instIntegralY : AlgebraicGeometry.IsIntegral Y]
  ℒ : InvertibleSheaf Y
  [instModΓ : Module ℂ Γ(ℒ.obj, ⊤)]
  an : Γ(ℒ.obj, ⊤) →ₗ[ℂ] ClassicalSubgroupForms Γ k
  an_injective : Function.Injective an
  w : ℕ
  hw : 0 < w
  f₀ : HolomorphicHalfSpaceRing F
  hf₀_mem : f₀ ∈ classicalSubgroupSubmodule Γ w
  hf₀_ne : f₀ ≠ 0
  f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F
  hf_basis_mem : ∀ i, f_basis i ∈ classicalSubgroupSubmodule Γ w
  r_shift : ℕ
  hr_shift_pos : 0 < r_shift
  h_shift : HolomorphicHalfSpaceRing F
  hh_shift_mem : h_shift ∈ classicalSubgroupSubmodule Γ ((r_shift * w : ℕ) - k)
  hh_shift_ne : h_shift ≠ 0
  /-- Dense trivializing open `U₀ ⊆ Y` for rational-function extraction. -/
  U₀ : Y.Opens
  e₀ : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over U₀) PUnit ≅ ℒ.obj.over U₀
  hU₀ : Dense (U₀ : Set Y)
  /-- Affine trivializing open cover `U` of `Y` with normal Noetherian `ℂ`-algebra rings. -/
  ι : Type
  U : ι → Y.Opens
  hU_cover : ⨆ j, U j = ⊤
  t : ∀ j, _root_.SheafOfModules.free (R := Y.ringCatSheaf.over (U j)) PUnit ≅ ℒ.obj.over (U j)
  [instAlgU : ∀ j, Algebra ℂ Γ(Y, U j)]
  hNoeth : ∀ j, IsNoetherianRing Γ(Y, U j)
  hIC : ∀ j, IsIntegrallyClosed Γ(Y, U j)
  /-- Injective holomorphic evaluation of regular functions on each chart `U j` on the open
  locus `V_chart j = η⁻¹(U j ∩ U_ab) ⊆ halfSpaceSet F`, with local ball nonvanishing and
  divisor-point witnessing. -/
  V_chart : ι → Set (InfinitePlace F → ℂ)
  hV_open : ∀ j, IsOpen (V_chart j)
  hV_sub : ∀ j, V_chart j ⊆ halfSpaceSet F
  evChart : ∀ j, Γ(Y, U j) →ₐ[ℂ] HodgeFrame.HolomorphicOnOpen F (V_chart j)
  hevChart_loc : ∀ (j : ι) (x : Γ(Y, U j)), x ≠ 0 →
    ∀ z₀ ∈ V_chart j, ∀ ε > 0,
      ∃ z₁ ∈ Metric.ball z₀ ε, ∃ hz₁ : z₁ ∈ V_chart j, (evChart j x).eval hz₁ ≠ 0
  hevChart_divisor : ∀ (j : ι) (P' : Ideal Γ(Y, U j)) [P'.IsPrime], P'.height = 1 →
    ∀ t_el : Γ(Y, U j), t_el ∉ P' →
      ∃ (z₀ : InfinitePlace F → ℂ) (hz₀ : z₀ ∈ V_chart j),
        (∀ p ∈ P', (evChart j p).eval hz₀ = 0) ∧ (evChart j t_el).eval hz₀ ≠ 0
  /-- Noether-normalization / primitive-element sheeted cover data: degree `e ≥ 1`, monic separable
  minimal polynomial `R(x_1, ..., x_g; T)` of `α ∈ K(Y)`, bad-locus polynomial `B_bad ≠ 0` clearing
  the conductor and polar locus, and `e` holomorphic local sheets over `ℂ^g \ V(Δ · B_bad)`. -/
  e : ℕ
  he_pos : 0 < e
  R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X]
  hR_monic : R.Monic
  hR_deg : R.natDegree = e
  hR_sep : (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
    (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))).Separable
  B_bad : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ
  hB_bad : B_bad ≠ 0
  /-- `x_i = f_basis i / f₀` and primitive element `α` as elements of `Y.functionField`. -/
  xAlg : Fin (Fintype.card (InfinitePlace F)) → Y.functionField
  αAlg : Y.functionField
  /-- Algebraic independence of `x_i = f_basis i / f₀` over `ℂ` (Noether normalization). -/
  hx_algIndep :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    Function.Injective (MvPolynomial.eval₂Hom
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
      (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
        algebraMap (HolomorphicHalfSpaceRing F) _ f₀))
  /-- `e` analytic sheet lifts `τ_sheet x j : ℍ^F` over `x ∉ V(Δ · B_bad)`, with `α`-values
  splitting `R_x` and local holomorphic variation around every `x₀ ∉ V(Δ · B_bad)`. -/
  αSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → ℂ
  τSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → HilbertHalfSpace F
  hSheet_split : ∀ x, MvPolynomial.eval x B_bad ≠ 0 →
    R.map (MvPolynomial.eval x) = ∏ j : Fin e, (Polynomial.X - Polynomial.C (αSheet x j))
  hSheet_x : ∀ x, MvPolynomial.eval x B_bad ≠ 0 → ∀ (j : Fin e)
    (k : Fin (Fintype.card (InfinitePlace F))),
    (f₀.1 (τSheet x j) ≠ 0) ∧ (f_basis k).1 (τSheet x j) = x k * f₀.1 (τSheet x j)
  hSheet_local : ∀ x₀, MvPolynomial.eval x₀ B_bad ≠ 0 →
    (∀ i j : Fin e, i ≠ j → αSheet x₀ i ≠ αSheet x₀ j) →
    ∃ W ∈ nhds x₀, ∃ (α' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → ℂ)
      (τ' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → (InfinitePlace F → ℂ)),
      (∀ j, DifferentiableOn ℂ (fun x ↦ α' x j) W ∧
        DifferentiableOn ℂ (fun x ↦ τ' x j) W ∧
        ∀ x ∈ W, τ' x j ∈ halfSpaceSet F) ∧
      ∀ x ∈ W, ∃ σ : Equiv.Perm (Fin e), ∀ j,
        α' x j = αSheet x (σ j) ∧
        ∃ γ ∈ Γ,
          γ • (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) = τSheet x (σ j)
  /-- Rational-function compatibility: if `q_u = (∑ m, A_m(xAlg) αAlg^m) / Q₀(xAlg) ∈ K(Y)` matches
  `(f · h_shift) / f₀^r_shift` on all sheets off `V(P)`, then the corresponding shifted `q ∈ K(Y)`
  agrees with `f` on global sections and satisfies chart-level holomorphic ratio equations
  `ev a = ev b · f_loc`. -/
  rational_compat :
    ∀ (f : ClassicalSubgroupForms Γ k)
      (P_cov Q₀ : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
      (A : Fin e → MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ),
      P_cov ≠ 0 → Q₀ ≠ 0 →
      (∀ x, MvPolynomial.eval x P_cov ≠ 0 →
        MvPolynomial.eval x Q₀ ≠ 0 ∧
        ∀ j : Fin e,
          MvPolynomial.eval x Q₀ *
            ((f.1 (τSheet x j) * h_shift.1 (τSheet x j)) / (f₀.1 (τSheet x j)) ^ r_shift) =
          ∑ m : Fin e, MvPolynomial.eval x (A m) * (αSheet x j) ^ (m : ℕ)) →
      ∃ q : Y.functionField,
        (∀ s : Γ(ℒ.obj, ⊤), Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ ⊤ s = q → an s = f) ∧
        (∀ (j : ι) [Nonempty (U j)],
          ∃ (a b : Γ(Y, U j)) (f_loc : HodgeFrame.HolomorphicOnOpen F (V_chart j)),
          b ≠ 0 ∧
          evChart j a = evChart j b * f_loc ∧
          Y.germToFunctionField (U j) b * q =
            Y.germToFunctionField (U j) a *
              Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ (U j)
                (Scheme.Modules.trivializationGenerator ℒ.obj (t j)))

attribute [instance] S3SubgroupModelData.instIntegralY S3SubgroupModelData.instModΓ
  S3SubgroupModelData.instAlgU

end SubgroupUniformisedModel

end Lib.HilbertModularForms.Silliman.Rationality
