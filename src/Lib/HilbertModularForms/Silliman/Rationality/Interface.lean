module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.CharZeroDescent
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Hub
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import Mathlib.Tactic.HaveI

/-!
# Complex Uniformized Model and Hodge–Theta Key Formula Interfaces

Defines the geometric interfaces for complex GAGA rationality descent:
1. `CharZeroHodgeKeyProp`: characteristic-0 Hodge–theta Key Formula hypothesis
   (`∃ M > 0, (ω_U^{⊗ M})|_K ≅ (L₀^{⊗ (2 * M)})|_K` on `augMinCompactOpenGenFiber`),
   promoted via `charZeroKeyFormulaPkg_of_prop` into `CharZeroKeyFormulaPkg`.
2. `S3ComplexModelData`: geometric data of a normal integral locally Noetherian `ℂ`-scheme `Y` of
   dimension `g = [F : ℚ]` equipped with an invertible sheaf `ℒ`, affine trivializing cover,
   Noether-normalization weight-`w` generators `(f₀, f_basis)` with primitive element `α`, and a
   local-biholomorphic uniformization `η : ℍ^F → U(ℂ)` yielding `ComponentGAGAData`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits NumberField Polynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality

section CharZeroHodgeKey

/-- **Char-0 Hodge-Theta Key Formula Seam (`rc-s8a` target):**
for every totally real `F` with `2 ≤ [F : ℚ]`, odd polarization choice `he`, odd `n, r` with
`1 < r`, Noetherian universally Japanese domain `O ↪ ℂ`, augmented minimal compactification
`(X, C_aug)` with `RMBadReductionCuspAug X C_aug`, there exists `M > 0` such that
`(ω_U^{⊗ M})|_K ≅ (L₀^{⊗ (2 * M)})|_K` on the generic-fiber open abelian locus
`U_K = augMinCompactOpenGenFiber X C_aug`. -/
def CharZeroHodgeKeyProp : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (_ : 2 ≤ Module.finrank ℚ F)
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [TauCeti.Ring.IsUniversallyJapanese O]
    {ιO : O →+* ℂ} (_ : Function.Injective ιO)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug),
    ∃ (expM : ℕ), 0 < expM ∧
      let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
        Limits.pullback.fst _ _
      Nonempty (((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) expM)).obj ≅
        ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * expM))).obj)

/-- Upgrade `CharZeroHodgeKeyProp` via `S10` (`charZeroKeyFormulaPkg_of_hodgeKey`) into a full
`CharZeroKeyFormulaPkg X C_aug hA3`, supplying both `(ω_U^{⊗ M})|_K ≅ (L₀^{⊗ 2M})|_K` (`S3`) and
`(ω_U^{⊗ (2·2^g·M)})|_K ≅ (L_Y^{⊗ M})|_K` (`S7` Patch 1, valid at `p = 2`). -/
def charZeroKeyFormulaPkg_of_prop (hKey : CharZeroHodgeKeyProp)
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hF : 2 ≤ Module.finrank ℚ F)
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [TauCeti.Ring.IsUniversallyJapanese O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) :
    CharZeroKeyFormulaPkg X C_aug hA3 := by
  have hex := hKey hF hιO X C_aug hA3
  exact charZeroKeyFormulaPkg_of_hodgeKey X C_aug hA3 hex.choose hex.choose_spec.1
    hex.choose_spec.2

end CharZeroHodgeKey

section ComplexUniformisedModel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Concrete complex uniformized component model on a normal integral `ℂ`-scheme `Y` of dimension
`g = [F : ℚ]`, feeding our unconditional `SheetedCoverConstruction` + `CodimOneCurveReg` GAGA
engine to discharge `ComponentGAGAData F P k 𝔪 c`. -/
structure S3ComplexModelData (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Type 2 where
  Y : Scheme.{0}
  [instIntegralY : AlgebraicGeometry.IsIntegral Y]
  ℒ : InvertibleSheaf Y
  [instModΓ : Module ℂ Γ(ℒ.obj, ⊤)]
  an : Γ(ℒ.obj, ⊤) →ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c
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
  /-- Injective holomorphic evaluation of regular functions on each chart `U j` (pullback along `η`),
  with divisor-point witnessing on `ℍ^F` (surjectivity of `η` onto codim-1 smooth points of `U`). -/
  evChart : ∀ j, Γ(Y, U j) →ₐ[ℂ] HolomorphicHalfSpaceRing F
  hevChart_inj : ∀ j, Function.Injective (evChart j)
  hevChart_divisor : ∀ (j : ι) (P' : Ideal Γ(Y, U j)) [P'.IsPrime], P'.height = 1 →
    ∀ t_el : Γ(Y, U j), t_el ∉ P' →
      ∃ τ₀ : HilbertHalfSpace F,
        (∀ p ∈ P', (evChart j p).1 τ₀ = 0) ∧ (evChart j t_el).1 τ₀ ≠ 0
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
        ∃ γ ∈ GammaPrincipal P 𝔪 c,
          γ • (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) = τSheet x (σ j)
  /-- Rational-function compatibility: if `q_u = (∑ m, A_m(xAlg) αAlg^m) / Q₀(xAlg) ∈ K(Y)` matches
  `(f · h) / f₀^r` on all sheets off `V(P)`, then the corresponding shifted `q ∈ K(Y)` agrees with
  `f` on global sections and satisfies chart-level holomorphic ratio equations `ev a = ev b · f_loc`. -/
  rational_compat :
    ∀ (f : ClassicalPrincipalForms P k 𝔪 c) (r : ℕ) (h : HolomorphicHalfSpaceRing F),
      0 < r → h ∈ classicalPrincipalSubmodule P ((r * w : ℕ) - k) 𝔪 c → h ≠ 0 →
      ∀ (P_cov Q₀ : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
        (A : Fin e → MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ),
        P_cov ≠ 0 → Q₀ ≠ 0 →
        (∀ x, MvPolynomial.eval x P_cov ≠ 0 →
          MvPolynomial.eval x Q₀ ≠ 0 ∧
          ∀ j : Fin e,
            MvPolynomial.eval x Q₀ *
              ((f.1 (τSheet x j) * h.1 (τSheet x j)) / (f₀.1 (τSheet x j)) ^ r) =
            ∑ m : Fin e, MvPolynomial.eval x (A m) * (αSheet x j) ^ (m : ℕ)) →
        ∃ q : Y.functionField,
          (∀ s : Γ(ℒ.obj, ⊤), Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ ⊤ s = q → an s = f) ∧
          (∀ (j : ι) [Nonempty (U j)], ∃ (a b : Γ(Y, U j)) (f_loc : HolomorphicHalfSpaceRing F),
            b ≠ 0 ∧
            evChart j a = evChart j b * f_loc ∧
            Y.germToFunctionField (U j) b * q =
              Y.germToFunctionField (U j) a *
                Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ (U j)
                  (Scheme.Modules.trivializationGenerator ℒ.obj (t j)))

attribute [instance] S3ComplexModelData.instIntegralY S3ComplexModelData.instModΓ
  S3ComplexModelData.instAlgU

end ComplexUniformisedModel

end Lib.HilbertModularForms.Silliman.Rationality
