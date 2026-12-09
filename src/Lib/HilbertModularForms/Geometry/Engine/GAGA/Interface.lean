module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent
public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteSheetCover
public import Lib.HilbertModularForms.Geometry.Engine.RMKoecherGAGAComponent
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TypeStar

/-!
# Hilbert Modular GAGA and Theta-Line Bundle Interfaces

Connects the algebraic minimal compactification `Y` (`rmMinCompactAug` over `O_glob` / `O_unr` /
`ℂ`, without `IsDiscreteValuationRing O` or `IsNormalScheme X.U_ab`) and line bundles `ω_U`,
`L_0`, `L_Y` to `ModularForms k (K1 𝔫)`, `ModularFormsChar k 𝔫 ψ`, `qExp P k`, `CuspForms`,
`diamond 𝔫 𝔞`, and `normConstTerm P k 𝔫 f 𝒜` at all cusps `𝒜 : CuspRep F`.

Contents:
1. `ThetaModularLawPkg`: full-level (`c = 0` and `c ≠ 0`) weight-`4` modular invariance of
   `rmThetaAb ^ 8` and `rmLevelThetaCoord P e n r · s 0 ^ 8` under `rmThetaCongSubgroup`, plus
   nonzero `ClassicalPrincipalForms` production via norm-over-cosets (`g ≥ 2`).
2. `CuspThetaUnitPkg`: rank-1-over-`𝓞_F` theta-null `θ_0(0)` (and `θ_0(0)^2`, `θ_0(0)^{4·2^g}`)
   in `FormalRingQ0Lat ... R` with constant term `1`, hence a unit at every cusp.
3. `CharZeroKeyFormulaPkg`: characteristic-0 Key Formula comparison between `ω_U`, `L_0`, and `L_Y`
   on the generic fiber `U_K` (`K = Frac(O)`) and complex base change `U_ℂ`, plus `ℂ → K` flat
   descent.
4. `AllCuspNormConstPkg`: `normConstTerm P k 𝔫 f 𝒜` normalization at all cusps `𝒜 : CuspRep F`
   for both `ModularForms k (K1 𝔫)` and `ModularFormsChar k 𝔫 ψ`.
5. `RouteCppGAGAPkg`: complex GAGA and Koecher comparison (`g ≥ 2`) matching algebraic sections with
   `ModularForms k (K1 𝔫)`, `ModularFormsChar k 𝔫 ψ`, `qExp`, `CuspForms`, `diamond`, and
   `normConstTerm` at all cusps (`galL` twists `X_{(u₀,u₁)} ↦ X_{(u₀,χ(σ)u₁)}` only on full theta
   level, and acts as `σ ⊗ id` on `K₁(𝔫)`-invariants).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

section ThetaModularLaw

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Pillar 1 (`S10` Full-Level Theta Modular Transformation Law):**
weight-`4` invariance of `rmThetaAb ^ 8` and `rmLevelThetaCoord P e n r · s 0 ^ 8` under ALL
matrices `γ ∈ rmThetaCongSubgroup P e n r` (both `γ 1 0 = 0` and `γ 1 0 ≠ 0`), plus Koecher
boundedness and nonzero `ClassicalPrincipalForms` production for `2 ≤ [F : ℚ]`. -/
structure ThetaModularLawPkg (P : PolarizationData F) {p0 : ℕ} {e : F}
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (c : NarrowClassGroup F)
    (he : IsOddPolChoice (P.t c) p0 e) : Prop where
  slash_rmThetaAb_pow_eight :
    ∀ {γ : GL (Fin 2) F}, IsThetaCongruence (P.t c) e n r γ →
      ∀ {a b : F},
        a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
          (P.t c : FractionalIdeal (𝓞 F)⁰ F) →
        b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 →
        slash 4 γ (fun τ ↦ rmThetaAb e n a b τ ^ 8) = fun τ ↦ rmThetaAb e n a b τ ^ 8
  slash_rmLevelThetaCoord_pow_eight :
    ∀ {γ : GL (Fin 2) F}, γ ∈ rmThetaCongSubgroup (P.t c) e n r →
      ∀ (s : RMLevelIndex (P.t c) e (r * r * n)),
        slash 4 γ (fun τ ↦ rmLevelThetaCoord (P.t c) e n r τ s 0 ^ 8) =
          fun τ ↦ rmLevelThetaCoord (P.t c) e n r τ s 0 ^ 8
  exists_nonzero_classicalPrincipalForm :
    2 ≤ Module.finrank ℚ F →
      let hM : 8 * (r * r * n) * polDegree (P.t c) e ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num)
          (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))
          (odd_polDegree_of_isOddPolChoice he).pos.ne'
      ∃ (w : ℕ) (Ψ : HolomorphicHalfSpaceRing F),
        0 < w ∧ Ψ ∈ classicalPrincipalSubmodule P (w : ℤ) (natIdeal F hM) c ∧ Ψ ≠ 0

end ThetaModularLaw

section CuspThetaUnit

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Pillar 2 (`S10` Cusp Unit Property of Rank-1-over-`𝓞_F` Theta Null `θ_0(0)`):**
for any base ring `R`, unit `ζ : Rˣ`, and unit subgroup `U` of squares of units preserving `L`,
`θ_0(0)` (and hence `θ_0(0)^2` and `θ_0(0)^{4·2^g}`) lifts into `FormalRingQ0Lat L M_hi ... R`
with constant term `1`, so it is a unit in `FormalRingQ0Lat ... R`. -/
structure CuspThetaUnitPkg (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    (R : Type*) [CommRing R] (ζ : Rˣ) : Type _ where
  /-- Formal `q`-series of `θ_0(0)` inside `FormalRingQ0Lat ... R`. -/
  theta0 : FormalRingQ0Lat L M_hi hL_hi U hU hUL R
  /-- Constant term of `θ_0(0)` is `1`. -/
  constCoeff_theta0 : FormalRingQ0Lat.constCoeffHom R theta0 = 1
  /-- `θ_0(0)` is a unit in `FormalRingQ0Lat ... R`. -/
  isUnit_theta0 : IsUnit theta0
  /-- `θ_0(0)^2` has constant term `1` and is a unit in `FormalRingQ0Lat ... R`. -/
  constCoeff_theta0_sq : FormalRingQ0Lat.constCoeffHom R (theta0 ^ 2) = 1
  isUnit_theta0_sq : IsUnit (theta0 ^ 2)
  /-- `θ_0(0)^{4·2^g}` has constant term `1` and is a unit in `FormalRingQ0Lat ... R`. -/
  isUnit_theta0_augPow : IsUnit (theta0 ^ (4 * 2 ^ Module.finrank ℚ F))

end CuspThetaUnit

section CharZeroKeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- Open abelian locus `U = ν_aug⁻¹(C0 \ cusps)` of `rmMinCompactAug X C_aug` over any
Noetherian domain `O` (no `IsDiscreteValuationRing O` assumption). -/
abbrev augMinCompactOpen (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : (rmMinCompactAug X C_aug).Opens :=
  rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0

/-- Structure morphism `rmMinCompactAug X C_aug ⟶ Spec O` over any Noetherian domain `O`. -/
abbrev augMinCompactBase (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : rmMinCompactAug X C_aug ⟶ Spec (.of O) :=
  rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom

/-- Ample theta-null line bundle `L_Y = ν_aug^* (C0.proj^* 𝒪(1))` on `rmMinCompactAug X C_aug`
over any Noetherian domain `O`. -/
abbrev augMinCompactThetaLine (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : InvertibleSheaf (rmMinCompactAug X C_aug) :=
  (InvertibleSheaf.pullback
    (rmMinCompactAugToNull X C_aug ≫ (C0.proj ()).left ≫ Limits.prod.fst)).obj
    (projSpaceTwistingSheafOne _)

/-- Canonical Hodge line bundle `ω_U` on `augMinCompactOpen X C_aug` over any Noetherian
universally Japanese domain `O` (no `IsDiscreteValuationRing O` or `IsNormalScheme X.U_ab`). -/
def augMinCompactHodgeOpen (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    InvertibleSheaf (augMinCompactOpen X C_aug).toScheme :=
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
    X.relDim
  (InvertibleSheaf.pullback (finiteToAbelianOfRmMinCompactAug X C_aug hA3)).obj
    (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F))

/-- Pullback of the weight-`1/2` theta-null bundle `L₀ = (levelCoordBundle C 0).pull X.U_ab.ι`
to `augMinCompactOpen X C_aug`. -/
def augMinCompactHalfThetaOpen (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    InvertibleSheaf (augMinCompactOpen X C_aug).toScheme :=
  (InvertibleSheaf.pullback
    (finiteToAbelianOfRmMinCompactAug X C_aug hA3 ≫
      X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)).obj
    (projSpaceTwistingSheafOne _)

/-- Generic-fiber open locus `U_K = U ×_{Spec O} Spec (Frac O)` for `U = augMinCompactOpen`. -/
abbrev augMinCompactOpenGenFiber (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Scheme.{0} :=
  Limits.pullback ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
    (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))

/-- **Pillar 3 (`S10` Char-0 Key Formula Interface):**
relates `ω_U`, `L₀`, and `L_Y` on `U_K = augMinCompactOpenGenFiber X C_aug` (`K = FractionRing O`):
1. Exact weight-`2·2^g` relation `L₀^{⊗ (4·2^g)} ≅ L_Y|_U` (holding integrally over `O`!).
2. Char-0 Key Formula power isomorphism `(ω_U^{⊗ M})|_K ≅ (L₀^{⊗ (2 * M)})|_K` (and hence
   `(ω_U^{⊗ (M * 2 * 2^g)})|_K ≅ (L_Y^{⊗ M})|_K`), matching `θ_0(0)^2` on cusp charts. -/
structure CharZeroKeyFormulaPkg (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) : Type where
  /-- Exact integral identification `L₀^{⊗ (4·2^g)} ≅ L_Y|_U` on `augMinCompactOpen X C_aug`. -/
  halfTheta_pow_iso_thetaLine :
    Nonempty ((TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3)
        (4 * 2 ^ Module.finrank ℚ F)).obj ≅
      ((InvertibleSheaf.pullback (augMinCompactOpen X C_aug).ι).obj
        (augMinCompactThetaLine X C_aug)).obj)
  /-- Positive exponent `M > 0` for the char-0 Key Formula on `U_K` (`M = 1` gives exact
  `(L₀^{⊗ 2})|_K ≃ ω_U|_K`). -/
  expM : ℕ
  hexpM : 0 < expM
  /-- Char-0 Key Formula isomorphism `(ω_U^{⊗ M})|_K ≅ (L₀^{⊗ (2 * M)})|_K` on `U_K`. -/
  hodge_key_genFiber :
    let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
      Limits.pullback.fst _ _
    Nonempty (((InvertibleSheaf.pullback pK).obj
        (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) expM)).obj ≅
      ((InvertibleSheaf.pullback pK).obj
        (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * expM))).obj)
  /-- Consequent char-0 Key Formula `(ω_U^{⊗ (2 * 2^g * M)})|_K ≅ (L_Y^{⊗ M})|_K` on `U_K`. -/
  hodge_thetaLine_genFiber :
    let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
      Limits.pullback.fst _ _
    Nonempty (((InvertibleSheaf.pullback pK).obj
        (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3)
          (2 * 2 ^ Module.finrank ℚ F * expM))).obj ≅
      ((InvertibleSheaf.pullback (pK ≫ (augMinCompactOpen X C_aug).ι)).obj
        (TauCeti.tensorPow (augMinCompactThetaLine X C_aug) expM)).obj)

end CharZeroKeyFormula

section AllCuspNormConst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Pillar 4 (`S10` All-Cusps `normConstTerm` Normalization Hub):**
packages the complete analytic normalization identities at ALL cusps `𝒜 : CuspRep F` for
`ModularForms k (K1 𝔫)` and `ModularFormsChar k 𝔫 ψ`. -/
structure AllCuspNormConstPkg (P : PolarizationData F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) : Prop where
  /-- Exact all-cusp normalization: `normConstTerm = diffNormFactor * adelicNormConstTerm`. -/
  normConstTerm_eq :
    ∀ {f : AdelicFn F} (𝒜 : CuspRep F),
      normConstTerm P k 𝔫 f 𝒜 =
        diffNormFactor F k * adelicNormConstTerm k 𝔫 f (cuspRepToGL P 𝒜)
  /-- `constTermMap` lands in `C_pkSpace p k 𝔫 ℂ` for every `f ∈ ModularForms k (K1 𝔫)`. -/
  constTermMap_mem_C_pkSpace :
    ∀ {f : AdelicFn F}, f ∈ ModularForms k (K1 𝔫) →
      constTermMap P p k 𝔫 f ∈ C_pkSpace p k 𝔫 ℂ
  /-- `constTermMap` lands in `C_pkChar p k 𝔫 ℂ ψ` for every `f ∈ ModularFormsChar k 𝔫 ψ`. -/
  constTermMap_mem_C_pkChar :
    ∀ {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F},
      f ∈ ModularFormsChar k 𝔫 ψ → constTermMap P p k 𝔫 f ∈ C_pkChar p k 𝔫 ℂ ψ
  /-- Compatibility of `constTermMap` with diamond operators `diamond 𝔫 𝔞`. -/
  constTermMap_diamond :
    ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F},
      f ∈ ModularForms k (K1 𝔫) →
      constTermMap P p k 𝔫 (diamond 𝔫 𝔞 f) = diamondCusp 𝔫 𝔞 ℂ (constTermMap P p k 𝔫 f)
  /-- Compatibility of `constTermMap` with `qExp` at all standard `∞`-cusps. -/
  constTermMap_infty :
    ∀ {f : AdelicFn F}, f ∈ ModularForms k (K1 𝔫) → ∀ cl : NarrowClassGroup F,
      constTermMap P p k 𝔫 f (componentRep P cl) = (qExp P k f).const cl
  /-- Exact `p`-unramified vanishing characterization in terms of `normConstTerm`. -/
  constTermMap_eq_zero_iff :
    ∀ {f : AdelicFn F}, f ∈ ModularForms k (K1 𝔫) →
      (constTermMap P p k 𝔫 f = 0 ↔
        ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0)
  /-- Exact `CuspForms` vanishing characterization at ALL cusps `𝒜 : CuspRep F`. -/
  mem_cuspForms_iff_forall_normConstTerm :
    ∀ {f : AdelicFn F}, f ∈ ModularForms k (K1 𝔫) →
      (f ∈ CuspForms k (K1 𝔫) ↔ ∀ 𝒜 : CuspRep F, normConstTerm P k 𝔫 f 𝒜 = 0)

end AllCuspNormConst

section RouteCppGAGAHub

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Pillar 5 (`S10` Frozen Hub Interface `RouteCppGAGAPkg`):**
connects a `ℂ`-vector space of algebraic sections `AlgSections` (e.g. `Γ(Y_ℂ, ℒ_ℂ)` or
`ℂ ⊗_O Γ(Y_O, ℒ_O)`) to `bs-int`'s `ModularForms k (K1 𝔫)` and `ModularFormsChar k 𝔫 ψ` with full
compatibility for `qExp P k`, `CuspForms k (K1 𝔫)`, `diamond 𝔫 𝔞`, and `normConstTerm P k 𝔫 f 𝒜`
at **all** cusps `𝒜 : CuspRep F`. -/
structure RouteCppGAGAPkg (P : PolarizationData F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (AlgSections : Type*) [AddCommGroup AlgSections] [Module ℂ AlgSections] : Type _ where
  /-- Algebraic-to-analytic GAGA equivalence `AlgSections ≃ₗ[ℂ] ModularForms k (K1 𝔫)`. -/
  equiv : AlgSections ≃ₗ[ℂ] ModularForms (F := F) k (K1 𝔫)
  /-- Algebraic `q`-expansion map at standard `∞`-cusps. -/
  algQExp : AlgSections →ₗ[ℂ] QExpansion F ℂ
  /-- Compatibility with analytic `qExp P k`. -/
  equiv_qExp : ∀ s : AlgSections, qExp P k (equiv s).1 = algQExp s
  /-- Algebraic diamond operators `⟨𝔞⟩` on `AlgSections`. -/
  algDiamond : idealsPrimeTo (narrowRayModulus 𝔫) → AlgSections →ₗ[ℂ] AlgSections
  /-- Compatibility with analytic `diamond 𝔫 𝔞`. -/
  equiv_diamond : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (s : AlgSections),
    diamond 𝔫 𝔞 (equiv s).1 = (equiv (algDiamond 𝔞 s)).1
  /-- Algebraic normalized constant-term map at ALL cusps `𝒜 : CuspRep F`. -/
  algNormConst : CuspRep F → AlgSections →ₗ[ℂ] ℂ
  /-- Compatibility with analytic `normConstTerm P k 𝔫 _ 𝒜` at ALL cusps `𝒜 : CuspRep F`. -/
  equiv_normConst : ∀ (s : AlgSections) (𝒜 : CuspRep F),
    normConstTerm P k 𝔫 (equiv s).1 𝒜 = algNormConst 𝒜 s
  /-- Algebraic `p`-unramified constant-term vector `constTermMap`. -/
  algConstMap : AlgSections →ₗ[ℂ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ)
  /-- Compatibility with analytic `constTermMap P p k 𝔫`. -/
  equiv_constMap : ∀ s : AlgSections,
    constTermMap P p k 𝔫 (equiv s).1 = algConstMap s

/-- Induced `ψ`-isotypic GAGA equivalence from `RouteCppGAGAPkg`: the `algDiamond`-`ψ`-eigenspace
of `AlgSections` identifies linearly with `ModularFormsChar k 𝔫 ψ`. -/
def RouteCppGAGAPkg.charSubmodule {P : PolarizationData F} {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    Submodule ℂ AlgSections :=
  ⨅ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
    LinearMap.ker (G.algDiamond 𝔞 - (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • LinearMap.id)

/-- Equivalence between `G.charSubmodule ψ` and `ModularFormsChar k 𝔫 ψ`. -/
def RouteCppGAGAPkg.charEquiv {P : PolarizationData F} {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    G.charSubmodule ψ ≃ₗ[ℂ] ModularFormsChar (F := F) k 𝔫 ψ where
  toFun s := ⟨(G.equiv s.1).1, Submodule.mem_inf.mpr ⟨(G.equiv s.1).2, by
    rw [Submodule.mem_iInf]
    intro 𝔞
    have hs := (Submodule.mem_iInf _).mp s.2 𝔞
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hs ⊢
    rw [G.equiv_diamond 𝔞 s.1, hs, map_smul]; rfl⟩⟩
  invFun f := ⟨G.equiv.symm ⟨f.1, (Submodule.mem_inf.mp f.2).1⟩, by
    change G.equiv.symm ⟨f.1, (Submodule.mem_inf.mp f.2).1⟩ ∈ ⨅ 𝔞, _
    rw [Submodule.mem_iInf]
    intro 𝔞
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    apply G.equiv.injective
    apply Subtype.ext
    have hf := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp f.2).2 𝔞
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hf
    rw [← G.equiv_diamond, map_smul, G.equiv.apply_symm_apply]
    exact hf⟩
  map_add' s₁ s₂ := Subtype.ext <| by
    change (G.equiv (s₁.1 + s₂.1)).1 = (G.equiv s₁.1).1 + (G.equiv s₂.1).1
    rw [G.equiv.map_add]; rfl
  map_smul' c s := Subtype.ext <| by
    change (G.equiv (c • s.1)).1 = c • (G.equiv s.1).1
    rw [G.equiv.map_smul]; rfl
  left_inv s := Subtype.ext (G.equiv.symm_apply_apply s.1)
  right_inv f := Subtype.ext <| by
    change (G.equiv (G.equiv.symm ⟨f.1, (Submodule.mem_inf.mp f.2).1⟩)).1 = f.1
    rw [G.equiv.apply_symm_apply]

end RouteCppGAGAHub

end Lib.HilbertModularForms.Geometry.Engine.GAGA
