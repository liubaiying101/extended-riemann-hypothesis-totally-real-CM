module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
public import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers

/-!
# Core definitions of the Hecke–Shimura Eisenstein series `heckeEisRawS` and `heckeEisComp`

Defines `heckeEisConst`, `heckeEisClassSum`, `heckeEisRawS`, `heckeEisRawSNonconst`,
`heckeEisAtInftyConst`, `heckeEisComp`, and `heckeEisAdelic`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Normalizing factor `C_λ` in DK21 eq. (eq:heckeeseries0). -/
def heckeEisConst (P : PolarizationData F) (k : ℤ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) : ℂ :=
  let g : ℕ := Module.finrank ℚ F
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ) * (Complex.Gamma (k : ℂ)) ^ g *
      normFactor P k cl /
    ((U.index : ℂ) * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) *
      (Ideal.absNorm 𝔫₂.1 : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)))

/-- Character-weighted partial sum `g_λ(z, s)` for a fixed wide class representative `𝔯`
(DK21 eqs. (eq:heckeeseries)–(e:heckeeseries2)). -/
def heckeEisClassSum (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (cl : NarrowClassGroup F) (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
  let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  ∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂,
    let a₀ : F := fracQuotRep q₁
    let b₀ : F := fracQuotRep q₂
    evalSignedChar χ₁ a₀ 𝔯⁻¹ *
      evalSignedChar χ₂⁻¹ (-b₀) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
      partialEis k U J₁ J₂ a₀ b₀ z s

/-- Raw Hecke–Shimura Eisenstein series `f_λ(z, s)` for `Re(2s + k) > 2` (DK21 (eq:heckeeseries0)). -/
def heckeEisRawS (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  heckeEisConst P k 𝔫₁ 𝔫₂ cl *
    ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
    rayCharGaussSum χ₂ *
    ∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := wideClassRep c
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
          ((k : ℂ) + 2 * s)) *
        heckeEisClassSum P k χ₁ χ₂ cl 𝔯 z s

/-- Analytically continued non-constant Fourier part of `heckeEisRawS` on `{Re s > -1/4}`. -/
def heckeEisRawSNonconst (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  heckeEisConst P k 𝔫₁ 𝔫₂ cl *
    ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
    rayCharGaussSum χ₂ *
    ∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := wideClassRep c
      let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
      let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
      let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
          ((k : ℂ) + 2 * s)) *
        ∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂,
          evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ *
            evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂))
              (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
            partialEisNonconstCont k U J₁ J₂ (fracQuotRep q₁) (fracQuotRep q₂) z s

/-- Constant term `c_λ(0)` at the standard `∞`-cusp `(1, cl)` for `E_k(χ₁, χ₂)`. -/
def heckeEisAtInftyConst (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (cl : NarrowClassGroup F) : ℂ :=
  let 𝔫 := 𝔫₁ * 𝔫₂
  let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
  let 𝒜 := stdInftyCuspRep cl
  if k = 1 then
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    deltaC0 P 𝔫₁ 𝔫 𝒜 * deltaCInfty P 𝔫₂ 𝔫 𝒜 *
      eisPVal P 1 χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) +
    deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 *
      eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ *
      ∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)
  else
    deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣)

/-- Holomorphic `cl`-component of `E_k(χ₁, χ₂)` given by its convergent Fourier series at `∞`. -/
def heckeEisComp (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) : ℂ :=
  (normFactor P k cl)⁻¹ *
    (heckeEisAtInftyConst P k χ₁ χ₂ cl +
      ∑' b : {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x},
        eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ (idealOfPosElem P cl b.1) * eF b.1 z)

/-- Adelic realization `ofComponents P k (𝔫₁ * 𝔫₂) (heckeEisComp P k χ₁ χ₂)`. -/
def heckeEisAdelic (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) : AdelicFn F :=
  ofComponents P k (𝔫₁ * 𝔫₂) (heckeEisComp P k χ₁ χ₂)

end Lib.HilbertModularForms
