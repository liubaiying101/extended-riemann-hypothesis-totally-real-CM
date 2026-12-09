module

public import Lib.BrumerStark.Core.Defs
public import Lib.HilbertModularForms.Eisenstein.GroupRingW
public import Lib.HilbertModularForms.Interface.CuspLabels
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Conductor

/-!
# Hilbert Eisenstein series existence and constant terms

Defines the predicate `EisensteinConstTermProp` bundling analytic Eisenstein existence
(`HasEisensteinSeries`), constant-term formulas for `E_k(χ₁, χ₂)` (Dasgupta–Kakde 2021,
Theorem 4.2), level-raised imprimitive `E_k(χ₁, χ₂)|_𝔪` (Dasgupta–Kakde 2021, Theorem 4.7;
Dasgupta–Kakde 2023, Proposition 8.4), `T`-smoothed `W_k(ψ_{P_dep}, 1)` (Dasgupta–Kakde 2023,
Propositions 8.6–8.7), `p`-unramified cusp constant terms of `W_1(ψ, 1)` (Dasgupta–Kakde 2023,
Proposition 8.12), smoothed `L`-value compatibility (`smoothedLValueT`), and group-ring existence
(Dasgupta–Kakde 2023, Proposition 8.14).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

/-! ### Character conductors, signatures, Gauss sums, and smoothed `L`-values -/

/-- The Mathlib finite-order Hecke character attached to a narrow ray class character `χ`. -/
def rayCharToMathlibHecke {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    NumberField.HeckeCharacter (𝓞 F) F where
  toFun c := (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ c : ℂ)
  map_one' := by simp
  map_mul' x y := by simp
  continuous_toFun := Units.continuous_val.comp
    (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ).continuous

theorem rayCharToMathlibHecke_isFiniteOrder {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    HeckeCharacterIsFiniteOrder (rayCharToMathlibHecke χ) := by
  obtain ⟨n, hn, hpow⟩ := (HeckeCharacter.isFiniteOrder_iff _).mp
    (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ)
  refine ⟨n, hn, fun c ↦ ?_⟩
  change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ c : ℂˣ) : ℂ) ^ n = 1
  rw [← Units.val_pow_eq_pow_val, hpow c, Units.val_one]

/-- Finite part of the conductor of `χ` as a nonzero integral ideal `𝔠₀`. -/
def finiteConductor0 {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) : (Ideal (𝓞 F))⁰ :=
  ⟨(RayClassCharacter.conductor χ).finitePart,
    mem_nonZeroDivisors_of_ne_zero (RayClassCharacter.conductor χ).finitePart_ne_bot⟩

/-- `χ` is finitely primitive of modulus `𝔫` (DK21 §4: finite part of conductor equals `𝔫`). -/
def IsFinitePrimitive {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) : Prop :=
  (RayClassCharacter.conductor χ).finitePart = 𝔫.1

/-- Primitive avatar `χ⁰` of `χ` viewed on the narrow ray class group of its finite conductor. -/
def rayCharPrimFin {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    NarrowRayClassGroup (finiteConductor0 χ) →* ℂˣ :=
  (RayClassCharacter.primitiveCharacter χ).induced <|
    (Modulus.dvd_iff (𝔪 := RayClassCharacter.conductor χ)
      (𝔫 := narrowRayModulus (finiteConductor0 χ))).mpr
      ⟨dvd_rfl, (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ)).2⟩

/-- Real parity `q_w ∈ ZMod 2` of `χ` at a real infinite place `w` of `F`. -/
def charSign {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) : ZMod 2 :=
  (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ).infinityType.realParity w

/-- Compatibility of character signatures with parallel weight `k`: `q₁ + q₂ ≡ (k, …, k) (mod 2)`. -/
def HasCompatibleSign (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) : Prop :=
  ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ₁ w + charSign χ₂ w = (k : ZMod 2)

/-- `χ` is totally odd (`q_w = 1` at every real place `w`). -/
def IsTotallyOddChar {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) : Prop :=
  ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ w = 1

/-- Evaluate `χ` on a fractional ideal `I`, returning `0` when `I` is not prime to `𝔫`. -/
def charOnFracIdeal {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : ℂ :=
  open Classical in
  if h : I ∈ idealsPrimeTo (narrowRayModulus 𝔫) then (χ (rayClassMk (narrowRayModulus 𝔫) ⟨I, h⟩) : ℂ)
  else 0

/-- Primitive value `χ⁰(v)` on a finite place `v` (`0` if `χ` is ramified at `v`). -/
def rayCharPrimEval {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 F)) : ℂ :=
  open Classical in
  let hχ := rayCharToMathlibHecke χ
  if hχ.IsUnramifiedAt v then hχ.localValue v else 0

/-- Analytically continued primitive Hecke `L`-function `L(χ⁰, s)` (via Tate's thesis). -/
def rayCharLValue {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (s : ℂ) : ℂ :=
  New.Tower.heckeLContinued (rayCharToMathlibHecke χ) (rayCharToMathlibHecke_isFiniteOrder χ) s

/-- `(S, T)`-smoothed `L`-value `L_{S,T}(χ, s)` (`dk.txt` L124, L2811). -/
def rayCharLValueST {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  rayCharLValue χ s *
    (∏ v ∈ S, ((1 : ℂ) - rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) *
    (∏ v ∈ T, ((1 : ℂ) - rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (1 - s)))

/-- Auxiliary prime quotient `𝔫 / 𝔠₀` when `𝔠₀ ∣ 𝔫`. -/
def imprimitivePart {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) : (Ideal (𝓞 F))⁰ :=
  idealDiv 𝔫 (finiteConductor0 χ)

/-- Primes dividing `𝔫` that do not divide `𝔣` (`T_{𝔫, 𝔣}` in DK21 Thm 4.2). -/
def primesDivNotDiv (𝔫 𝔣 : (Ideal (𝓞 F))⁰) : Finset (HeightOneSpectrum (𝓞 F)) :=
  open Classical in (narrowRayModulus 𝔫).support \ (narrowRayModulus 𝔣).support

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- DK21/DK23 signed evaluation `sgn(x)^q χ(x I)` with the `x = 0` convention (`dk.txt` Rem. 8.5). -/
def evalSignedChar {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (x : F)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : ℂ :=
  open Classical in
  if hx : x = 0 then if 𝔫 = 1 then charOnFracIdeal χ I else 0
  else
    (∏ w : {w : InfinitePlace F // w.IsReal},
      if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) *
      charOnFracIdeal χ (toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I)

/-- DK21 Gauss sum `τ(χ) = τ(χ⁰)` (`dk21_constant_terms.tex` Def. 4.1). -/
def rayCharGaussSum {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) : ℂ :=
  let 𝔟 := finiteConductor0 χ
  let 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  let I : Submodule (𝓞 F) F :=
    (((FractionalIdeal.mk0 F 𝔟)⁻¹ * 𝔡Inv : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
  let J : Submodule (𝓞 F) I :=
    (((𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)).comap I.subtype
  ∑ᶠ q : I ⧸ J,
    let x : F := (Quotient.out q : I).1
    evalSignedChar (rayCharPrimFin χ) x (FractionalIdeal.mk0 F 𝔟 * 𝔡Inv⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ))

/-- Indicator `δ_{∞, 𝒜}(𝔞)` of `[𝒜] ∈ C_∞(𝔞, 𝔫)`. -/
def deltaCInfty (P : PolarizationData F) (𝔞 𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : ℂ :=
  open Classical in if 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔞 𝔫 then 1 else 0

/-- Indicator `δ_{0, 𝒜}(𝔞)` of `[𝒜] ∈ C_0(𝔞, 𝔫)`. -/
def deltaC0 (P : PolarizationData F) (𝔞 𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : ℂ :=
  open Classical in if 𝒜.toCusp P 𝔫 ∈ C0Set 𝔞 𝔫 then 1 else 0

/-- DK21 constant-term building block `P_𝒜(χ₁, χ₂, k, S, T)` (`dk21_constant_terms.tex` (18)–(19)). -/
def eisPVal {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝒜 : CuspRep F) (S T : Finset (HeightOneSpectrum (𝓞 F))) : ℂ :=
  let 𝔟₀ := finiteConductor0 χ₂
  let χprod := inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹
  let χ := rayCharPrimFin χprod
  let 𝔣 := finiteConductor0 χprod
  ((2 : ℂ) ^ Module.finrank ℚ F)⁻¹ * (rayCharGaussSum χprod / rayCharGaussSum χ₂⁻¹) *
    (((Ideal.absNorm 𝔟₀.1 : ℂ) / (Ideal.absNorm 𝔣.1 : ℂ)) ^ k) *
    evalSignedChar χ₁ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔟₀)⁻¹) *
    evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
    rayCharLValue χ⁻¹ (1 - (k : ℂ)) *
    (∏ v ∈ S, ((1 : ℂ) - rayCharPrimEval χ⁻¹ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1))) *
    (∏ v ∈ T, ((1 : ℂ) - rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-k)))

end TotallyReal

/-! ### `EisensteinConstTermProp` -/

/-- **Frozen seam `S-#2`** (`T-EIS`, Phase II Wave 0): existence and cusp constant-term formulas
for analytic and group-ring Hilbert Eisenstein series (`dk21_constant_terms.tex §4`,
`dk.txt §§8.1–8.3`, `BS2_selfcontained_lead.md` Lemma 5.0). -/
structure EisensteinConstTermProp : Prop where
  /-- Existence of `E_k(χ₁, χ₂)` for all `k ≥ 1`, sign-compatible `(χ₁, χ₂)`, except `g=1,k=2,1,1`. -/
  hasEisenstein :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 1 ≤ k →
      ∀ (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
        (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ), HasCompatibleSign k χ₁ χ₂ →
        ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧ RayClassCharacter.conductor χ₁ = Modulus.one F ∧
          RayClassCharacter.conductor χ₂ = Modulus.one F) →
        HasEisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂
  /-- DK21 Theorem 4.2(1) (`k > 1`, `χ₂` finitely primitive of conductor `𝔫₂`). -/
  constTerm_gt_one :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k →
      ∀ (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
        (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ), HasCompatibleSign k χ₁ χ₂ → IsFinitePrimitive χ₂ →
        ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧ RayClassCharacter.conductor χ₁ = Modulus.one F ∧
          RayClassCharacter.conductor χ₂ = Modulus.one F) →
        ∀ 𝒜 : CuspRep F,
          let 𝔫 := 𝔫₁ * 𝔫₂
          let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
          normConstTerm P k 𝔫 (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂) 𝒜 =
            deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣)
  /-- DK21 Theorem 4.2(2) (`k = 1`, `χ₂` finitely primitive, `gcd(𝔫₁, 𝔫₂) = 1`). -/
  constTerm_eq_one :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
      (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ),
      HasCompatibleSign 1 χ₁ χ₂ → IsFinitePrimitive χ₂ → IsCoprime 𝔫₁.1 𝔫₂.1 →
      ∀ 𝒜 : CuspRep F,
        let 𝔫 := 𝔫₁ * 𝔫₂; let 𝔞₀ := finiteConductor0 χ₁; let 𝔞₁ := imprimitivePart χ₁
        let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
        normConstTerm P 1 𝔫 (eisensteinSeries P 1 𝔫₁ 𝔫₂ χ₁ χ₂) 𝒜 =
          deltaC0 P 𝔫₁ 𝔫 𝒜 * deltaCInfty P 𝔫₂ 𝔫 𝒜 *
            eisPVal P 1 χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) +
          deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 *
            eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ *
            ∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)
  /-- DK21 Theorem 4.7(1) / DK23 Prop 8.4 (`k > 1`, level-raised imprimitive `E_k(χ₁, χ₂)|_𝔪`). -/
  constTerm_levelRaised_gt_one :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k →
      ∀ (𝔫₁ 𝔫₂ 𝔩 𝔪 : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
        (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ), HasCompatibleSign k χ₁ χ₂ →
        IsCoprime (finiteConductor0 χ₁).1 (finiteConductor0 χ₂).1 →
        Squarefree (imprimitivePart χ₁).1 → IsCoprime (finiteConductor0 χ₁).1 (imprimitivePart χ₁).1 →
        Squarefree (imprimitivePart χ₂).1 → IsCoprime (finiteConductor0 χ₂).1 (imprimitivePart χ₂).1 →
        IsCoprime (imprimitivePart χ₂).1 𝔫₁.1 → Squarefree 𝔩.1 → IsCoprime (𝔫₁ * 𝔫₂).1 𝔩.1 →
        𝔪.1 ∣ 𝔩.1 → ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
          RayClassCharacter.conductor χ₁ = Modulus.one F ∧
          RayClassCharacter.conductor χ₂ = Modulus.one F) →
        ∀ 𝒜 : CuspRep F,
          let 𝔫 := 𝔫₁ * 𝔫₂ * 𝔩
          let 𝔞₁ := imprimitivePart χ₁; let 𝔟₀ := finiteConductor0 χ₂; let 𝔟₁ := imprimitivePart χ₂
          normConstTerm P k 𝔫 (levelRaise k 𝔪 (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂)) 𝒜 =
            deltaCInfty P 𝔟₀ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 (JSetCompl P 𝔫 𝔟₁ 𝒜) (JSet P 𝔫 𝔞₁ 𝒜) *
              (∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
              (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) *
              (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹)
  /-- DK21 Theorem 4.7(2) / DK23 Prop 8.4 (`k = 1`, level-raised imprimitive `E_1(χ₁, χ₂)|_𝔪`). -/
  constTerm_levelRaised_eq_one :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (𝔫₁ 𝔫₂ 𝔩 𝔪 : (Ideal (𝓞 F))⁰)
      (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ),
      HasCompatibleSign 1 χ₁ χ₂ → IsCoprime 𝔫₁.1 𝔫₂.1 →
      Squarefree (imprimitivePart χ₁).1 → IsCoprime (finiteConductor0 χ₁).1 (imprimitivePart χ₁).1 →
      Squarefree (imprimitivePart χ₂).1 → IsCoprime (finiteConductor0 χ₂).1 (imprimitivePart χ₂).1 →
      Squarefree 𝔩.1 → IsCoprime (𝔫₁ * 𝔫₂).1 𝔩.1 → 𝔪.1 ∣ 𝔩.1 →
      ∀ 𝒜 : CuspRep F,
        let 𝔫 := 𝔫₁ * 𝔫₂ * 𝔩
        let 𝔞₀ := finiteConductor0 χ₁; let 𝔞₁ := imprimitivePart χ₁
        let 𝔟₀ := finiteConductor0 χ₂; let 𝔟₁ := imprimitivePart χ₂
        normConstTerm P 1 𝔫 (levelRaise 1 𝔪 (eisensteinSeries P 1 𝔫₁ 𝔫₂ χ₁ χ₂)) 𝒜 =
          deltaC0 P 𝔫₁ 𝔫 𝒜 * deltaCInfty P 𝔟₀ 𝔫 𝒜 *
            eisPVal P 1 χ₁ χ₂ 𝒜 (JSetCompl P 𝔫 𝔟₁ 𝒜) (JSet P 𝔫 𝔞₁ 𝒜) *
            (∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
            (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) *
            (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹) +
          deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 *
            eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) (JSet P 𝔫 𝔟₁ 𝒜) *
            (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
            (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) *
            (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹)
  /-- DK23 Prop 8.6 (`dk.txt` L2835–2847): constant terms of `W_k(ψ_{P_dep}, 1)` for odd `k > 1`. -/
  constTerm_analyticWk_gt_one :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k → Odd k →
      ∀ (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
        (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ), IsFinitePrimitive ψ → IsTotallyOddChar ψ →
        (∀ v ∈ P_dep, ¬ v.asIdeal ∣ 𝔠.1) → (∀ v ∈ T, ¬ v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1) →
        ∀ 𝒜 : CuspRep F,
          let 𝔫 := wkLevel 𝔠 T P_dep .psiP
          normConstTerm P k 𝔫 (analyticWk P k 𝔠 T P_dep ψ .psiP) 𝒜 =
            deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 *
              (rayCharGaussSum ψ / (Ideal.absNorm 𝔠.1 : ℂ) ^ k) *
              evalSignedChar ψ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) *
              (rayCharLValue ψ⁻¹ (1 - (k : ℂ)) / (2 : ℂ) ^ Module.finrank ℚ F) *
              (∏ v ∈ P_dep, ((1 : ℂ) - charOnIdeal ψ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ k)) *
              (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal)) *
              (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ k))
  /-- DK23 Prop 8.7 (`dk.txt` L2883–2947): constant terms of `W_1(ψ_{P_dep}, 1)`. -/
  constTerm_analyticWk_eq_one :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (𝔠 : (Ideal (𝓞 F))⁰)
      (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ),
      IsFinitePrimitive ψ → IsTotallyOddChar ψ →
      (∀ v ∈ P_dep, ¬ v.asIdeal ∣ 𝔠.1) → (∀ v ∈ T, ¬ v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1) →
      ∀ 𝒜 : CuspRep F,
        let 𝔫 := wkLevel 𝔠 T P_dep .psiP
        normConstTerm P 1 𝔫 (analyticWk P 1 𝔠 T P_dep ψ .psiP) 𝒜 =
          deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 * (rayCharGaussSum ψ / (Ideal.absNorm 𝔠.1 : ℂ)) *
            evalSignedChar ψ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) *
            (rayCharLValue ψ⁻¹ 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
            (∏ v ∈ P_dep, ((1 : ℂ) - charOnIdeal ψ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ))) *
            (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal)) *
            (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ))) +
          deltaCInfty P (𝔠 * prodIdeal T) 𝔫 𝒜 * evalSignedChar ψ⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
            (rayCharLValueST ψ ∅ T 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
            (∏ v ∈ JSet P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
            (∏ v ∈ JSetCompl P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal))
  /-- Constant terms of `W_1(ψ, 1)` on `CuspPUnram p 𝔫` when `𝔓 ≠ 1` divides `𝔠` (DK23 Prop 8.12,
  BS2 Lemma 5.0 for arbitrary finite `T`). -/
  constTerm_W1_pUnram :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔠 : (Ideal (𝓞 F))⁰)
      (T : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ),
      IsTotallyOddChar ψ → Squarefree (imprimitivePart ψ).1 →
      IsCoprime (finiteConductor0 ψ).1 (imprimitivePart ψ).1 → (∀ v ∈ T, ¬ v.asIdeal ∣ 𝔠.1) →
      let 𝔫 := wkLevel 𝔠 T ∅ .one
      pPartIdeal p 𝔫 ≠ 1 → (pPartIdeal p 𝔫).1 ∣ 𝔠.1 →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 →
        let 𝔠₀ := finiteConductor0 ψ; let 𝔠₁ := imprimitivePart ψ
        normConstTerm P 1 𝔫 (analyticWk P 1 𝔠 T ∅ ψ .one) 𝒜 =
          deltaCInfty P (𝔠₀ * prodIdeal T) 𝔫 𝒜 *
            evalSignedChar (rayCharPrimFin ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
            (rayCharLValueST ψ ∅ T 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
            (∏ v ∈ JSet P 𝔫 𝔠₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
            (∏ v ∈ JSetCompl P 𝔫 𝔠₁ 𝒜, ((1 : ℂ) - rayCharPrimEval ψ v))
  /-- Bridge between `rayCharLValueST` and `Lib.BrumerStark.smoothedLValueT` via `rayClassArtinMap`. -/
  rayCharLValueST_eq_smoothedLValueT :
    ∀ (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
      [IsAbelianGalois F H] (𝔠 : (Ideal (𝓞 F))⁰)
      (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
      (S T : Finset (HeightOneSpectrum (𝓞 F))) (χ : (H ≃ₐ[F] H) →* ℂˣ),
      rayCharLValueST (χ.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)) S T 0 =
        Lib.BrumerStark.smoothedLValueT F H S T χ
  /-- DK23 Prop 8.14 (`dk.txt` L3104–3190): existence of `W_k` in `M_k(𝔫, Frac(R), ψ)`. -/
  prop_8_14_groupRingW :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 1 ≤ k → Odd k →
      ∀ (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (v : WkVariant),
        v ≠ .dual → IntegralLatticeFull P k (wkLevel 𝔠 T P_dep v) →
        ∀ (O R : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
          [CommRing R] [IsReduced R] [Algebra O R] [Module.Finite O R] [Module.IsTorsionFree O R],
          (∃ ι : O →+* ℂ, Function.Injective ι) →
          ∀ (ψ : NarrowRayClassGroup 𝔠 →* Rˣ),
          (∀ φ : R →+* ℂ, IsTotallyOddChar ((Units.map φ.toMonoidHom).comp ψ)) →
          (∀ v' ∈ P_dep, ¬ v'.asIdeal ∣ 𝔠.1) →
          (∀ v' ∈ T, ¬ v'.asIdeal ∣ (𝔠 * prodIdeal P_dep).1) →
          HasGroupRingW P k 𝔠 T P_dep (Localization R⁰)
            ((Units.map (algebraMap R (Localization R⁰)).toMonoidHom).comp ψ) v

end Lib.HilbertModularForms
