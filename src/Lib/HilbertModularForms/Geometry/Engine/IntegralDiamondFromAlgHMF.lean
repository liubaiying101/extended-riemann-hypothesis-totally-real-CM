module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Lib.HilbertModularForms.Geometry.Engine.RationalLatticeBridge

/-!
# Local-to-Global `ℤ`-Integrality and `diamondIntegralCuspStable` from `AlgHMFData`

Establishes:
1. Local-to-global `ℤ`-integrality: a rational number `q : ℚ` that lies in `ℤ_[p]` inside `ℚ_[p]`
   for every prime `p` is an integer (`exists_int_of_rat_padicIntegral`), lifted to `QExpansion F`.
2. `p`-adic integrality of `diamond 𝔫 𝔞 f` from `AlgHMFData p F P` via `qexpAlg_descent` and
   `flatBridge_of_complex` (`diamond_padicIntegral_of_algHMF`).
3. Deduction of `GeometricHMFEngineProp.diamondIntegralCuspStable` from `ℚ`-rationality plus
   `p`-adic integrality at all primes `p`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

private theorem padicInt_ringHom_complex_injective {p : ℕ} [Fact p.Prime] (φ : ℤ_[p] →+* ℂ) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hspec := PadicInt.unitCoeff_spec hx0
  have hmul : φ x = (p : ℂ) ^ x.valuation * φ (PadicInt.unitCoeff hx0 : ℤ_[p]) := by
    conv_lhs => rw [hspec]
    simp [mul_comm]
  rw [hx] at hmul
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu0 : φ (PadicInt.unitCoeff hx0 : ℤ_[p]) ≠ 0 :=
    (Units.map φ.toMonoidHom (PadicInt.unitCoeff hx0)).ne_zero
  exact mul_ne_zero (pow_ne_zero _ hp0) hu0 hmul.symm

/-- A rational number that lies in `ℤ_[p]` inside `ℚ_[p]` for every prime `p` is an integer. -/
theorem exists_int_of_rat_padicIntegral (q : ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ z : ℤ_[p], (z : ℚ_[p]) = (q : ℚ_[p])) :
    ∃ n : ℤ, (n : ℚ) = q :=
  rat_mem_int_of_forall_padicInt q fun p _ ↦ by
    obtain ⟨z, hz⟩ := h p
    exact ⟨z, hz⟩

/-- Local-to-global `ℤ`-integrality for `QExpansion F ℚ`. -/
theorem exists_qExp_int_of_rat_padicIntegral {F : Type} [Field F] [NumberField F]
    (q : QExpansion F ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ qₚ : QExpansion F ℤ_[p],
      QExpansion.map (algebraMap ℤ_[p] ℚ_[p]) qₚ = QExpansion.map (algebraMap ℚ ℚ_[p]) q) :
    ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℚ) c = q :=
  qExp_int_of_forall_prime_padicInt q h

/-- For a fixed prime `p`, if `f ∈ ModularForms k (K1 𝔫)` decomposes into `ModularFormsChar`
eigenforms whose `q`-expansions lie in `FractionRing O` (via `ιK : FractionRing O →+* ℂ`) and
`qExp P k f` is `ℤ`-integral, then `AlgHMFData.qexpAlg_descent` gives `p`-adic integrality of
`qExp P k (diamond 𝔫 𝔞 f)` directly in `QExpansion F ℤ_[p]`. -/
theorem diamond_padicIntegral_of_algHMF {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (D : AlgHMFData p F P)
    {k : ℕ} (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    (ιK : FractionRing O →+* ℂ)
    (hιζ : ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder p 𝔫 : ℂ)))
    (hadmZ : IsAdmissibleWeight p k 𝔫 ℤ_[p])
    (hadmK : IsAdmissibleWeight p k 𝔫 (FractionRing O))
    {f : AdelicFn F} {c : QExpansion F ℤ} (hc : QExpansion.map (Int.castRingHom ℂ) c = qExp P k f)
    {I : Type} [Fintype I] (ψ : I → NarrowRayClassGroup 𝔫 →* (FractionRing O)ˣ)
    (fᵢ : I → AdelicFn F) (qᵢ : I → QExpansion F (FractionRing O))
    (hfᵢ : ∀ i, fᵢ i ∈ ModularFormsChar (k : ℤ) 𝔫 ((Units.map ιK.toMonoidHom).comp (ψ i)))
    (hqᵢ : ∀ i, qExp P (k : ℤ) (fᵢ i) = QExpansion.map ιK (qᵢ i))
    (hsum : f = ∑ i : I, fᵢ i)
    (hsum_q : qExp P (k : ℤ) f = ∑ i : I, qExp P (k : ℤ) (fᵢ i))
    (hsum_dia : qExp P (k : ℤ) (diamond 𝔫 𝔞 f) =
      ∑ i : I, ιK (ψ i (rayClassMk (narrowRayModulus 𝔫) 𝔞) : FractionRing O) •
        qExp P (k : ℤ) (fᵢ i)) :
    ∃ qₚ : QExpansion F ℤ_[p],
      QExpansion.map (ιK.comp (algebraMap ℤ_[p] (FractionRing O))) qₚ =
        qExp P (k : ℤ) (diamond 𝔫 𝔞 f) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := hsum
  have hbr : ∀ i : I, ∃ xᵢ : D.AlgHMF k 𝔫 (FractionRing O),
      D.qexpAlg k 𝔫 (FractionRing O) xᵢ = qᵢ i ∧
      (∀ a, D.diamondAlg k 𝔫 (FractionRing O) a xᵢ =
        D.mapAlg (Algebra.lmul ℤ_[p] (FractionRing O) (ψ i a : FractionRing O)) xᵢ) ∧
      ∀ g, ιK (D.constAlg k 𝔫 O ζ hζ (FractionRing O) xᵢ g) = constTermMap P p k 𝔫 (fᵢ i) g :=
    fun i ↦ D.flatBridge_of_complex k hk 𝔫 O ζ hζ ιK hιζ hadmK (ψ i) (fᵢ i) (hfᵢ i) (qᵢ i) (hqᵢ i)
  choose x hx_q hx_dia _ using hbr
  let xsum : D.AlgHMF k 𝔫 (FractionRing O) := ∑ i : I, x i
  let falg : ℤ_[p] →ₗ[ℤ_[p]] FractionRing O := Algebra.linearMap ℤ_[p] (FractionRing O)
  let cₚ : QExpansion F ℤ_[p] := QExpansion.map (Int.castRingHom ℤ_[p]) c
  have hcomp : (ιK.comp (algebraMap ℤ_[p] (FractionRing O))).comp (Int.castRingHom ℤ_[p]) =
      Int.castRingHom ℂ := RingHom.ext_int _ _
  have hq_push : QExpansion.map ιK (qExpPush falg cₚ) = QExpansion.map (Int.castRingHom ℂ) c := by
    have h1 : qExpPush falg cₚ = QExpansion.map (algebraMap ℤ_[p] (FractionRing O)) cₚ := rfl
    rw [h1, ← QExpansion.map_comp, ← QExpansion.map_comp, hcomp]
  have hq_xsum : QExpansion.map ιK (D.qexpAlg k 𝔫 (FractionRing O) xsum) =
      QExpansion.map (Int.castRingHom ℂ) c := by
    rw [map_sum, map_sum]
    simp_rw [hx_q, ← hqᵢ, ← hsum_q, hc]
  have hinj_ιK : Function.Injective (QExpansion.map (F := F) ιK) := fun a b hab ↦
    Prod.ext (funext fun 𝔪 ↦ ιK.injective (congrFun (congrArg Prod.fst hab) 𝔪))
      (funext fun cl ↦ ιK.injective (congrFun (congrArg Prod.snd hab) cl))
  have hdesc_eq : D.qexpAlg k 𝔫 (FractionRing O) xsum = qExpPush falg cₚ :=
    hinj_ιK (hq_xsum.trans hq_push.symm)
  have hinj_falg : Function.Injective falg := fun a b hab ↦
    padicInt_ringHom_complex_injective (ιK.comp (algebraMap ℤ_[p] (FractionRing O)))
      (by simp only [RingHom.comp_apply]; exact congrArg ιK hab)
  obtain ⟨x₀, hx₀⟩ := D.qexpAlg_descent k hk 𝔫 hadmZ hadmK falg hinj_falg xsum cₚ hdesc_eq
  let a : NarrowRayClassGroup 𝔫 := rayClassMk (narrowRayModulus 𝔫) 𝔞
  refine ⟨D.qexpAlg k 𝔫 ℤ_[p] (D.diamondAlg k 𝔫 ℤ_[p] a x₀), ?_⟩
  rw [QExpansion.map_comp]
  have hpush_dia : QExpansion.map (algebraMap ℤ_[p] (FractionRing O))
      (D.qexpAlg k 𝔫 ℤ_[p] (D.diamondAlg k 𝔫 ℤ_[p] a x₀)) =
      D.qexpAlg k 𝔫 (FractionRing O) (D.diamondAlg k 𝔫 (FractionRing O) a xsum) := by
    change qExpPush falg (D.qexpAlg k 𝔫 ℤ_[p] (D.diamondAlg k 𝔫 ℤ_[p] a x₀)) = _
    rw [← D.qexpAlg_mapAlg, D.mapAlg_diamondAlg, hx₀]
  rw [hpush_dia]
  have hdia_xsum : D.qexpAlg k 𝔫 (FractionRing O) (D.diamondAlg k 𝔫 (FractionRing O) a xsum) =
      ∑ i : I, (ψ i a : FractionRing O) • qᵢ i := by
    change D.qexpAlg k 𝔫 (FractionRing O) (D.diamondAlg k 𝔫 (FractionRing O) a (∑ i : I, x i)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx_dia i a, D.qexpAlg_mapAlg, hx_q i]
    rfl
  rw [hdia_xsum, map_sum, hsum_dia]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← QExpansion.mapSemilinear_apply, map_smulₛₗ, QExpansion.mapSemilinear_apply, hqᵢ i]

/-- Combines `ℚ`-rationality and `p`-adic integrality at every prime `p` to deduce `ℤ`-integrality
of `qExp P k (diamond 𝔫 𝔞 f)`. -/
theorem diamond_int_of_rat_and_all_padic {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F}
    (hrat : ∃ q : QExpansion F ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f))
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], ∃ (K : Type) (_ : Field K) (_ : Algebra ℤ_[p] K)
      (ιK : K →+* ℂ) (qₚ : QExpansion F ℤ_[p]),
      QExpansion.map (ιK.comp (algebraMap ℤ_[p] K)) qₚ = qExp P k (diamond 𝔫 𝔞 f)) :
    ∃ c' : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f) := by
  refine diamondIntegralCuspStable_of_rat_and_padic P k 𝔫 𝔞 hrat fun p _ ↦ ?_
  obtain ⟨K, _, _, ιK, qₚ, hqₚ⟩ := hpadic p
  have hinj : Function.Injective (ιK.comp (algebraMap ℤ_[p] K)) :=
    padicInt_ringHom_complex_injective _
  refine ⟨IsFractionRing.lift hinj, qₚ, ?_⟩
  have hcomp : (IsFractionRing.lift hinj).comp (algebraMap ℤ_[p] ℚ_[p]) =
      ιK.comp (algebraMap ℤ_[p] K) := by
    ext x
    exact IsLocalization.lift_eq _ x
  rw [hcomp, hqₚ]

end Lib.HilbertModularForms.Geometry.Engine
