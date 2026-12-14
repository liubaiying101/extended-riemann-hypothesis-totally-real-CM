module

public import Lib.BrumerStark.Statement.GoodBase
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Lib.HilbertModularForms.Silliman.CuspHelper

/-!
# Characteristic-0 Hasse-Lift and Constant-Term Lifting Interfaces

Defines the two characteristic-0 integral Hilbert modular form interfaces:

1. `RouteCppHasseLiftProp`: level-`1` integral `q`-expansion lift `V ∈ formsOverChar P k' 1 ℤ_[p] 1`
   and integral constant-term vector `cV ∈ C_pkSpace p k' 1 ℤ_[p]` congruent to `1` modulo `p^m`,
   matching `normConstTerm P k' 1 f 𝒜` at all `ℂ`-specializations.
2. `RouteCppConstTermLiftProp`: odd-weight (`ε = 1`) constant-term lifting (`Sil24 Prop 8.2` +
   `Thm 8.4`) over any finite flat reduced `ℤ_[p]`-algebra `R`, for characters `ψ` factoring through
   `pPartIdeal p 𝔫`, landing directly in `formsOverChar P k 𝔫 R ψ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields Lib.BrumerStark
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

/-- Squarefree prime-to-`p` level condition (`v^2 ∤ 𝔫` for every `v ∤ p`), satisfied by every
`wkLevel 𝔠 T ∅ .one` in `SillimanAssembly` and required for `constTermMap_autC`. -/
abbrev PrimeToPSquarefreeProp (F : Type) [Field F] [NumberField F] (p : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), ¬ (p : 𝓞 F) ∈ v.asIdeal → (narrowRayModulus 𝔫).exponent v ≤ 1

end Lib.HilbertModularForms.Silliman.ConstTerm

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

/-- `wkLevel 𝔠 T ∅ .one` is prime-to-`p` squarefree whenever `𝔠` is supported only at primes above `p`. -/
theorem primeToPSquarefree_wkLevel {F : Type} [Field F] [NumberField F] (p : ℕ)
    {𝔠 : (Ideal (𝓞 F))⁰} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (p : 𝓞 F) ∈ v.asIdeal) :
    ConstTerm.PrimeToPSquarefreeProp F p (wkLevel 𝔠 T ∅ .one) := by
  classical
  intro v hvp
  have hwk : wkLevel 𝔠 T ∅ .one = 𝔠 * prodIdeal T := by simp [wkLevel]
  have hv_supp : v ∉ (narrowRayModulus 𝔠).support := fun hv ↦ hvp (h𝔠_p v hv)
  have hexp0 : (narrowRayModulus 𝔠).exponent v = 0 :=
    not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hv_supp)
  rw [hwk, narrowRayModulus_exponent_mul, narrowRayModulus_exponent_prodIdeal, hexp0, zero_add]
  split_ifs <;> omega

/-- `pPartIdeal p 𝔫` divides `𝔫` in `𝓞 F`. -/
theorem pPartIdeal_dvd_self {F : Type} [Field F] [NumberField F]
    (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (pPartIdeal p 𝔫).1 ∣ 𝔫.1 := by
  classical
  refine narrowRayModulus_dvd_of_exponent_le (F := F) (I := pPartIdeal p 𝔫) (J := 𝔫) fun v ↦ ?_
  rw [pPartIdeal, narrowRayModulus_exponent_prod_pow (F := F)]
  split_ifs with hv
  · exact le_rfl
  · exact Nat.zero_le _

/-- Canonical modulus divisibility `narrowRayModulus (pPartIdeal p 𝔫) ∣ narrowRayModulus 𝔫`. -/
theorem narrowRayModulus_pPartIdeal_dvd {F : Type} [Field F] [NumberField F]
    (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    narrowRayModulus (pPartIdeal p 𝔫) ∣ narrowRayModulus 𝔫 :=
  Modulus.dvd_iff.mpr ⟨pPartIdeal_dvd_self p 𝔫, Finset.Subset.refl _⟩

/-- **Route C++ Hasse-invariant lift seam (`BS2 Lemma 5.1` / `Sil24 Thm 8.10`, char-0):**
for every prime `p` (including `p = 2` and `p ∣ d_F`), totally real `F`, polarization `P`, and
exponent `m`, there exist `M₀ > 0` and `N ≥ 1` such that for every `k' > 0` divisible by
`M₀ * (p - 1) * p^N`, there exist a level-`1`, trivial-character integral `q`-expansion
`V ∈ formsOverChar P k' 1 ℤ_[p] 1` and an integral constant-term vector `cV ∈ C_pkSpace p k' 1 ℤ_[p]`
satisfying `V ≡ 1 (mod p^m)`, `cV ≡ 1 (mod p^m)`, and matching `normConstTerm P k' 1 f 𝒜` at every
`ℂ`-specialization. -/
def RouteCppHasseLiftProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (m : ℕ),
    ∃ M₀ N : ℕ, 0 < M₀ ∧ 1 ≤ N ∧ ∀ (k' : ℕ), 0 < k' → M₀ * (p - 1) * p ^ N ∣ k' →
      ∃ (V : QExpansion F ℤ_[p]) (cV : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℤ_[p]),
        V ∈ formsOverChar P k' 1 ℤ_[p] 1 ∧
        (∀ 𝔪, (p : ℤ_[p]) ^ m ∣ V.coeff 𝔪) ∧
        (∀ c, (p : ℤ_[p]) ^ m ∣ V.const c - 1) ∧
        cV ∈ C_pkSpace p k' 1 ℤ_[p] ∧
        (∀ g, cV g - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ m}) ∧
        (∀ (φ : ℤ_[p] →+* ℂ) (f : AdelicFn F),
          f ∈ ModularFormsChar k' 1 1 → qExp P k' f = QExpansion.map φ V →
          ∀ 𝒜 : CuspRep F, normConstTerm P k' 1 f 𝒜 = φ (cV (cuspRepToGL P 𝒜)))

/-- **Route C++ odd-weight constant-term lifting seam (`Sil24 Prop 8.2` + `Thm 8.4`, `ε = 1`):**
for every prime `p`, totally real `F`, polarization `P`, prime-to-`p` squarefree level `𝔫`,
finite flat reduced `ℤ_[p]`-algebra `R`, and character `ψ₀` on
`NarrowRayClassGroup (pPartIdeal p 𝔫)`, there exists `K₀` such that for all odd `k ≥ K₀` with
`IsAdmissibleWeight p k 𝔫 R`, any `v ∈ C_pkChar p k 𝔫 R ψ` (with `ψ := ψ₀.comp (classMap ...)`)
lifts to `G_k ∈ formsOverChar P k 𝔫 R ψ` matching `constTermMap` at every `ℂ`-specialization
`φ : R →+* ℂ`. -/
def RouteCppConstTermLiftProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (_hsqf : ConstTerm.PrimeToPSquarefreeProp F p 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ),
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
        ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
        ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v

/-- `RouteCppConstTermLiftProp` restricted to totally real base fields `F` in the class `C`. -/
def RouteCppConstTermLiftFor (C : BaseFieldClass) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (_hC : C.pred F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (_hsqf : ConstTerm.PrimeToPSquarefreeProp F p 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ),
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
        ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
        ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v

theorem routeCppConstTermLiftFor_all_iff :
    RouteCppConstTermLiftFor .all ↔ RouteCppConstTermLiftProp :=
  ⟨fun h p _ {F} _ _ _ ↦ h p (F := F) trivial,
   fun h p _ {F} _ _ _ _ ↦ h p (F := F)⟩

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
