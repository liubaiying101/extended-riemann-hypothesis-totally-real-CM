module

public import Lib.BrumerStark.Interface.EisensteinCongruenceDatum
public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.ClassField.Places.GaloisDefs
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Ordinary Hilbert Modular Galois Representations Interface

Defines `OrdinaryHilbertGaloisRepDatum`, `OrdinaryHilbertGaloisRepProp`, and `RibetTrackProp` over
`EisensteinCongruenceDatum`, following Dasgupta–Kakde, *Ann. of Math.* (2) **197** (2023),
289–388 (`arXiv:2010.00657v3`), §8.5 and §9.1–9.2.

This file contains only definitions, a structure, `Prop` statements, and one implication.

## Contents

Over an `EisensteinCongruenceDatum` `E`:

1. **Ordinary newform decomposition** (DK §8.5; Hida/Wiles multiplicity one): a finite index set
   `Mbar` (DK's set `M` of Eisenstein-congruent `ℓ`-ordinary cuspidal newforms), and for each
   `f ∈ Mbar` an eigensystem `λ_f : 𝕋̃_𝔐 →ₐ[O] O'`, `t ↦ c(1, (f_ℓ)|t)`, such that
   `𝕋_𝔐 ↪ 𝕋̃_𝔐 ↪ ∏_{f ∈ Mbar} O'` is injective (`eig_injective`). Together with finiteness of `O'`
   over the DVR `O` (`finite`), `eig_injective` yields divisibility transfer
   (`Tsub_dvd_pow_of_eig_dvd`) without equal-degree Hecke fields.
2. **Galois representations** (DK §9.1, Hida–Wiles): `ρ_f : Gal(Ω/F) →* GL₂(O')` continuous,
   unramified outside `𝔫ℓ`, with Frobenius trace and determinant given by DK §9.1 (2)/(113), odd,
   irreducible, `ℓ`-ordinary as in DK (110)/(114), and satisfying the Ribet-wrench hypotheses of DK
   Prop. 9.3 (Lemma 9.1 for non-CM `f`, Lemma 9.2 for CM `f`).
3. `OrdinaryHilbertGaloisRepProp` and `RibetTrackProp`.

## Design of the interface

* **Uniform coefficient ring `O'`.** All eigensystems and representations take values in one finite
  DVR extension `O'` of `O`, with `K' = FractionRing O'`. This lets the Ribet argument embed
  `𝕋_𝔐 ↪ ∏_f K'` (DK (112)) without base-changing `R_Ψ` from `O` to `O'`, while `eig_injective`
  and finiteness over `O` yield `Tsub_dvd_pow_of_eig_dvd`.
* **Integral model and continuity.** `ρ_f` takes values in `GL₂(O')`, with DK's local/global bases
  taken in `GL₂(K')` via `repMatrixK`. Continuity requires every congruence kernel
  `ρ_f(g) ≡ 1 (mod 𝔪_{O'}^n)` to be open in the Krull topology (`IsAdicContinuousRep`).
* **Galois group.** `Gal(New.Ω/F)` with `[Algebra F New.Ω]` (`New.Ω = AlgebraicClosure ℚ`), places
  of `New.Ω` as valuation subrings, and `New.IsFrob`, `New.IsPlaceOver`, `New.inertiaGroup`,
  `New.decompGroup`, `New.IsComplexConj` from `Lib.ClassField.Places.GaloisDefs`, matching
  `New.chebotarev` (`Lib.ClassField.Global.Chebotarev`).
* **Existential statement.** `OrdinaryHilbertGaloisRepProp` asserts the existence of an
  `EisensteinCongruenceDatum` together with Galois representations over it (an abstract datum need
  not come from Hilbert modular forms); in particular
  `OrdinaryHilbertGaloisRepProp → EisensteinCongruenceProp`
  (`eisensteinCongruenceProp_of_ordinaryHilbertGaloisRepProp`), and `RibetTrackProp` consumes
  `RitterWeissProp` and `OrdinaryHilbertGaloisRepProp`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Matrix

namespace Lib.BrumerStark

/-! ### Representation-theoretic vocabulary over `Gal(New.Ω/F)` -/

section RepVocabulary

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
  {O' : Type} [CommRing O'] [IsDomain O']

/-- `ρ : Gal(New.Ω/F) →* GL₂(O')` is continuous for the Krull topology and the `𝔪_{O'}`-adic
topology: for every `n`, the congruence kernel `{g | ρ(g) ≡ 1 (mod 𝔪_{O'}^n)}` is open (DK §9.1
"continuous Galois representation"; used in `L3695–3697`, `L4120`,
`L3824–3825`). -/
def IsAdicContinuousRep [IsLocalRing O'] (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') : Prop :=
  ∀ n : ℕ, IsOpen {g : Gal(New.Ω/F) | ∀ i j : Fin 2,
    (ρ g : Matrix (Fin 2) (Fin 2) O') i j - (1 : Matrix (Fin 2) (Fin 2) O') i j ∈
      IsLocalRing.maximalIdeal O' ^ n}

/-- The matrix of `ρ(g)` over `K' = FractionRing O'` (DK's `ρ_f : G_F → GL₂(E)`). -/
def repMatrixK (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') (g : Gal(New.Ω/F)) :
    Matrix (Fin 2) (Fin 2) (FractionRing O') :=
  (ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' (FractionRing O'))

/-- `M⁻¹ X M` for `M ∈ GL₂(K')`: the matrix of `X` in the basis given by the columns of `M`. -/
def conjByGL (M : GL (Fin 2) (FractionRing O')) (X : Matrix (Fin 2) (Fin 2) (FractionRing O')) :
    Matrix (Fin 2) (Fin 2) (FractionRing O') :=
  ((M⁻¹ : GL (Fin 2) (FractionRing O')) : Matrix (Fin 2) (Fin 2) (FractionRing O')) * X *
    (M : Matrix (Fin 2) (Fin 2) (FractionRing O'))

/-- **`ℓ`-ordinary basis at a place** (DK (110); DK (114), `L3709–3713`; DK
(115), `L3735–3740`): the columns of `M ∈ GL₂(K')` form a basis in which, for every `g` in the
decomposition group of the place `A` of `New.Ω`, `ρ(g)` is upper triangular,
`M⁻¹ ρ(g) M = [[*, *], [0, η(g)]]`, with `η` unramified (`η = 1` on the inertia group) and
`η(Frob_A) = u` for every arithmetic Frobenius at `A` for `q = N𝔭` (DK: `η_𝔭(rec(ϖ⁻¹)) = c(𝔭, f_𝔭)`,
`rec(ϖ⁻¹)` an arithmetic Frobenius in Serre's conventions, `L3583–3588`). The first column spans
DK's line `V_{𝔭,f}` (`L3589–3593`). -/
def IsOrdinaryBasisAt (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') (A : ValuationSubring New.Ω) (q : ℕ)
    (u : O') (M : GL (Fin 2) (FractionRing O')) : Prop :=
  ∀ g ∈ New.decompGroup Gal(New.Ω/F) A,
    conjByGL M (repMatrixK ρ g) 1 0 = 0 ∧
    (g ∈ New.inertiaGroup Gal(New.Ω/F) A → conjByGL M (repMatrixK ρ g) 1 1 = 1) ∧
    (New.IsFrob A q g → conjByGL M (repMatrixK ρ g) 1 1 = algebraMap O' (FractionRing O') u)

/-- **DK Lemma 9.1 conclusion** (Dasgupta–Kakde (2023), non-CM forms of weight `k > 1`): the
restriction of `ρ` to every open subgroup of `Gal(New.Ω/F)` is irreducible, i.e. has no stable line
in `K'²`. -/
def IsIrreducibleOnOpenSubgroups (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') : Prop :=
  ∀ U : Subgroup Gal(New.Ω/F), IsOpen (U : Set Gal(New.Ω/F)) →
    ∀ v : Fin 2 → FractionRing O', v ≠ 0 →
      ∃ g ∈ U, ∀ a : FractionRing O', repMatrixK ρ g *ᵥ v ≠ a • v

/-- **DK Lemma 9.2 conclusion** (Dasgupta–Kakde (2023), CM forms attached to a quadratic CM extension
`L/F`), in the form consumed by DK Prop. 9.3 (`L3643–3648`): there is a finite subextension
`L ⊆ New.Ω` of `F` such that for every `τ` acting on `L` as a complex conjugation `c`, every prime
`𝔭 ∣ ℓ`, every place `A` over `𝔭` and every `ℓ`-ordinary basis `M` at `A`, the line `V_{𝔭,f}`
spanned by the first column of `M` is not stable under `ρ(τ)`. Here `Uval 𝔭` is `λ_f(U_𝔭)`. -/
def IsCMWrenchCompatible (ℓ : ℕ) (ρ : Gal(New.Ω/F) →* GL (Fin 2) O')
    (Uval : HeightOneSpectrum (𝓞 F) → O') : Prop :=
  ∃ L : IntermediateField F New.Ω, FiniteDimensional F L ∧
    ∀ τ c : Gal(New.Ω/F), New.IsComplexConj c → (∀ x ∈ L, τ x = c x) →
      ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ M : GL (Fin 2) (FractionRing O'),
            IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (Uval v) M →
              conjByGL M (repMatrixK ρ τ) 1 0 ≠ 0

end RepVocabulary

/-! ### The datum -/

/-- **Ordinary Hilbert modular Galois representations** attached to the eigensystems of the Hecke
algebra `𝕋̃_𝔐` of an `EisensteinCongruenceDatum` `E` (DK §8.5 Dasgupta–Kakde (2023), `L3478–3486`;
DK §9.1–§9.2 `L3560–3749`), with a uniform coefficient ring `O'` (see the module docstring). -/
structure OrdinaryHilbertGaloisRepDatum {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] [Field H] [NumberField H]
    [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H] {D : DKSData ℓ F H}
    {Sram : Finset (HeightOneSpectrum (𝓞 F))} {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
    {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
    (E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m) [Algebra F New.Ω] where
  /-- The uniform coefficient ring `O'` (DK "`E` large enough"). -/
  O' : Type
  [instCommRing : CommRing O']
  [instIsDomain : IsDomain O']
  [instIsDVR : IsDiscreteValuationRing O']
  [instAlgebra : Algebra O O']
  /-- `O'` is finite over `O` (DK: `E` a finite extension of `ℚ_p`). -/
  finite : Module.Finite O O'
  algebraMap_injective : Function.Injective (algebraMap O O')
  /-- DK's set `M` of `ℓ`-ordinary cuspidal newforms congruent to the Eisenstein system
  (Dasgupta–Kakde (2023), `L3478–3481`), indexing the factors of `K = Frac(𝕋_𝔐) = ∏_{f ∈ M} E` (DK
  (112), `L3685–3687`). -/
  Mbar : Type
  [instFintype : Fintype Mbar]
  /-- The eigensystems `λ_f : t ↦ c(1, (f_ℓ)|t)` (DK Dasgupta–Kakde (2023), `L3478–3481`). -/
  eig : Mbar → (E.Ttilde →ₐ[O] O')
  /-- `𝕋̃_𝔐 → ∏_{f ∈ M} O'` is injective (DK Dasgupta–Kakde (2023), `L3427–3436`, `L3484–3486`). -/
  eig_injective : Function.Injective fun (t : E.Ttilde) (f : Mbar) ↦ eig f t
  /-- The Galois representations `ρ_f` (DK §9.1). -/
  ρ : Mbar → (Gal(New.Ω/F) →* GL (Fin 2) O')
  /-- `ρ_f` is continuous (DK Dasgupta–Kakde (2023), `L3695–3697`). -/
  continuous : ∀ f : Mbar, IsAdicContinuousRep (ρ f)
  /-- (1) `ρ_f` is unramified outside `𝔫ℓ` (DK Dasgupta–Kakde (2023), `L3699`): trivial on the inertia
  groups of all places of `New.Ω` above primes `𝔩 ∉ T`, `𝔩 ∤ ℓ` (see the conventions of
  `#4-odd`). -/
  unramified : ∀ (f : Mbar) (v : HeightOneSpectrum (𝓞 F)), v ∉ D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
    ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
      ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ f g = 1
  /-- (2) Frobenius trace: `Tr ρ_f(Frob_𝔩) = c(𝔩, f) = λ_f(T_𝔩)` for `𝔩 ∤ 𝔫ℓ` (DK §9.1 (2); DK (113), `L3701–3707`), for every arithmetic Frobenius at every place over
  `𝔩`. -/
  frob_trace : ∀ (f : Mbar) (v : HeightOneSpectrum (𝓞 F)), v ∉ D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
    ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
      ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
        Matrix.trace (ρ f σ : Matrix (Fin 2) (Fin 2) O') = eig f (E.T v)
  /-- (2) Frobenius determinant: `det ρ_f(Frob_𝔩) = ψ(𝔩) ε_cyc^{k-1}(𝔩) = λ_f(ψ(𝔩)) N𝔩^{k-1}` for
  `𝔩 ∤ 𝔫ℓ` (DK §9.1 (2); DK (113), `L3703–3705`; `ε_cyc^{k-1}(𝔩) = N𝔩^{k-1}`
  by `E.k_cong`, `L3448–3449`). -/
  frob_det : ∀ (f : Mbar) (v : HeightOneSpectrum (𝓞 F)), v ∉ D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
    ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
      ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
        (ρ f σ : Matrix (Fin 2) (Fin 2) O').det =
          eig f (algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Ttilde
            (diamondChar F H (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) v)) *
            (Ideal.absNorm v.asIdeal : O') ^ (E.k - 1)
  /-- `ρ_f` is odd: `det ρ_f(c) = -1` for every complex conjugation `c` (`ψ` odd and `k` odd; used
  in DK Dasgupta–Kakde (2023)). -/
  odd : ∀ (f : Mbar) (c : Gal(New.Ω/F)), New.IsComplexConj c →
    (ρ f c : Matrix (Fin 2) (Fin 2) O').det = -1
  /-- Each `ρ_f` is irreducible over `K' = FractionRing O'` (cuspidal eigenform; used in DK Lemma
  9.2 Dasgupta–Kakde (2023) and Lemma 9.9 `L4128` for both CM and non-CM `f`). -/
  irreducible : ∀ (f : Mbar) (v : Fin 2 → FractionRing O'), v ≠ 0 →
    ∃ g : Gal(New.Ω/F), ∀ a : FractionRing O', repMatrixK (ρ f) g *ᵥ v ≠ a • v
  /-- (3) `ρ_f` is `ℓ`-ordinary at every `𝔭 ∣ ℓ` with unramified quotient character
  `η_𝔭(Frob_𝔭) = c(𝔭, f_ℓ) = λ_f(U_𝔭)` (DK (110); DK (114), `L3709–3713`). -/
  ordinary : ∀ (f : Mbar) (v : HeightOneSpectrum (𝓞 F)), (ℓ : 𝓞 F) ∈ v.asIdeal →
    ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
      ∃ M : GL (Fin 2) (FractionRing O'),
        IsOrdinaryBasisAt (ρ f) A (Ideal.absNorm v.asIdeal) (eig f (E.U v)) M
  /-- Input of Ribet's wrench (DK Prop. 9.3, giving (111) `L3680–3682`):
  each `ρ_f` satisfies the conclusion of DK Lemma 9.1 (non-CM `f`, `L3621–3628`) or of DK Lemma 9.2
  (CM `f`, `L3629–3641`). -/
  wrench : ∀ f : Mbar, IsIrreducibleOnOpenSubgroups (ρ f) ∨
    IsCMWrenchCompatible ℓ (ρ f) fun v ↦ eig f (E.U v)

attribute [instance] OrdinaryHilbertGaloisRepDatum.instCommRing
  OrdinaryHilbertGaloisRepDatum.instIsDomain OrdinaryHilbertGaloisRepDatum.instIsDVR
  OrdinaryHilbertGaloisRepDatum.instAlgebra OrdinaryHilbertGaloisRepDatum.instFintype

/-! ### Producer and consumer propositions -/

/-- **Phase II (`M6`) output**: in every situation of `EisensteinCongruenceProp`, for every
embedding datum `[Algebra F New.Ω]`, there is an Eisenstein congruence datum (DK Thm 8.23) whose Hecke eigensystems carry ordinary Galois representations (DK §8.5
`L3412–3438`, §9.1–§9.2 `L3560–3749`). Existential in `E` (see the module docstring). -/
def OrdinaryHilbertGaloisRepProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (_hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    (G' : Subgroup (H ≃ₐ[F] H)) (_hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (_hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (_hχ_faithful : Function.Injective χ)
    (_hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (_hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp)
    (_hΘ_not_unit :
      ¬ IsUnit (trivialZeroFreeTheta
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ) Θ_sharp)))
    (m : ℕ) [Algebra F New.Ω],
    ∃ E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ) Θ_sharp) m,
      Nonempty (OrdinaryHilbertGaloisRepDatum E)

/-- `#5` subsumes `#4-odd`: the datum `E` of `OrdinaryHilbertGaloisRepProp` is an
`EisensteinCongruenceDatum`. -/
theorem eisensteinCongruenceProp_of_ordinaryHilbertGaloisRepProp
    (h : OrdinaryHilbertGaloisRepProp) : EisensteinCongruenceProp := by
  intro ℓ _ F H _ _ _ _ _ _ _ _ D Sram hSram O _ _ _ _ _ G' hG'c hG'i χ hχf hχo Θ hΘ hΘnu m
  let _ : Algebra F New.Ω := (IsAlgClosed.lift (M := New.Ω) (R := ℚ) (S := F)).toRingHom.toAlgebra
  obtain ⟨E, -⟩ := h ℓ F H D Sram hSram O G' hG'c hG'i χ hχf hχo Θ hΘ hΘnu m
  exact ⟨E⟩

/-- **`T-RIB` output** (DK §9: §9.2–§9.3 pseudo-representation and cocycle
`L3684–3830`, Thm 9.8 `L4005–4101` via `#3`'s `extensionClass`, Thm 9.10 `L4137–4218` via `#4-odd`'s
`U_detects`, Cor. 9.11 `L4225–4250`; Lemma 7.1 `L2333–2354` for the passage `R_Ψ → R` and the case
`R_Ψ = 0`): the Ritter–Weiss data (`#3`) and the ordinary Galois representations over an Eisenstein
congruence datum (`#5`, which subsumes `#4-odd`) give the inclusion (60) of DK Thm 5.1. -/
def RibetTrackProp : Prop :=
  RitterWeissProp → OrdinaryHilbertGaloisRepProp → FittingInclusionProp

/-- `OrdinaryHilbertGaloisRepProp` restricted to totally real base fields `F` in the class `C`. -/
def OrdinaryHilbertGaloisRepFor (C : BaseFieldClass) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (_hC : C.pred F)
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (_hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    (G' : Subgroup (H ≃ₐ[F] H)) (_hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (_hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (_hχ_faithful : Function.Injective χ)
    (_hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (_hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp)
    (_hΘ_not_unit :
      ¬ IsUnit (trivialZeroFreeTheta
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ) Θ_sharp)))
    (m : ℕ) [Algebra F New.Ω],
    ∃ E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ) Θ_sharp) m,
      Nonempty (OrdinaryHilbertGaloisRepDatum E)

theorem ordinaryHilbertGaloisRepFor_all_iff :
    OrdinaryHilbertGaloisRepFor .all ↔ OrdinaryHilbertGaloisRepProp :=
  ⟨fun h ℓ _ F H _ _ _ _ _ _ _ _ ↦ h ℓ F H trivial,
   fun h ℓ _ F H _ _ _ _ _ _ _ _ _ ↦ h ℓ F H⟩

/-- `RibetTrackProp` restricted to an extension-closed base-field class `C`. -/
def RibetTrackFor (C : BaseFieldClass) : Prop :=
  RitterWeissProp → OrdinaryHilbertGaloisRepFor C → FittingInclusionFor C

theorem ribetTrackFor_all_iff : RibetTrackFor .all ↔ RibetTrackProp :=
  imp_congr_right fun _ ↦ imp_congr ordinaryHilbertGaloisRepFor_all_iff fittingInclusionFor_all_iff

end Lib.BrumerStark
