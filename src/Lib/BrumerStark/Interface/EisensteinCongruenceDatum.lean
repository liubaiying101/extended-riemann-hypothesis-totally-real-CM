module

public import Lib.BrumerStark.Statement.OddTarget

/-!
# Odd-`ℓ` Eisenstein Congruence Datum (`EisensteinCongruenceDatum`)

Defines the odd-`ℓ` Eisenstein-congruence datum `EisensteinCongruenceDatum` of Dasgupta–Kakde,
*Ann. of Math.* (2) **197** (2023), 289–388 (`arXiv:2010.00657v3`), Theorem 8.23.

This file contains only definitions, a structure, and a `Prop` (no proofs), and does not import
the Brumer–Stark target statements.

## The datum (DK Theorem 8.23)

Given `DKSData` (`Σ = S_∞ ∪ Sram`, `Σ' = T`), a finite `ℤ_ℓ`-algebra `O`, a subgroup `G' ≤ G` and a
character `χ : G' →* Oˣ`, and `θ ∈ R := O[G]_χ` (`chiComponent O G G' χ`; in
`EisensteinCongruenceProp`, `θ` is the image of `Θ_{Σ,T}^#`). DK §7.1 (Lemma 7.1) replaces `R`
by its *trivial-zero-free quotient* `R_Ψ`, on which `Θ^#` is a non-zerodivisor. Since `R` is reduced
and `ψ(Θ^#) = L_{Σ,T}(ψ, 0)` vanishes exactly at the trivial zeros, `R_Ψ = R / Ann_R(θ)`; this is
`trivialZeroFreeQuotient R θ` below, defined purely algebraically without enlarging `O`.

The datum records, over `R_Ψ`:
* the Hecke algebra `𝕋̃_𝔐 = 𝕋̃ ⊗_𝕋 𝕋_𝔐` (`Ttilde`) and its complete local subalgebra `𝕋_𝔐` (`Tsub`)
  of DK §8.5 (Lemma 8.22), reduced, finite, and torsion-free over `O`;
* the Hecke operators `T_𝔩` (`𝔩 ∤ 𝔫ℓ`) and `U_𝔭` (`𝔭 ∣ ℓ`), with diamond operators acting through
  `ψ(𝔪) ∈ R_Ψ`;
* the weight `k` with `k ≡ 1 (mod (ℓ - 1)ℓ^m)` (DK Thms 8.17–8.18, Cors 8.19, 8.21) for a
  prescribed `m`;
* the element `x` (DK Lemma 8.16 in case 1a; `x = 1` in cases 1b and 2) and the surjection
  `φ : 𝕋̃_𝔐 ↠ W` of DK Thm 8.23 with its three properties.

## Conventions

* `𝔫 = cond(H/F) ∏_{𝔩 ∈ T} 𝔩`. Under `DKSData.hram` the conductor is supported on `Sram` (primes
  above `ℓ`) and `T` contains no prime above `ℓ`, so "`𝔩 ∤ 𝔫ℓ`" is "`𝔩 ∉ T` and `𝔩 ∤ ℓ`", DK's
  `P = gcd(ℓ^∞, 𝔫)` is the product of the primes in `Sram`, and DK's `P'` is the product of the
  primes above `ℓ` not in `Sram` (the finset `Pprime`).
* `ψ(𝔩) = [Frob_𝔩] ∈ R_Ψ` (`diamondChar`), the arithmetic Frobenius of `𝔩` in `Gal(H/F)` given by
  the global Artin map (Serre's conventions), as in `Lib.BrumerStark.galCharToHecke`.
* `ε_cyc^{k-1}(𝔩) = ⟨N𝔩⟩^{k-1} = N𝔩^{k-1}` in `ℤ_ℓ`, since `(ℓ - 1) ∣ k - 1`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark

/-! ### The trivial-zero-free quotient and the diamond character -/

/-- The annihilator `Ann_R(θ) = {r ∈ R | θ r = 0}` of an element `θ` of a commutative ring. -/
def annihilatorIdeal {R : Type} [CommRing R] (θ : R) : Ideal R :=
  LinearMap.ker (LinearMap.mulLeft R θ)

/-- The *trivial-zero-free quotient* `R_Ψ = R / Ann_R(θ)` (DK §7.1). For
`R = O[G_ℓ]_χ` (reduced) and `θ = Θ_{Σ,T}^#`, this is DK's character group ring `R_Ψ` attached to
the characters `ψ` without trivial zero (Dasgupta–Kakde (2023)), and the image of `θ` is a
non-zerodivisor (Dasgupta–Kakde (2023)). -/
abbrev trivialZeroFreeQuotient (R : Type) [CommRing R] (θ : R) : Type :=
  R ⧸ annihilatorIdeal θ

/-- The image `Θ^# ∈ R_Ψ` of `θ` in the trivial-zero-free quotient. -/
abbrev trivialZeroFreeTheta {R : Type} [CommRing R] (θ : R) : trivialZeroFreeQuotient R θ :=
  Ideal.Quotient.mk (annihilatorIdeal θ) θ

/-- The arithmetic Frobenius `Frob_v ∈ Gal(H/F)` of a prime `v` of `F` (meaningful for `v`
unramified in `H`), given by the global Artin map at the prime idèle class of `v`, as in
`Lib.BrumerStark.isSmoothedLValueAtZero_smoothedHeckeLZero`. -/
def galFrob (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    [IsAbelianGalois F H] (v : HeightOneSpectrum (𝓞 F)) : H ≃ₐ[F] H :=
  ideleClassArtinMap F H (primeIdeleClass F v)

/-- The diamond character `ψ(v) = [Frob_v] ∈ A` for a `ℤ[Gal(H/F)]`-algebra `A`: the eigenvalue of
the diamond operator `S(v)` on group-ring valued forms (DK Dasgupta–Kakde (2023), `L2595`,
`L3406–3407`). -/
def diamondChar (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    [IsAbelianGalois F H] (A : Type) [CommRing A] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) A]
    (v : HeightOneSpectrum (𝓞 F)) : A :=
  algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) A (MonoidAlgebra.single (galFrob F H v) (1 : ℤ))

/-- `R_Ψ` for `R = O[G]_χ` (`chiComponent O G G' χ`) and `θ ∈ R`. -/
abbrev trivialZeroFreeChiComponent (O G : Type) [CommRing O] [CommGroup G] (G' : Subgroup G)
    (χ : G' →* Oˣ) (θ : chiComponent O G G' χ) : Type :=
  trivialZeroFreeQuotient (chiComponent O G G' χ) θ

/-! ### The datum of DK Theorem 8.23 -/

/-- **The Eisenstein congruence datum** of DK Theorem 8.23 (Dasgupta–Kakde (2023), proof
`L3512–3557`), over `R_Ψ = trivialZeroFreeChiComponent O G G' χ θ` (DK §7.1),
for a prescribed congruence exponent `m` on the weight. -/
structure EisensteinCongruenceDatum (ℓ : ℕ) [Fact ℓ.Prime] (F H : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (D : DKSData ℓ F H)
    (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    (G' : Subgroup (H ≃ₐ[F] H)) (χ : G' →* Oˣ) (θ : chiComponent O (H ≃ₐ[F] H) G' χ) (m : ℕ) where
  /-- The weight `k` of the group-ring valued cusp form `F_k(ψ)` (DK Thm 8.17 Dasgupta–Kakde (2023),
  Thm 8.18 `L3282–3289`, Cors 8.19 `L3320–3335`, 8.21 `L3395–3401`). -/
  k : ℕ
  /-- `k > 1` (DK Dasgupta–Kakde (2023), `L3282`, `L3621`; Lemma 8.16 uses `k > 1`, `L3241`). -/
  one_lt_k : 1 < k
  /-- `k ≡ 1 (mod (ℓ - 1)ℓ^m)` (DK "`k ≡ 1 (mod (p − 1)p^N)`, `N` sufficiently large", `L3320–3322`; used as `ε_cyc^{k-1} ≡ 1 (mod ℓ^m)` in `L3805–3807`). -/
  k_cong : (ℓ - 1) * ℓ ^ m ∣ k - 1
  /-- The element `x ∈ R_Ψ` of DK Thm 8.23: `x = Θ_{S_∞}(1 - k)/Θ_{S_∞}(0)` in case 1a (Lemma 8.16), `x = 1` in cases 1b and 2 (`L3489–3490`). -/
  x : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  /-- `x` is a non-zerodivisor (DK Thm 8.23 Dasgupta–Kakde (2023); Lemma 8.16 `L3214`, `L3220–3222`). -/
  x_mem_nonZeroDivisors : x ∈ nonZeroDivisors (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)
  /-- The carrier of the `𝔐`-adically completed Hecke algebra `𝕋̃_𝔐 = 𝕋̃ ⊗_𝕋 𝕋_𝔐` (semi-local,
  not necessarily local in Case 1a; DK §8.5, `L3475–3476`). -/
  Ttilde : Type
  [instCommRing : CommRing Ttilde]
  [instAlgebraO : Algebra O Ttilde]
  [instAlgebra : Algebra (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) Ttilde]
  [instIsScalarTower : IsScalarTower O (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) Ttilde]
  /-- `𝕋̃` is reduced (DK Dasgupta–Kakde (2023): "the rings `T` and `T̃` are reduced"). -/
  isReduced : IsReduced Ttilde
  /-- `𝕋̃_𝔐` is finite over `O` (DK Dasgupta–Kakde (2023), `L3484–3486`: `𝕋̃_𝔐 ↪ ∏_{f ∈ M} O`). -/
  finite : Module.Finite O Ttilde
  /-- `𝕋̃_𝔐` is `O`-torsion-free (it embeds into `∏_{f ∈ M} O`,
  `L3484–3486`). -/
  torsionFree : Module.IsTorsionFree O Ttilde
  /-- The subalgebra `𝕋_𝔐 ⊆ 𝕋̃_𝔐` generated by the `T_𝔩`, the `U_𝔭` for `𝔭 ∣ P` and the diamond
  operators, i.e. excluding `U_𝔭` for `𝔭 ∣ P'` (DK Dasgupta–Kakde (2023), `L3475–3476`). -/
  Tsub : Subalgebra (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) Ttilde
  /-- `𝕋_𝔐` is local: the `𝔐`-adic completion of `𝕋` at the maximal Eisenstein ideal `𝔐 = ker φ̄`
  of Lemma 8.22 (Dasgupta–Kakde (2023)). -/
  [isLocalRing_Tsub : IsLocalRing Tsub]
  /-- `𝕋_𝔐` is `𝔐`-adically complete (DK Dasgupta–Kakde (2023); consumed by Hensel's lemma in §9.2,
  `L3722–3724`). -/
  isAdicComplete_Tsub : IsAdicComplete (IsLocalRing.maximalIdeal Tsub) Tsub
  /-- The Hecke operators `T_𝔩` for `𝔩 ∤ 𝔫ℓ` (DK Dasgupta–Kakde (2023), eq. (97) `L2594–2602`); the
  value at other primes is irrelevant. -/
  T : HeightOneSpectrum (𝓞 F) → Ttilde
  /-- The Hecke operators `U_𝔭` for `𝔭 ∣ ℓ` (DK Dasgupta–Kakde (2023)); the value at other primes is
  irrelevant. -/
  U : HeightOneSpectrum (𝓞 F) → Ttilde
  /-- `T_𝔩 ∈ 𝕋_𝔐` for `𝔩 ∤ 𝔫ℓ` (DK Dasgupta–Kakde (2023)). -/
  T_mem : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.T → (ℓ : 𝓞 F) ∉ v.asIdeal → T v ∈ Tsub
  /-- `U_𝔭 ∈ 𝕋_𝔐` for `𝔭 ∣ P`, i.e. `𝔭 ∈ Sram` (DK Dasgupta–Kakde (2023)). -/
  U_mem : ∀ v ∈ Sram, U v ∈ Tsub
  /-- The finite set of primes dividing `P'`: the primes above `ℓ` not in `Sram` (DK
  Dasgupta–Kakde (2023), `L3320–3321`, `L3395–3396`). -/
  Pprime : Finset (HeightOneSpectrum (𝓞 F))
  mem_Pprime : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ Pprime ↔ (ℓ : 𝓞 F) ∈ v.asIdeal ∧ v ∉ Sram
  /-- The carrier of the `R_Ψ / xΘ^#`-algebra `W` of DK Thm 8.23 (Dasgupta–Kakde (2023); constructed
  in `L3519–3523` as the image of `T̃ → End_{R/xΘ^#}(𝓕)`). -/
  W : Type
  [instCommRingW : CommRing W]
  [instAlgebraW : Algebra (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) W]
  /-- The surjective `R_Ψ`-algebra homomorphism `φ : 𝕋̃_𝔐 ↠ W` (DK Thm 8.23;
  `L3523–3534`). -/
  φ : Ttilde →ₐ[trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ] W
  φ_surjective : Function.Surjective φ
  /-- `W` is an `R_Ψ / xΘ^#`-algebra and the structure map `R_Ψ / xΘ^# → W` is injective (DK
  Thm 8.23 first bullet; proof `L3537–3544`). -/
  ker_algebraMap : RingHom.ker (algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) W) =
    Ideal.span {x * trivialZeroFreeTheta θ}
  /-- `φ(𝕋_𝔐) ⊆ R_Ψ / xΘ^#` (DK Thm 8.23 second bullet). -/
  φ_Tsub : ∀ t ∈ Tsub,
    φ t ∈ Set.range (algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) W)
  /-- `φ(U_𝔭) = 1` for `𝔭 ∣ P` (DK Thm 8.23; from (109) `L3451–3457`). -/
  φ_U : ∀ v ∈ Sram, φ (U v) = 1
  /-- `φ(T_𝔩) = ε_cyc^{k-1}(𝔩) + ψ(𝔩) = N𝔩^{k-1} + ψ(𝔩)` for `𝔩 ∤ 𝔫ℓ` (DK Thm 8.23; from (108) `L3443–3449`, `L3525–3528`). The diamond operators `S(𝔪)` act by
  `ψ(𝔪) ∈ R_Ψ` (`L3406–3407`, `L3500`, `L3530–3532`), so they are scalars and are not recorded. -/
  φ_T : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
    φ (T v) = algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) W
      ((Ideal.absNorm v.asIdeal : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ^ (k - 1) +
        diamondChar F H (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) v)
  /-- **The `U`-detection property** (DK Thm 8.23 third bullet; proof
  `L3545–3550`): with `U = ∏_{𝔭 ∣ P'} (U_𝔭 - ψ(𝔭)) ∈ 𝕋̃_𝔐`, if `y ∈ R_Ψ` and `φ(U) y = 0` in `W`,
  then `y ∈ (Θ^#)`. Consumed in DK Thm 9.10 (Dasgupta–Kakde (2023)). -/
  U_detects : ∀ y : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ,
    φ (∏ v ∈ Pprime, (U v - algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) Ttilde
        (diamondChar F H (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) v))) *
      algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) W y = 0 →
    y ∈ Ideal.span {trivialZeroFreeTheta θ}

attribute [instance] EisensteinCongruenceDatum.instCommRing EisensteinCongruenceDatum.instAlgebraO
  EisensteinCongruenceDatum.instAlgebra EisensteinCongruenceDatum.instIsScalarTower
  EisensteinCongruenceDatum.isLocalRing_Tsub EisensteinCongruenceDatum.instCommRingW
  EisensteinCongruenceDatum.instAlgebraW

/-- **`T-GRF` output (Phase I milestone)**: DK Thm 8.23 (Dasgupta–Kakde (2023)) in every situation of
`FittingInclusionProp` where the image of `Θ_{Σ,T}^#` in `R_Ψ` is a non-unit (which simultaneously
rules out `R_Ψ = 0` — where `0` is a unit and (60) follows from DK Lemma 3.2 / Lemma 7.1 — and `Θ^# ∈ R_Ψˣ`, where `(Θ^#) = R_Ψ` makes (60) immediate and the Eisenstein
ideal `𝔐` may be empty), and for every congruence exponent `m` ("`N` sufficiently large", `L3320–3322`). -/
def EisensteinCongruenceProp : Prop :=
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
    (m : ℕ),
    Nonempty (EisensteinCongruenceDatum ℓ F H D Sram O G' χ
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ) Θ_sharp) m)

/-- `EisensteinCongruenceProp` restricted to totally real base fields `F` in the class `C`. -/
def EisensteinCongruenceFor (C : BaseFieldClass) : Prop :=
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
    (m : ℕ),
    Nonempty (EisensteinCongruenceDatum ℓ F H D Sram O G' χ
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ) Θ_sharp) m)

theorem eisensteinCongruenceFor_all_iff :
    EisensteinCongruenceFor .all ↔ EisensteinCongruenceProp :=
  ⟨fun h ℓ _ F H _ _ _ _ _ _ _ _ ↦ h ℓ F H trivial,
   fun h ℓ _ F H _ _ _ _ _ _ _ _ _ ↦ h ℓ F H⟩

end Lib.BrumerStark
