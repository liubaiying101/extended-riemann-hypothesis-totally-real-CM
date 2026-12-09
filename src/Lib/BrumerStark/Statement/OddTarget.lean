module

public import Lib.BrumerStark.Selmer.Defs

/-!
# Odd-Prime Brumer–Stark Target and Component Propositions

Defines the odd-prime Brumer–Stark target and component propositions following Dasgupta–Kakde,
*On the Brumer–Stark conjecture*, *Ann. of Math.* (2) **197** (2023), 289–388 (`arXiv:2010.00657v3`).

This file contains only definitions and `Prop` statements (no proofs). It does not import
`Lib.Unformalized`; the equivalence `OddTarget = type of Lib.Unformalized.stickelberger_mem_fittingIdeal`
lives in `Lib.BrumerStark.Statement.OddTargetAgreement`, allowing modules to import this file
without pulling the axiom into their import closure.

## Contents

* `Lib.BrumerStark.OddTarget`: proposition of `Lib.Unformalized.stickelberger_mem_fittingIdeal`
  (DK Thm 1.3, eq. (6), tensored with `ℤ_ℓ`; `ℓ` odd, `S` above `ℓ`, `T = {q}`).
* Odd-prime component propositions, quantified over `DKSData` (finite `T`, Condition (1)), which is
  closed under DK §4.2 and Lemma 5.3:
  - `SelmerToRayDualProp`: DK Lemma 3.1 surjection `Sel_Σ^T(H)_ℓ⁻ ↠ Cl^T(H)_ℓ^{∨,-}` and the
    induced Fitting bound.
  - `EulerFactorDepletionProp`: `Θ_{S,T}^# = Θ_{Σ,T}^# ∏_{v ∈ S \ Σ} (1 - σ_v)`.
  - `StickelbergerIntegralityProp`: existence of `Θ_{Σ,T}^# ∈ ℤ[G]` (DK eq. (2)).
  - `FittingInclusionProp`: the inclusion (60) of DK Thm 5.1 for every `DKSData`, every finite
    `ℤ_ℓ`-DVR `O`, and every faithful odd `χ` of the prime-to-`ℓ` part `G'`.
  - `OddKeystoneProp`: the Fitting-ideal equality of DK Thm 3.3 at `p = ℓ` for every `DKSData`.
  - `InclusionImpliesEqualityProp`: `FittingInclusionProp → OddKeystoneProp`
    (DK Thm 5.1 + §4 reductions ⟹ Thm 3.3).
  - `CondOneOfDeligneRibetProp`, `LValueBridgeProp`: bridges from `hq_DR`, `hΘ` to `DKSData` /
    `IsStickelbergerSharpT`.

## Conventions

* `Σ = S_∞ ∪ Σ_fin`, where under `DKSData.hram` the finite part `Σ_fin = {v ∈ S_ram : v ∣ ℓ}` of
  DK eq. (32)/(57) is `S_ram(H/F)`; it is passed as a `Finset` `Sram` together with
  `IsRamifiedPrimeSet F H Sram`. Since `T ∩ S_ram = ∅` under `DKSData`, DK's
  `Σ' = {v ∈ S_ram : v ∤ ℓ} ∪ T` (eq. (32)/(59)) is `T`.
* Fitting ideals are expressed through `MemFittingIdealZero`, and `(Θ^#)` through
  `Ideal.span {algebraMap _ _ Θ_sharp}`.
* `Θ_sharp ∈ ℤ[G]` with `IsStickelbergerSharpT F H Σ T Θ_sharp` is DK's `Θ_{Σ,T}^#`
  (`χ(Θ_{Σ,T}) = L_{Σ,T}(χ⁻¹, 0)`, DK §1; `#` is `σ ↦ σ⁻¹`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark

/-! ### The odd target (`Lib.Unformalized.stickelberger_mem_fittingIdeal`) -/

/-- **`OddTarget`**: the exact proposition of the narrowed axiom
`Lib.Unformalized.stickelberger_mem_fittingIdeal` (`src/Lib/Unformalized.lean L97–115`), with
identical quantifier order, binder types and conclusion: the `ℓ`-part (`ℓ` odd) of the strong
Brumer–Stark conjecture (DK Thm 1.3, eq. (6), `dk.txt L257–262`) tensored with `ℤ_ℓ`, for
`S` above `ℓ` containing `S_ram` and `T = {q}` with `q ∤ ℓ` of residue characteristic
`> [F : ℚ] + 1` (DK §1, `dk.txt L149–150`). The agreement
`example : OddTarget := @Lib.Unformalized.stickelberger_mem_fittingIdeal` is checked in
`Lib.BrumerStark.Statement.OddTargetAgreement`. -/
def OddTarget : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ_odd : ℓ ≠ 2)
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (_hS_ℓ : ∀ v ∈ S, (ℓ : 𝓞 F) ∈ v.asIdeal)
    (_hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (q : HeightOneSpectrum (𝓞 F)) (_hqS : q ∉ S) (_hq_ℓ : (ℓ : 𝓞 F) ∉ q.asIdeal)
    (_hq_DR : ∃ r : ℕ, r.Prime ∧ (r : 𝓞 F) ∈ q.asIdeal ∧ Module.finrank ℚ F + 1 < r)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (_hΘ : ∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
      IsSmoothedLValueAtZero F H S q χ (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ))),
    let G := H ≃ₐ[F] H
    letI : CommGroup G := inferInstance
    let c := cmConjAut F H
    let R := minusGroupRing ℤ_[ℓ] G c
    let V := rayDualModule F H q
    MemFittingIdealZero R (R ⊗[MonoidAlgebra ℤ G] V) (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp)

/-! ### Shared notation for the odd component propositions -/

section Notation

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- `Sram` is the set `S_ram(H/F)` of finite primes of `F` ramified in `H` (DK §1,
`dk.txt L142–143`). Under `DKSData.hram` this is DK's `Σ_fin = {v ∈ S_ram : v ∣ ℓ}` of eq. (32)
(`dk.txt L996`) and eq. (57) (`dk.txt L1657`). -/
def IsRamifiedPrimeSet (Sram : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), v ∈ Sram ↔ ¬ Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal

/-- The `ℓ`-adic minus group ring `ℤ_ℓ[G]⁻ = ℤ_ℓ[G] / (1 + c)` of `G = Gal(H/F)` (DK §3.2,
`dk.txt L1003–1004`); the coefficient ring of `Lib.Unformalized.stickelberger_mem_fittingIdeal`. -/
abbrev ellMinusGroupRing (ℓ : ℕ) [Fact ℓ.Prime] [NumberField.IsTotallyReal F]
    [NumberField.IsCMField H] [IsAbelianGalois F H] : Type :=
  minusGroupRing ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H)

end Notation

/-- The `χ`-component `O[G]_χ = O[G] ⊗_{O[G']} O_χ = O[G] / (g - χ(g) : g ∈ G')` of `O[G]` for a
subgroup `G' ≤ G` and a character `χ : G' →* Oˣ`. When `G'` is the prime-to-`ℓ` part of `G`,
`G = G_ℓ × G'` and this is DK's connected component `R = O[G_p]_χ` of `O[G]` (DK §4,
`dk.txt L1430–1431`; §5, `dk.txt L1649–1651`). -/
abbrev chiComponent (O G : Type) [CommRing O] [CommGroup G] (G' : Subgroup G) (χ : G' →* Oˣ) :
    Type :=
  MonoidAlgebra O G ⧸ Ideal.span (Set.range fun g : G' ↦
    MonoidAlgebra.single (g : G) (1 : O) - MonoidAlgebra.single (1 : G) (χ g : O))

/-! ### DK Lemma 3.1: Selmer to ray-class dual -/

/-- **DK Lemma 3.1 + Fitting functoriality** (`T-SEL` output; `dk.txt L894–900`, proof
`L902–928`, eq. (30) `L913–917`; used as in the proof of DK Cor. 3.8, `dk.txt L1111–1112`, and as
the key point of DK §2, `dk.txt L546`).

For every `DKSData` and `Sram = S_ram(H/F)` (so `Σ = S_∞ ∪ Sram`, `Σ' = T`), there is an
`ℤ_ℓ[G]⁻`-linear surjection `Sel_Σ^T(H)_ℓ⁻ ↠ Cl^T(H)_ℓ^{∨,-}` (the minus part of the canonical
short exact sequence `0 → Y_{H,Σ}⁻ → Sel_Σ^T(H)⁻ → Cl^T(H)^{∨,-} → 0`, tensored with `ℤ_ℓ`), and
consequently `Fitt_{ℤ_ℓ[G]⁻}(Sel_Σ^T(H)_ℓ⁻) ⊆ Fitt_{ℤ_ℓ[G]⁻}(Cl^T(H)_ℓ^{∨,-})`. -/
def SelmerToRayDualProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (_hSram : IsRamifiedPrimeSet F H Sram),
    let R := ellMinusGroupRing F H ℓ
    (∃ f : R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T →ₗ[R]
        R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H D.T,
      Function.Surjective f) ∧
    ∀ x : R,
      MemFittingIdealZero R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) x →
      MemFittingIdealZero R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H D.T) x

/-! ### Euler factors, integrality, and smoothing bridges -/

/-- **Euler-factor depletion** (`T-CORE` output; DK §1 `dk.txt L124–126`, `L134`; DK eq. (51)
`dk.txt L1545`; DK Remark 3.6 `dk.txt L1065–1068`; DK proof of Cor. 3.8 `dk.txt L1117–1119`;
sign convention as in the G0-A report §1.5: arithmetic Frobenius `σ_v`, not `σ_v⁻¹`).

If `Σ ⊆ S` and every `v ∈ S \ Σ` is unramified in `H`, and `Θ_S, Θ_Σ ∈ ℤ[G]` interpolate
`L_{S,T}(χ, 0)` and `L_{Σ,T}(χ, 0)` respectively, then there are Frobenius elements `σ_v ∈ G`
(`χ(σ_v) = χ(v)` is the local value of the Hecke character attached to `χ` at `v`, for every `χ`)
with `Θ_{S,T}^# = Θ_{Σ,T}^# · ∏_{v ∈ S \ Σ} (1 - σ_v)`. Used with `Σ = Sram ⊆ S ⊆ S_ℓ` and
`T = {q}` to pass from DK Thm 3.3 to `OddTarget`. -/
def EulerFactorDepletionProp : Prop :=
  open Classical in
  ∀ (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S Sig T : Finset (HeightOneSpectrum (𝓞 F))) (_hSig : Sig ⊆ S)
    (_hunr : ∀ v ∈ S \ Sig, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (Θ_S Θ_Sig : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (_hΘ_S : IsStickelbergerSharpT F H S T Θ_S)
    (_hΘ_Sig : IsStickelbergerSharpT F H Sig T Θ_Sig),
    ∃ frob : HeightOneSpectrum (𝓞 F) → (H ≃ₐ[F] H),
      (∀ v ∈ S \ Sig, ∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
        (χ (frob v) : ℂ) = (galCharToHecke F H χ).localValue v) ∧
      Θ_S = Θ_Sig * ∏ v ∈ S \ Sig,
        (1 - MonoidAlgebra.single (frob v) (1 : ℤ))

/-- **Integrality of `Θ_{Σ,T}^#`** (`T-CORE`/`T-GRF` output; Deligne–Ribet / Cassou-Noguès,
DK eq. (2) `dk.txt L151–153`, as used implicitly in DK Thm 3.3, `dk.txt L1010–1012`): for every
`DKSData` (`T` satisfies Condition (1)) and `Σ = S_∞ ∪ S_ram ⊇ S_∞ ∪ S_ram`, there is
`Θ_{Σ,T}^# ∈ ℤ[G]` with `∑_σ Θ_{Σ,T}^#(σ) χ(σ) = L_{Σ,T}(χ, 0)` for all `χ`. -/
def StickelbergerIntegralityProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (_hSram : IsRamifiedPrimeSet F H Sram),
    ∃ Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H), IsStickelbergerSharpT F H Sram D.T Θ_sharp

/-- **Condition (1) for a Deligne–Ribet prime** (`T-CORE` bridge; DK §1, `dk.txt L145–150`:
"one prime of residue characteristic larger than `[F : ℚ] + 1`"): if `q` is unramified in `H` and
lies over a rational prime `r > [F : ℚ] + 1`, then `T = {q}` satisfies Condition (1). -/
def CondOneOfDeligneRibetProp : Prop :=
  ∀ (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) (_hq_unr : Algebra.IsUnramifiedIn (𝓞 H) q.asIdeal)
    (_hq_DR : IsDeligneRibetPrime F q),
    NoRootsOfUnityCongOne F H {q}

/-- **Uniqueness of smoothed `L`-values** (`T-CORE` bridge `LValueUnique`; DK §1,
`dk.txt L121–134`): if `S ⊇ S_ram` and `q ∉ S`, the trust-boundary interpolation
`IsStickelbergerSharp F H S q Θ_sharp` (via `IsSmoothedLValueAtZero`) implies the finite-`T`
interpolation `IsStickelbergerSharpT F H S {q} Θ_sharp` used by the odd tracks. -/
def LValueBridgeProp : Prop :=
  ∀ (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (_hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (q : HeightOneSpectrum (𝓞 F)) (_hqS : q ∉ S)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)),
    IsStickelbergerSharp F H S q Θ_sharp → IsStickelbergerSharpT F H S {q} Θ_sharp

/-! ### Fitting-ideal inclusion (DK Thm 5.1, eq. (60)) -/

/-- **The inclusion (60)** (`T-RIB` output; DK Thm 5.1 hypothesis, `dk.txt L1664–1673`, eq. (60)
`L1669–1671`, in the setting of eqs. (57)–(59) `L1657–1659` and §4.2 `L1625–1633`; proved in DK
§§7–9, culminating in Cor. 9.11 `dk.txt L4225–4250`, using Lemma 7.1 `L2333–2354` and Cor. 6.2
`L2192–2197` for the quadratic presentation).

For every `DKSData` (`Σ = S_∞ ∪ Sram`, `Σ' = T`), every finite extension `O` of `ℤ_ℓ` that is a
DVR, every subgroup `G' ≤ G` that is the prime-to-`ℓ` part of `G` (order prime to `ℓ`, index a
power of `ℓ`), and every faithful odd character `χ : G' →* Oˣ` (`χ(c) = -1`), the module
`Sel_Σ^T(H)_R` over `R = O[G_ℓ]_χ` (`chiComponent O G G' χ`) is quadratically presented and
`Fitt_R(Sel_Σ^T(H)_R) ⊆ (Θ_{Σ,T}^#)`. -/
def FittingInclusionProp : Prop :=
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
    (_hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp),
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    QuadraticallyPresented R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) ∧
    ∀ x : R,
      MemFittingIdealZero R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) x →
      x ∈ Ideal.span {algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_sharp}

/-! ### Inclusion implies equality (DK Thm 5.1 ⟹ Thm 3.3) -/

/-- **DK Theorem 3.3 at `p = ℓ`, Fitting-ideal part** (`dk.txt L1003–1008`, with eq. (32)
`L996–998`): for every `DKSData` and `Θ_{Σ,T}^# ∈ ℤ[G]`,
`Fitt_{ℤ_ℓ[G]⁻}(Sel_Σ^T(H)_ℓ⁻) = (Θ_{Σ,T}^#)`. (The quadratic-presentation clause of Thm 3.3 is
not consumed by `Assembly/OddPrimeMain` and is omitted.) -/
def OddKeystoneProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (_hSram : IsRamifiedPrimeSet F H Sram)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (_hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp),
    let R := ellMinusGroupRing F H ℓ
    ∀ x : R,
      MemFittingIdealZero R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) x ↔
      x ∈ Ideal.span {algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_sharp}

/-- **Inclusion implies equality** (`T-CNF` output; DK Thm 5.1 `dk.txt L1664–1673` via Lemma 5.3
`L1721–1759` and §5.1–§5.2 `L1761–2074`, then the §4 reductions — Lemma 4.1 `L1444–1482`,
Lemmas 4.2–4.3 `L1488–1609`, eq. (49) `L1432–1434`, (55)–(56) `L1612–1635` — reassembling the
`χ`-components into DK Thm 3.3 `L1003–1008`): if the inclusion (60) holds in every situation
(`FittingInclusionProp`), then `OddKeystoneProp` holds. -/
def InclusionImpliesEqualityProp : Prop :=
  FittingInclusionProp → OddKeystoneProp

end Lib.BrumerStark
