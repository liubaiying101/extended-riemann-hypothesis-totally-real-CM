module

public import Lib.BrumerStark.Interface.DyadicCongruenceDatum

/-!
# Dyadic Residually Indistinguishable Ribet Interface

Defines the algebraic statement `IndistinguishableRibetProp` of the dyadic residually
indistinguishable Ribet lemma (following Dasgupta–Kakde–Silliman–Wang), its output datum
`IndistinguishableRibetDatum`, and the Fitting-ideal implication `DyadicRibetTrackProp`.

This file contains only definitions, a structure, and `Prop` statements (no proofs), and uses only standard Lean axioms.

## Contents

* `IndistinguishableRibetProp`: Ribet's lemma for a reduced Noetherian local ring `𝕋` with
  `K = Frac(𝕋)` a finite product of fields of characteristic `0`, a proper ideal `I`, a
  representation `ρ : 𝒢 → GL₂(K)`, and two characters `χ ≡ ψ (mod 𝔪)` (residually
  indistinguishable), with no Type-IV rows (`𝒫 = ∅`).
* `IndistinguishableRibetDatum`: its conclusion, a finitely generated `𝕋`-module `N` with
  `Fitt_𝕋(N) ⊆ I` and a cocycle `κ` with prescribed local behaviour.
* `DyadicRibetTrackProp`: derives `DyadicFittingHiProp` from `RitterWeissProp₂`,
  `IndistinguishableRibetProp`, and `DyadicGaloisRepProp`.

## Algebraic formulation

* The cocycle is given by `κ(g) = ψ(g)⁻¹ • λ(ρ(g) - ψ(g))` for a `𝕋`-linear map `λ : Δ_ψ → N`,
  where `Δ_ψ = span_𝕋 {ρ(g) - ψ(g) : g ∈ 𝒢} ⊆ M₂(K)`. Vanishing on `ker ρ ∩ ker ψ` and continuity
  of `κ` modulo `I` (used by `RitterWeissDatum₂.cocycleHom`) follow from this formula.
* `span_𝕋 ρ(𝒢)` is assumed to be a finitely generated `𝕋`-module (supplied by the lattice of
  `DyadicGaloisRepDatum`).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark

/-! ### The module `Δ_ψ` and the cocycle attached to a linear map out of it -/

section Ribet

variable {𝕋 : Type} [CommRing 𝕋] {𝒢 : Type} [Group 𝒢]

/-- The matrix `ρ(g) - ψ(g) · 1 ∈ M₂(K)`, `K = Frac(𝕋)` (BS2 `L545`). -/
def ribetDeltaGen (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (ψ : 𝒢 →* 𝕋ˣ) (g : 𝒢) :
    Matrix (Fin 2) (Fin 2) (FractionRing 𝕋) :=
  (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) -
    ((ψ g : 𝕋ˣ) : 𝕋) • (1 : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))

/-- The `𝕋`-module `Δ_ψ = {ρ(t) - ψ(t) : t ∈ 𝕋[𝒢]} = span_𝕋 {ρ(g) - ψ(g) : g ∈ 𝒢} ⊆ M₂(K)`
(BS2 `L545`). -/
def ribetDelta (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (ψ : 𝒢 →* 𝕋ˣ) :
    Submodule 𝕋 (Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) :=
  Submodule.span 𝕋 (Set.range (ribetDeltaGen ρ ψ))

/-- The map `κ(g) = ψ(g)⁻¹ • λ(ρ(g) - ψ(g))` attached to a `𝕋`-linear map `λ : Δ_ψ → N`
(BS2 `L545`; finding F-5(a) of the `G1` audit). -/
def ribetCocycle {N : Type} [AddCommGroup N] [Module 𝕋 N]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (ψ : 𝒢 →* 𝕋ˣ) (lam : ribetDelta ρ ψ →ₗ[𝕋] N)
    (g : 𝒢) : N :=
  (((ψ g)⁻¹ : 𝕋ˣ) : 𝕋) • lam ⟨ribetDeltaGen ρ ψ g, Submodule.subset_span ⟨g, rfl⟩⟩

/-- **The conclusion of BS2 Theorem 7.1** (`L524–528`), for a fixed `v₀` in the index set of the
local subgroups `𝒢_v`: a finitely generated `𝕋`-module `N`, a `𝕋`-linear map `λ : Δ_ψ → N` with
cocycle `κ(g) = ψ(g)⁻¹ • λ(ρ(g) - ψ(g))`, and elements `y_v ∈ N`, such that `κ` is a `1`-cocycle
with values in `N(χψ⁻¹)`, vanishes on `𝒢_{v₀}`, is the coboundary of `y_v` on `𝒢_v` for `v ≠ v₀`,
generates `N` together with the `y_v`, and `Fitt_𝕋(N) ⊆ I`. -/
structure IndistinguishableRibetDatum (𝕋 : Type) [CommRing 𝕋] (I : Ideal 𝕋) {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ) {ι : Type} (𝒢v : ι → Subgroup 𝒢)
    (v₀ : ι) where
  /-- The carrier of the `𝕋`-module `N` (BS2 `L524`; constructed in `L545`). -/
  N : Type
  [instAddCommGroup : AddCommGroup N]
  [instModule : Module 𝕋 N]
  /-- `N` is finitely generated over `𝕋` (BS2 `L524`). -/
  finite : Module.Finite 𝕋 N
  /-- The `𝕋`-linear map `λ : Δ_ψ → N` (finding F-5(a); BS2 `L545`: the quotient map
  `Δ_ψ → Δ_ψ / Δ_χ Δ_ψ → N`). -/
  lam : ribetDelta ρ ψ →ₗ[𝕋] N
  /-- The elements `y_v ∈ N` for `v ≠ v₀` (BS2 `L525`); the value at `v₀` is irrelevant. -/
  y : ι → N
  /-- `κ` is a `1`-cocycle with values in `N(χψ⁻¹)`: `κ(g h) = κ(g) + (χψ⁻¹)(g) κ(h)`
  (BS2 `L524`, `L545`). -/
  cocycle : ∀ g h : 𝒢, ribetCocycle ρ ψ lam (g * h) =
    ribetCocycle ρ ψ lam g + ((χ g * (ψ g)⁻¹ : 𝕋ˣ) : 𝕋) • ribetCocycle ρ ψ lam h
  /-- `κ(𝒢_{v₀}) = 0` (BS2 `L525`). -/
  cocycle_v₀ : ∀ σ ∈ 𝒢v v₀, ribetCocycle ρ ψ lam σ = 0
  /-- `κ(σ) = ((χψ⁻¹)(σ) - 1) y_v` for `σ ∈ 𝒢_v`, `v ≠ v₀` (BS2 `L525`). -/
  cocycle_local : ∀ v : ι, v ≠ v₀ → ∀ σ ∈ 𝒢v v,
    ribetCocycle ρ ψ lam σ = (((χ σ * (ψ σ)⁻¹ : 𝕋ˣ) : 𝕋) - 1) • y v
  /-- `N` is generated over `𝕋` by `κ(𝒢) ∪ {y_v : v ≠ v₀}` (BS2 `L527`). -/
  span_eq_top : Submodule.span 𝕋 (Set.range (ribetCocycle ρ ψ lam) ∪ y '' {v : ι | v ≠ v₀}) = ⊤
  /-- `Fitt_𝕋(N) ⊆ I` (BS2 `L528`). -/
  fitting_le : ∀ x : 𝕋, MemFittingIdealZero 𝕋 N x → x ∈ I

attribute [instance] IndistinguishableRibetDatum.instAddCommGroup
  IndistinguishableRibetDatum.instModule

end Ribet

/-! ### `IndistinguishableRibetProp` -/

/-- **Ribet's lemma for reduced local `𝕋` and `𝒫 = ∅`** (BS2 Theorem 7.1, `L514–528`; proved in
BS2 §7.2–§7.6, `L537–812`), with the two additions of finding F-5 of the `G1` audit (see the module
docstring).

Let `(𝕋, 𝔪)` be a reduced Noetherian local ring in which every nonzero integer is a
non-zerodivisor (so `K = Frac(𝕋) = FractionRing 𝕋` is a finite product of fields of characteristic
`0`), `I ⊊ 𝕋` a proper ideal, `𝒢` a group, `ρ : 𝒢 → GL₂(K)` and `χ, ψ : 𝒢 → 𝕋ˣ` with
`χ ≡ ψ (mod 𝔪)`, such that:
1. the characteristic polynomial of every `ρ(g)` has coefficients in `𝕋` and is congruent to
   `(x - χ(g))(x - ψ(g))` modulo `I` (BS2 (7.1), `L516–518`);
2. every field factor of `ρ` is irreducible: no nonzero `w ∈ K²` satisfies `ρ(g) w ∈ K w` for all
   `g` (BS2 `L519`);
3. for a finite family of subgroups `𝒢_v` (`v ∈ ι`), `M_v⁻¹ ρ(σ) M_v = [[η_v(σ), 0], [*, ξ_v(σ)]]`
   for `σ ∈ 𝒢_v`, with `η_v, ξ_v : 𝒢_v → 𝕋ˣ` and `ξ_v ≡ ψ (mod I)` (BS2 `L520–522`);
4. `span_𝕋 ρ(𝒢) ⊆ M₂(K)` is a finitely generated `𝕋`-module (finding F-5(b)).

Then for every `v₀ ∈ ι` there is an `IndistinguishableRibetDatum` (BS2 `L524–528`). -/
def IndistinguishableRibetProp : Prop :=
  ∀ (𝕋 : Type) [CommRing 𝕋] [IsLocalRing 𝕋] [IsNoetherianRing 𝕋] [IsReduced 𝕋]
    (_hchar : ∀ n : ℕ, n ≠ 0 → (n : 𝕋) ∈ nonZeroDivisors 𝕋)
    (I : Ideal 𝕋) (_hI : I ≠ ⊤)
    (𝒢 : Type) [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ)
    (_hres : ∀ g : 𝒢, ((χ g : 𝕋ˣ) : 𝕋) - ((ψ g : 𝕋ˣ) : 𝕋) ∈ IsLocalRing.maximalIdeal 𝕋)
    (_htr : ∀ g : 𝒢, ∃ t : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) t =
          Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
        t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I)
    (_hdet : ∀ g : 𝒢, ∃ d : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) d =
          (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)).det ∧
        d - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋) ∈ I)
    (_hirr : ∀ w : Fin 2 → FractionRing 𝕋,
      (∀ g : 𝒢, ∃ a : FractionRing 𝕋,
        (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *ᵥ w = a • w) → w = 0)
    (ι : Type) [Finite ι] (𝒢v : ι → Subgroup 𝒢) (M : ι → GL (Fin 2) (FractionRing 𝕋))
    (η ξ : ∀ v : ι, 𝒢v v →* 𝕋ˣ)
    (_hloc : ∀ (v : ι) (σ : 𝒢v v),
      (((M v)⁻¹ * ρ σ * M v : GL (Fin 2) (FractionRing 𝕋)) :
          Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) 0 0 =
        algebraMap 𝕋 (FractionRing 𝕋) ((η v σ : 𝕋ˣ) : 𝕋) ∧
      (((M v)⁻¹ * ρ σ * M v : GL (Fin 2) (FractionRing 𝕋)) :
          Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) 0 1 = 0 ∧
      (((M v)⁻¹ * ρ σ * M v : GL (Fin 2) (FractionRing 𝕋)) :
          Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) 1 1 =
        algebraMap 𝕋 (FractionRing 𝕋) ((ξ v σ : 𝕋ˣ) : 𝕋))
    (_hξ : ∀ (v : ι) (σ : 𝒢v v), ((ξ v σ : 𝕋ˣ) : 𝕋) - ((ψ σ : 𝕋ˣ) : 𝕋) ∈ I)
    (_hfin : Module.Finite 𝕋 (Submodule.span 𝕋 (Set.range fun g : 𝒢 ↦
      (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)))))
    (v₀ : ι),
    Nonempty (IndistinguishableRibetDatum 𝕋 I ρ χ ψ 𝒢v v₀)

/-! ### `DyadicRibetTrackProp` -/

/-- **`T-DRIB` output** (BS2 Cor. 7.2, `L530–533`): the dyadic Ritter–Weiss data (contract `#3`,
`RitterWeissProp₂`: BS2 Thm 3.5 `L331–338` through `cocycleHom`), Ribet's lemma (contract `#6`,
BS2 Thm 7.1 `L514–528`) and the `2`-ordinary Galois representations over a Pure-Case-2 congruence
datum (contract `#5₂`, which subsumes `#4₂`: BS2 §5–§6) give the inclusion BS2 (4.2) (`L365`) on
the high ring, `DyadicFittingHiProp`.

`T-DRIB` owns: the application of Thm 7.1 with `𝕋 = 𝐓_𝔪`, `I = ker φ`, `χ = ε_2^{k-1}`, `ψ` the
tautological character and `Σ = S`; the reduction of `κ` modulo `I` and the verification of
conditions (1)–(4) of BS2 Thm 3.5; the passage `Fitt(∇_R)^# ⊆ Fitt(N̄) ⊆ (x)`; the descent from
`O₀ ⊗_{ℤ_2} R_hi` to `R_hi` (BS2 `L369`); and the unit case `DyadicThetaIsUnit`. -/
def DyadicRibetTrackProp : Prop :=
  RitterWeissProp₂ → IndistinguishableRibetProp → DyadicGaloisRepProp → DyadicFittingHiProp

/-- `DyadicRibetTrackProp` restricted to an extension-closed base-field class `C`. -/
def DyadicRibetTrackFor (C : BaseFieldClass) : Prop :=
  RitterWeissProp₂ → IndistinguishableRibetProp → DyadicGaloisRepFor C → DyadicFittingHiFor C

theorem dyadicRibetTrackFor_all_iff : DyadicRibetTrackFor .all ↔ DyadicRibetTrackProp :=
  imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr dyadicGaloisRepFor_all_iff dyadicFittingHiFor_all_iff

end Lib.BrumerStark
