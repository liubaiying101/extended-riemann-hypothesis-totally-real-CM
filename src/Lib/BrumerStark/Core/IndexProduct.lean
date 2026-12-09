module

public import Lib.BrumerStark.Core.Defs
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Norm
import Lib.Adelic.Adeles.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Card
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Local
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Minus Group Rings, Character Group Rings, and Index–Product Formulas (DK Lemmas 2.2, 2.4–2.5)

Connects `Lib.BrumerStark.minusGroupRing O G c` (from `Lib.BrumerStark.Defs`) to Tau Ceti's character group
ring `minusCharGroupRing O G c = (oddCharacters O G c).charGroupRing` and lifts Dasgupta–Kakde
(2023), Lemmas 2.4–2.5 (`TauCeti.IsQuadraticallyPresented.card_eq`,
`Set.charGroupRing.card_quotient_span`, `Set.charGroupRing.card_module_of_fittingIdeal_eq_span`)
to `minusGroupRing O G c` and the elementary index–unit criterion of Dasgupta–Kakde §2.3.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField MonoidAlgebra nonZeroDivisors

namespace Lib.BrumerStark

/-! ### Complex conjugation is nontrivial on a CM extension of a totally real field -/

/-- Complex conjugation `cmConjAut F H` is nontrivial for any CM extension `H` of a totally real
field `F`. -/
theorem cmConjAut_ne_one (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] :
    cmConjAut F H ≠ 1 := by
  intro h1
  let w : InfinitePlace H := Classical.choice inferInstance
  have hwC : w.IsComplex := NumberField.IsTotallyComplex.isComplex w
  have hreal : w.IsReal := by
    rw [InfinitePlace.isReal_iff]
    ext x
    have hx : NumberField.IsCMField.complexConj H x = x :=
      congrArg (fun σ : H ≃ₐ[F] H ↦ σ x) h1
    change starRingEnd ℂ (w.embedding x) = w.embedding x
    rw [← NumberField.IsCMField.complexEmbedding_complexConj, hx]
  exact InfinitePlace.not_isReal_iff_isComplex.mpr hwC hreal

/-! ### Identification `minusGroupRing O G c ≃ₐ[O] minusCharGroupRing O G c` (DK Lemma 2.2) -/

section MinusGroupRingBridge

variable {O G : Type*} [CommRing O] [IsDomain O] [CommGroup G]

/-- For an involution `c` (`c * c = 1`) over an integral domain `O` with `2 ≠ 0`, a character
`ψ : G →* Oˣ` is odd (`ψ c = -1`) iff it is nontrivial on `Subgroup.zpowers c`. -/
theorem oddCharacters_eq_not_le_ker_zpowers {c : G} (hc : c * c = 1) (h2 : (2 : O) ≠ 0) :
    oddCharacters O G c = {ψ : G →* Oˣ | ¬ Subgroup.zpowers c ≤ ψ.ker} := by
  ext ψ
  simp only [oddCharacters, Set.mem_ofPred_eq, Subgroup.zpowers_le, MonoidHom.mem_ker]
  constructor
  · intro hneg h1
    have hval : (-1 : O) = (1 : O) := by
      simpa [hneg] using congrArg Units.val h1
    exact h2 (by linear_combination -hval)
  · intro hne
    have hsq : (ψ c : O) ^ 2 = 1 := by
      rw [sq, ← Units.val_mul, ← map_mul, hc, map_one, Units.val_one]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd (Units.ext h1) hne
    · exact Units.ext hm1

omit [IsDomain O] in
/-- For an involution `c` with `c ≠ 1`, the subgroup norm of `⟨c⟩` is `1 + c` in `O[G]`. -/
theorem subgroupCharSum_zpowers_eq_one_add {c : G} (hc : c * c = 1) (hc_ne : c ≠ 1)
    [Fintype (Subgroup.zpowers c)] :
    TauCeti.subgroupCharSum (1 : G →* O) (Subgroup.zpowers c) =
      MonoidAlgebra.single (1 : G) (1 : O) + MonoidAlgebra.single c (1 : O) := by
  classical
  ext g
  rw [TauCeti.subgroupCharSum_coeff, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
  have hmem : g ∈ Subgroup.zpowers c ↔ g = 1 ∨ g = c := by
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left
        rw [← two_mul, zpow_mul, zpow_two, hc, one_zpow]
      · right
        rw [zpow_add, zpow_mul, zpow_two, hc, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero c⟩
      · exact ⟨1, zpow_one g⟩
  by_cases hg1 : g = 1
  · subst hg1
    simp [hmem, hc_ne.symm]
  · by_cases hgc : g = c
    · subst hgc
      simp [hmem, hc_ne]
    · simp [hmem, hg1, hgc]

/-- Canonical `O`-algebra isomorphism `minusGroupRing O G c ≃ₐ[O] minusCharGroupRing O G c`
(Dasgupta–Kakde Lemma 2.2 specialized to `I = ⟨c⟩`, `bs-refs/dk.txt` §2.2). -/
def minusGroupRingEquivMinusCharGroupRing [Finite G]
    [HasEnoughRootsOfUnity O (Monoid.exponent G)]
    {c : G} (hc : c * c = 1) (hc_ne : c ≠ 1) (h2 : (2 : O) ≠ 0) :
    minusGroupRing O G c ≃ₐ[O] minusCharGroupRing O G c :=
  letI : Fintype (Subgroup.zpowers c) := Fintype.ofFinite _
  let e₁ : minusGroupRing O G c ≃ₐ[O]
      (MonoidAlgebra O G ⧸ Ideal.span {TauCeti.subgroupCharSum (1 : G →* O) (Subgroup.zpowers c)}) :=
    Ideal.quotientEquivAlgOfEq O (by rw [subgroupCharSum_zpowers_eq_one_add hc hc_ne])
  let e₂ := Set.charGroupRing.quotientSpanNormAlgEquiv (O := O) (Subgroup.zpowers c)
  let hsub₁ : oddCharacters O G c ⊆ {ψ : G →* Oˣ | ¬ Subgroup.zpowers c ≤ ψ.ker} :=
    (oddCharacters_eq_not_le_ker_zpowers hc h2).subset
  let hsub₂ : {ψ : G →* Oˣ | ¬ Subgroup.zpowers c ≤ ψ.ker} ⊆ oddCharacters O G c :=
    (oddCharacters_eq_not_le_ker_zpowers hc h2).symm.subset
  let e₃ : ({ψ : G →* Oˣ | ¬ Subgroup.zpowers c ≤ ψ.ker}).charGroupRing ≃ₐ[O]
      minusCharGroupRing O G c :=
    AlgEquiv.ofAlgHom
      (Set.charGroupRing.restrictAlgHom hsub₁)
      (Set.charGroupRing.restrictAlgHom hsub₂)
      (by ext y ψ; simp)
      (by ext y ψ; simp)
  (e₁.trans e₂).trans e₃

/-- Evaluation of `minusGroupRingEquivMinusCharGroupRing` on a residue class `[x]` at an odd
character `ψ` is `ψ.charEval x`. -/
@[simp]
theorem minusGroupRingEquivMinusCharGroupRing_mk [Finite G]
    [HasEnoughRootsOfUnity O (Monoid.exponent G)]
    {c : G} (hc : c * c = 1) (hc_ne : c ≠ 1) (h2 : (2 : O) ≠ 0)
    (x : MonoidAlgebra O G) (ψ : oddCharacters O G c) :
    ((minusGroupRingEquivMinusCharGroupRing (O := O) hc hc_ne h2
      (Ideal.Quotient.mk _ x) : minusCharGroupRing O G c) : oddCharacters O G c → O) ψ =
      ψ.1.charEval x := by
  simp [minusGroupRingEquivMinusCharGroupRing, Set.charGroupRing.quotientSpanNormAlgEquiv_mk]

/-! ### Dasgupta–Kakde Lemmas 2.4–2.5 for `minusGroupRing O G c` -/

/-- **Dasgupta–Kakde Lemma 2.5 for `minusGroupRing O G c`** (`bs-refs/dk.txt` L803–821):
for any non-zerodivisor `x ∈ minusGroupRing O G c`, the index of `(x)` equals the index of the
product of odd character evaluations `∏_{ψ odd} ψ(x)` in `O`. -/
theorem minusGroupRing_card_quotient_span [Finite G]
    [HasEnoughRootsOfUnity O (Monoid.exponent G)]
    [Finite (O ⧸ Ideal.span {(Nat.card G : O)})]
    (hG : (Nat.card G : O) ≠ 0)
    {c : G} (hc : c * c = 1) (hc_ne : c ≠ 1) (h2 : (2 : O) ≠ 0)
    [Fintype (oddCharacters O G c)]
    {x : minusGroupRing O G c} (hx : x ∈ nonZeroDivisors (minusGroupRing O G c)) :
    Nat.card (minusGroupRing O G c ⧸ Ideal.span {x}) =
      Nat.card (O ⧸ Ideal.span {∏ ψ : oddCharacters O G c,
        ((minusGroupRingEquivMinusCharGroupRing (O := O) hc hc_ne h2 x :
          minusCharGroupRing O G c) : oddCharacters O G c → O) ψ}) := by
  let e := minusGroupRingEquivMinusCharGroupRing (O := O) hc hc_ne h2
  have hex : e x ∈ nonZeroDivisors (minusCharGroupRing O G c) := by
    rw [mem_nonZeroDivisors_iff] at hx ⊢
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have h0 : e.symm y = 0 :=
        hx.1 (e.symm y) (e.injective (by simpa [map_mul, map_zero] using hy))
      simpa using congrArg e h0
    · have h0 : e.symm y = 0 :=
        hx.2 (e.symm y) (e.injective (by simpa [map_mul, map_zero] using hy))
      simpa using congrArg e h0
  have hI : Ideal.map e.toRingHom (Ideal.span {x}) = Ideal.span {e x} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hq : (minusGroupRing O G c ⧸ Ideal.span {x}) ≃+*
      (minusCharGroupRing O G c ⧸ Ideal.span {e x}) :=
    Ideal.quotientEquiv (Ideal.span {x}) (Ideal.span {e x}) e.toRingEquiv hI.symm
  rw [Nat.card_congr hq.toEquiv]
  exact Set.charGroupRing.card_quotient_span hG hex

/-- **Dasgupta–Kakde Lemmas 2.4–2.5 combined for `minusGroupRing O G c`** (`bs-refs/dk.txt`
L754–821): over a PID `O` in which `#G ≠ 0` and `O / (#G)` is finite, any quadratically presented
`minusGroupRing O G c`-module `N` with `Fitt₀(N) = (x)` (`x` regular) has order
`Nat.card N = Nat.card (O / (∏_{ψ odd} ψ(x)))`.

Proof sketch (for Flash):
Let `e := minusGroupRingEquivMinusCharGroupRing (O := O) hc hc_ne h2 : minusGroupRing O G c ≃ₐ[O]
minusCharGroupRing O G c`. Endow `N` with a `minusCharGroupRing O G c`-module structure by
restriction of scalars along `e.symm.toRingHom` (or equivalently consider the base change
`N' := minusCharGroupRing O G c ⊗[minusGroupRing O G c] N`, which is `AddEquiv` to `N` since `e`
is an isomorphism). Then:
1. `e x ∈ nonZeroDivisors (minusCharGroupRing O G c)` (same proof as in
   `minusGroupRing_card_quotient_span`).
2. Transport the quadratic presentation `hP` along `e` (using
   `TauCeti.isQuadraticallyPresented_iff_exists_linearEquiv` and `Matrix.map A e`, or base change)
   to get `TauCeti.IsQuadraticallyPresented (minusCharGroupRing O G c) N'`.
3. By `TauCeti.fittingIdeal_baseChange`, `TauCeti.fittingIdeal (minusCharGroupRing O G c) N' 0 =
   Ideal.map e.toRingHom (Ideal.span {x}) = Ideal.span {e x}`.
4. Apply `Set.charGroupRing.card_module_of_fittingIdeal_eq_span` to `N'` and rewrite
   `Nat.card N = Nat.card N'`. -/
theorem minusGroupRing_card_module_of_fittingIdeal_eq_span [IsPrincipalIdealRing O] [Finite G]
    [HasEnoughRootsOfUnity O (Monoid.exponent G)]
    [Finite (O ⧸ Ideal.span {(Nat.card G : O)})]
    (hG : (Nat.card G : O) ≠ 0)
    {c : G} (hc : c * c = 1) (hc_ne : c ≠ 1) (h2 : (2 : O) ≠ 0)
    [Fintype (oddCharacters O G c)]
    {N : Type*} [AddCommGroup N] [Module (minusGroupRing O G c) N]
    [Module.Finite (minusGroupRing O G c) N]
    (hP : QuadraticallyPresented (minusGroupRing O G c) N)
    {x : minusGroupRing O G c} (hx : x ∈ nonZeroDivisors (minusGroupRing O G c))
    (hfitt : TauCeti.fittingIdeal (minusGroupRing O G c) N 0 = Ideal.span {x}) :
    Nat.card N =
      Nat.card (O ⧸ Ideal.span {∏ ψ : oddCharacters O G c,
        ((minusGroupRingEquivMinusCharGroupRing (O := O) hc hc_ne h2 x :
          minusCharGroupRing O G c) : oddCharacters O G c → O) ψ}) := by
  let e := minusGroupRingEquivMinusCharGroupRing (O := O) hc hc_ne h2
  let : Algebra (minusGroupRing O G c) (minusCharGroupRing O G c) := e.toRingHom.toAlgebra
  have hex : e x ∈ nonZeroDivisors (minusCharGroupRing O G c) := by
    rw [mem_nonZeroDivisors_iff] at hx ⊢
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have h0 : e.symm y = 0 :=
        hx.1 (e.symm y) (e.injective (by simpa [map_mul, map_zero] using hy))
      simpa using congrArg e h0
    · have h0 : e.symm y = 0 :=
        hx.2 (e.symm y) (e.injective (by simpa [map_mul, map_zero] using hy))
      simpa using congrArg e h0
  let eLin : minusGroupRing O G c ≃ₗ[minusGroupRing O G c] minusCharGroupRing O G c :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun r a ↦ by change e (r * a) = e r * e a; exact map_mul e r a }
  let eN : N ≃ₗ[minusGroupRing O G c]
      TensorProduct (minusGroupRing O G c) (minusCharGroupRing O G c) N :=
    (TensorProduct.lid (minusGroupRing O G c) N).symm.trans
      (TensorProduct.congr eLin (LinearEquiv.refl (minusGroupRing O G c) N))
  have hP' : TauCeti.IsQuadraticallyPresented (minusCharGroupRing O G c)
      (TensorProduct (minusGroupRing O G c) (minusCharGroupRing O G c) N) :=
    hP.baseChange (minusCharGroupRing O G c)
  have hfitt' : TauCeti.fittingIdeal (minusCharGroupRing O G c)
      (TensorProduct (minusGroupRing O G c) (minusCharGroupRing O G c) N) 0 = Ideal.span {e x} := by
    rw [TauCeti.fittingIdeal_baseChange, hfitt, Ideal.map_span, Set.image_singleton]
    rfl
  rw [Nat.card_congr eN.toEquiv]
  exact Set.charGroupRing.card_module_of_fittingIdeal_eq_span hG hP' hex hfitt'

/-! ### Elementary index–unit criterion (DK §2.3) -/

/-- **Elementary equality-from-index criterion** (Dasgupta–Kakde §2.3, `bs-refs/dk.txt` L824–840):
over a PID `O` with `#G ≠ 0` and finite `O ⧸ (#G)`, let `N` be a quadratically presented
`R_Ψ`-module with `Fitt₀(N) = (u * θ)` where `θ ∈ R_Ψ⁰` has finite quotient `R_Ψ ⧸ (θ)`. If
`Nat.card N = Nat.card (O ⧸ (∏_{ψ ∈ Ψ} θ(ψ)))`, then `u` is a unit in `R_Ψ` and
`Fitt₀(N) = (θ)`.

Proof sketch (for Flash):
1. Since `hu : u ∈ nonZeroDivisors Ψ.charGroupRing` and `hθ : θ ∈ nonZeroDivisors Ψ.charGroupRing`,
   `u * θ ∈ nonZeroDivisors Ψ.charGroupRing` (`mul_mem hu hθ`).
2. By `Set.charGroupRing.card_module_of_fittingIdeal_eq_span`,
   `Nat.card N = Nat.card (O ⧸ Ideal.span {∏ ψ : Ψ, ((u * θ : Ψ.charGroupRing) : Ψ → O) ψ})`,
   and `∏ ψ, (u * θ) ψ = (∏ ψ, u ψ) * (∏ ψ, θ ψ)`.
3. Since `u, θ ∈ nonZeroDivisors`, their coordinates are nonzero (`Set.charGroupRing.mem_nonZeroDivisors_iff`),
   so both products lie in `nonZeroDivisors O`. By `Ideal.natCard_quotient_span_singleton_mul`
   (from `TauCeti.RingTheory.Ideal.Quotient.Regular`),
   `Nat.card (O ⧸ ((∏ u) * (∏ θ))) = Nat.card (O ⧸ (∏ u)) * Nat.card (O ⧸ (∏ θ))`.
4. By `Set.charGroupRing.finite_quotient_span_iff` and `hfin`, `O ⧸ Ideal.span {∏ θ}` is finite
   (hence has positive `Nat.card`). Cancelling it against `hcard` gives `Nat.card (O ⧸ (∏ u)) = 1`,
   so `O ⧸ Ideal.span {∏ u}` is a subsingleton, `Ideal.span {∏ u} = ⊤`, and `IsUnit (∏ u)`.
5. By `Set.charGroupRing.isUnit_iff_isUnit_prod`, `IsUnit u`, hence
   `Ideal.span {u * θ} = Ideal.span {θ}`. -/
theorem isUnit_of_card_eq_of_fittingIdeal_eq_mul [IsPrincipalIdealRing O] [Finite G]
    [Finite (O ⧸ Ideal.span {(Nat.card G : O)})]
    (hG : (Nat.card G : O) ≠ 0) {Ψ : Set (G →* Oˣ)} [Fintype Ψ]
    {N : Type*} [AddCommGroup N] [Module Ψ.charGroupRing N] [Module.Finite Ψ.charGroupRing N]
    (hP : QuadraticallyPresented Ψ.charGroupRing N)
    {u θ : Ψ.charGroupRing}
    (hu : u ∈ nonZeroDivisors Ψ.charGroupRing)
    (hθ : θ ∈ nonZeroDivisors Ψ.charGroupRing)
    (hfin : Finite (Ψ.charGroupRing ⧸ Ideal.span {θ}))
    (hfitt : TauCeti.fittingIdeal Ψ.charGroupRing N 0 = Ideal.span {u * θ})
    (hcard : Nat.card N = Nat.card (O ⧸ Ideal.span {∏ ψ : Ψ, (θ : Ψ → O) ψ})) :
    IsUnit u ∧ TauCeti.fittingIdeal Ψ.charGroupRing N 0 = Ideal.span {θ} := by
  have huθ : u * θ ∈ nonZeroDivisors Ψ.charGroupRing := mul_mem hu hθ
  have hcard_mul := Set.charGroupRing.card_module_of_fittingIdeal_eq_span hG hP huθ hfitt
  have hprod : ∏ ψ : Ψ, ((u * θ : Ψ.charGroupRing) : Ψ → O) ψ =
      (∏ ψ : Ψ, (u : Ψ → O) ψ) * (∏ ψ : Ψ, (θ : Ψ → O) ψ) := by
    simp [Finset.prod_mul_distrib]
  have hpu : (∏ ψ : Ψ, (u : Ψ → O) ψ) ∈ nonZeroDivisors O := by
    apply mem_nonZeroDivisors_of_ne_zero
    exact Finset.prod_ne_zero_iff.mpr fun ψ _ ↦
      (Set.charGroupRing.mem_nonZeroDivisors_iff Ψ hG u).mp hu ψ
  rw [hprod, Ideal.natCard_quotient_span_singleton_mul hpu] at hcard_mul
  rw [hcard] at hcard_mul
  have _ : Finite (O ⧸ Ideal.span {∏ ψ : Ψ, (θ : Ψ → O) ψ}) :=
    (Set.charGroupRing.finite_quotient_span_iff hG hθ).mp hfin
  have hpos : 0 < Nat.card (O ⧸ Ideal.span {∏ ψ : Ψ, (θ : Ψ → O) ψ}) := Nat.card_pos
  have hcard_one : Nat.card (O ⧸ Ideal.span {∏ ψ : Ψ, (u : Ψ → O) ψ}) = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (by simpa using hcard_mul.symm)
  have hsub : Subsingleton (O ⧸ Ideal.span {∏ ψ : Ψ, (u : Ψ → O) ψ}) :=
    (Nat.card_eq_one_iff_unique.mp hcard_one).1
  have hunit_pu : IsUnit (∏ ψ : Ψ, (u : Ψ → O) ψ) :=
    Ideal.span_singleton_eq_top.mp (Ideal.Quotient.subsingleton_iff.mp hsub)
  have hu_unit : IsUnit u := (Set.charGroupRing.isUnit_iff_isUnit_prod).mpr hunit_pu
  refine ⟨hu_unit, ?_⟩
  rw [hfitt, Ideal.span_singleton_mul_left_unit hu_unit]

end MinusGroupRingBridge

end Lib.BrumerStark
