module

public import Lib.HilbertGalois.Carayol.CarayolEichlerShimura
import Lib.Shimura.IntegralModel.TowerExistence
import Mathlib.Algebra.Azumaya.Basic
import TauCeti.LinearAlgebra.Submodule.CardFinrank

/-!
# Degree-2 Carayol Möbius cancellation and congruence relation

Specializes `New.Variety.cancels_moebius_of_factorsThrough_sup` (`TowerExistence.lean:62`) to
rank `2` (`Fin 2`), with zero `HasPrimitiveRoot5040` / `WeilData`:
* identifies `Submodule (ResField w) (Fin 2 → ResField w)` bijectively with
  `CarayolLegIdx (CarayolDim1Subspace w) Unit` (`⊥`, lines `dim = 1`, and `⊤`),
* verifies the exact Möbius weights `(1, -1, w.q)` and Frobenius exponents `(2, 1, 0)`,
* proves the count `#{dim-1 subspaces of k_w²} = w.q + 1`,
* upgrades pointwise `FactorsThrough (· ⊔ W)` (`W ≠ ⊥`) at characteristic-`p` geometric points
  directly into `New.Variety.CongruenceRelation (carayolLegMult w.q) 𝔭 p (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS)`
  for `CarayolEichlerShimura`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Module Submodule
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

/-- One-dimensional subspaces (lines) of `(ResField w)²` at a finite place `w` of `E`. -/
abbrev CarayolDim1Subspace {E : Type} [Field E] [NumberField E] (w : New.FinPlace E) : Type :=
  {A : Submodule (New.ResField w) (Fin 2 → New.ResField w) //
    Module.finrank (New.ResField w) A = 1}

/-- The Möbius weight `(-1)^(dim A) * w.q^((dim A).choose 2)` on subspaces of `(ResField w)²`. -/
def carayolSubspaceWeight {E : Type} [Field E] [NumberField E] (w : New.FinPlace E)
    (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) : ℤ :=
  (-1) ^ Module.finrank (New.ResField w) A *
    (w.q : ℤ) ^ (Module.finrank (New.ResField w) A).choose 2

/-- The Frobenius exponent `2 - dim A` on subspaces of `(ResField w)²`. -/
def carayolSubspaceExp {E : Type} [Field E] [NumberField E] (w : New.FinPlace E)
    (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) : ℕ :=
  2 - Module.finrank (New.ResField w) A

/-- Canonical map from `CarayolLegIdx (CarayolDim1Subspace w) Unit` to subspaces of `(ResField w)²`:
`inl () ↦ ⊥`, `inr (inl L) ↦ L`, `inr (inr ()) ↦ ⊤`. -/
def carayolLegToSubspace {E : Type} [Field E] [NumberField E] (w : New.FinPlace E) :
    CarayolLegIdx (CarayolDim1Subspace w) Unit →
      Submodule (New.ResField w) (Fin 2 → New.ResField w)
  | .inl () => ⊥
  | .inr (.inl L) => L.1
  | .inr (.inr ()) => ⊤

section Fin2HeckeRelation

variable {E : Type} [Field E] [NumberField E] (w : New.FinPlace E)

/-- Exact Möbius weights on `⊥` (`1`), 1-dimensional lines (`-1`), and `⊤` (`w.q`). -/
theorem carayolSubspaceWeight_values :
    carayolSubspaceWeight w ⊥ = 1 ∧
    (∀ L : CarayolDim1Subspace w, carayolSubspaceWeight w L.1 = -1) ∧
    carayolSubspaceWeight w ⊤ = (w.q : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [carayolSubspaceWeight]
  · intro L
    simp [carayolSubspaceWeight, L.2]
  · simp [carayolSubspaceWeight, finrank_top]

/-- `carayolLegToSubspace w` is a bijection between `CarayolLegIdx (CarayolDim1Subspace w) Unit`
and all subspaces of `(ResField w)²`. -/
theorem carayolLegToSubspace_bijective :
    Function.Bijective (carayolLegToSubspace w) := by
  have htop : Module.finrank (New.ResField w) (Fin 2 → New.ResField w) = 2 := by simp
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hdim : ∀ {A B : Submodule (New.ResField w) (Fin 2 → New.ResField w)},
        A = B → Module.finrank (New.ResField w) A = Module.finrank (New.ResField w) B :=
      fun h ↦ congrArg (fun C : Submodule (New.ResField w) (Fin 2 → New.ResField w) ↦
        Module.finrank (New.ResField w) C) h
    rcases x with ⟨⟩ | L₁ | ⟨⟩ <;> rcases y with ⟨⟩ | L₂ | ⟨⟩ <;>
      dsimp only [carayolLegToSubspace] at hxy
    · rfl
    · exact absurd (hdim hxy) (by simp [L₂.2])
    · exact absurd (hdim hxy) (by simp [finrank_top, htop])
    · exact absurd (hdim hxy) (by simp [L₁.2])
    · exact congrArg (fun L : CarayolDim1Subspace w ↦ Sum.inr (Sum.inl L)) (Subtype.ext hxy)
    · exact absurd (hdim hxy) (by simp [L₁.2, finrank_top, htop])
    · exact absurd (hdim hxy) (by simp [finrank_top, htop])
    · exact absurd (hdim hxy) (by simp [L₂.2, finrank_top, htop])
    · rfl
  · intro A
    have hle : Module.finrank (New.ResField w) A ≤ 2 := A.finrank_le.trans_eq htop
    have hcases : Module.finrank (New.ResField w) A = 0 ∨
        Module.finrank (New.ResField w) A = 1 ∨
        Module.finrank (New.ResField w) A = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact ⟨.inl (), (Submodule.finrank_eq_zero.mp h0).symm⟩
    · exact ⟨.inr (.inl ⟨A, h1⟩), rfl⟩
    · exact ⟨.inr (.inr ()), (Submodule.eq_top_of_finrank_eq (h2.trans htop.symm)).symm⟩

/-- Compatibility of Möbius weights and Frobenius exponents with `carayolLegMult` and
`carayolLegExp`. -/
theorem carayolSubspace_weight_and_exp_eq
    (idx : CarayolLegIdx (CarayolDim1Subspace w) Unit) :
    carayolSubspaceWeight w (carayolLegToSubspace w idx) = carayolLegMult w.q idx ∧
    carayolSubspaceExp w (carayolLegToSubspace w idx) = carayolLegExp idx := by
  have hvalues := carayolSubspaceWeight_values w
  rcases idx with ⟨⟩ | L | ⟨⟩
  · dsimp only [carayolLegToSubspace]
    simp [hvalues.1, carayolSubspaceExp, carayolLegMult, carayolLegExp]
  · dsimp only [carayolLegToSubspace]
    simp [hvalues.2.1 L, carayolSubspaceExp, L.2, carayolLegMult, carayolLegExp]
  · dsimp only [carayolLegToSubspace]
    simp [hvalues.2.2, carayolSubspaceExp, finrank_top, carayolLegMult, carayolLegExp]

/-- The number of 1-dimensional subspaces of `(ResField w)²` equals `w.q + 1` (`|ℙ¹(𝔽_q)|`). -/
theorem natCard_carayolDim1Subspace :
    Nat.card (CarayolDim1Subspace w) = w.q + 1 := by
  have : Fintype (New.ResField w) := Fintype.ofFinite _
  rw [TauCeti.card_submodule_finrank_eq_gaussianBinomial, ← Nat.card_eq_fintype_card,
    New.card_ResField, Module.finrank_fin_fun, TauCeti.gaussianBinomial_succ_succ,
    TauCeti.gaussianBinomial_zero_right, TauCeti.gaussianBinomial_self, pow_one, mul_one, add_comm]

/-- **Rank-2 Möbius cancellation on `CarayolLegIdx`**: whenever a map `v` on subspaces of
`(ResField w)²` factors through `A ↦ A ⊔ W` for some nonzero subspace `W ≠ ⊥`, the degree-2
Carayol leg weights `(1, -1, w.q)` cancel on `v ∘ carayolLegToSubspace w`. -/
theorem carayol_leg_cancels_of_factorsThrough_sup {X : Type*}
    [Fintype (CarayolDim1Subspace w)]
    {W : Submodule (New.ResField w) (Fin 2 → New.ResField w)} (hW : W ≠ ⊥)
    {v : Submodule (New.ResField w) (Fin 2 → New.ResField w) → X}
    (hv : v.FactorsThrough (· ⊔ W)) :
    New.Variety.Cancels (carayolLegMult w.q) (fun idx ↦ v (carayolLegToSubspace w idx)) := by
  have hcanc := New.Variety.cancels_moebius_of_factorsThrough_sup hW hv
  unfold New.Variety.Cancels at hcanc ⊢
  rw [← hcanc]
  refine Fintype.sum_equiv (Equiv.ofBijective _ (carayolLegToSubspace_bijective w)) _ _ fun idx ↦ ?_
  have hwt := (carayolSubspace_weight_and_exp_eq w idx).1
  dsimp only [carayolSubspaceWeight] at hwt
  simp [hwt]

/-- **Degree-2 Carayol congruence relation**: if at every characteristic-`p` field point `x` of
the special fiber of `W → Spec R`, the Frobenius-twisted leg images `(F^{2f} π₁(x), F^f uT_L(x), uS(x))`
depend on the subspace `A ≤ (ResField w)²` only through `A ⊔ W_x` for some nonzero `W_x ≠ ⊥`, then
`New.Variety.CongruenceRelation` holds for `(π₁, uT, uS)`. -/
theorem carayol_congruenceRelation_of_factorsThrough_sup
    {R : CommRingCat} {W Y : Over (Spec R)} {𝔭 : Set R} {p f : ℕ} [Fact p.Prime]
    [Fintype (CarayolDim1Subspace w)]
    (π₁ : W ⟶ Y) (uT : CarayolDim1Subspace w → (W ⟶ Y)) (uS : Unit → (W ⟶ Y))
    (h_factor :
      ∀ (k : Type _) [Field k] [CharP k p] (x : Spec (CommRingCat.of k) ⟶ W.left),
        (∀ r ∈ 𝔭, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
        ∃ (U : Submodule (New.ResField w) (Fin 2 → New.ResField w))
          (v : Submodule (New.ResField w) (Fin 2 → New.ResField w) →
            (Spec (CommRingCat.of k) ⟶ Y.left)),
          U ≠ ⊥ ∧ v.FactorsThrough (· ⊔ U) ∧
          ∀ idx : CarayolLegIdx (CarayolDim1Subspace w) Unit,
            Spec.map (CommRingCat.ofHom (iterateFrobenius k p (carayolLegExp idx * f)))
              ≫ x ≫ (carayolLegMap π₁ uT uS idx).left = v (carayolLegToSubspace w idx)) :
    New.Variety.CongruenceRelation (carayolLegMult w.q) 𝔭 p
      (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS) := by
  intro k _ _ x hx
  obtain ⟨U, v, hU, hv, h_eq⟩ := h_factor k x hx
  simpa only [h_eq] using carayol_leg_cancels_of_factorsThrough_sup w hU hv

end Fin2HeckeRelation

end Lib.HilbertGalois.Carayol
