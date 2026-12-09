module

public import Lib.BrumerStark.DyadicRibet.ModuleSetup

/-!
# BS2 §7.2: Definitions for Augmented Relation Matrices (`MatrixShape`, `AugRelData`, `matD`, `matD'`)
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet

/-- Partitioned index type `{1,...,k} ⊔ B_{v₀} ⊔ ⨆_{v ≠ v₀} B_v` of matrix generators (`BS2` L553). -/
abbrev RelColIdx (k m₀ s : ℕ) (m : Fin s → ℕ) : Type :=
  Fin k ⊕ Fin m₀ ⊕ ((v : Fin s) × Fin (m v))

/-- Combinatorial shape of an augmented `(r + s) × (r + s)` elementary relation matrix (`BS2` L553–556). -/
structure MatrixShape where
  k : ℕ
  m₀ : ℕ
  s : ℕ
  m : Fin s → ℕ
  hm : ∀ v : Fin s, 1 ≤ m v
  rowKind : Fin (k + s) →
    Option (Fin (Fintype.card (RelColIdx k m₀ s m)) × Fin (Fintype.card (RelColIdx k m₀ s m)))

namespace MatrixShape

variable (sh : MatrixShape)

/-- Total number of `ρ`-generators `r = k + m₀ + ∑_v m_v`. -/
abbrev r : ℕ := Fintype.card (RelColIdx sh.k sh.m₀ sh.s sh.m)

/-- Canonical bijection between the partitioned generator index and `Fin sh.r`. -/
def colEquiv : RelColIdx sh.k sh.m₀ sh.s sh.m ≃ Fin sh.r :=
  Fintype.equivFin (RelColIdx sh.k sh.m₀ sh.s sh.m)

/-- Column index in `Fin sh.r` for an initial generator `i : Fin sh.k`. -/
def colInit (i : Fin sh.k) : Fin sh.r := sh.colEquiv (Sum.inl i)

/-- Column index in `Fin sh.r` for a Type-III generator `τ : Fin sh.m₀`. -/
def colB0 (τ : Fin sh.m₀) : Fin sh.r := sh.colEquiv (Sum.inr (Sum.inl τ))

/-- Column index in `Fin sh.r` for a Type-L generator `p : (v : Fin sh.s) × Fin (sh.m v)`. -/
def colL (p : (v : Fin sh.s) × Fin (sh.m v)) : Fin sh.r := sh.colEquiv (Sum.inr (Sum.inr p))

/-- The finite set `B_{v₀} ⊆ Fin sh.r` of Type-III indices whose `b`-entries vanish. -/
def B0 : Finset (Fin sh.r) := Finset.univ.image sh.colB0

/-- Row index type of `D` and `D'`: `(k + s)` Type-I/II rows, `m₀` Type-III rows, `∑ m_v` Type-L rows. -/
abbrev RowIdx : Type := Fin (sh.k + sh.s) ⊕ Fin sh.m₀ ⊕ ((v : Fin sh.s) × Fin (sh.m v))

/-- Column index type of `D` and `D'`: `r` generator columns plus `s` `y_v`-columns. -/
abbrev ColIdx : Type := Fin sh.r ⊕ Fin sh.s

/-- Canonical square bijection `RowIdx ≃ ColIdx` (both have cardinality `r + s`, BS2 eq. (7.2)). -/
def rowColEquiv : sh.RowIdx ≃ sh.ColIdx :=
  let e1 : sh.RowIdx ≃ (Fin sh.k ⊕ Fin sh.s) ⊕ Fin sh.m₀ ⊕ ((v : Fin sh.s) × Fin (sh.m v)) :=
    Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)
  let e2 : (Fin sh.k ⊕ Fin sh.s) ⊕ Fin sh.m₀ ⊕ ((v : Fin sh.s) × Fin (sh.m v)) ≃
      RelColIdx sh.k sh.m₀ sh.s sh.m ⊕ Fin sh.s :=
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr v) => Sum.inr v
        | Sum.inr (Sum.inl τ) => Sum.inl (Sum.inr (Sum.inl τ))
        | Sum.inr (Sum.inr p) => Sum.inl (Sum.inr (Sum.inr p))
      invFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr (Sum.inl τ)) => Sum.inr (Sum.inl τ)
        | Sum.inl (Sum.inr (Sum.inr p)) => Sum.inr (Sum.inr p)
        | Sum.inr v => Sum.inl (Sum.inr v)
      left_inv := fun
        | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl
        | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr _) => rfl
      right_inv := fun
        | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr (Sum.inl _)) => rfl
        | Sum.inl (Sum.inr (Sum.inr _)) => rfl | Sum.inr _ => rfl }
  (e1.trans e2).trans (Equiv.sumCongr sh.colEquiv (Equiv.refl _))

end MatrixShape

/-- Instantiated augmented elementary relation data over `S : RibetInput` (`BS2` L547–559). -/
structure AugRelData (S : RibetInput) where
  shape : MatrixShape
  placeEquiv : Fin shape.s ≃ OtherPlace S
  g : Fin shape.r → S.𝒢
  coeff : Fin (shape.k + shape.s) → Fin shape.r → S.𝕋
  hRel : ∀ u : Fin (shape.k + shape.s),
    match shape.rowKind u with
    | none => ∑ l : Fin shape.r, coeff u l • ribetDeltaGen S.ρ S.ψ (g l) = 0
    | some (i, j) =>
        (ribetDeltaGen S.ρ S.ψ (g i) +
          (((S.ψ (g i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (g i) : S.𝕋ˣ) : S.𝕋)) •
            (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) *
          ribetDeltaGen S.ρ S.ψ (g j) =
        ∑ l : Fin shape.r, coeff u l • ribetDeltaGen S.ρ S.ψ (g l)
  hB0 : ∀ τ : Fin shape.m₀, g (shape.colB0 τ) ∈ S.𝒢v S.v₀
  hL : ∀ p : (v : Fin shape.s) × Fin (shape.m v), g (shape.colL p) ∈ S.𝒢v (placeEquiv p.1).1
  hspan : Submodule.span S.𝕋 (Set.range fun l ↦ ribetDeltaGen S.ρ S.ψ (g l)) = ribetDelta S.ρ S.ψ

namespace AugRelData

variable {S : RibetInput} (A : AugRelData S)

/-- `ν_i := ψ(g_i) - χ(g_i) ∈ 𝕋`. -/
def nu (i : Fin A.shape.r) : S.𝕋 :=
  ((S.ψ (A.g i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (A.g i) : S.𝕋ˣ) : S.𝕋)

/-- `x_{v, σ} := ξ_v(g_{v, σ}) - ψ(g_{v, σ}) ∈ I`. -/
def xVal (p : (v : Fin A.shape.s) × Fin (A.shape.m v)) : S.𝕋 :=
  ((S.ξ (A.placeEquiv p.1).1 ⟨A.g (A.shape.colL p), A.hL p⟩ : S.𝕋ˣ) : S.𝕋) -
    ((S.ψ (A.g (A.shape.colL p)) : S.𝕋ˣ) : S.𝕋)

/-- The matrix `ρ_i = ρ(g_i) - ψ(g_i) I₂ ∈ M₂(K)`. -/
def rhoMat (i : Fin A.shape.r) : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) :=
  ribetDeltaGen S.ρ S.ψ (A.g i)

/-- The augmented `(r + s) × (r + s)` relation matrix `D` over `𝕋` (indexed by `ColIdx`, BS2 `L553–556`). -/
def matD : Matrix A.shape.ColIdx A.shape.ColIdx S.𝕋 :=
  open Classical in
  Matrix.of fun rIdx cIdx ↦
    match A.shape.rowColEquiv.symm rIdx with
    | Sum.inl u =>
      match cIdx with
      | Sum.inl l => A.coeff u l
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl τ) =>
      match cIdx with
      | Sum.inl l => if l = A.shape.colB0 τ then 1 else 0
      | Sum.inr _ => 0
    | Sum.inr (Sum.inr p) =>
      match cIdx with
      | Sum.inl l => if l = A.shape.colL p then 1 else 0
      | Sum.inr v => if v = p.1 then A.nu (A.shape.colL p) else 0

/-- The deformed `(r + s) × (r + s)` matrix `D'` over `K = FractionRing 𝕋` (BS2 `L556–559`). -/
def matD' : Matrix A.shape.ColIdx A.shape.ColIdx (FractionRing S.𝕋) :=
  open Classical in
  Matrix.of fun rIdx cIdx ↦
    match A.shape.rowColEquiv.symm rIdx with
    | Sum.inl u =>
      match cIdx with
      | Sum.inl l =>
        let base := algebraMap S.𝕋 (FractionRing S.𝕋) (A.coeff u l)
        match A.shape.rowKind u with
        | none => base
        | some (i, j) =>
          base -
            (if l = j then A.rhoMat i 0 0 + algebraMap S.𝕋 (FractionRing S.𝕋) (A.nu i) else 0) -
            (if l = i then A.rhoMat j 1 1 else 0)
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl τ) =>
      match cIdx with
      | Sum.inl l => if l = A.shape.colB0 τ then 1 else 0
      | Sum.inr _ => 0
    | Sum.inr (Sum.inr p) =>
      match cIdx with
      | Sum.inl l => if l = A.shape.colL p then 1 else 0
      | Sum.inr v =>
        if v = p.1 then algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal p) - A.rhoMat (A.shape.colL p) 0 0
        else 0

end AugRelData

end Lib.BrumerStark.DyadicRibet
