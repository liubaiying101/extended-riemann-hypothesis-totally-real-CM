module

public import Lib.Shimura.Eigenspace

/-!
# Exact Hodge–Tate jump pinning `{0, k - 1}` on 2-dimensional crystalline representations

Uses Brinon–Conrad's rank-cardinality theorem (`New.Period.IsPotentiallyCrystalline.exists_hasJumps`,
`HodgeTateJumps.lean:451`) to prove that for any 2-dimensional crystalline representation
`r : New.GalRep ℓ E (Fin 2)` and any weight `k ≥ 2`, occurrence of the two distinct weights `0` and
`k - 1` (`New.GaloisRep.JumpsRelAt r A OccursIn (fun _ ↦ {0, (k : ℤ) - 1})`) automatically forces
**exact** Hodge–Tate jumps `New.GaloisRep.HasJumpsAt r A (fun _ ↦ {0, (k : ℤ) - 1})`.
Also packages crystallinity transfer from `New.Variety.IsEigenQuotient`.
-/

@[expose] public section

noncomputable section

open NumberField Multiset ModuleCat.Algebra
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

/-- The two-element multiset `{0, k - 1}` of Carayol Hodge–Tate weights for weight `k ≥ 2`. -/
def carayolJumpPair (k : ℕ) : Multiset ℤ :=
  {0, (k : ℤ) - 1}

section HodgeTatePinning

/-- `carayolJumpPair k` has cardinality `2`. -/
theorem carayolJumpPair_card (k : ℕ) :
    (carayolJumpPair k).card = 2 := by
  simp [carayolJumpPair]

/-- For `k ≥ 2`, the weights `0` and `k - 1` are distinct and each has multiplicity `1` in
`carayolJumpPair k`. -/
theorem carayolJumpPair_distinct_and_count {k : ℕ} (hk : 2 ≤ k) :
    (0 : ℤ) ≠ (k : ℤ) - 1 ∧
    (carayolJumpPair k).count 0 = 1 ∧
    (carayolJumpPair k).count ((k : ℤ) - 1) = 1 := by
  have hne : (0 : ℤ) ≠ (k : ℤ) - 1 := by omega
  refine ⟨hne, ?_, ?_⟩ <;> simp [carayolJumpPair, hne, hne.symm]

/-- Any multiset of cardinality `2` containing two distinct elements `a ≠ b` equals `{a, b}`. -/
theorem multiset_eq_pair_of_card_two_of_mem {α : Type*} [DecidableEq α]
    {J : Multiset α} {a b : α} (hab : a ≠ b) (hcard : J.card = 2)
    (ha : a ∈ J) (hb : b ∈ J) :
    J = {a, b} := by
  obtain ⟨J₁, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hb₁ : b ∈ J₁ := (Multiset.mem_cons.1 hb).resolve_left hab.symm
  obtain ⟨J₂, rfl⟩ := Multiset.exists_cons_of_mem hb₁
  have h0 : J₂ = 0 := Multiset.card_eq_zero.1 (by simpa using hcard)
  simp [h0, Multiset.insert_eq_cons]

/-- For any potentially crystalline representation `ρ` on a rank-2 free module over `PadicAlgCl ℓ`
and any `k ≥ 2`, if both `0` and `k - 1` occur as jumps at `γ`, then the exact jump multiset at
`γ` is `carayolJumpPair k = {0, k - 1}`. -/
theorem hasJumps_carayolJumpPair_of_occurs {ℓ : ℕ} [New.ThePrime ℓ]
    {Γ : Type*} [Group Γ] [New.Period.OverGp Γ ℓ]
    {T : Type*} [AddCommGroup T] [Module (PadicAlgCl ℓ) T] [Module ℤ_[ℓ] T]
    [IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) T] [Module.Free (PadicAlgCl ℓ) T]
    [Module.Finite (PadicAlgCl ℓ) T]
    (hdim : Module.finrank (PadicAlgCl ℓ) T = 2)
    {ρ : Representation (PadicAlgCl ℓ) Γ T} (hpcr : New.Period.IsPotentiallyCrystalline ρ)
    (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) {k : ℕ} (hk : 2 ≤ k)
    (h0 : New.Period.jump ρ γ 0 ≠ 0) (hk1 : New.Period.jump ρ γ ((k : ℤ) - 1) ≠ 0) :
    New.Period.HasJumps ρ γ (carayolJumpPair k) := by
  have : Algebra.IsAlgebraic ℤ_[ℓ] (PadicAlgCl ℓ) :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (PadicAlgCl.isAlgebraic _)
  obtain ⟨J, hJ_card, hJ_jumps⟩ := hpcr.exists_hasJumps γ
  obtain ⟨hne, -, -⟩ := carayolJumpPair_distinct_and_count hk
  have h0_mem : (0 : ℤ) ∈ J :=
    Multiset.count_pos.1 (Nat.pos_of_ne_zero (by simpa [hJ_jumps 0] using h0))
  have hk1_mem : (k : ℤ) - 1 ∈ J :=
    Multiset.count_pos.1 (Nat.pos_of_ne_zero (by simpa [hJ_jumps ((k : ℤ) - 1)] using hk1))
  have hJ_eq : J = carayolJumpPair k :=
    multiset_eq_pair_of_card_two_of_mem hne (hJ_card.trans hdim) h0_mem hk1_mem
  simpa [hJ_eq] using hJ_jumps

/-- `HasJumpsAt` restricted to a single complex embedding `σ₀ : E →+* ℂ`. -/
def HasJumpsAtEmb {ℓ : ℕ} [New.ThePrime ℓ] {E m : Type} [Fintype m] [DecidableEq m]
    [Field E] [Algebra E New.Ω] [New.PadicIso ℓ]
    (r : New.GalRep ℓ E m) (A : New.ClosurePlace) (σ₀ : E →+* ℂ) (J : Multiset ℤ) : Prop :=
  ∀ ⦃L : New.GaloisRep.PadicPlaceEmbedding E A ℓ⦄
    ⦃γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]⦄ ⦃g : New.Gp ℓ⦄,
    (∀ x : PadicAlgCl ℓ, γ x = ↑(g x)) →
    RingHom.comp New.ιℓ.symm
        (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap E New.Ω)) : E →+* PadicAlgCl ℓ) = σ₀ →
    ∀ u : ℤ, J.count u = New.Period.jump (New.GaloisRep.decompRep r A) γ u

theorem hasJumpsAtEmb_of_hasJumpsAt {ℓ : ℕ} [New.ThePrime ℓ] {E m : Type} [Fintype m] [DecidableEq m]
    [Field E] [Algebra E New.Ω] [New.PadicIso ℓ]
    {r : New.GalRep ℓ E m} {A : New.ClosurePlace} {σ₀ : E →+* ℂ} {J : Multiset ℤ}
    (h : New.GaloisRep.HasJumpsAt r A (fun _ ↦ J)) :
    HasJumpsAtEmb r A σ₀ J :=
  fun _ _ _ hγ _ u ↦ h hγ u

theorem hasJumpsAtEmb_to_occursIn {ℓ : ℕ} [New.ThePrime ℓ] {E m : Type} [Fintype m] [DecidableEq m]
    [Field E] [Algebra E New.Ω] [New.PadicIso ℓ]
    {r : New.GalRep ℓ E m} {A : New.ClosurePlace} {σ₀ : E →+* ℂ} {J : Multiset ℤ}
    (h : HasJumpsAtEmb r A σ₀ J) :
    New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn
      (fun σ ↦ if σ = σ₀ then J else 0) := by
  intro L γ g hγ u hu
  by_cases hσ : RingHom.comp New.ιℓ.symm
      (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap E New.Ω)) : E →+* PadicAlgCl ℓ) = σ₀
  · simp only [hσ, ↓reduceIte] at hu; rw [← h hγ hσ u]; exact hu
  · simp [hσ] at hu

/-- **Exact single-embedding Hodge–Tate jump upgrade**: for `r : New.GalRep ℓ E (Fin 2)` good at
`A` and `k ≥ 2`, `OccursIn {0, k - 1}` at `σ₀` implies exact `HasJumpsAtEmb r A σ₀ {0, k - 1}`. -/
theorem carayol_hasJumpsAtEmb_of_occursIn_fin2 {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra E New.Ω]
    {r : New.GalRep ℓ E (Fin 2)} {A : New.ClosurePlace}
    (hgood : New.GaloisRep.IsGoodAt r A) {k : ℕ} (hk : 2 ≤ k) (σ₀ : E →+* ℂ)
    (hocc : New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn
      (fun σ ↦ if σ = σ₀ then carayolJumpPair k else 0)) :
    HasJumpsAtEmb r A σ₀ (carayolJumpPair k) := by
  intro L γ g hγ hσ u
  obtain ⟨-, h0_cnt, hk1_cnt⟩ := carayolJumpPair_distinct_and_count hk
  have h0 : New.Period.jump (New.GaloisRep.decompRep r A) γ 0 ≠ 0 :=
    hocc hγ 0 (by simp [hσ, h0_cnt])
  have hk1 : New.Period.jump (New.GaloisRep.decompRep r A) γ ((k : ℤ) - 1) ≠ 0 :=
    hocc hγ ((k : ℤ) - 1) (by simp [hσ, hk1_cnt])
  have hpcr : New.Period.IsPotentiallyCrystalline (New.GaloisRep.decompRep r A) :=
    (@hgood.2 L).isPotentiallyCrystalline
  exact (hasJumps_carayolJumpPair_of_occurs (by simp) hpcr γ hk h0 hk1 u).symm

/-- **Exact Hodge–Tate jump upgrade**: for any 2-dimensional Galois representation
`r : New.GalRep ℓ E (Fin 2)` that is good (crystalline) at `A` and any weight `k ≥ 2`,
`JumpsRelAt r A OccursIn (fun _ ↦ {0, k - 1})` implies exact
`HasJumpsAt r A (fun _ ↦ {0, k - 1})`. -/
theorem carayol_hasJumpsAt_of_occursIn_fin2 {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra E New.Ω]
    {r : New.GalRep ℓ E (Fin 2)} {A : New.ClosurePlace}
    (hgood : New.GaloisRep.IsGoodAt r A) {k : ℕ} (hk : 2 ≤ k)
    (hocc : New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn
      (fun _ ↦ carayolJumpPair k)) :
    New.GaloisRep.HasJumpsAt r A (fun _ ↦ carayolJumpPair k) := by
  intro L γ g hγ u
  obtain ⟨-, h0_cnt, hk1_cnt⟩ := carayolJumpPair_distinct_and_count hk
  have h0 : New.Period.jump (New.GaloisRep.decompRep r A) γ 0 ≠ 0 :=
    hocc hγ 0 (by simp [h0_cnt])
  have hk1 : New.Period.jump (New.GaloisRep.decompRep r A) γ ((k : ℤ) - 1) ≠ 0 :=
    hocc hγ ((k : ℤ) - 1) (by simp [hk1_cnt])
  have hpcr : New.Period.IsPotentiallyCrystalline (New.GaloisRep.decompRep r A) :=
    (@hgood.2 L).isPotentiallyCrystalline
  have hJ := hasJumps_carayolJumpPair_of_occurs
    (by simp) hpcr γ hk h0 hk1
  exact (hJ u).symm

/-- On any `New.Variety.IsEigenQuotient` `(r, F)` of finitely many crystalline `ℚ_ℓ`-representations
`ρ i`, `New.Period.matrixRep r` is crystalline. -/
theorem carayol_isCrystalline_of_isEigenQuotient {ℓ : ℕ} [New.ThePrime ℓ]
    {Γ ι σ : Type*} [Group Γ] [New.Period.OverGp Γ ℓ] {V : ι → ModuleCat ℚ_[ℓ]}
    {ρ : ∀ i : ι, Representation ℚ_[ℓ] Γ (V i)}
    {T : ∀ i : ι, σ → Module.End ℚ_[ℓ] (V i)} {θ : σ → PadicAlgCl ℓ}
    {N : ℕ} {r : Γ →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient ρ T θ r F)
    (h_crys : ∀ i : ι, New.Period.IsCrystalline (ρ i)) :
    New.Period.IsCrystalline (New.Period.matrixRep r) :=
  h_eig.isCrystalline h_crys

end HodgeTatePinning

end Lib.HilbertGalois.Carayol
