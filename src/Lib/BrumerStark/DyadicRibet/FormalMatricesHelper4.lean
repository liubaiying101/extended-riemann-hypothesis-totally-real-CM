module

public import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper1
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper 4 for `FormalMatrices`: Type-L Determinant Pairing Vanishing

Proves `det_eq_zero_of_typeLPairing`: a matrix whose `c₀`-column is supported on Type-L rows and
pairs proportionally with the corresponding `y_v`-columns has determinant `0` by sign-reversing
involution.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

lemma det_eq_zero_of_typeLPairing {S : Type*} [CommRing S] (sh : MatrixShape)
    (A : Matrix sh.ColIdx sh.ColIdx S) (c₀ : sh.ColIdx)
    (hnonL : ∀ r : sh.ColIdx,
      (∀ p : Σ v : Fin sh.s, Fin (sh.m v), r ≠ sh.rowColEquiv (Sum.inr (Sum.inr p))) →
      A r c₀ = 0)
    (hL : ∀ p : Σ v : Fin sh.s, Fin (sh.m v),
      A (sh.rowColEquiv (Sum.inr (Sum.inr p))) c₀ ≠ 0 →
      Sum.inr p.1 ≠ c₀ ∧
      (∀ r : sh.ColIdx,
        (∀ τ : Fin (sh.m p.1), r ≠ sh.rowColEquiv (Sum.inr (Sum.inr ⟨p.1, τ⟩))) →
        A r (Sum.inr p.1) = 0) ∧
      (∀ τ : Fin (sh.m p.1),
        A (sh.rowColEquiv (Sum.inr (Sum.inr p))) c₀ *
          A (sh.rowColEquiv (Sum.inr (Sum.inr ⟨p.1, τ⟩))) (Sum.inr p.1) =
        A (sh.rowColEquiv (Sum.inr (Sum.inr ⟨p.1, τ⟩))) c₀ *
          A (sh.rowColEquiv (Sum.inr (Sum.inr p))) (Sum.inr p.1))) :
    A.det = 0 := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply]
  let g (π : Equiv.Perm sh.ColIdx) : Equiv.Perm sh.ColIdx :=
    let r₁ := π.symm c₀
    match sh.rowColEquiv.symm r₁ with
    | Sum.inr (Sum.inr p) =>
      let r₂ := π.symm (Sum.inr p.1)
      match sh.rowColEquiv.symm r₂ with
      | Sum.inr (Sum.inr q) =>
        if q.1 = p.1 ∧ r₁ ≠ r₂ ∧
            A r₁ c₀ * A r₂ (Sum.inr p.1) = A r₂ c₀ * A r₁ (Sum.inr p.1)
        then π * Equiv.swap r₁ r₂ else π
      | _ => π
    | _ => π
  refine Finset.sum_involution (fun π _ ↦ g π) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro π _
    let r₁ := π.symm c₀
    rcases h1 : sh.rowColEquiv.symm r₁ with _ | x
    · simp only [g, r₁, h1]
      have hr₁ : A r₁ c₀ = 0 := hnonL r₁ fun p heq ↦ by
        have := congrArg sh.rowColEquiv.symm heq
        rw [Equiv.symm_apply_apply, h1] at this
        cases this
      have hprod : ∏ r : sh.ColIdx, A r (π r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₁) (by simpa [r₁] using hr₁)
      simp [hprod]
    · rcases x with _ | p
      · simp only [g, r₁, h1]
        have hr₁ : A r₁ c₀ = 0 := hnonL r₁ fun p heq ↦ by
          have := congrArg sh.rowColEquiv.symm heq
          rw [Equiv.symm_apply_apply, h1] at this
          cases this
        have hprod : ∏ r : sh.ColIdx, A r (π r) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₁) (by simpa [r₁] using hr₁)
        simp [hprod]
      · let r₂ := π.symm (Sum.inr p.1)
        rcases h2 : sh.rowColEquiv.symm r₂ with _ | y
        · simp only [g, r₁, r₂, h1, h2]
          by_cases hA1 : A r₁ c₀ = 0
          · have hprod : ∏ r : sh.ColIdx, A r (π r) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ r₁) (by simpa [r₁] using hA1)
            simp [hprod]
          · have hr₁_eq : r₁ = sh.rowColEquiv (Sum.inr (Sum.inr p)) :=
              (sh.rowColEquiv.symm_apply_eq.mp h1)
            obtain ⟨_, hcol_v, _⟩ := hL p (hr₁_eq ▸ hA1)
            have hr₂ : A r₂ (Sum.inr p.1) = 0 := hcol_v r₂ fun τ heq ↦ by
              have := congrArg sh.rowColEquiv.symm heq
              rw [Equiv.symm_apply_apply, h2] at this
              cases this
            have hprod : ∏ r : sh.ColIdx, A r (π r) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ r₂) (by simpa [r₂] using hr₂)
            simp [hprod]
        · rcases y with _ | q
          · simp only [g, r₁, r₂, h1, h2]
            by_cases hA1 : A r₁ c₀ = 0
            · have hprod : ∏ r : sh.ColIdx, A r (π r) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ r₁) (by simpa [r₁] using hA1)
              simp [hprod]
            · have hr₁_eq : r₁ = sh.rowColEquiv (Sum.inr (Sum.inr p)) :=
                (sh.rowColEquiv.symm_apply_eq.mp h1)
              obtain ⟨_, hcol_v, _⟩ := hL p (hr₁_eq ▸ hA1)
              have hr₂ : A r₂ (Sum.inr p.1) = 0 := hcol_v r₂ fun τ heq ↦ by
                have := congrArg sh.rowColEquiv.symm heq
                rw [Equiv.symm_apply_apply, h2] at this
                cases this
              have hprod : ∏ r : sh.ColIdx, A r (π r) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ r₂) (by simpa [r₂] using hr₂)
              simp [hprod]
          · by_cases hcond : q.1 = p.1 ∧ r₁ ≠ r₂ ∧
                A r₁ c₀ * A r₂ (Sum.inr p.1) = A r₂ c₀ * A r₁ (Sum.inr p.1)
            · rcases hcond with ⟨hq1, hr₁₂, hpair⟩
              have hg : g π = π * Equiv.swap r₁ r₂ := by
                dsimp only [g]
                rw [h1]
                dsimp only
                rw [h2]
                dsimp only
                split_ifs with hif
                · rfl
                · exact absurd ⟨hq1, hr₁₂, hpair⟩ hif
              have hsign : (Equiv.Perm.sign (g π) : ℤ) = -(Equiv.Perm.sign π : ℤ) := by
                rw [hg, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hr₁₂, Units.val_mul]
                simp
              have hprod_eq : ∏ r : sh.ColIdx, A r (π r) +
                  -(∏ r : sh.ColIdx, A r ((g π) r)) = 0 := by
                have hr₂_mem : r₂ ∈ Finset.univ.erase r₁ :=
                  Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ _⟩
                have split_prod (σ : Equiv.Perm sh.ColIdx) :
                    ∏ r : sh.ColIdx, A r (σ r) =
                      (A r₁ (σ r₁) * A r₂ (σ r₂)) *
                        ∏ r ∈ (Finset.univ.erase r₁).erase r₂, A r (σ r) := by
                  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ A r (σ r)) (Finset.mem_univ r₁),
                    ← Finset.mul_prod_erase (Finset.univ.erase r₁) (fun r ↦ A r (σ r)) hr₂_mem,
                    mul_assoc]
                rw [split_prod π, split_prod (g π)]
                have hrest : ∏ r ∈ (Finset.univ.erase r₁).erase r₂, A r ((g π) r) =
                    ∏ r ∈ (Finset.univ.erase r₁).erase r₂, A r (π r) := by
                  refine Finset.prod_congr rfl fun r hr ↦ ?_
                  have h1' : r ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                  have h2' : r ≠ r₂ := (Finset.mem_erase.mp hr).1
                  rw [hg, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1' h2']
                have hg1 : (g π) r₁ = Sum.inr p.1 := by
                  rw [hg, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
                have hg2 : (g π) r₂ = c₀ := by
                  rw [hg, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.apply_symm_apply]
                rw [hrest, hg1, hg2, show π r₁ = c₀ from Equiv.apply_symm_apply _ _,
                  show π r₂ = Sum.inr p.1 from Equiv.apply_symm_apply _ _,
                  mul_comm (A r₁ (Sum.inr p.1)), hpair]
                ring
              rw [Units.smul_def, Units.smul_def, hsign, neg_smul, ← smul_neg, ← smul_add,
                hprod_eq, smul_zero]
            · have hg : g π = π := by
                dsimp only [g]
                rw [h1]
                dsimp only
                rw [h2]
                dsimp only
                split_ifs with hif
                · exact absurd hif hcond
                · rfl
              have hprod : ∏ r : sh.ColIdx, A r (π r) = 0 := by
                by_contra hp
                have hA : ∀ r, A r (π r) ≠ 0 := fun r hr ↦
                  hp (Finset.prod_eq_zero (Finset.mem_univ r) hr)
                have hr₁_eq : r₁ = sh.rowColEquiv (Sum.inr (Sum.inr p)) :=
                  sh.rowColEquiv.symm_apply_eq.mp h1
                have hr₁_nz : A r₁ c₀ ≠ 0 := by simpa [r₁] using hA r₁
                obtain ⟨hne_c, hcol_v, hpair⟩ := hL p (hr₁_eq ▸ hr₁_nz)
                have hr₂_nz : A r₂ (Sum.inr p.1) ≠ 0 := by simpa [r₂] using hA r₂
                have hr₂_eq : r₂ = sh.rowColEquiv (Sum.inr (Sum.inr q)) :=
                  sh.rowColEquiv.symm_apply_eq.mp h2
                have hq1 : q.1 = p.1 := by
                  by_contra hqne
                  exact hr₂_nz (hcol_v r₂ fun τ heq ↦ by
                    rw [hr₂_eq] at heq
                    have := sh.rowColEquiv.injective heq
                    cases this
                    exact hqne rfl)
                have hτ : q = ⟨p.1, hq1 ▸ q.2⟩ := by
                  rcases q with ⟨v', τ'⟩; dsimp at hq1; subst hq1; rfl
                have hr₁₂ : r₁ ≠ r₂ := fun heq ↦ hne_c ((π.symm.injective heq).symm)
                have hpair' : A r₁ c₀ * A r₂ (Sum.inr p.1) = A r₂ c₀ * A r₁ (Sum.inr p.1) := by
                  simpa [hr₁_eq, hr₂_eq, hτ] using hpair (hq1 ▸ q.2)
                exact hcond ⟨hq1, hr₁₂, hpair'⟩
              simp [hg, hprod]
  · intro π _ hterm
    have hprod : ∏ r : sh.ColIdx, A r (π r) ≠ 0 := fun hp ↦ hterm (by rw [hp, smul_zero])
    have hA : ∀ r, A r (π r) ≠ 0 := fun r hr ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ r) hr)
    let r₁ := π.symm c₀
    have hr₁ : A r₁ c₀ ≠ 0 := by simpa [r₁] using hA r₁
    have hexp : ∃ p, r₁ = sh.rowColEquiv (Sum.inr (Sum.inr p)) := by
      by_contra hno; push Not at hno; exact hr₁ (hnonL r₁ hno)
    rcases hexp with ⟨p, hp⟩
    have h1 : sh.rowColEquiv.symm r₁ = Sum.inr (Sum.inr p) := by
      rw [hp, Equiv.symm_apply_apply]
    obtain ⟨hne_c, hcol_v, hpair⟩ := hL p (hp ▸ hr₁)
    let r₂ := π.symm (Sum.inr p.1)
    have hr₁₂ : r₁ ≠ r₂ := fun heq ↦ hne_c ((π.symm.injective heq).symm)
    have hr₂_nz : A r₂ (Sum.inr p.1) ≠ 0 := by simpa [r₂] using hA r₂
    have hex_tau : ∃ τ : Fin (sh.m p.1), r₂ = sh.rowColEquiv (Sum.inr (Sum.inr ⟨p.1, τ⟩)) := by
      by_contra hno; push Not at hno; exact hr₂_nz (hcol_v r₂ hno)
    rcases hex_tau with ⟨τ, hτ⟩
    have h2 : sh.rowColEquiv.symm r₂ = Sum.inr (Sum.inr ⟨p.1, τ⟩) := by
      rw [hτ, Equiv.symm_apply_apply]
    have hpair' : A r₁ c₀ * A r₂ (Sum.inr p.1) = A r₂ c₀ * A r₁ (Sum.inr p.1) := by
      simpa [hp, hτ] using hpair τ
    have hg : g π = π * Equiv.swap r₁ r₂ := by
      dsimp only [g]
      rw [h1]
      dsimp only
      rw [h2]
      dsimp only
      split_ifs with hif
      · rfl
      · exact absurd ⟨rfl, hr₁₂, hpair'⟩ hif
    intro hfix
    have hswap : Equiv.swap r₁ r₂ = 1 :=
      mul_left_cancel (a := π) (by simpa [hg] using hfix)
    have : r₂ = r₁ := by
      simpa using congrArg (fun σ : Equiv.Perm sh.ColIdx ↦ σ r₁) hswap
    exact hr₁₂ this.symm
  · intro π _
    let r₁ := π.symm c₀
    rcases h1 : sh.rowColEquiv.symm r₁ with _ | x
    · simp [g, r₁, h1]
    · rcases x with _ | p
      · simp [g, r₁, h1]
      · let r₂ := π.symm (Sum.inr p.1)
        rcases h2 : sh.rowColEquiv.symm r₂ with _ | y
        · simp [g, r₁, r₂, h1, h2]
        · rcases y with _ | q
          · simp [g, r₁, r₂, h1, h2]
          · by_cases hcond : q.1 = p.1 ∧ r₁ ≠ r₂ ∧
                A r₁ c₀ * A r₂ (Sum.inr p.1) = A r₂ c₀ * A r₁ (Sum.inr p.1)
            · rcases hcond with ⟨hq1, hr₁₂, hpair⟩
              have hg : g π = π * Equiv.swap r₁ r₂ := by
                dsimp only [g]
                rw [h1]
                dsimp only
                rw [h2]
                dsimp only
                split_ifs with hif
                · rfl
                · exact absurd ⟨hq1, hr₁₂, hpair⟩ hif
              have hr₁' : (g π).symm c₀ = r₂ := by
                rw [hg, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
                exact (Equiv.apply_symm_apply π c₀).symm
              have hr₂' : (g π).symm (Sum.inr q.1) = r₁ := by
                rw [hg, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hq1]
                exact (Equiv.apply_symm_apply π (Sum.inr p.1)).symm
              have hpair2 : A r₂ c₀ * A r₁ (Sum.inr q.1) = A r₁ c₀ * A r₂ (Sum.inr q.1) := by
                rw [hq1]; exact hpair.symm
              have hg2 : g (g π) = (g π) * Equiv.swap r₂ r₁ := by
                dsimp only [g]
                rw [hr₁', h2]
                dsimp only
                rw [hr₂', h1]
                dsimp only
                split_ifs with hif
                · rfl
                · exact absurd ⟨hq1.symm, hr₁₂.symm, hpair2⟩ hif
              rw [hg2, hg, mul_assoc, Equiv.swap_comm r₂ r₁, Equiv.swap_mul_self, mul_one]
            · have hg : g π = π := by
                dsimp only [g]
                rw [h1]
                dsimp only
                rw [h2]
                dsimp only
                split_ifs with hif
                · exact absurd hif hcond
                · rfl
              rw [hg, hg]

section Lemma77EntryHelpers

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
variable (nu : Fin sh.r → R₀)
variable (coeff : Fin (sh.k + sh.s) → Fin sh.r → R₀)
variable (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀)
variable {S : Type} [CommRing S] (π₁ π₂ : hRPoly sh R₀ →+* S)

lemma lemma77_hBForm
    (hπ₁_J' : ∀ z ∈ hIdealJ' sh R₀ nu coeff x, π₁ z = 0)
    (v : Fin sh.s) (σ τ : Fin (sh.m v)) :
    π₁ (hFB sh R₀ (sh.colL ⟨v, σ⟩)) * π₁ (hFB' sh R₀ x ⟨v, τ⟩) =
      π₁ (hFB sh R₀ (sh.colL ⟨v, τ⟩)) * π₁ (hFB' sh R₀ x ⟨v, σ⟩) := by
  by_cases hst : σ = τ
  · subst hst; rfl
  · have hmem : hBForm sh R₀ x v σ τ ∈ hIdealJ' sh R₀ nu coeff x :=
      Ideal.mem_sup_right (Submodule.mem_iSup_of_mem v
        (Ideal.subset_span ⟨σ, τ, hst, rfl⟩))
    have hz := hπ₁_J' _ hmem
    rw [hBForm, ringHom_map_sub π₁, ringHom_map_mul π₁, ringHom_map_mul π₁] at hz
    exact sub_eq_zero.mp hz

lemma lemma77_hD2_inl (u : S)
    (hπ_ofR0 : ∀ c : R₀, π₂ (hOfR0 sh R₀ c) = π₁ (hOfR0 sh R₀ c))
    (hπ₂_fA : ∀ i : Fin sh.r, π₂ (hFA sh R₀ i) = π₁ (hFA sh R₀ i) - u * π₁ (hFB sh R₀ i))
    (hπ₂_fD : ∀ i : Fin sh.r, π₂ (hFD sh R₀ i) = π₁ (hFD sh R₀ i) + u * π₁ (hFB sh R₀ i))
    (u0 : Fin (sh.k + sh.s)) (l : Fin sh.r) :
    ((hMatD'Form sh R₀ nu coeff x).map π₂) (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) =
      match sh.rowKind u0 with
      | none => ((hMatD'Form sh R₀ nu coeff x).map π₁) (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l)
      | some (i, j) =>
        ((hMatD'Form sh R₀ nu coeff x).map π₁) (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) +
          (if l = j then u * π₁ (hFB sh R₀ i) else 0) -
          (if l = i then u * π₁ (hFB sh R₀ j) else 0) := by
  simp only [Matrix.map_apply, hMatD'Form, Matrix.of_apply, Equiv.symm_apply_apply]
  cases sh.rowKind u0 with
  | none => exact hπ_ofR0 _
  | some ij =>
    rcases ij with ⟨i, j⟩
    simp only [ringHom_map_sub π₁, ringHom_map_sub π₂, apply_ite π₁, apply_ite π₂,
      ringHom_map_add π₁, ringHom_map_add π₂, map_zero, hπ₂_fA, hπ₂_fD,
      hFCoeff, hFNu, hπ_ofR0]
    by_cases hij : i = j
    · subst hij
      by_cases hl : l = i <;> simp only [hl, ↓reduceIte, sub_zero, add_zero]; ring
    · have hji : j ≠ i := Ne.symm hij
      by_cases hj : l = j <;> by_cases hi : l = i <;>
        simp only [hj, hi, hij, hji, ↓reduceIte, sub_zero, add_zero] <;> ring

end Lemma77EntryHelpers

end Lib.BrumerStark.DyadicRibet.FormalMatricesHelper
