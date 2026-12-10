module

public import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper3
import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper4
import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper5
import Mathlib.Tactic.Lemma

/-!
# Helper 6 for `FormalMatrices`: Row- and Column-Replacement Inductions for Lemma 7.7

Proves `lemma77_step1` (replacing the `k + s` Type-I/II rows from `D₁` to `D₂`) and
`lemma77_step2` (replacing the `s` `y_v`-columns from `D₁` to `D₂`).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

section Lemma77Inductions

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
variable (nu : Fin sh.r → R₀)
variable (coeff : Fin (sh.k + sh.s) → Fin sh.r → R₀)
variable (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀)
variable {S : Type} [CommRing S] (π₁ π₂ : hRPoly sh R₀ →+* S)

lemma lemma77_step1 (u : S)
    (hπ₁_J' : ∀ z ∈ hIdealJ' sh R₀ nu coeff x, π₁ z = 0)
    (hπ_ofR0 : ∀ c : R₀, π₂ (hOfR0 sh R₀ c) = π₁ (hOfR0 sh R₀ c))
    (hπ₂_fA : ∀ i : Fin sh.r, π₂ (hFA sh R₀ i) = π₁ (hFA sh R₀ i) - u * π₁ (hFB sh R₀ i))
    (hπ₂_fD : ∀ i : Fin sh.r, π₂ (hFD sh R₀ i) = π₁ (hFD sh R₀ i) + u * π₁ (hFB sh R₀ i)) :
    ∀ n : ℕ, n ≤ sh.k + sh.s →
      (lemma77E sh R₀ nu coeff x π₁ π₂ (fun u0 ↦ decide (u0.1 < n)) (fun _ ↦ false)).det =
        ((hMatD'Form sh R₀ nu coeff x).map π₁).det := by
  classical
  intro n hn
  induction n with
  | zero =>
    simpa using congrArg Matrix.det (lemma77_hE_ff sh R₀ nu coeff x π₁ π₂)
  | succ m ih =>
    have hm : m < sh.k + sh.s := hn
    have ih' := ih (Nat.le_of_lt hm)
    let u₀ : Fin (sh.k + sh.s) := ⟨m, hm⟩
    let w₀ : sh.ColIdx := sh.rowColEquiv (Sum.inl u₀)
    let M := lemma77E sh R₀ nu coeff x π₁ π₂ (fun u0 ↦ decide (u0.1 < m)) (fun _ ↦ false)
    let M' := lemma77E sh R₀ nu coeff x π₁ π₂ (fun u0 ↦ decide (u0.1 < m + 1)) (fun _ ↦ false)
    change M'.det = ((hMatD'Form sh R₀ nu coeff x).map π₁).det
    rw [← ih']
    cases hk : sh.rowKind u₀ with
    | none =>
      have hEq : M' = M := by
        ext rIdx cIdx
        by_cases hr : rIdx = w₀
        · subst hr
          cases cIdx with
          | inl l =>
            have hstep := lemma77_hD2_inl sh R₀ nu coeff x π₁ π₂ u hπ_ofR0 hπ₂_fA hπ₂_fD u₀ l
            rw [hk] at hstep
            simpa [M', M, lemma77E, u₀, w₀] using hstep
          | inr v => simp [M', M, lemma77E, w₀]
        · have hne : ∀ u1, sh.rowColEquiv.symm rIdx = Sum.inl u1 →
              decide (u1.1 < m + 1) = decide (u1.1 < m) := by
            intro u1 hu1
            have hne_u : u1 ≠ u₀ := fun heq ↦ hr (by
              rw [sh.rowColEquiv.symm_apply_eq.mp hu1, heq])
            have hne_val : u1.1 ≠ m := fun heq ↦ hne_u (Fin.ext heq)
            congr 1; exact propext (Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left hne_val))
          dsimp [M', M, lemma77E]
          cases hrc : sh.rowColEquiv.symm rIdx with
          | inl u1 =>
            dsimp only
            cases cIdx with
            | inl l => simp only [hne u1 hrc]
            | inr v => rfl
          | inr y => cases y <;> cases cIdx <;> rfl
      rw [hEq]
    | some ij =>
      rcases ij with ⟨i, j⟩
      by_cases hij : i = j
      · subst hij
        have hEq : M' = M := by
          ext rIdx cIdx
          by_cases hr : rIdx = w₀
          · subst hr
            cases cIdx with
            | inl l =>
              have hstep := lemma77_hD2_inl sh R₀ nu coeff x π₁ π₂ u hπ_ofR0 hπ₂_fA hπ₂_fD u₀ l
              rw [hk] at hstep
              have hstep' : ((hMatD'Form sh R₀ nu coeff x).map π₂)
                  (sh.rowColEquiv (Sum.inl u₀)) (Sum.inl l) =
                  ((hMatD'Form sh R₀ nu coeff x).map π₁)
                    (sh.rowColEquiv (Sum.inl u₀)) (Sum.inl l) := by
                rw [hstep]; dsimp only; split_ifs <;> ring
              simpa [M', M, lemma77E, u₀, w₀] using hstep'
            | inr v => simp [M', M, lemma77E, w₀]
          · dsimp [M', M, lemma77E]
            cases hrc : sh.rowColEquiv.symm rIdx with
            | inl u1 =>
              dsimp only
              cases cIdx with
              | inl l =>
                have hne_u : u1 ≠ u₀ := fun heq ↦ hr (by
                  rw [sh.rowColEquiv.symm_apply_eq.mp hrc, heq])
                have hne_val : u1.1 ≠ m := fun heq ↦ hne_u (Fin.ext heq)
                have hdec : decide (u1.1 < m + 1) = decide (u1.1 < m) := by
                  congr 1; exact propext (Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left hne_val))
                simp only [hdec]
              | inr v => rfl
            | inr y => cases y <;> cases cIdx <;> rfl
        rw [hEq]
      · have hrow : M' = M.updateRow w₀ (fun c ↦ M w₀ c +
            ((u * π₁ (hFB sh R₀ i)) • (Pi.single (Sum.inl j) (1 : S) : sh.ColIdx → S) c +
              (-(u * π₁ (hFB sh R₀ j))) • (Pi.single (Sum.inl i) (1 : S) : sh.ColIdx → S) c)) := by
          ext rIdx cIdx
          by_cases hr : rIdx = w₀
          · subst hr
            rw [Matrix.updateRow_self]
            cases cIdx with
            | inl l =>
              simp only [M', M, lemma77E, w₀, Matrix.of_apply, Equiv.symm_apply_apply]
              have h1 : decide (u₀.1 < m) = false := decide_eq_false (Nat.lt_irrefl m)
              have h2 : decide (u₀.1 < m + 1) = true := decide_eq_true (Nat.lt_add_one m)
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte,
                lemma77_hD2_inl sh R₀ nu coeff x π₁ π₂ u hπ_ofR0 hπ₂_fA hπ₂_fD, hk,
                Pi.single_apply, Sum.inl.injEq, smul_eq_mul]
              rcases eq_or_ne l j with rfl | hlj <;> rcases eq_or_ne l i with rfl | hli
              · simp
              · simp [hli]
              · simp [hlj]; ring
              · simp [hlj, hli]
            | inr v =>
              simp only [M', M, lemma77E, w₀, Matrix.of_apply, Equiv.symm_apply_apply]
              rw [Pi.single_eq_of_ne (by simp), Pi.single_eq_of_ne (by simp)]
              simp
          · rw [Matrix.updateRow_ne hr]
            dsimp [M', M, lemma77E]
            cases hrc : sh.rowColEquiv.symm rIdx with
            | inl u1 =>
              dsimp only
              cases cIdx with
              | inl l =>
                have hne_u : u1 ≠ u₀ := fun heq ↦ hr (by
                  rw [sh.rowColEquiv.symm_apply_eq.mp hrc, heq])
                have hne_val : u1.1 ≠ m := fun heq ↦ hne_u (Fin.ext heq)
                have hdec : decide (u1.1 < m + 1) = decide (u1.1 < m) := by
                  congr 1; exact propext (Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left hne_val))
                simp only [hdec]
              | inr v => rfl
            | inr y => cases y <;> cases cIdx <;> rfl
        let K := M.updateRow w₀ (Pi.single (Sum.inl j) (1 : S))
        let L := M.updateRow w₀ (Pi.single (Sum.inl i) (1 : S))
        have hdet_split : M'.det = M.det + u * (π₁ (hFB sh R₀ i) * K.det - π₁ (hFB sh R₀ j) * L.det) := by
          rw [hrow, show (fun c ↦ M w₀ c +
                ((u * π₁ (hFB sh R₀ i)) • (Pi.single (Sum.inl j) (1 : S) : sh.ColIdx → S) c +
                  (-(u * π₁ (hFB sh R₀ j))) • (Pi.single (Sum.inl i) (1 : S) : sh.ColIdx → S) c)) =
                M w₀ + ((u * π₁ (hFB sh R₀ i)) • (Pi.single (Sum.inl j) (1 : S) : sh.ColIdx → S) +
                  (-(u * π₁ (hFB sh R₀ j))) • (Pi.single (Sum.inl i) (1 : S) : sh.ColIdx → S)) from rfl,
            Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
            Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
          change M.det + ((u * π₁ (hFB sh R₀ i)) * K.det + (-(u * π₁ (hFB sh R₀ j))) * L.det) = _
          ring
        have hw₀ : ∀ p : Σ v : Fin sh.s, Fin (sh.m v),
            w₀ ≠ sh.rowColEquiv (Sum.inr (Sum.inr p)) := fun p h ↦ by
          have := sh.rowColEquiv.injective h; cases this
        have hpair := lemma77_step1_pair sh R₀ nu coeff x π₁ π₂ u
          hπ₁_J' hπ_ofR0 hπ₂_fA hπ₂_fD m w₀ hw₀ hij
        rw [hdet_split, hpair, mul_zero, add_zero]

lemma lemma77_step2 (u : S)
    (hπ₁_J' : ∀ z ∈ hIdealJ' sh R₀ nu coeff x, π₁ z = 0)
    (hπ_ofR0 : ∀ c : R₀, π₂ (hOfR0 sh R₀ c) = π₁ (hOfR0 sh R₀ c))
    (hπ₂_fA : ∀ i : Fin sh.r, π₂ (hFA sh R₀ i) = π₁ (hFA sh R₀ i) - u * π₁ (hFB sh R₀ i))
    (hπ₂_fD : ∀ i : Fin sh.r, π₂ (hFD sh R₀ i) = π₁ (hFD sh R₀ i) + u * π₁ (hFB sh R₀ i))
    (hπ₂_fB' : ∀ p : Σ v : Fin sh.s, Fin (sh.m v),
      π₂ (hFB' sh R₀ x p) = π₁ (hFB' sh R₀ x p) + u * π₁ (hFB sh R₀ (sh.colL p))) :
    ∀ n : ℕ, n ≤ sh.s →
      (lemma77E sh R₀ nu coeff x π₁ π₂ (fun _ ↦ true) (fun v ↦ decide (v.1 < n))).det =
        (lemma77E sh R₀ nu coeff x π₁ π₂ (fun _ ↦ true) (fun _ ↦ false)).det := by
  classical
  let β : Fin sh.r → S := fun l ↦ π₁ (hFB sh R₀ l)
  intro n hn
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m < sh.s := hn
    have ih' := ih (Nat.le_of_lt hm)
    let v₀ : Fin sh.s := ⟨m, hm⟩
    let M := lemma77E sh R₀ nu coeff x π₁ π₂ (fun _ ↦ true) (fun v ↦ decide (v.1 < m))
    let M' := lemma77E sh R₀ nu coeff x π₁ π₂ (fun _ ↦ true) (fun v ↦ decide (v.1 < m + 1))
    change M'.det = _
    rw [← ih']
    have hcol_add : M'.det =
        (M'.updateCol (Sum.inr v₀)
          (fun r ↦ M' r (Sum.inr v₀) +
            ∑ l : Fin sh.r, (-u * β l) * M' r (Sum.inl l))).det :=
      (det_updateCol_add_sum M' (Sum.inr v₀) Finset.univ (fun l ↦ -u * β l) Sum.inl
        (fun l _ ↦ by simp)).symm
    let col_diff : sh.ColIdx → S := fun r ↦
      match sh.rowColEquiv.symm r with
      | Sum.inr (Sum.inr p) => if p.1 = v₀ then 0 else -u * β (sh.colL p)
      | _ => 0
    have hM'_eq : M'.updateCol (Sum.inr v₀)
        (fun r ↦ M' r (Sum.inr v₀) + ∑ l : Fin sh.r, (-u * β l) * M' r (Sum.inl l)) =
        M.updateCol (Sum.inr v₀) (fun r ↦ M r (Sum.inr v₀) + col_diff r) := by
      ext r c
      by_cases hc : c = Sum.inr v₀
      · subst hc
        rw [Matrix.updateCol_self, Matrix.updateCol_self]
        have hsum_neg : ∑ l : Fin sh.r, (-u * β l) * M' r (Sum.inl l) =
            -u * ∑ l : Fin sh.r, β l * M' r (Sum.inl l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hsum_neg,
          lemma77_hE_rowSum sh R₀ nu coeff x π₁ π₂ u hπ₁_J' hπ_ofR0 hπ₂_fA hπ₂_fD]
        cases hrc : sh.rowColEquiv.symm r with
        | inl _ => simp [M', M, lemma77E, hrc, col_diff]
        | inr y =>
          cases y with
          | inl _ => simp [M', M, lemma77E, hrc, col_diff]
          | inr p =>
            by_cases hp : p.1 = v₀
            · rcases p with ⟨v', σ'⟩; dsimp at hp; subst hp
              simp [M', M, lemma77E, hrc, col_diff, v₀, hMatD'Form, hπ₂_fB', β]
            · have hv0' : v₀ ≠ p.1 := Ne.symm hp
              simp [M', M, lemma77E, hrc, col_diff, hp, hv0', hMatD'Form, map_zero, β]
      · rw [Matrix.updateCol_ne hc, Matrix.updateCol_ne hc]
        dsimp [M', M, lemma77E]
        cases hrc : sh.rowColEquiv.symm r with
        | inl _ => cases c <;> rfl
        | inr y =>
          cases y with
          | inl _ => cases c <;> rfl
          | inr p =>
            cases c with
            | inl _ => rfl
            | inr v =>
              have hne_v : v ≠ v₀ := fun heq ↦ hc (congrArg Sum.inr heq)
              have hne_val : v.1 ≠ m := fun heq ↦ hne_v (Fin.ext heq)
              have hdec : decide (v.1 < m + 1) = decide (v.1 < m) := by
                congr 1; exact propext (Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left hne_val))
              dsimp only
              simp only [hdec]
    have hD_det : (M.updateCol (Sum.inr v₀) col_diff).det = 0 := by
      refine det_eq_zero_of_typeLPairing sh (M.updateCol (Sum.inr v₀) col_diff) (Sum.inr v₀) ?_ ?_
      · intro r hr
        simp only [Matrix.updateCol_self, col_diff]
        cases hrc : sh.rowColEquiv.symm r with
        | inl _ => rfl
        | inr y =>
          cases y with
          | inl _ => rfl
          | inr p => exact absurd (sh.rowColEquiv.symm_apply_eq.mp hrc) (hr p)
      · intro p hnz
        have hp_ne : p.1 ≠ v₀ := fun heq ↦ hnz (by
          dsimp only [col_diff]
          rw [Matrix.updateCol_self, Equiv.symm_apply_apply]
          simp [heq])
        refine ⟨by simp [hp_ne], ?_, ?_⟩
        · intro r hr
          rw [Matrix.updateCol_ne (by simp [hp_ne])]
          dsimp [M, lemma77E]
          cases hrc : sh.rowColEquiv.symm r with
          | inl _ => rfl
          | inr y =>
            cases y with
            | inl _ =>
              change π₁ (hMatD'Form sh R₀ nu coeff x r (Sum.inr p.1)) = 0
              simp [hMatD'Form, hrc, map_zero]
            | inr q =>
              have hne_q : q.1 ≠ p.1 := by
                intro heq
                rcases q with ⟨v', τ'⟩; dsimp at heq; subst heq
                exact absurd (sh.rowColEquiv.symm_apply_eq.mp hrc) (hr τ')
              change (if decide (p.1.1 < m) then
                  ((hMatD'Form sh R₀ nu coeff x).map π₂) r (Sum.inr p.1)
                else ((hMatD'Form sh R₀ nu coeff x).map π₁) r (Sum.inr p.1)) = 0
              split_ifs <;> simp [hMatD'Form, hrc, hne_q.symm, map_zero]
        · intro τ
          let r₁ := sh.rowColEquiv (Sum.inr (Sum.inr p))
          let r₂ := sh.rowColEquiv (Sum.inr (Sum.inr ⟨p.1, τ⟩))
          have hc₁ : (M.updateCol (Sum.inr v₀) col_diff) r₁ (Sum.inr v₀) = -u * β (sh.colL p) := by
            simp [Matrix.updateCol_self, col_diff, r₁, hp_ne]
          have hc₂ : (M.updateCol (Sum.inr v₀) col_diff) r₂ (Sum.inr v₀) =
              -u * β (sh.colL ⟨p.1, τ⟩) := by
            simp [Matrix.updateCol_self, col_diff, r₂, hp_ne]
          have hv₁ : (M.updateCol (Sum.inr v₀) col_diff) r₁ (Sum.inr p.1) =
              π₁ (hFB' sh R₀ x p) + (if p.1.1 < m then u * β (sh.colL p) else 0) := by
            rw [Matrix.updateCol_ne (by simp [hp_ne])]
            dsimp [M, lemma77E]
            by_cases hm1 : p.1.1 < m <;>
              simp [hm1, hMatD'Form, r₁, hπ₂_fB', β]
          have hv₂ : (M.updateCol (Sum.inr v₀) col_diff) r₂ (Sum.inr p.1) =
              π₁ (hFB' sh R₀ x ⟨p.1, τ⟩) +
                (if p.1.1 < m then u * β (sh.colL ⟨p.1, τ⟩) else 0) := by
            rw [Matrix.updateCol_ne (by simp [hp_ne])]
            dsimp [M, lemma77E]
            by_cases hm1 : p.1.1 < m <;>
              simp [hm1, hMatD'Form, r₂, hπ₂_fB', β]
          rw [hc₁, hc₂, hv₁, hv₂]
          rcases p with ⟨v, σ⟩
          have hbf : β (sh.colL ⟨v, σ⟩) * π₁ (hFB' sh R₀ x ⟨v, τ⟩) =
              β (sh.colL ⟨v, τ⟩) * π₁ (hFB' sh R₀ x ⟨v, σ⟩) :=
            lemma77_hBForm sh R₀ nu coeff x π₁ hπ₁_J' v σ τ
          split_ifs
          · calc
              (-u * β (sh.colL ⟨v, σ⟩)) * (π₁ (hFB' sh R₀ x ⟨v, τ⟩) + u * β (sh.colL ⟨v, τ⟩))
                = -u * (β (sh.colL ⟨v, σ⟩) * π₁ (hFB' sh R₀ x ⟨v, τ⟩)) -
                    u * u * (β (sh.colL ⟨v, σ⟩) * β (sh.colL ⟨v, τ⟩)) := by ring
              _ = -u * (β (sh.colL ⟨v, τ⟩) * π₁ (hFB' sh R₀ x ⟨v, σ⟩)) -
                    u * u * (β (sh.colL ⟨v, σ⟩) * β (sh.colL ⟨v, τ⟩)) := by rw [hbf]
              _ = (-u * β (sh.colL ⟨v, τ⟩)) *
                    (π₁ (hFB' sh R₀ x ⟨v, σ⟩) + u * β (sh.colL ⟨v, σ⟩)) := by ring
          · calc
              (-u * β (sh.colL ⟨v, σ⟩)) * (π₁ (hFB' sh R₀ x ⟨v, τ⟩) + 0)
                = -u * (β (sh.colL ⟨v, σ⟩) * π₁ (hFB' sh R₀ x ⟨v, τ⟩)) := by ring
              _ = -u * (β (sh.colL ⟨v, τ⟩) * π₁ (hFB' sh R₀ x ⟨v, σ⟩)) := by rw [hbf]
              _ = (-u * β (sh.colL ⟨v, τ⟩)) * (π₁ (hFB' sh R₀ x ⟨v, σ⟩) + 0) := by ring
    rw [hcol_add, hM'_eq]
    rw [show (fun r ↦ M r (Sum.inr v₀) + col_diff r) = (fun r ↦ M r (Sum.inr v₀)) + col_diff from rfl,
      Matrix.det_updateCol_add, Matrix.updateCol_eq_self, hD_det, add_zero]

end Lemma77Inductions

end Lib.BrumerStark.DyadicRibet.FormalMatricesHelper
