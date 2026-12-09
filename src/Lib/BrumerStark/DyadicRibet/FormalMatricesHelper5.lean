module

public import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper3
import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper4
import Mathlib.Tactic.Lemma

/-!
# Helper 5 for `FormalMatrices`: Row-Sum Identities and Type-II Pairing Step for Lemma 7.7

Proves `lemma77_hBForm`, `lemma77_hD1_rowSum`, `lemma77_hD2_inl`, `lemma77_hE_rowSum`, and
`lemma77_step1_pair` for the induction over Type-I/II rows in Lemma 7.7.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

section Lemma77RowSums

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
variable (nu : Fin sh.r → R₀)
variable (coeff : Fin (sh.k + sh.s) → Fin sh.r → R₀)
variable (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀)
variable {S : Type} [CommRing S] (π₁ π₂ : hRPoly sh R₀ →+* S)

lemma lemma77_hD1_rowSum
    (hπ₁_J' : ∀ z ∈ hIdealJ' sh R₀ nu coeff x, π₁ z = 0)
    (u0 : Fin (sh.k + sh.s)) :
    ∑ l : Fin sh.r, π₁ (hFB sh R₀ l) *
      ((hMatD'Form sh R₀ nu coeff x).map π₁) (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) = 0 := by
  have hL : π₁ (hLForm sh R₀ nu coeff u0) = 0 :=
    hπ₁_J' _ (Ideal.mem_sup_left (Ideal.subset_span ⟨u0, rfl⟩))
  rw [hLForm, hRelMatForm] at hL
  cases hk : sh.rowKind u0 with
  | none =>
    rw [hk] at hL
    have hsum : ∑ l : Fin sh.r, π₁ (hFB sh R₀ l) *
        ((hMatD'Form sh R₀ nu coeff x).map π₁) (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) =
        π₁ (∑ l : Fin sh.r, hFCoeff sh R₀ coeff u0 l * hFB sh R₀ l) := by
      rw [ringHom_map_sum π₁]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Matrix.map_apply, hMatD'Form, Matrix.of_apply,
        Equiv.symm_apply_apply, hk, ringHom_map_mul π₁]
      rw [mul_comm]
    rw [hsum]
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hFRho,
      RationalGL2.coordMat, RationalGL2.matB, Matrix.of_apply, Matrix.map_apply,
      hFB] using hL
  | some ij =>
    rw [hk] at hL
    rcases ij with ⟨i, j⟩
    have hsum : ∑ l : Fin sh.r, π₁ (hFB sh R₀ l) *
        ((hMatD'Form sh R₀ nu coeff x).map π₁) (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) =
        -π₁ ((((hFRho sh R₀ i + hFNu sh R₀ nu i • (1 : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀))) *
          hFRho sh R₀ j - ∑ l : Fin sh.r, hFCoeff sh R₀ coeff u0 l • hFRho sh R₀ l) 0 1)) := by
      have hL_eq : π₁ ((((hFRho sh R₀ i + hFNu sh R₀ nu i •
          (1 : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀))) *
          hFRho sh R₀ j - ∑ l : Fin sh.r, hFCoeff sh R₀ coeff u0 l • hFRho sh R₀ l) 0 1)) =
          (π₁ (hFA sh R₀ i) + π₁ (hFNu sh R₀ nu i)) * π₁ (hFB sh R₀ j) +
            π₁ (hFB sh R₀ i) * π₁ (hFD sh R₀ j) -
            ∑ l : Fin sh.r, π₁ (hFCoeff sh R₀ coeff u0 l) * π₁ (hFB sh R₀ l) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.sum_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul,
          mul_one, mul_zero, add_zero, zero_ne_one, ↓reduceIte, ringHom_map_sub π₁,
          ringHom_map_add π₁, ringHom_map_mul π₁, ringHom_map_sum π₁]
        rfl
      rw [hL_eq]
      have hsub : ∑ l : Fin sh.r, π₁ (hFB sh R₀ l) *
          ((hMatD'Form sh R₀ nu coeff x).map π₁) (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) =
          ∑ l : Fin sh.r, (π₁ (hFB sh R₀ l) * π₁ (hFCoeff sh R₀ coeff u0 l) -
            (if l = j then π₁ (hFB sh R₀ l) * (π₁ (hFA sh R₀ i) + π₁ (hFNu sh R₀ nu i)) else 0) -
            (if l = i then π₁ (hFB sh R₀ l) * π₁ (hFD sh R₀ j) else 0)) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Matrix.map_apply, hMatD'Form, Matrix.of_apply, Equiv.symm_apply_apply,
          hk, ringHom_map_sub π₁, apply_ite π₁, ringHom_map_add π₁, map_zero]
        split_ifs <;> ring
      rw [hsub, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' Finset.univ j _, Finset.sum_ite_eq' Finset.univ i _]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hcomm : ∑ l : Fin sh.r, π₁ (hFB sh R₀ l) * π₁ (hFCoeff sh R₀ coeff u0 l) =
          ∑ l : Fin sh.r, π₁ (hFCoeff sh R₀ coeff u0 l) * π₁ (hFB sh R₀ l) :=
        Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      rw [hcomm]; ring
    rw [hsum, hL, neg_zero]

lemma lemma77_hE_rowSum (u : S)
    (hπ₁_J' : ∀ z ∈ hIdealJ' sh R₀ nu coeff x, π₁ z = 0)
    (hπ_ofR0 : ∀ c : R₀, π₂ (hOfR0 sh R₀ c) = π₁ (hOfR0 sh R₀ c))
    (hπ₂_fA : ∀ i : Fin sh.r, π₂ (hFA sh R₀ i) = π₁ (hFA sh R₀ i) - u * π₁ (hFB sh R₀ i))
    (hπ₂_fD : ∀ i : Fin sh.r, π₂ (hFD sh R₀ i) = π₁ (hFD sh R₀ i) + u * π₁ (hFB sh R₀ i))
    (U : Fin (sh.k + sh.s) → Bool) (V : Fin sh.s → Bool) (r : sh.ColIdx) :
    ∑ l : Fin sh.r, π₁ (hFB sh R₀ l) *
        lemma77E sh R₀ nu coeff x π₁ π₂ U V r (Sum.inl l) =
      match sh.rowColEquiv.symm r with
      | Sum.inr (Sum.inr p) => π₁ (hFB sh R₀ (sh.colL p))
      | _ => 0 := by
  let β : Fin sh.r → S := fun l ↦ π₁ (hFB sh R₀ l)
  cases hrc : sh.rowColEquiv.symm r with
  | inl u0 =>
    have hr : r = sh.rowColEquiv (Sum.inl u0) := sh.rowColEquiv.symm_apply_eq.mp hrc
    subst hr
    by_cases hU : U u0 = true
    · cases hk : sh.rowKind u0 with
      | none =>
        have hstep : ∑ l : Fin sh.r, π₁ (hFB sh R₀ l) *
            lemma77E sh R₀ nu coeff x π₁ π₂ U V (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) =
            ∑ l : Fin sh.r, π₁ (hFB sh R₀ l) *
              ((hMatD'Form sh R₀ nu coeff x).map π₁) (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp only [lemma77E]
          rw [Matrix.of_apply, Equiv.symm_apply_apply]
          dsimp only
          simp only [hU, ↓reduceIte,
            lemma77_hD2_inl sh R₀ nu coeff x π₁ π₂ u hπ_ofR0 hπ₂_fA hπ₂_fD, hk]
        rw [hstep]
        exact lemma77_hD1_rowSum sh R₀ nu coeff x π₁ hπ₁_J' u0
      | some ij =>
        rcases ij with ⟨i, j⟩
        have hstep : ∑ l : Fin sh.r, β l *
            lemma77E sh R₀ nu coeff x π₁ π₂ U V (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) =
            ∑ l : Fin sh.r, (β l * ((hMatD'Form sh R₀ nu coeff x).map π₁)
                (sh.rowColEquiv (Sum.inl u0)) (Sum.inl l) +
              (if l = j then β l * (u * β i) else 0) -
              (if l = i then β l * (u * β j) else 0)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp only [lemma77E]
          rw [Matrix.of_apply, Equiv.symm_apply_apply]
          dsimp only
          simp only [hU, ↓reduceIte,
            lemma77_hD2_inl sh R₀ nu coeff x π₁ π₂ u hπ_ofR0 hπ₂_fA hπ₂_fD, hk]
          split_ifs <;> ring
        rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          lemma77_hD1_rowSum sh R₀ nu coeff x π₁ hπ₁_J' u0,
          Finset.sum_ite_eq' Finset.univ j _, Finset.sum_ite_eq' Finset.univ i _]
        simp only [Finset.mem_univ, ↓reduceIte]; ring
    · simpa [lemma77E, hU] using lemma77_hD1_rowSum sh R₀ nu coeff x π₁ hπ₁_J' u0
  | inr y =>
    cases y with
    | inl τ =>
      have hB0 : β (sh.colB0 τ) = 0 := by
        simp only [β, fB_eq_zero_of_mem_B0 sh R₀
          (Finset.mem_image_of_mem sh.colB0 (Finset.mem_univ τ)), map_zero]
      have hsum : ∑ l : Fin sh.r, β l * lemma77E sh R₀ nu coeff x π₁ π₂ U V r (Sum.inl l) =
          ∑ l : Fin sh.r, if l = sh.colB0 τ then β l else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [lemma77E, Matrix.map_apply, hMatD'Form, Matrix.of_apply, hrc]
        split_ifs <;> simp [map_one, map_zero]
      rw [hsum, Finset.sum_ite_eq' Finset.univ (sh.colB0 τ) _]
      simp [hB0]
    | inr p =>
      have hsum : ∑ l : Fin sh.r, β l * lemma77E sh R₀ nu coeff x π₁ π₂ U V r (Sum.inl l) =
          ∑ l : Fin sh.r, if l = sh.colL p then β l else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [lemma77E, Matrix.map_apply, hMatD'Form, Matrix.of_apply, hrc]
        split_ifs <;> simp [map_one, map_zero]
      rw [hsum, Finset.sum_ite_eq' Finset.univ (sh.colL p) _]
      simp [β]

lemma lemma77_step1_pair (u : S)
    (hπ₁_J' : ∀ z ∈ hIdealJ' sh R₀ nu coeff x, π₁ z = 0)
    (hπ_ofR0 : ∀ c : R₀, π₂ (hOfR0 sh R₀ c) = π₁ (hOfR0 sh R₀ c))
    (hπ₂_fA : ∀ i : Fin sh.r, π₂ (hFA sh R₀ i) = π₁ (hFA sh R₀ i) - u * π₁ (hFB sh R₀ i))
    (hπ₂_fD : ∀ i : Fin sh.r, π₂ (hFD sh R₀ i) = π₁ (hFD sh R₀ i) + u * π₁ (hFB sh R₀ i))
    (m : ℕ) (w₀ : sh.ColIdx) (hw₀ : ∀ p : Σ v : Fin sh.s, Fin (sh.m v),
      w₀ ≠ sh.rowColEquiv (Sum.inr (Sum.inr p)))
    {i j : Fin sh.r} (hij : i ≠ j) :
    let β : Fin sh.r → S := fun l ↦ π₁ (hFB sh R₀ l)
    let M := lemma77E sh R₀ nu coeff x π₁ π₂ (fun u0 ↦ decide (u0.1 < m)) (fun _ ↦ false)
    let K := M.updateRow w₀ (Pi.single (Sum.inl j) (1 : S))
    let L := M.updateRow w₀ (Pi.single (Sum.inl i) (1 : S))
    β i * K.det - β j * L.det = 0 := by
  classical
  intro β M K L
  let col0 : sh.ColIdx → S :=
    fun r ↦ if r = w₀ then 0 else ∑ l : Fin sh.r, β l * M r (Sum.inl l)
  let U := K.updateCol (Sum.inl i) col0
  have hU_zero : U.det = 0 := by
    refine det_eq_zero_of_typeLPairing sh U (Sum.inl i) ?_ ?_
    · intro r hr
      by_cases hrw : r = w₀
      · simp [U, col0, hrw]
      · dsimp only [U, col0]
        rw [Matrix.updateCol_self]
        simp only [hrw, ↓reduceIte]
        dsimp only [M]
        rw [lemma77_hE_rowSum sh R₀ nu coeff x π₁ π₂ u hπ₁_J' hπ_ofR0 hπ₂_fA hπ₂_fD]
        cases hrc : sh.rowColEquiv.symm r with
        | inl _ => rfl
        | inr y =>
          cases y with
          | inl _ => rfl
          | inr p => exact absurd (sh.rowColEquiv.symm_apply_eq.mp hrc) (hr p)
    · intro p _
      refine ⟨by simp, ?_, ?_⟩
      · intro r hr
        by_cases hrw : r = w₀
        · subst hrw
          simp [U, K]
        · dsimp only [U, K]
          rw [Matrix.updateCol_ne (by simp), Matrix.updateRow_ne hrw]
          dsimp [M, lemma77E]
          cases hrc : sh.rowColEquiv.symm r with
          | inl _ => rfl
          | inr y =>
            cases y with
            | inl _ =>
              change π₁ (hMatD'Form sh R₀ nu coeff x r (Sum.inr p.1)) = 0
              simp [hMatD'Form, hrc, map_zero]
            | inr q =>
              have hne_p : q.1 ≠ p.1 := by
                intro heq
                rcases q with ⟨v', τ'⟩; dsimp at heq; subst heq
                exact absurd (sh.rowColEquiv.symm_apply_eq.mp hrc) (hr τ')
              change π₁ (hMatD'Form sh R₀ nu coeff x r (Sum.inr p.1)) = 0
              simp [hMatD'Form, hrc, hne_p.symm, map_zero]
      · intro τ
        let r₁ := sh.rowColEquiv (Sum.inr (Sum.inr p))
        let r₂ := sh.rowColEquiv (Sum.inr (Sum.inr ⟨p.1, τ⟩))
        have hr₁w : r₁ ≠ w₀ := fun h ↦ hw₀ p h.symm
        have hr₂w : r₂ ≠ w₀ := fun h ↦ hw₀ ⟨p.1, τ⟩ h.symm
        have hc₁ : U r₁ (Sum.inl i) = β (sh.colL p) := by
          dsimp only [U, col0]
          rw [Matrix.updateCol_self]
          simp only [hr₁w, ↓reduceIte]
          dsimp only [M]
          rw [lemma77_hE_rowSum sh R₀ nu coeff x π₁ π₂ u hπ₁_J' hπ_ofR0 hπ₂_fA hπ₂_fD]
          simp [r₁, β]
        have hc₂ : U r₂ (Sum.inl i) = β (sh.colL ⟨p.1, τ⟩) := by
          dsimp only [U, col0]
          rw [Matrix.updateCol_self]
          simp only [hr₂w, ↓reduceIte]
          dsimp only [M]
          rw [lemma77_hE_rowSum sh R₀ nu coeff x π₁ π₂ u hπ₁_J' hπ_ofR0 hπ₂_fA hπ₂_fD]
          simp [r₂, β]
        have hv₁ : U r₁ (Sum.inr p.1) = π₁ (hFB' sh R₀ x p) := by
          simp [U, K, Matrix.updateRow_ne hr₁w, M, lemma77E, r₁, hMatD'Form]
        have hv₂ : U r₂ (Sum.inr p.1) = π₁ (hFB' sh R₀ x ⟨p.1, τ⟩) := by
          simp [U, K, Matrix.updateRow_ne hr₂w, M, lemma77E, r₂, hMatD'Form]
        rw [hc₁, hc₂, hv₁, hv₂]
        rcases p with ⟨v, σ⟩
        exact lemma77_hBForm sh R₀ nu coeff x π₁ hπ₁_J' v σ τ
  have hU_expand : U.det = β i * K.det - β j * L.det := by
    have hcol0 : col0 = ∑ l : Fin sh.r, β l •
        (fun r : sh.ColIdx ↦ if r = w₀ then 0 else M r (Sum.inl l)) := by
      ext r
      by_cases hrw : r = w₀
      · simp [col0, hrw]
      · simp [col0, hrw, Finset.sum_apply]
    rw [show U = K.updateCol (Sum.inl i) (∑ l : Fin sh.r, β l •
        (fun r : sh.ColIdx ↦ if r = w₀ then 0 else M r (Sum.inl l))) from by rw [← hcol0]]
    rw [det_updateCol_finset_sum]
    have hterm (l : Fin sh.r) :
        (K.updateCol (Sum.inl i) (β l • fun r ↦ if r = w₀ then 0 else M r (Sum.inl l))).det =
          if l = i then β i * K.det else if l = j then -(β j * L.det) else 0 := by
      rw [Matrix.det_updateCol_smul]
      by_cases hli : l = i
      · subst hli
        have hKi : K.updateCol (Sum.inl l) (fun r ↦ if r = w₀ then 0 else M r (Sum.inl l)) = K := by
          ext r c
          by_cases hc : c = Sum.inl l
          · subst hc
            by_cases hrw : r = w₀
            · subst hrw; simp [K, Matrix.updateRow_self, hij]
            · simp [K, hrw]
          · simp [Matrix.updateCol_ne hc]
        rw [hKi]
        simp only [↓reduceIte]
      · by_cases hlj : l = j
        · subst hlj
          simp only [hli, ↓reduceIte]
          let Mbad := K.updateCol (Sum.inl i) (fun r ↦ if r = w₀ then 0 else M r (Sum.inl l))
          have hMbad : Mbad.det = -L.det := by
            rw [← Matrix.det_transpose Mbad, ← Matrix.det_transpose L,
              Matrix.det_apply, Matrix.det_apply]
            simp only [Matrix.transpose_apply]
            conv_rhs =>
              rw [← Equiv.sum_comp
                (Equiv.mulLeft (Equiv.swap (Sum.inl i : sh.ColIdx) (Sum.inl l)))]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            let s : Equiv.Perm sh.ColIdx :=
              Equiv.swap (Sum.inl i : sh.ColIdx) (Sum.inl l)
            have hne_il : (Sum.inl i : sh.ColIdx) ≠ Sum.inl l := by simp [hij]
            have hsign : (Equiv.Perm.sign (s * π) : ℤ) = -(Equiv.Perm.sign π : ℤ) := by
              rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne_il, Units.val_mul]
              simp
            change Equiv.Perm.sign π • ∏ r, Mbad r (π r) =
              -(Equiv.Perm.sign (s * π) • ∏ r, L r ((s * π) r))
            rw [Units.smul_def, Units.smul_def, hsign, neg_smul, neg_neg]
            congr 1
            by_cases hw : π w₀ = Sum.inl l
            · refine Finset.prod_congr rfl fun r _ ↦ ?_
              by_cases hrw : r = w₀
              · rw [hrw]
                change Mbad w₀ (π w₀) = L w₀ (s (π w₀))
                rw [hw]
                dsimp only [Mbad]
                rw [Matrix.updateCol_ne hne_il.symm]
                simp [K, L, s]
              · have hr_ne : π r ≠ Sum.inl l := fun h ↦ hrw (π.injective (h.trans hw.symm))
                by_cases hri : π r = Sum.inl i
                · change Mbad r (π r) = L r (s (π r))
                  rw [hri]
                  simp [Mbad, L, K, hrw, s]
                · have hs : s (π r) = π r := Equiv.swap_apply_of_ne_of_ne hri hr_ne
                  change Mbad r (π r) = L r (s (π r))
                  rw [hs]
                  simp [Mbad, L, K, hrw, hri]
            · have hl0 : ∏ r : sh.ColIdx, L r ((s * π) r) = 0 := by
                refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
                have hsw : s (π w₀) ≠ Sum.inl i := by
                  intro h; apply hw; simpa [s] using congrArg s h
                change L w₀ (s (π w₀)) = 0
                simp [L, hsw]
              have hm0 : ∏ r : sh.ColIdx, Mbad r (π r) = 0 := by
                refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
                by_cases hwi : π w₀ = Sum.inl i
                · simp [Mbad, hwi]
                · simp [Mbad, K, hwi, hw]
              rw [hl0, hm0]
          rw [hMbad]
          ring
        · simp only [hli, hlj, ↓reduceIte]
          have hne_il : (Sum.inl i : sh.ColIdx) ≠ Sum.inl l := by simp [Ne.symm hli]
          have heq_col : ∀ r, (K.updateCol (Sum.inl i)
              (fun r ↦ if r = w₀ then 0 else M r (Sum.inl l))) r (Sum.inl i) =
              (K.updateCol (Sum.inl i)
              (fun r ↦ if r = w₀ then 0 else M r (Sum.inl l))) r (Sum.inl l) := by
            intro r
            rw [Matrix.updateCol_self, Matrix.updateCol_ne hne_il.symm]
            by_cases hrw : r = w₀
            · subst hrw; simp [K, Matrix.updateRow_self, hlj]
            · simp [K, hrw]
          rw [Matrix.det_zero_of_column_eq hne_il heq_col, mul_zero]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest0 : ∑ y ∈ (Finset.univ.erase i).erase j,
        (if y = i then β i * K.det else if y = j then -(β j * L.det) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hyi : y ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have hyj : y ≠ j := (Finset.mem_erase.mp hy).1
      simp [hyi, hyj]
    rw [hrest0, add_zero]
    simp [Ne.symm hij, sub_eq_add_neg]
  rw [← hU_expand, hU_zero]

end Lemma77RowSums

end Lib.BrumerStark.DyadicRibet.FormalMatricesHelper
