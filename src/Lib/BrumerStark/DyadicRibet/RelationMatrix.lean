module

public import Lib.BrumerStark.DyadicRibet.RelationMatrixDefs
import Lib.BrumerStark.DyadicRibet.RelationMatrixHelper1
import Lib.BrumerStark.DyadicRibet.RelationMatrixHelper3
import Lib.BrumerStark.DyadicRibet.RelationMatrixHelper4

/-!
# BS2 §7.2: Augmented Relation Matrix `D`, Deformed Matrix `D'`, and Lemma 7.4

Re-exports `MatrixShape`, `AugRelData`, `matD`, and `matD'` from `RelationMatrixDefs`,
proves **BS2 Lemma 7.4 (`det(matD' A) = 0`)**, and reduces `Fitt_𝕋(N) ⊆ I` to `det(matD A) ∈ I`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet

/-- **BS2 Lemma 7.4 (`L561–568`)**: `det(D') = 0` in `K = FractionRing 𝕋`. -/
theorem lemma74_det_matD'_eq_zero (S : RibetInput) (hM0 : S.M S.v₀ = 1) (A : AugRelData S) :
    A.matD'.det = 0 :=
  RelationMatrixHelper.lemma74_det_matD'_eq_zero_aux S hM0 A

/-- Reduction of `Fitt_𝕋(N) ⊆ I` to `det(D) ∈ I` for every augmented relation datum `A`
(BS2 `L547–554`). -/
theorem mem_I_of_forall_augRelData_det (S : RibetInput) (_hM0 : S.M S.v₀ = 1)
    (hdet : ∀ A : AugRelData S, A.matD.det ∈ S.I) :
    ∀ x : S.𝕋, MemFittingIdealZero S.𝕋 (NMod S) x → x ∈ S.I := by
  classical
  let _ : Fintype (OtherPlace S) := Fintype.ofFinite (OtherPlace S)
  obtain ⟨k, g₀, hspanΨ, hspanΧ⟩ := RelationMatrixHelper.exists_fin_gen_delta_psi_chi S
  let s : ℕ := Fintype.card (OtherPlace S)
  let placeEquiv : Fin s ≃ OtherPlace S := (Fintype.equivFin (OtherPlace S)).symm
  refine RelationMatrixHelper.mem_I_of_elemRel_det S g₀ placeEquiv hspanΨ hspanΧ fun M₀ hM₀ ↦ ?_
  let E_I := RelationMatrixHelper.elemRelI S g₀ (s := s)
  let E_II := RelationMatrixHelper.elemRelII S g₀ (s := s)
  let E_III := RelationMatrixHelper.elemRelIII S g₀ (s := s)
  let isII : Fin k ⊕ Fin s → Prop := fun a ↦ M₀ a ∉ E_I ∧ M₀ a ∈ E_II
  let isIII : Fin k ⊕ Fin s → Prop := fun a ↦ M₀ a ∉ E_I ∧ M₀ a ∉ E_II ∧ M₀ a ∈ E_III
  have hrow_L : ∀ a, M₀ a ∉ E_I → M₀ a ∉ E_II → M₀ a ∉ E_III →
      ∃ v : Fin s, ∃ σ ∈ S.𝒢v (placeEquiv v).1,
        (∀ w : Fin s, M₀ a (Sum.inr w) = if w = v then ((S.ψ σ : S.𝕋ˣ) : S.𝕋) - ((S.χ σ : S.𝕋ˣ) : S.𝕋) else 0) ∧
        ∑ i : Fin k, M₀ a (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i) = ribetDeltaGen S.ρ S.ψ σ := by
    intro a h1 h2 h3
    rcases hM₀ a with ((h | h) | h) | h
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · exact h
  let pickV (a : Fin k ⊕ Fin s) : Option (Fin s) :=
    if h1 : M₀ a ∈ E_I then none
    else if h2 : M₀ a ∈ E_II then none
    else if h3 : M₀ a ∈ E_III then none
    else some (Classical.choose (hrow_L a h1 h2 h3))
  let U_III : Finset (Fin k ⊕ Fin s) := Finset.univ.filter isIII
  let U_L (v : Fin s) : Finset (Fin k ⊕ Fin s) := Finset.univ.filter fun a ↦ pickV a = some v
  by_cases hm : ∀ v : Fin s, 1 ≤ (U_L v).card
  · let m₀ : ℕ := U_III.card
    let m : Fin s → ℕ := fun v ↦ (U_L v).card
    let eIII : Fin m₀ ≃ U_III := (Fintype.equivFinOfCardEq (Fintype.card_coe U_III)).symm
    let eL (v : Fin s) : Fin (m v) ≃ U_L v :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (U_L v))).symm
    let colEquiv0 : RelColIdx k m₀ s m ≃ Fin (Fintype.card (RelColIdx k m₀ s m)) :=
      Fintype.equivFin (RelColIdx k m₀ s m)
    let sh : MatrixShape :=
      { k := k, m₀ := m₀, s := s, m := m, hm := hm
        rowKind := fun u ↦
          let a := finSumFinEquiv.symm u
          if h : isII a then
            let i0 := Classical.choose h.2.2
            let j0 := Classical.choose (Classical.choose_spec h.2.2)
            some (colEquiv0 (Sum.inl i0), colEquiv0 (Sum.inl j0))
          else none }
    have hσIII : ∀ τ : Fin m₀, ∃ σ ∈ S.𝒢v S.v₀,
        ∑ i : Fin k, M₀ (eIII τ).1 (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i) =
          ribetDeltaGen S.ρ S.ψ σ := fun τ ↦
      ((Finset.mem_filter.mp (eIII τ).2).2.2.2).2
    choose σIII hσIII_mem hσIII_eq using hσIII
    have hσL : ∀ p : (v : Fin s) × Fin (m v), ∃ σ ∈ S.𝒢v (placeEquiv p.1).1,
        (∀ w : Fin s, M₀ (eL p.1 p.2).1 (Sum.inr w) =
          if w = p.1 then ((S.ψ σ : S.𝕋ˣ) : S.𝕋) - ((S.χ σ : S.𝕋ˣ) : S.𝕋) else 0) ∧
        ∑ i : Fin k, M₀ (eL p.1 p.2).1 (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i) =
          ribetDeltaGen S.ρ S.ψ σ := fun ⟨v, idx⟩ ↦ by
      have hpv : pickV (eL v idx).1 = some v := (Finset.mem_filter.mp (eL v idx).2).2
      dsimp only [pickV] at hpv
      split_ifs at hpv with h1 h2 h3
      have hv_eq : Classical.choose (hrow_L (eL v idx).1 h1 h2 h3) = v := Option.some.inj hpv
      have hspec := Classical.choose_spec (hrow_L (eL v idx).1 h1 h2 h3)
      rwa [hv_eq] at hspec
    choose σL hσL_mem hσL_inr hσL_eq using hσL
    let gFun : Fin sh.r → S.𝒢 := fun l ↦
      match sh.colEquiv.symm l with
      | Sum.inl i => g₀ i
      | Sum.inr (Sum.inl τ) => σIII τ
      | Sum.inr (Sum.inr p) => σL p
    let coeffFun : Fin (sh.k + sh.s) → Fin sh.r → S.𝕋 := fun u l ↦
      let a := finSumFinEquiv.symm u
      match sh.colEquiv.symm l with
      | Sum.inl i => M₀ a (Sum.inl i)
      | Sum.inr (Sum.inl τ) => if (eIII τ).1 = a then -1 else 0
      | Sum.inr (Sum.inr p) => if (eL p.1 p.2).1 = a then -1 else 0
    have hA_rel : ∀ u : Fin (sh.k + sh.s),
        match sh.rowKind u with
        | none => ∑ l : Fin sh.r, coeffFun u l • ribetDeltaGen S.ρ S.ψ (gFun l) = 0
        | some (i, j) =>
          (ribetDeltaGen S.ρ S.ψ (gFun i) +
            (((S.ψ (gFun i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (gFun i) : S.𝕋ˣ) : S.𝕋)) •
              (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) *
            ribetDeltaGen S.ρ S.ψ (gFun j) =
          ∑ l : Fin sh.r, coeffFun u l • ribetDeltaGen S.ρ S.ψ (gFun l) := by
      intro u
      let a := finSumFinEquiv.symm u
      have hsum_split : ∑ l : Fin sh.r, coeffFun u l • ribetDeltaGen S.ρ S.ψ (gFun l) =
          (∑ i : Fin k, M₀ a (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i)) +
          ((∑ τ : Fin m₀, (if (eIII τ).1 = a then (-1 : S.𝕋) else 0) • ribetDeltaGen S.ρ S.ψ (σIII τ)) +
          (∑ p : (v : Fin s) × Fin (m v), (if (eL p.1 p.2).1 = a then (-1 : S.𝕋) else 0) •
            ribetDeltaGen S.ρ S.ψ (σL p))) := by
        rw [← Equiv.sum_comp sh.colEquiv]
        simp only [Fintype.sum_sum_type, coeffFun, gFun, Equiv.symm_apply_apply]; rfl
      by_cases h1 : M₀ a ∈ E_I
      · have hnotII : ¬ isII a := fun h ↦ h.1 h1
        have hnotIII : ∀ τ : Fin m₀, (eIII τ).1 ≠ a := fun τ h ↦
          (Finset.mem_filter.mp (eIII τ).2).2.1 (h.symm ▸ h1)
        have hnotL : ∀ p : (v : Fin s) × Fin (m v), (eL p.1 p.2).1 ≠ a := fun p h ↦ by
          have hpv : pickV (eL p.1 p.2).1 = some p.1 := (Finset.mem_filter.mp (eL p.1 p.2).2).2
          rw [h] at hpv; simp [pickV, h1] at hpv
        have hrk : sh.rowKind u = none := by simp [sh, a, hnotII]
        rw [hrk, hsum_split]; simp [hnotIII, hnotL, h1.2]
      · by_cases h2 : M₀ a ∈ E_II
        · have hisII : isII a := ⟨h1, h2⟩
          have hnotIII : ∀ τ : Fin m₀, (eIII τ).1 ≠ a := fun τ h ↦
            (Finset.mem_filter.mp (eIII τ).2).2.2.1 (h.symm ▸ h2)
          have hnotL : ∀ p : (v : Fin s) × Fin (m v), (eL p.1 p.2).1 ≠ a := fun p h ↦ by
            have hpv : pickV (eL p.1 p.2).1 = some p.1 := (Finset.mem_filter.mp (eL p.1 p.2).2).2
            rw [h] at hpv; simp [pickV, h1, h2] at hpv
          let i0 := Classical.choose hisII.2.2
          let j0 := Classical.choose (Classical.choose_spec hisII.2.2)
          have hij_eq := Classical.choose_spec (Classical.choose_spec hisII.2.2)
          have hrk : sh.rowKind u = some (colEquiv0 (Sum.inl i0), colEquiv0 (Sum.inl j0)) := by
            simp [sh, a, hisII, i0, j0]
          rw [hrk, hsum_split]
          have hg_i : gFun (colEquiv0 (Sum.inl i0)) = g₀ i0 := by
            simp [gFun, sh, MatrixShape.colEquiv, colEquiv0]
          have hg_j : gFun (colEquiv0 (Sum.inl j0)) = g₀ j0 := by
            simp [gFun, sh, MatrixShape.colEquiv, colEquiv0]
          simp only [hnotIII, hnotL, ↓reduceIte, zero_smul, Finset.sum_const_zero, add_zero,
            hg_i, hg_j]
          exact hij_eq
        · have hnotII : ¬ isII a := fun h ↦ h2 h.2
          have hrk : sh.rowKind u = none := by simp [sh, a, hnotII]
          rw [hrk, hsum_split]
          by_cases h3 : M₀ a ∈ E_III
          · have ha_mem : a ∈ U_III := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1, h2, h3⟩
            let τ0 : Fin m₀ := eIII.symm ⟨a, ha_mem⟩
            have hnotL : ∀ p : (v : Fin s) × Fin (m v), (eL p.1 p.2).1 ≠ a := fun p h ↦ by
              have hpv : pickV (eL p.1 p.2).1 = some p.1 := (Finset.mem_filter.mp (eL p.1 p.2).2).2
              rw [h] at hpv; simp [pickV, h1, h2, h3] at hpv
            have hIII_sum : ∑ τ : Fin m₀, (if (eIII τ).1 = a then (-1 : S.𝕋) else 0) •
                ribetDeltaGen S.ρ S.ψ (σIII τ) = -(ribetDeltaGen S.ρ S.ψ (σIII τ0)) := by
              rw [Finset.sum_eq_single τ0]
              · simp [τ0]
              · intro τ _ hne
                have : (eIII τ).1 ≠ a := fun h ↦ hne (eIII.injective (Subtype.ext (by simpa [τ0] using h)))
                simp [this]
              · intro h; exact (h (Finset.mem_univ τ0)).elim
            simp only [hnotL, ↓reduceIte, zero_smul, Finset.sum_const_zero, add_zero, hIII_sum]
            have heq := hσIII_eq τ0
            simp only [τ0, Equiv.apply_symm_apply] at heq
            rw [heq, add_neg_cancel]
          · have hnotIII : ∀ τ : Fin m₀, (eIII τ).1 ≠ a := fun τ h ↦
              h3 (h ▸ (Finset.mem_filter.mp (eIII τ).2).2.2.2)
            let v0 := Classical.choose (hrow_L a h1 h2 h3)
            have ha_mem : a ∈ U_L v0 := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by
              simp [pickV, h1, h2, h3, v0]⟩
            let p0 : (v : Fin s) × Fin (m v) := ⟨v0, (eL v0).symm ⟨a, ha_mem⟩⟩
            have hL_sum : ∑ p : (v : Fin s) × Fin (m v),
                (if (eL p.1 p.2).1 = a then (-1 : S.𝕋) else 0) • ribetDeltaGen S.ρ S.ψ (σL p) =
                -(ribetDeltaGen S.ρ S.ψ (σL p0)) := by
              rw [Finset.sum_eq_single p0]
              · simp [p0]
              · intro p _ hne
                have : (eL p.1 p.2).1 ≠ a := fun h ↦ by
                  have hpv : pickV a = some p.1 := h ▸ (Finset.mem_filter.mp (eL p.1 p.2).2).2
                  have hv_eq : p.1 = v0 := Option.some.inj (hpv.symm.trans (by simp [pickV, h1, h2, h3, v0]))
                  rcases p with ⟨pv, pidx⟩
                  subst hv_eq
                  exact hne (Sigma.ext rfl (heq_of_eq ((eL v0).injective (Subtype.ext (by simpa [p0] using h)))))
                simp [this]
              · intro h; exact (h (Finset.mem_univ p0)).elim
            simp only [hnotIII, ↓reduceIte, zero_smul, Finset.sum_const_zero, zero_add, hL_sum]
            have heq := hσL_eq p0
            simp only [p0, Equiv.apply_symm_apply] at heq
            rw [heq, add_neg_cancel]
    let A : AugRelData S :=
      { shape := sh, placeEquiv := placeEquiv, g := gFun, coeff := coeffFun, hRel := hA_rel
        hB0 := fun τ ↦ by simpa [gFun, MatrixShape.colB0] using hσIII_mem τ
        hL := fun p ↦ by simpa [gFun, MatrixShape.colL] using hσL_mem p
        hspan := le_antisymm
          (Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact Submodule.subset_span ⟨gFun l, rfl⟩))
          (by
            rw [← hspanΨ, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact Submodule.subset_span ⟨sh.colInit i, by simp [gFun, MatrixShape.colInit]⟩) }
    let rowAdd : (Fin k ⊕ Fin s) → (Fin m₀ ⊕ ((v : Fin s) × Fin (m v))) → S.𝕋 := fun a b ↦
      match b with
      | Sum.inl τ => if (eIII τ).1 = a then 1 else 0
      | Sum.inr p => if (eL p.1 p.2).1 = a then 1 else 0
    refine RelationMatrixHelper.mem_I_of_augRelData_block A M₀ rowAdd
      (fun a i ↦ by simp [A, coeffFun, MatrixShape.colInit])
      (fun a τ ↦ by simp only [A, coeffFun, MatrixShape.colB0, Equiv.symm_apply_apply, rowAdd]; split_ifs <;> ring)
      (fun a p ↦ by simp only [A, coeffFun, MatrixShape.colL, Equiv.symm_apply_apply, rowAdd]; split_ifs <;> ring)
      (fun a₁ v ↦ ?_) (hdet A)
    have hterm : ∀ p : (w : Fin s) × Fin (m w),
        rowAdd a₁ (Sum.inr p) * (if v = p.1 then A.nu (sh.colL p) else 0) =
          if (eL p.1 p.2).1 = a₁ ∧ v = p.1 then A.nu (sh.colL p) else 0 := fun p ↦ by
      dsimp only [rowAdd]
      by_cases h1 : (eL p.1 p.2).1 = a₁ <;> by_cases h2 : v = p.1 <;> simp [h1, h2]
    refine (Finset.sum_congr rfl fun p _ ↦ hterm p).trans ?_
    by_cases hpick : pickV a₁ = some v
    · have ha_mem : a₁ ∈ U_L v := Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, hpick⟩
      let p0 : (w : Fin s) × Fin (m w) := ⟨v, (eL v).symm ⟨a₁, ha_mem⟩⟩
      rw [Finset.sum_eq_single p0]
      · simp only [p0, Equiv.apply_symm_apply, and_self, ↓reduceIte]
        have hnu : A.nu (sh.colL p0) = ((S.ψ (σL p0) : S.𝕋ˣ) : S.𝕋) - ((S.χ (σL p0) : S.𝕋ˣ) : S.𝕋) := by
          simp [AugRelData.nu, A, gFun, MatrixShape.colL]
        rw [hnu]
        simpa [p0] using (hσL_inr p0 v).symm
      · intro p _ hne
        have hfalse : ¬ ((eL p.1 p.2).1 = a₁ ∧ v = p.1) := by
          rintro ⟨h1, h2⟩
          rcases p with ⟨pw, pidx⟩
          subst h2
          exact hne (Sigma.ext rfl (heq_of_eq ((eL v).injective (Subtype.ext (by simpa [p0] using h1)))))
        simp [hfalse]
      · intro h; exact (h (Finset.mem_univ p0)).elim
    · have hzero_sum : ∀ p : (w : Fin s) × Fin (m w),
          ¬ ((eL p.1 p.2).1 = a₁ ∧ v = p.1) := by
        rintro p ⟨h1, h2⟩
        have hpv : pickV (eL p.1 p.2).1 = some p.1 := (Finset.mem_filter.mp (eL p.1 p.2).2).2
        rw [h1, ← h2] at hpv
        exact hpick hpv
      simp only [hzero_sum, ↓reduceIte, Finset.sum_const_zero]
      dsimp only [pickV] at hpick
      split_ifs at hpick with h1 h2 h3
      · exact (h1.1 v).symm
      · exact (h2.1 v).symm
      · exact (h3.1 v).symm
      · have hspec := Classical.choose_spec (hrow_L a₁ h1 h2 h3)
        rcases hspec with ⟨σ, _, hinr, _⟩
        have hne : v ≠ Classical.choose (hrow_L a₁ h1 h2 h3) := fun heq ↦
          hpick (congrArg some heq.symm)
        simpa [hne] using (hinr v).symm
  · push Not at hm
    obtain ⟨v, hv⟩ := hm
    have hempty : U_L v = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hv)
    have hcol : ∀ a : Fin k ⊕ Fin s, M₀ a (Sum.inr v) = 0 := fun a ↦ by
      have hnot : pickV a ≠ some v := fun h ↦ by
        have : a ∈ U_L v := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩
        rw [hempty] at this; exact Finset.notMem_empty a this
      dsimp only [pickV] at hnot
      split_ifs at hnot with h1 h2 h3
      · exact h1.1 v
      · exact h2.1 v
      · exact h3.1 v
      · have hspec := Classical.choose_spec (hrow_L a h1 h2 h3)
        rcases hspec with ⟨σ, _, hinr, _⟩
        have hne : v ≠ Classical.choose (hrow_L a h1 h2 h3) := fun heq ↦
          hnot (congrArg some heq.symm)
        simpa [hne] using hinr v
    rw [Matrix.det_eq_zero_of_column_eq_zero (Sum.inr v) hcol]
    exact Ideal.zero_mem S.I

end Lib.BrumerStark.DyadicRibet
