module

public import Lib.HilbertGalois.BaseChange.LocalTameCosets

/-!
# Left coset representatives of `J diag(x, 1) J` for a level `J ≤ Γ₀(u)`

For a subgroup `N(𝓞_u) ≤ J ≤ Γ₀(u)` of `GL₂(F_u)` and a uniformizer `x`:
* `locGamma0_le_locMaxCompact`, `val_diag_eq_one_of_mem_locGamma0`: elementary facts on `Γ₀(u)`;
* `conj_diag_one_mem_locMaxCompact`: `diag(1, x)⁻¹ Γ₀(u) diag(1, x) ⊆ GL₂(𝓞_u)`;
* `tameLevel_coset_reps`: if moreover `diag(x, 1)⁻¹ g diag(x, 1) ∈ J` for all `g ∈ J` with
  `g 0 1 ∈ u 𝓞_u`, the `q` matrices `tameUpperRep x b` represent the left cosets of `J` in
  `J diag(x, 1) J`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TameLevelCosets

variable {F : Type} [Field F] [NumberField F]

/-- `Γ₀(u^r) ≤ GL₂(𝓞_u)`. -/
theorem locGamma0_le_locMaxCompact (u : New.FinPlace F) (r : ℕ) :
    locGamma0 u r ≤ locMaxCompact u := by
  rintro g ⟨M, rfl, _⟩
  exact ⟨M, rfl⟩

/-- The diagonal entries of an element of `Γ₀(u)` are units of `𝓞_u`. -/
theorem val_diag_eq_one_of_mem_locGamma0 {u : New.FinPlace F}
    {g : GL (Fin 2) (New.LocField u)} (hg : g ∈ locGamma0 u 1) :
    Valued.v (g.val 0 0) = 1 ∧ Valued.v (g.val 1 1) = 1 := by
  obtain ⟨hent, hdet⟩ := entries_of_mem_locMaxCompact (locGamma0_le_locMaxCompact u 1 hg)
  obtain ⟨_, _, hc_le⟩ := hg
  have hc_lt : Valued.v (g.val 1 0) < 1 := tame_val_lt_one_iff.mpr (by simpa using hc_le)
  have hbc_lt : Valued.v (g.val 0 1 * g.val 1 0) < 1 := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le hc_lt (hent 0 1)
  have hprod : Valued.v (g.val 0 0) * Valued.v (g.val 1 1) = 1 := by
    have hsplit : g.val 0 0 * g.val 1 1 = g.val.det + g.val 0 1 * g.val 1 0 := by
      rw [Matrix.det_fin_two]; ring
    rw [← Valuation.map_mul, hsplit,
      Valuation.map_add_eq_of_lt_left Valued.v (by simpa [hdet] using hbc_lt), hdet]
  refine ⟨le_antisymm (hent 0 0) ?_, le_antisymm (hent 1 1) ?_⟩
  · by_contra! hlt
    have hlt1 : Valued.v (g.val 0 0) * Valued.v (g.val 1 1) < 1 :=
      mul_lt_one_of_lt_of_le hlt (hent 1 1)
    simp [hprod] at hlt1
  · by_contra! hlt
    have hlt1 : Valued.v (g.val 0 0) * Valued.v (g.val 1 1) < 1 := by
      rw [mul_comm]
      exact mul_lt_one_of_lt_of_le hlt (hent 0 0)
    simp [hprod] at hlt1

/-- Conjugation by `diag(1, x)` (`x` a uniformizer) maps `Γ₀(u)` into `GL₂(𝓞_u)`:
`diag(1, x)⁻¹ !![a, b; c, d] diag(1, x) = !![a, b x; c / x, d]`. -/
theorem conj_diag_one_mem_locMaxCompact {u : New.FinPlace F} {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) {g : GL (Fin 2) (New.LocField u)}
    (hg : g ∈ locGamma0 u 1) :
    (TauCeti.diagGL ![1, x])⁻¹ * g * TauCeti.diagGL ![1, x] ∈ locMaxCompact u := by
  obtain ⟨hent, hdet⟩ := entries_of_mem_locMaxCompact (locGamma0_le_locMaxCompact u 1 hg)
  obtain ⟨_, _, hc_le⟩ := hg
  simp only [Nat.cast_one] at hc_le
  refine mem_locMaxCompact_of_entries _ (fun i j ↦ ?_) ?_
  · rw [Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
      Matrix.mul_assoc]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact hent 0 0
    · rw [hx]
      exact mul_le_one' (hent 0 1) (WithZero.exp_le_one_iff.mpr (by omega))
    · rw [hx]
      calc (WithZero.exp (-1))⁻¹ * Valued.v (g.val 1 0)
          ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) := by gcongr
        _ = 1 := inv_mul_cancel₀ (by simp)
    · rw [hx, mul_comm (Valued.v (g.val 1 1)), ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
      exact hent 1 1
  · have hdet_eq :
        ((TauCeti.diagGL ![1, x])⁻¹ * g * TauCeti.diagGL ![1, x]).val.det = g.val.det := by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
        mul_assoc, mul_comm g.val.det, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
    rw [hdet_eq, hdet]

/-- **Coset representatives at level `J`**: let `N(𝓞_u) ≤ J ≤ Γ₀(u)` be stable under
`g ↦ diag(x, 1)⁻¹ g diag(x, 1)` on its elements with `g 0 1 ∈ u 𝓞_u`. With `g₀ = diag(x, 1)`,
every `tameUpperRep x b` lies in `J g₀ J`, every left coset `k g₀ J` (`k ∈ J`) is some
`tameUpperRep x b * J`, and distinct `b` give distinct cosets. -/
theorem tameLevel_coset_reps {u : New.FinPlace F} {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) {J : Subgroup (GL (Fin 2) (New.LocField u))}
    (hJ_gamma0 : J ≤ locGamma0 u 1)
    (hJ_unip : ∀ g : GL (Fin 2) (New.LocField u),
      g.val 0 0 = 1 → g.val 1 0 = 0 → g.val 1 1 = 1 → Valued.v (g.val 0 1) ≤ 1 → g ∈ J)
    (hJ_conj : ∀ g ∈ J, Valued.v (g.val 0 1) ≤ WithZero.exp (-1) →
      (TauCeti.diagGL ![x, 1])⁻¹ * g * TauCeti.diagGL ![x, 1] ∈ J) :
    (∀ b : New.ResField u, ∃ k₁ ∈ J, ∃ k₂ ∈ J,
      tameUpperRep x b = k₁ * TauCeti.diagGL ![x, 1] * k₂) ∧
    (∀ k ∈ J, ∃ b : New.ResField u,
      (tameUpperRep x b)⁻¹ * (k * TauCeti.diagGL ![x, 1]) ∈ J) ∧
    (∀ b b' : New.ResField u, (tameUpperRep x b)⁻¹ * tameUpperRep x b' ∈ J → b = b') := by
  have hinv_ur (r : New.LocField u) :
      (Matrix.GeneralLinearGroup.upperRightHom r)⁻¹ =
        Matrix.GeneralLinearGroup.upperRightHom (-r) :=
    inv_eq_of_mul_eq_one_left
      (by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one])
  refine ⟨fun b ↦ ⟨Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b), ?_, 1, one_mem _,
      by simp [tameUpperRep]⟩, ?_, ?_⟩
  · refine hJ_unip _ (by simp) (by simp) (by simp) ?_
    simpa using val_tameResLift_le u b
  · intro k hk
    have hdiag := val_diag_eq_one_of_mem_locGamma0 (hJ_gamma0 hk)
    have hent := (entries_of_mem_locMaxCompact (locGamma0_le_locMaxCompact u 1 (hJ_gamma0 hk))).1
    have h11_ne : k.val 1 1 ≠ 0 := fun h0 ↦ by
      have := hdiag.2
      simp [h0] at this
    have hy_le : Valued.v (k.val 0 1 / k.val 1 1) ≤ 1 := by
      rw [map_div₀, hdiag.2, div_one]
      exact hent 0 1
    obtain ⟨b, hb⟩ := exists_val_sub_tameResLift_lt hy_le
    refine ⟨b, ?_⟩
    set r := tameResLift u b
    set u_neg : GL (Fin 2) (New.LocField u) := Matrix.GeneralLinearGroup.upperRightHom (-r)
    have hu_mem : u_neg ∈ J := hJ_unip u_neg (by simp [u_neg]) (by simp [u_neg]) (by simp [u_neg])
      (by simpa [u_neg] using val_tameResLift_le u b)
    have hg01 : Valued.v ((u_neg * k).val 0 1) ≤ WithZero.exp (-1) := by
      rw [← tame_val_lt_one_iff]
      have h_entry : (u_neg * k).val 0 1 = (k.val 0 1 / k.val 1 1 - r) * k.val 1 1 := by
        simp only [u_neg, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul]
        field_simp [h11_ne]
        ring
      rw [h_entry, Valuation.map_mul, hdiag.2, mul_one]
      exact hb
    have hconj := hJ_conj (u_neg * k) (mul_mem hu_mem hk) hg01
    have heq : (tameUpperRep x b)⁻¹ * (k * TauCeti.diagGL ![x, 1]) =
        (TauCeti.diagGL ![x, 1])⁻¹ * (u_neg * k) * TauCeti.diagGL ![x, 1] := by
      simp only [tameUpperRep, u_neg, r, mul_inv_rev, hinv_ur]
      group
    rwa [heq]
  · intro b b' hmem
    have hent :=
      (entries_of_mem_locMaxCompact (locGamma0_le_locMaxCompact u 1 (hJ_gamma0 hmem))).1 0 1
    have h_entry : ((tameUpperRep x b)⁻¹ * tameUpperRep x b').val 0 1 =
        x.val⁻¹ * (tameResLift u b' - tameResLift u b) := by
      have hmul : (tameUpperRep x b)⁻¹ * tameUpperRep x b' =
          (TauCeti.diagGL ![x, 1])⁻¹ *
            Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b' - tameResLift u b) *
            TauCeti.diagGL ![x, 1] := by
        simp only [tameUpperRep, mul_inv_rev, hinv_ur]
        rw [sub_eq_neg_add, AddChar.map_add_eq_mul]
        group
      rw [hmul, Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.upperRightHom_apply]
    rw [h_entry, Valuation.map_mul, map_inv₀, hx] at hent
    have hlt : Valued.v (tameResLift u b - tameResLift u b') < 1 := by
      rw [← Valuation.map_neg, neg_sub, tame_val_lt_one_iff]
      calc Valued.v (tameResLift u b' - tameResLift u b)
          = WithZero.exp (-1) *
              ((WithZero.exp (-1))⁻¹ * Valued.v (tameResLift u b' - tameResLift u b)) := by
              rw [← mul_assoc, mul_inv_cancel₀ (by simp), one_mul]
        _ ≤ WithZero.exp (-1) * 1 := by gcongr
        _ = WithZero.exp (-1) := mul_one _
    exact tameResLift_eq_of_val_sub_lt hlt

end TameLevelCosets

end Lib.HilbertGalois.BaseChange
