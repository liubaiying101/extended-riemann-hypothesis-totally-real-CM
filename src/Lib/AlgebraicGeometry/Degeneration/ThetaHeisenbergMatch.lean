module

public import Lib.AlgebraicGeometry.Degeneration.ThetaHeisenbergMatchBase
public import Lib.AlgebraicGeometry.Degeneration.ThetaValuation
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Heisenberg Representation Matching: Abstract Cusp Dichotomy

Combines `ThetaValuation` and `ThetaHeisenbergMatchBase` to prove the zero-char simplification
`thetaTranslate_eq_zero_char_of_mem_polRange` and the abstract odd/even cusp dichotomy
`abstract_D5_aug_dichotomy` for `I_D5_aug`.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Matrix

namespace Lib.AlgebraicGeometry.Degeneration

section Helpers

private lemma thetaTranslate_smul {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (x : Fin g → Kˣ) (χ_x : Fin g → ℤ) (c : Kˣ) (r : K) (f : EntireLaurent K g) :
    thetaTranslate x χ_x c (r • f) = r • thetaTranslate x χ_x c f := by
  ext m; simp [thetaTranslate_coeff]; ring

private lemma addChar_pow_card_eq_one {T K : Type*} [AddCommGroup T] [Fintype T] [NormedField K]
    (ψ : AddChar T K) (t : T) : ψ t ^ Fintype.card T = 1 := by
  rw [← ψ.map_nsmul_eq_pow, card_nsmul_eq_zero, ψ.map_zero_eq_one]

private lemma addChar_inv_eq_neg {T K : Type*} [AddCommGroup T] [NormedField K]
    (ψ : AddChar T K) (t : T) : (ψ t)⁻¹ = ψ (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one])

private lemma evalChar_pow_right {G : Type*} [CommGroup G] {g : ℕ} (m : Fin g → ℤ) (x : Fin g → G) :
    ∀ N : ℕ, evalChar m x ^ N = evalChar m (x ^ N)
  | 0 => by simp [evalChar_one]
  | N + 1 => by rw [pow_succ, evalChar_pow_right m x N, pow_succ, evalChar_mul]

private lemma norm_evalChar_eq_one_of_pow {K : Type*} [NormedField K] {g : ℕ}
    {x : Fin g → Kˣ} {N : ℕ} (hN : 0 < N) (hxN : x ^ N = 1) (m : Fin g → ℤ) :
    evalChar m x ^ N = 1 ∧ ‖(evalChar m x).val‖ = 1 := by
  have hp : evalChar m x ^ N = 1 := by rw [evalChar_pow_right, hxN, evalChar_one]
  refine ⟨hp, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp ?_⟩
  rw [← norm_pow, ← Units.val_pow_eq_pow_val, hp, Units.val_one, norm_one]

private lemma norm_pow_sub_pow_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {w ζ : K} (hw : ‖w‖ ≤ 1) (hζ : ‖ζ‖ ≤ 1) (hsub : ‖w - ζ‖ < 1) : ∀ M : ℕ, ‖w ^ M - ζ ^ M‖ < 1
  | 0 => by simp
  | M + 1 => by
    rw [show w ^ (M + 1) - ζ ^ (M + 1) = (w - ζ) * w ^ M + ζ * (w ^ M - ζ ^ M) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)).trans_lt hsub
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hζ).trans_lt (norm_pow_sub_pow_lt_one hw hζ hsub M)

private lemma norm_pow_sub_one_lt_of_sub_unit_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {w ζ : K} {M : ℕ} (hsub : ‖w - ζ‖ < 1) (hζ_norm : ‖ζ‖ = 1) (hζ_pow : ζ ^ M = 1) :
    ‖w‖ = 1 ∧ ‖w ^ M - 1‖ < 1 := by
  have hw_norm : ‖w‖ = 1 := by
    have hne : ‖w - ζ‖ ≠ ‖ζ‖ := (hsub.trans_eq hζ_norm.symm).ne
    rw [← sub_add_cancel w ζ, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
      max_eq_right (hsub.le.trans_eq hζ_norm.symm), hζ_norm]
  exact ⟨hw_norm, hζ_pow ▸ norm_pow_sub_pow_lt_one hw_norm.le hζ_norm.le hsub M⟩

theorem norm_even_cusp_mul_sub_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b c : K} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) (hc : ‖c - 1‖ < 1) : ‖a * b - c‖ < 1 := by
  have hb_le : ‖b‖ ≤ 1 := by
    rw [← sub_add_cancel b 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb.le (by simp))
  have hab : ‖a * b - 1‖ < 1 := by
    rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb_le).trans_lt ha)) hb)
  rw [show a * b - c = (a * b - 1) + (-(c - 1)) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hab (by rw [norm_neg]; exact hc))

end Helpers

section PolRangeTranslate
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}
  {Y : Subgroup (Fin g → Kˣ)} {a : EntireAutomorphyFactor K g Y}

/-- On `ThetaSpace a`, Heisenberg translation by `(x, a.φ y, c)` reduces to `(x * y.1⁻¹, 0, c')`. -/
theorem thetaTranslate_eq_zero_char_of_mem_polRange (x : Fin g → Kˣ) (y : Y) (c : Kˣ)
    {f : EntireLaurent K g} (hf : f ∈ ThetaSpace a) :
    thetaTranslate x (a.φ y) c f =
      thetaTranslate (x * y.1⁻¹) 0 (c * evalChar (-a.φ y) x * a.d y⁻¹) f := by
  ext m
  have hfc := (a.isEquivariant_iff_coeff f).mp hf y⁻¹ m
  rw [a.φ_inv, ← sub_eq_add_neg] at hfc
  rw [thetaTranslate_coeff, hfc, thetaTranslate_coeff, sub_zero]
  simp only [Units.val_mul, evalChar_mul, Subgroup.coe_inv]
  have hev : (evalChar (m - a.φ y) x).val = (evalChar m x).val * (evalChar (-a.φ y) x).val := by
    rw [sub_eq_add_neg, evalChar_add, Units.val_mul]
  rw [hev]
  ring

private lemma iterate_thetaTranslate_of_shift {T : Type*} [AddCommGroup T]
    (x_of : T → Fin g → Kˣ) (χ_of : T → Fin g → ℤ) (c_of : T → Kˣ)
    (c : T → AddChar T K) (θ : T → ThetaSpace a)
    (hθ_shift : ∀ s t : T, thetaTranslate (x_of s) (χ_of s) (c_of s) (θ t).1 = (c s t : K) • (θ (s + t)).1)
    (s : T) : ∀ k : ℕ, (thetaTranslate (x_of s) (χ_of s) (c_of s))^[k] (θ 0).1 =
      (c s s ^ (k * (k - 1) / 2) : K) • (θ (k • s)).1
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_thetaTranslate_of_shift x_of χ_of c_of c θ hθ_shift s k,
      thetaTranslate_smul, hθ_shift s (k • s), smul_smul, (c s).map_nsmul_eq_pow, ← pow_add,
      add_comm s (k • s), ← succ_nsmul, add_tsub_cancel_right]
    congr 2
    exact Nat.eq_div_of_mul_eq_right two_ne_zero (by rw [mul_add, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]; cases k <;> simp; ring)

private lemma iterate_thetaTranslate_eq_self {T : Type*} [AddCommGroup T] [Fintype T]
    (hT_odd : Odd (Fintype.card T))
    (x_of : T → Fin g → Kˣ) (χ_of : T → Fin g → ℤ) (c_of : T → Kˣ)
    (c : T → AddChar T K) (θ : T → ThetaSpace a)
    (hθ_shift : ∀ s t : T, thetaTranslate (x_of s) (χ_of s) (c_of s) (θ t).1 = (c s t : K) • (θ (s + t)).1)
    (s : T) : (thetaTranslate (x_of s) (χ_of s) (c_of s))^[Fintype.card T] (θ 0).1 = (θ 0).1 := by
  rw [iterate_thetaTranslate_of_shift x_of χ_of c_of c θ hθ_shift s (Fintype.card T), card_nsmul_eq_zero]
  obtain ⟨m, hm⟩ := hT_odd
  have hdvd : Fintype.card T * (Fintype.card T - 1) / 2 = Fintype.card T * m := by
    rw [hm, add_tsub_cancel_right, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring, Nat.mul_div_right _ (by omega)]
  rw [hdvd, pow_mul, addChar_pow_card_eq_one, one_pow, one_smul]

end PolRangeTranslate

section Dichotomy

private lemma mem_sup_of_char_mem_L0 {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)
    {T : Type*} [AddCommGroup T] (Lg H_tor : AddSubgroup T)
    (χ_of : T → Fin g → ℤ) (hχ_add : ∀ s₁ s₂ : T, χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂) ∈ a.polRange)
    (hHtor_def : ∀ s : T, s ∈ H_tor ↔ χ_of s ∈ a.polRange)
    {s : T} (hs : χ_of s ∈ (AddSubgroup.closure (Set.range fun l : Lg ↦ χ_of l.1)) ⊔ a.polRange) : s ∈ Lg ⊔ H_tor := by
  have hχ0 : χ_of 0 ∈ a.polRange := by
    have h00 := hχ_add 0 0; rw [add_zero, show χ_of 0 - (χ_of 0 + χ_of 0) = -χ_of 0 by abel] at h00
    exact a.polRange.neg_mem_iff.mp h00
  let ψ : T →+ ((Fin g → ℤ) ⧸ a.polRange) :=
    { toFun := fun t ↦ QuotientAddGroup.mk (χ_of t)
      map_zero' := (QuotientAddGroup.eq_zero_iff _).mpr hχ0
      map_add' := fun s₁ s₂ ↦ by
        rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq,
          show -χ_of (s₁ + s₂) + (χ_of s₁ + χ_of s₂) = -(χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂)) by abel]
        exact a.polRange.neg_mem (hχ_add s₁ s₂) }
  obtain ⟨k₁, hk₁, k₂, hk₂, hsum⟩ := AddSubgroup.mem_sup.mp hs
  have hmk : QuotientAddGroup.mk' a.polRange (χ_of s) = QuotientAddGroup.mk' a.polRange k₁ := by
    rw [← hsum, map_add]; simp only [QuotientAddGroup.mk'_apply]; rw [(QuotientAddGroup.eq_zero_iff k₂).mpr hk₂, add_zero]
  have hclos : ∀ k ∈ AddSubgroup.closure (Set.range fun l : Lg ↦ χ_of l.1),
      ∃ l ∈ Lg, QuotientAddGroup.mk' a.polRange k = ψ l := by
    intro k hk
    induction hk using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact ⟨l.1, l.2, rfl⟩
    | zero => exact ⟨0, Lg.zero_mem, by rw [map_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨l₁, hl₁, hx₁⟩ := hx; obtain ⟨l₂, hl₂, hy₁⟩ := hy
      exact ⟨l₁ + l₂, Lg.add_mem hl₁ hl₂, by rw [map_add, hx₁, hy₁, map_add]⟩
    | neg x _ hx =>
      obtain ⟨l, hl, hx₁⟩ := hx; exact ⟨-l, Lg.neg_mem hl, by rw [map_neg, hx₁, map_neg]⟩
  obtain ⟨l, hl, hψl⟩ := hclos k₁ hk₁
  have hdiff : s - l ∈ H_tor := (hHtor_def (s - l)).mpr <| (QuotientAddGroup.eq_zero_iff _).mp <| by
    change ψ (s - l) = 0; rw [map_sub, sub_eq_zero]; exact hmk.trans hψl
  rw [show s = l + (s - l) by abel]; exact AddSubgroup.add_mem_sup hl hdiff

/-- Abstract odd/even cusp dichotomy for `I_D5_aug` on `ThetaSpace a`. -/
theorem abstract_D5_aug_dichotomy
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {Y : Subgroup (Fin g → Kˣ)} {a : EntireAutomorphyFactor K g Y} (ha : a.IsAmple)
    (χ₀ : Fin g → ℤ) (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1)
    (hpol_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ a.polRange)))
    {T : Type*} [AddCommGroup T] [Fintype T] (hT_odd : Odd (Fintype.card T))
    {d r : ℕ} (_hd_eq : d = Nat.card ((Fin g → ℤ) ⧸ a.polRange))
    (hT_card : Fintype.card T = d * d) (hr1 : 1 < r) (hr_dvd : r ∣ d)
    (Lg H_tor : AddSubgroup T) (hLg_card : Nat.card Lg = d) (hTr_le : ∀ t : T, r • t = 0 → t ∈ Lg)
    (c : T → AddChar T K) (x_of : T → Fin g → Kˣ) (χ_of : T → Fin g → ℤ) (c_of : T → Kˣ) (y_of : T → Y)
    (hHtor_def : ∀ s : T, s ∈ H_tor ↔ χ_of s ∈ a.polRange) (hHtor_card : Nat.card H_tor = d)
    (hcompat : ∀ s : T, ∀ y : Y, evalChar (χ_of s) y.1 = evalChar (a.φ y) (x_of s))
    (hx_pow : ∀ s : T, (x_of s) ^ (Fintype.card T) = (y_of s).1)
    (hφ_pow : ∀ s : T, a.φ (y_of s) = (Fintype.card T : ℤ) • χ_of s)
    (hχ_add : ∀ s₁ s₂ : T, χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂) ∈ a.polRange)
    (θ : T → ThetaSpace a) (hθ0_ne : (θ 0).1 ≠ 0) (hθ_Lg : ∀ l ∈ Lg, θ l = θ 0)
    (hθ_shift : ∀ s t : T, thetaTranslate (x_of s) (χ_of s) (c_of s) (θ t).1 = (c s t : K) • (θ (s + t)).1)
    (hθ0_even : ∃ ε : Kˣ, invertLaurent χ₀ (θ 0).1 = (ε : K) • (θ 0).1)
    (h_orth : ∀ χ : Fin g → ℤ,
      (∀ (l : Lg) (y : Y), χ_of l.1 = a.φ y → evalChar χ (x_of l.1) = evalChar χ y.1) →
      χ ∈ (AddSubgroup.closure (Set.range fun l : Lg ↦ χ_of l.1)) ⊔ a.polRange)
    {ι : Type*} [Fintype ι] (hcard2 : Fintype.card ι = 2 ^ (2 * g))
    (x2 : ι → Fin g → Kˣ) (y2 : ι → Y) (hx2 : ∀ δ : ι, (x2 δ) ^ 2 = (y2 δ).1)
    (h_fiber : ∀ q : Y ⧸ EntireAutomorphyFactor.twoCosetSubgroup Y,
      Nat.card {δ : ι // QuotientGroup.mk (y2 δ) = q} = 2 ^ g)
    (h_one : ∀ δ : ι, y2 δ ∈ EntireAutomorphyFactor.twoCosetSubgroup Y → y2 δ = 1) :
    let E₀ := (∏ δ : ι, (Polynomial.X - Polynomial.C (a.rigidTwoVal χ₀ (θ 0).1 (x2 δ) (y2 δ)))).coeff (2 ^ (2 * g) - 2 ^ g)
    let Θ : T → K := fun s ↦ (EntireLaurent.eval (L := K) 1 (θ s).1) ^ (4 * 2 ^ g)
    (E₀ ≠ 0 ∧ ∀ s : T, ‖Θ s‖ < ‖E₀‖) ∨
    (Θ 0 ≠ 0 ∧ ∃ H : AddSubgroup T, H ≠ ⊤ ∧
      (∀ s : T, s ∉ H → ‖Θ s‖ < ‖Θ 0‖) ∧
      (∀ s : T, s ∈ H → ‖Θ s‖ = ‖Θ 0‖ ∧ ‖(Θ s / Θ 0) ^ (2 * Fintype.card T) - 1‖ < 1) ∧
      (‖E₀‖ = ‖Θ 0‖ ∧ ‖(E₀ / Θ 0) ^ (8 * Fintype.card T) - 1‖ < 1)) := by
  classical
  intro E₀ Θ
  have hT_pos : 0 < Fintype.card T := by obtain ⟨m, hm⟩ := hT_odd; omega
  have hθs_eq : ∀ s : T, (θ s).1 = thetaTranslate (x_of s) (χ_of s) (c_of s) (θ 0).1 := fun s ↦ by
    have hs := hθ_shift s 0; rw [add_zero, (c s).map_zero_eq_one, one_smul] at hs; exact hs.symm
  have hnorm_c : ∀ s : T, ‖(c_of s : K)‖ = Real.exp (-((1 / 2 : ℝ) * (∑ i : Fin g, (χ₀ i : ℝ) * logNorm (x_of s) i) +
      (1 / 2 : ℝ) * (∑ i : Fin g, (χ_of s i : ℝ) * logNorm (x_of s) i))) := fun s ↦
    norm_c_of_thetaTranslate_iterate_eq χ₀ hsym hT_pos (hx_pow s) (hφ_pow s) hθ0_ne (θ 0).2
      (iterate_thetaTranslate_eq_self hT_odd x_of χ_of c_of c θ hθ_shift s)
  have hθ0_U : ∀ l : Lg, thetaTranslate (x_of l.1) (χ_of l.1) (c_of l.1) (θ 0).1 = (θ 0).1 := fun l ↦ by
    rw [← hθs_eq l.1, hθ_Lg l.1 l.2]
  obtain ⟨hL₀_pol, hL₀_odd, χ_star, C₀, hχ_star, hθ₀_supp, hθ₀_val⟩ :=
    exists_coset_and_val_of_lagrangian_invariant ha χ₀ hsym hpol_odd Lg
      (fun l ↦ x_of l.1) (fun l ↦ χ_of l.1) (fun l ↦ c_of l.1) (fun l ↦ hcompat l.1) (fun l ↦ hnorm_c l.1)
      (θ 0).2 hθ0_ne hθ0_U hθ0_even h_orth
  let L₀ := (AddSubgroup.closure (Set.range fun l : Lg ↦ χ_of l.1)) ⊔ a.polRange
  obtain ⟨q₀, hq₀, _⟩ := a.existsUnique_mod_two_coset ha hpol_odd χ₀
  let S_dom : Finset ι := Finset.univ.filter fun δ : ι ↦ QuotientGroup.mk (y2 δ) = q₀
  have hS_card : S_dom.card = 2 ^ g := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact h_fiber q₀
  have hS_dom : ∀ δ : ι, δ ∈ S_dom ↔ ∃ m₀ : Fin g → ℤ, 2 • m₀ + χ₀ + a.φ (y2 δ) = 0 := fun δ ↦ by
    simp only [S_dom, Finset.mem_filter, Finset.mem_univ, true_and, hq₀]
  have hE0_norm : ‖E₀‖ = Real.exp (-4 * (2 ^ g : ℝ) * C₀) := by
    simpa [E₀, hcard2] using (a.norm_E0_eq ha χ₀ hsym hL₀_pol hL₀_odd χ_star hχ_star C₀ x2 y2 hx2 S_dom hS_card hS_dom hθ₀_supp hθ₀_val).2
  by_cases heven : ∃ μ : Fin g → ℤ, χ₀ = 2 • μ
  · right
    obtain ⟨μ, hμ⟩ := heven
    have hΘ0_norm_eval : ‖EntireLaurent.eval (L := K) 1 (θ 0).1‖ = Real.exp (-C₀) :=
      (a.even_cusp_theta_eval_one ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ hθ₀_supp hθ₀_val).2.2
    have hΘ0_norm : ‖Θ 0‖ = Real.exp (-4 * (2 ^ g : ℝ) * C₀) := by
      dsimp only [Θ]
      rw [norm_pow, hΘ0_norm_eval, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    have hΘ0_ne : Θ 0 ≠ 0 := norm_pos_iff.mp (hΘ0_norm ▸ Real.exp_pos _)
    refine ⟨hΘ0_ne, Lg ⊔ H_tor, sup_ne_top_of_torsion_le Lg H_tor hLg_card hHtor_card
      (Nat.card_eq_fintype_card.trans hT_card) hr1 hr_dvd hTr_le, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
    · have hχs : χ_of s ∉ L₀ := fun hmem ↦ hs (mem_sup_of_char_mem_L0 a Lg H_tor χ_of hχ_add hHtor_def hmem)
      have hlt := a.even_cusp_thetaTranslate_eval_one_lt ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ
        hθ₀_supp hθ₀_val hχs (hcompat s) (hnorm_c s)
      rw [← hθs_eq s] at hlt
      dsimp only [Θ]
      rw [norm_pow, hΘ0_norm]
      exact (pow_lt_pow_left₀ hlt (norm_nonneg _) (by positivity)).trans_eq
        (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring)
    · obtain ⟨l, hl, h, hh, rfl⟩ := AddSubgroup.mem_sup.mp hs
      obtain ⟨y, hy⟩ := a.mem_polRange.mp ((hHtor_def h).mp hh)
      let x' : Fin g → Kˣ := x_of h * y.1⁻¹
      let c' : Kˣ := c_of h * evalChar (-a.φ y) (x_of h) * a.d y⁻¹
      have hU_eq : ∀ f ∈ ThetaSpace a, thetaTranslate (x_of h) (χ_of h) (c_of h) f = thetaTranslate x' 0 c' f :=
        fun f hf ↦ by rw [← hy]; exact thetaTranslate_eq_zero_char_of_mem_polRange (x_of h) y (c_of h) hf
      have hiter_eq : ∀ k : ℕ, (thetaTranslate x' 0 c')^[k] (θ 0).1 =
          (thetaTranslate (x_of h) (χ_of h) (c_of h))^[k] (θ 0).1 ∧
          (thetaTranslate (x_of h) (χ_of h) (c_of h))^[k] (θ 0).1 ∈ ThetaSpace a := by
        intro k; induction k with
        | zero => exact ⟨rfl, (θ 0).2⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
          exact ⟨(hU_eq _ ih.2).symm, thetaTranslate_mem_thetaSpace a (c_of h) (hcompat h) ih.2⟩
      have hx'_pow : x' ^ Fintype.card T = 1 := by
        have hy_pow : y ^ Fintype.card T = y_of h := ha.2.1 <| by
          rw [← zpow_natCast y (Fintype.card T), a.φ_zpow, hy, hφ_pow h]
        dsimp only [x']
        rw [mul_pow, hx_pow h, inv_pow, ← Subgroup.coe_pow, hy_pow, mul_inv_cancel]
      have hiter_T : (thetaTranslate x' 0 c')^[Fintype.card T] (θ 0).1 = (θ 0).1 :=
        (hiter_eq (Fintype.card T)).1.trans (iterate_thetaTranslate_eq_self hT_odd x_of χ_of c_of c θ hθ_shift h)
      obtain ⟨hc'_pow, hc'_norm⟩ := pow_eq_one_of_thetaTranslate_iterate_eq hT_pos hx'_pow hθ0_ne hiter_T
      have hcompat' : ∀ z : Y, (1 : Kˣ) = evalChar (a.φ z) x' := fun z ↦ by
        have hinv : evalChar (a.φ z) y.1⁻¹ = (evalChar (a.φ z) y.1)⁻¹ := by
          simp only [evalChar, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]
        dsimp only [x']
        rw [evalChar_mul, hinv, a.pairing_symm z y, hy, ← hcompat h z, mul_inv_cancel]
      have hlogx' : ∀ i : Fin g, logNorm x' i = 0 := fun i ↦ by
        have h1 := congrArg (logNorm (K := K)) (show x' ^ (Fintype.card T : ℤ) = 1 by simpa using hx'_pow)
        rw [logNorm_zpow, show logNorm (1 : Fin g → Kˣ) = 0 from by ext j; simp [logNorm]] at h1
        have hi := congrFun h1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        exact mul_eq_zero.mp hi |>.resolve_left (Nat.cast_ne_zero.mpr hT_pos.ne')
      have hc'_formula : ‖(c' : K)‖ = Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin g, (χ₀ i : ℝ) * logNorm x' i)) := by
        rw [hc'_norm]; simp_rw [hlogx']; simp
      have hsub_h := a.even_cusp_thetaTranslate_eval_one_zero ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ
        hθ₀_supp hθ₀_val hcompat' hc'_formula
      have hθ_lh : (θ (l + h)).1 = c h (-l) • thetaTranslate x' 0 c' (θ 0).1 := by
        have hs' := hθ_shift h l
        have hc0 : c h l ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← (c h).map_add_eq_mul, add_neg_cancel, (c h).map_zero_eq_one])
        rw [hθ_Lg l hl, add_comm h l, hU_eq (θ 0).1 (θ 0).2] at hs'
        rw [hs', smul_smul, ← addChar_inv_eq_neg, inv_mul_cancel₀ hc0, one_smul]
      obtain ⟨hev_pow, hev_norm⟩ := norm_evalChar_eq_one_of_pow hT_pos hx'_pow (-μ)
      have hcl_pow : c h (-l) ^ Fintype.card T = 1 := addChar_pow_card_eq_one (c h) (-l)
      have hcl_norm : ‖c h (-l)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hT_pos.ne').mp (by rw [← norm_pow, hcl_pow, norm_one])
      let ζ₁ : K := c h (-l) * (c' : K) * (evalChar (-μ) x').val
      have hζ₁_norm : ‖ζ₁‖ = 1 := by simp [ζ₁, norm_mul, hcl_norm, hc'_norm, hev_norm]
      have hζ₁_pow : ζ₁ ^ Fintype.card T = 1 := by simp [ζ₁, mul_pow, hcl_pow, ← Units.val_pow_eq_pow_val, hc'_pow, hev_pow]
      have hΘ0_eval_ne : EntireLaurent.eval (L := K) 1 (θ 0).1 ≠ 0 := norm_pos_iff.mp (hΘ0_norm_eval ▸ Real.exp_pos _)
      have hw₁_sub : ‖EntireLaurent.eval (L := K) 1 (θ (l + h)).1 / EntireLaurent.eval (L := K) 1 (θ 0).1 - ζ₁‖ < 1 := by
        have heval_lh : EntireLaurent.eval (L := K) 1 (θ (l + h)).1 - ζ₁ * EntireLaurent.eval (L := K) 1 (θ 0).1 =
            c h (-l) * (EntireLaurent.eval (L := K) 1 (thetaTranslate x' 0 c' (θ 0).1) -
              (c' : K) * (evalChar (-μ) x').val * EntireLaurent.eval (L := K) 1 (θ 0).1) := by
          rw [hθ_lh, EntireLaurent.eval_smul, smul_eq_mul]; dsimp only [ζ₁]; ring
        rw [← mul_div_cancel_right₀ ζ₁ hΘ0_eval_ne, ← sub_div, norm_div, heval_lh, norm_mul, hcl_norm, one_mul,
          div_lt_one (norm_pos_iff.mpr hΘ0_eval_ne), hΘ0_norm_eval]
        exact hsub_h
      have hw₁_norm : ‖EntireLaurent.eval (L := K) 1 (θ (l + h)).1 / EntireLaurent.eval (L := K) 1 (θ 0).1‖ = 1 :=
        (norm_pow_sub_one_lt_of_sub_unit_lt hw₁_sub hζ₁_norm hζ₁_pow).1
      have hw_sub : ‖Θ (l + h) / Θ 0 - ζ₁ ^ (4 * 2 ^ g)‖ < 1 := by
        dsimp only [Θ]; rw [← div_pow]; exact norm_pow_sub_pow_lt_one hw₁_norm.le hζ₁_norm.le hw₁_sub (4 * 2 ^ g)
      have hζ_norm : ‖ζ₁ ^ (4 * 2 ^ g)‖ = 1 := by rw [norm_pow, hζ₁_norm, one_pow]
      have hζ_pow : (ζ₁ ^ (4 * 2 ^ g)) ^ (2 * Fintype.card T) = 1 := by
        rw [← pow_mul, show 4 * 2 ^ g * (2 * Fintype.card T) = Fintype.card T * (8 * 2 ^ g) by ring, pow_mul, hζ₁_pow, one_pow]
      obtain ⟨hnorm_r, hpow_lt⟩ := norm_pow_sub_one_lt_of_sub_unit_lt hw_sub hζ_norm hζ_pow
      exact ⟨by rw [← div_mul_cancel₀ (Θ (l + h)) hΘ0_ne, norm_mul, hnorm_r, one_mul], hpow_lt⟩
    · have hS_one : ∀ δ ∈ S_dom, y2 δ = 1 := fun δ hδ ↦ h_one δ <|
        (a.phi_mod_two_mem_zpow_iff ha hpol_odd (y2 δ)).mp fun i ↦ by
          obtain ⟨m₀, hm₀⟩ := (hS_dom δ).mp hδ
          have hi := congrFun hm₀ i; simp only [Pi.add_apply, two_nsmul, Pi.zero_apply, hμ] at hi
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨-(m₀ i + μ i), by omega⟩
      have hE0_sub := a.even_cusp_E0_sub_pow_lt ha χ₀ hsym hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ x2 y2 hx2
        S_dom hS_card hS_dom hS_one hθ₀_supp hθ₀_val
      have hsub1 : ‖E₀ / Θ 0 - (-1 : K) ^ (2 ^ g)‖ < 1 := by
        have hunit : (-1 : K) ^ (2 ^ g) * (E₀ / Θ 0 - (-1 : K) ^ (2 ^ g)) = ((-1 : K) ^ (2 ^ g) * E₀ - Θ 0) / Θ 0 := by
          rw [mul_sub, ← pow_add, show 2 ^ g + 2 ^ g = 2 * 2 ^ g by ring, pow_mul, neg_one_sq, one_pow]; field_simp
        have hnorm_unit : ‖(-1 : K) ^ (2 ^ g)‖ = 1 := by simp
        calc ‖E₀ / Θ 0 - (-1 : K) ^ (2 ^ g)‖
            = ‖(-1 : K) ^ (2 ^ g)‖ * ‖E₀ / Θ 0 - (-1 : K) ^ (2 ^ g)‖ := by rw [hnorm_unit, one_mul]
          _ = ‖(-1 : K) ^ (2 ^ g) * E₀ - Θ 0‖ / ‖Θ 0‖ := by rw [← norm_mul, hunit, norm_div]
          _ < 1 := by rw [div_lt_one (norm_pos_iff.mpr hΘ0_ne), hΘ0_norm]; simpa [E₀, Θ, hcard2] using hE0_sub
      obtain ⟨hnorm_r, hpow_lt⟩ := norm_pow_sub_one_lt_of_sub_unit_lt hsub1 (M := 8 * Fintype.card T) (by simp)
        (by rw [← pow_mul, show 2 ^ g * (8 * Fintype.card T) = 2 * (4 * 2 ^ g * Fintype.card T) by ring, pow_mul, neg_one_sq, one_pow])
      exact ⟨by rw [← div_mul_cancel₀ E₀ hΘ0_ne, norm_mul, hnorm_r, one_mul], hpow_lt⟩
  · left
    have hE0_ne : E₀ ≠ 0 := norm_pos_iff.mp (hE0_norm ▸ Real.exp_pos _)
    refine ⟨hE0_ne, fun s ↦ ?_⟩
    obtain ⟨hsupp_s, hval_s⟩ := a.thetaTranslate_val_formula ha χ₀ χ_star C₀ hθ₀_supp hθ₀_val (hcompat s) (hnorm_c s)
    have hle_s : ∀ m : Fin g → ℤ, ‖(θ s).1.coeff m‖ ≤
        Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))) := fun m ↦ by
      rw [hθs_eq s]
      by_cases hm : m - (χ_star + χ_of s) ∈ L₀
      · exact (hval_s m hm).le
      · simp [hsupp_s m hm, (Real.exp_pos _).le]
    simpa [Θ, hE0_norm] using (a.odd_cusp_norm_eval_one_lt ha χ₀ C₀ heven hle_s).2

end Dichotomy

end Lib.AlgebraicGeometry.Degeneration
