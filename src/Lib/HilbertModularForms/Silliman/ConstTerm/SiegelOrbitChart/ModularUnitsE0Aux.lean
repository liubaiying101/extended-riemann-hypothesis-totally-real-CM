module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeries
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareConvergence
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Weight-6 Eisenstein Series: Definition, Ball Majorant & Splitting (`ModularUnitsE0Aux`)

Core helper lemmas and uniform ball majorant for the weight-`6` holomorphic Eisenstein series
`eisenstein6 E` attached to an arbitrary `ExactCuspStabilizer Γ L M_hi hL U hU hUL`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Metric NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

open SiegelAlgebraicity

section ModularUnitsE0Aux

variable {F : Type} [Field F] [NumberField F]

/-- `6 : ℤ` is even. -/
lemma even_six : Even (6 : ℤ) := ⟨3, rfl⟩

lemma absNorm_ideal_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (0 : ℝ) < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
  Rat.cast_pos.mpr <| lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))

section TotallyReal

variable [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma ball_im_ge {x₀ x : InfinitePlace F → ℂ} {m₀ r : ℝ}
    (hm : ∀ w, m₀ ≤ (x₀ w).im) (hx : x ∈ ball x₀ (2 * r)) (w : InfinitePlace F) :
    m₀ - 2 * r ≤ (x w).im := by
  have hdist : ‖x w - x₀ w‖ < 2 * r := by
    simpa [dist_eq_norm] using (dist_le_pi_dist x x₀ w).trans_lt (mem_ball.mp hx)
  have him : |(x w).im - (x₀ w).im| ≤ ‖x w - x₀ w‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (x w - x₀ w)
  linarith [(abs_le.mp (him.trans hdist.le)).1, hm w]

lemma denom_inv_four_le_of_pw (α : GL (Fin 2) F) (z z₀ : HilbertHalfSpace F)
    {C : ℝ} (_hC : 0 ≤ C)
    (hpw : ∀ w : InfinitePlace F,
      ‖UpperHalfPlane.denom (toGLReal w α) (z₀ w)‖ ≤
        C * ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) :
    (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^ (-4 : ℤ) ≤
      C ^ (4 * Fintype.card (InfinitePlace F)) *
        (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z₀ w)‖) ^ (-4 : ℤ) := by
  let g := Fintype.card (InfinitePlace F)
  set D_z := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖
  set D_0 := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z₀ w)‖
  have hDz : 0 < D_z := Finset.prod_pos fun _ _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have hD0 : 0 < D_0 := Finset.prod_pos fun _ _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have hcmp : D_0 ≤ C ^ g * D_z := by
    dsimp only [g, D_0, D_z]; rw [← Finset.card_univ, ← Finset.prod_const (b := C), ← Finset.prod_mul_distrib]
    gcongr with w
    exact hpw w
  have hp4 : D_0 ^ 4 ≤ (C ^ g * D_z) ^ 4 := pow_le_pow_left₀ hD0.le hcmp 4
  rw [mul_pow, ← pow_mul, mul_comm g 4] at hp4
  rw [zpow_neg, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, zpow_natCast,
    le_mul_inv_iff₀ (pow_pos hD0 4), inv_mul_eq_div, div_le_iff₀ (pow_pos hDz 4)]
  linarith

lemma denom_six_split_le {D_z D_lo D_0 C₄ : ℝ} (hDz : 0 < D_z) (hDlo : 0 < D_lo)
    (h1 : D_lo ≤ D_z) (h2 : D_z ^ (-4 : ℤ) ≤ C₄ * D_0 ^ (-4 : ℤ)) :
    D_z ^ (-6 : ℤ) ≤ D_lo ^ (-2 : ℤ) * C₄ * D_0 ^ (-4 : ℤ) := by
  have hp1 : D_z ^ (-2 : ℤ) ≤ D_lo ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hDlo 2) (pow_le_pow_left₀ hDlo.le h1 2)
  rw [show (-6 : ℤ) = -2 + -4 by rfl, zpow_add₀ hDz.ne']
  calc D_z ^ (-2 : ℤ) * D_z ^ (-4 : ℤ)
      ≤ D_lo ^ (-2 : ℤ) * (C₄ * D_0 ^ (-4 : ℤ)) :=
        mul_le_mul hp1 h2 (zpow_nonneg hDz.le _) (zpow_nonneg hDlo.le _)
    _ = _ := by ring

variable {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Any element `α ∈ cuspStab Γ` has trivial automorphy factor in any even weight `k`. -/
lemma automorphyFactor_eq_one_of_cuspStab (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) {α : Γ} (hα : α ∈ cuspStab Γ) (z : HilbertHalfSpace F) :
    automorphyFactor k α.1 z = 1 := by
  have h10 : (α.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := hα
  obtain ⟨u, _, hu_eq⟩ := E.hΓ_inf_unit_mem α.1 α.2 h10
  let a : F := (α.1 : Matrix (Fin 2) (Fin 2) F) 1 1
  have ha0 : a ≠ 0 := (upperTri_inv_entries h10).2.2.2.2
  have h00 : (α.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = ((u : 𝓞 F) : F) * a := by
    rw [← hu_eq, div_mul_cancel₀ _ ha0]
  have hdet : (α.1.det : F) = ((u : 𝓞 F) : F) * a * a := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h10]; ring
  have hu_norm : |(Algebra.norm ℚ ((u : 𝓞 F) : F) : ℝ)| = 1 := by
    have h3 : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) :=
      isUnit_iff_exists_inv.mpr ⟨Algebra.norm ℤ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]⟩
    have h4 : Algebra.norm ℚ ((u : 𝓞 F) : F) = (Algebra.norm ℤ (u : 𝓞 F) : ℚ) :=
      Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (u : 𝓞 F)
    rw [h4]; rcases Int.isUnit_iff.mp h3 with h | h <;> simp [h]
  have hdet_norm : |(Algebra.norm ℚ (α.1.det : F) : ℝ)| = 1 := E.hdet_norm α.1 α.2
  have ha_sq_abs : |(Algebra.norm ℚ a : ℝ)| ^ 2 = 1 := by
    have hmul : |(Algebra.norm ℚ (α.1.det : F) : ℝ)| =
        |(Algebra.norm ℚ ((u : 𝓞 F) : F) : ℝ)| * |(Algebra.norm ℚ a : ℝ)| ^ 2 := by
      rw [hdet, map_mul, map_mul, Rat.cast_mul, Rat.cast_mul, abs_mul, abs_mul, mul_assoc, ← sq]
    rw [hdet_norm, hu_norm, one_mul] at hmul; exact hmul.symm
  have ha_sq_C : ((Algebra.norm ℚ a : ℝ) : ℂ) ^ 2 = 1 := by
    have h1 : ((Algebra.norm ℚ a : ℝ) ^ 2 : ℝ) = 1 := by rw [← sq_abs]; exact ha_sq_abs
    exact_mod_cast h1
  have hdetF : detNormFactor k α.1 = 1 := by
    unfold detNormFactor; rw [hdet_norm, Real.one_rpow, Complex.ofReal_one]
  have hden_prod : ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w α.1) (z w) =
      ((Algebra.norm ℚ a : ℝ) : ℂ) := by
    rw [← prod_realEmb_eq_norm a, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun w _ ↦ by simp [UpperHalfPlane.denom, toGLReal, h10, a]
  obtain ⟨m, rfl⟩ := hk
  unfold automorphyFactor
  rw [hdetF, one_mul, Finset.prod_zpow, hden_prod, zpow_neg,
    show m + m = (2 : ℤ) * m by ring, zpow_mul,
    show ((Algebra.norm ℚ a : ℝ) : ℂ) ^ (2 : ℤ) = 1 from by simpa using ha_sq_C,
    one_zpow, inv_one]

/-- Right-coset-invariant Eisenstein summand `automorphyFactor k γ z` on `cuspStab Γ \ Γ`. -/
def eisQuotTerm (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) (k : ℤ) (hk : Even k) :
    Quotient (rightCosetSetoid (cuspStab Γ)) → HilbertHalfSpace F → ℂ :=
  Quotient.lift (fun γ : Γ ↦ automorphyFactor k γ.1) fun γ₁ γ₂ hrel ↦ by
    ext z
    have h1 : γ₁.1 = (γ₁ * γ₂⁻¹).1 * γ₂.1 := congrArg Subtype.val (by group : γ₁ = (γ₁ * γ₂⁻¹) * γ₂)
    have hα : slash k (γ₁ * γ₂⁻¹).1 (fun _ ↦ (1 : ℂ)) = fun _ ↦ 1 :=
      funext fun w ↦ by unfold slash; rw [automorphyFactor_eq_one_of_cuspStab E hk hrel w, one_mul]
    change automorphyFactor k γ₁.1 z = automorphyFactor k γ₂.1 z
    calc automorphyFactor k γ₁.1 z
        = slash k ((γ₁ * γ₂⁻¹).1 * γ₂.1) (fun _ ↦ (1 : ℂ)) z := by
            rw [h1]; unfold slash; ring
      _ = slash k γ₂.1 (slash k (γ₁ * γ₂⁻¹).1 (fun _ ↦ (1 : ℂ))) z := by
            rw [slash_mul k (E.hΓ_pos (γ₁ * γ₂⁻¹).2) (E.hΓ_pos γ₂.2)]
      _ = automorphyFactor k γ₂.1 z := by rw [hα]; unfold slash; ring

lemma eisQuotTerm_one (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) (z : HilbertHalfSpace F) : eisQuotTerm E k hk ⟦1⟧ z = 1 := by
  change automorphyFactor k 1 z = 1; simp [automorphyFactor, detNormFactor]

def eisRem6 (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) (z : HilbertHalfSpace F) : ℂ :=
  ∑' q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧}, eisQuotTerm E 6 even_six q.1 z

def eisenstein6 (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) (z : HilbertHalfSpace F) : ℂ :=
  ∑' q : Quotient (rightCosetSetoid (cuspStab Γ)), eisQuotTerm E 6 even_six q z

lemma eisQuotTerm_as_slash (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (q : Quotient (rightCosetSetoid (cuspStab Γ))) :
    eisQuotTerm E 6 even_six q = slash 6 (fiberRep q).1 (fun _ ↦ (1 : ℂ)) := by
  ext z; conv_lhs => rw [← fiberRep_mk q]
  change automorphyFactor 6 (fiberRep q).1 z = automorphyFactor 6 (fiberRep q).1 z * 1; ring

lemma norm_eisQuotTerm_eq (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (q : Quotient (rightCosetSetoid (cuspStab Γ))) (z : HilbertHalfSpace F) :
    ‖eisQuotTerm E 6 even_six q z‖ =
      (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) (z w)‖) ^ (-6 : ℤ) := by
  rw [eisQuotTerm_as_slash E q]
  change ‖automorphyFactor 6 (fiberRep q).1 z * (1 : ℂ)‖ = _
  rw [mul_one, norm_automorphyFactor_of_det_norm_one (E.hdet_norm _ (fiberRep q).2) z,
    ← Real.rpow_intCast]; norm_cast

/-- Uniform summable ball majorant for `eisRem6 E` on a polydisc inside `ℍ^F`. -/
lemma exists_eisRem6_ball_majorant (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (z₀ : HilbertHalfSpace F) :
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z₀ w).im
    let r : ℝ := m₀ / 4
    ∃ u : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧} → ℝ,
      Summable u ∧
      ∀ q (x : InfinitePlace F → ℂ), x ∈ ball (fun w ↦ (z₀ w : ℂ)) (2 * r) →
        ‖eisQuotTerm E 6 even_six q.1 (fun w ↦ UpperHalfPlane.ofComplex (x w))‖ ≤ u q := by
  intro m₀ r
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z₀ w).im_pos
  have hr_pos : 0 < r := by positivity
  let g : ℕ := Fintype.card (InfinitePlace F)
  let δ : ℝ := (FractionalIdeal.absNorm (E.I_row : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hδ_pos : 0 < δ := absNorm_ideal_pos E.I_row
  let K_bd : ℝ := (δ * (m₀ / 2) ^ g) ^ (-2 : ℤ) * (2 : ℝ) ^ (4 * g)
  let u : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧} → ℝ := fun q ↦
    K_bd * (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (z₀ w)‖) ^ (-4 : ℤ)
  refine ⟨u, ((summable_denom_inv_pow_four E z₀).subtype _).mul_left K_bd, fun q x hx ↦ ?_⟩
  have hxim (w : InfinitePlace F) : m₀ / 2 ≤ (x w).im := by
    have h1 := ball_im_ge (fun v ↦ by
      change m₀ ≤ (z₀ v).im
      exact Finset.inf'_le (fun u ↦ (z₀ u).im) (Finset.mem_univ v)) hx w
    dsimp only [r] at h1; linarith
  let z : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (x w)
  have hz_coe (w : InfinitePlace F) : (z w : ℂ) = x w := by
    simp [z, UpperHalfPlane.ofComplex_apply_of_im_pos (lt_of_lt_of_le (by positivity) (hxim w))]
  have hz_im (w : InfinitePlace F) : m₀ / 2 ≤ (z w).im := by
    rw [show (z w).im = (x w).im from congrArg Complex.im (hz_coe w)]; exact hxim w
  have hprod_im : (m₀ / 2) ^ g ≤ ∏ w : InfinitePlace F, (z w).im := by
    dsimp only [g]; rw [← Finset.card_univ, ← Finset.prod_const (b := m₀ / 2)]
    gcongr with w
    exact hz_im w
  have hden_shim : δ * (m₀ / 2) ^ g ≤
      ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w)‖ :=
    (mul_le_mul_of_nonneg_left hprod_im hδ_pos.le).trans
      (denom_prod_ge_of_c_ne_zero (E.hrow_mem _ (fiberRep q.1).2 1 0) (fiberRep_10_ne_zero q.2) z)
  have hden_pw (w : InfinitePlace F) :
      ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z₀ w)‖ ≤
        (2 : ℝ) * ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w)‖ := by
    have hdist : ‖(z w : ℂ) - (z₀ w : ℂ)‖ ≤ (z w).im := by
      rw [hz_coe w]
      have h1 : ‖x w - (z₀ w : ℂ)‖ < 2 * r := by
        simpa [dist_eq_norm] using (dist_le_pi_dist x (fun v ↦ (z₀ v : ℂ)) w).trans_lt (mem_ball.mp hx)
      have h2 := hz_im w; dsimp only [r] at h1; linarith
    have hle := denom_compare_le (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 0))
      (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 1)) (z w) (z₀ w)
    have hden_eq (τ : HilbertHalfSpace F) :
        UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (τ w) =
          (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
          (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
      simp [UpperHalfPlane.denom, toGLReal]
    rw [hden_eq z₀, hden_eq z]
    exact hle.trans (mul_le_mul_of_nonneg_right
      (by have := (div_le_one (z w).im_pos).mpr hdist; linarith) (norm_nonneg _))
  rw [norm_eisQuotTerm_eq]
  refine (denom_six_split_le (Finset.prod_pos fun _ _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _))
    (by positivity) hden_shim (denom_inv_four_le_of_pw (fiberRep q.1).1 z z₀ (by norm_num) hden_pw)).trans_eq ?_
  dsimp only [u, K_bd]; rw [show fiberRep q.1 = Quotient.out q.1 from ite_eq_right q.2]

lemma summable_norm_eisQuotTerm (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (z : HilbertHalfSpace F) :
    Summable fun q : Quotient (rightCosetSetoid (cuspStab Γ)) ↦ ‖eisQuotTerm E 6 even_six q z‖ := by
  obtain ⟨u, hu_sum, hu_bd⟩ := exists_eisRem6_ball_majorant E z
  let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z w).im
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos
  have hofC : (fun w ↦ UpperHalfPlane.ofComplex (z w : ℂ)) = z := funext fun w ↦ by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z w).im_pos]
  let S : Set (Quotient (rightCosetSetoid (cuspStab Γ))) := {⟦1⟧}
  have _ : Finite S := Set.finite_singleton _
  refine (summable_subtype_and_compl (s := S)).mp ⟨Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
    (hu_sum.comp_injective fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
  have h1 := hu_bd ⟨q.1, q.2⟩ (fun w ↦ (z w : ℂ)) (mem_ball_self (by positivity))
  rw [hofC] at h1; exact h1

lemma eisenstein6_eq_one_add_eisRem6 (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (z : HilbertHalfSpace F) : eisenstein6 E z = 1 + eisRem6 E z := by
  rw [eisenstein6, (summable_norm_eisQuotTerm E z).of_norm.tsum_eq_add_tsum_ite ⟦1⟧, eisQuotTerm_one]
  congr 1; unfold eisRem6
  rw [← tsum_subtype_eq_of_support_subset (s := {q | q ≠ ⟦1⟧})]
  · exact tsum_congr fun q ↦ ite_eq_right q.2
  · intro q hq; rintro rfl; simp at hq

end TotallyReal

end ModularUnitsE0Aux

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
