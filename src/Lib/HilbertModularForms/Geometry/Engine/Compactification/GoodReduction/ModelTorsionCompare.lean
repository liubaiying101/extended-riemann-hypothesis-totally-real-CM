module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.LineBundlePow
public import Lib.Shimura.ArcExtension
public import Lib.Shimura.GoodReduction.TorsionSizes
import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.CanonicalTriv
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Torsion Valuation Comparison via Canonical Trivializations

Provides `sizeAt_le_of_frame_torsion`: compares `sizeAt` at two `m`-torsion points using an
isomorphism `L₀ ≅ M_ℂ` over `A_ℂ` and a canonical trivialization frame on
`[m]^* M_ℂ ⊗ M_ℂ^{-m²}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory Over
open Lib.HilbertModularForms New New.LineBundle New.ThetaTori New.Variety
open scoped NNReal

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma val_eq_one_of_pow_eq_one {v : Valuation ℂ ℝ≥0} {c : ℂ} {n : ℕ}
    (hn : n ≠ 0) (hc : c ^ n = 1) : v c = 1 := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (pow_lt_one₀ zero_le hlt hn).ne (by rw [← map_pow, hc, map_one])
  · exact (one_lt_pow₀ hgt hn).ne' (by rw [← map_pow, hc, map_one])

/-- Compare `sizeAt` at two torsion points `y` and `x` killed by `m ≠ 0` using an isomorphism
`L₀ ≅ M_ℂ` over `A_ℂ` and a canonical trivialization frame `w_M` of `[m]^* M_ℂ ⊗ M_ℂ^{-m²}`. -/
lemma sizeAt_le_of_frame_torsion
    {V : Type} [FinComplexSpace V]
    {A_ℂ : Over (Spec (.of ℂ))} [New.IsAbelianScheme A_ℂ]
    {u : Uniformisation A_ℂ V} {α κ : Type}
    {L₀ : LineBundle A_ℂ.left α} {M_ℂ : LineBundle A_ℂ.left κ}
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → α → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L₀ B χ θ)
    (h_chi_sq : ∀ l ∈ u.lattice, χ l ^ 2 = 1)
    (u_iso : α × κ → PointFn A_ℂ.left) (hu_iso : (L₀.mul M_ℂ.inv).IsFrame u_iso)
    {Φ : M_ℂ.H0 ℂ →ₗ[ℂ] L₀.H0 ℂ} (hΦ : IsPullbackVia L₀ M_ℂ (𝟙 A_ℂ.left) Φ u_iso)
    (v : Valuation ℂ NNReal) (F_M : M_ℂ.H0 ℂ)
    {m : ℕ} (hm : m ≠ 0)
    {w_M : κ × κ → PointFn A_ℂ.left}
    (hw_M : ((M_ℂ.pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow M_ℂ (m ^ 2)).inv).IsFrame w_M)
    {y x l_y l_x : V} (hl_y : l_y ∈ u.lattice) (hl_x : l_x ∈ u.lattice)
    (hy : m • y = l_y) (hx : m • x = l_x)
    {q₁ q_y q_x : κ}
    (hq₁ : LandsIn (atGeneric u.expMap 0) (M_ℂ.opens q₁))
    (hq_y : LandsIn (atGeneric u.expMap y) (M_ℂ.opens q_y))
    (hq_x : LandsIn (atGeneric u.expMap x) (M_ℂ.opens q_x))
    (hv_wy : v (w_M (q₁, q_y) (.of ℂ) (atGeneric u.expMap y)) = 1)
    (hv_wx : v (w_M (q₁, q_x) (.of ℂ) (atGeneric u.expMap x)) = 1)
    (hv_Fy : v (F_M.val q_y (.of ℂ) (atGeneric u.expMap y)) ≤ 1)
    (hv_Fx : v (F_M.val q_x (.of ℂ) (atGeneric u.expMap x)) = 1) :
    B.sizeAt v (thetaEval h (Φ F_M)) ⟨y, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, hy ▸ hl_y⟩⟩ ≤
      B.sizeAt v (thetaEval h (Φ F_M)) ⟨x, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, hx ▸ hl_x⟩⟩ := by
  let B₁ := (L₀.pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow L₀ (m ^ 2)).inv
  let B₂ := (M_ℂ.pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow M_ℂ (m ^ 2)).inv
  let u_inv : α × κ → PointFn A_ℂ.left := fun p A t ↦ Ring.inverse (u_iso p A t)
  have hu_inv : (L₀.mul M_ℂ.inv).inv.IsFrame u_inv := hu_iso.inv
  have hu_inv_pow : (lineBundlePow (L₀.mul M_ℂ.inv).inv (m ^ 2)).IsFrame (fun p ↦ u_inv p ^ (m ^ 2)) :=
    ⟨isSection_pow hu_inv.1 (m ^ 2), fun p A t ht ↦ (hu_inv.2 p A t ht).pow (m ^ 2)⟩
  let ψ : (α × α) × (κ × κ) → PointFn A_ℂ.left := fun ((p, j), (a₁, a₂)) ↦
    (u_iso (p, a₁)).pull (m • 𝟙 A_ℂ).left * (u_inv (j, a₂)) ^ (m ^ 2)
  have hψ : ((B₁.mul B₂.inv).pull (𝟙 A_ℂ.left)).IsFrame ψ := by
    refine ((hu_iso.pull (m • 𝟙 A_ℂ).left).mul hu_inv_pow).comp_of_le
      (fun ((p, j), (a₁, a₂)) ↦ ((p, a₁), (j, a₂))) ?_ ?_
    · rintro ⟨⟨p, j⟩, ⟨a₁, a₂⟩⟩
      simp only [B₁, B₂, LineBundle.pull_opens, LineBundle.mul_opens, LineBundle.inv_opens,
        lineBundlePow_opens, Scheme.Hom.id_preimage]
      exact le_of_eq (inf_inf_inf_comm _ _ _ _)
    · rintro ⟨⟨p, j⟩, ⟨a₁, a₂⟩⟩ ⟨⟨p', j'⟩, ⟨a₁', a₂'⟩⟩ A t _ _
      simp only [B₁, B₂, LineBundle.pull_transition, LineBundle.mul_transition,
        LineBundle.inv_transition, lineBundlePow_transition, PointFn.pull, Pi.mul_apply,
        Pi.pow_apply, Category.comp_id]
      ring
  obtain ⟨w_L, _, hw_L_eq, hw_L_frame⟩ := exists_section_mul (𝟙 A_ℂ.left) hψ.1 hw_M.1 (by simp)
  have hw_L : B₁.IsFrame w_L := hw_L_frame hψ hw_M
  have h_chi : ∀ l ∈ u.lattice, χ (m • l) = χ l ^ (m ^ 2) :=
    fun l hl ↦ isAppellHumbert_apply_nsmul_eq_pow_sq_of_sq_eq_one h.isAppellHumbert h_chi_sq m hl
  obtain ⟨p₀, hp₀⟩ := (h.hasFieldCoords 0).exists_ne_zero
  obtain ⟨j_y, hj_y⟩ := (h.hasFieldCoords y).exists_ne_zero
  obtain ⟨j_x, hj_x⟩ := (h.hasFieldCoords x).exists_ne_zero
  have hat_m (z l : V) (hl : l ∈ u.lattice) (hz : m • z = l) :
      atGeneric u.expMap z ≫ (m • 𝟙 A_ℂ).left = atGeneric u.expMap 0 := by
    change (u.expMap z).left ≫ (m • 𝟙 A_ℂ).left = (u.expMap 0).left
    rw [← Over.comp_left, AddMonObj.comp_nsmul, Category.comp_id, ← map_nsmul, hz,
      (u.eq_zero_iff l).1 hl, map_zero]
  have hp_m (z l : V) (hl : l ∈ u.lattice) (hz : m • z = l) :
      θ (m • z) p₀ = χ l * Complex.exp ((m : ℂ) ^ 2 * B z z / 2) * θ 0 p₀ := by
    have hB : B l l = (m : ℂ) ^ 2 * B z z := by
      rw [← hz]; simp only [map_nsmul, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul]; ring
    calc θ (m • z) p₀ = θ (0 + l) p₀ := by rw [zero_add, hz]
      _ = χ l * Complex.exp (B l 0 + B l l / 2) * θ 0 p₀ := (h.mem_thetaSpace p₀).2 l hl 0
      _ = _ := by rw [map_zero, zero_add, hB]
  have hp_m_y := hp_m y l_y hl_y hy; have hp_m_x := hp_m x l_x hl_x hx
  have hne_y : θ (m • y) p₀ ≠ 0 := by
    rw [hp_m_y]; exact mul_ne_zero (mul_ne_zero (h.isAppellHumbert.ne_zero hl_y) (Complex.exp_ne_zero _)) hp₀
  have hne_x : θ (m • x) p₀ ≠ 0 := by
    rw [hp_m_x]; exact mul_ne_zero (mul_ne_zero (h.isAppellHumbert.ne_zero hl_x) (Complex.exp_ne_zero _)) hp₀
  have hratio := (frame_theta_ratio_const h h_chi hw_L hne_y hj_y hp₀ hp₀).trans
    (frame_theta_ratio_const h h_chi hw_L hne_x hj_x hp₀ hp₀).symm
  rw [hp_m_y, hp_m_x, div_eq_div_iff (pow_ne_zero _ hj_y) (pow_ne_zero _ hj_x)] at hratio
  have hratio' : w_L (p₀, j_y) (.of ℂ) (atGeneric u.expMap y) * χ l_y *
        Complex.exp ((m : ℂ) ^ 2 * B y y / 2) * θ x j_x ^ (m ^ 2) =
      w_L (p₀, j_x) (.of ℂ) (atGeneric u.expMap x) * χ l_x *
        Complex.exp ((m : ℂ) ^ 2 * B x x / 2) * θ y j_y ^ (m ^ 2) :=
    mul_right_cancel₀ hp₀ (by linear_combination hratio)
  let F := Φ F_M
  have hy_eval : thetaEval h F y = F.val j_y (.of ℂ) (atGeneric u.expMap y) * θ y j_y := by
    rw [(thetaEval_eq_iff h F (thetaEval h F)).mp rfl j_y y hj_y, div_mul_cancel₀ _ hj_y]
  have hx_eval : thetaEval h F x = F.val j_x (.of ℂ) (atGeneric u.expMap x) * θ x j_x := by
    rw [(thetaEval_eq_iff h F (thetaEval h F)).mp rfl j_x x hj_x, div_mul_cancel₀ _ hj_x]
  have h_w_F (z l : V) (hl : l ∈ u.lattice) (hz : m • z = l) (j : α) (hj : θ z j ≠ 0) (q : κ)
      (hq : LandsIn (atGeneric u.expMap z) (M_ℂ.opens q)) :
      w_L (p₀, j) (.of ℂ) (atGeneric u.expMap z) * (F.val j (.of ℂ) (atGeneric u.expMap z)) ^ (m ^ 2) =
        u_iso (p₀, q₁) (.of ℂ) (atGeneric u.expMap 0) *
          w_M (q₁, q) (.of ℂ) (atGeneric u.expMap z) *
          (F_M.val q (.of ℂ) (atGeneric u.expMap z)) ^ (m ^ 2) := by
    have hL_p₀ : LandsIn (atGeneric u.expMap 0) (L₀.opens p₀) :=
      ((h.hasFieldCoords 0).landsIn_iff_isUnit p₀).2 hp₀.isUnit
    have hL_j : LandsIn (atGeneric u.expMap z) (L₀.opens j) :=
      ((h.hasFieldCoords z).landsIn_iff_isUnit j).2 hj.isUnit
    have hB₁ : LandsIn (atGeneric u.expMap z ≫ 𝟙 A_ℂ.left) (B₁.opens (p₀, j)) := by
      rw [Category.comp_id]
      exact landsIn_inf.2 ⟨fun pt hpt ↦ by
        change (atGeneric u.expMap z ≫ (m • 𝟙 A_ℂ).left) pt ∈ L₀.opens p₀
        rw [hat_m z l hl hz]; exact hL_p₀ hpt, hL_j⟩
    have hB₂ : LandsIn (atGeneric u.expMap z ≫ 𝟙 A_ℂ.left) (B₂.opens (q₁, q)) := by
      rw [Category.comp_id]
      exact landsIn_inf.2 ⟨fun pt hpt ↦ by
        change (atGeneric u.expMap z ≫ (m • 𝟙 A_ℂ).left) pt ∈ M_ℂ.opens q₁
        rw [hat_m z l hl hz]; exact hq₁ hpt, hq⟩
    have h_wl := hw_L_eq (p₀, j) (q₁, q) (.of ℂ) (atGeneric u.expMap z) hB₁ hB₂
    rw [Category.comp_id] at h_wl
    have hu_unit : IsUnit (u_iso (j, q) (.of ℂ) (atGeneric u.expMap z)) :=
      hu_iso.2 (j, q) (.of ℂ) (atGeneric u.expMap z) (landsIn_inf.2 ⟨hL_j, hq⟩)
    rw [h_wl, hΦ.2 F_M j q (.of ℂ) (atGeneric u.expMap z) hL_j hq]
    dsimp only [ψ, PointFn.pull, u_inv, Pi.mul_apply, Pi.pow_apply]
    rw [hat_m z l hl hz, mul_pow, Ring.inverse_eq_inv', inv_pow]
    calc (u_iso (p₀, q₁) (.of ℂ) (atGeneric u.expMap 0) *
            ((u_iso (j, q) (.of ℂ) (atGeneric u.expMap z)) ^ (m ^ 2))⁻¹ *
            w_M (q₁, q) (.of ℂ) (atGeneric u.expMap z)) *
          (u_iso (j, q) (.of ℂ) (atGeneric u.expMap z) ^ (m ^ 2) *
            F_M.val q (.of ℂ) (atGeneric u.expMap z) ^ (m ^ 2))
        = u_iso (p₀, q₁) (.of ℂ) (atGeneric u.expMap 0) * w_M (q₁, q) (.of ℂ) (atGeneric u.expMap z) *
            F_M.val q (.of ℂ) (atGeneric u.expMap z) ^ (m ^ 2) *
            (((u_iso (j, q) (.of ℂ) (atGeneric u.expMap z)) ^ (m ^ 2))⁻¹ *
              u_iso (j, q) (.of ℂ) (atGeneric u.expMap z) ^ (m ^ 2)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hu_unit.ne_zero), mul_one]
  have hid : u_iso (p₀, q₁) (.of ℂ) (atGeneric u.expMap 0) *
        (w_M (q₁, q_y) (.of ℂ) (atGeneric u.expMap y) * χ l_y *
          Complex.exp ((m : ℂ) ^ 2 * B y y / 2) *
          (F_M.val q_y (.of ℂ) (atGeneric u.expMap y)) ^ (m ^ 2) * thetaEval h F x ^ (m ^ 2)) =
      u_iso (p₀, q₁) (.of ℂ) (atGeneric u.expMap 0) *
        (w_M (q₁, q_x) (.of ℂ) (atGeneric u.expMap x) * χ l_x *
          Complex.exp ((m : ℂ) ^ 2 * B x x / 2) *
          (F_M.val q_x (.of ℂ) (atGeneric u.expMap x)) ^ (m ^ 2) * thetaEval h F y ^ (m ^ 2)) := by
    rw [hy_eval, hx_eval, mul_pow, mul_pow]
    have hy' := h_w_F y l_y hl_y hy j_y hj_y q_y hq_y
    have hx' := h_w_F x l_x hl_x hx j_x hj_x q_x hq_x
    linear_combination (F.val j_y (.of ℂ) (atGeneric u.expMap y)) ^ (m ^ 2) *
      (F.val j_x (.of ℂ) (atGeneric u.expMap x)) ^ (m ^ 2) * hratio' -
      (χ l_y * Complex.exp ((m : ℂ) ^ 2 * B y y / 2) *
        (F.val j_x (.of ℂ) (atGeneric u.expMap x) * θ x j_x) ^ (m ^ 2)) * hy' +
      (χ l_x * Complex.exp ((m : ℂ) ^ 2 * B x x / 2) *
        (F.val j_y (.of ℂ) (atGeneric u.expMap y) * θ y j_y) ^ (m ^ 2)) * hx'
  have hu0_ne : u_iso (p₀, q₁) (.of ℂ) (atGeneric u.expMap 0) ≠ 0 :=
    (hu_iso.2 (p₀, q₁) (.of ℂ) (atGeneric u.expMap 0)
      (landsIn_inf.2 ⟨((h.hasFieldCoords 0).landsIn_iff_isUnit p₀).2 hp₀.isUnit, hq₁⟩)).ne_zero
  have hvid := congrArg v (mul_left_cancel₀ hu0_ne hid)
  have hv_l_y : v (χ l_y) = 1 := val_eq_one_of_pow_eq_one two_ne_zero (h_chi_sq l_y hl_y)
  have hv_l_x : v (χ l_x) = 1 := val_eq_one_of_pow_eq_one two_ne_zero (h_chi_sq l_x hl_x)
  simp only [map_mul, map_pow, hv_wx, hv_wy, hv_l_y, hv_l_x, hv_Fx, mul_one, one_mul, one_pow] at hvid
  have hexp_cancel (z : V) :
      v (Complex.exp ((m : ℂ) ^ 2 * B z z / 2)) * v (Complex.exp (-(B z z / 2))) ^ (m ^ 2) = 1 := by
    rw [← map_pow, ← map_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      show (m : ℂ) ^ 2 * B z z / 2 + ((m ^ 2 : ℕ) : ℂ) * -(B z z / 2) = 0 by push_cast; ring,
      Complex.exp_zero, map_one]
  have hpow :
      (B.sizeAt v (thetaEval h F) ⟨y, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, hy ▸ hl_y⟩⟩) ^ (m ^ 2) =
        (B.sizeAt v (thetaEval h F) ⟨x, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, hx ▸ hl_x⟩⟩) ^ (m ^ 2) *
          v (F_M.val q_y (.of ℂ) (atGeneric u.expMap y)) ^ (m ^ 2) := by
    have hsy : B.sizeAt v (thetaEval h F) ⟨y, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, hy ▸ hl_y⟩⟩ =
        v (Complex.exp (-(B y y / 2))) * v (thetaEval h F y) := by simp [LatticeForm.sizeAt, thetaShift_apply]
    have hsx : B.sizeAt v (thetaEval h F) ⟨x, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, hx ▸ hl_x⟩⟩ =
        v (Complex.exp (-(B x x / 2))) * v (thetaEval h F x) := by simp [LatticeForm.sizeAt, thetaShift_apply]
    rw [hsy, hsx, mul_pow, mul_pow]
    calc v (Complex.exp (-(B y y / 2))) ^ (m ^ 2) * v (thetaEval h F y) ^ (m ^ 2)
        = (v (Complex.exp ((m : ℂ) ^ 2 * B x x / 2)) * v (Complex.exp (-(B x x / 2))) ^ (m ^ 2)) *
            (v (Complex.exp (-(B y y / 2))) ^ (m ^ 2) * v (thetaEval h F y) ^ (m ^ 2)) := by
          rw [hexp_cancel x, one_mul]
      _ = v (Complex.exp (-(B x x / 2))) ^ (m ^ 2) * v (Complex.exp (-(B y y / 2))) ^ (m ^ 2) *
            (v (Complex.exp ((m : ℂ) ^ 2 * B x x / 2)) * v (thetaEval h F y) ^ (m ^ 2)) := by ring
      _ = v (Complex.exp (-(B x x / 2))) ^ (m ^ 2) * v (Complex.exp (-(B y y / 2))) ^ (m ^ 2) *
            (v (Complex.exp ((m : ℂ) ^ 2 * B y y / 2)) *
              v (F_M.val q_y (.of ℂ) (atGeneric u.expMap y)) ^ (m ^ 2) * v (thetaEval h F x) ^ (m ^ 2)) := by
          rw [hvid]
      _ = (v (Complex.exp ((m : ℂ) ^ 2 * B y y / 2)) * v (Complex.exp (-(B y y / 2))) ^ (m ^ 2)) *
            (v (Complex.exp (-(B x x / 2))) ^ (m ^ 2) * v (thetaEval h F x) ^ (m ^ 2) *
              v (F_M.val q_y (.of ℂ) (atGeneric u.expMap y)) ^ (m ^ 2)) := by ring
      _ = _ := by rw [hexp_cancel y, one_mul]
  exact (pow_le_pow_iff_left₀ zero_le zero_le (pow_ne_zero 2 hm)).mp
    (hpow ▸ mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hv_Fy))

end Lib.HilbertModularForms.Geometry.Engine
