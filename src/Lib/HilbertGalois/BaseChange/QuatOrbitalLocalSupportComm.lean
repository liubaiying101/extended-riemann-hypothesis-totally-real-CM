module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalWildDiagTorus
import Lib.HilbertGalois.BaseChange.LocalWildNormTransfer
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Compact-mod-center structure and commensurability for local orbital sums

Proves:
* `localSupportAux_compactModCenter_open_compact`: for regular `γ ∈ GL₂(F_u)`, the bounded
  centralizer `{t ∈ locCentralizer γ | v(tr t) ≤ 1 ∧ v(det t) = 1}` is a compact open subgroup
  of `locCentralizer γ` generating `locCompactModCenter γ` over `locCenter u`;
* `localSupportAux_commensurable_sup_central`: two compact open subgroups of `H` remain
  commensurable after joining a central subgroup `Z ≤ H`;
* `localSupportAux_commensurable`: commensurability part of
  `localOrbitalSum_support_finite_and_commensurable`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalSupportComm

variable {F : Type} [Field F] [NumberField F]

private lemma norm_le_one_iff_v_le_one {u : New.FinPlace F} (x : New.LocField u) :
    ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  have hq_ne : (u.q : NNReal) ≠ 0 := by exact_mod_cast u.q_ne_zero
  have hq_gt : (1 : NNReal) < u.q := by exact_mod_cast u.one_lt_q
  rw [NumberField.FinitePlace.norm_def,
    show (1 : ℝ) = ((WithZeroMulInt.toNNReal hq_ne 1 : NNReal) : ℝ) by simp,
    NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono hq_gt).le_iff_le]

private lemma val_le_one_iff_lt_exp_one {u : New.FinPlace F} (x : New.LocField u) :
    Valued.v x ≤ 1 ↔ Valued.v x < WithZero.exp 1 := by
  rcases eq_or_ne (Valued.v x) 0 with h0 | hne
  · simp [h0]
  · rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]; omega

private lemma v_two_le_one_comm {u : New.FinPlace F} : Valued.v (2 : New.LocField u) ≤ 1 := by
  rw [show (2 : New.LocField u) = 1 + 1 by norm_num]
  exact (Valuation.map_add _ _ _).trans (max_le (by simp) (by simp))

private lemma det_inv_gl_comm {u : New.FinPlace F} (t : GL (Fin 2) (New.LocField u)) :
    (t⁻¹).val.det = (t.val.det)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])

private lemma val_det_eq_one_iff_le_one {u : New.FinPlace F} (t : GL (Fin 2) (New.LocField u)) :
    Valued.v t.val.det = 1 ↔ Valued.v t.val.det ≤ 1 ∧ Valued.v (t⁻¹).val.det ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.le, by rw [det_inv_gl_comm, map_inv₀, h, inv_one]⟩, fun ⟨h1, h2⟩ ↦
    le_antisymm h1 (le_of_not_gt fun hlt ↦ ?_)⟩
  have ht0 : t.val.det ≠ 0 := fun h ↦ by
    have hm := congrArg Matrix.det (show t.val * (t⁻¹).val = 1 by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at hm; exact zero_ne_one hm
  rw [det_inv_gl_comm, map_inv₀] at h2
  have hmul := mul_lt_one_of_lt_of_le hlt h2
  rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff Valued.v).mpr ht0)] at hmul; exact lt_irrefl 1 hmul

private lemma trace_det_smul_one_add {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) (c r : K) :
    (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).trace = 2 * c + r * A.trace ∧
    (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).det = c ^ 2 + c * r * A.trace + r ^ 2 * A.det :=
  ⟨by simp [Matrix.trace_fin_two]; ring, by simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring⟩

private lemma comm_of_mem_locCentralizer {u : New.FinPlace F}
    {γ t : GL (Fin 2) (New.LocField u)} (ht : t ∈ locCentralizer γ) : t.val * γ.val = γ.val * t.val :=
  congrArg Units.val (calc t * γ = t * (t⁻¹ * γ * t) := by rw [ht]
    _ = γ * t := by group)

private lemma v_le_one_of_add_le_mul_eq {u : New.FinPlace F} {α β : New.LocField u}
    (hadd : Valued.v (α + β) ≤ 1) (hmul : Valued.v (α * β) = 1) : Valued.v α ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hβ_lt : Valued.v β < 1 := by
    by_contra hge; push Not at hge
    have h1 := lt_of_lt_of_le hgt (le_mul_of_one_le_right zero_le hge)
    rw [← Valuation.map_mul, hmul] at h1; exact lt_irrefl 1 h1
  exact not_le_of_gt hgt ((Valuation.map_add_eq_of_lt_left Valued.v (hβ_lt.trans hgt)) ▸ hadd)

private lemma mul_mem_bounded_cent {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    {a b : GL (Fin 2) (New.LocField u)}
    (ha : a ∈ locCentralizer γ) (hatr : Valued.v a.val.trace ≤ 1) (hadet : Valued.v a.val.det = 1)
    (hb : b ∈ locCentralizer γ) (hbtr : Valued.v b.val.trace ≤ 1) (hbdet : Valued.v b.val.det = 1) :
    Valued.v (a * b).val.trace ≤ 1 := by
  have htr_conj (h t : GL (Fin 2) (New.LocField u)) : (h⁻¹ * t * h).val.trace = t.val.trace := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hdet_conj (h t : GL (Fin 2) (New.LocField u)) : (h⁻¹ * t * h).val.det = t.val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  by_cases hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0
  · set t := a * b
    have htdet : Valued.v t.val.det = 1 := by
      rw [Units.val_mul, Matrix.det_mul, Valuation.map_mul, hadet, hbdet, mul_one]
    obtain ⟨c, r, ht_eq⟩ :=
      (regular_centralizer_eq_span γ hreg t.val).mp (comm_of_mem_locCentralizer (mul_mem ha hb))
    by_cases hr : r = 0
    · have htc : t.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) := by simpa [hr] using ht_eq
      have hcdet : Valued.v (c ^ 2) = 1 := by simpa [htc, Matrix.det_smul, Fintype.card_fin] using htdet
      rw [htc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
        Valuation.map_mul]
      exact mul_le_one' ((pow_le_one_iff two_ne_zero).mp (by rw [← map_pow]; exact hcdet.le))
        v_two_le_one_comm
    · refine elliptic_v_trace_le_one t htdet fun μ ↦ ?_
      obtain ⟨htr_eq, hdet_eq⟩ := ht_eq ▸ trace_det_smul_one_add γ.val c r
      rw [show μ ^ 2 - t.val.trace * μ + t.val.det =
          r ^ 2 * (((μ - c) / r) ^ 2 - γ.val.trace * ((μ - c) / r) + γ.val.det) by
        rw [htr_eq, hdet_eq]; field_simp [hr]; ring]
      exact mul_ne_zero (pow_ne_zero 2 hr) (hellip ((μ - c) / r))
  · push Not at hellip; obtain ⟨μ₁, hμ₁⟩ := hellip; set μ₂ := γ.val.trace - μ₁
    have hmul : μ₁ * μ₂ = γ.val.det := by linear_combination -hμ₁
    have hγdet : γ.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det γ).ne_zero
    let u₁ : (New.LocField u)ˣ := Units.mk0 μ₁ fun h ↦ hγdet (by simpa [h] using hmul.symm)
    let u₂ : (New.LocField u)ˣ := Units.mk0 μ₂ fun h ↦ hγdet (by simpa [h] using hmul.symm)
    have htr : (u₁ : New.LocField u) + u₂ = γ.val.trace := by dsimp [u₁, u₂, μ₂]; ring
    have hne : u₁ ≠ u₂ := fun heq ↦ hreg <| by
      have h12 : μ₁ = μ₂ := congrArg Units.val heq
      have htr' : γ.val.trace = 2 * μ₁ := by rw [← htr]; dsimp [u₁, u₂]; rw [h12]; ring
      rw [htr', ← hmul, ← h12]; ring
    obtain ⟨h, hh⟩ := exists_conj_diagGL_fin_two γ u₁ u₂ hne htr hmul
    have hdiag : ∀ t ∈ locCentralizer γ, Valued.v t.val.trace ≤ 1 → Valued.v t.val.det = 1 →
        Valued.v ((h⁻¹ * t * h).val 0 0) ≤ 1 ∧ Valued.v ((h⁻¹ * t * h).val 1 1) ≤ 1 ∧
        (h⁻¹ * t * h).val 0 1 = 0 ∧ (h⁻¹ * t * h).val 1 0 = 0 := fun t ht ht_tr ht_det ↦ by
      have ht'_cent : h⁻¹ * t * h ∈ locCentralizer (TauCeti.diagGL ![u₁, u₂]) := by
        change (h⁻¹ * t * h)⁻¹ * TauCeti.diagGL ![u₁, u₂] * (h⁻¹ * t * h) = TauCeti.diagGL ![u₁, u₂]
        rw [← hh, show (h⁻¹ * t * h)⁻¹ * (h⁻¹ * γ * h) * (h⁻¹ * t * h) = h⁻¹ * (t⁻¹ * γ * t) * h by group, ht]
      obtain ⟨h01, h10⟩ := (mem_locCentralizer_diagGL_iff hne).mp ht'_cent
      have htr' : Valued.v ((h⁻¹ * t * h).val 0 0 + (h⁻¹ * t * h).val 1 1) ≤ 1 := by
        rw [← Matrix.trace_fin_two, htr_conj]; exact ht_tr
      have hdet' : Valued.v ((h⁻¹ * t * h).val 0 0 * (h⁻¹ * t * h).val 1 1) = 1 := by
        have hd : (h⁻¹ * t * h).val.det = (h⁻¹ * t * h).val 0 0 * (h⁻¹ * t * h).val 1 1 := by
          simp only [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero]
        rw [← hd, hdet_conj]; exact ht_det
      exact ⟨v_le_one_of_add_le_mul_eq htr' hdet',
        v_le_one_of_add_le_mul_eq (by rw [add_comm]; exact htr') (by rw [mul_comm]; exact hdet'),
        h01, h10⟩
    obtain ⟨ha00, ha11, ha01, ha10⟩ := hdiag a ha hatr hadet
    obtain ⟨hb00, hb11, hb01, hb10⟩ := hdiag b hb hbtr hbdet
    have hab_eq : (h⁻¹ * (a * b) * h).val = (h⁻¹ * a * h).val * (h⁻¹ * b * h).val := by
      rw [← Units.val_mul]; congr 1; group
    rw [← htr_conj h (a * b), hab_eq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, ha01, hb10, ha10, hb01]
    simp only [mul_zero, add_zero, zero_add]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [Valuation.map_mul]; exact mul_le_one' ha00 hb00)
      (by rw [Valuation.map_mul]; exact mul_le_one' ha11 hb11))

/-- For regular `γ ∈ GL₂(F_u)`, `{t ∈ locCentralizer γ | v(tr t) ≤ 1 ∧ v(det t) = 1}` is a
compact subgroup of `GL₂(F_u)` that is relatively open in `locCentralizer γ` and satisfies
`locCompactModCenter γ = (locCenter u ⊓ locCentralizer γ) ⊔ T₁`. -/
theorem localSupportAux_compactModCenter_open_compact {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det) :
    let G := GL (Fin 2) (New.LocField u)
    ∃ T₁ : Subgroup G,
      (T₁ : Set G) = {t ∈ locCentralizer γ |
        Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1} ∧
      IsCompact (T₁ : Set G) ∧
      (∃ U : Set G, IsOpen U ∧ (T₁ : Set G) = U ∩ (locCentralizer γ : Set G)) ∧
      locCompactModCenter γ = (locCenter u ⊓ locCentralizer γ) ⊔ T₁ := by
  intro G
  let T₁ : Subgroup G :=
    { carrier := {t ∈ locCentralizer γ | Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1}
      one_mem' := ⟨one_mem _, by simpa [Matrix.trace_one] using v_two_le_one_comm, by simp⟩
      mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1,
        mul_mem_bounded_cent γ hreg ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2,
        by rw [Units.val_mul, Matrix.det_mul, Valuation.map_mul, ha.2.2, hb.2.2, mul_one]⟩
      inv_mem' {a} ha := by
        have hdet_ne : a.val.det ≠ 0 := fun h ↦ by simp [h] at ha
        have hinv_eq : (a⁻¹).val = (a.val.det)⁻¹ • a.val.adjugate := by
          have h1 : a.val * ((a.val.det)⁻¹ • a.val.adjugate) = 1 := by
            rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
          calc (a⁻¹).val = ((a⁻¹).val * a.val) * ((a.val.det)⁻¹ • a.val.adjugate) := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
            _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
        refine ⟨inv_mem ha.1, ?_, by rw [det_inv_gl_comm, map_inv₀, ha.2.2, inv_one]⟩
        rw [hinv_eq, Matrix.trace_smul, smul_eq_mul,
          show a.val.adjugate.trace = a.val.trace by simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm],
          Valuation.map_mul, map_inv₀, ha.2.2, inv_one, one_mul]; exact ha.2.1 }
  have hT₁_eq : (T₁ : Set G) = {t ∈ locCentralizer γ | Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1} := rfl
  let U : Set G :=
    (fun t : GL (Fin 2) (New.LocField u) ↦ t.val.trace) ⁻¹' {x | Valued.v x < WithZero.exp 1} ∩
    (fun t : GL (Fin 2) (New.LocField u) ↦ t.val.det) ⁻¹' {x | Valued.v x < WithZero.exp 1} ∩
    (fun t : GL (Fin 2) (New.LocField u) ↦ (t⁻¹).val.det) ⁻¹' {x | Valued.v x < WithZero.exp 1}
  have hU_open : IsOpen U :=
    (((New.isOpen_v_lt u (WithZero.exp 1)).preimage (by fun_prop)).inter
      ((New.isOpen_v_lt u (WithZero.exp 1)).preimage (by fun_prop))).inter
      ((New.isOpen_v_lt u (WithZero.exp 1)).preimage (by fun_prop))
  have hT₁_open : (T₁ : Set G) = U ∩ (locCentralizer γ : Set G) := by
    ext t
    change (t ∈ locCentralizer γ ∧ Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1) ↔
      ((Valued.v t.val.trace < WithZero.exp 1 ∧ Valued.v t.val.det < WithZero.exp 1) ∧
        Valued.v (t⁻¹).val.det < WithZero.exp 1) ∧ t ∈ locCentralizer γ
    simp only [← val_le_one_iff_lt_exp_one, val_det_eq_one_iff_le_one]; tauto
  have hH_closed : IsClosed (locCentralizer γ : Set G) := by
    rw [show (locCentralizer γ : Set G) = (fun t : G ↦ t⁻¹ * γ * t) ⁻¹' {γ} by ext t; rfl]
    exact isClosed_singleton.preimage ((continuous_inv.mul continuous_const).mul continuous_id)
  have hT₁_closed : IsClosed (T₁ : Set G) := by
    have hsub := Subgroup.isClosed_of_isOpen (T₁.subgroupOf (locCentralizer γ)) (by
      rw [show ((T₁.subgroupOf (locCentralizer γ) : Subgroup (locCentralizer γ)) : Set (locCentralizer γ)) =
        Subtype.val ⁻¹' U by
        ext ⟨t, ht⟩
        change t ∈ (T₁ : Set G) ↔ t ∈ U
        rw [hT₁_open]; simp [ht]]
      exact hU_open.preimage continuous_subtypeVal)
    rw [show (T₁ : Set G) = Subtype.val '' ((T₁.subgroupOf (locCentralizer γ) : Subgroup (locCentralizer γ)) :
        Set (locCentralizer γ)) by
      ext t; simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_subgroupOf, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ht ↦ ⟨((Set.ext_iff.mp hT₁_eq t).mp ht).1, ht⟩, fun ⟨_, ht⟩ ↦ ht⟩]
    exact hH_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
  set Δ : New.LocField u := γ.val.trace ^ 2 - 4 * γ.val.det
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hreg)
  have h2_pos : 0 < ‖(2 : New.LocField u)‖ := norm_pos_iff.mpr two_ne_zero
  set R_r : ℝ := 1 + 2 / ‖Δ‖; set R_c : ℝ := (1 + R_r * ‖γ.val.trace‖) / ‖(2 : New.LocField u)‖
  let S_mat : Set (Matrix (Fin 2) (Fin 2) (New.LocField u)) :=
    (fun p : New.LocField u × New.LocField u ↦ p.1 • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + p.2 • γ.val) ''
      (Metric.closedBall 0 R_c ×ˢ Metric.closedBall 0 R_r)
  have hS_mat : IsCompact S_mat := ((isCompact_closedBall 0 R_c).prod (isCompact_closedBall 0 R_r)).image (by fun_prop)
  have hmem_S_mat : ∀ t ∈ T₁, t.val ∈ S_mat := fun t ht ↦ by
    obtain ⟨c, r, hcr⟩ := (regular_centralizer_eq_span γ hreg t.val).mp (comm_of_mem_locCentralizer ht.1)
    have htr_norm : ‖t.val.trace‖ ≤ 1 := (norm_le_one_iff_v_le_one _).mpr ht.2.1
    have hdet_norm : ‖t.val.det‖ ≤ 1 := (norm_le_one_iff_v_le_one _).mpr ht.2.2.le
    have h4_norm : ‖(4 : New.LocField u)‖ ≤ 1 := (norm_le_one_iff_v_le_one _).mpr <| by
      rw [show (4 : New.LocField u) = 2 * 2 by norm_num, Valuation.map_mul]; exact mul_le_one' v_two_le_one_comm v_two_le_one_comm
    obtain ⟨htr_eq, hdet_eq⟩ := hcr ▸ trace_det_smul_one_add γ.val c r
    have hr2_norm : ‖r‖ ^ 2 * ‖Δ‖ ≤ 2 := by
      rw [← norm_pow, ← norm_mul, show r ^ 2 * Δ = t.val.trace ^ 2 - 4 * t.val.det by dsimp only [Δ]; rw [htr_eq, hdet_eq]; ring]
      calc ‖t.val.trace ^ 2 - 4 * t.val.det‖ ≤ ‖t.val.trace‖ ^ 2 + ‖(4 : New.LocField u)‖ * ‖t.val.det‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_mul])
        _ ≤ 1 ^ 2 + 1 * 1 := add_le_add ((pow_le_one₀ (norm_nonneg _) htr_norm).trans_eq (one_pow 2).symm)
            (mul_le_mul h4_norm hdet_norm (norm_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    have hr_le : ‖r‖ ≤ R_r := by
      have hr2_le : ‖r‖ ^ 2 ≤ 2 / ‖Δ‖ := (le_div_iff₀ hΔ_pos).mpr hr2_norm
      by_cases hr1 : ‖r‖ ≤ 1
      · exact hr1.trans (by dsimp only [R_r]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ_pos.le])
      · push Not at hr1; have hrr2 : ‖r‖ ≤ ‖r‖ ^ 2 := by nlinarith
        dsimp only [R_r]; linarith
    have hc_le : ‖c‖ ≤ R_c := (le_div_iff₀ h2_pos).mpr <| by
      rw [mul_comm, ← norm_mul, show (2 : New.LocField u) * c = t.val.trace - r * γ.val.trace by linear_combination -htr_eq]
      exact ((norm_sub_le _ _).trans_eq (by rw [norm_mul])).trans
        (add_le_add htr_norm (mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)))
    refine ⟨(c, r), ⟨?_, ?_⟩, hcr.symm⟩ <;> simp [Metric.mem_closedBall, dist_zero_right, hc_le, hr_le]
  have hcomp_box : IsCompact {g : G | g.val ∈ S_mat ∧ (g⁻¹).val ∈ S_mat} := by
    convert Units.isClosedEmbedding_embedProduct.isCompact_preimage (hS_mat.prod (hS_mat.image MulOpposite.continuous_op)) using 1
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod,
      Set.mem_image, MulOpposite.op_inj, exists_eq_right]
  refine ⟨T₁, hT₁_eq, hcomp_box.of_isClosed_subset hT₁_closed fun t ht ↦
    ⟨hmem_S_mat t ht, hmem_S_mat t⁻¹ (T₁.inv_mem ht)⟩, ⟨U, hU_open, hT₁_open⟩, ?_⟩
  rw [locCompactModCenter, ← hT₁_eq, Subgroup.closure_eq]

private lemma pos_relIndex_sup_central {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H Z A B : Subgroup G}
    (hZ_cent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z) (hA_le : A ≤ H) (hA_comp : IsCompact (A : Set G))
    (hB_open : ∃ V : Set G, IsOpen V ∧ (B : Set G) = V ∩ (H : Set G)) :
    0 < (Z ⊔ B).relIndex (Z ⊔ A) := by
  classical
  obtain ⟨V, hV_open, hB_eq⟩ := hB_open
  have hV_one : (1 : G) ∈ V := by have : (1 : G) ∈ (B : Set G) := B.one_mem; rw [hB_eq] at this; exact this.1
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hA_comp.elim_finite_subcover_image
    (fun a _ ↦ hV_open.preimage (continuous_const.mul continuous_id))
    (fun a ha ↦ Set.mem_biUnion ha (by simpa using hV_one) :
      (A : Set G) ⊆ ⋃ a ∈ (A : Set G), (fun x : G ↦ a⁻¹ * x) ⁻¹' V)
  let : Finite s := hs_fin.to_subtype
  have hZA_mul : ∀ g ∈ Z ⊔ A, ∃ z ∈ Z, ∃ a ∈ A, g = z * a := by
    let P : Subgroup G :=
      { carrier := {x | ∃ z ∈ Z, ∃ a ∈ A, x = z * a}
        one_mem' := ⟨1, Z.one_mem, 1, A.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨z₁, hz₁, a₁, ha₁, rfl⟩ ⟨z₂, hz₂, a₂, ha₂, rfl⟩
          refine ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, a₁ * a₂, A.mul_mem ha₁ ha₂, ?_⟩
          rw [mul_assoc, ← mul_assoc a₁ z₂ a₂, ← hZ_cent z₂ hz₂ a₁ (hA_le ha₁), mul_assoc, mul_assoc]
        inv_mem' := by
          rintro _ ⟨z, hz, a, ha, rfl⟩
          refine ⟨z⁻¹, Z.inv_mem hz, a⁻¹, A.inv_mem ha, ?_⟩
          rw [mul_inv_rev, ← hZ_cent z⁻¹ (Z.inv_mem hz) a⁻¹ (hA_le (A.inv_mem ha))] }
    exact fun g hg ↦ (sup_le (fun z hz ↦ ⟨z, hz, 1, A.one_mem, (mul_one z).symm⟩)
      (fun a ha ↦ ⟨1, Z.one_mem, a, ha, (one_mul a).symm⟩) : Z ⊔ A ≤ P) hg
  let f : s → ↥(Z ⊔ A) ⧸ (Z ⊔ B).subgroupOf (Z ⊔ A) :=
    fun a ↦ QuotientGroup.mk ⟨a.1, Subgroup.mem_sup_right (hs_sub a.2)⟩
  have hf_surj : Function.Surjective f := fun q ↦ by
    rw [← QuotientGroup.out_eq' q]
    obtain ⟨z, hz, a, ha, hq⟩ := hZA_mul q.out.1 q.out.2
    obtain ⟨a₀, ha₀_s, ha₀_V⟩ := Set.mem_iUnion₂.mp (hs_cov ha)
    have ha₀_A : a₀ ∈ A := hs_sub ha₀_s
    have hb_mem : a₀⁻¹ * a ∈ B := by
      change a₀⁻¹ * a ∈ (B : Set G); rw [hB_eq]; exact ⟨ha₀_V, H.mul_mem (H.inv_mem (hA_le ha₀_A)) (hA_le ha)⟩
    refine ⟨⟨a₀, ha₀_s⟩, QuotientGroup.eq.mpr ?_⟩
    change a₀⁻¹ * q.out.1 ∈ Z ⊔ B
    rw [hq, ← mul_assoc, ← hZ_cent z hz a₀⁻¹ (H.inv_mem (hA_le ha₀_A)), mul_assoc]
    exact mul_mem (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right hb_mem)
  let : Finite (↥(Z ⊔ A) ⧸ (Z ⊔ B).subgroupOf (Z ⊔ A)) := Finite.of_surjective f hf_surj
  rw [Subgroup.relIndex, Subgroup.index_eq_card]; exact Nat.card_pos

/-- Two compact relatively-open subgroups `A, B ≤ H` of a topological group remain commensurable
after taking the join with a subgroup `Z ≤ H` central in `H`. -/
theorem localSupportAux_commensurable_sup_central {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H Z A B : Subgroup G}
    (hZ_le : Z ≤ H) (hZ_cent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z)
    (hA_le : A ≤ H) (hB_le : B ≤ H)
    (hA_comp : IsCompact (A : Set G)) (hB_comp : IsCompact (B : Set G))
    (hA_open : ∃ U : Set G, IsOpen U ∧ (A : Set G) = U ∩ (H : Set G))
    (hB_open : ∃ V : Set G, IsOpen V ∧ (B : Set G) = V ∩ (H : Set G)) :
    0 < (Z ⊔ A).relIndex (Z ⊔ B) ∧ 0 < (Z ⊔ B).relIndex (Z ⊔ A) :=
  let _ := hZ_le
  ⟨pos_relIndex_sup_central hZ_cent hB_le hB_comp hA_open,
    pos_relIndex_sup_central hZ_cent hA_le hA_comp hB_open⟩

/-- For regular `γ ∈ GL₂(F_u)` and open compact `K ≤ GL₂(F_u)`, every stabilizer
`S_x = locCentralizer γ ⊓ x (Z_u ⊔ K) x⁻¹` is commensurable with `locCompactModCenter γ`. -/
theorem localSupportAux_commensurable {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField u))))
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField u))))
    (x : GL (Fin 2) (New.LocField u)) :
    let S_x := locCentralizer γ ⊓ (ConjAct.toConjAct x • (locCenter u ⊔ K))
    0 < (locCompactModCenter γ).relIndex S_x ∧
    0 < S_x.relIndex (locCompactModCenter γ) := by
  intro S_x
  let G := GL (Fin 2) (New.LocField u); let H := locCentralizer γ; let Z := locCenter u ⊓ H
  obtain ⟨T₁, hT₁_eq, hT₁_comp, hT₁_open, hT₁_sup⟩ := localSupportAux_compactModCenter_open_compact γ hreg
  have hT₁_le : T₁ ≤ H := fun t ht ↦ ((Set.ext_iff.mp hT₁_eq t).mp ht).1
  let K_x : Subgroup G := ConjAct.toConjAct x • K; let B : Subgroup G := H ⊓ K_x
  have hKx_mem (y : G) : y ∈ K_x ↔ ∃ k ∈ K, x * k * x⁻¹ = y := by
    change y ∈ ConjAct.toConjAct x • K ↔ _
    simp only [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]; rfl
  have hKx_eq : (K_x : Set G) = (fun k : G ↦ x * k * x⁻¹) '' (K : Set G) := Set.ext hKx_mem
  have hKx_pre : (K_x : Set G) = (fun y : G ↦ x⁻¹ * y * x) ⁻¹' (K : Set G) := by
    ext y; simp only [hKx_eq, Set.mem_image, SetLike.mem_coe, Set.mem_preimage]
    exact ⟨fun ⟨k, hk, hky⟩ ↦ by subst hky; simpa [mul_assoc] using hk, fun hy ↦ ⟨x⁻¹ * y * x, hy, by group⟩⟩
  have hH_closed : IsClosed (H : Set G) := by
    rw [show (H : Set G) = (fun t : G ↦ t⁻¹ * γ * t) ⁻¹' {γ} by ext t; rfl]
    exact isClosed_singleton.preimage ((continuous_inv.mul continuous_const).mul continuous_id)
  have hB_comp : IsCompact (B : Set G) :=
    (hKx_eq ▸ hK_comp.image ((continuous_const.mul continuous_id).mul continuous_const)).inter_left hH_closed
  have hB_open : ∃ V : Set G, IsOpen V ∧ (B : Set G) = V ∩ (H : Set G) :=
    ⟨(K_x : Set G), hKx_pre ▸ hK_open.preimage ((continuous_const.mul continuous_id).mul continuous_const), Set.inter_comm _ _⟩
  have hZ_cent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z := by rintro z ⟨⟨c, rfl⟩, _⟩ h _; exact Matrix.GeneralLinearGroup.scalar_commute c h
  have hS_eq : Z ⊔ B = S_x := by
    have hconj_sup : ConjAct.toConjAct x • (locCenter u ⊔ K) = locCenter u ⊔ K_x := by
      ext g
      simp only [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, mem_locCenter_sup_iff]
      have hcomm (z : (New.LocField u)ˣ) (k : G) :
          x * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * k) * x⁻¹ =
          Matrix.GeneralLinearGroup.scalar (Fin 2) z * (x * k * x⁻¹) := by
        rw [← mul_assoc x (Matrix.GeneralLinearGroup.scalar (Fin 2) z) k,
          ← Matrix.GeneralLinearGroup.scalar_commute z x,
          mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) z), mul_assoc]
      constructor
      · rintro ⟨y, ⟨z, k, hk, rfl⟩, rfl⟩; exact ⟨z, x * k * x⁻¹, (hKx_mem _).mpr ⟨k, hk, rfl⟩, hcomm z k⟩
      · rintro ⟨z, k', hk', rfl⟩; obtain ⟨k, hk, rfl⟩ := (hKx_mem k').mp hk'
        exact ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) z * k, ⟨z, k, hk, rfl⟩, hcomm z k⟩
    change Z ⊔ B = H ⊓ (ConjAct.toConjAct x • (locCenter u ⊔ K)); rw [hconj_sup]
    refine le_antisymm (sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
        (le_inf inf_le_left (inf_le_right.trans le_sup_right))) fun g ⟨hgH, hgLK⟩ ↦ ?_
    obtain ⟨z, k', hk', rfl⟩ := mem_locCenter_sup_iff.mp hgLK
    have hzH : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ H := by
      change (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * γ * Matrix.GeneralLinearGroup.scalar (Fin 2) z = γ
      rw [mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute z γ, ← mul_assoc, inv_mul_cancel, one_mul]
    exact mul_mem (Subgroup.mem_sup_left ⟨⟨z, rfl⟩, hzH⟩)
      (Subgroup.mem_sup_right ⟨by simpa using H.mul_mem (H.inv_mem hzH) hgH, hk'⟩)
  have hcomm := localSupportAux_commensurable_sup_central
    (inf_le_right : Z ≤ H) hZ_cent hT₁_le (inf_le_left : B ≤ H) hT₁_comp hB_comp hT₁_open hB_open
  rw [show Z ⊔ T₁ = locCompactModCenter γ from hT₁_sup.symm, hS_eq] at hcomm; exact hcomm

end LocalSupportComm
end Lib.HilbertGalois.BaseChange
