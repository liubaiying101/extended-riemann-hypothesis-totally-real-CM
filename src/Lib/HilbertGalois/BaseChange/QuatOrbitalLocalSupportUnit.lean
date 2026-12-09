module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Spherical local orbital sum at unit discriminant

Proves `localSupportAux_eq_one_of_unit_disc`: at a spherical place where `γ ∈ GL₂(𝓞_u)` has unit
discriminant `v(tr² - 4 det) = 1` and `ω_u` is unramified, the ordinary local orbital sum of
`1_{GL₂(𝓞_u)}` equals `1`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalSupportUnit

variable {F : Type} [Field F] [NumberField F]

private lemma v_four_le_one_unit (u : New.FinPlace F) : Valued.v (4 : New.LocField u) ≤ 1 := by
  have h2 : Valued.v (2 : New.LocField u) ≤ 1 :=
    (show (2 : New.LocField u) = 1 + 1 by norm_num) ▸ (Valuation.map_add _ _ _).trans (max_le (by simp) (by simp))
  rw [show (4 : New.LocField u) = 2 * 2 by norm_num, Valuation.map_mul]; exact mul_le_one' h2 h2

private lemma v_eq_one_of_sq_eq_one {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {x : K} (hx : Valued.v (x ^ 2) = 1) : Valued.v x = 1 := by
  rw [map_pow] at hx; rcases lt_trichotomy (Valued.v x) 1 with hlt | heq | hgt
  · exact absurd hx (pow_lt_one₀ zero_le hlt two_ne_zero).ne
  · exact heq
  · exact absurd hx (one_lt_pow₀ hgt two_ne_zero).ne'

private lemma v_fst_le_one_of_det {u : New.FinPlace F} {γ : GL (Fin 2) (New.LocField u)}
    (hγ_mem : γ ∈ locMaxCompact u) {c r : New.LocField u} (hr : Valued.v r ≤ 1)
    (hdet : Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • γ.val).det ≤ 1) : Valued.v c ≤ 1 := by
  obtain ⟨hγ_ent, hγ_det⟩ := (locMaxCompact_mem_iff γ).mp hγ_mem
  have hγ_tr : Valued.v γ.val.trace ≤ 1 := by
    rw [Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (hγ_ent 0 0) (hγ_ent 1 1))
  by_contra hc_gt; push Not at hc_gt
  have hc2 : Valued.v c < Valued.v (c ^ 2) := by rw [map_pow, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans hc_gt) hc_gt
  have h12 : Valued.v (c ^ 2 + c * r * γ.val.trace) = Valued.v (c ^ 2) := Valuation.map_add_eq_of_lt_left _ (by
    rw [Valuation.map_mul, Valuation.map_mul]; exact (mul_le_of_le_one_right' hγ_tr).trans_lt ((mul_le_of_le_one_right' hr).trans_lt hc2))
  have hr2 : Valued.v (r ^ 2 * γ.val.det) < Valued.v (c ^ 2) := by
    rw [Valuation.map_mul, map_pow, hγ_det, mul_one]; exact (pow_le_one' hr 2).trans_lt (hc_gt.trans hc2)
  rw [show (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • γ.val).det =
      c ^ 2 + c * r * γ.val.trace + r ^ 2 * γ.val.det by simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring,
    (Valuation.map_add_eq_of_lt_left _ (hr2.trans_eq h12.symm)).trans h12] at hdet
  exact not_lt_of_ge hdet (hc_gt.trans hc2)

private lemma locCentralizer_inf_center_sup_maxCompact {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hγ_mem : γ ∈ locMaxCompact u)
    (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1) :
    locCentralizer γ ⊓ (locCenter u ⊔ locMaxCompact u) = locCompactModCenter γ := by
  have hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det := fun h ↦
    zero_ne_one ((show Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 0 by simp [h]).symm.trans hdisc)
  have hγ_ent := ((locMaxCompact_mem_iff γ).mp hγ_mem).1; apply le_antisymm
  · intro t ⟨htH, htZK⟩; obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff t).mp htZK
    have hz_cent : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locCenter u ⊓ locCentralizer γ := ⟨⟨z, rfl⟩, by
      change (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * γ * Matrix.GeneralLinearGroup.scalar (Fin 2) z = γ
      rw [← map_inv, Matrix.GeneralLinearGroup.scalar_commute z⁻¹ γ, mul_assoc, map_inv, inv_mul_cancel, mul_one]⟩
    set t₀ := (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * t; obtain ⟨ht₀_ent, ht₀_det⟩ := (locMaxCompact_mem_iff t₀).mp hz
    exact (show t = Matrix.GeneralLinearGroup.scalar (Fin 2) z * t₀ by simp [t₀]) ▸ mul_mem (Subgroup.mem_sup_left hz_cent) (Subgroup.mem_sup_right
      (Subgroup.subset_closure ⟨mul_mem (inv_mem hz_cent.2) htH, by rw [Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (ht₀_ent 0 0) (ht₀_ent 1 1)), ht₀_det⟩))
  · refine sup_le (fun _ hz ↦ ⟨hz.2, Subgroup.mem_sup_left hz.1⟩) ?_
    rw [Subgroup.closure_le]; rintro t ⟨htH, ht_tr, ht_det⟩; refine ⟨htH, Subgroup.mem_sup_right ?_⟩
    have hcomm : t.val * γ.val = γ.val * t.val := congrArg Units.val (by calc t * γ = t * (t⁻¹ * γ * t) := by rw [show t⁻¹ * γ * t = γ from htH]
      _ = γ * t := by group)
    obtain ⟨c, r, ht_eq⟩ := (regular_centralizer_eq_span γ hreg t.val).mp hcomm
    have hr_le : Valued.v r ≤ 1 := by
      have hv_le : Valued.v (r ^ 2 * (γ.val.trace ^ 2 - 4 * γ.val.det)) ≤ 1 := by
        rw [show r ^ 2 * (γ.val.trace ^ 2 - 4 * γ.val.det) = t.val.trace ^ 2 - 4 * t.val.det by rw [ht_eq]; simp [Matrix.trace_fin_two, Matrix.det_fin_two]; ring]
        exact (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' ht_tr 2) (by rw [Valuation.map_mul, ht_det, mul_one]; exact v_four_le_one_unit u))
      rw [Valuation.map_mul, hdisc, mul_one, map_pow] at hv_le; exact (pow_le_one_iff two_ne_zero).mp hv_le
    have hc_le : Valued.v c ≤ 1 := v_fst_le_one_of_det hγ_mem hr_le (ht_eq ▸ ht_det.le)
    refine mem_locMaxCompact_of_entries t (fun i j ↦ ?_) ht_det
    rw [ht_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (Valuation.map_add _ _ _).trans (max_le (by rw [Valuation.map_mul]; exact mul_le_one' hc_le (by fin_cases i <;> fin_cases j <;> simp))
      (by rw [Valuation.map_mul]; exact mul_le_one' hr_le (hγ_ent i j)))

private lemma conjAct_locCompactModCenter_self {u : New.FinPlace F}
    {γ h : GL (Fin 2) (New.LocField u)} (hh : h ∈ locCentralizer γ) :
    ConjAct.toConjAct h • locCompactModCenter γ = locCompactModCenter γ := by
  have hH : ConjAct.toConjAct h • locCentralizer γ = locCentralizer γ :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh)
  have hZ : ConjAct.toConjAct h • locCenter u = locCenter u := by
    ext g; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]
    simp only [locCenter, MonoidHom.mem_range]; constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨z, ?_⟩
    · calc Matrix.GeneralLinearGroup.scalar (Fin 2) z = h * (h⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) z) := by group
        _ = h * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * h⁻¹) := by rw [← Matrix.GeneralLinearGroup.scalar_commute z h⁻¹]
        _ = g := by rw [hz]; group
    · calc Matrix.GeneralLinearGroup.scalar (Fin 2) z = h⁻¹ * (h * Matrix.GeneralLinearGroup.scalar (Fin 2) z) := by group
        _ = h⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * h) := by rw [Matrix.GeneralLinearGroup.scalar_commute z h]
        _ = h⁻¹ * g * h := by rw [hz]; group
  dsimp only [locCompactModCenter]; rw [Subgroup.smul_sup, Subgroup.smul_inf, hZ, hH, Subgroup.smul_closure]
  congr 2; ext t; rw [Set.mem_smul_set_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]
  simp only [Set.mem_ofPred_eq]
  have ht_mem : h⁻¹ * t * h ∈ locCentralizer γ ↔ t ∈ locCentralizer γ := by
    conv_rhs => rw [← hH]; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]
  have htr : (h⁻¹ * t * h : GL (Fin 2) (New.LocField u)).val.trace = t.val.trace := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hdet : (h⁻¹ * t * h : GL (Fin 2) (New.LocField u)).val.det = t.val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm t.val.det, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  rw [ht_mem, htr, hdet]

private lemma exists_integral_diag_of_split {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hγ_mem : γ ∈ locMaxCompact u)
    (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1)
    {μ₁ : New.LocField u} (hμ₁ : μ₁ ^ 2 - γ.val.trace * μ₁ + γ.val.det = 0) :
    ∃ (y : GL (Fin 2) (New.LocField u)) (u₁ u₂ : (New.LocField u)ˣ),
      y ∈ locMaxCompact u ∧ Valued.v (u₁.val - u₂.val) = 1 ∧ y⁻¹ * γ * y = TauCeti.diagGL ![u₁, u₂] := by
  obtain ⟨hγ_ent, hγ_det⟩ := (locMaxCompact_mem_iff γ).mp hγ_mem
  have hγ_tr : Valued.v γ.val.trace ≤ 1 := by
    rw [Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (hγ_ent 0 0) (hγ_ent 1 1))
  have hμ₁_le : Valued.v μ₁ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hsq : Valued.v μ₁ < Valued.v (μ₁ ^ 2) := by rw [map_pow, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans hgt) hgt
    have hsub : Valued.v (μ₁ ^ 2 - γ.val.trace * μ₁) = Valued.v (μ₁ ^ 2) :=
      Valuation.map_sub_eq_of_lt_left _ (by rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' hγ_tr).trans_lt hsq)
    have hsum : Valued.v (μ₁ ^ 2 - γ.val.trace * μ₁ + γ.val.det) = Valued.v (μ₁ ^ 2) :=
      hsub ▸ Valuation.map_add_eq_of_lt_left _ (by rw [hsub, hγ_det]; exact hgt.trans hsq)
    rw [hμ₁, map_zero] at hsum; exact (zero_lt_one.trans (hgt.trans hsq)).ne hsum
  obtain ⟨μ₂, hμ₂⟩ : ∃ μ₂ : New.LocField u, μ₁ + μ₂ = γ.val.trace := ⟨γ.val.trace - μ₁, by ring⟩
  have hμ₂_le : Valued.v μ₂ ≤ 1 := (show μ₂ = γ.val.trace - μ₁ by linear_combination hμ₂) ▸ (Valuation.map_sub _ _ _).trans (max_le hγ_tr hμ₁_le)
  have hprod : μ₁ * μ₂ = γ.val.det := by linear_combination -hμ₁ + μ₁ * hμ₂
  have hμ₁_v : Valued.v μ₁ = 1 := le_antisymm hμ₁_le (le_of_not_gt fun hlt ↦ absurd
    (show Valued.v γ.val.det < 1 by rw [← hprod, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt hμ₂_le) (by simp [hγ_det]))
  have hμ₂_v : Valued.v μ₂ = 1 := le_antisymm hμ₂_le (le_of_not_gt fun hlt ↦ absurd
    (show Valued.v γ.val.det < 1 by rw [← hprod, Valuation.map_mul]; exact (mul_le_of_le_one_left' hμ₁_le).trans_lt hlt) (by simp [hγ_det]))
  have hdiff_v : Valued.v (μ₁ - μ₂) = 1 := v_eq_one_of_sq_eq_one (by
    have hsq : (μ₁ - μ₂) ^ 2 = (μ₁ + μ₂) ^ 2 - 4 * (μ₁ * μ₂) := by ring
    rwa [hsq, hμ₂, hprod])
  set u₁ := Units.mk0 μ₁ (fun h ↦ by simp [h] at hμ₁_v); set u₂ := Units.mk0 μ₂ (fun h ↦ by simp [h] at hμ₂_v)
  set a := γ.val 0 0; set b := γ.val 0 1; set c := γ.val 1 0; set d := γ.val 1 1
  have had : a + d = μ₁ + μ₂ := by rw [hμ₂, Matrix.trace_fin_two]
  have hadbc : a * d - b * c = μ₁ * μ₂ := by rw [hprod, Matrix.det_fin_two]
  have e00_1 : a * (a - μ₂) + b * c = (a - μ₂) * μ₁ := (by linear_combination a * had - hadbc); have e00_2 : a * (a - μ₁) + b * c = (a - μ₁) * μ₂ := (by linear_combination a * had - hadbc)
  have e11_1 : c * b + d * (d - μ₂) = (d - μ₂) * μ₁ := (by linear_combination d * had - hadbc); have e11_2 : c * b + d * (d - μ₁) = (d - μ₁) * μ₂ := (by linear_combination d * had - hadbc)
  have e10_1 : c * (a - μ₂) + d * c = c * μ₁ := (by linear_combination c * had); have e10_2 : c * (a - μ₁) + d * c = c * μ₂ := (by linear_combination c * had)
  have e01_1 : a * b + b * (d - μ₂) = b * μ₁ := (by linear_combination b * had); have e01_2 : a * b + b * (d - μ₁) = b * μ₂ := (by linear_combination b * had)
  have hconj_of : ∀ m₀₀ m₀₁ m₁₀ m₁₁ : New.LocField u,
      (∀ i j, Valued.v (!![m₀₀, m₀₁; m₁₀, m₁₁] i j) ≤ 1) → Valued.v (m₀₀ * m₁₁ - m₀₁ * m₁₀) = 1 →
      a * m₀₀ + b * m₁₀ = m₀₀ * μ₁ → a * m₀₁ + b * m₁₁ = m₀₁ * μ₂ →
      c * m₀₀ + d * m₁₀ = m₁₀ * μ₁ → c * m₀₁ + d * m₁₁ = m₁₁ * μ₂ →
      ∃ y : GL (Fin 2) (New.LocField u), ∃ u₁' u₂' : (New.LocField u)ˣ,
        y ∈ locMaxCompact u ∧ Valued.v (u₁'.val - u₂'.val) = 1 ∧ y⁻¹ * γ * y = TauCeti.diagGL ![u₁', u₂'] := by
    intro m₀₀ m₀₁ m₁₀ m₁₁ hm_ent hm_det r00 r01 r10 r11
    let M : Matrix (Fin 2) (Fin 2) (New.LocField u) := !![m₀₀, m₀₁; m₁₀, m₁₁]
    have hdet_v : Valued.v M.det = 1 := by simpa [M, Matrix.det_fin_two] using hm_det
    have hdet_ne : M.det ≠ 0 := fun h ↦ by simp [h] at hdet_v
    let y : GL (Fin 2) (New.LocField u) := ⟨M, M.det⁻¹ • M.adjugate,
      by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul],
      by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]⟩
    have hmul : γ.val * M = M * (TauCeti.diagGL ![u₁, u₂]).val := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, a, b, c, d, r00, r01, r10, r11]
    refine ⟨y, u₁, u₂, mem_locMaxCompact_of_entries y hm_ent hdet_v, hdiff_v, Units.ext (by
      calc (y⁻¹ * γ * y).val = (y⁻¹).val * (γ.val * M) := by rw [Units.val_mul, Units.val_mul, mul_assoc]
        _ = (y⁻¹).val * (y.val * (TauCeti.diagGL ![u₁, u₂]).val) := by rw [hmul]
        _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul])⟩
  have hv_sub_le : ∀ x y : New.LocField u, Valued.v x ≤ 1 → Valued.v y ≤ 1 → Valued.v (x - y) ≤ 1 :=
    fun x y hx hy ↦ (Valuation.map_sub _ _ _).trans (max_le hx hy)
  by_cases hc1 : Valued.v c = 1
  · exact hconj_of (a - μ₂) (a - μ₁) c c
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;> first | exact hv_sub_le _ _ (hγ_ent 0 0) hμ₂_le | exact hv_sub_le _ _ (hγ_ent 0 0) hμ₁_le | exact hγ_ent 1 0)
      (by rw [show (a - μ₂) * c - (a - μ₁) * c = c * (μ₁ - μ₂) by ring, Valuation.map_mul, hc1, hdiff_v, mul_one]) e00_1 e00_2 e10_1 e10_2
  · by_cases hb1 : Valued.v b = 1
    · exact hconj_of b b (d - μ₂) (d - μ₁)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;> first | exact hγ_ent 0 1 | exact hv_sub_le _ _ (hγ_ent 1 1) hμ₂_le | exact hv_sub_le _ _ (hγ_ent 1 1) hμ₁_le)
        (by rw [show b * (d - μ₁) - b * (d - μ₂) = -(b * (μ₁ - μ₂)) by ring, Valuation.map_neg, Valuation.map_mul, hb1, hdiff_v, mul_one]) e01_1 e01_2 e11_1 e11_2
    · have hbc_lt : Valued.v (b * c) < 1 := by
        rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le (lt_of_le_of_ne (hγ_ent 0 1) hb1) (lt_of_le_of_ne (hγ_ent 1 0) hc1).le
      have ha_or_d : Valued.v (a - μ₂) = 1 ∨ Valued.v (d - μ₂) = 1 := by
        by_contra hnot; push Not at hnot
        have hlt : Valued.v (μ₁ - μ₂) < 1 := by
          rw [show μ₁ - μ₂ = (a - μ₂) + (d - μ₂) by linear_combination -had]
          exact (Valuation.map_add _ _ _).trans_lt (max_lt (lt_of_le_of_ne (hv_sub_le _ _ (hγ_ent 0 0) hμ₂_le) hnot.1)
            (lt_of_le_of_ne (hv_sub_le _ _ (hγ_ent 1 1) hμ₂_le) hnot.2))
        exact hlt.ne hdiff_v
      rcases ha_or_d with ha1 | hd1
      · have hd1' : Valued.v (d - μ₁) = 1 := by rw [show d - μ₁ = -(a - μ₂) by linear_combination had, Valuation.map_neg, ha1]
        have h1 : Valued.v ((a - μ₂) * (d - μ₁)) = 1 := by rw [Valuation.map_mul, ha1, hd1', mul_one]
        exact hconj_of (a - μ₂) b c (d - μ₁)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;> first | exact hv_sub_le _ _ (hγ_ent 0 0) hμ₂_le | exact hγ_ent 0 1 | exact hγ_ent 1 0 | exact hv_sub_le _ _ (hγ_ent 1 1) hμ₁_le)
          ((Valuation.map_sub_eq_of_lt_left _ (hbc_lt.trans_eq h1.symm)).trans h1) e00_1 e01_2 e10_1 e11_2
      · have ha1' : Valued.v (a - μ₁) = 1 := by rw [show a - μ₁ = -(d - μ₂) by linear_combination had, Valuation.map_neg, hd1]
        have h1 : Valued.v ((a - μ₁) * (d - μ₂)) = 1 := by rw [Valuation.map_mul, ha1', hd1, mul_one]
        exact hconj_of b (a - μ₁) (d - μ₂) c
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;> first | exact hγ_ent 0 1 | exact hv_sub_le _ _ (hγ_ent 0 0) hμ₁_le | exact hv_sub_le _ _ (hγ_ent 1 1) hμ₂_le | exact hγ_ent 1 0)
          ((Valuation.map_sub_eq_of_lt_right _ (hbc_lt.trans_eq h1.symm)).trans h1) e01_1 e00_2 e11_1 e10_2

private lemma split_support_trivial {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hγ_mem : γ ∈ locMaxCompact u)
    (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1)
    {μ₁ : New.LocField u} (hμ₁ : μ₁ ^ 2 - γ.val.trace * μ₁ + γ.val.det = 0)
    (g : GL (Fin 2) (New.LocField u)) (hg : g⁻¹ * γ * g ∈ locMaxCompact u) :
    ∃ h ∈ locCentralizer γ, ∃ k ∈ locMaxCompact u, g = h * k := by
  obtain ⟨y, u₁, u₂, hy_mem, hdiff, hy_eq⟩ := exists_integral_diag_of_split γ hγ_mem hdisc hμ₁
  set D := TauCeti.diagGL ![u₁, u₂]; set g' := y⁻¹ * g
  have hg'_conj : g'⁻¹ * D * g' ∈ locMaxCompact u := by rwa [show g'⁻¹ * D * g' = g⁻¹ * γ * g by rw [← hy_eq]; dsimp only [g']; group]
  obtain ⟨t₁, t₂, b, u_mat, k, hu_mat, hk_mem, hg'_eq⟩ := gl2_iwasawa_right g'
  have hdiag_conj : (TauCeti.diagGL ![t₁, t₂])⁻¹ * D * TauCeti.diagGL ![t₁, t₂] = D := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [D, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hu_conj : u_mat⁻¹ * D * u_mat ∈ locMaxCompact u := by
    rw [show u_mat⁻¹ * D * u_mat = k * (g'⁻¹ * D * g') * k⁻¹ by
      rw [hg'_eq]; calc u_mat⁻¹ * D * u_mat = k * (k⁻¹ * u_mat⁻¹ * ((TauCeti.diagGL ![t₁, t₂])⁻¹ * D * TauCeti.diagGL ![t₁, t₂]) * u_mat * k) * k⁻¹ := by rw [hdiag_conj]; group
        _ = _ := by group]; exact mul_mem (mul_mem hk_mem hg'_conj) (inv_mem hk_mem)
  have hu_inv_val : (u_mat⁻¹).val = !![1, -b; 0, 1] := by
    have hmul : !![1, -b; 0, 1] * u_mat.val = 1 := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hu_mat, Matrix.mul_apply, Fin.sum_univ_two]
    calc (u_mat⁻¹).val = (!![1, -b; 0, 1] * u_mat.val) * (u_mat⁻¹).val := by rw [hmul, Matrix.one_mul]
      _ = !![1, -b; 0, 1] := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have hb_le : Valued.v b ≤ 1 := by
    have h01 := ((locMaxCompact_mem_iff _).mp hu_conj).1 0 1
    rw [show (u_mat⁻¹ * D * u_mat).val 0 1 = b * (u₁.val - u₂.val) by
      rw [Units.val_mul, Units.val_mul, hu_inv_val, hu_mat]
      simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, TauCeti.diagGL_coe, Matrix.diagonal_apply, Fin.isValue]; simp; ring,
      Valuation.map_mul, hdiff, mul_one] at h01; exact h01
  have hu_mem : u_mat ∈ locMaxCompact u := mem_locMaxCompact_of_entries u_mat
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hu_mat, hb_le]) (by simp [hu_mat, Matrix.det_fin_two])
  have ht_cent : y * TauCeti.diagGL ![t₁, t₂] * y⁻¹ ∈ locCentralizer γ := by
    change (y * TauCeti.diagGL ![t₁, t₂] * y⁻¹)⁻¹ * γ * (y * TauCeti.diagGL ![t₁, t₂] * y⁻¹) = γ
    calc (y * TauCeti.diagGL ![t₁, t₂] * y⁻¹)⁻¹ * γ * (y * TauCeti.diagGL ![t₁, t₂] * y⁻¹)
        = y * ((TauCeti.diagGL ![t₁, t₂])⁻¹ * (y⁻¹ * γ * y) * TauCeti.diagGL ![t₁, t₂]) * y⁻¹ := by group
      _ = γ := by rw [hy_eq, hdiag_conj, ← hy_eq]; group
  exact ⟨y * TauCeti.diagGL ![t₁, t₂] * y⁻¹, ht_cent, y * (u_mat * k), mul_mem hy_mem (mul_mem hu_mem hk_mem),
    by calc g = y * g' := by simp [g']
      _ = _ := by rw [hg'_eq]; group⟩

private lemma elliptic_v_offdiag_eq_one {u : New.FinPlace F}
    (M : GL (Fin 2) (New.LocField u)) (hM_mem : M ∈ locMaxCompact u)
    (hM_disc : Valued.v (M.val.trace ^ 2 - 4 * M.val.det) = 1)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - M.val.trace * μ + M.val.det ≠ 0) : Valued.v (M.val 1 0) = 1 := by
  obtain ⟨hM_ent, _⟩ := (locMaxCompact_mem_iff M).mp hM_mem
  by_contra hc_ne; have hc_lt : Valued.v (M.val 1 0) < 1 := lt_of_le_of_ne (hM_ent 1 0) hc_ne
  set a := M.val 0 0; set b := M.val 0 1; set c := M.val 1 0; set d := M.val 1 1
  have hbc_lt : Valued.v (b * c) < 1 := by rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (hM_ent 0 1)).trans_lt hc_lt
  have hbc_le : Valued.v (b * c) ≤ WithZero.exp (-1 : ℤ) := tame_val_lt_one_iff.mp hbc_lt
  have h4bc : Valued.v (4 * (b * c)) < 1 := by rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (v_four_le_one_unit u)).trans_lt hbc_lt
  have had_v : Valued.v (a - d) = 1 := v_eq_one_of_sq_eq_one (by
    rw [show (a - d) ^ 2 = (M.val.trace ^ 2 - 4 * M.val.det) - 4 * (b * c) by simp [a, b, c, d, Matrix.trace_fin_two, Matrix.det_fin_two]; ring]
    exact (Valuation.map_sub_eq_of_lt_left _ (h4bc.trans_eq hM_disc.symm)).trans hM_disc)
  have hq_ne : (u.q : NNReal) ≠ 0 := by exact_mod_cast u.q_ne_zero
  have hq_gt : (1 : NNReal) < u.q := by exact_mod_cast u.one_lt_q
  let K : NNReal := (u.q : NNReal)⁻¹
  have hK_eq : (K : ℝ) = ((WithZeroMulInt.toNNReal hq_ne (WithZero.exp (-1 : ℤ)) : NNReal) : ℝ) := by rw [WithZeroMulInt.toNNReal_neg_apply hq_ne (by simp)]; simp [K]
  set s : Set (New.LocField u) := {y | Valued.v y ≤ WithZero.exp (-1 : ℤ)}
  have hs_complete : IsComplete s := (show s = Metric.closedBall 0 (K : ℝ) by ext y; simp only [s, Set.mem_ofPred_eq, Metric.mem_closedBall,
    dist_zero_right, NumberField.FinitePlace.norm_def, hK_eq, NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono hq_gt).le_iff_le]) ▸ Metric.isClosed_closedBall.isComplete
  have hdenom_v : ∀ y ∈ s, Valued.v (y + (a - d)) = 1 := fun y hy ↦ by rw [Valuation.map_add_eq_of_lt_right Valued.v ((tame_val_lt_one_iff.mpr hy).trans_eq had_v.symm), had_v]
  have hdenom_ne : ∀ y ∈ s, y + (a - d) ≠ 0 := fun y hy h ↦ by have hv := hdenom_v y hy; simp [h] at hv
  let f : New.LocField u → New.LocField u := fun y ↦ (b * c) / (y + (a - d))
  have hsf : Set.MapsTo f s s := fun y hy ↦ by change Valued.v ((b * c) / (y + (a - d))) ≤ WithZero.exp (-1 : ℤ); rw [map_div₀, hdenom_v y hy, div_one]; exact hbc_le
  have hbc_norm : ‖b * c‖ ≤ (K : ℝ) := by rw [NumberField.FinitePlace.norm_def, hK_eq, NNReal.coe_le_coe]; exact (WithZeroMulInt.toNNReal_strictMono hq_gt).monotone hbc_le
  have hf_lip : ContractingWith K (hsf.restrict f s s) := by
    refine ⟨inv_lt_one_of_one_lt₀ hq_gt, lipschitzWith_iff_dist_le_mul.mpr fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_⟩
    have hdiff : f y₁ - f y₂ = (b * c) * (y₂ - y₁) / ((y₁ + (a - d)) * (y₂ + (a - d))) := by dsimp only [f]; field_simp [hdenom_ne y₁ hy₁, hdenom_ne y₂ hy₂]; ring
    have hdn : ∀ y ∈ s, ‖y + (a - d)‖ = 1 := fun y hy ↦ by rw [NumberField.FinitePlace.norm_def, hdenom_v y hy]; simp
    change ‖f y₁ - f y₂‖ ≤ (K : ℝ) * ‖y₁ - y₂‖
    rw [hdiff, norm_div, norm_mul (b * c), norm_mul (y₁ + _), hdn y₁ hy₁, hdn y₂ hy₂, mul_one, div_one, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hbc_norm (norm_nonneg _)
  obtain ⟨y, hy_mem, hy_fix, _, _⟩ := hf_lip.exists_fixedPoint' hs_complete hsf (x := (0 : New.LocField u)) (by simp [s]) (edist_ne_top _ _)
  exact hellip (a + y) (by simp only [Matrix.trace_fin_two, Matrix.det_fin_two]; linear_combination ((div_eq_iff (hdenom_ne y hy_mem)).mp hy_fix).symm)

private lemma elliptic_support_trivial {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hγ_mem : γ ∈ locMaxCompact u)
    (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0)
    (g : GL (Fin 2) (New.LocField u)) (hg : g⁻¹ * γ * g ∈ locMaxCompact u) : g ∈ locCenter u ⊔ locMaxCompact u := by
  have hγ10 : Valued.v (γ.val 1 0) = 1 := elliptic_v_offdiag_eq_one γ hγ_mem hdisc hellip
  have hγ11 : Valued.v (γ.val 1 1) ≤ 1 := ((locMaxCompact_mem_iff γ).mp hγ_mem).1 1 1
  obtain ⟨t₁, t₂, b, u_mat, k, hu_mat, hk_mem, hg_eq⟩ := gl2_iwasawa_right g
  set u₀ := t₁ * t₂⁻¹; set w := u₀.val * b
  let x' : GL (Fin 2) (New.LocField u) := ⟨!![u₀.val, w; 0, 1], !![(u₀⁻¹ : (New.LocField u)ˣ).val, -b; 0, 1],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w, Matrix.mul_apply, Fin.sum_univ_two],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hg_split : g = Matrix.GeneralLinearGroup.scalar (Fin 2) t₂ * x' * k := by
    rw [hg_eq]; congr 1; exact Units.ext (Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [x', u₀, w, Units.val_mul, Units.val_inv_eq_inv_val, hu_mat,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.scalar, mul_comm]; field_simp [t₂.ne_zero])
  set M := x'⁻¹ * γ * x'
  have hM_mem : M ∈ locMaxCompact u := by
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) t₂)⁻¹ * γ * Matrix.GeneralLinearGroup.scalar (Fin 2) t₂ = γ := by
      rw [← map_inv, Matrix.GeneralLinearGroup.scalar_commute t₂⁻¹ γ, mul_assoc, map_inv, inv_mul_cancel, mul_one]
    exact (show M = k * (g⁻¹ * γ * g) * k⁻¹ by
      rw [hg_split]; calc (x')⁻¹ * γ * x' = k * (k⁻¹ * (x')⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) t₂)⁻¹ * γ *
          Matrix.GeneralLinearGroup.scalar (Fin 2) t₂) * x' * k) * k⁻¹ := by rw [hsc]; group
        _ = _ := by group) ▸ mul_mem (mul_mem hk_mem hg) (inv_mem hk_mem)
  have hM_tr : M.val.trace = γ.val.trace := by rw [show M = x'⁻¹ * γ * x' from rfl, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hM_det : M.val.det = γ.val.det := by
    rw [show M = x'⁻¹ * γ * x' from rfl, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
      mul_assoc, mul_comm γ.val.det, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  have hM10 : Valued.v (M.val 1 0) = 1 := elliptic_v_offdiag_eq_one M hM_mem (by rw [hM_tr, hM_det]; exact hdisc) (by simpa [hM_tr, hM_det] using hellip)
  have hx'_inv : (x'⁻¹).val = !![(u₀⁻¹ : (New.LocField u)ˣ).val, -b; 0, 1] := rfl
  have hx'_val : x'.val = !![u₀.val, w; 0, 1] := rfl
  have hu₀_v : Valued.v u₀.val = 1 := by
    have hM10_eq : M.val 1 0 = γ.val 1 0 * u₀.val := by
      rw [show M = x'⁻¹ * γ * x' from rfl, Units.val_mul, Units.val_mul, hx'_inv, hx'_val]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; ring
    rwa [hM10_eq, Valuation.map_mul, hγ10, one_mul] at hM10
  have hw_le : Valued.v w ≤ 1 := by
    have hM11_eq : M.val 1 1 = γ.val 1 0 * w + γ.val 1 1 := by
      rw [show M = x'⁻¹ * γ * x' from rfl, Units.val_mul, Units.val_mul, hx'_inv, hx'_val]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; ring
    have hcw : Valued.v (γ.val 1 0 * w) ≤ 1 := (show γ.val 1 0 * w = M.val 1 1 - γ.val 1 1 by rw [hM11_eq]; ring) ▸
      (Valuation.map_sub _ _ _).trans (max_le (((locMaxCompact_mem_iff M).mp hM_mem).1 1 1) hγ11)
    rwa [Valuation.map_mul, hγ10, one_mul] at hcw
  have hx'_mem : x' ∈ locMaxCompact u := mem_locMaxCompact_of_entries x'
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [x', hu₀_v, hw_le]) (by simp [x', Matrix.det_fin_two, hu₀_v])
  rw [show g = Matrix.GeneralLinearGroup.scalar (Fin 2) t₂ * (x' * k) by rw [hg_split, mul_assoc]]
  exact mul_mem (Subgroup.mem_sup_left ⟨t₂, rfl⟩) (Subgroup.mem_sup_right (mul_mem hx'_mem hk_mem))

/-- At a spherical place where `γ ∈ GL₂(𝓞_u)` has unit discriminant `v(tr² - 4 det) = 1` and
`ω_u` is unramified, `localOrbitalSum` of `1_{GL₂(𝓞_u)}` equals `1`. -/
theorem localSupportAux_eq_one_of_unit_disc {u : New.FinPlace F}
    (ω_u : (New.LocField u)ˣ →* ℂˣ)
    (hω_unram : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → ω_u z = 1)
    (γ : GL (Fin 2) (New.LocField u)) (hγ_mem : γ ∈ locMaxCompact u)
    (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1) :
    localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (locMaxCompact u)
      (localDoubleCosetTestFn ω_u (locMaxCompact u) 1) γ = 1 := by
  dsimp only [localOrbitalSum]
  let x₀ : DoubleCoset.Quotient (locCentralizer γ : Set (GL (Fin 2) (New.LocField u)))
      ((locCenter u ⊔ locMaxCompact u : Subgroup (GL (Fin 2) (New.LocField u))) : Set _) :=
    Quotient.mk (DoubleCoset.setoid _ _) 1
  have h_single : ∀ x : DoubleCoset.Quotient (locCentralizer γ : Set (GL (Fin 2) (New.LocField u)))
      ((locCenter u ⊔ locMaxCompact u : Subgroup (GL (Fin 2) (New.LocField u))) : Set _), x ≠ x₀ →
      (((locCompactModCenter γ).relIndex (locCentralizer γ ⊓ (ConjAct.toConjAct x.out • (locCenter u ⊔ locMaxCompact u))) : ℂ)⁻¹ *
        ((locCentralizer γ ⊓ (ConjAct.toConjAct x.out • (locCenter u ⊔ locMaxCompact u))).relIndex (locCompactModCenter γ) : ℂ)) *
        localDoubleCosetTestFn ω_u (locMaxCompact u) 1 (x.out⁻¹ * γ * x.out) = 0 := by
    intro x hx; suffices hzero : localDoubleCosetTestFn ω_u (locMaxCompact u) 1 (x.out⁻¹ * γ * x.out) = 0 by simp [hzero]
    by_contra hne
    have hg_ZK : x.out⁻¹ * γ * x.out ∈ locCenter u ⊔ locMaxCompact u := by by_contra hnot; exact hne (unram_testFn_unit_eq_zero ω_u hnot)
    obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff _).mp hg_ZK
    have hz_v : Valued.v z.val = 1 := by
      have hconj_det : (x.out⁻¹ * γ * x.out : GL (Fin 2) (New.LocField u)).val.det = γ.val.det := by
        rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm γ.val.det, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
      have hz_sq : Valued.v ((z⁻¹ : (New.LocField u)ˣ).val ^ 2) = 1 := by
        have hdet := ((locMaxCompact_mem_iff _).mp hz).2
        rw [show ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x.out⁻¹ * γ * x.out)).val.det = (z⁻¹ : (New.LocField u)ˣ).val ^ 2 * γ.val.det by
          rw [← map_inv, Units.val_mul, Matrix.det_mul, hconj_det, Matrix.det_fin_two]; simp [Matrix.GeneralLinearGroup.scalar, sq],
          Valuation.map_mul, ((locMaxCompact_mem_iff γ).mp hγ_mem).2, mul_one] at hdet; exact hdet
      have hv1 := v_eq_one_of_sq_eq_one hz_sq; rwa [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at hv1
    have hg_K : x.out⁻¹ * γ * x.out ∈ locMaxCompact u := by
      have hs_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locMaxCompact u := mem_locMaxCompact_of_entries _
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar, hz_v.le]) (by simp [Matrix.GeneralLinearGroup.scalar, hz_v])
      exact (show x.out⁻¹ * γ * x.out = Matrix.GeneralLinearGroup.scalar (Fin 2) z *
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x.out⁻¹ * γ * x.out)) by rw [← mul_assoc, mul_inv_cancel, one_mul]) ▸ mul_mem hs_mem hz
    obtain ⟨h, hh, k, hk, h_eq⟩ : ∃ h ∈ locCentralizer γ, ∃ k ∈ locCenter u ⊔ locMaxCompact u, x.out = h * k := by
      by_cases hsplit : ∃ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det = 0
      · obtain ⟨μ, hμ⟩ := hsplit; obtain ⟨h, hh, k, hk, h_eq⟩ := split_support_trivial γ hγ_mem hdisc hμ x.out hg_K
        exact ⟨h, hh, k, Subgroup.mem_sup_right hk, h_eq⟩
      · push Not at hsplit; exact ⟨1, (locCentralizer γ).one_mem, x.out, elliptic_support_trivial γ hγ_mem hdisc hsplit x.out hg_K, (one_mul _).symm⟩
    apply hx; rw [← @Quotient.out_eq' _ (DoubleCoset.setoid _ _) x]
    exact DoubleCoset.eq.mpr ⟨h⁻¹, (locCentralizer γ).inv_mem hh, k⁻¹, (locCenter u ⊔ locMaxCompact u).inv_mem hk, by rw [h_eq]; group⟩
  rw [finsum_eq_single _ x₀ h_single]
  obtain ⟨h, hh, k, hk, h_eq⟩ := DoubleCoset.eq.mp (@Quotient.out_eq' _ (DoubleCoset.setoid _ _) x₀)
  have hx₀_eq : x₀.out = h⁻¹ * k⁻¹ := by calc x₀.out = h⁻¹ * (h * x₀.out * k) * k⁻¹ := by group
    _ = h⁻¹ * k⁻¹ := by rw [← h_eq, mul_one]
  have hh' : h⁻¹ ∈ locCentralizer γ := (locCentralizer γ).inv_mem hh; have hk' : k⁻¹ ∈ locCenter u ⊔ locMaxCompact u := (locCenter u ⊔ locMaxCompact u).inv_mem hk
  have hS : locCentralizer γ ⊓ (ConjAct.toConjAct x₀.out • (locCenter u ⊔ locMaxCompact u)) = locCompactModCenter γ := by
    rw [hx₀_eq, map_mul, mul_smul, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hk'),
      ← Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh') (H := locCentralizer γ),
      ← Subgroup.smul_inf, locCentralizer_inf_center_sup_maxCompact γ hγ_mem hdisc, conjAct_locCompactModCenter_self hh']
  have hφ : localDoubleCosetTestFn ω_u (locMaxCompact u) 1 (x₀.out⁻¹ * γ * x₀.out) = 1 := by
    have hconj : x₀.out⁻¹ * γ * x₀.out = k⁻¹⁻¹ * γ * k⁻¹ := by
      rw [hx₀_eq, mul_inv_rev]; calc k⁻¹⁻¹ * h⁻¹⁻¹ * γ * (h⁻¹ * k⁻¹) = k⁻¹⁻¹ * (h⁻¹⁻¹ * γ * h⁻¹) * k⁻¹ := by simp only [mul_assoc]
        _ = k⁻¹⁻¹ * γ * k⁻¹ := by rw [show h⁻¹⁻¹ * γ * h⁻¹ = γ from hh']
    rw [hconj, unram_testFn_unit_conj ω_u hω_unram γ k⁻¹ hk', unram_testFn_unit_eq ω_u hω_unram (z := 1) (by rw [map_one, inv_one, one_mul]; exact hγ_mem)]; simp
  rw [hS, Subgroup.relIndex_self, hφ]; norm_num

end LocalSupportUnit
end Lib.HilbertGalois.BaseChange
