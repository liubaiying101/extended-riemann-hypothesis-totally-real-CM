module

public import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.LocalWildDiagTorus
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Non-vanishing of the split-side weight `c_F`

With `T = locCentralizer (diag(x, 1))` (the diagonal torus), `T₀ = locCompactModCenter (diag(x, 1))`
(`= Z_v · T(𝓞_v)`) and `S = T ⊓ (Z_v ⊔ K'_v)`:
* `inf_locWildLevel_le_locCompactModCenter`: `S ≤ T₀`, so `T₀.relIndex S = 1`;
* `relIndex_inf_locWildLevel_ne_zero`: `[T₀ : S] < ∞`, since
  `S ⊇ Z_v · {diag(u, 1) | u ∈ 1 + v^{r'} 𝓞_v}` and `𝓞_v / v^{r'} 𝓞_v` is finite
  (`New.isCompact_LocInt`, `IsCompact.relIndex_ne_zero_add`);
* `locWildSplitWeight_ne_zero`: `c_F ≠ 0`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildSplitWeight

variable {F : Type} [Field F] [NumberField F]

private lemma scalar_mem_locCentralizer {v : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField v)) (z : (New.LocField v)ˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locCentralizer γ := by
  change (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * γ *
      Matrix.GeneralLinearGroup.scalar (Fin 2) z = γ
  rw [mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute z γ, ← mul_assoc,
    inv_mul_cancel, one_mul]

private lemma diagGL_ne_one {v : New.FinPlace F} {x : (New.LocField v)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) : x ≠ 1 := by
  intro h
  have h1 : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) = 1 := by
    rw [← hx, h, Units.val_one, map_one]
  exact absurd h1 ((WithZero.exp_lt_exp.mpr (by omega : (-1 : ℤ) < 0)).trans_eq
    WithZero.exp_zero).ne

private lemma diag_val_one_of_trace_det {v : New.FinPlace F}
    {t : GL (Fin 2) (New.LocField v)} (ht01 : t.val 0 1 = 0) (ht10 : t.val 1 0 = 0)
    (htr : Valued.v t.val.trace ≤ 1) (hdet : Valued.v t.val.det = 1) :
    Valued.v (t.val 0 0) = 1 ∧ Valued.v (t.val 1 1) = 1 := by
  have htr' : Valued.v (t.val 0 0 + t.val 1 1) ≤ 1 := by
    simpa [Matrix.trace_fin_two] using htr
  have hmul : Valued.v (t.val 0 0) * Valued.v (t.val 1 1) = 1 := by
    rw [← Valuation.map_mul]
    simpa [Matrix.det_fin_two, ht01, ht10] using hdet
  have ha_le : Valued.v (t.val 0 0) ≤ 1 := by
    by_contra ha_gt
    have ha_gt' : 1 < Valued.v (t.val 0 0) := lt_of_not_ge ha_gt
    have hb_lt : Valued.v (t.val 1 1) < 1 := by
      by_contra hb_ge
      have h1 : Valued.v (t.val 0 0) ≤ Valued.v (t.val 0 0) * Valued.v (t.val 1 1) :=
        le_mul_of_one_le_right zero_le (not_lt.mp hb_ge)
      exact ha_gt'.not_ge (h1.trans_eq hmul)
    have heq : Valued.v (t.val 0 0 + t.val 1 1) = Valued.v (t.val 0 0) :=
      Valuation.map_add_eq_of_lt_left Valued.v (hb_lt.trans ha_gt')
    exact ha_gt'.not_ge (heq ▸ htr')
  have hb_le : Valued.v (t.val 1 1) ≤ 1 := by
    by_contra hb_gt
    have hb_gt' : 1 < Valued.v (t.val 1 1) := lt_of_not_ge hb_gt
    have ha_lt : Valued.v (t.val 0 0) < 1 := by
      by_contra ha_ge
      have h1 : Valued.v (t.val 1 1) ≤ Valued.v (t.val 0 0) * Valued.v (t.val 1 1) :=
        le_mul_of_one_le_left zero_le (not_lt.mp ha_ge)
      exact hb_gt'.not_ge (h1.trans_eq hmul)
    have heq : Valued.v (t.val 0 0 + t.val 1 1) = Valued.v (t.val 1 1) :=
      Valuation.map_add_eq_of_lt_right Valued.v (ha_lt.trans hb_gt')
    exact hb_gt'.not_ge (heq ▸ htr')
  refine ⟨le_antisymm ha_le ?_, le_antisymm hb_le ?_⟩
  · by_contra ha_lt
    exact (mul_lt_one_of_lt_of_le (not_le.mp ha_lt) hb_le).ne hmul
  · by_contra hb_lt
    rw [mul_comm] at hmul
    exact (mul_lt_one_of_lt_of_le (not_le.mp hb_lt) ha_le).ne hmul

private def unitValSubgroup (v : New.FinPlace F) : Subgroup (New.LocField v)ˣ where
  carrier := {u | Valued.v u.val = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change Valued.v (a * b).val = 1
    rw [Units.val_mul, map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change Valued.v a⁻¹.val = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one]

private def diagRatio {v : New.FinPlace F} {x : (New.LocField v)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) :
    locCentralizer (TauCeti.diagGL ![x, 1]) →* (New.LocField v)ˣ where
  toFun g :=
    let hdiag := (mem_locCentralizer_diagGL_iff (diagGL_ne_one hx)).mp g.2
    have hdet : g.1.val 0 0 * g.1.val 1 1 ≠ 0 := by
      have hd : g.1.val.det ≠ 0 := g.1.det.ne_zero
      rwa [Matrix.det_fin_two, hdiag.1, hdiag.2, mul_zero, sub_zero] at hd
    Units.mk0 (g.1.val 0 0) (left_ne_zero_of_mul hdet) *
      (Units.mk0 (g.1.val 1 1) (right_ne_zero_of_mul hdet))⁻¹
  map_one' := by ext; simp
  map_mul' a b := by
    have ha := (mem_locCentralizer_diagGL_iff (diagGL_ne_one hx)).mp a.2
    have hb := (mem_locCentralizer_diagGL_iff (diagGL_ne_one hx)).mp b.2
    ext
    simp only [Subgroup.coe_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
      Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2, mul_zero, add_zero, zero_add]
    rw [mul_inv_rev, mul_comm _ (a.1.val 1 1)⁻¹, mul_mul_mul_comm]

/-- `T ⊓ (Z_v ⊔ K'_v) ≤ T₀` for the diagonal torus `T` and
`T₀ = locCompactModCenter (diag(x, 1))`: a diagonal `scalar z * k'`, `k' ∈ K'_v`, is
`scalar t₂ * diag(unit, 1)`. -/
theorem inf_locWildLevel_le_locCompactModCenter
    {v : New.FinPlace F} {r' : ℕ} (hr' : 0 < r')
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H) :
    locCentralizer (TauCeti.diagGL ![x, 1]) ⊓
        (locCenter v ⊔ locWildLevel v r' H U₂ hU₂_unit hU₂_cong) ≤
      locCompactModCenter (TauCeti.diagGL ![x, 1]) := by
  let _ := hr'
  let _ := hx
  let _ := hU₂_H
  intro g ⟨hgT, hgZK⟩
  obtain ⟨z, k', hk', rfl⟩ := mem_locCenter_sup_iff.mp hgZK
  have hzT : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈
      locCentralizer (TauCeti.diagGL ![x, 1]) := scalar_mem_locCentralizer _ z
  have hz_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈
      locCompactModCenter (TauCeti.diagGL ![x, 1]) :=
    Subgroup.mem_sup_left ⟨⟨z, rfl⟩, hzT⟩
  have hk'T : k' ∈ locCentralizer (TauCeti.diagGL ![x, 1]) := by
    have hmul : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z * k') ∈
        locCentralizer (TauCeti.diagGL ![x, 1]) := mul_mem (inv_mem hzT) hgT
    simpa using hmul
  have hk'0 : k' ∈ locGamma0 v r' := hk'.1
  obtain ⟨hk'le, hk'det, -⟩ := mem_locGamma0_iff.mp hk'0
  have hk'tr : Valued.v k'.val.trace ≤ 1 := by
    rw [Matrix.trace_fin_two]
    exact (Valuation.map_add _ _ _).trans (max_le (hk'le 0 0) (hk'le 1 1))
  have hk'_mem : k' ∈ locCompactModCenter (TauCeti.diagGL ![x, 1]) :=
    Subgroup.mem_sup_right (Subgroup.subset_closure ⟨hk'T, hk'tr, hk'det⟩)
  exact mul_mem hz_mem hk'_mem

/-- `S = T ⊓ (Z_v ⊔ K'_v)` has finite index in `T₀ = locCompactModCenter (diag(x, 1))`. -/
theorem relIndex_inf_locWildLevel_ne_zero
    {v : New.FinPlace F} {r' : ℕ} (hr' : 0 < r')
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H) :
    (locCentralizer (TauCeti.diagGL ![x, 1]) ⊓
        (locCenter v ⊔ locWildLevel v r' H U₂ hU₂_unit hU₂_cong)).relIndex
      (locCompactModCenter (TauCeti.diagGL ![x, 1])) ≠ 0 := by
  let γ := TauCeti.diagGL ![x, 1]
  let T := locCentralizer γ
  let T₀ := locCompactModCenter γ
  let K' := locWildLevel v r' H U₂ hU₂_unit hU₂_cong
  let S := T ⊓ (locCenter v ⊔ K')
  have hT₀_le : T₀ ≤ ((unitValSubgroup v).comap (diagRatio hx)).map T.subtype := by
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · rintro g ⟨⟨z, rfl⟩, hgT⟩
      refine ⟨⟨_, hgT⟩, ?_, rfl⟩
      simp [diagRatio, unitValSubgroup]
    · rintro t ⟨htT, htr, hdet⟩
      have hdiag := (mem_locCentralizer_diagGL_iff (diagGL_ne_one hx)).mp htT
      obtain ⟨ht00, ht11⟩ := diag_val_one_of_trace_det hdiag.1 hdiag.2 htr hdet
      refine ⟨⟨t, htT⟩, ?_, rfl⟩
      simp [diagRatio, unitValSubgroup, ht00, ht11]
  have hT₀_T : T₀ ≤ T := fun g hg ↦ by
    obtain ⟨t, -, rfl⟩ := hT₀_le hg
    exact t.2
  let φ : T₀ →* (New.LocField v)ˣ := (diagRatio hx).comp (Subgroup.inclusion hT₀_T)
  have hφ_val : ∀ g : T₀, Valued.v (φ g).val = 1 := fun g ↦ by
    obtain ⟨t, ht, htg⟩ := hT₀_le g.2
    have hgt : Subgroup.inclusion hT₀_T g = t := Subtype.ext htg.symm
    change Valued.v (diagRatio hx (Subgroup.inclusion hT₀_T g)).val = 1
    rw [hgt]
    exact ht
  let K₀ : Subgroup T₀ := (locUnitCong v r' hr').comap φ
  have hK₀_le : K₀ ≤ S.subgroupOf T₀ := by
    intro g hg
    change (g : GL (Fin 2) (New.LocField v)) ∈ S
    refine ⟨hT₀_T g.2, ?_⟩
    have hw_cong : Valued.v ((φ g).val - 1) ≤ WithZero.exp (-(r' : ℤ)) := hg
    obtain ⟨u, hu, hu_eq⟩ := hU₂_cong (φ g).val hw_cong
    have hu_eq' : φ g = u := Units.ext hu_eq.symm
    have hw_U₂ : φ g ∈ U₂ := hu_eq' ▸ hu
    have hw_K' : TauCeti.diagGL ![φ g, 1] ∈ K' :=
      diagGL_mem_locWildLevel hU₂_unit hU₂_cong (hU₂_unit _ hw_U₂) (hU₂_H hw_U₂)
    have hdiag := (mem_locCentralizer_diagGL_iff (diagGL_ne_one hx)).mp (hT₀_T g.2)
    have hdet : g.1.val 0 0 * g.1.val 1 1 ≠ 0 := by
      have hd : g.1.val.det ≠ 0 := g.1.det.ne_zero
      rwa [Matrix.det_fin_two, hdiag.1, hdiag.2, mul_zero, sub_zero] at hd
    have hg11 : g.1.val 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    let d₁ : (New.LocField v)ˣ := Units.mk0 (g.1.val 1 1) hg11
    have hg_eq : g.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) d₁ * TauCeti.diagGL ![φ g, 1] := by
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j
      · have h00 : (Matrix.GeneralLinearGroup.scalar (Fin 2) d₁ *
            TauCeti.diagGL ![φ g, 1]).val 0 0 = d₁.val * (φ g).val := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hval : (φ g).val = g.1.val 0 0 * (g.1.val 1 1)⁻¹ := by
          simp [φ, diagRatio, Units.val_inv_eq_inv_val]
        change g.1.val 0 0 = (Matrix.GeneralLinearGroup.scalar (Fin 2) d₁ *
          TauCeti.diagGL ![φ g, 1]).val 0 0
        rw [h00, hval]
        change g.1.val 0 0 = g.1.val 1 1 * (g.1.val 0 0 * (g.1.val 1 1)⁻¹)
        rw [mul_left_comm, mul_inv_cancel₀ hg11, mul_one]
      · simp [hdiag.1]
      · simp [hdiag.2]
      · simp [d₁]
    rw [hg_eq]
    exact mul_mem (Subgroup.mem_sup_left ⟨d₁, rfl⟩) (Subgroup.mem_sup_right hw_K')
  let I_r' : AddSubgroup (New.LocField v) :=
    { carrier := {z | Valued.v z ≤ WithZero.exp (-(r' : ℤ))}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change Valued.v (a + b) ≤ WithZero.exp (-(r' : ℤ))
        exact (Valuation.map_add _ _ _).trans (max_le ha hb)
      neg_mem' := fun {a} ha ↦ by simpa using ha }
  have hI_open : IsOpen (I_r' : Set (New.LocField v)) := by
    have hset : (I_r' : Set (New.LocField v)) =
        {z : New.LocField v | Valued.v z < WithZero.exp (-(r' : ℤ) + 1)} := by
      ext z
      change Valued.v z ≤ WithZero.exp (-(r' : ℤ)) ↔ Valued.v z < WithZero.exp (-(r' : ℤ) + 1)
      rcases eq_or_ne (Valued.v z) 0 with hz0 | hz0
      · simp [hz0, WithZero.exp_pos]
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hz0
        rw [← hk]
        change WithZero.exp (Multiplicative.toAdd k) ≤ WithZero.exp (-(r' : ℤ)) ↔
          WithZero.exp (Multiplicative.toAdd k) < WithZero.exp (-(r' : ℤ) + 1)
        rw [WithZero.exp_le_exp, WithZero.exp_lt_exp]
        omega
    exact hset ▸ New.isOpen_v_lt v (WithZero.exp (-(r' : ℤ) + 1))
  let L_int : AddSubgroup (New.LocField v) := (New.LocInt v).toAddSubgroup
  have hL_compact : IsCompact (L_int : Set (New.LocField v)) := New.isCompact_LocInt v
  have h_idx_ne : I_r'.relIndex L_int ≠ 0 := hL_compact.relIndex_ne_zero_add hI_open
  have : Finite (L_int ⧸ I_r'.addSubgroupOf L_int) := Nat.finite_of_card_ne_zero h_idx_ne
  let f_raw : T₀ → L_int ⧸ I_r'.addSubgroupOf L_int := fun g ↦
    QuotientAddGroup.mk ⟨(φ g).val, New.mem_LocInt.mpr (hφ_val g).le⟩
  have hf_iff : ∀ g₁ g₂ : T₀, f_raw g₁ = f_raw g₂ ↔ g₁⁻¹ * g₂ ∈ K₀ := by
    intro g₁ g₂
    rw [QuotientAddGroup.eq]
    have h1 : -(φ g₁).val + (φ g₂).val = (φ g₂).val - (φ g₁).val := (sub_eq_neg_add _ _).symm
    have h2 : (φ (g₁⁻¹ * g₂)).val - 1 = (φ g₁)⁻¹.val * ((φ g₂).val - (φ g₁).val) := by
      rw [map_mul, map_inv, Units.val_mul, mul_sub, ← Units.val_mul (φ g₁)⁻¹ (φ g₁),
        inv_mul_cancel, Units.val_one]
    change Valued.v (-(φ g₁).val + (φ g₂).val) ≤ WithZero.exp (-(r' : ℤ)) ↔
      Valued.v ((φ (g₁⁻¹ * g₂)).val - 1) ≤ WithZero.exp (-(r' : ℤ))
    rw [h1, h2, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, hφ_val g₁, inv_one, one_mul]
  let f : T₀ ⧸ K₀ → L_int ⧸ I_r'.addSubgroupOf L_int :=
    Quotient.lift f_raw (fun g₁ g₂ h ↦ (hf_iff g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp h))
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h g₁ =>
    induction q₂ using Quotient.inductionOn with | h g₂ =>
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((hf_iff g₁ g₂).mp hq))
  have : Finite (T₀ ⧸ K₀) := Finite.of_injective f hf_inj
  have hK₀_ne : K₀.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  exact ne_zero_of_dvd_ne_zero hK₀_ne (Subgroup.index_dvd_of_le hK₀_le)

/-- **The split-side weight is nonzero**: `c_F = 1⁻¹ * [T₀ : S] ≠ 0`. -/
theorem locWildSplitWeight_ne_zero
    {v : New.FinPlace F} {r' : ℕ} (hr' : 0 < r')
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H) :
    locWildSplitWeight v x (locWildLevel v r' H U₂ hU₂_unit hU₂_cong) ≠ 0 := by
  have hle := inf_locWildLevel_le_locCompactModCenter hr' hx hU₂_unit hU₂_cong hU₂_H
  have hne := relIndex_inf_locWildLevel_ne_zero hr' hx hU₂_unit hU₂_cong hU₂_H
  have hone : (locCompactModCenter (TauCeti.diagGL ![x, 1])).relIndex
      (locCentralizer (TauCeti.diagGL ![x, 1]) ⊓
        (locCenter v ⊔ locWildLevel v r' H U₂ hU₂_unit hU₂_cong)) = 1 :=
    Subgroup.relIndex_eq_one.mpr hle
  change ((_ : ℂ)⁻¹ * _) ≠ 0
  rw [hone, Nat.cast_one, inv_one, one_mul]
  exact Nat.cast_ne_zero.mpr hne

end WildSplitWeight

end Lib.HilbertGalois.BaseChange
