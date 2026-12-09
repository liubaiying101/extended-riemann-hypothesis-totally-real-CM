module

public import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.LocalWildDiagTorus
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The twisted diagonal torus against `Z_w ⊔ K₁(w^r)` and the constant `c_L`

For `T_τ = locTwistedCentralizer τ (diag(β₁, β₂))`, `v(β₁) < v(β₂)` (diagonal `τ`-fixed matrices):
* `locTwistedCentralizer_diagGL_inf_level`: `T_τ ⊓ (Z_w ⊔ K₁(w^r)) = locTwistedCompactModCenter`,
  so every contributing double coset has weight `1`;
* `locWildTwistedCount_ne_zero`: `c_L ≠ 0`, i.e. `T_τ \ T(L_w) (Z_w ⊔ K₁) / (Z_w ⊔ K₁)` is finite
  and nonempty (it is covered by `diag(x_L^j, 1)`, `0 ≤ j < e`, where `v(ϖ₀) = v(x_L)^e` for a
  `τ`-fixed `ϖ₀` of valuation `< 1`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildTwistedCount

variable {F : Type} [Field F] [NumberField F]

private lemma withZero_eq_one_of_le_one_mul {a b : WithZero (Multiplicative ℤ)}
    (ha : a ≤ 1) (hb : b ≤ 1) (hab : a * b = 1) : a = 1 ∧ b = 1 := by
  have ha_ge : 1 ≤ a := by
    by_contra hlt
    push Not at hlt
    have : a * b < 1 := (mul_le_of_le_one_right' hb).trans_lt hlt
    exact this.ne hab
  have ha1 : a = 1 := le_antisymm ha ha_ge
  exact ⟨ha1, by simpa [ha1] using hab⟩

private lemma diag_val_eq_one_of_trace_det {v : New.FinPlace F}
    {a b : New.LocField v} (htr : Valued.v (a + b) ≤ 1) (hdet : Valued.v (a * b) = 1) :
    Valued.v a = 1 ∧ Valued.v b = 1 := by
  have hmul : Valued.v a * Valued.v b = 1 := by simpa [Valuation.map_mul] using hdet
  have ha0 : Valued.v a ≠ 0 := fun h ↦ by simp [h] at hmul
  have hb0 : Valued.v b ≠ 0 := fun h ↦ by simp [h] at hmul
  have heq : Valued.v a = Valued.v b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hvb : Valued.v (a + b) = Valued.v b := Valuation.map_add_eq_of_lt_right Valued.v hlt
      have hb_le : Valued.v b ≤ 1 := hvb ▸ htr
      have hsq : 1 < Valued.v b * Valued.v b := by
        rw [← hmul]
        exact mul_lt_mul_of_pos_right hlt (pos_iff_ne_zero.mpr hb0)
      exact absurd hsq (not_lt_of_ge (mul_le_one' hb_le hb_le))
    · have hva : Valued.v (a + b) = Valued.v a := Valuation.map_add_eq_of_lt_left Valued.v hgt
      have ha_le : Valued.v a ≤ 1 := hva ▸ htr
      have hsq : 1 < Valued.v a * Valued.v a := by
        rw [← hmul]
        exact mul_lt_mul_of_pos_left hgt (pos_iff_ne_zero.mpr ha0)
      exact absurd hsq (not_lt_of_ge (mul_le_one' ha_le ha_le))
  have hlog : WithZero.log (Valued.v a) = WithZero.log (Valued.v b) :=
    WithZero.exp_injective (by rw [WithZero.exp_log ha0, WithZero.exp_log hb0, heq])
  have hmul_log : WithZero.exp (WithZero.log (Valued.v a) + WithZero.log (Valued.v a)) =
      WithZero.exp 0 := by
    rw [WithZero.exp_add, WithZero.exp_log ha0]
    conv_lhs => rhs; rw [heq]
    rw [hmul, WithZero.exp_zero]
  have hk0 : WithZero.log (Valued.v a) = 0 := by
    have := WithZero.exp_injective hmul_log
    omega
  have ha1 : Valued.v a = 1 := by rw [← WithZero.exp_log ha0, hk0, WithZero.exp_zero]
  have hb1 : Valued.v b = 1 := by rw [← WithZero.exp_log hb0, ← hlog, hk0, WithZero.exp_zero]
  exact ⟨ha1, hb1⟩

/-- `T_τ ⊓ (Z_w ⊔ K₁(w^r)) = locTwistedCompactModCenter τ (diag(β₁, β₂))` for `v(β₁) < v(β₂)`. -/
theorem locTwistedCentralizer_diagGL_inf_level {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {β₁ β₂ : (New.LocField w)ˣ}
    (hβ : Valued.v β₁.val < Valued.v β₂.val) (r : ℕ) :
    locTwistedCentralizer τ (TauCeti.diagGL ![β₁, β₂]) ⊓ (locCenter w ⊔ locK1 w r) =
      locTwistedCompactModCenter τ (TauCeti.diagGL ![β₁, β₂]) := by
  let δ := TauCeti.diagGL ![β₁, β₂]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro h ⟨hhT, hhZK⟩
    obtain ⟨h01, h10, hτ0, hτ1⟩ := (mem_locTwistedCentralizer_diagGL_iff τ hτ hβ).mp hhT
    obtain ⟨z, k', hk', hk'_eq⟩ := mem_locCenter_sup_iff.mp hhZK
    have hdet_mul : (h.val 0 0 * h.val 1 1) * (h⁻¹).val.det = 1 := by
      have h1 := congrArg Matrix.det (show h.val * (h⁻¹).val = 1 by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
      rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at h1
      exact h1
    have h11_ne : h.val 1 1 ≠ 0 := fun hz ↦ by simp [hz] at hdet_mul
    let z₁ : (New.LocField w)ˣ := Units.mk0 (h.val 1 1) h11_ne
    let s := Matrix.GeneralLinearGroup.scalar (Fin 2) z₁
    have hsC : s ∈ locCenter w := ⟨z₁, rfl⟩
    have hsT : s ∈ locTwistedCentralizer τ δ :=
      (mem_locTwistedCentralizer_diagGL_iff τ hτ hβ).mpr
        ⟨by simp [s], by simp [s], by simpa [s, z₁] using hτ1, by simpa [s, z₁] using hτ1⟩
    let t := s⁻¹ * h
    have htT : t ∈ locTwistedCentralizer τ δ := mul_mem (inv_mem hsT) hhT
    have hk'_val : k' = (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * h := by
      rw [hk'_eq, inv_mul_cancel_left]
    have hk'01 : k'.val 0 1 = 0 := by
      rw [hk'_val, Units.val_mul, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
      simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, h01]
    have hk'10 : k'.val 1 0 = 0 := by
      rw [hk'_val, Units.val_mul, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
      simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, h10]
    obtain ⟨hk'_ent, hk'_det, _⟩ := mem_locGamma0_iff.mp hk'.1
    have hk'_prod : Valued.v (k'.val 0 0) * Valued.v (k'.val 1 1) = 1 := by
      rw [Matrix.det_fin_two, hk'01, zero_mul, sub_zero, Valuation.map_mul] at hk'_det
      exact hk'_det
    obtain ⟨hk'00_val, hk'11_val⟩ :=
      withZero_eq_one_of_le_one_mul (hk'_ent 0 0) (hk'_ent 1 1) hk'_prod
    have hh00_val : Valued.v (h.val 0 0) = Valued.v z.val := by
      have : h.val 0 0 = z.val * k'.val 0 0 := by
        rw [hk'_eq, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
        simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, Valuation.map_mul, hk'00_val, mul_one]
    have hh11_val : Valued.v (h.val 1 1) = Valued.v z.val := by
      have : h.val 1 1 = z.val * k'.val 1 1 := by
        rw [hk'_eq, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
        simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, Valuation.map_mul, hk'11_val, mul_one]
    have ht00 : t.val 0 0 = (h.val 1 1)⁻¹ * h.val 0 0 := by
      simp [t, s, z₁, ← map_inv, Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have ht11 : t.val 1 1 = 1 := by
      simp [t, s, z₁, ← map_inv, Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two,
        inv_mul_cancel₀ h11_ne]
    have hv11_ne : Valued.v (h.val 1 1) ≠ 0 := by simp [h11_ne]
    have ht_tr : Valued.v t.val.trace ≤ 1 := by
      rw [Matrix.trace_fin_two, ht11]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (by simp))
      rw [ht00, Valuation.map_mul, map_inv₀, hh00_val, hh11_val,
        inv_mul_cancel₀ (by rwa [← hh11_val])]
    have ht_det : Valued.v t.val.det = 1 := by
      have ht01 : t.val 0 1 = 0 := by
        simp [t, s, ← map_inv, Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, h01]
      have ht10 : t.val 1 0 = 0 := by
        simp [t, s, ← map_inv, Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, h10]
      rw [Matrix.det_fin_two, ht01, ht10, mul_zero, sub_zero, ht11, mul_one, ht00,
        Valuation.map_mul, map_inv₀, hh00_val, hh11_val,
        inv_mul_cancel₀ (by rwa [← hh11_val])]
    have h_eq : h = s * t := by simp [t]
    rw [h_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hsC, hsT⟩)
      (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨htT, ht_tr, ht_det⟩))
  · exact le_inf inf_le_right (inf_le_left.trans le_sup_left)
  · rw [Subgroup.closure_le]
    rintro t ⟨htT, ht_tr, ht_det⟩
    refine ⟨htT, ?_⟩
    obtain ⟨ht01, ht10, _, _⟩ := (mem_locTwistedCentralizer_diagGL_iff τ hτ hβ).mp htT
    have htr' : Valued.v (t.val 0 0 + t.val 1 1) ≤ 1 := by
      simpa [Matrix.trace_fin_two] using ht_tr
    have hdet' : Valued.v (t.val 0 0 * t.val 1 1) = 1 := by
      simpa [Matrix.det_fin_two, ht01, ht10] using ht_det
    obtain ⟨ha1, hb1⟩ := diag_val_eq_one_of_trace_det htr' hdet'
    have ha_ne : t.val 0 0 ≠ 0 := fun hz ↦ by simp [hz] at ha1
    have hb_ne : t.val 1 1 ≠ 0 := fun hz ↦ by simp [hz] at hb1
    let a : (New.LocField w)ˣ := Units.mk0 (t.val 0 0) ha_ne
    let b : (New.LocField w)ˣ := Units.mk0 (t.val 1 1) hb_ne
    have hab1 : Valued.v (a * b⁻¹).val = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀]
      simp [a, b, ha1, hb1]
    have ht_eq : t = Matrix.GeneralLinearGroup.scalar (Fin 2) b *
        TauCeti.diagGL ![a * b⁻¹, 1] := Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j
      · change t.val 0 0 = (Matrix.GeneralLinearGroup.scalar (Fin 2) b *
            TauCeti.diagGL ![a * b⁻¹, 1]).val 0 0
        simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
          TauCeti.diagGL_apply, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero,
          Matrix.cons_val_zero, Units.val_inv_eq_inv_val]
        change t.val 0 0 = t.val 1 1 * (t.val 0 0 * (t.val 1 1)⁻¹)
        rw [mul_left_comm, mul_inv_cancel₀ hb_ne, mul_one]
      · simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, ht01]
      · simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, ht10]
      · simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, b]
    exact mem_locCenter_sup_iff.mpr ⟨b, TauCeti.diagGL ![a * b⁻¹, 1], diagGL_mem_locK1 r hab1, ht_eq⟩

/-- **The twisted-side constant is nonzero**: finitely many (and at least one) double cosets of
`T_τ \ GL₂(L_w) / (Z_w ⊔ K₁(w^r))` meet the diagonal torus. -/
theorem locWildTwistedCount_ne_zero {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {x_L : (New.LocField w)ˣ}
    (hx_L : Valued.v x_L.val = WithZero.exp (-1)) (r : ℕ) {ϖ₀ : (New.LocField w)ˣ}
    (hϖ₀ : τ ϖ₀.val = ϖ₀.val) (hϖ₀_lt : Valued.v ϖ₀.val < 1) :
    locWildTwistedCount τ x_L (locK1 w r) ≠ 0 := by
  let Tτ := locTwistedCentralizer τ (TauCeti.diagGL ![x_L, 1])
  let ZK := locCenter w ⊔ locK1 w r
  let S := {q : DoubleCoset.Quotient (Tτ : Set (GL (Fin 2) (New.LocField w))) ZK //
    ∃ t₁ t₂ : (New.LocField w)ˣ, q = DoubleCoset.mk Tτ ZK (TauCeti.diagGL ![t₁, t₂])}
  change (Nat.card S : ℂ) ≠ 0
  rw [Nat.cast_ne_zero, ← pos_iff_ne_zero]
  have hx_lt : Valued.v x_L.val < Valued.v (1 : (New.LocField w)ˣ).val := by
    rw [hx_L, Units.val_one, map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hϖ₀_ne : Valued.v ϖ₀.val ≠ 0 := by simp [ϖ₀.ne_zero]
  have hk₀_lt : WithZero.log (Valued.v ϖ₀.val) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hϖ₀_ne, WithZero.exp_zero]
    exact hϖ₀_lt
  let e : ℕ := (-WithZero.log (Valued.v ϖ₀.val)).toNat
  have he_pos : 0 < e := by omega
  have he_val : Valued.v ϖ₀.val = WithZero.exp (-(e : ℤ)) := by
    rw [← WithZero.exp_log hϖ₀_ne]
    congr 1
    omega
  have hcover : ∀ q : S, ∃ j : Fin e,
      q.1 = DoubleCoset.mk Tτ ZK (TauCeti.diagGL ![x_L ^ j.1, 1]) := by
    rintro ⟨q, t₁, t₂, rfl⟩
    let t : (New.LocField w)ˣ := t₁ * t₂⁻¹
    have hdiag_split : TauCeti.diagGL ![t₁, t₂] =
        TauCeti.diagGL ![t, 1] * Matrix.GeneralLinearGroup.scalar (Fin 2) t₂ := by
      rw [← TauCeti.diagGL_const, ← map_mul]
      congr 1
      ext i; fin_cases i <;> simp [t]
    have hq_eq : DoubleCoset.mk Tτ ZK (TauCeti.diagGL ![t₁, t₂]) =
        DoubleCoset.mk Tτ ZK (TauCeti.diagGL ![t, 1]) := by
      rw [hdiag_split]
      exact @DoubleCoset.mk_mul_mem _ _ Tτ ZK
        ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) t₂, Subgroup.mem_sup_left ⟨t₂, rfl⟩⟩ _
    have ht_ne : Valued.v t.val ≠ 0 := by simp [t.ne_zero]
    let k : ℤ := WithZero.log (Valued.v t.val)
    have hk_val : Valued.v t.val = WithZero.exp k := (WithZero.exp_log ht_ne).symm
    let m : ℤ := (-k) / (e : ℤ)
    let j_int : ℤ := (-k) % (e : ℤ)
    have hj0 : 0 ≤ j_int := Int.emod_nonneg (-k) (by positivity)
    have hje : j_int < (e : ℤ) := Int.emod_lt_of_pos (-k) (by positivity)
    let j : Fin e := ⟨j_int.toNat, by omega⟩
    have hdiv : (e : ℤ) * m + (j.1 : ℤ) = -k := by
      have h := Int.mul_ediv_add_emod (-k) (e : ℤ)
      dsimp only [m, j_int, j] at h ⊢
      rw [Int.toNat_of_nonneg hj0]
      exact h
    let hL := TauCeti.diagGL ![ϖ₀ ^ (-m), 1]
    have hhL : hL ∈ Tτ := by
      refine (mem_locTwistedCentralizer_diagGL_iff τ hτ hx_lt).mpr ?_
      refine ⟨by simp [hL], by simp [hL], ?_, by simp [hL]⟩
      simp only [hL, TauCeti.diagGL_apply, ↓reduceIte, Matrix.cons_val_zero]
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ₀]
    let u : (New.LocField w)ˣ := (x_L ^ j.1)⁻¹ * (ϖ₀ ^ (-m) * t)
    have hu_val : Valued.v u.val = 1 := by
      simp only [u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        Units.val_zpow_eq_zpow_val, Valuation.map_mul, map_inv₀, map_pow, map_zpow₀,
        hx_L, he_val, hk_val, ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_neg,
        ← WithZero.exp_add, ← WithZero.exp_zero, nsmul_eq_mul, smul_eq_mul]
      congr 1
      linarith [hdiv]
    let hR := TauCeti.diagGL ![u, 1]
    have hhR : hR ∈ ZK := Subgroup.mem_sup_right (diagGL_mem_locK1 r hu_val)
    have hmul_eq : hL * TauCeti.diagGL ![t, 1] = TauCeti.diagGL ![x_L ^ j.1, 1] * hR := by
      simp only [hL, hR, ← map_mul]
      congr 1
      ext i; fin_cases i <;> simp [u]
    refine ⟨j, ?_⟩
    dsimp only
    rw [hq_eq, ← @DoubleCoset.mk_mem_mul _ _ Tτ ZK ⟨hL, hhL⟩ (TauCeti.diagGL ![t, 1]), hmul_eq,
      @DoubleCoset.mk_mul_mem _ _ Tτ ZK ⟨hR, hhR⟩ (TauCeti.diagGL ![x_L ^ j.1, 1])]
  let f : S → Fin e := fun q ↦ Classical.choose (hcover q)
  have hf_inj : Function.Injective f := fun q₁ q₂ hfq ↦ by
    apply Subtype.ext
    rw [Classical.choose_spec (hcover q₁), Classical.choose_spec (hcover q₂)]
    change DoubleCoset.mk Tτ ZK (TauCeti.diagGL ![x_L ^ (f q₁).1, 1]) =
      DoubleCoset.mk Tτ ZK (TauCeti.diagGL ![x_L ^ (f q₂).1, 1])
    rw [hfq]
  have : Finite S := Finite.of_injective f hf_inj
  have : Nonempty S := ⟨⟨DoubleCoset.mk Tτ ZK (TauCeti.diagGL ![1, 1]), 1, 1, rfl⟩⟩
  exact Nat.card_pos

end WildTwistedCount

end Lib.HilbertGalois.BaseChange
