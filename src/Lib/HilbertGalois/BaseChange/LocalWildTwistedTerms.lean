module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalWildDiagTorus
import Lib.HilbertGalois.BaseChange.LocalWildDoubleCosetDiag
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.LocalWildTestFn
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Terms of the twisted orbital sum of a diagonal element

For `δ₀ = diag(β₁, β₂)` with `v(β₁ β₂⁻¹ x_L^{-M}) = 1`, `T = locTwistedCentralizer τ δ₀` and
`Φ = localDoubleCosetTestFn ω' K₁(w^r) diag(x_L^M, 1)`, `M ≥ r > 0`:
* `wild_twisted_diag_rep_of_testFn_ne_zero`: `Φ (g⁻¹ δ₀ τ(g)) ≠ 0` forces `g ∈ T(L_w) · K₁(w^r)`;
* `wild_twisted_testFn_of_diag_rep`: on `g ∈ T · T(L_w) · (Z_w ⊔ K₁)` the value is `ω'(β₂)⁻¹`;
* `wild_twisted_stabilizer_of_diag_rep`: for such `g`, `T ⊓ g (Z_w ⊔ K₁) g⁻¹ = T ⊓ (Z_w ⊔ K₁)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildTwistedTerms

variable {F : Type} [Field F] [NumberField F]

/-- **Support**: if `Φ (g⁻¹ diag(β₁, β₂) τ(g)) ≠ 0` then `g = diag(t₁, t₂) * k` with
`k ∈ K₁(w^r)`. -/
theorem wild_twisted_diag_rep_of_testFn_ne_zero {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {p : ℕ} (hp : 0 < p)
    (hτ_pow : τ ^ p = 1) {r M : ℕ} (hr : 0 < r) (hM : r ≤ M) {x_L : (New.LocField w)ˣ}
    (hx_L : Valued.v x_L.val = WithZero.exp (-1)) {ω' : (New.LocField w)ˣ →* ℂˣ}
    {β₁ β₂ : (New.LocField w)ˣ} (hβ : Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1)
    {g : GL (Fin 2) (New.LocField w)}
    (hne : localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1])
      (g⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ g) ≠ 0) :
    ∃ (t₁ t₂ : (New.LocField w)ˣ) (k : GL (Fin 2) (New.LocField w)),
      k ∈ locK1 w r ∧ g = TauCeti.diagGL ![t₁, t₂] * k := by
  obtain ⟨z, hz⟩ := exists_of_localDoubleCosetTestFn_ne_zero hne
  obtain ⟨k₁, α₁, α₂, hk₁, hα₁, hα₂, hconj⟩ :=
    exists_locK1_twisted_diag τ hτ hp hτ_pow hr hM hx_L hz
  have hM_pos : (0 : ℤ) < M := by omega
  have hx_pow : Valued.v (x_L ^ M).val = WithZero.exp (-(M : ℤ)) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hx_L, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  have h_exp_lt : WithZero.exp (-(M : ℤ)) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hβ_lt : Valued.v β₁.val < Valued.v β₂.val := by
    have hsplit : β₁ = (β₁ * β₂⁻¹ * x_L⁻¹ ^ M) * β₂ * x_L ^ M := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      rw [mul_assoc, mul_assoc, mul_left_comm (x_L.val⁻¹ ^ M) β₂.val (x_L.val ^ M),
        ← mul_pow, inv_mul_cancel₀ x_L.ne_zero, one_pow, mul_one,
        mul_assoc β₁.val β₂.val⁻¹ β₂.val, inv_mul_cancel₀ β₂.ne_zero, mul_one]
    rw [hsplit, Units.val_mul, Units.val_mul, Valuation.map_mul, Valuation.map_mul, hβ, one_mul,
      hx_pow]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr β₂.ne_zero))
      h_exp_lt
  have hα_lt : Valued.v α₁.val < Valued.v α₂.val := by
    have hsplit : α₁ = (α₁ * x_L⁻¹ ^ M) * x_L ^ M := by
      rw [inv_pow, mul_assoc, inv_mul_cancel, mul_one]
    rw [hsplit, Units.val_mul, Valuation.map_mul, hα₁, one_mul, hx_pow, hα₂]
    exact h_exp_lt
  have hζ_lt : Valued.v (z * α₁).val < Valued.v (z * α₂).val := by
    rw [Units.val_mul, Units.val_mul, Valuation.map_mul, Valuation.map_mul]
    exact mul_lt_mul_of_pos_left hα_lt
      (pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr z.ne_zero))
  have hy : (g * k₁)⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ (g * k₁) =
      TauCeti.diagGL ![z * α₁, z * α₂] := by
    have hcomm : Matrix.GeneralLinearGroup.scalar (Fin 2) z * k₁⁻¹ =
        k₁⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) z :=
      Matrix.GeneralLinearGroup.scalar_commute z k₁⁻¹
    have h_lhs : (g * k₁)⁻¹ * TauCeti.diagGL ![β₁, β₂] *
        Matrix.GeneralLinearGroup.map τ (g * k₁) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) z *
          (k₁⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            (g⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ g)) *
            Matrix.GeneralLinearGroup.map τ k₁) := by
      rw [mul_inv_rev, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) z) k₁⁻¹, hcomm,
        mul_assoc k₁⁻¹, ← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) z)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹, mul_inv_cancel, one_mul]
    rw [h_lhs, hconj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, TauCeti.diagGL_apply]
  obtain ⟨hy01, hy10, -, -⟩ := diag_of_twisted_conj_diagGL τ hτ hβ_lt hζ_lt hy
  have hdet_ne : (g * k₁).val 0 0 * (g * k₁).val 1 1 ≠ 0 := by
    have hdet : (g * k₁).val.det = (g * k₁).val 0 0 * (g * k₁).val 1 1 := by
      rw [Matrix.det_fin_two, hy01, hy10, mul_zero, sub_zero]
    rw [← hdet]
    exact (Matrix.GeneralLinearGroup.det (g * k₁)).ne_zero
  refine ⟨Units.mk0 ((g * k₁).val 0 0) (left_ne_zero_of_mul hdet_ne),
    Units.mk0 ((g * k₁).val 1 1) (right_ne_zero_of_mul hdet_ne), k₁⁻¹, (locK1 w r).inv_mem hk₁, ?_⟩
  refine eq_mul_inv_of_mul_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_apply, hy01, hy10]

/-- **Value**: for `g = h * diag(t₁, t₂) * k` with `h` in the twisted centralizer of
`diag(β₁, β₂)` and `k ∈ Z_w ⊔ K₁(w^r)`, `Φ (g⁻¹ diag(β₁, β₂) τ(g)) = ω'(β₂)⁻¹`. -/
theorem wild_twisted_testFn_of_diag_rep {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {r M : ℕ} (hr : 0 < r)
    (hM : r ≤ M) {x_L : (New.LocField w)ˣ} (hx_L : Valued.v x_L.val = WithZero.exp (-1))
    {ω' : (New.LocField w)ˣ →* ℂˣ} (hω' : ∀ u ∈ locUnitCong w r hr, ω' u = 1)
    (hω'_τ : ∀ t t' : (New.LocField w)ˣ, t'.val = τ t.val → ω' t' = ω' t)
    {β₁ β₂ : (New.LocField w)ˣ} (hβ : Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1)
    {g h k : GL (Fin 2) (New.LocField w)} {t₁ t₂ : (New.LocField w)ˣ}
    (hh : h ∈ locTwistedCentralizer τ (TauCeti.diagGL ![β₁, β₂]))
    (hk : k ∈ locCenter w ⊔ locK1 w r) (hg : g = h * TauCeti.diagGL ![t₁, t₂] * k) :
    localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1])
        (g⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ g) =
      ((ω' β₂ : ℂˣ) : ℂ)⁻¹ := by
  let _ := hM
  set d := TauCeti.diagGL ![t₁, t₂]
  have hh_eq : h⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ h =
      TauCeti.diagGL ![β₁, β₂] := hh
  have hconj_eq : g⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ g =
      k⁻¹ * (d⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ d) *
        Matrix.GeneralLinearGroup.map τ k := by
    rw [hg, mul_inv_rev, mul_inv_rev, map_mul, map_mul]
    calc (k⁻¹ * (d⁻¹ * h⁻¹)) * TauCeti.diagGL ![β₁, β₂] *
          (Matrix.GeneralLinearGroup.map τ h * Matrix.GeneralLinearGroup.map τ d *
            Matrix.GeneralLinearGroup.map τ k)
        = k⁻¹ * (d⁻¹ * (h⁻¹ * TauCeti.diagGL ![β₁, β₂] *
            Matrix.GeneralLinearGroup.map τ h) * Matrix.GeneralLinearGroup.map τ d) *
            Matrix.GeneralLinearGroup.map τ k := by group
      _ = _ := by rw [hh_eq]
  rw [hconj_eq, wildTwistedTestFn_twisted_conj τ hτ hr hx_L hω' hω'_τ _ k hk]
  set t₁' : (New.LocField w)ˣ := Units.map τ.toMonoidHom t₁
  set t₂' : (New.LocField w)ˣ := Units.map τ.toMonoidHom t₂
  have hd_inv : d⁻¹ = TauCeti.diagGL ![t₁⁻¹, t₂⁻¹] := by
    refine inv_eq_of_mul_eq_one_right ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have hd_map : Matrix.GeneralLinearGroup.map τ d = TauCeti.diagGL ![t₁', t₂'] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, t₁', t₂', TauCeti.diagGL_apply]
  have hdiag : d⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ d =
      TauCeti.diagGL ![t₁⁻¹ * β₁ * t₁', t₂⁻¹ * β₂ * t₂'] := by
    rw [hd_inv, hd_map]
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_apply]
  set z : (New.LocField w)ˣ := t₂⁻¹ * β₂ * t₂'
  set u : (New.LocField w)ˣ := z⁻¹ * (t₁⁻¹ * β₁ * t₁') * x_L⁻¹ ^ M
  have hu_val : Valued.v u.val = 1 := by
    have hv1 : Valued.v (t₁⁻¹ * t₁').val = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀,
        show t₁'.val = τ t₁.val from rfl, hτ,
        inv_mul_cancel₀ (Valued.v.ne_zero_iff.mpr t₁.ne_zero)]
    have hv2 : Valued.v (t₂'⁻¹ * t₂).val = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀,
        show t₂'.val = τ t₂.val from rfl, hτ,
        inv_mul_cancel₀ (Valued.v.ne_zero_iff.mpr t₂.ne_zero)]
    have hu_eq : u = (t₂'⁻¹ * t₂) * (t₁⁻¹ * t₁') * (β₁ * β₂⁻¹ * x_L⁻¹ ^ M) := by
      dsimp only [u, z]
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      apply Units.ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      ring
    rw [hu_eq, Units.val_mul, Units.val_mul, Valuation.map_mul, Valuation.map_mul, hv2, hv1,
      hβ, one_mul, one_mul]
  have hz_mem : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
      (d⁻¹ * TauCeti.diagGL ![β₁, β₂] * Matrix.GeneralLinearGroup.map τ d) ∈
      (locK1 w r : Set (GL (Fin 2) (New.LocField w))) * {TauCeti.diagGL ![x_L ^ M, 1]} *
        (locK1 w r : Set (GL (Fin 2) (New.LocField w))) := by
    refine ⟨TauCeti.diagGL ![u, 1] * TauCeti.diagGL ![x_L ^ M, 1],
      ⟨TauCeti.diagGL ![u, 1], diagGL_mem_locK1 r hu_val, TauCeti.diagGL ![x_L ^ M, 1], rfl, rfl⟩,
      1, (locK1 w r).one_mem, ?_⟩
    have hmul_z : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
        TauCeti.diagGL ![t₁⁻¹ * β₁ * t₁', z] =
        TauCeti.diagGL ![z⁻¹ * (t₁⁻¹ * β₁ * t₁'), 1] := by
      refine inv_mul_eq_of_eq_mul ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.coe_scalar, TauCeti.diagGL_apply]
    have hux : u * x_L ^ M = z⁻¹ * (t₁⁻¹ * β₁ * t₁') := by
      dsimp only [u]
      rw [inv_pow, mul_assoc, inv_mul_cancel, mul_one]
    dsimp only
    rw [mul_one, hdiag, hmul_z, ← hux]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_apply]
  rw [wildTwistedTestFn_eq hr hx_L hω' hz_mem]
  have hωz : ω' z = ω' β₂ := by
    dsimp only [z]
    rw [map_mul, map_mul, map_inv, hω'_τ t₂ t₂' rfl, mul_comm ((ω' t₂)⁻¹) (ω' β₂),
      mul_assoc, inv_mul_cancel, mul_one]
  rw [hωz]

/-- **Stabilizer**: for `g = h * diag(t₁, t₂) * k` as above (and `v(β₁) < v(β₂)`),
`T ⊓ g (Z_w ⊔ K) g⁻¹ = T ⊓ (Z_w ⊔ K)` because `T` is diagonal. -/
theorem wild_twisted_stabilizer_of_diag_rep {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z)
    (K : Subgroup (GL (Fin 2) (New.LocField w))) {β₁ β₂ : (New.LocField w)ˣ}
    (hβ : Valued.v β₁.val < Valued.v β₂.val)
    {g h k : GL (Fin 2) (New.LocField w)} {t₁ t₂ : (New.LocField w)ˣ}
    (hh : h ∈ locTwistedCentralizer τ (TauCeti.diagGL ![β₁, β₂]))
    (hk : k ∈ locCenter w ⊔ K) (hg : g = h * TauCeti.diagGL ![t₁, t₂] * k) :
    locTwistedCentralizer τ (TauCeti.diagGL ![β₁, β₂]) ⊓
        (ConjAct.toConjAct g • (locCenter w ⊔ K)) =
      locTwistedCentralizer τ (TauCeti.diagGL ![β₁, β₂]) ⊓ (locCenter w ⊔ K) := by
  obtain ⟨hh01, hh10, -, -⟩ := (mem_locTwistedCentralizer_diagGL_iff τ hτ hβ).mp hh
  set d := TauCeti.diagGL ![t₁, t₂]
  ext x
  simp only [Subgroup.mem_inf]
  refine and_congr_right fun hx ↦ ?_
  obtain ⟨hx01, hx10, -, -⟩ := (mem_locTwistedCentralizer_diagGL_iff τ hτ hβ).mp hx
  have hcomm : x * (h * d) = (h * d) * x := by
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [hx01, hx10, hh01, hh10, d, TauCeti.diagGL_apply] <;> ring
  have hconj_hd : (h * d)⁻¹ * x * (h * d) = x := by
    rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
  have hmem_smul : x ∈ ConjAct.toConjAct g • (locCenter w ⊔ K) ↔ g⁻¹ * x * g ∈ locCenter w ⊔ K := by
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv,
      ConjAct.ofConjAct_toConjAct, inv_inv]
  have hconj_g : g⁻¹ * x * g = k⁻¹ * x * k := by
    rw [hg, mul_inv_rev]
    calc (k⁻¹ * (h * d)⁻¹) * x * (h * d * k)
        = k⁻¹ * ((h * d)⁻¹ * x * (h * d)) * k := by group
      _ = k⁻¹ * x * k := by rw [hconj_hd]
  rw [hmem_smul, hconj_g]
  constructor
  · intro hkx
    have h_eq : k * (k⁻¹ * x * k) * k⁻¹ = x := by group
    rw [← h_eq]
    exact (locCenter w ⊔ K).mul_mem ((locCenter w ⊔ K).mul_mem hk hkx)
      ((locCenter w ⊔ K).inv_mem hk)
  · intro hxZK
    exact (locCenter w ⊔ K).mul_mem ((locCenter w ⊔ K).mul_mem ((locCenter w ⊔ K).inv_mem hk) hxZK)
      hk

end WildTwistedTerms

end Lib.HilbertGalois.BaseChange
