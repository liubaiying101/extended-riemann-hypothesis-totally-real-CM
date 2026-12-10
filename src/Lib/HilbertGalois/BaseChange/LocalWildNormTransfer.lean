module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalWildGalois
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Transfer of the split normal form across the local norm correspondence

* `exists_conj_diagGL_fin_two`: a `2 × 2` matrix with distinct eigenvalues in the base field is
  conjugate to the diagonal matrix (public version of a private lemma of `LocalWildHensel`);
* `locTwistedNorm_twisted_conj`, `locTwistedNorm_diagGL`: twisted norm of a `σ`-conjugate and of a
  diagonal matrix;
* `isLocalNormAt_split_of_twisted_diag`, `isLocalNormAt_twisted_diag_of_split`: under
  `IsLocalNormAt δ γ`, `δ` is `σ`-conjugate to `diag(β₁, β₂)` with `v(β₁/β₂) = v(x_L)^M` iff `γ` is
  conjugate to `diag(a, b)` with `v(a/b) = v(x)^M`, and then `a = N β₁`, `b = N β₂`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildNormTransfer

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : New.FinPlace F} {w_v : New.FinPlace L}

private lemma map_ringHom_one {w : New.FinPlace L} (g : GL (Fin 2) (New.LocField w)) :
    Matrix.GeneralLinearGroup.map (1 : New.LocField w →+* New.LocField w) g = g := by
  ext i j; rfl

private lemma locTwistedNorm_conj {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w) (n : ℕ)
    (h δ : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm σ_loc n (h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h) =
      h⁻¹ * locTwistedNorm σ_loc n δ * Matrix.GeneralLinearGroup.map (σ_loc ^ n) h := by
  induction n with
  | zero => simp [locTwistedNorm, map_ringHom_one]
  | succ n ih =>
    simp only [locTwistedNorm, ih, map_mul, map_inv]
    have hpow : Matrix.GeneralLinearGroup.map σ_loc
        (Matrix.GeneralLinearGroup.map (σ_loc ^ n) h) =
        Matrix.GeneralLinearGroup.map (σ_loc ^ (n + 1)) h := by
      ext i j; simp [pow_succ']
    rw [hpow]
    group

private lemma locTwistedNorm_diag {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w) (n : ℕ) (α₁ α₂ : (New.LocField w)ˣ) :
    (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 0 0 =
      ∏ i ∈ Finset.range n, (σ_loc ^ i) α₁.val ∧
    (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 1 1 =
      ∏ i ∈ Finset.range n, (σ_loc ^ i) α₂.val ∧
    (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 0 1 = 0 ∧
    (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 1 0 = 0 := by
  induction n with
  | zero => simp [locTwistedNorm]
  | succ n ih =>
    rcases ih with ⟨h00, h11, h01, h10⟩
    rw [locTwistedNorm, Units.val_mul]
    set M := (Matrix.GeneralLinearGroup.map σ_loc
      (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂]))).val
    have hM00 : M 0 0 = ∏ i ∈ Finset.range n, (σ_loc ^ (i + 1)) α₁.val := by
      change σ_loc ((locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 0 0) = _
      rw [h00, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        change (σ_loc * σ_loc ^ i) α₁.val = _; rw [← pow_succ']
    have hM11 : M 1 1 = ∏ i ∈ Finset.range n, (σ_loc ^ (i + 1)) α₂.val := by
      change σ_loc ((locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 1 1) = _
      rw [h11, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        change (σ_loc * σ_loc ^ i) α₂.val = _; rw [← pow_succ']
    have hM01 : M 0 1 = 0 := by
      change σ_loc ((locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 0 1) = 0
      rw [h01, map_zero]
    have hM10 : M 1 0 = 0 := by
      change σ_loc ((locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 1 0) = 0
      rw [h10, map_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [hM00, hM10, Finset.prod_range_succ', mul_comm]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [hM11, hM01, Finset.prod_range_succ', mul_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM01, hM11]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM00, hM10]

private lemma ne_of_valued_ratio_pow_eq_one {u : New.FinPlace F} {x a b : (New.LocField u)ˣ}
    {M : ℕ} (hM : 0 < M) (hx : Valued.v x.val = WithZero.exp (-1))
    (h : Valued.v (a * b⁻¹ * x⁻¹ ^ M).val = 1) : a ≠ b := by
  intro hab
  subst hab
  have hx_lt : Valued.v x.val < 1 := by
    rw [hx, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hx_pos : 0 < Valued.v x.val := by rw [hx]; exact WithZero.zero_lt_coe _
  have hinv_gt : 1 < (Valued.v x.val)⁻¹ := one_lt_inv₀ hx_pos |>.mpr hx_lt
  have hpow_gt : 1 < (Valued.v x.val)⁻¹ ^ M := one_lt_pow₀ hinv_gt hM.ne'
  rw [mul_inv_cancel, one_mul, Units.val_pow_eq_pow_val, map_pow, Units.val_inv_eq_inv_val,
    map_inv₀] at h
  exact hpow_gt.ne' h

private lemma trace_conj_gl {K : Type*} [Field K] (h g : GL (Fin 2) K) :
    (h⁻¹ * g * h).val.trace = g.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

private lemma det_conj_gl {K : Type*} [Field K] (h g : GL (Fin 2) K) :
    (h⁻¹ * g * h).val.det = g.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

/-- A `2 × 2` matrix whose characteristic polynomial has distinct roots `μ₁ ≠ μ₂` in the base
field is conjugate to `diag(μ₁, μ₂)`. -/
theorem exists_conj_diagGL_fin_two {K : Type*} [Field K] (g : GL (Fin 2) K) (μ₁ μ₂ : Kˣ)
    (hne : μ₁ ≠ μ₂) (htr : (μ₁ : K) + μ₂ = g.val.trace) (hdet : (μ₁ : K) * μ₂ = g.val.det) :
    ∃ h : GL (Fin 2) K, h⁻¹ * g * h = TauCeti.diagGL ![μ₁, μ₂] := by
  have htr' : (μ₁ : K) + μ₂ = g.val 0 0 + g.val 1 1 := by
    simpa [Matrix.trace_fin_two] using htr
  have hdet' : (μ₁ : K) * μ₂ = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := by
    simpa [Matrix.det_fin_two] using hdet
  have hne' : (μ₁ : K) ≠ (μ₂ : K) := fun h ↦ hne (Units.ext h)
  have of_mul_eq (H₀ : Matrix (Fin 2) (Fin 2) K) (hH₀ : H₀.det ≠ 0)
      (hmul : g.val * H₀ = H₀ * (TauCeti.diagGL ![μ₁, μ₂]).val) :
      ∃ h : GL (Fin 2) K, h⁻¹ * g * h = TauCeti.diagGL ![μ₁, μ₂] := by
    let h : GL (Fin 2) K := Matrix.nonsingInvUnit H₀ (isUnit_iff_ne_zero.mpr hH₀)
    refine ⟨h, ?_⟩
    have heq : g * h = h * TauCeti.diagGL ![μ₁, μ₂] := Units.ext hmul
    rw [mul_assoc, heq, ← mul_assoc, inv_mul_cancel, one_mul]
  by_cases h01 : g.val 0 1 ≠ 0
  · refine of_mul_eq !![g.val 0 1, g.val 0 1; (μ₁ : K) - g.val 0 0, (μ₂ : K) - g.val 0 0] ?_ ?_
    · have hdetH : (!![g.val 0 1, g.val 0 1; (μ₁ : K) - g.val 0 0, (μ₂ : K) - g.val 0 0]).det =
          g.val 0 1 * ((μ₂ : K) - μ₁) := by simp [Matrix.det_fin_two]; ring
      rw [hdetH]
      exact mul_ne_zero h01 (sub_ne_zero.mpr hne'.symm)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · ring
      · linear_combination -((μ₁ : K) * htr') + hdet'
      · linear_combination -((μ₂ : K) * htr') + hdet'
  · push Not at h01
    by_cases h10 : g.val 1 0 ≠ 0
    · refine of_mul_eq !![(μ₁ : K) - g.val 1 1, (μ₂ : K) - g.val 1 1; g.val 1 0, g.val 1 0] ?_ ?_
      · have hdetH : (!![(μ₁ : K) - g.val 1 1, (μ₂ : K) - g.val 1 1; g.val 1 0, g.val 1 0]).det =
            ((μ₁ : K) - μ₂) * g.val 1 0 := by simp [Matrix.det_fin_two]; ring
        rw [hdetH]
        exact mul_ne_zero (sub_ne_zero.mpr hne') h10
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -((μ₁ : K) * htr') + hdet'
        · linear_combination -((μ₂ : K) * htr') + hdet'
        · ring
        · ring
    · push Not at h10
      have hroot : ((μ₁ : K) - g.val 0 0) * ((μ₁ : K) - g.val 1 1) = 0 := by
        linear_combination (μ₁ : K) * htr' - hdet' + h01 * g.val 1 0
      rcases mul_eq_zero.mp hroot with h0 | h1
      · have hμ₁ : (μ₁ : K) = g.val 0 0 := sub_eq_zero.mp h0
        have hμ₂ : (μ₂ : K) = g.val 1 1 := by linear_combination htr' - hμ₁
        refine ⟨1, ?_⟩
        rw [inv_one, one_mul, mul_one]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [h01, h10, hμ₁, hμ₂]
      · have hμ₁ : (μ₁ : K) = g.val 1 1 := sub_eq_zero.mp h1
        have hμ₂ : (μ₂ : K) = g.val 0 0 := by linear_combination htr' - hμ₁
        refine of_mul_eq !![0, (1 : K); 1, 0] (by simp [Matrix.det_fin_two]) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hμ₁, hμ₂]

/-- The `p`-fold twisted norm of a `σ_loc`-conjugate is the conjugate (as `σ_loc ^ p = 1`). -/
theorem locTwistedNorm_twisted_conj {p : ℕ} (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) (δ y : GL (Fin 2) (New.LocField w_v)) :
    locTwistedNorm (New.locMap σ.toRingHom hw_fix) p
        (y⁻¹ * δ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) y) =
      y⁻¹ * locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ * y := by
  rw [locTwistedNorm_conj, locMap_sigma_pow_eq_one σ hσ_ord hw_fix, map_ringHom_one]

/-- The `p`-fold twisted norm of `diag(β₁, β₂)` is the image of `diag(N β₁, N β₂)`. -/
theorem locTwistedNorm_diagGL (hw : w_v.below F = v) {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) (β₁ β₂ : (New.LocField w_v)ˣ) :
    locTwistedNorm (New.locMap σ.toRingHom hw_fix) p (TauCeti.diagGL ![β₁, β₂]) =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
        (TauCeti.diagGL ![localNormAt hw β₁, localNormAt hw β₂]) := by
  rcases locTwistedNorm_diag (New.locMap σ.toRingHom hw_fix) p β₁ β₂ with ⟨h00, h11, h01, h10⟩
  have h1 := locMap_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix β₁
  have h2 := locMap_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix β₂
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · change (locTwistedNorm _ _ _).val 0 0 = _
    rw [h00, ← h1]; simp
  · change (locTwistedNorm _ _ _).val 0 1 = _
    rw [h01]; simp
  · change (locTwistedNorm _ _ _).val 1 0 = _
    rw [h10]; simp
  · change (locTwistedNorm _ _ _).val 1 1 = _
    rw [h11, ← h2]; simp

/-- **Twisted diagonal form ⟹ split form**: if `N(δ) ∼ γ` and `δ` is `σ`-conjugate to
`diag(β₁, β₂)` with `v(β₁ β₂⁻¹ x_L^{-M}) = 1`, `M > 0`, then `γ` is conjugate over `F_v` to
`diag(N β₁, N β₂)`, whose eigenvalue ratio times `x^{-M}` is a unit norm. -/
theorem isLocalNormAt_split_of_twisted_diag (hw : w_v.below F = v) (hw_q : w_v.q = v.q)
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L)
    (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {x_L : (New.LocField w_v)ˣ} (hx_L : localNormAt hw x_L = x) {M : ℕ} (hM : 0 < M)
    {γ : GL (Fin 2) (New.LocField v)} {δ y : GL (Fin 2) (New.LocField w_v)}
    {β₁ β₂ : (New.LocField w_v)ˣ}
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hy : y⁻¹ * δ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) y =
      TauCeti.diagGL ![β₁, β₂])
    (hβ : Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1) :
    ∃ y' : GL (Fin 2) (New.LocField v),
      y'⁻¹ * γ * y' = TauCeti.diagGL ![localNormAt hw β₁, localNormAt hw β₂] ∧
      Valued.v (localNormAt hw β₁ * (localNormAt hw β₂)⁻¹ * x⁻¹ ^ M).val = 1 ∧
      localNormAt hw β₁ * (localNormAt hw β₂)⁻¹ * x⁻¹ ^ M ∈ (localNormAt hw).range := by
  let ι : New.LocField v →+* New.LocField w_v := New.locMap (algebraMap F L) hw
  let a := localNormAt hw β₁
  let b := localNormAt hw β₂
  have hval : Valued.v (a * b⁻¹ * x⁻¹ ^ M).val = 1 := by
    have heq : a * b⁻¹ * x⁻¹ ^ M = localNormAt hw (β₁ * β₂⁻¹ * x_L⁻¹ ^ M) := by
      simp [a, b, hx_L]
    rw [heq, valued_localNormAt_eq hw hw_q, hβ]
  have hrange : a * b⁻¹ * x⁻¹ ^ M ∈ (localNormAt hw).range :=
    ⟨β₁ * β₂⁻¹ * x_L⁻¹ ^ M, by simp [a, b, hx_L]⟩
  have hne : a ≠ b := ne_of_valued_ratio_pow_eq_one hM hx hval
  obtain ⟨h, hh⟩ := hnorm
  have hconj : y⁻¹ * locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ * y =
      Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![a, b]) := by
    rw [← locTwistedNorm_twisted_conj σ hσ_ord hw_fix δ y, hy,
      locTwistedNorm_diagGL hw hp hdeg σ hσ_ord hw_fix β₁ β₂]
  have htr_w : (Matrix.GeneralLinearGroup.map ι γ).val.trace =
      (Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![a, b])).val.trace := by
    rw [← hh, trace_conj_gl, ← hconj, trace_conj_gl]
  have hdet_w : (Matrix.GeneralLinearGroup.map ι γ).val.det =
      (Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![a, b])).val.det := by
    rw [← hh, det_conj_gl, ← hconj, det_conj_gl]
  have htr : (a : New.LocField v) + b = γ.val.trace := by
    apply ι.injective
    simpa [Matrix.trace_fin_two] using htr_w.symm
  have hdet : (a : New.LocField v) * b = γ.val.det := by
    apply ι.injective
    simpa [Matrix.det_fin_two] using hdet_w.symm
  obtain ⟨y', hy'⟩ := exists_conj_diagGL_fin_two γ a b hne htr hdet
  exact ⟨y', hy', hval, hrange⟩

/-- **Split form ⟹ twisted diagonal form**: if `N(δ) ∼ γ` and `γ` is conjugate to `diag(a, b)`
with `v(a b⁻¹ x^{-M}) = 1`, `M > 0`, then `δ` is `σ`-conjugate to `diag(β₁, β₂)` with
`N β₁ = a`, `N β₂ = b` and `v(β₁ β₂⁻¹ x_L^{-M}) = 1`. -/
theorem isLocalNormAt_twisted_diag_of_split (hw : w_v.below F = v) (hw_q : w_v.q = v.q)
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L)
    (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {x_L : (New.LocField w_v)ˣ} (hx_L : localNormAt hw x_L = x) {M : ℕ} (hM : 0 < M)
    {γ y : GL (Fin 2) (New.LocField v)} {δ : GL (Fin 2) (New.LocField w_v)}
    {a b : (New.LocField v)ˣ}
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hy : y⁻¹ * γ * y = TauCeti.diagGL ![a, b])
    (hab : Valued.v (a * b⁻¹ * x⁻¹ ^ M).val = 1) :
    ∃ (y' : GL (Fin 2) (New.LocField w_v)) (β₁ β₂ : (New.LocField w_v)ˣ),
      localNormAt hw β₁ = a ∧ localNormAt hw β₂ = b ∧
      y'⁻¹ * δ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) y' =
        TauCeti.diagGL ![β₁, β₂] ∧
      Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1 := by
  have hne : a ≠ b := ne_of_valued_ratio_pow_eq_one hM hx hab
  obtain ⟨h, hh⟩ := hnorm
  let ι : New.LocField v →+* New.LocField w_v := New.locMap (algebraMap F L) hw
  have hnorm_diag : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ
      (TauCeti.diagGL ![a, b]) := by
    refine ⟨h * Matrix.GeneralLinearGroup.map ι y, ?_⟩
    calc (h * Matrix.GeneralLinearGroup.map ι y)⁻¹ *
          locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ *
          (h * Matrix.GeneralLinearGroup.map ι y)
        = (Matrix.GeneralLinearGroup.map ι y)⁻¹ *
            (h⁻¹ * locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ * h) *
            Matrix.GeneralLinearGroup.map ι y := by group
      _ = (Matrix.GeneralLinearGroup.map ι y)⁻¹ *
            Matrix.GeneralLinearGroup.map ι γ *
            Matrix.GeneralLinearGroup.map ι y := by rw [hh]
      _ = Matrix.GeneralLinearGroup.map ι (y⁻¹ * γ * y) := by simp [map_mul, map_inv]
      _ = Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![a, b]) := by rw [hy]
  obtain ⟨y', β₁, β₂, hβ₁, hβ₂, hy'⟩ :=
    exists_diag_twisted_conj_of_split_norm hw hw_q hp hdeg σ hσ_ord hw_fix hne hnorm_diag
  have hval : Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1 := by
    rw [← valued_localNormAt_eq hw hw_q, map_mul, map_mul, map_inv, map_pow, map_inv,
      hβ₁, hβ₂, hx_L, hab]
  exact ⟨y', β₁, β₂, hβ₁, hβ₂, hy', hval⟩

end WildNormTransfer

end Lib.HilbertGalois.BaseChange
