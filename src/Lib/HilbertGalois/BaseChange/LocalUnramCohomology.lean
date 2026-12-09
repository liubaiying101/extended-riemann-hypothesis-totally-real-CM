module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramNorm
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Twisted-norm algebra, Iwasawa decomposition, and nonabelian `H¹(⟨σ⟩, GL₂(𝓞_w)) = 1`

Provides:
* `unram_locTwistedNorm_conj`, `unram_locTwistedNorm_succ_right`, `unram_locTwistedNorm_det`,
  `unram_locTwistedNorm_mem_maxCompact`;
* `gl2_iwasawa_right`: right Iwasawa decomposition `GL₂(F_v) = T(F_v) · U(F_v) · GL₂(𝓞_v)`;
* `unram_gl2_hilbert90_int`: `H¹(⟨σ⟩, GL₂(𝓞_w)) = 1`;
* `unram_sigma_fixed_coset_descent`: every `σ_loc`-fixed `Z_w ⊔ K_w`-coset descends to `GL₂(F_u)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramCohomology

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma gl_map_pow_succ {R : Type*} [CommRing R] (τ : R →+* R) (n : ℕ) (g : GL (Fin 2) R) :
    Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.map (τ ^ n) g) =
      Matrix.GeneralLinearGroup.map (τ ^ (n + 1)) g :=
  Units.ext (Matrix.ext fun i j ↦ by simp [pow_succ', RingHom.coe_mul])

/-- Twisted conjugation transforms `locTwistedNorm τ n` by ordinary conjugation on the left and
`τ^n` on the right. -/
theorem unram_locTwistedNorm_conj {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (n : ℕ)
    (h δ : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm τ n (h⁻¹ * δ * Matrix.GeneralLinearGroup.map τ h) =
      h⁻¹ * locTwistedNorm τ n δ * Matrix.GeneralLinearGroup.map (τ ^ n) h := by
  induction n with | zero => simp [locTwistedNorm, RingHom.one_def] | succ n ih => simp only [locTwistedNorm, ih, map_mul, map_inv, gl_map_pow_succ]; group

/-- Right recurrence `N_{n+1}(δ) = N_n(δ) * τ^n(δ)` for `locTwistedNorm`. -/
theorem unram_locTwistedNorm_succ_right {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (n : ℕ)
    (δ : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm τ (n + 1) δ = locTwistedNorm τ n δ * Matrix.GeneralLinearGroup.map (τ ^ n) δ := by
  induction n with
  | zero => simp [locTwistedNorm, RingHom.one_def]
  | succ n ih =>
    calc locTwistedNorm τ (n + 2) δ = (δ * Matrix.GeneralLinearGroup.map τ (locTwistedNorm τ n δ)) *
          Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.map (τ ^ n) δ) := by
          change δ * Matrix.GeneralLinearGroup.map τ (locTwistedNorm τ (n + 1) δ) = _; rw [ih, map_mul, mul_assoc]
      _ = locTwistedNorm τ (n + 1) δ * Matrix.GeneralLinearGroup.map (τ ^ (n + 1)) δ := by rw [gl_map_pow_succ]; rfl

/-- Determinant of the `p`-fold twisted norm equals the image of `localNormAt hw (det δ)`. -/
theorem unram_locTwistedNorm_det {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (δ : GL (Fin 2) (New.LocField w)) :
    New.locMap (algebraMap F L) hw (localNormAt hw (Matrix.GeneralLinearGroup.det δ)).val =
      (locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ).val.det := by
  have hdet (n : ℕ) : (locTwistedNorm (New.locMap σ.toRingHom hw_fix) n δ).val.det =
      ∏ i ∈ Finset.range n, ((New.locMap σ.toRingHom hw_fix) ^ i) δ.val.det := by
    induction n with
    | zero => simp [locTwistedNorm]
    | succ n ih =>
      rw [unram_locTwistedNorm_succ_right, Units.val_mul, Matrix.det_mul, ih, Finset.prod_range_succ]
      exact congrArg (_ * ·) (RingHom.map_det _ δ.val).symm
  rw [unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix (Matrix.GeneralLinearGroup.det δ), hdet]
  simp [RingHom.coe_pow]

private lemma map_mem_locMaxCompact {w : New.FinPlace L} (τ : New.LocField w →+* New.LocField w)
    (hτ_val : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {k : GL (Fin 2) (New.LocField w)}
    (hk : k ∈ locMaxCompact w) : Matrix.GeneralLinearGroup.map τ k ∈ locMaxCompact w := by
  rw [locMaxCompact_mem_iff] at hk ⊢
  exact ⟨fun i j ↦ by simp [hτ_val, hk.1 i j],
    by rw [Matrix.GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hτ_val, hk.2]⟩

/-- The `n`-fold twisted norm of an element of `GL₂(𝓞_w)` lies in `GL₂(𝓞_w)`. -/
theorem unram_locTwistedNorm_mem_maxCompact {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w)
    (hτ_val : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) (n : ℕ)
    {k : GL (Fin 2) (New.LocField w)} (hk : k ∈ locMaxCompact w) :
    locTwistedNorm τ n k ∈ locMaxCompact w := by
  induction n with | zero => simp [locTwistedNorm] | succ n ih => exact mul_mem hk (map_mem_locMaxCompact τ hτ_val ih)

private lemma val_ne_zero {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {z : K} (hz : z ≠ 0) : Valued.v z ≠ 0 := fun h ↦ by
  have h1 : Valued.v (z * z⁻¹) = 1 := by simp [hz]
  rw [Valuation.map_mul, h, zero_mul] at h1; exact one_ne_zero h1.symm

private lemma val_div_le_one {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {a b : K} (hle : Valued.v a ≤ Valued.v b) : Valued.v (a / b) ≤ 1 := by
  by_cases hb : b = 0; · simp [hb]
  · rw [div_eq_mul_inv, Valuation.map_mul, map_inv₀]
    exact (mul_le_mul_of_nonneg_right hle zero_le).trans_eq (mul_inv_cancel₀ (val_ne_zero hb))

private def gl2 {R : Type*} [CommRing R] (a b c d e f g h : R)
    (h1 : !![a, b; c, d] * !![e, f; g, h] = 1 := by exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (h2 : !![e, f; g, h] * !![a, b; c, d] = 1 := by exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) :
    GL (Fin 2) R := ⟨!![a, b; c, d], !![e, f; g, h], h1, h2⟩

private lemma gl2_val {R : Type*} [CommRing R] (a b c d e f g h : R) (h1 h2) :
    (gl2 a b c d e f g h h1 h2).val = !![a, b; c, d] := rfl

private lemma gl2_mem_locMaxCompact {v : New.FinPlace F} {a b c d e f g h : New.LocField v}
    (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) (hc : Valued.v c ≤ 1) (hd : Valued.v d ≤ 1)
    (hdet : Valued.v (a * d - b * c) = 1) (h1 h2) : gl2 a b c d e f g h h1 h2 ∈ locMaxCompact v :=
  (locMaxCompact_mem_iff _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [gl2_val, *],
    by simpa [gl2_val, Matrix.det_fin_two] using hdet⟩

/-- Right Iwasawa decomposition: every `g ∈ GL₂(F_v)` factors as `diag(t₁, t₂) · [[1, b], [0, 1]]
· k` with `k ∈ GL₂(𝓞_v)`. -/
theorem gl2_iwasawa_right {v : New.FinPlace F} (g : GL (Fin 2) (New.LocField v)) :
    ∃ (t₁ t₂ : (New.LocField v)ˣ) (b : New.LocField v) (u_mat k : GL (Fin 2) (New.LocField v)),
      u_mat.val = !![1, b; 0, 1] ∧ k ∈ locMaxCompact v ∧ g = TauCeti.diagGL ![t₁, t₂] * u_mat * k := by
  have hdet_ne : g.val.det ≠ 0 := g.det.ne_zero
  have hdet_expr : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two]
  rcases le_or_gt (Valued.v (g.val 1 0)) (Valued.v (g.val 1 1)) with hle | hlt
  · have h11_ne : g.val 1 1 ≠ 0 := fun h ↦ hdet_ne (by
      have h10 : g.val 1 0 = 0 := by_contra fun hn ↦ val_ne_zero hn (le_antisymm (by simpa [h] using hle) zero_le)
      simp [Matrix.det_fin_two, h, h10])
    set t₂ := Units.mk0 (g.val 1 1) h11_ne; set t₁ := Units.mk0 (g.val.det / g.val 1 1) (div_ne_zero hdet_ne h11_ne)
    set b := t₁.val⁻¹ * g.val 0 1; set x := g.val 1 0 / g.val 1 1
    refine ⟨t₁, t₂, b, gl2 1 b 0 1 1 (-b) 0 1, gl2 1 0 x 1 1 0 (-x) 1, rfl,
      gl2_mem_locMaxCompact (by simp) (by simp) (val_div_le_one hle) (by simp) (by simp) _ _,
      Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    fin_cases i <;> fin_cases j <;> simp [Units.val_mul, TauCeti.diagGL_coe, gl2_val,
      Matrix.mul_apply, Fin.sum_univ_two, t₁, t₂, b, x, Matrix.det_fin_two] <;>
      first | done | (field_simp [h11_ne, hdet_expr]; done) | (field_simp [h11_ne, hdet_expr]; ring)
  · have h10_ne : g.val 1 0 ≠ 0 := fun h ↦ by rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
    set t₂ := Units.mk0 (g.val 1 0) h10_ne; set t₁ := Units.mk0 (g.val.det / g.val 1 0) (div_ne_zero hdet_ne h10_ne)
    set b := t₁.val⁻¹ * g.val 0 0; set y := g.val 1 1 / g.val 1 0
    refine ⟨t₁, t₂, b, gl2 1 b 0 1 1 (-b) 0 1, gl2 0 (-1) 1 y y 1 (-1) 0, rfl,
      gl2_mem_locMaxCompact (by simp) (by simp) (by simp) (val_div_le_one hlt.le) (by simp) _ _,
      Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    fin_cases i <;> fin_cases j <;> simp [Units.val_mul, TauCeti.diagGL_coe, gl2_val,
      Matrix.mul_apply, Fin.sum_univ_two, t₁, t₂, b, y, Matrix.det_fin_two] <;>
      first | done | (field_simp [h10_ne, hdet_expr]; done) | (field_simp [h10_ne, hdet_expr]; ring)

private lemma val_pow_eq_one_iff {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {z : K} {n : ℕ} (hn : n ≠ 0) : Valued.v z ^ n = 1 ↔ Valued.v z = 1 :=
  ⟨fun h ↦ by rcases lt_trichotomy (Valued.v z) 1 with hlt | heq | hgt <;>
    [exact absurd h (pow_lt_one₀ zero_le hlt hn).ne; exact heq; exact absurd h (one_lt_pow₀ hgt hn).ne'], fun h ↦ by simp [h]⟩

private lemma sum_range_succ_eq {M : Type*} [AddCommGroup M] (f : ℕ → M) (p : ℕ) (h0p : f p = f 0) :
    ∑ i ∈ Finset.range p, f (i + 1) = ∑ i ∈ Finset.range p, f i :=
  add_right_cancel <| by rw [← Finset.sum_range_succ', Finset.sum_range_succ, h0p]

private lemma locTwistedNorm_upper_tri {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (n : ℕ) {g : GL (Fin 2) (New.LocField w)} (hg : g.val 1 0 = 0) :
    (locTwistedNorm τ n g).val 1 0 = 0 ∧ (locTwistedNorm τ n g).val 0 0 = ∏ i ∈ Finset.range n, (τ ^ i) (g.val 0 0) ∧
      (locTwistedNorm τ n g).val 1 1 = ∏ i ∈ Finset.range n, (τ ^ i) (g.val 1 1) := by
  induction n with
  | zero => simp [locTwistedNorm]
  | succ n ih =>
    rw [unram_locTwistedNorm_succ_right, Units.val_mul]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hg, ih.1, ih.2.1, ih.2.2, Finset.prod_range_succ]

private lemma locTwistedNorm_unipotent {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (n : ℕ) (b : New.LocField w) :
    (locTwistedNorm τ n (gl2 1 b 0 1 1 (-b) 0 1)).val = !![1, ∑ i ∈ Finset.range n, (τ ^ i) b; 0, 1] := by
  induction n with
  | zero => exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [locTwistedNorm]
  | succ n ih =>
    rw [unram_locTwistedNorm_succ_right, Units.val_mul, ih]
    exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [gl2_val, Matrix.mul_apply, Fin.sum_univ_two, Finset.sum_range_succ, add_comm]

/-- Nonabelian `H¹(⟨σ⟩, GL₂(𝓞_w)) = 1`: every `a ∈ GL₂(𝓞_w)` of twisted norm `1` has the form
`k · σ_loc(k)⁻¹` with `k ∈ GL₂(𝓞_w)`. -/
theorem unram_gl2_hilbert90_int {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {a : GL (Fin 2) (New.LocField w)}
    (ha : a ∈ locMaxCompact w) (hN : locTwistedNorm (New.locMap σ.toRingHom hw_fix) p a = 1) :
    ∃ k : GL (Fin 2) (New.LocField w), k ∈ locMaxCompact w ∧
      a * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) k = k := by
  set τ : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
  have hτ_pow : τ ^ p = 1 := unram_locMap_sigma_pow σ hσ_ord hw_fix
  have hτ_val : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z := unram_v_sigma σ hw_fix
  have hτ_pow_val (i : ℕ) (z : New.LocField w) : Valued.v ((τ ^ i) z) = Valued.v z := by
    induction i with | zero => rfl | succ i ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, hτ_val, ih]
  let P (v : Fin 2 → New.LocField w) (r : Fin 2) : New.LocField w :=
    ∑ i ∈ Finset.range p, ∑ j : Fin 2, (locTwistedNorm τ i a).val r j * (τ ^ i) (v j)
  have hP_fixed (v : Fin 2 → New.LocField w) (r : Fin 2) : ∑ j : Fin 2, a.val r j * τ (P v j) = P v r := by
    calc ∑ j : Fin 2, a.val r j * τ (P v j)
        = ∑ i ∈ Finset.range p, ∑ j : Fin 2, a.val r j * τ (∑ c : Fin 2, (locTwistedNorm τ i a).val j c * (τ ^ i) (v c)) := by
          simp only [P, map_sum, Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i ∈ Finset.range p, ∑ c : Fin 2, (locTwistedNorm τ (i + 1) a).val r c * (τ ^ (i + 1)) (v c) := Finset.sum_congr rfl fun i _ ↦ by
          simp only [Fin.sum_univ_two, map_add, map_mul, locTwistedNorm, Units.val_mul,
            Matrix.mul_apply, Matrix.GeneralLinearGroup.map_apply, pow_succ', RingHom.coe_mul, Function.comp_apply]; ring
      _ = P v r := sum_range_succ_eq (fun i ↦ ∑ c : Fin 2, (locTwistedNorm τ i a).val r c * (τ ^ i) (v c)) p (by simp [hN, hτ_pow, locTwistedNorm])
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin 2 → New.LocField w, P v ≠ 0 := by
    by_contra! hzero
    have h00 := unram_sigma_linear_indep hw hp hdeg hw_inert σ hσ_ord hw_fix (fun i : Fin p ↦ (locTwistedNorm τ i.1 a).val 0 0)
      (fun x ↦ by simpa [P, τ, Fin.sum_univ_two, Finset.sum_range] using congrFun (hzero ![x, 0]) 0) ⟨0, hp.pos⟩
    simp [locTwistedNorm] at h00
  set w₁ : Fin 2 → New.LocField w := P v₀
  obtain ⟨k₀, t, hk₀_mem, hk₀_vec⟩ : ∃ (k₀ : GL (Fin 2) (New.LocField w)) (t : (New.LocField w)ˣ), k₀ ∈ locMaxCompact w ∧
      (∀ r, ∑ j : Fin 2, k₀.val r j * w₁ j = if r = 0 then t.val else 0) := by
    rcases le_or_gt (Valued.v (w₁ 1)) (Valued.v (w₁ 0)) with hle | hlt
    · have h0_ne : w₁ 0 ≠ 0 := fun h ↦ hv₀ (funext fun i ↦ by fin_cases i; exact h; exact by_contra fun hn ↦ val_ne_zero hn (le_antisymm (by simpa [h] using hle) zero_le))
      set y := -(w₁ 1) / w₁ 0
      exact ⟨gl2 1 0 y 1 1 0 (-y) 1, Units.mk0 (w₁ 0) h0_ne, gl2_mem_locMaxCompact (by simp) (by simp) (val_div_le_one (by simpa using hle)) (by simp) (by simp) _ _,
        fun r ↦ by fin_cases r <;> simp [gl2_val, Fin.sum_univ_two, y]; field_simp [h0_ne]; ring⟩
    · have h1_ne : w₁ 1 ≠ 0 := fun h ↦ by rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
      set y := -(w₁ 0) / w₁ 1
      exact ⟨gl2 0 1 1 y (-y) 1 1 0, Units.mk0 (w₁ 1) h1_ne, gl2_mem_locMaxCompact (by simp) (by simp) (by simp) (val_div_le_one (by simpa using hlt.le)) (by simp) _ _,
        fun r ↦ by fin_cases r <;> simp [gl2_val, Fin.sum_univ_two, y]; field_simp [h1_ne]; ring⟩
  set a' := k₀ * a * (Matrix.GeneralLinearGroup.map τ k₀)⁻¹
  have ha'_mem : a' ∈ locMaxCompact w := mul_mem (mul_mem hk₀_mem ha) (inv_mem (map_mem_locMaxCompact τ hτ_val hk₀_mem))
  have ha'_N : locTwistedNorm τ p a' = 1 := by
    rw [show a' = (k₀⁻¹)⁻¹ * a * Matrix.GeneralLinearGroup.map τ k₀⁻¹ by simp only [a', inv_inv, map_inv],
      unram_locTwistedNorm_conj, hN, mul_one, inv_inv, hτ_pow, RingHom.one_def, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply, mul_inv_cancel]
  have ha'_10 : a'.val 1 0 = 0 := by
    have hk₀_mv : k₀.val *ᵥ w₁ = ![t.val, 0] := funext fun r ↦ by fin_cases r <;> [simpa [Matrix.mulVec, dotProduct] using hk₀_vec 0; simpa [Matrix.mulVec, dotProduct] using hk₀_vec 1]
    have hmap_mv : (Matrix.GeneralLinearGroup.map τ k₀).val *ᵥ (fun j ↦ τ (w₁ j)) = ![τ t.val, 0] := funext fun r ↦ by
      fin_cases r <;> [simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul] using congrArg τ (congrFun hk₀_mv 0);
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul] using congrArg τ (congrFun hk₀_mv 1)]
    have ha'_mv : a'.val *ᵥ ![τ t.val, 0] = ![t.val, 0] := by
      rw [← hmap_mv, Matrix.mulVec_mulVec, ← Units.val_mul, show a' * Matrix.GeneralLinearGroup.map τ k₀ = k₀ * a by simp [a'],
        Units.val_mul, ← Matrix.mulVec_mulVec, show a.val *ᵥ (fun j ↦ τ (w₁ j)) = w₁ from funext (hP_fixed v₀), hk₀_mv]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, t.ne_zero] using congrFun ha'_mv 1
  have ha'_iff := (locMaxCompact_mem_iff a').mp ha'_mem
  have hv_diag (r : Fin 2) : Valued.v (a'.val r r) = 1 := by
    refine le_antisymm (ha'_iff.1 r r) ?_; by_contra! hlt
    have hlt_det : Valued.v a'.val.det < 1 := by
      rw [show a'.val.det = a'.val 0 0 * a'.val 1 1 by simp [Matrix.det_fin_two, ha'_10], Valuation.map_mul]
      fin_cases r <;> [exact mul_lt_one_of_lt_of_le hlt (ha'_iff.1 1 1); exact (mul_le_of_le_one_left' (ha'_iff.1 0 0)).trans_lt hlt]
    exact absurd ha'_iff.2 hlt_det.ne
  set d₀ := Units.mk0 (a'.val 0 0) (fun h ↦ by simpa [h] using hv_diag 0)
  set d₁ := Units.mk0 (a'.val 1 1) (fun h ↦ by simpa [h] using hv_diag 1)
  have hut := locTwistedNorm_upper_tri τ p ha'_10
  have hd_norm (r : Fin 2) (dr : (New.LocField w)ˣ) (hdr : dr.val = a'.val r r) : localNormAt hw dr = 1 := by
    apply Units.ext; apply (New.locMap (algebraMap F L) hw).injective
    rw [Units.val_one, map_one, unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix dr, hdr]
    fin_cases r
    · change ∏ i ∈ Finset.range p, (τ ^ i) (a'.val 0 0) = 1; rw [← hut.2.1]; exact congrArg (fun m : GL (Fin 2) _ ↦ m.val 0 0) ha'_N
    · change ∏ i ∈ Finset.range p, (τ ^ i) (a'.val 1 1) = 1; rw [← hut.2.2]; exact congrArg (fun m : GL (Fin 2) _ ↦ m.val 1 1) ha'_N
  obtain ⟨u₀, hu₀_val, hu₀_eq⟩ := unram_hilbert90_units hw hp hdeg hw_inert σ hσ_ord hw_fix (hd_norm 0 d₀ rfl)
  obtain ⟨u₁, hu₁_val, hu₁_eq⟩ := unram_hilbert90_units hw hp hdeg hw_inert σ hσ_ord hw_fix (hd_norm 1 d₁ rfl)
  set d : GL (Fin 2) (New.LocField w) := TauCeti.diagGL ![u₀, u₁]
  have hd_mem : d ∈ locMaxCompact w := (locMaxCompact_mem_iff d).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [d, hu₀_val.le, hu₁_val.le], by simp [d, Valuation.map_mul, hu₀_val, hu₁_val]⟩
  set a'' := d⁻¹ * a' * Matrix.GeneralLinearGroup.map τ d
  have ha''_mem : a'' ∈ locMaxCompact w := mul_mem (mul_mem (inv_mem hd_mem) ha'_mem) (map_mem_locMaxCompact τ hτ_val hd_mem)
  have ha''_N : locTwistedNorm τ p a'' = 1 := by
    rw [show a'' = d⁻¹ * a' * Matrix.GeneralLinearGroup.map τ d from rfl, unram_locTwistedNorm_conj, ha'_N,
      mul_one, hτ_pow, RingHom.one_def, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply, inv_mul_cancel]
  set b : New.LocField w := a''.val 0 1
  have ha''_eq : a'' = gl2 1 b 0 1 1 (-b) 0 1 := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    have ha''_val : a''.val = Matrix.diagonal ![u₀.val⁻¹, u₁.val⁻¹] * a'.val * Matrix.diagonal ![τ u₀.val, τ u₁.val] := by
      simp only [a'', Units.val_mul]
      rw [show (d⁻¹).val = Matrix.diagonal ![u₀.val⁻¹, u₁.val⁻¹] from by rw [← map_inv TauCeti.diagGL, TauCeti.diagGL_coe]; exact Matrix.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> simp,
        show (Matrix.GeneralLinearGroup.map τ d).val = Matrix.diagonal ![τ u₀.val, τ u₁.val] from Matrix.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> simp [d]]
    rw [ha''_val, Matrix.mul_diagonal, Matrix.diagonal_mul]; fin_cases i <;> fin_cases j <;> simp [gl2_val]
    · rw [mul_assoc, show a'.val 0 0 = d₀.val from rfl, hu₀_eq, inv_mul_cancel₀ u₀.ne_zero]
    · simp [b, ha''_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
    · simp [ha'_10]
    · rw [mul_assoc, show a'.val 1 1 = d₁.val from rfl, hu₁_eq, inv_mul_cancel₀ u₁.ne_zero]
  have hb_sum : ∑ i ∈ Finset.range p, (τ ^ i) b = 0 := by
    have h01 := congrArg (fun m : GL (Fin 2) _ ↦ m.val 0 1) ha''_N; rw [ha''_eq, locTwistedNorm_unipotent] at h01; simpa using h01
  obtain ⟨e, he_val, he_tr⟩ := unram_exists_trace_one hw hp hdeg hw_inert σ hσ_ord hw_fix
  let s : ℕ → New.LocField w := fun l ↦ ∑ j ∈ Finset.range l, (τ ^ j) b
  have hs_step (l : ℕ) : τ (s l) = s (l + 1) - b := by
    simp only [s, map_sum, Finset.sum_range_succ', pow_zero, RingHom.coe_one, id_eq]
    rw [Finset.sum_congr rfl (fun j _ ↦ by rw [← Function.comp_apply (f := τ), ← RingHom.coe_mul, ← pow_succ']), add_sub_cancel_right]
  let c : New.LocField w := ∑ l ∈ Finset.range p, (τ ^ l) e * s l
  have hc_val : Valued.v c ≤ 1 := Valuation.map_sum_le _ fun l _ ↦ by
    rw [Valuation.map_mul, hτ_pow_val]
    exact mul_le_one' he_val (Valuation.map_sum_le _ fun j _ ↦ by rw [hτ_pow_val]; exact (locMaxCompact_mem_iff a'').mp ha''_mem |>.1 0 1)
  have hc_eq : b + τ c = c := by
    have hτc : τ c = c - b := calc
      τ c = ∑ l ∈ Finset.range p, (τ ^ (l + 1)) e * (s (l + 1) - b) := by simp only [c, map_sum, map_mul, hs_step]; exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
        _ = (∑ l ∈ Finset.range p, (τ ^ (l + 1)) e * s (l + 1)) - (∑ l ∈ Finset.range p, (τ ^ (l + 1)) e) * b := by simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = c - b := by rw [sum_range_succ_eq (fun l ↦ (τ ^ l) e * s l) p (by simp [s, -RingHom.coe_pow, hb_sum]), (sum_range_succ_eq (fun l ↦ (τ ^ l) e) p (by rw [hτ_pow]; rfl)).trans he_tr, one_mul]
    linear_combination hτc
  let u_mat : GL (Fin 2) (New.LocField w) := gl2 1 c 0 1 1 (-c) 0 1
  have ha''_u : a'' * Matrix.GeneralLinearGroup.map τ u_mat = u_mat := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_); rw [ha''_eq]
    fin_cases i <;> fin_cases j <;> simp [u_mat, gl2_val, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm (τ c), hc_eq]
  refine ⟨k₀⁻¹ * (d * u_mat), mul_mem (inv_mem hk₀_mem) (mul_mem hd_mem (gl2_mem_locMaxCompact (by simp) hc_val (by simp) (by simp) (by simp) _ _)), ?_⟩
  rw [show a * Matrix.GeneralLinearGroup.map τ (k₀⁻¹ * (d * u_mat)) = k₀⁻¹ * (d * (a'' * Matrix.GeneralLinearGroup.map τ u_mat)) by simp only [a'', a', map_mul, map_inv]; group, ha''_u]

private lemma locTwistedNorm_scalar_mul {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (n : ℕ) (z : (New.LocField w)ˣ) (g : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm τ n (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (∏ i ∈ Finset.range n, Units.map (τ ^ i).toMonoidHom z) * locTwistedNorm τ n g := by
  induction n with
  | zero => simp [locTwistedNorm]
  | succ n ih =>
    have hcomm (c : (New.LocField w)ˣ) (m : GL (Fin 2) (New.LocField w)) : m * Matrix.GeneralLinearGroup.scalar (Fin 2) c = Matrix.GeneralLinearGroup.scalar (Fin 2) c * m :=
      Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
    have hmap_sc (c : (New.LocField w)ˣ) : Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.scalar (Fin 2) c) = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map τ.toMonoidHom c) :=
      Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    rw [locTwistedNorm, ih, map_mul, hmap_sc, map_prod]
    simp_rw [show ∀ i, Units.map τ.toMonoidHom (Units.map (τ ^ i).toMonoidHom z) = Units.map (τ ^ (i + 1)).toMonoidHom z from fun i ↦ Units.ext (by simp [pow_succ'])]
    rw [mul_assoc, ← mul_assoc g, hcomm _ g, mul_assoc, ← mul_assoc, ← map_mul]; congr 2
    rw [mul_comm z]; nth_rw 2 [← show Units.map (τ ^ 0).toMonoidHom z = z from Units.ext (by simp)]
    rw [← Finset.prod_range_succ' (fun i ↦ Units.map (τ ^ i).toMonoidHom z) n]

/-- Coset descent: if `x⁻¹ σ_loc(x) ∈ Z_w ⊔ GL₂(𝓞_w)`, then `x = ι(x₀) · k` for some
`x₀ ∈ GL₂(F_u)` and `k ∈ GL₂(𝓞_w)`. -/
theorem unram_sigma_fixed_coset_descent {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {x : GL (Fin 2) (New.LocField w)}
    (hx : x⁻¹ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) x ∈ locCenter w ⊔ locMaxCompact w) :
    ∃ (x₀ : GL (Fin 2) (New.LocField u)) (k : GL (Fin 2) (New.LocField w)),
      k ∈ locMaxCompact w ∧ x = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀ * k := by
  set τ : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
  have hτ_pow : τ ^ p = 1 := unram_locMap_sigma_pow σ hσ_ord hw_fix
  have hτ_val : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z := unram_v_sigma σ hw_fix
  obtain ⟨z, hz_mem⟩ := (locCenter_sup_maxCompact_mem_iff _).mp hx
  set a := (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x⁻¹ * Matrix.GeneralLinearGroup.map τ x)
  have hxa : x⁻¹ * Matrix.GeneralLinearGroup.map τ x = Matrix.GeneralLinearGroup.scalar (Fin 2) z * a := by simp [a]
  have hN_one : locTwistedNorm τ p (x⁻¹ * Matrix.GeneralLinearGroup.map τ x) = 1 := by
    have h1 (n : ℕ) : locTwistedNorm τ n (1 : GL (Fin 2) (New.LocField w)) = 1 := by induction n with | zero => rfl | succ n ih => simp [locTwistedNorm, ih]
    rw [show x⁻¹ * Matrix.GeneralLinearGroup.map τ x = x⁻¹ * 1 * Matrix.GeneralLinearGroup.map τ x by simp,
      unram_locTwistedNorm_conj, h1, mul_one, hτ_pow, RingHom.one_def, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply, inv_mul_cancel]
  set Nz : (New.LocField w)ˣ := ∏ i ∈ Finset.range p, Units.map (τ ^ i).toMonoidHom z
  have hNa : locTwistedNorm τ p a = Matrix.GeneralLinearGroup.scalar (Fin 2) Nz⁻¹ := by
    have hprod := congrArg (locTwistedNorm τ p) hxa; rw [hN_one, locTwistedNorm_scalar_mul] at hprod; rw [map_inv]; exact eq_inv_of_mul_eq_one_right hprod.symm
  have hNz_val : Valued.v Nz.val = 1 := by
    have hdet_val := ((locMaxCompact_mem_iff _).mp (unram_locTwistedNorm_mem_maxCompact τ hτ_val p hz_mem)).2
    rw [hNa] at hdet_val
    have hinv : Valued.v (Nz⁻¹).val = 1 := (val_pow_eq_one_iff two_ne_zero).mp (by simpa [Matrix.det_fin_two, sq, Valuation.map_mul] using hdet_val)
    simpa using congrArg Inv.inv hinv
  have hz_val : Valued.v z.val = 1 := (val_pow_eq_one_iff hp.ne_zero).mp (by
    rw [← unram_v_localNormAt hw hw_inert z, ← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix (localNormAt hw z).val,
      show New.locMap (algebraMap F L) hw (localNormAt hw z).val = Nz.val from by
        rw [unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix z]; simp only [Nz, τ, ← Units.coeHom_apply, map_prod]; rfl, hNz_val])
  have hsc_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locMaxCompact w :=
    (locMaxCompact_mem_iff _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hz_val.le], by simp [hz_val]⟩
  obtain ⟨k₁, hk₁_mem, hk₁_eq⟩ := unram_gl2_hilbert90_int hw hp hdeg hw_inert σ hσ_ord hw_fix (by rw [hxa]; exact mul_mem hsc_mem hz_mem) hN_one
  set g : GL (Fin 2) (New.LocField w) := x * k₁
  have hg_fixed : Matrix.GeneralLinearGroup.map τ g = g := by
    rw [map_mul, show Matrix.GeneralLinearGroup.map τ x = x * (x⁻¹ * Matrix.GeneralLinearGroup.map τ x) by group, mul_assoc, hk₁_eq]
  set ι : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  have h_in_range (m : GL (Fin 2) (New.LocField w)) (hm : Matrix.GeneralLinearGroup.map τ m = m) (i j : Fin 2) : ∃ y : New.LocField u, ι y = m.val i j :=
    (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix (m.val i j)).mp (congrArg (fun q : GL (Fin 2) _ ↦ q.val i j) hm)
  let A₀ : Matrix (Fin 2) (Fin 2) (New.LocField u) := fun i j ↦ (h_in_range g hg_fixed i j).choose
  let B₀ : Matrix (Fin 2) (Fin 2) (New.LocField u) := fun i j ↦ (h_in_range g⁻¹ (by rw [map_inv, hg_fixed]) i j).choose
  have hA₀ : A₀.map ι = g.val := Matrix.ext fun i j ↦ (h_in_range g hg_fixed i j).choose_spec
  have hB₀ : B₀.map ι = (g⁻¹).val := Matrix.ext fun i j ↦ (h_in_range g⁻¹ (by rw [map_inv, hg_fixed]) i j).choose_spec
  have hAB : A₀ * B₀ = 1 := Matrix.ext fun i j ↦ ι.injective <| by
    simpa [← hA₀, ← hB₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite ι] using
      congrArg (fun m : Matrix (Fin 2) (Fin 2) _ ↦ m i j) (show g.val * (g⁻¹).val = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hBA : B₀ * A₀ = 1 := Matrix.ext fun i j ↦ ι.injective <| by
    simpa [← hA₀, ← hB₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite ι] using
      congrArg (fun m : Matrix (Fin 2) (Fin 2) _ ↦ m i j) (show (g⁻¹).val * g.val = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  refine ⟨⟨A₀, B₀, hAB, hBA⟩, k₁⁻¹, inv_mem hk₁_mem, by rw [show Matrix.GeneralLinearGroup.map ι ⟨A₀, B₀, hAB, hBA⟩ = g from Units.ext hA₀]; simp [g]⟩

end UnramCohomology

end Lib.HilbertGalois.BaseChange
