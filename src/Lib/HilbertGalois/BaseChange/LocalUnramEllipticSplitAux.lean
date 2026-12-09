module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramNorm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Helpers for split-elliptic twisted-conjugation descent

Provides the building blocks for `elliptic_exists_twisted_conj_split`:
* `elliptic_split_forces_two_and_root`: splitting of elliptic `γ` over `L_w` forces `p = 2` and an
  integral eigenvalue `μ` of `M_w` with `v_w(μ - σ_loc μ) = 1`;
* `elliptic_split_exists_norm_lift`: constructs `δ₀` in `𝓞_w · 1 + π_u^d 𝓞_w · M_w` with
  `locTwistedNorm σ_loc 2 δ₀ = map ι γ` via the idempotent isomorphism `L_w × L_w ≃ L_w[M_w]`;
* `elliptic_split_hilbert90_span`: Hilbert 90 inside `L_w · 1 + L_w · M_w ≅ L_w × L_w`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramEllipticSplitAux

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma comb_trace {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) (c r : K) :
    (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • M).trace = 2 * c + r * M.trace := by simp [Matrix.trace, Fin.sum_univ_two]; ring
private lemma comb_det {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) (c r : K) :
    (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • M).det = c ^ 2 + c * r * M.trace + r ^ 2 * M.det := by simp [Matrix.det_fin_two, Matrix.trace]; ring
private lemma map_trace {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (M.map f).trace = f M.trace := by simp [Matrix.trace, Fin.sum_univ_two]
private lemma map_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (M.map f).det = f M.det := by simp [Matrix.det_fin_two]
private lemma v_div {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))] (a b : K) :
    Valued.v (a / b) = Valued.v a / Valued.v b := by rw [div_eq_mul_inv, Valuation.map_mul, map_inv₀, div_eq_mul_inv]
private lemma locTwistedNorm_two {w : New.FinPlace L} (τ : New.LocField w →+* New.LocField w)
    (δ : GL (Fin 2) (New.LocField w)) : locTwistedNorm τ 2 δ = δ * Matrix.GeneralLinearGroup.map τ δ := by simp [locTwistedNorm]
private def splitMat {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (μ μ' x₁ x₂ : K) : Matrix (Fin 2) (Fin 2) K :=
  ((x₂ * μ - x₁ * μ') / (μ - μ')) • (1 : Matrix (Fin 2) (Fin 2) K) + ((x₁ - x₂) / (μ - μ')) • M
private lemma splitMat_of_comb {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (μ μ' c r : K) (h_ne : μ ≠ μ') :
    splitMat M μ μ' (c + r * μ) (c + r * μ') = c • (1 : Matrix (Fin 2) (Fin 2) K) + r • M := by
  have hΔ : μ - μ' ≠ 0 := sub_ne_zero.mpr h_ne; dsimp [splitMat]
  congr 2 <;> (field_simp [hΔ]; ring)
private lemma splitMat_mul {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (μ μ' x₁ x₂ y₁ y₂ : K) (h_tr : μ + μ' = M.trace) (h_det : μ * μ' = M.det) (h_ne : μ ≠ μ') :
    splitMat M μ μ' x₁ x₂ * splitMat M μ μ' y₁ y₂ = splitMat M μ μ' (x₁ * y₁) (x₂ * y₂) := by
  have hΔ : μ - μ' ≠ 0 := sub_ne_zero.mpr h_ne
  have hM2 : M * M = (μ + μ') • M - (μ * μ') • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [h_tr, h_det]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  set a₁ := (x₂ * μ - x₁ * μ') / (μ - μ'); set b₁ := (x₁ - x₂) / (μ - μ')
  set a₂ := (y₂ * μ - y₁ * μ') / (μ - μ'); set b₂ := (y₁ - y₂) / (μ - μ')
  have h_eq : (a₁ • (1 : Matrix (Fin 2) (Fin 2) K) + b₁ • M) * (a₂ • 1 + b₂ • M) =
      (a₁ * a₂ - b₁ * b₂ * (μ * μ')) • 1 + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (μ + μ')) • M := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hM2, smul_sub]; module
  change (a₁ • (1 : Matrix (Fin 2) (Fin 2) K) + b₁ • M) * (a₂ • 1 + b₂ • M) = _; rw [h_eq]; dsimp [splitMat]
  congr 2 <;> (dsimp [a₁, b₁, a₂, b₂]; field_simp [hΔ]; ring)
private def splitMatGL {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (μ μ' : K)
    (h_tr : μ + μ' = M.trace) (h_det : μ * μ' = M.det) (h_ne : μ ≠ μ') (x₁ x₂ : Kˣ) : GL (Fin 2) K :=
  ⟨splitMat M μ μ' x₁.val x₂.val, splitMat M μ μ' x₁⁻¹.val x₂⁻¹.val,
    by rw [splitMat_mul M μ μ' _ _ _ _ h_tr h_det h_ne, Units.mul_inv, Units.mul_inv]; simp [splitMat, div_self (sub_ne_zero.mpr h_ne)],
    by rw [splitMat_mul M μ μ' _ _ _ _ h_tr h_det h_ne, Units.inv_mul, Units.inv_mul]; simp [splitMat, div_self (sub_ne_zero.mpr h_ne)]⟩

private lemma splitMatGL_mul {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (μ μ' : K)
    (h_tr : μ + μ' = M.trace) (h_det : μ * μ' = M.det) (h_ne : μ ≠ μ') (x₁ x₂ y₁ y₂ : Kˣ) :
    splitMatGL M μ μ' h_tr h_det h_ne x₁ x₂ * splitMatGL M μ μ' h_tr h_det h_ne y₁ y₂ =
      splitMatGL M μ μ' h_tr h_det h_ne (x₁ * y₁) (x₂ * y₂) :=
  Units.ext (splitMat_mul M μ μ' x₁.val x₂.val y₁.val y₂.val h_tr h_det h_ne)

private lemma splitMatGL_map_sigma {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = 2)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (M : Matrix (Fin 2) (Fin 2) (New.LocField u))
    (μ : New.LocField w) (hμ_tr : μ + New.locMap σ.toRingHom hw_fix μ = New.locMap (algebraMap F L) hw M.trace)
    (hμ_det : μ * New.locMap σ.toRingHom hw_fix μ = New.locMap (algebraMap F L) hw M.det)
    (hμ_ne : μ ≠ New.locMap σ.toRingHom hw_fix μ) (x₁ x₂ : (New.LocField w)ˣ) :
    have h_tr : μ + New.locMap σ.toRingHom hw_fix μ = (M.map (New.locMap (algebraMap F L) hw)).trace :=
      (map_trace (New.locMap (algebraMap F L) hw) M).symm ▸ hμ_tr
    have h_det : μ * New.locMap σ.toRingHom hw_fix μ = (M.map (New.locMap (algebraMap F L) hw)).det :=
      (map_det (New.locMap (algebraMap F L) hw) M).symm ▸ hμ_det
    Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix)
      (splitMatGL (M.map (New.locMap (algebraMap F L) hw)) μ (New.locMap σ.toRingHom hw_fix μ) h_tr h_det hμ_ne x₁ x₂) =
      splitMatGL (M.map (New.locMap (algebraMap F L) hw)) μ (New.locMap σ.toRingHom hw_fix μ) h_tr h_det hμ_ne
        (Units.map (New.locMap σ.toRingHom hw_fix).toMonoidHom x₂) (Units.map (New.locMap σ.toRingHom hw_fix).toMonoidHom x₁) := by
  intro h_tr h_det
  set σ_loc := New.locMap σ.toRingHom hw_fix; set ι := New.locMap (algebraMap F L) hw
  have hσ2 : σ_loc (σ_loc μ) = μ := by change (σ_loc ^ 2) μ = μ; rw [unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl
  have hfix : ∀ i j, σ_loc (ι (M i j)) = ι (M i j) := fun i j ↦
    RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) (M i j)
  apply Units.ext; change (splitMat (M.map ι) μ (σ_loc μ) x₁.val x₂.val).map σ_loc = _; dsimp [splitMat]
  rw [show ∀ c r : New.LocField w, (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r • M.map ι).map σ_loc =
      σ_loc c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + σ_loc r • M.map ι from
    fun c r ↦ Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, hfix]]
  have hΔ : μ - σ_loc μ ≠ 0 := sub_ne_zero.mpr hμ_ne; have hΔ' : σ_loc μ - μ ≠ 0 := sub_ne_zero.mpr hμ_ne.symm
  congr 2
  · rw [map_div₀, map_sub, map_mul, map_mul, map_sub, hσ2]
    change (σ_loc x₂.val * σ_loc μ - σ_loc x₁.val * μ) / (σ_loc μ - μ) =
      (σ_loc x₁.val * μ - σ_loc x₂.val * σ_loc μ) / (μ - σ_loc μ); field_simp [hΔ, hΔ']; ring
  · rw [map_div₀, map_sub, map_sub, hσ2]
    change (σ_loc x₁.val - σ_loc x₂.val) / (σ_loc μ - μ) = (σ_loc x₂.val - σ_loc x₁.val) / (μ - σ_loc μ)
    field_simp [hΔ, hΔ']; ring

private lemma splitMat_inj {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) (μ : New.LocField w)
    (hμ_tr : μ + New.locMap σ.toRingHom hw_fix μ = New.locMap (algebraMap F L) hw M.trace)
    (hμ_det : μ * New.locMap σ.toRingHom hw_fix μ = New.locMap (algebraMap F L) hw M.det)
    (hμ_ne : μ ≠ New.locMap σ.toRingHom hw_fix μ) {x₁ x₂ y₁ y₂ : New.LocField w}
    (h : splitMat (M.map (New.locMap (algebraMap F L) hw)) μ (New.locMap σ.toRingHom hw_fix μ) x₁ x₂ =
      splitMat (M.map (New.locMap (algebraMap F L) hw)) μ (New.locMap σ.toRingHom hw_fix μ) y₁ y₂) :
    x₁ = y₁ ∧ x₂ = y₂ := by
  let ι := New.locMap (algebraMap F L) hw; let μ' := New.locMap σ.toRingHom hw_fix μ
  have hΔ : μ - μ' ≠ 0 := sub_ne_zero.mpr hμ_ne
  set c := ((x₂ - y₂) * μ - (x₁ - y₁) * μ') / (μ - μ'); set r := ((x₁ - y₁) - (x₂ - y₂)) / (μ - μ')
  have hzero : c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r • M.map ι = 0 := by
    have hsub := sub_eq_zero.mpr h
    have hlin : splitMat (M.map ι) μ μ' x₁ x₂ - splitMat (M.map ι) μ μ' y₁ y₂ = c • 1 + r • M.map ι := by
      dsimp [splitMat, c, r]; exact Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply, Matrix.smul_apply] <;> field_simp [hΔ] <;> ring
    exact hlin.symm.trans hsub
  have hcr : c = 0 ∧ r = 0 := by
    by_cases hr : r = 0
    · exact ⟨by simpa [hr] using congrFun (congrFun hzero 0) 0, hr⟩
    · exfalso; set s : New.LocField w := -c / r
      have hM_eq : M.map ι = s • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) := Matrix.ext fun i j ↦ by
        have hij := congrFun (congrFun hzero i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.map_apply] at hij ⊢
        dsimp [s]; field_simp [hr]; linear_combination hij
      have hs00 : ι (M 0 0) = s := by simpa using congrFun (congrFun hM_eq 0) 0
      have h_tr_eq : ι M.trace = 2 * s := by
        have htr := congrArg Matrix.trace hM_eq; rw [map_trace] at htr; simpa [Matrix.trace, Fin.sum_univ_two, two_mul] using htr
      have h_det_eq : ι M.det = s ^ 2 := by
        have hdet := congrArg Matrix.det hM_eq; rw [map_det] at hdet; simpa [Matrix.det_fin_two, sq] using hdet
      have hsq : (μ - s) ^ 2 = 0 := by
        have h1 : μ ^ 2 - ι M.trace * μ + ι M.det = 0 := by rw [← hμ_tr, ← hμ_det]; ring
        rw [h_tr_eq, h_det_eq] at h1; linear_combination h1
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq), ← hs00] at hμ_ne
      exact hμ_ne (RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) (M 0 0)).symm
  have h12 : x₁ - y₁ = x₂ - y₂ := sub_eq_zero.mp ((div_eq_zero_iff.mp hcr.2).resolve_right hΔ)
  have hc' := (div_eq_zero_iff.mp hcr.1).resolve_right hΔ; rw [← h12] at hc'
  have h1 : x₁ - y₁ = 0 := (mul_eq_zero.mp (by linear_combination hc')).resolve_right hΔ
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp (h12.symm.trans h1)⟩

/-- If elliptic `γ = a · 1 + π_u^d · M` splits over the inert prime-degree extension `L_w / F_u`,
then `p = 2` and `M_w = M.map ι` has an integral eigenvalue `μ ∈ 𝓞_w` with
`μ + σ_loc μ = ι(tr M)`, `μ * σ_loc μ = ι(det M)`, and `v_w(μ - σ_loc μ) = 1`. -/
theorem elliptic_split_forces_two_and_root {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (γ : GL (Fin 2) (New.LocField u))
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0)
    (hsplit_w : ∃ μ : New.LocField w,
      μ ^ 2 - New.locMap (algebraMap F L) hw γ.val.trace * μ + New.locMap (algebraMap F L) hw γ.val.det = 0)
    (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) (a : New.LocField u) (d : ℕ)
    (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1)
    (hγ_eq : γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + ((New.uniformizer u).val ^ d) • M)
    (hmax : ∀ c r : New.LocField u,
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).trace ≤ 1 →
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).det ≤ 1 →
      Valued.v c ≤ 1 ∧ Valued.v r ≤ 1) :
    let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw
    p = 2 ∧ ∃ μ : New.LocField w,
      μ + σ_loc μ = ι M.trace ∧ μ * σ_loc μ = ι M.det ∧ Valued.v μ ≤ 1 ∧ Valued.v (μ - σ_loc μ) = 1 := by
  dsimp only; set σ_loc := New.locMap σ.toRingHom hw_fix; set ι := New.locMap (algebraMap F L) hw
  obtain ⟨μ_γ, hμγ⟩ := hsplit_w
  have hσ_fix_incl : ∀ x : New.LocField u, σ_loc (ι x) = ι x := fun x ↦
    RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) x
  have hσ_ne : σ_loc μ_γ ≠ μ_γ := fun h ↦ by
    obtain ⟨x, hx⟩ := (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix μ_γ).mp h
    rw [← hx] at hμγ; exact hellip x (ι.injective (by simpa [map_add, map_sub, map_mul, map_pow] using hμγ))
  have hσμγ_root : (σ_loc μ_γ) ^ 2 - ι γ.val.trace * (σ_loc μ_γ) + ι γ.val.det = 0 := by
    have h0 := congrArg σ_loc hμγ; rw [map_add, map_sub, map_pow, map_mul, hσ_fix_incl, hσ_fix_incl, map_zero] at h0; exact h0
  have hσμγ_eq : σ_loc μ_γ = ι γ.val.trace - μ_γ := eq_sub_of_add_eq (sub_eq_zero.mp
    ((mul_eq_zero.mp (show (σ_loc μ_γ - μ_γ) * (σ_loc μ_γ + μ_γ - ι γ.val.trace) = 0 by
      linear_combination hσμγ_root - hμγ)).resolve_left (sub_ne_zero.mpr hσ_ne)))
  have hσ2 : (σ_loc ^ 2) μ_γ = μ_γ := by change σ_loc (σ_loc μ_γ) = μ_γ; rw [hσμγ_eq, map_sub, hσ_fix_incl, hσμγ_eq]; ring
  have hp2 : p = 2 := by
    rcases hp.eq_two_or_odd with rfl | _
    · rfl
    · exfalso
      have hpow_p : (σ_loc ^ p) μ_γ = μ_γ := by rw [unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl
      have h_even : ∀ k : ℕ, (σ_loc ^ (2 * k)) μ_γ = μ_γ := fun k ↦ by
        induction k with | zero => rfl | succ k ih => rw [mul_add, mul_one, pow_add, RingHom.coe_mul, Function.comp_apply, hσ2, ih]
      rw [show p = 1 + 2 * (p / 2) by omega, pow_add, pow_one, RingHom.coe_mul, Function.comp_apply, h_even] at hpow_p
      exact hσ_ne hpow_p
  set π := (New.uniformizer u).val
  have hιπ_ne : ι (π ^ d) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr (pow_ne_zero d (New.uniformizer u).ne_zero)
  set μ : New.LocField w := (μ_γ - ι a) / ι (π ^ d)
  have hμγ_eq : μ_γ = ι a + ι (π ^ d) * μ := by dsimp [μ]; field_simp [hιπ_ne]; ring
  have hμ_quad : μ ^ 2 - ι M.trace * μ + ι M.det = 0 := by
    have htr_ι : ι γ.val.trace = 2 * ι a + ι (π ^ d) * ι M.trace := by rw [hγ_eq, comb_trace]; simp only [map_add, map_mul, map_ofNat]
    have hdet_ι : ι γ.val.det = (ι a) ^ 2 + ι a * ι (π ^ d) * ι M.trace + (ι (π ^ d)) ^ 2 * ι M.det := by
      rw [hγ_eq, comb_det]; simp only [map_add, map_mul, map_pow]
    rw [hμγ_eq, htr_ι, hdet_ι] at hμγ
    exact (mul_eq_zero.mp (show (ι (π ^ d)) ^ 2 * (μ ^ 2 - ι M.trace * μ + ι M.det) = 0 by linear_combination hμγ)).resolve_left
      (pow_ne_zero 2 hιπ_ne)
  have hμ_ne : σ_loc μ ≠ μ := fun h ↦ hσ_ne <| by rw [hμγ_eq, map_add, map_mul, hσ_fix_incl, hσ_fix_incl, h]
  have hσμ_quad : (σ_loc μ) ^ 2 - ι M.trace * (σ_loc μ) + ι M.det = 0 := by
    have h0 := congrArg σ_loc hμ_quad; rw [map_add, map_sub, map_pow, map_mul, hσ_fix_incl, hσ_fix_incl, map_zero] at h0; exact h0
  have hμ_tr : μ + σ_loc μ = ι M.trace := eq_of_sub_eq_zero ((mul_eq_zero.mp (show
    (σ_loc μ - μ) * (μ + σ_loc μ - ι M.trace) = 0 by linear_combination hσμ_quad - hμ_quad)).resolve_left (sub_ne_zero.mpr hμ_ne))
  have hμ_det : μ * σ_loc μ = ι M.det := by rw [eq_sub_of_add_eq' hμ_tr]; linear_combination -hμ_quad
  have hμ_v : Valued.v μ ≤ 1 := by
    by_contra! hgt
    have h1 : Valued.v (-(ι M.trace * μ) + ι M.det) < Valued.v (μ ^ 2) := (Valuation.map_add _ _ _).trans_lt (max_lt
      (by rw [Valuation.map_neg, Valuation.map_mul, unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix, map_pow, sq]
          exact (mul_le_of_le_one_left' hM_tr).trans_lt (by simpa using mul_lt_mul_of_pos_right hgt (zero_lt_one.trans hgt)))
      (by rw [unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix, map_pow]; exact hM_det.trans_lt (one_lt_pow₀ hgt (by norm_num))))
    have h3 : Valued.v (μ ^ 2 - ι M.trace * μ + ι M.det) = Valued.v (μ ^ 2) := by
      rw [sub_eq_add_neg, add_assoc]; exact Valuation.map_add_eq_of_lt_left Valued.v h1
    rw [hμ_quad, map_zero] at h3; exact absurd h3.symm (lt_trans zero_lt_one (by rw [map_pow]; exact one_lt_pow₀ hgt (by norm_num))).ne'
  have hμ_diff : Valued.v (μ - σ_loc μ) = 1 := by
    have hle : Valued.v (μ - σ_loc μ) ≤ 1 := by
      rw [sub_eq_add_neg]; exact (Valuation.map_add _ _ _).trans (max_le hμ_v (by rw [Valuation.map_neg, unram_v_sigma]; exact hμ_v))
    refine hle.eq_or_lt.resolve_right fun hlt ↦ ?_
    obtain ⟨ω, hω_le, hω_sub⟩ := unram_exists_unit_sigma_sub_eq_one hw hp hdeg hw_inert σ hσ_ord hw_fix
    have hσ_inv : ∀ z, σ_loc (σ_loc z) = z := fun z ↦ by change (σ_loc ^ 2) z = z; rw [← hp2, unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl
    have hΔ_ne : μ - σ_loc μ ≠ 0 := sub_ne_zero.mpr hμ_ne.symm
    set rw_elt : New.LocField w := (ω - σ_loc ω) / (μ - σ_loc μ)
    obtain ⟨r, hr⟩ := (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix rw_elt).mp (by
      change σ_loc rw_elt = rw_elt
      dsimp [rw_elt]; rw [map_div₀, map_sub, map_sub, hσ_inv ω, hσ_inv μ, ← neg_sub ω (σ_loc ω), ← neg_sub μ (σ_loc μ), neg_div_neg_eq])
    set cw_elt : New.LocField w := ω - ι r * μ
    obtain ⟨c, hc⟩ := (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix cw_elt).mp (by
      change σ_loc cw_elt = cw_elt
      dsimp [cw_elt]; rw [map_sub, map_mul, hσ_fix_incl, hr]; dsimp [rw_elt]; field_simp [hΔ_ne]; ring)
    have hω_eq : ω = ι c + ι r * μ := by rw [hc]; dsimp [cw_elt]; ring
    have hσω_eq : σ_loc ω = ι c + ι r * σ_loc μ := by rw [hω_eq, map_add, map_mul, hσ_fix_incl, hσ_fix_incl]
    have h_tr_le : Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).trace ≤ 1 := by
      rw [← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix, comb_trace, ι.map_add, ι.map_mul, map_ofNat, ι.map_mul,
        show (2 : New.LocField w) * ι c + ι r * ι M.trace = ω + σ_loc ω by rw [hσω_eq, hω_eq, ← hμ_tr]; ring]
      exact (Valuation.map_add _ _ _).trans (max_le hω_le (by rw [unram_v_sigma]; exact hω_le))
    have h_det_le : Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).det ≤ 1 := by
      rw [← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix, comb_det, ι.map_add, ι.map_add, ι.map_pow, ι.map_mul, ι.map_mul,
        ι.map_mul, ι.map_pow, show (ι c) ^ 2 + ι c * ι r * ι M.trace + (ι r) ^ 2 * ι M.det = ω * σ_loc ω by
          rw [hσω_eq, hω_eq, ← hμ_tr, ← hμ_det]; ring, Valuation.map_mul, unram_v_sigma]
      exact mul_le_one' hω_le hω_le
    have hr_gt : 1 < Valued.v r := by
      rw [← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix r, hr]
      dsimp [rw_elt]; rw [v_div, ← neg_sub (σ_loc ω) ω, Valuation.map_neg, hω_sub, one_div]
      exact (one_lt_inv₀ ((Valuation.pos_iff Valued.v).mpr hΔ_ne)).mpr hlt
    exact not_lt_of_ge (hmax c r h_tr_le h_det_le).2 hr_gt
  exact ⟨hp2, μ, hμ_tr, hμ_det, hμ_v, hμ_diff⟩

/-- For `p = 2` and `γ = a · 1 + π_u^d · M` (`v_u(det γ) = 1`) splitting over `L_w` with integral
eigenvalue `μ` of `M_w` satisfying `v_w(μ - σ_loc μ) = 1`, constructs `δ₀ ∈ GL₂(L_w)` in the
conductor order `𝓞_w · 1 + π_u^d 𝓞_w · M_w` with `locTwistedNorm σ_loc 2 δ₀ = map ι γ`. -/
theorem elliptic_split_exists_norm_lift {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hdeg : Module.finrank F L = 2) (hw_inert : w.q = u.q ^ 2)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = 2) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField u)) (hdet : Valued.v γ.val.det = 1)
    (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) (a : New.LocField u) (d : ℕ)
    (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1) (ha : Valued.v a ≤ 1)
    (hγ_eq : γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + ((New.uniformizer u).val ^ d) • M)
    (μ : New.LocField w)
    (hμ_tr : μ + New.locMap σ.toRingHom hw_fix μ = New.locMap (algebraMap F L) hw M.trace)
    (hμ_det : μ * New.locMap σ.toRingHom hw_fix μ = New.locMap (algebraMap F L) hw M.det)
    (hμ_v : Valued.v μ ≤ 1) (hμ_diff : Valued.v (μ - New.locMap σ.toRingHom hw_fix μ) = 1) :
    let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw
    ∃ (δ₀ : GL (Fin 2) (New.LocField w)) (c r : New.LocField w),
      Valued.v c ≤ 1 ∧ Valued.v r ≤ 1 ∧ locTwistedNorm σ_loc 2 δ₀ = Matrix.GeneralLinearGroup.map ι γ ∧
      δ₀.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι ((New.uniformizer u).val ^ d) * r) • M.map ι := by
  dsimp only; set σ_loc := New.locMap σ.toRingHom hw_fix; set ι := New.locMap (algebraMap F L) hw
  have hμ_ne : μ ≠ σ_loc μ := fun h ↦ by rw [← h, sub_self, map_zero] at hμ_diff; exact zero_ne_one hμ_diff
  have h_tr : μ + σ_loc μ = (M.map ι).trace := by rw [map_trace]; exact hμ_tr
  have h_det : μ * σ_loc μ = (M.map ι).det := by rw [map_det]; exact hμ_det
  have hσ2 : ∀ z, σ_loc (σ_loc z) = z := fun z ↦ by change (σ_loc ^ 2) z = z; rw [unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl
  have hσ_fix_incl : ∀ x : New.LocField u, σ_loc (ι x) = ι x := fun x ↦
    RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) x
  set π := (New.uniformizer u).val; set μ_γ : New.LocField w := ι a + ι (π ^ d) * μ
  have hσω : σ_loc μ_γ = ι a + ι (π ^ d) * σ_loc μ := by dsimp [μ_γ]; rw [map_add, map_mul, hσ_fix_incl, hσ_fix_incl]
  have hμγ_prod : μ_γ * σ_loc μ_γ = ι γ.val.det := by
    have hdet_eq : ι γ.val.det = (ι a) ^ 2 + ι a * ι (π ^ d) * ι M.trace + (ι (π ^ d)) ^ 2 * ι M.det := by
      rw [hγ_eq, comb_det]; simp only [map_add, map_mul, map_pow]
    rw [hdet_eq, hσω, ← hμ_tr, ← hμ_det]; dsimp [μ_γ]; ring
  have hμγ_ne : μ_γ ≠ 0 := fun h ↦
    γ.det.ne_zero (ι.injective ((by rw [← hμγ_prod, h, zero_mul] : ι γ.val.det = 0).trans (map_zero ι).symm))
  have hμγ_v : Valued.v μ_γ = 1 := by
    have hv2 : Valued.v μ_γ ^ 2 = 1 := by
      calc Valued.v μ_γ ^ 2 = Valued.v (μ_γ * σ_loc μ_γ) := by rw [Valuation.map_mul, unram_v_sigma, sq]
        _ = 1 := by rw [hμγ_prod, unram_v_incl hw Nat.prime_two hdeg hw_inert σ hσ_ord hw_fix, hdet]
    rcases lt_trichotomy (Valued.v μ_γ) 1 with hlt | heq | hgt
    · exact absurd hv2 (pow_lt_one₀ zero_le hlt two_ne_zero).ne
    · exact heq
    · exact absurd hv2 (one_lt_pow₀ hgt two_ne_zero).ne'
  have hγ_split : Matrix.GeneralLinearGroup.map ι γ =
      splitMatGL (M.map ι) μ (σ_loc μ) h_tr h_det hμ_ne (Units.mk0 μ_γ hμγ_ne) (Units.map σ_loc.toMonoidHom (Units.mk0 μ_γ hμγ_ne)) := by
    apply Units.ext; change γ.val.map ι = splitMat (M.map ι) μ (σ_loc μ) μ_γ (σ_loc μ_γ)
    rw [show γ.val.map ι = ι a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + ι (π ^ d) • M.map ι by
      rw [hγ_eq]; exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, π], hσω]
    exact (splitMat_of_comb (M.map ι) μ (σ_loc μ) (ι a) (ι (π ^ d)) hμ_ne).symm
  have hμ'_v : Valued.v (σ_loc μ) ≤ 1 := by rw [unram_v_sigma]; exact hμ_v
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨splitMatGL (M.map ι) μ (σ_loc μ) h_tr h_det hμ_ne (Units.mk0 μ_γ hμγ_ne) 1,
      (μ - μ_γ * σ_loc μ) / (μ - σ_loc μ), (μ_γ - 1) / (μ - σ_loc μ), ?_, ?_, ?_, ?_⟩
    · rw [v_div, hμ_diff, div_one, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le hμ_v (by rw [Valuation.map_neg, Valuation.map_mul, hμγ_v, one_mul]; exact hμ'_v))
    · rw [v_div, hμ_diff, div_one, sub_eq_add_neg]; exact (Valuation.map_add _ _ _).trans (max_le hμγ_v.le (by simp))
    · rw [locTwistedNorm_two, splitMatGL_map_sigma hw σ hσ_ord hw_fix M μ hμ_tr hμ_det hμ_ne, splitMatGL_mul, map_one, mul_one, one_mul, hγ_split]
    · simp [splitMatGL, splitMat]
  · have hπ_lt : Valued.v (π ^ d) < 1 := by
      rw [map_pow, New.v_uniformizer]; exact pow_lt_one₀ zero_le (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num) hd.ne'
    have ha_v : Valued.v a = 1 := by
      have hdet_eq : γ.val.det = a ^ 2 + (a * π ^ d * M.trace + (π ^ d) ^ 2 * M.det) := by rw [hγ_eq, comb_det]; ring
      have htail : Valued.v (a * π ^ d * M.trace + (π ^ d) ^ 2 * M.det) < 1 := (Valuation.map_add _ _ _).trans_lt (max_lt
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact (mul_le_of_le_one_right' hM_tr).trans_lt ((mul_le_of_le_one_left' ha).trans_lt hπ_lt))
        (by rw [Valuation.map_mul, map_pow]; exact (mul_le_of_le_one_right' hM_det).trans_lt (pow_lt_one₀ zero_le hπ_lt two_ne_zero)))
      have ha2 : Valued.v (a ^ 2) = 1 := (by
        rw [hdet_eq]; refine Valuation.map_add_eq_of_lt_left Valued.v (htail.trans_le ?_); by_contra! hlt_a2
        exact hdet.not_lt (by rw [hdet_eq]; exact (Valuation.map_add _ _ _).trans_lt (max_lt hlt_a2 htail)) : Valued.v γ.val.det = Valued.v (a ^ 2)).symm.trans hdet
      rw [map_pow] at ha2; exact ha.eq_or_lt.resolve_right fun hlt ↦ absurd ha2 (pow_lt_one₀ zero_le hlt two_ne_zero).ne
    have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha_v
    obtain ⟨α, hα_v, hα_norm⟩ := unram_localNormAt_surj_units hw Nat.prime_two hdeg hw_inert σ hσ_ord hw_fix (a := Units.mk0 a ha_ne) ha_v
    have hα_prod : α.val * σ_loc α.val = ι a := by
      have hp2 := unram_localNormAt_eq_prod hw Nat.prime_two hdeg σ hσ_ord hw_fix α
      rw [hα_norm] at hp2; simpa [Finset.prod_range_succ, σ_loc, ι] using hp2.symm
    set σα := Units.map σ_loc.toMonoidHom α; set x₁ : (New.LocField w)ˣ := Units.mk0 μ_γ hμγ_ne * σα⁻¹
    set δ₀ := splitMatGL (M.map ι) μ (σ_loc μ) h_tr h_det hμ_ne x₁ α
    set c := (α.val * μ - x₁.val * σ_loc μ) / (μ - σ_loc μ); set r := μ / (σ_loc α.val * (μ - σ_loc μ))
    have hσα_ne : σ_loc α.val ≠ 0 := (map_ne_zero_iff σ_loc σ_loc.injective).mpr α.ne_zero
    have hx1 : x₁.val = μ_γ * (σ_loc α.val)⁻¹ := by simp [x₁, σα]
    refine ⟨δ₀, c, r, ?_, ?_, ?_, ?_⟩
    · dsimp [c]; rw [v_div, hμ_diff, div_one, sub_eq_add_neg]
      have hx1_v : Valued.v x₁.val = 1 := by rw [hx1, Valuation.map_mul, map_inv₀, hμγ_v, unram_v_sigma, hα_v, inv_one, mul_one]
      exact (Valuation.map_add _ _ _).trans (max_le (by rw [Valuation.map_mul, hα_v, one_mul]; exact hμ_v)
        (by rw [Valuation.map_neg, Valuation.map_mul, hx1_v, one_mul]; exact hμ'_v))
    · dsimp [r]; rw [v_div, Valuation.map_mul, unram_v_sigma, hα_v, hμ_diff, mul_one, div_one]; exact hμ_v
    · rw [locTwistedNorm_two, splitMatGL_map_sigma hw σ hσ_ord hw_fix M μ hμ_tr hμ_det hμ_ne, splitMatGL_mul, hγ_split]
      congr 1
      · apply Units.ext; change x₁.val * σ_loc α.val = μ_γ; rw [hx1, mul_assoc, inv_mul_cancel₀ hσα_ne, mul_one]
      · apply Units.ext; change α.val * σ_loc x₁.val = σ_loc μ_γ; rw [hx1, map_mul, map_inv₀, hσ2 α.val]; field_simp [α.ne_zero]
    · have hr_eq : ι (π ^ d) * r = (x₁.val - α.val) / (μ - σ_loc μ) := by
        have h1 : x₁.val - α.val = ι (π ^ d) * μ / σ_loc α.val := by
          rw [hx1, ← div_eq_mul_inv]; dsimp [μ_γ]; field_simp [hσα_ne]; linear_combination -hα_prod
        rw [h1]; dsimp [r]; field_simp [sub_ne_zero.mpr hμ_ne, hσα_ne]
      rw [hr_eq]; rfl

/-- Hilbert 90 inside the split quadratic subalgebra `L_w · 1 + L_w · M_w ≅ L_w × L_w` (`p = 2`,
where `σ_loc` swaps the two idempotents): any two `δ₁, δ₀ ∈ (L_w · 1 + L_w · M_w)ˣ` with equal
`2`-fold twisted norm are `σ_loc`-conjugate in `GL₂(L_w)`. -/
theorem elliptic_split_hilbert90_span {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = 2)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (M : Matrix (Fin 2) (Fin 2) (New.LocField u))
    (μ : New.LocField w) (hμ_tr : μ + New.locMap σ.toRingHom hw_fix μ = New.locMap (algebraMap F L) hw M.trace)
    (hμ_det : μ * New.locMap σ.toRingHom hw_fix μ = New.locMap (algebraMap F L) hw M.det)
    (hμ_ne : μ ≠ New.locMap σ.toRingHom hw_fix μ) (δ₁ δ₀ : GL (Fin 2) (New.LocField w))
    (hδ₁ : ∃ c₁ r₁ : New.LocField w,
      δ₁.val = c₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r₁ • M.map (New.locMap (algebraMap F L) hw))
    (hδ₀ : ∃ c₀ r₀ : New.LocField w,
      δ₀.val = c₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r₀ • M.map (New.locMap (algebraMap F L) hw))
    (hN : locTwistedNorm (New.locMap σ.toRingHom hw_fix) 2 δ₁ =
      locTwistedNorm (New.locMap σ.toRingHom hw_fix) 2 δ₀) :
    ∃ t : GL (Fin 2) (New.LocField w),
      t⁻¹ * δ₁ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) t = δ₀ := by
  set σ_loc := New.locMap σ.toRingHom hw_fix; set ι := New.locMap (algebraMap F L) hw
  have h_tr : μ + σ_loc μ = (M.map ι).trace := by rw [map_trace]; exact hμ_tr
  have h_det : μ * σ_loc μ = (M.map ι).det := by rw [map_det]; exact hμ_det
  have decomp : ∀ δ : GL (Fin 2) (New.LocField w), (∃ c r : New.LocField w, δ.val = c • 1 + r • M.map ι) →
      ∃ x₁ x₂ : (New.LocField w)ˣ, δ = splitMatGL (M.map ι) μ (σ_loc μ) h_tr h_det hμ_ne x₁ x₂ := by
    rintro δ ⟨c, r, hδ⟩
    have hdet_eq : δ.val.det = (c + r * μ) * (c + r * σ_loc μ) := by rw [hδ, comb_det, ← h_tr, ← h_det]; ring
    have hne : (c + r * μ) * (c + r * σ_loc μ) ≠ 0 := hdet_eq ▸ δ.det.ne_zero
    exact ⟨Units.mk0 (c + r * μ) (left_ne_zero_of_mul hne), Units.mk0 (c + r * σ_loc μ) (right_ne_zero_of_mul hne),
      Units.ext (hδ.trans (splitMat_of_comb (M.map ι) μ (σ_loc μ) c r hμ_ne).symm)⟩
  obtain ⟨x₁, x₂, rfl⟩ := decomp δ₁ hδ₁; obtain ⟨y₁, y₂, rfl⟩ := decomp δ₀ hδ₀
  have hN_split : splitMat (M.map ι) μ (σ_loc μ) (x₁.val * σ_loc x₂.val) (x₂.val * σ_loc x₁.val) =
      splitMat (M.map ι) μ (σ_loc μ) (y₁.val * σ_loc y₂.val) (y₂.val * σ_loc y₁.val) := by
    have h0 := congrArg Units.val hN
    rw [locTwistedNorm_two, locTwistedNorm_two, splitMatGL_map_sigma hw σ hσ_ord hw_fix M μ hμ_tr hμ_det hμ_ne,
      splitMatGL_map_sigma hw σ hσ_ord hw_fix M μ hμ_tr hμ_det hμ_ne, splitMatGL_mul, splitMatGL_mul] at h0; exact h0
  obtain ⟨_, h2⟩ := splitMat_inj hw σ hw_fix M μ hμ_tr hμ_det hμ_ne hN_split
  refine ⟨splitMatGL (M.map ι) μ (σ_loc μ) h_tr h_det hμ_ne (x₁ * y₁⁻¹) 1, ?_⟩
  change (splitMatGL (M.map ι) μ (σ_loc μ) h_tr h_det hμ_ne (x₁ * y₁⁻¹)⁻¹ 1⁻¹) * _ * _ = _
  rw [splitMatGL_map_sigma hw σ hσ_ord hw_fix M μ hμ_tr hμ_det hμ_ne, splitMatGL_mul, splitMatGL_mul]
  congr 1; · apply Units.ext; simp [mul_assoc]
  · apply Units.ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, inv_one, one_mul, map_mul, map_inv₀]
    field_simp [(map_ne_zero_iff σ_loc σ_loc.injective).mpr y₁.ne_zero]
    change x₂.val * σ_loc x₁.val = σ_loc y₁.val * y₂.val; rw [h2, mul_comm]

end UnramEllipticSplitAux

end Lib.HilbertGalois.BaseChange
