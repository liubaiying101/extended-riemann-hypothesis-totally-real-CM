module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramMax
import Mathlib.Tactic.Lemma

/-!
# Unramified local orbital singletons (ordinary and twisted split)

* `exists_localIntGL_conj_companion`: any `A ∈ GL₂(𝓞_v)` with `v(Δ(A)) = 1` is `GL₂(𝓞_v)`-conjugate
  to its companion matrix.
* `doubleCoset_mem_localIntGL_iff_eq_one`, `localOrbital_unramified_eq_one`: ordinary unramified
  orbital singleton and `O_v(δ, 1_{K_v}) = 1`.
* `doubleCoset_twisted_split_mem_localIntGL_iff_eq_one`: split unramified twisted orbital singleton.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section UnramifiedOrdinary

variable {K : Type} [Field K] [NumberField K]

private lemma companion_mul_eq {R : Type} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    B * !![1, B 0 0; 0, B 1 0] =
      !![1, B 0 0; 0, B 1 0] * !![0, -B.det; 1, B.trace] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma swap_inv_mul {R : Type} [CommRing R] :
    (!![0, (1 : R); 1, 0]) * !![0, 1; 1, 0] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma unip_inv_mul {R : Type} [CommRing R] :
    (!![1, (0 : R); 1, 1]) * !![1, 0; -1, 1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma swap_conj_entry {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (((!![0, (1 : R); 1, 0] : Matrix (Fin 2) (Fin 2) R) * A * !![0, 1; 1, 0]) : Matrix (Fin 2) (Fin 2) R) 1 0 = A 0 1 := by
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma unip_conj_entry {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (((!![1, (0 : R); (-1 : R), 1] : Matrix (Fin 2) (Fin 2) R) * A * !![1, 0; 1, 1]) : Matrix (Fin 2) (Fin 2) R) 1 0 =
      (A 1 1 - A 0 0) + (A 1 0 - A 0 1) := by
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

private lemma disc_eq_sq_add_four {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.trace ^ 2 - 4 * A.det = (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring

private lemma mat_linear_comm {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (a₁ b₁ a₂ b₂ : R) :
    (a₁ • (1 : Matrix (Fin 2) (Fin 2) R) + b₁ • M) * (a₂ • 1 + b₂ • M) =
      (a₂ • 1 + b₂ • M) * (a₁ • 1 + b₁ • M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma det_upper_tri {R : Type} [CommRing R] (a b : R) :
    (!![1, a; 0, b] : Matrix (Fin 2) (Fin 2) R).det = b := by
  rw [Matrix.det_fin_two]; simp

private lemma det_swap_mat {R : Type} [CommRing R] :
    (!![0, (1 : R); 1, 0] : Matrix (Fin 2) (Fin 2) R).det = -1 := by
  rw [Matrix.det_fin_two]; simp

private lemma det_unip_mat {R : Type} [CommRing R] :
    (!![1, (0 : R); 1, 1] : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  rw [Matrix.det_fin_two]; simp

private lemma nat_cast_four_eq_two_mul_two {R : Type} [Semiring R] :
    (4 : R) = 2 * 2 := by
  have : ((4 : ℕ) : R) = ((2 * 2 : ℕ) : R) := rfl
  simpa only [Nat.cast_ofNat, Nat.cast_mul] using this

/-- Any `A ∈ GL₂(𝓞_v)` with `v(tr(A)² - 4 det(A)) = 1` is `GL₂(𝓞_v)`-conjugate to its companion
matrix `!![0, -det A; 1, tr A]`. -/
lemma exists_localIntGL_conj_companion (v : New.FinPlace K)
    {A : GL (Fin 2) (New.LocField v)} (hAK : A ∈ New.localIntGL (Fin 2) v)
    (hΔ : Valued.v (A.1.trace ^ 2 - 4 * (A.det : New.LocField v)) = 1) :
    ∃ k ∈ New.localIntGL (Fin 2) v,
      (k⁻¹ * A * k).1 = !![0, -(A.det : New.LocField v); 1, A.1.trace] := by
  have hAent : ∀ i j, Valued.v (A.1 i j) ≤ 1 := fun i j ↦
    New.mem_LocInt.mp ((New.mem_intGL.mp hAK).1 i j)
  have conj_of_c_unit : ∀ (B : GL (Fin 2) (New.LocField v)), B ∈ New.localIntGL (Fin 2) v →
      Valued.v (B.1 1 0) = 1 →
      ∃ k ∈ New.localIntGL (Fin 2) v,
        (k⁻¹ * B * k).1 = !![0, -(B.det : New.LocField v); 1, B.1.trace] := fun B hBK hc1 ↦ by
    have hBent : ∀ i j, Valued.v (B.1 i j) ≤ 1 := fun i j ↦
      New.mem_LocInt.mp ((New.mem_intGL.mp hBK).1 i j)
    have hc_ne : B.1 1 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hc1]; exact one_ne_zero)
    let P_mat : Matrix (Fin 2) (Fin 2) (New.LocField v) := !![1, B.1 0 0; 0, B.1 1 0]
    have hPdet : P_mat.det = B.1 1 0 := det_upper_tri (B.1 0 0) (B.1 1 0)
    let P : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mkOfDetNeZero P_mat (hPdet ▸ hc_ne)
    have hPK : P ∈ New.localIntGL (Fin 2) v := (mem_localIntGL_iff_det_factor v P).mpr
      ⟨fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact (map_one Valued.v).le
        · exact hBent 0 0
        · change Valued.v (0 : New.LocField v) ≤ 1; rw [map_zero]; exact zero_le
        · exact hc1.le,
       by change Valued.v P_mat.det = 1; rw [hPdet, hc1]⟩
    refine ⟨P, hPK, ?_⟩
    have hmul : B.1 * P.1 = P.1 * !![0, -(B.det : New.LocField v); 1, B.1.trace] := by
      have h := companion_mul_eq B.1
      rw [← Matrix.GeneralLinearGroup.val_det_apply] at h
      exact h
    calc (P⁻¹ * B * P).1 = P⁻¹.1 * (B.1 * P.1) := by rw [Units.val_mul, Units.val_mul, mul_assoc]
      _ = P⁻¹.1 * (P.1 * !![0, -(B.det : New.LocField v); 1, B.1.trace]) := by rw [hmul]
      _ = (P⁻¹ * P).1 * !![0, -(B.det : New.LocField v); 1, B.1.trace] := by rw [Units.val_mul, mul_assoc]
      _ = _ := by rw [inv_mul_cancel, Units.val_one, one_mul]
  by_cases hc : Valued.v (A.1 1 0) = 1
  · exact conj_of_c_unit A hAK hc
  · have hc_lt : Valued.v (A.1 1 0) < 1 := lt_of_le_of_ne (hAent 1 0) hc
    by_cases hb : Valued.v (A.1 0 1) = 1
    · let W_mat : Matrix (Fin 2) (Fin 2) (New.LocField v) := !![0, 1; 1, 0]
      have hWdet : W_mat.det = -1 := det_swap_mat
      let W : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mkOfDetNeZero W_mat
        (by rw [hWdet]; exact neg_ne_zero.mpr one_ne_zero)
      have hWK : W ∈ New.localIntGL (Fin 2) v := (mem_localIntGL_iff_det_factor v W).mpr
        ⟨fun i j ↦ by
          fin_cases i <;> fin_cases j
          · change Valued.v (0 : New.LocField v) ≤ 1; rw [map_zero]; exact zero_le
          · exact (map_one Valued.v).le
          · exact (map_one Valued.v).le
          · change Valued.v (0 : New.LocField v) ≤ 1; rw [map_zero]; exact zero_le,
         by change Valued.v W_mat.det = 1; rw [hWdet, Valuation.map_neg, map_one]⟩
      have hWinv : W⁻¹.1 = W_mat := by
        have h1 : W⁻¹.1 * (W.1 * W_mat) = W⁻¹.1 := by rw [show W.1 * W_mat = 1 from swap_inv_mul, mul_one]
        rw [← mul_assoc, show W⁻¹.1 * W.1 = 1 from Units.inv_val W, one_mul] at h1; exact h1.symm
      have hB10 : (W⁻¹ * A * W).1 1 0 = A.1 0 1 := by
        rw [Units.val_mul, Units.val_mul, hWinv]; exact swap_conj_entry A.1
      obtain ⟨k, hkK, hk_eq⟩ := conj_of_c_unit (W⁻¹ * A * W)
        ((New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).mul_mem
          ((New.localIntGL (Fin 2) v).inv_mem hWK) hAK) hWK) (hB10.symm ▸ hb)
      refine ⟨W * k, (New.localIntGL (Fin 2) v).mul_mem hWK hkK, ?_⟩
      have htrB : (W⁻¹ * A * W).1.trace = A.1.trace := by
        rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, show W.1 * W⁻¹.1 = 1 from Units.val_inv W, one_mul]
      have hdetB : ((W⁻¹ * A * W).det : New.LocField v) = (A.det : New.LocField v) := by
        congr 1; rw [map_mul, map_mul, map_inv, mul_comm _ A.det, mul_assoc, inv_mul_cancel, mul_one]
      rw [show (W * k)⁻¹ * A * (W * k) = k⁻¹ * (W⁻¹ * A * W) * k by group, hk_eq, htrB, hdetB]
    · have hb_lt : Valued.v (A.1 0 1) < 1 := lt_of_le_of_ne (hAent 0 1) hb
      have had1 : Valued.v (A.1 0 0 - A.1 1 1) = 1 := by
        have hdisc : A.1.trace ^ 2 - 4 * (A.det : New.LocField v) =
            (A.1 0 0 - A.1 1 1) ^ 2 + 4 * A.1 0 1 * A.1 1 0 := by
          rw [Matrix.GeneralLinearGroup.val_det_apply]; exact disc_eq_sq_add_four A.1
        have h4bc_lt : Valued.v (4 * A.1 0 1 * A.1 1 0) < 1 := by
          rw [map_mul, map_mul]
          have h4 : Valued.v (4 : New.LocField v) ≤ 1 := by
            have h2le : Valued.v (2 : New.LocField v) ≤ 1 := by
              rw [← one_add_one_eq_two]
              exact (Valued.v.map_add_le_max' (1 : New.LocField v) 1).trans
                (max_le (map_one _).le (map_one _).le)
            rw [nat_cast_four_eq_two_mul_two, map_mul]
            exact (mul_le_mul h2le h2le zero_le zero_le).trans (by rw [one_mul])
          calc Valued.v 4 * Valued.v (A.1 0 1) * Valued.v (A.1 1 0)
              ≤ 1 * Valued.v (A.1 0 1) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right h4 zero_le) (hAent 1 0) zero_le zero_le
            _ < 1 := by rw [one_mul, mul_one]; exact hb_lt
        have hle : Valued.v (A.1 0 0 - A.1 1 1) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le (hAent 0 0) (hAent 1 1))
        refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
        have hsq_lt : Valued.v ((A.1 0 0 - A.1 1 1) ^ 2) < 1 := by
          rw [map_pow]; exact pow_lt_one₀ zero_le hlt two_ne_zero
        have hsum_lt : Valued.v (A.1.trace ^ 2 - 4 * (A.det : New.LocField v)) < 1 := by
          rw [hdisc]; exact (Valuation.map_add _ _ _).trans_lt (max_lt hsq_lt h4bc_lt)
        rw [hΔ] at hsum_lt; exact lt_irrefl 1 hsum_lt
      let U_mat : Matrix (Fin 2) (Fin 2) (New.LocField v) := !![1, 0; 1, 1]
      have hUdet : U_mat.det = 1 := det_unip_mat
      let U : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mkOfDetNeZero U_mat
        (by rw [hUdet]; exact one_ne_zero)
      have hUK : U ∈ New.localIntGL (Fin 2) v := (mem_localIntGL_iff_det_factor v U).mpr
        ⟨fun i j ↦ by
          fin_cases i <;> fin_cases j
          · exact (map_one Valued.v).le
          · change Valued.v (0 : New.LocField v) ≤ 1; rw [map_zero]; exact zero_le
          · exact (map_one Valued.v).le
          · exact (map_one Valued.v).le,
         by change Valued.v U_mat.det = 1; rw [hUdet, map_one]⟩
      have hUinv : U⁻¹.1 = !![1, 0; -1, 1] := by
        have h1 : U⁻¹.1 * (U.1 * !![1, 0; -1, 1]) = U⁻¹.1 := by
          rw [show U.1 * !![1, 0; -1, 1] = 1 from unip_inv_mul, mul_one]
        rw [← mul_assoc, show U⁻¹.1 * U.1 = 1 from Units.inv_val U, one_mul] at h1; exact h1.symm
      have hB10 : (U⁻¹ * A * U).1 1 0 = (A.1 1 1 - A.1 0 0) + (A.1 1 0 - A.1 0 1) := by
        rw [Units.val_mul, Units.val_mul, hUinv]; exact unip_conj_entry A.1
      have hB10_v : Valued.v ((U⁻¹ * A * U).1 1 0) = 1 := by
        rw [hB10]
        have h1 : Valued.v (A.1 1 1 - A.1 0 0) = 1 := by rw [Valuation.map_sub_swap]; exact had1
        have h2 : Valued.v (A.1 1 0 - A.1 0 1) < 1 :=
          (Valuation.map_sub _ _ _).trans_lt (max_lt hc_lt hb_lt)
        rw [Valuation.map_add_eq_of_lt_left _ (h1.symm ▸ h2), h1]
      obtain ⟨k, hkK, hk_eq⟩ := conj_of_c_unit (U⁻¹ * A * U)
        ((New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).mul_mem
          ((New.localIntGL (Fin 2) v).inv_mem hUK) hAK) hUK) hB10_v
      refine ⟨U * k, (New.localIntGL (Fin 2) v).mul_mem hUK hkK, ?_⟩
      have htrB : (U⁻¹ * A * U).1.trace = A.1.trace := by
        rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, show U.1 * U⁻¹.1 = 1 from Units.val_inv U, one_mul]
      have hdetB : ((U⁻¹ * A * U).det : New.LocField v) = (A.det : New.LocField v) := by
        congr 1; rw [map_mul, map_mul, map_inv, mul_comm _ A.det, mul_assoc, inv_mul_cancel, mul_one]
      rw [show (U * k)⁻¹ * A * (U * k) = k⁻¹ * (U⁻¹ * A * U) * k by group, hk_eq, htrB, hdetB]

/-- At an unramified place (`δ ∈ GL₂(𝓞_v)`, `v(tr(δ)² - 4 det(δ)) = 1`),
`q⁻¹ δ q ∈ GL₂(𝓞_v)` iff `q ∈ Z_δ · GL₂(𝓞_v)`. -/
theorem doubleCoset_mem_localIntGL_iff_eq_one (v : New.FinPlace K)
    {δ : GL (Fin 2) (New.LocField v)}
    (hδK : δ ∈ New.localIntGL (Fin 2) v)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) = 1)
    (q : GL (Fin 2) (New.LocField v)) :
    q⁻¹ * δ * q ∈ New.localIntGL (Fin 2) v ↔
      DoubleCoset.mk (Subgroup.centralizer {δ}) (New.localIntGL (Fin 2) v) q =
        DoubleCoset.mk (Subgroup.centralizer {δ}) (New.localIntGL (Fin 2) v) 1 := by
  let Z := Subgroup.centralizer {δ}; let K_v := New.localIntGL (Fin 2) v
  constructor
  · intro hqK
    have htr : (q⁻¹ * δ * q).1.trace = δ.1.trace := by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, show q.1 * q⁻¹.1 = 1 from Units.val_inv q, one_mul]
    have hdet : ((q⁻¹ * δ * q).det : New.LocField v) = (δ.det : New.LocField v) := by
      congr 1; rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨k₁, hk₁, h1⟩ := exists_localIntGL_conj_companion v hδK hΔ
    obtain ⟨k₂, hk₂, h2⟩ := exists_localIntGL_conj_companion v hqK (by rw [htr, hdet]; exact hΔ)
    rw [htr, hdet] at h2
    have hconj : (q * k₂ * k₁⁻¹)⁻¹ * δ * (q * k₂ * k₁⁻¹) = δ := by
      have heq := Units.ext (h2.trans h1.symm)
      calc (q * k₂ * k₁⁻¹)⁻¹ * δ * (q * k₂ * k₁⁻¹)
          = k₁ * (k₂⁻¹ * (q⁻¹ * δ * q) * k₂) * k₁⁻¹ := by group
        _ = k₁ * (k₁⁻¹ * δ * k₁) * k₁⁻¹ := by rw [heq]
        _ = δ := by group
    have htZ : q * k₂ * k₁⁻¹ ∈ Z := Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      calc δ * (q * k₂ * k₁⁻¹) = (q * k₂ * k₁⁻¹) * ((q * k₂ * k₁⁻¹)⁻¹ * δ * (q * k₂ * k₁⁻¹)) := by group
        _ = (q * k₂ * k₁⁻¹) * δ := by rw [hconj]
    exact DoubleCoset.eq.mpr ⟨(q * k₂ * k₁⁻¹)⁻¹, Z.inv_mem htZ, k₂ * k₁⁻¹,
      K_v.mul_mem hk₂ (K_v.inv_mem hk₁), by group⟩
  · intro heq
    obtain ⟨z, hz, k, hk, hq⟩ := DoubleCoset.eq.mp heq
    have hzd : z * δ * z⁻¹ = δ := by
      have hc : δ * z = z * δ := hz δ rfl
      calc z * δ * z⁻¹ = (z * δ) * z⁻¹ := rfl
        _ = (δ * z) * z⁻¹ := by rw [hc]
        _ = δ := by group
    have hq' : q = z⁻¹ * k⁻¹ := by
      calc q = z⁻¹ * (z * q * k) * k⁻¹ := by group
        _ = z⁻¹ * 1 * k⁻¹ := by rw [← hq]
        _ = z⁻¹ * k⁻¹ := by group
    rw [hq', show (z⁻¹ * k⁻¹)⁻¹ * δ * (z⁻¹ * k⁻¹) = k * (z * δ * z⁻¹) * k⁻¹ by group, hzd]
    exact K_v.mul_mem (K_v.mul_mem hk hδK) (K_v.inv_mem hk)

/-- At an unramified place (`δ ∈ GL₂(𝓞_v)`, `v(2) = 1`, `v(Δ) = 1`), the local orbital integral of
`1_{GL₂(𝓞_v)}` equals `1`. -/
theorem localOrbital_unramified_eq_one (v : New.FinPlace K)
    {δ : GL (Fin 2) (New.LocField v)}
    (hδK : δ ∈ New.localIntGL (Fin 2) v)
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) = 1) :
    let Z := Subgroup.centralizer {δ}
    let K_v := New.localIntGL (Fin 2) v
    (∑' q : DoubleCoset.Quotient (Z : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localSphericalUnit v (q.out⁻¹ * δ * q.out)) = 1 := by
  intro Z K_v
  let q₀ := DoubleCoset.mk Z K_v 1
  rw [tsum_eq_single q₀]
  · have hmem : q₀.out⁻¹ * δ * q₀.out ∈ K_v :=
      (doubleCoset_mem_localIntGL_iff_eq_one v hδK hΔ q₀.out).mpr (DoubleCoset.out_eq' q₀)
    have hci : commensIndex (maxCompactSubgroup Z)
        (Z ⊓ K_v.map (MulAut.conj q₀.out).toMonoidHom) = 1 := by
      obtain ⟨z, hz, k, hk, hq⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' q₀).symm
      have hmap : Z ⊓ K_v.map (MulAut.conj q₀.out).toMonoidHom = Z ⊓ K_v := by
        rw [hq, mul_one]
        ext x; simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        have hZcomm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a := fun a ha b hb ↦ by
          have hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v) := fun heq ↦ by
            rw [heq, sub_self, map_zero] at hΔ; exact zero_ne_one hΔ
          obtain ⟨a₁, b₁, h1⟩ := mat_centralizer_span_unram hreg (congrArg Units.val (ha δ rfl).symm)
          obtain ⟨a₂, b₂, h2⟩ := mat_centralizer_span_unram hreg (congrArg Units.val (hb δ rfl).symm)
          exact Units.ext (by
            change a.1 * b.1 = b.1 * a.1; rw [h1, h2]; exact mat_linear_comm δ.1 a₁ b₁ a₂ b₂)
        constructor
        · rintro ⟨hxZ, y, hyK, rfl⟩
          refine ⟨hxZ, ?_⟩
          have heq : (z * k) * y * (z * k)⁻¹ = k * y * k⁻¹ := by
            have hc := hZcomm z hz _ hxZ
            calc (z * k) * y * (z * k)⁻¹ = z⁻¹ * (z * ((z * k) * y * (z * k)⁻¹)) := by group
              _ = z⁻¹ * (((z * k) * y * (z * k)⁻¹) * z) := by rw [hc]
              _ = k * y * k⁻¹ := by group
          rw [heq]; exact K_v.mul_mem (K_v.mul_mem hk hyK) (K_v.inv_mem hk)
        · rintro ⟨hxZ, hxK⟩
          refine ⟨hxZ, k⁻¹ * x * k, K_v.mul_mem (K_v.mul_mem (K_v.inv_mem hk) hxK) hk, ?_⟩
          have hc := hZcomm z hz x hxZ
          calc (z * k) * (k⁻¹ * x * k) * (z * k)⁻¹ = z * x * z⁻¹ := by group
            _ = x * z * z⁻¹ := by rw [hc]
            _ = x := by group
      rw [hmap, maxCompactSubgroup_centralizer_eq_inf_localIntGL v hδK h2v hΔ]
      unfold commensIndex
      rw [inf_idem, Subgroup.subgroupOf_self]
      have _ : Subsingleton (↥(Z ⊓ K_v) ⧸ (⊤ : Subgroup ↥(Z ⊓ K_v))) := ⟨fun a b ↦ by
        induction a using Quotient.inductionOn' with | h _ =>
        induction b using Quotient.inductionOn' with | h _ =>
        exact QuotientGroup.eq.mpr trivial⟩
      have h1 : Nat.card (↥(Z ⊓ K_v) ⧸ (⊤ : Subgroup ↥(Z ⊓ K_v))) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
      rw [h1, Nat.cast_one, div_one]
    rw [hci, one_mul, localSphericalUnit, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  · intro q hq
    have hnot : q.out⁻¹ * δ * q.out ∉ K_v := fun hmem ↦ hq (by
      rw [← DoubleCoset.out_eq' q]
      exact (doubleCoset_mem_localIntGL_iff_eq_one v hδK hΔ q.out).mp hmem)
    rw [localSphericalUnit, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]

/-- Split unramified twisted singleton: if `γ₁, γ₂ ∈ GL₂(𝓞_v)` satisfy `γ₁ * γ₂ = δ` and
`γ₂ * γ₁ = δ` with `v(Δ(δ)) = 1`, then `q₁⁻¹ γ₁ q₂ ∈ K_v ∧ q₂⁻¹ γ₂ q₁ ∈ K_v` iff
`∃ t ∈ Z_δ, q₁ ∈ t K_v ∧ q₂ ∈ t K_v`. -/
theorem doubleCoset_twisted_split_mem_localIntGL_iff_eq_one (v : New.FinPlace K)
    {γ₁ γ₂ δ : GL (Fin 2) (New.LocField v)}
    (hγ₁K : γ₁ ∈ New.localIntGL (Fin 2) v) (hγ₂K : γ₂ ∈ New.localIntGL (Fin 2) v)
    (h12 : γ₁ * γ₂ = δ) (h21 : γ₂ * γ₁ = δ)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) = 1)
    (q₁ q₂ : GL (Fin 2) (New.LocField v)) :
    (q₁⁻¹ * γ₁ * q₂ ∈ New.localIntGL (Fin 2) v ∧ q₂⁻¹ * γ₂ * q₁ ∈ New.localIntGL (Fin 2) v) ↔
      ∃ t ∈ Subgroup.centralizer {δ},
        t⁻¹ * q₁ ∈ New.localIntGL (Fin 2) v ∧ t⁻¹ * q₂ ∈ New.localIntGL (Fin 2) v := by
  let Z := Subgroup.centralizer {δ}; let K_v := New.localIntGL (Fin 2) v
  have hδK : δ ∈ K_v := h12 ▸ K_v.mul_mem hγ₁K hγ₂K
  have hγ₁Z : γ₁ ∈ Z := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]
    calc δ * γ₁ = (γ₁ * γ₂) * γ₁ := by rw [h12]
      _ = γ₁ * (γ₂ * γ₁) := mul_assoc _ _ _
      _ = γ₁ * δ := by rw [h21]
  have hZcomm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a := fun a ha b hb ↦ by
    have hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v) := fun heq ↦ by
      rw [heq, sub_self, map_zero] at hΔ; exact zero_ne_one hΔ
    obtain ⟨a₁, b₁, h1⟩ := mat_centralizer_span_unram hreg (congrArg Units.val (ha δ rfl).symm)
    obtain ⟨a₂, b₂, h2⟩ := mat_centralizer_span_unram hreg (congrArg Units.val (hb δ rfl).symm)
    exact Units.ext (by
      change a.1 * b.1 = b.1 * a.1; rw [h1, h2]; exact mat_linear_comm δ.1 a₁ b₁ a₂ b₂)
  constructor
  · rintro ⟨hq₁, hq₂⟩
    have hqδ : q₁⁻¹ * δ * q₁ ∈ K_v := by
      have : q₁⁻¹ * δ * q₁ = (q₁⁻¹ * γ₁ * q₂) * (q₂⁻¹ * γ₂ * q₁) := by rw [← h12]; group
      rw [this]; exact K_v.mul_mem hq₁ hq₂
    obtain ⟨t, htZ, k₁, hk₁, hq1_eq⟩ := DoubleCoset.eq.mp
      ((doubleCoset_mem_localIntGL_iff_eq_one v hδK hΔ q₁).mp hqδ)
    have hq1' : t * q₁ = k₁⁻¹ := by
      calc t * q₁ = (t * q₁ * k₁) * k₁⁻¹ := by group
        _ = 1 * k₁⁻¹ := by rw [← hq1_eq]
        _ = k₁⁻¹ := by group
    refine ⟨t⁻¹, Z.inv_mem htZ, by rw [inv_inv, hq1']; exact K_v.inv_mem hk₁, ?_⟩
    have h1 : k₁⁻¹ * (q₁⁻¹ * γ₁ * q₂) = t * γ₁ * q₂ := by
      calc k₁⁻¹ * (q₁⁻¹ * γ₁ * q₂) = (t * q₁) * (q₁⁻¹ * γ₁ * q₂) := by rw [hq1']
        _ = t * γ₁ * q₂ := by group
    have htγ : t * γ₁ = γ₁ * t := hZcomm t htZ γ₁ hγ₁Z
    have hmem : γ₁ * (t * q₂) ∈ K_v := by
      rw [← mul_assoc, ← htγ, ← h1]; exact K_v.mul_mem (K_v.inv_mem hk₁) hq₁
    have hmem2 := K_v.mul_mem (K_v.inv_mem hγ₁K) hmem
    rw [inv_inv]
    rwa [show γ₁⁻¹ * (γ₁ * (t * q₂)) = t * q₂ by group] at hmem2
  · rintro ⟨t, htZ, hk₁, hk₂⟩
    have htγ₁ : t⁻¹ * γ₁ * t = γ₁ := by
      have hc := hZcomm t htZ γ₁ hγ₁Z
      calc t⁻¹ * γ₁ * t = t⁻¹ * (γ₁ * t) := mul_assoc _ _ _
        _ = t⁻¹ * (t * γ₁) := by rw [hc]
        _ = γ₁ := by group
    have htγ₂ : t⁻¹ * γ₂ * t = γ₂ := by
      have hγ₂Z : γ₂ ∈ Z := fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        calc δ * γ₂ = (γ₂ * γ₁) * γ₂ := by rw [h21]
          _ = γ₂ * (γ₁ * γ₂) := mul_assoc _ _ _
          _ = γ₂ * δ := by rw [h12]
      have hc := hZcomm t htZ γ₂ hγ₂Z
      calc t⁻¹ * γ₂ * t = t⁻¹ * (γ₂ * t) := mul_assoc _ _ _
        _ = t⁻¹ * (t * γ₂) := by rw [hc]
        _ = γ₂ := by group
    refine ⟨?_, ?_⟩
    · have : q₁⁻¹ * γ₁ * q₂ = (t⁻¹ * q₁)⁻¹ * (t⁻¹ * γ₁ * t) * (t⁻¹ * q₂) := by group
      rw [this, htγ₁]; exact K_v.mul_mem (K_v.mul_mem (K_v.inv_mem hk₁) hγ₁K) hk₂
    · have : q₂⁻¹ * γ₂ * q₁ = (t⁻¹ * q₂)⁻¹ * (t⁻¹ * γ₂ * t) * (t⁻¹ * q₁) := by group
      rw [this, htγ₂]; exact K_v.mul_mem (K_v.mul_mem (K_v.inv_mem hk₂) hγ₂K) hk₁

end UnramifiedOrdinary

end Lib.HilbertGalois
