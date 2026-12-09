module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP06
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP08
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section HeckeAlgebraReduction

lemma localInertBaseFn_mul_I_fn {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m : ℕ) (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) (localInertBaseFn v) (I_fn v m) g =
      match m with
      | 0 => I_fn v 2 g - (v.q : ℂ) * I_fn v 0
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ * g)
      | 1 => I_fn v 3 g
      | k + 2 => I_fn v (k + 4) g + (v.q : ℂ) ^ 2 * I_fn v k
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ 2 * g) := by
  let K_v := New.localIntGL (Fin 2) v
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  have hT_fin : {r : GL (Fin 2) (New.LocField v) ⧸ K_v | localSphericalHeckeT v r.out ≠ 0}.Finite := by
    simpa [(heckeT_coset_cover_and_eq_I_fn v).1] using localConv_I_fn_finite_cosets v 1
  have hT_biInv : ∀ u ∈ K_v, ∀ k ∈ K_v, ∀ x,
      localSphericalHeckeT v (u * x * k) = localSphericalHeckeT v x := fun u hu k hk x ↦ by
    rw [(heckeT_coset_cover_and_eq_I_fn v).1, (heckeT_coset_cover_and_eq_I_fn v).1]
    exact I_fn_biInv v 1 hu hk x
  have hTT_fin := localConv_finite_cosets v (localSphericalHeckeT v) (localSphericalHeckeT v)
    (fun x k hk ↦ by
      rw [(heckeT_coset_cover_and_eq_I_fn v).1, (heckeT_coset_cover_and_eq_I_fn v).1]
      exact I_fn_mul_right v 1 hk x) hT_fin hT_fin
  have hB_eq : localInertBaseFn v = fun x ↦
      localConv v K_v (localSphericalHeckeT v) (localSphericalHeckeT v) x -
        2 * (v.q : ℂ) * S_fn v x := rfl
  have h_assoc := localConv_assoc v (localSphericalHeckeT v) (localSphericalHeckeT v) (I_fn v m)
    hT_biInv (fun k hk x ↦ I_fn_mul_left v m hk x) hT_fin hT_fin g
  have hSm : localConv v K_v (S_fn v) (I_fn v m) g = I_fn v m (s_v⁻¹ * g) :=
    localConv_S_fn v (I_fn v m) (fun k hk x ↦ I_fn_mul_left v m hk x) g
  rw [hB_eq, localConv_sub_left v _ _ (I_fn v m) hTT_fin
    (by
      refine Set.Finite.subset (S_fn_finite_cosets v) ?_
      intro r hr; rw [Set.mem_ofPred_eq] at hr ⊢
      exact right_ne_zero_of_mul hr),
    localConv_smul_left, h_assoc, hSm]
  have hT_fun : localConv v K_v (localSphericalHeckeT v) (I_fn v m) = fun x ↦
      I_fn v (m + 1) x +
        if m = 0 then 0 else (v.q : ℂ) * I_fn v (m - 1) (s_v⁻¹ * x) := by
    ext x
    rw [heckeT_mul_I_fn]
    split_ifs with hm
    · rfl
    · rw [localConv_S_fn v (I_fn v (m - 1)) (fun k hk y ↦ I_fn_mul_left v (m - 1) hk y)]
  rw [hT_fun, localConv_add_right v _ _ _ hT_fin]
  have h1 := heckeT_mul_I_fn v (m + 1) g
  rw [Nat.add_sub_cancel, localConv_S_fn v (I_fn v m) (fun k hk y ↦ I_fn_mul_left v m hk y)] at h1
  cases m with
  | zero =>
    simp only [↓reduceIte]
    have h0 : localConv v K_v (localSphericalHeckeT v) (fun _ ↦ 0) g = 0 := by
      simp [localConv]
    rw [h0, add_zero, h1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    ring
  | succ k =>
    have h_not0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hs_inv : s_v⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)⁻¹ :=
      (map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) _).symm
    simp only [h_not0, ↓reduceIte, Nat.add_sub_cancel]
    rw [localConv_smul_right, hs_inv, localConv_shift_apply v (New.uniformizer v)⁻¹]
    have h2 := heckeT_mul_I_fn v k (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)⁻¹ * g)
    rw [h1, h2]
    cases k with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ← hs_inv]
      ring
    | succ k' =>
      have hk'0 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
      simp only [hk'0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [localConv_S_fn v (I_fn v k') (fun u hu y ↦ I_fn_mul_left v k' hu y)]
      have hsq : s_v⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)⁻¹ * g) =
          s_v⁻¹ ^ 2 * g := by
        rw [← hs_inv, ← mul_assoc, ← sq]
      rw [hsq, ← hs_inv]
      ring

lemma localInertBaseFn_mul_J_fn {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m : ℕ) (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) (localInertBaseFn v) (J_fn v m) g =
      J_fn v (m + 1) g +
        if m = 0 then 0 else (v.q : ℂ) ^ 2 * J_fn v (m - 1)
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ 2 * g) := by
  let K_v := New.localIntGL (Fin 2) v
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  have hB_fin := localInertBaseFn_finite_cosets v
  have h_sum_step : ∀ (k : ℕ) (f : ℕ → GL (Fin 2) (New.LocField v) → ℂ) (x : GL (Fin 2) (New.LocField v)),
      localConv v K_v (localInertBaseFn v) (fun y ↦ ∑ j ∈ Finset.range k, f j y) x =
        ∑ j ∈ Finset.range k, localConv v K_v (localInertBaseFn v) (f j) x := by
    intro k f x
    induction k with
    | zero => simp [localConv]
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      rw [localConv_add_right v _ _ _ hB_fin, ih]
  change localConv v K_v (localInertBaseFn v)
      (fun y ↦ ∑ j ∈ Finset.range (m + 1), (-(v.q : ℂ)) ^ j * I_fn v (2 * (m - j)) (s_v⁻¹ ^ j * y)) g = _
  rw [h_sum_step]
  have h_term (j : ℕ) :
      localConv v K_v (localInertBaseFn v)
        (fun y ↦ (-(v.q : ℂ)) ^ j * I_fn v (2 * (m - j)) (s_v⁻¹ ^ j * y)) g =
      (-(v.q : ℂ)) ^ j *
        localConv v K_v (localInertBaseFn v) (I_fn v (2 * (m - j))) (s_v⁻¹ ^ j * g) := by
    rw [localConv_smul_right]
    congr 1
    have hs : s_v⁻¹ ^ j = Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j) := by
      rw [← map_inv, ← map_pow]
    rw [hs, localConv_shift_apply]
  simp_rw [h_term]
  rw [Finset.sum_range_succ]
  have h_last : localConv v K_v (localInertBaseFn v) (I_fn v (2 * (m - m))) (s_v⁻¹ ^ m * g) =
      I_fn v 2 (s_v⁻¹ ^ m * g) - (v.q : ℂ) * I_fn v 0 (s_v⁻¹ ^ (m + 1) * g) := by
    rw [Nat.sub_self, mul_zero, localInertBaseFn_mul_I_fn]
    have hpow : s_v⁻¹ * (s_v⁻¹ ^ m * g) = s_v⁻¹ ^ (m + 1) * g := by
      rw [pow_succ']; group
    rw [hpow]
  have h_early : ∀ j ∈ Finset.range m,
      (-(v.q : ℂ)) ^ j *
        localConv v K_v (localInertBaseFn v) (I_fn v (2 * (m - j))) (s_v⁻¹ ^ j * g) =
      (-(v.q : ℂ)) ^ j * I_fn v (2 * (m + 1 - j)) (s_v⁻¹ ^ j * g) +
        (-(v.q : ℂ)) ^ (j + 2) * I_fn v (2 * (m - 1 - j)) (s_v⁻¹ ^ (j + 2) * g) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hmul := localInertBaseFn_mul_I_fn v (2 * (m - j)) (s_v⁻¹ ^ j * g)
    rw [show 2 * (m - j) = 2 * (m - 1 - j) + 2 by omega] at hmul ⊢
    rw [hmul, mul_add]
    congr 1
    · congr 2; omega
    · have hpow : s_v⁻¹ ^ 2 * (s_v⁻¹ ^ j * g) = s_v⁻¹ ^ (j + 2) * g := by
        rw [← mul_assoc, ← pow_add, add_comm 2 j]
      have hq2 : (-(v.q : ℂ)) ^ j * (v.q : ℂ) ^ 2 = (-(v.q : ℂ)) ^ (j + 2) := by
        rw [pow_add]; ring
      rw [hpow, ← mul_assoc, hq2]
  rw [Finset.sum_congr rfl h_early, Finset.sum_add_distrib, h_last]
  have h_coeff : (-(v.q : ℂ)) ^ m * (I_fn v 2 (s_v⁻¹ ^ m * g) - (v.q : ℂ) * I_fn v 0 (s_v⁻¹ ^ (m + 1) * g)) =
      (-(v.q : ℂ)) ^ m * I_fn v (2 * (m + 1 - m)) (s_v⁻¹ ^ m * g) +
        (-(v.q : ℂ)) ^ (m + 1) * I_fn v (2 * (m + 1 - (m + 1))) (s_v⁻¹ ^ (m + 1) * g) := by
    simp only [Nat.sub_self, mul_zero, show m + 1 - m = 1 by omega, mul_one, pow_succ]
    ring
  rw [h_coeff]
  cases m with
  | zero =>
    simp only [↓reduceIte, add_zero, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [J_fn, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, s_v]
  | succ k =>
    have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hk0, ↓reduceIte, Nat.add_sub_cancel]
    have h_J_succ : J_fn v (k + 2) g =
        (∑ j ∈ Finset.range (k + 1), (-(v.q : ℂ)) ^ j * I_fn v (2 * (k + 2 - j)) (s_v⁻¹ ^ j * g)) +
        (-(v.q : ℂ)) ^ (k + 1) * I_fn v (2 * (k + 2 - (k + 1))) (s_v⁻¹ ^ (k + 1) * g) +
        (-(v.q : ℂ)) ^ (k + 2) * I_fn v (2 * (k + 2 - (k + 2))) (s_v⁻¹ ^ (k + 2) * g) := by
      simp only [J_fn, Finset.sum_range_succ]
      ring
    have h_J_prev : (v.q : ℂ) ^ 2 * J_fn v k (s_v⁻¹ ^ 2 * g) =
        ∑ j ∈ Finset.range (k + 1), (-(v.q : ℂ)) ^ (j + 2) *
          I_fn v (2 * (k - j)) (s_v⁻¹ ^ (j + 2) * g) := by
      simp only [J_fn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : s_v⁻¹ ^ j * (s_v⁻¹ ^ 2 * g) = s_v⁻¹ ^ (j + 2) * g := by
        rw [← mul_assoc, ← pow_add]
      have hq2 : (v.q : ℂ) ^ 2 * (-(v.q : ℂ)) ^ j = (-(v.q : ℂ)) ^ (j + 2) := by
        rw [pow_add]; ring
      rw [hpow, ← mul_assoc, hq2]
    rw [h_J_succ, h_J_prev]
    ring

noncomputable def inertHeckeCoeff (q : ℕ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => inertHeckeCoeff q n 0
  | n + 1, j + 1 => inertHeckeCoeff q n (j + 1) +
      if 2 * j < n then (q : ℂ) ^ 2 * inertHeckeCoeff q n j else 0

lemma inertHeckeCoeff_eq_zero_of_lt (q : ℕ) :
    ∀ n j : ℕ, n / 2 < j → inertHeckeCoeff q n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j => rfl
  | succ n ih =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      simp only [inertHeckeCoeff]
      have h1 : inertHeckeCoeff q n (j + 1) = 0 := ih (j + 1) (by omega)
      have h2 : ¬ 2 * j < n := by omega
      simp [h1, h2]

lemma localConvPow_rec_eq {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (B : GL (Fin 2) (New.LocField v) → ℂ)
    (hB_fin : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | B r.out ≠ 0}.Finite)
    (P : ℕ → GL (Fin 2) (New.LocField v) → ℂ)
    (s : GL (Fin 2) (New.LocField v)) (q : ℕ)
    (h0 : ∀ g, (if g ∈ New.localIntGL (Fin 2) v then (1 : ℂ) else 0) = P 0 g)
    (h_step : ∀ m g, localConv v (New.localIntGL (Fin 2) v) B (P m) g =
      P (m + 1) g + if m = 0 then 0 else (q : ℂ) ^ 2 * P (m - 1) (s * g))
    (h_shift : ∀ m j g, localConv v (New.localIntGL (Fin 2) v) B
      (fun y ↦ P m (s ^ j * y)) g = localConv v (New.localIntGL (Fin 2) v) B (P m) (s ^ j * g))
    (n : ℕ) (g : GL (Fin 2) (New.LocField v)) :
    localConvPow v (New.localIntGL (Fin 2) v) B n g =
      ∑ j ∈ Finset.range (n / 2 + 1),
        inertHeckeCoeff q n j * P (n - 2 * j) (s ^ j * g) := by
  let K_v := New.localIntGL (Fin 2) v
  induction n generalizing g with
  | zero =>
    simp [localConvPow, inertHeckeCoeff, h0]
  | succ n ih =>
    have ih_fun : localConvPow v K_v B n = fun x ↦
        ∑ j ∈ Finset.range (n / 2 + 1), inertHeckeCoeff q n j * P (n - 2 * j) (s ^ j * x) :=
      funext ih
    change localConv v K_v B (localConvPow v K_v B n) g = _
    rw [ih_fun]
    have h_sum_step : ∀ (k : ℕ) (f : ℕ → GL (Fin 2) (New.LocField v) → ℂ)
        (x : GL (Fin 2) (New.LocField v)),
        localConv v K_v B (fun y ↦ ∑ j ∈ Finset.range k, f j y) x =
          ∑ j ∈ Finset.range k, localConv v K_v B (f j) x := by
      intro k f x
      induction k with
      | zero => simp [localConv]
      | succ k ihk =>
        simp_rw [Finset.sum_range_succ]
        rw [localConv_add_right v _ _ _ hB_fin, ihk]
    rw [h_sum_step]
    have h_term (j : ℕ) :
        localConv v K_v B (fun y ↦ inertHeckeCoeff q n j * P (n - 2 * j) (s ^ j * y)) g =
        inertHeckeCoeff q n j * P (n - 2 * j + 1) (s ^ j * g) +
          (if 2 * j < n then
            (q : ℂ) ^ 2 * inertHeckeCoeff q n j * P (n - 2 * j - 1) (s ^ (j + 1) * g)
           else 0) := by
      rw [localConv_smul_right, h_shift, h_step]
      by_cases hj : 2 * j < n
      · have hne : n - 2 * j ≠ 0 := by omega
        have hpow : s * (s ^ j * g) = s ^ (j + 1) * g := by rw [pow_succ']; group
        simp [hj, hne, hpow]; ring
      · have h0' : n - 2 * j = 0 := by omega
        simp [hj, h0']
    rw [Finset.sum_congr rfl (fun j _ ↦ h_term j), Finset.sum_add_distrib]
    have h_split1 : (∑ j ∈ Finset.range (n / 2 + 1),
          inertHeckeCoeff q n j * P (n - 2 * j + 1) (s ^ j * g)) =
        inertHeckeCoeff q n 0 * P (n + 1 - 2 * 0) (s ^ 0 * g) +
        ∑ j ∈ Finset.range (n / 2), inertHeckeCoeff q n (j + 1) *
          P (n + 1 - 2 * (j + 1)) (s ^ (j + 1) * g) := by
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      congr 2; omega
    have h_split2 : (∑ j ∈ Finset.range (n / 2 + 1), if 2 * j < n then
          (q : ℂ) ^ 2 * inertHeckeCoeff q n j * P (n - 2 * j - 1) (s ^ (j + 1) * g) else 0) =
        ∑ j ∈ Finset.range ((n + 1) / 2),
          (if 2 * j < n then (q : ℂ) ^ 2 * inertHeckeCoeff q n j else 0) *
            P (n + 1 - 2 * (j + 1)) (s ^ (j + 1) * g) := by
      have h_sub : Finset.range ((n + 1) / 2) ⊆ Finset.range (n / 2 + 1) :=
        fun x hx ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))
      rw [← Finset.sum_subset h_sub fun j hj1 hj2 ↦ by
        simp only [Finset.mem_range] at hj1 hj2
        have hnot : ¬ 2 * j < n := by omega
        simp [hnot]]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      split_ifs with hlt
      · congr 2; omega
      · simp
    rw [h_split1, h_split2]
    symm
    rw [Finset.sum_range_succ']
    have h_rhs_split : (∑ j ∈ Finset.range ((n + 1) / 2),
          inertHeckeCoeff q (n + 1) (j + 1) * P (n + 1 - 2 * (j + 1)) (s ^ (j + 1) * g)) +
        inertHeckeCoeff q (n + 1) 0 * P (n + 1 - 2 * 0) (s ^ 0 * g) =
      inertHeckeCoeff q n 0 * P (n + 1 - 2 * 0) (s ^ 0 * g) +
        ((∑ j ∈ Finset.range ((n + 1) / 2), inertHeckeCoeff q n (j + 1) *
            P (n + 1 - 2 * (j + 1)) (s ^ (j + 1) * g)) +
          ∑ j ∈ Finset.range ((n + 1) / 2),
            (if 2 * j < n then (q : ℂ) ^ 2 * inertHeckeCoeff q n j else 0) *
              P (n + 1 - 2 * (j + 1)) (s ^ (j + 1) * g)) := by
      simp only [inertHeckeCoeff, add_mul]
      rw [Finset.sum_add_distrib]
      ring
    rw [h_rhs_split, add_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
    have h_ext : Finset.range (n / 2) ⊆ Finset.range ((n + 1) / 2) :=
      fun x hx ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))
    exact (Finset.sum_subset h_ext fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range] at hj1 hj2
      rw [inertHeckeCoeff_eq_zero_of_lt q n (j + 1) (by omega), zero_mul]).symm

lemma localConvPow_heckeT_eq {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (w : New.FinPlace (quadExtField F d)) (hinert : w.q = (w.below F).q ^ 2)
    (n : ℕ) (g : GL (Fin 2) (New.LocField w)) :
    localConvPow w (New.localIntGL (Fin 2) w) (localSphericalHeckeT w) n g =
      ∑ j ∈ Finset.range (n / 2 + 1),
        inertHeckeCoeff (w.below F).q n j *
          I_fn w (n - 2 * j) ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer w))⁻¹ ^ j * g) := by
  let K_w := New.localIntGL (Fin 2) w
  let s_w := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer w)
  have hT_fin : {r : GL (Fin 2) (New.LocField w) ⧸ K_w | localSphericalHeckeT w r.out ≠ 0}.Finite := by
    simpa [(heckeT_coset_cover_and_eq_I_fn w).1] using localConv_I_fn_finite_cosets w 1
  exact localConvPow_rec_eq w (localSphericalHeckeT w) hT_fin (I_fn w) s_w⁻¹ (w.below F).q
    (fun x ↦ (I_fn_zero_eq w x).symm)
    (fun m x ↦ by
      rw [heckeT_mul_I_fn]
      split_ifs with hm
      · rfl
      · rw [localConv_S_fn w (I_fn w (m - 1)) (fun u hu y ↦ I_fn_mul_left w (m - 1) hu y)]
        have hq : (w.q : ℂ) = ((w.below F).q : ℂ) ^ 2 := by exact_mod_cast hinert
        rw [hq])
    (fun m j x ↦ by
      have hs : s_w⁻¹ ^ j = Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer w)⁻¹ ^ j) := by
        rw [← map_inv, ← map_pow]
      rw [hs, localConv_shift_apply])
    n g

lemma localConvPow_inertBaseFn_eq {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (n : ℕ) (g : GL (Fin 2) (New.LocField v)) :
    localConvPow v (New.localIntGL (Fin 2) v) (localInertBaseFn v) n g =
      ∑ j ∈ Finset.range (n / 2 + 1),
        inertHeckeCoeff v.q n j *
          J_fn v (n - 2 * j) ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j) * g) := by
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  have hrec := localConvPow_rec_eq v (localInertBaseFn v) (localInertBaseFn_finite_cosets v)
    (J_fn v) (s_v⁻¹ ^ 2) v.q
    (fun x ↦ by simp [J_fn, I_fn_zero_eq])
    (fun m x ↦ localInertBaseFn_mul_J_fn v m x)
    (fun m j x ↦ by
      have hs : (s_v⁻¹ ^ 2) ^ j =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (((New.uniformizer v)⁻¹ ^ 2) ^ j) := by
        rw [← map_inv, ← map_pow, ← map_pow]
      rw [hs, localConv_shift_apply])
    n g
  refine hrec.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 2
  rw [← pow_mul]

end HeckeAlgebraReduction

end Lib.HilbertGalois.QBCI
