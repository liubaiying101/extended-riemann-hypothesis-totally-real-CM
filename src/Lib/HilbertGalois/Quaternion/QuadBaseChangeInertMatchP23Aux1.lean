module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP21
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma p23_norm_le_one_of_eq {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2))
    (x : EllAlg p₀ q₀) (hx : x ≠ 0) (k : GL (Fin 2) (New.LocField v))
    (hk : k ∈ New.localIntGL (Fin 2) v) (d₁ d₂ : ℕ)
    (hm : ellToMatGL hirred x hx * diagGL2 (1 : (New.LocField v)ˣ) (New.uniformizer v ^ d₁) =
      diagGL2 (1 : (New.LocField v)ˣ) (New.uniformizer v ^ d₂) * k) :
    Valued.v (ellNm x) ≤ 1 := by
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  have hk_le : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) ≤ 1 := by
    rcases he_ram with rfl | rfl <;> simp
  have hk_int := (mem_intGL_iff_det_fin2 v k).mp hk
  have hcol := congrArg (fun M : GL (Fin 2) (New.LocField v) ↦ M.1 *ᵥ ![1, 0]) hm
  have hL0 : ((ellToMatGL hirred x hx * diagGL2 1 (ϖ_v ^ d₁)).1 *ᵥ ![1, 0]) 0 = x.re := by
    simp [ellToMatGL, ellToMat, diagGL2_val, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hL1 : ((ellToMatGL hirred x hx * diagGL2 1 (ϖ_v ^ d₁)).1 *ᵥ ![1, 0]) 1 = x.im := by
    simp [ellToMatGL, ellToMat, diagGL2_val, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hR0 : ((diagGL2 1 (ϖ_v ^ d₂) * k).1 *ᵥ ![1, 0]) 0 = k.1 0 0 := by
    simp [diagGL2_val, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  have hR1 : ((diagGL2 1 (ϖ_v ^ d₂) * k).1 *ᵥ ![1, 0]) 1 = ϖ_v.1 ^ d₂ * k.1 1 0 := by
    simp [diagGL2_val, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  have hre : Valued.v x.re ≤ 1 := by
    rw [← hL0, hcol, hR0]; exact hk_int.1 0 0
  have him : Valued.v x.im ≤ 1 := by
    rw [← hL1, hcol, hR1, map_mul, map_pow, hϖ_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
    exact mul_le_one' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) (hk_int.1 1 0)
  rw [hnorm]
  exact max_le (by rw [sq]; exact mul_le_one' hre hre)
    (mul_le_one' hk_le (by rw [sq]; exact mul_le_one' him him))

lemma p23_mat_entries_bdd {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    ∃ N : ℤ, ∀ i j : Fin 2, Valued.v (g i j) ≤ WithZero.exp N := by
  let f (i j : Fin 2) : ℤ :=
    if g i j = 0 then 0 else (Valued.v (g i j)).log
  let N : ℤ := max (max (f 0 0) (f 0 1)) (max (f 1 0) (f 1 1))
  refine ⟨N, fun i j ↦ ?_⟩
  rcases eq_or_ne (g i j) 0 with h0 | hne
  · rw [h0, map_zero]; exact zero_le
  · obtain ⟨e, he⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hne)
    have hle : Multiplicative.toAdd e ≤ N := by
      have hf : f i j = Multiplicative.toAdd e := by
        simp only [f, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← he,
          show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
          WithZero.log_exp]
      rw [← hf]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
        rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
    rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
      WithZero.exp_le_exp]
    exact hle

def p23_toEll {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (p₀ q₀ : New.LocField v) (M : GL (Fin 2) (New.LocField v))
    (w : Fin 2 → New.LocInt v) : EllAlg p₀ q₀ :=
  ⟨(M.1 *ᵥ (fun i ↦ (w i : New.LocField v))) 0, (M.1 *ᵥ (fun i ↦ (w i : New.LocField v))) 1⟩

lemma p23_toEll_ne {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (p₀ q₀ : New.LocField v) {M : GL (Fin 2) (New.LocField v)}
    {w : Fin 2 → New.LocInt v} (hw : w ≠ 0) :
    p23_toEll v p₀ q₀ M w ≠ 0 := by
  intro h0
  have hv0 : M.1 *ᵥ (fun i ↦ (w i : New.LocField v)) = 0 := by
    refine funext fun i ↦ ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact congrArg EllAlg.re h0
    · obtain rfl := Fin.eq_zero i'; exact congrArg EllAlg.im h0
  have hwE : (fun i ↦ (w i : New.LocField v)) = 0 := by
    calc (fun i ↦ (w i : New.LocField v)) = (M⁻¹).1 *ᵥ (M.1 *ᵥ (fun i ↦ (w i : New.LocField v))) := by
          rw [Matrix.mulVec_mulVec]; simp
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]
  exact hw (funext fun i ↦ Subtype.ext (congrFun hwE i))

lemma p23_max_ell_vec {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2))
    (g : GL (Fin 2) (New.LocField v)) :
    ∃ w₀ : Fin 2 → New.LocInt v, w₀ ≠ 0 ∧
      ∀ w : Fin 2 → New.LocInt v, w ≠ 0 →
        Valued.v (ellNm (p23_toEll v p₀ q₀ g w)) ≤ Valued.v (ellNm (p23_toEll v p₀ q₀ g w₀)) := by
  have hk_le : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) ≤ 1 := by
    rcases he_ram with rfl | rfl <;> simp
  obtain ⟨N, hN⟩ := p23_mat_entries_bdd v g
  have h_ell_ub (w : Fin 2 → New.LocInt v) (hw : w ≠ 0) :
      (Valued.v (ellNm (p23_toEll v p₀ q₀ g w))).log ≤ 2 * N := by
    have hv0 : Valued.v ((g.1 *ᵥ (fun i ↦ (w i : New.LocField v))) 0) ≤ WithZero.exp N := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact Valued.v.map_add_le
        (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (w 0).2 |>.trans (hN 0 0))
        (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (w 1).2 |>.trans (hN 0 1))
    have hv1 : Valued.v ((g.1 *ᵥ (fun i ↦ (w i : New.LocField v))) 1) ≤ WithZero.exp N := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact Valued.v.map_add_le
        (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (w 0).2 |>.trans (hN 1 0))
        (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (w 1).2 |>.trans (hN 1 1))
    have hnm_le : Valued.v (ellNm (p23_toEll v p₀ q₀ g w)) ≤ WithZero.exp (2 * N) := by
      rw [hnorm]
      refine max_le ?_ ?_
      · calc Valued.v (p23_toEll v p₀ q₀ g w).re ^ 2 ≤ WithZero.exp N ^ 2 := by
              rw [sq, sq]; exact mul_le_mul hv0 hv0 zero_le zero_le
          _ = WithZero.exp (2 * N) := by rw [← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1
      · calc (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) *
              Valued.v (p23_toEll v p₀ q₀ g w).im ^ 2
            ≤ 1 * WithZero.exp N ^ 2 :=
              mul_le_mul hk_le (by rw [sq, sq]; exact mul_le_mul hv1 hv1 zero_le zero_le) zero_le zero_le
          _ = WithZero.exp (2 * N) := by rw [one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1
    have hnm_ne : Valued.v (ellNm (p23_toEll v p₀ q₀ g w)) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (ellNm_ne_zero hirred (p23_toEll_ne v p₀ q₀ hw))
    obtain ⟨e, he⟩ := WithZero.ne_zero_iff_exists.mp hnm_ne
    rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
      WithZero.exp_le_exp] at hnm_le
    rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
      WithZero.log_exp]
    exact hnm_le
  let P_max (t : ℕ) : Prop :=
    ∃ w : Fin 2 → New.LocInt v, w ≠ 0 ∧ (Valued.v (ellNm (p23_toEll v p₀ q₀ g w))).log = 2 * N - t
  have hex_max : ∃ t, P_max t := by
    let w0 : Fin 2 → New.LocInt v := ![1, 0]
    have hw0 : w0 ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hle := h_ell_ub w0 hw0
    refine ⟨(2 * N - (Valued.v (ellNm (p23_toEll v p₀ q₀ g w0))).log).natAbs, w0, hw0, by omega⟩
  classical
  obtain ⟨w₀, hw₀_ne, hw₀_log⟩ := Nat.find_spec hex_max
  refine ⟨w₀, hw₀_ne, fun w hw ↦ ?_⟩
  have hle := h_ell_ub w hw
  let t_w : ℕ := (2 * N - (Valued.v (ellNm (p23_toEll v p₀ q₀ g w))).log).natAbs
  have ht_w : P_max t_w := ⟨w, hw, by omega⟩
  have hmin := Nat.find_min' hex_max ht_w
  have hlog_le : (Valued.v (ellNm (p23_toEll v p₀ q₀ g w))).log ≤
      (Valued.v (ellNm (p23_toEll v p₀ q₀ g w₀))).log := by omega
  have h1 : Valued.v (ellNm (p23_toEll v p₀ q₀ g w)) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr (ellNm_ne_zero hirred (p23_toEll_ne v p₀ q₀ hw))
  have h2 : Valued.v (ellNm (p23_toEll v p₀ q₀ g w₀)) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr (ellNm_ne_zero hirred (p23_toEll_ne v p₀ q₀ hw₀_ne))
  obtain ⟨e1, he1⟩ := WithZero.ne_zero_iff_exists.mp h1
  obtain ⟨e2, he2⟩ := WithZero.ne_zero_iff_exists.mp h2
  rw [← he1, ← he2,
    show (e1 : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e1) from rfl,
    show (e2 : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e2) from rfl,
    WithZero.log_exp, WithZero.log_exp] at hlog_le
  rw [← he1, ← he2,
    show (e1 : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e1) from rfl,
    show (e2 : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e2) from rfl,
    WithZero.exp_le_exp]
  exact hlog_le

lemma p23_find_im_min {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g' : GL (Fin 2) (New.LocField v))
    (hg'_le1 : ∀ w : Fin 2 → New.LocInt v, Valued.v ((g'.1 *ᵥ (fun i ↦ (w i : New.LocField v))) 1) ≤ 1) :
    ∃ (d : ℕ) (w₁ : Fin 2 → New.LocInt v),
      (g'.1 *ᵥ (fun i ↦ (w₁ i : New.LocField v))) 1 ≠ 0 ∧
      Valued.v ((g'.1 *ᵥ (fun i ↦ (w₁ i : New.LocField v))) 1) = WithZero.exp (-(d : ℤ)) ∧
      ∀ w : Fin 2 → New.LocInt v,
        Valued.v ((g'.1 *ᵥ (fun i ↦ (w i : New.LocField v))) 1) ≤ WithZero.exp (-(d : ℤ)) := by
  let E := New.LocField v
  let P_im (d : ℕ) : Prop :=
    ∃ w : Fin 2 → New.LocInt v, (g'.1 *ᵥ (fun i ↦ (w i : E))) 1 ≠ 0 ∧
      Valued.v ((g'.1 *ᵥ (fun i ↦ (w i : E))) 1) = WithZero.exp (-(d : ℤ))
  have hex_im : ∃ d, P_im d := by
    have hne_both : (g'.1 *ᵥ (fun i ↦ ((![1, 0] : Fin 2 → New.LocInt v) i : E))) 1 ≠ 0 ∨
        (g'.1 *ᵥ (fun i ↦ ((![0, 1] : Fin 2 → New.LocInt v) i : E))) 1 ≠ 0 := by
      by_contra h0; push Not at h0
      have h10 : g' 1 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.1
      have h11 : g' 1 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.2
      exact g'.det.ne_zero (by change g'.1.det = 0; simp [Matrix.det_fin_two, h10, h11])
    obtain ⟨w1, hw1⟩ : ∃ w : Fin 2 → New.LocInt v, (g'.1 *ᵥ (fun i ↦ (w i : E))) 1 ≠ 0 :=
      hne_both.elim (fun h ↦ ⟨![1, 0], h⟩) (fun h ↦ ⟨![0, 1], h⟩)
    have hv_le : Valued.v ((g'.1 *ᵥ (fun i ↦ (w1 i : E))) 1) ≤ 1 := hg'_le1 w1
    have hv_ne : Valued.v ((g'.1 *ᵥ (fun i ↦ (w1 i : E))) 1) ≠ 0 := Valued.v.ne_zero_iff.mpr hw1
    obtain ⟨e, he⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
    have he_le : Multiplicative.toAdd e ≤ 0 := by
      rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
        ← WithZero.exp_zero, WithZero.exp_le_exp] at hv_le
      exact hv_le
    refine ⟨(-Multiplicative.toAdd e).toNat, w1, hw1, ?_⟩
    rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
      WithZero.exp_inj]
    omega
  let d : ℕ := Nat.find hex_im
  obtain ⟨w₁, hw₁_ne, hw₁_v⟩ := Nat.find_spec hex_im
  refine ⟨d, w₁, hw₁_ne, hw₁_v, fun w ↦ ?_⟩
  rcases eq_or_ne ((g'.1 *ᵥ (fun i ↦ (w i : E))) 1) 0 with h0 | hne
  · rw [h0, map_zero]; exact zero_le
  · have hv_le : Valued.v ((g'.1 *ᵥ (fun i ↦ (w i : E))) 1) ≤ 1 := hg'_le1 w
    obtain ⟨e, he⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hne)
    have he_le : Multiplicative.toAdd e ≤ 0 := by
      rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
        ← WithZero.exp_zero, WithZero.exp_le_exp] at hv_le
      exact hv_le
    let dw : ℕ := (-Multiplicative.toAdd e).toNat
    have hdw : P_im dw := ⟨w, hne, by
      rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
        WithZero.exp_inj]; omega⟩
    have hmin := Nat.find_min' hex_im hdw
    rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
      WithZero.exp_le_exp]
    omega

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
