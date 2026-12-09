module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP23Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP19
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

lemma ell_doubleCoset_equiv {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hq₀ : Valued.v q₀ = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2)) :
    let E := New.LocField v
    let K_v := New.localIntGL (Fin 2) v
    let Z := ellCentSubgroup hirred
    let ϖ_v := New.uniformizer v
    Function.Bijective (fun d : ℕ ↦
      DoubleCoset.mk Z K_v (diagGL2 (1 : Eˣ) (ϖ_v ^ d))) := by
  intro E K_v Z ϖ_v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  have hk_le : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) ≤ 1 := by
    rcases he_ram with rfl | rfl <;> simp
  have hmem_Kv := (ell_Z_closed_and_maxCompact v he_ram hq₀ hp₀ hirred hnorm).2.2.2.2
  constructor
  · intro d₁ d₂ h
    obtain ⟨z, hz, k, hk, heq⟩ := DoubleCoset.eq.mp h
    obtain ⟨x, hx, rfl⟩ := hz
    have hk_int := (mem_intGL_iff_det_fin2 v k).mp hk
    have hzx : (ellToMatGL hirred x hx)⁻¹ ∈ Z := Z.inv_mem ⟨x, hx, rfl⟩
    obtain ⟨x_inv, hx_inv, hx_inv_eq⟩ := hzx
    have hle1 : Valued.v (ellNm x) ≤ 1 := by
      refine p23_norm_le_one_of_eq v he_ram hirred hnorm x hx k⁻¹ (K_v.inv_mem hk) d₁ d₂ ?_
      calc ellToMatGL hirred x hx * diagGL2 1 (ϖ_v ^ d₁)
          = (ellToMatGL hirred x hx * diagGL2 1 (ϖ_v ^ d₁) * k) * k⁻¹ := by group
        _ = diagGL2 1 (ϖ_v ^ d₂) * k⁻¹ := by rw [heq]
    have hle2 : Valued.v (ellNm x_inv) ≤ 1 := by
      refine p23_norm_le_one_of_eq v he_ram hirred hnorm x_inv hx_inv k hk d₂ d₁ ?_
      calc (ellToMatGL hirred x_inv hx_inv) * diagGL2 1 (ϖ_v ^ d₂)
          = (ellToMatGL hirred x hx)⁻¹ * (ellToMatGL hirred x hx * diagGL2 1 (ϖ_v ^ d₁) * k) := by
            rw [← hx_inv_eq, heq]
        _ = diagGL2 1 (ϖ_v ^ d₁) * k := by group
    have hinv_det : (ellNm x_inv) = (ellNm x)⁻¹ := by
      have h1 : (ellToMatGL hirred x_inv hx_inv).1.det = ((ellToMatGL hirred x hx)⁻¹).1.det := by
        rw [← hx_inv_eq]
      rw [show (ellToMatGL hirred x_inv hx_inv).1.det = ellNm x_inv from ellToMat_det x_inv,
        det_val_inv_GL,
        show (ellToMatGL hirred x hx).1.det = ellNm x from ellToMat_det x] at h1
      exact h1
    rw [hinv_det, map_inv₀] at hle2
    have hge1 : 1 ≤ Valued.v (ellNm x) :=
      (inv_le_one₀ (Valued.v.pos_iff.mpr (ellNm_ne_zero hirred hx))).mp hle2
    have hnm1 : Valued.v (ellNm x) = 1 := le_antisymm hle1 hge1
    have hdet_eq := congrArg (fun M : GL (Fin 2) E ↦ Valued.v M.1.det) heq
    have hdiag_v (m : ℕ) : Valued.v (diagGL2 (1 : Eˣ) (ϖ_v ^ m)).1.det = WithZero.exp (-(m : ℤ)) := by
      rw [diagGL2_val, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, Units.val_one, one_mul,
        Units.val_pow_eq_pow_val, map_pow, hϖ_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
      congr 1; ring
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
      show (ellToMatGL hirred x hx).1.det = ellNm x from ellToMat_det x, hnm1, one_mul,
      hk_int.2, mul_one, hdiag_v d₁, hdiag_v d₂, WithZero.exp_inj] at hdet_eq
    omega
  · intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    let toEll := p23_toEll v p₀ q₀
    obtain ⟨w₀, hw₀_ne, hw₀_max⟩ := p23_max_ell_vec v he_ram hirred hnorm g
    let x₀ := toEll g w₀
    have hx₀ : x₀ ≠ 0 := p23_toEll_ne v p₀ q₀ hw₀_ne
    let z₀ : GL (Fin 2) E := ellToMatGL hirred x₀ hx₀
    let g' : GL (Fin 2) E := z₀⁻¹ * g
    have hg'_ell (w : Fin 2 → New.LocInt v) :
        toEll g' w = (⟨(z₀⁻¹).1 0 0, (z₀⁻¹).1 1 0⟩ : EllAlg p₀ q₀) * toEll g w := by
      obtain ⟨y, hy, hy_eq⟩ := Z.inv_mem ⟨x₀, hx₀, rfl⟩
      have hvec : g'.1 *ᵥ (fun i ↦ (w i : E)) = (ellToMat p₀ q₀ y) *ᵥ (g.1 *ᵥ (fun i ↦ (w i : E))) := by
        change (z₀⁻¹ * g).1 *ᵥ _ = _
        rw [hy_eq, Units.val_mul, Matrix.mulVec_mulVec]; rfl
      have h1 : ellToMat p₀ q₀ y *ᵥ ![ (toEll g w).re, (toEll g w).im ] =
          ![ (y * toEll g w).re, (y * toEll g w).im ] := ellToMat_mulVec y (toEll g w)
      have hy_pair : (⟨(z₀⁻¹).1 0 0, (z₀⁻¹).1 1 0⟩ : EllAlg p₀ q₀) = y := by rw [hy_eq]; rfl
      rw [hy_pair]
      have hgv : (g.1 *ᵥ (fun i ↦ (w i : E))) = ![(toEll g w).re, (toEll g w).im] := by
        refine funext fun i ↦ ?_
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rfl
        · obtain rfl := Fin.eq_zero i'; rfl
      refine EllAlg.ext ?_ ?_
      · rw [show (toEll g' w).re = (g'.1 *ᵥ (fun i ↦ (w i : E))) 0 from rfl, hvec, hgv, h1]; rfl
      · rw [show (toEll g' w).im = (g'.1 *ᵥ (fun i ↦ (w i : E))) 1 from rfl, hvec, hgv, h1]; rfl
    have hg'_le1 (w : Fin 2 → New.LocInt v) :
        Valued.v (toEll g' w).re ≤ 1 ∧ Valued.v (toEll g' w).im ≤ 1 := by
      rcases eq_or_ne w 0 with rfl | hw
      · simp [toEll, p23_toEll]
        rw [show (fun i : Fin 2 ↦ (0 : E)) = 0 from rfl, Matrix.mulVec_zero]; simp
      · have hy_nm : Valued.v (ellNm (⟨(z₀⁻¹).1 0 0, (z₀⁻¹).1 1 0⟩ : EllAlg p₀ q₀)) =
            (Valued.v (ellNm x₀))⁻¹ := by
          obtain ⟨y, hy, hy_eq⟩ := Z.inv_mem ⟨x₀, hx₀, rfl⟩
          have hy_pair : (⟨(z₀⁻¹).1 0 0, (z₀⁻¹).1 1 0⟩ : EllAlg p₀ q₀) = y := by rw [hy_eq]; rfl
          rw [hy_pair, ← ellToMat_det y, show ellToMat p₀ q₀ y = (z₀⁻¹).1 from congrArg Units.val hy_eq.symm,
            det_val_inv_GL, map_inv₀, show z₀.1.det = ellNm x₀ from ellToMat_det x₀]
        have hnm_le1 : Valued.v (ellNm (toEll g' w)) ≤ 1 := by
          rw [hg'_ell, ellNm_mul, map_mul, hy_nm]
          exact inv_mul_le_one_of_le₀ (hw₀_max w hw) zero_le
        rw [hnorm] at hnm_le1
        refine ⟨le_of_sq_le_withZero (le_trans (le_max_left _ _) hnm_le1), ?_⟩
        have him_k := le_trans (le_max_right _ _) hnm_le1
        rcases he_ram with rfl | rfl
        · simp only [↓reduceIte, one_mul] at him_k
          exact le_of_sq_le_withZero him_k
        · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at him_k
          rcases eq_or_ne (Valued.v (toEll g' w).im) 0 with h0 | hne0
          · rw [h0]; exact zero_le
          · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
            rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
              ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, ← WithZero.exp_zero,
              WithZero.exp_le_exp] at him_k
            rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
              ← WithZero.exp_zero, WithZero.exp_le_exp]
            omega
    have hg'_w0 : g'.1 *ᵥ (fun i ↦ (w₀ i : E)) = ![1, 0] := by
      have hx_vec : g.1 *ᵥ (fun i ↦ (w₀ i : E)) = z₀.1 *ᵥ ![1, 0] := by
        refine funext fun i ↦ ?_
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simp [z₀, x₀, toEll, p23_toEll, ellToMatGL, ellToMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · obtain rfl := Fin.eq_zero i'
          simp [z₀, x₀, toEll, p23_toEll, ellToMatGL, ellToMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc g'.1 *ᵥ (fun i ↦ (w₀ i : E)) = (z₀⁻¹).1 *ᵥ (g.1 *ᵥ (fun i ↦ (w₀ i : E))) := by
            change (z₀⁻¹ * g).1 *ᵥ _ = _; rw [Units.val_mul, Matrix.mulVec_mulVec]
        _ = (z₀⁻¹ * z₀).1 *ᵥ ![1, 0] := by rw [hx_vec, Units.val_mul, Matrix.mulVec_mulVec]
        _ = ![1, 0] := by simp
    obtain ⟨d, w₁, hw₁_ne, hw₁_v, hw_im_le⟩ :=
      p23_find_im_min v g' (fun w ↦ (hg'_le1 w).2)
    let r : New.LocInt v := ⟨(g'.1 *ᵥ (fun i ↦ (w₁ i : E))) 0, (hg'_le1 w₁).1⟩
    let w₂ : Fin 2 → New.LocInt v := w₁ - r • w₀
    have hg'_w₂ : g'.1 *ᵥ (fun i ↦ (w₂ i : E)) = ![0, (g'.1 *ᵥ (fun i ↦ (w₁ i : E))) 1] := by
      have hw2E : (fun i ↦ (w₂ i : E)) = (fun i ↦ (w₁ i : E)) - r.1 • (fun i ↦ (w₀ i : E)) := by
        ext i; simp [w₂]
      rw [hw2E, Matrix.mulVec_sub, Matrix.mulVec_smul, hg'_w0]
      ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp [r]
      · obtain rfl := Fin.eq_zero i'; simp
    let y₁ : E := (g'.1 *ᵥ (fun i ↦ (w₁ i : E))) 1
    let u₁ : E := y₁ * ϖ_v.1 ^ (-((d : ℤ)))
    have hu₁_v : Valued.v u₁ = 1 := by
      rw [map_mul, map_zpow₀, hϖ_v, hw₁_v, ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add,
        show -(d : ℤ) + -(d : ℤ) * -1 = 0 by ring, WithZero.exp_zero]
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hw₁_ne (by
      have h : y₁ = u₁ * ϖ_v.1 ^ (d : ℤ) := by
        simp only [u₁, mul_assoc, ← zpow_add₀ ϖ_v.ne_zero, neg_add_cancel, zpow_zero, mul_one]
      change y₁ = 0
      rw [h, h0, zero_mul])
    let k : GL (Fin 2) E := (diagGL2 1 (ϖ_v ^ d))⁻¹ * g'
    have hk_in : k ∈ K_v := by
      change k ∈ New.localIntGL (Fin 2) v
      rw [mem_intGL_iff_det_fin2]
      have hk_entries (i j : Fin 2) : Valued.v (k i j) ≤ 1 := by
        let ej : Fin 2 → New.LocInt v := Pi.single j 1
        have hej0 : (g'.1 *ᵥ (fun i ↦ (ej i : E))) 0 = g' 0 j := by
          simp [ej, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases j <;> simp
        have hej1 : (g'.1 *ᵥ (fun i ↦ (ej i : E))) 1 = g' 1 j := by
          simp [ej, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases j <;> simp
        have hinv_d : ((diagGL2 (1 : Eˣ) (ϖ_v ^ d))⁻¹).1 =
            Matrix.diagonal ![1, ϖ_v.1 ^ (-((d : ℤ)))] := by
          have h_inv_unit : (ϖ_v ^ d)⁻¹ = ϖ_v ^ (-((d : ℤ))) := by rw [← zpow_natCast, ← zpow_neg]
          rw [diagGL2_inv, inv_one, h_inv_unit]
          ext a b; fin_cases a <;> fin_cases b <;> simp [diagGL2_val]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · have hk0j : k 0 j = g' 0 j := by
            change ((diagGL2 (1 : Eˣ) (ϖ_v ^ d))⁻¹ * g').1 0 j = g' 0 j
            rw [Units.val_mul, hinv_d, Matrix.mul_apply, Fin.sum_univ_two]; simp
          rw [hk0j, ← hej0]; exact (hg'_le1 ej).1
        · obtain rfl := Fin.eq_zero i'
          have hk1j : k 1 j = ϖ_v.1 ^ (-((d : ℤ))) * g' 1 j := by
            change ((diagGL2 (1 : Eˣ) (ϖ_v ^ d))⁻¹ * g').1 1 j = _
            rw [Units.val_mul, hinv_d, Matrix.mul_apply, Fin.sum_univ_two]; simp
          rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, hk1j, ← hej1, map_mul, map_zpow₀, hϖ_v,
            ← WithZero.exp_zsmul, smul_eq_mul,
            show (-((d : ℤ)) * -1) = (d : ℤ) by ring]
          calc WithZero.exp (d : ℤ) * Valued.v ((g'.1 *ᵥ (fun i ↦ (ej i : E))) 1)
              ≤ WithZero.exp (d : ℤ) * WithZero.exp (-(d : ℤ)) :=
                mul_le_mul_of_nonneg_left (hw_im_le ej) zero_le
            _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
      have hk_inv_entries (i j : Fin 2) : Valued.v ((k⁻¹) i j) ≤ 1 := by
        have hkinv : k⁻¹ = g'⁻¹ * diagGL2 1 (ϖ_v ^ d) := by dsimp only [k]; group
        have hcol0 : (k⁻¹).1 *ᵥ ![1, 0] = fun i ↦ (w₀ i : E) := by
          rw [hkinv, Units.val_mul, ← Matrix.mulVec_mulVec]
          calc (g'⁻¹).1 *ᵥ ((diagGL2 (1 : Eˣ) (ϖ_v ^ d)).1 *ᵥ ![1, 0])
              = (g'⁻¹).1 *ᵥ ![1, 0] := by
                congr 1; ext a; fin_cases a <;> simp [diagGL2_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            _ = (g'⁻¹).1 *ᵥ (g'.1 *ᵥ (fun i ↦ (w₀ i : E))) := by rw [hg'_w0]
            _ = fun i ↦ (w₀ i : E) := by rw [Matrix.mulVec_mulVec]; simp
        have hcol1 : (k⁻¹).1 *ᵥ ![0, 1] = fun i ↦ u₁⁻¹ * (w₂ i : E) := by
          rw [hkinv, Units.val_mul, ← Matrix.mulVec_mulVec]
          have hvec1 : (diagGL2 (1 : Eˣ) (ϖ_v ^ d)).1 *ᵥ ![0, 1] =
              u₁⁻¹ • (g'.1 *ᵥ (fun i ↦ (w₂ i : E))) := by
            rw [hg'_w₂]
            refine funext fun a ↦ ?_
            rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
            · simp [diagGL2_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            · obtain rfl := Fin.eq_zero a'
              rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
              simp only [diagGL2_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
                Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, mul_one, zero_add,
                Units.val_pow_eq_pow_val, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one,
                Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, one_ne_zero,
                not_false_eq_true]
              rw [show (ϖ_v.1 : E) ^ d = ϖ_v.1 ^ (d : ℤ) from (zpow_natCast _ _).symm]
              calc ϖ_v.1 ^ (d : ℤ) = u₁⁻¹ * (u₁ * ϖ_v.1 ^ (d : ℤ)) := by
                    rw [← mul_assoc, inv_mul_cancel₀ hu₁_ne, one_mul]
                _ = u₁⁻¹ * (g'.1 *ᵥ (fun i ↦ (w₁ i : E))) 1 := by
                    dsimp only [u₁, y₁]
                    rw [mul_assoc, ← zpow_add₀ ϖ_v.ne_zero, neg_add_cancel, zpow_zero, mul_one]
                _ = u₁⁻¹ * (g' 1 0 * (w₁ 0 : E) + g' 1 1 * (w₁ 1 : E)) := by
                    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [hvec1, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          ext a; simp [smul_eq_mul]
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · have heq : (k⁻¹) i 0 = (w₀ i : E) := by
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hcol0 i
          rw [heq]; exact (w₀ i).2
        · obtain rfl := Fin.eq_zero j'
          have heq : (k⁻¹) i 1 = u₁⁻¹ * (w₂ i : E) := by
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hcol1 i
          rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, heq, map_mul, map_inv₀, hu₁_v, inv_one, one_mul]
          exact (w₂ i).2
      have hdet_le : Valued.v k.1.det ≤ 1 := by
        simp only [Matrix.det_fin_two]
        exact Valued.v.map_sub_le
          (by rw [map_mul]; exact mul_le_one' (hk_entries 0 0) (hk_entries 1 1))
          (by rw [map_mul]; exact mul_le_one' (hk_entries 0 1) (hk_entries 1 0))
      have hdet_inv_le : Valued.v (k⁻¹).1.det ≤ 1 := by
        simp only [Matrix.det_fin_two]
        exact Valued.v.map_sub_le
          (by rw [map_mul]; exact mul_le_one' (hk_inv_entries 0 0) (hk_inv_entries 1 1))
          (by rw [map_mul]; exact mul_le_one' (hk_inv_entries 0 1) (hk_inv_entries 1 0))
      rw [det_val_inv_GL, map_inv₀] at hdet_inv_le
      have hdet_ge : 1 ≤ Valued.v k.1.det :=
        (inv_le_one₀ (Valued.v.pos_iff.mpr k.det.ne_zero)).mp hdet_inv_le
      exact ⟨hk_entries, le_antisymm hdet_le hdet_ge⟩
    refine ⟨d, DoubleCoset.eq.mpr ⟨z₀, ⟨x₀, hx₀, rfl⟩, k, hk_in, ?_⟩⟩
    show g = z₀ * diagGL2 1 (ϖ_v ^ d) * k
    dsimp only [k, g']
    group

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
