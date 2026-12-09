module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP24
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma treeVert_eq_mk (v₀ : New.FinPlace F) {r : ℕ} {a b : New.LocInt v₀}
    (hab : Valued.v ((a : New.LocField v₀) - (b : New.LocField v₀)) ≤ WithZero.exp (-(r : ℤ))) :
    (QuotientGroup.mk (treeVert v₀ (r : ℤ) (a : New.LocField v₀)) :
      GL (Fin 2) (New.LocField v₀) ⧸ K_tree v₀) =
      QuotientGroup.mk (treeVert v₀ (r : ℤ) (b : New.LocField v₀)) := by
  have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  rw [QuotientGroup.eq]
  refine Subgroup.mem_sup_right (mem_localIntGL_of_entries v₀ ?_ ?_ ?_ ?_ ?_)
  · rw [Units.val_mul, treeVert_inv]
    simp only [treeVert, gl_mk''_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero]
    rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero]
    simp only [map_one, le_refl]
  · rw [Units.val_mul, treeVert_inv]
    simp only [treeVert, gl_mk''_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    rw [show (New.uniformizer v₀ : New.LocField v₀) ^ (-(r : ℤ)) * -(b : New.LocField v₀) +
        (New.uniformizer v₀ : New.LocField v₀) ^ (-(r : ℤ)) * (a : New.LocField v₀) =
      (New.uniformizer v₀ : New.LocField v₀) ^ (-(r : ℤ)) * ((a : New.LocField v₀) - (b : New.LocField v₀)) by ring,
      map_mul, v_varpi_zpow, neg_neg]
    calc WithZero.exp (r : ℤ) * Valued.v ((a : New.LocField v₀) - (b : New.LocField v₀))
        ≤ WithZero.exp (r : ℤ) * WithZero.exp (-(r : ℤ)) := mul_le_mul_of_nonneg_left hab zero_le
      _ = 1 := by rw [← WithZero.exp_add]; simp
  · rw [Units.val_mul, treeVert_inv]; simp [treeVert, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Units.val_mul, treeVert_inv]; simp [treeVert, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    change Valued.v ((treeVert v₀ (r : ℤ) (a : New.LocField v₀)).det : New.LocField v₀)⁻¹ *
      Valued.v ((treeVert v₀ (r : ℤ) (b : New.LocField v₀)).det : New.LocField v₀) = 1
    simp only [treeVert, gl_mk''_val, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero, sub_zero, map_inv₀]
    exact inv_mul_cancel₀ (Valued.v.zero_iff.not.mpr (zpow_ne_zero _ hϖ_ne))

omit [IsTotallyReal F] in
lemma treeVert_inj (v₀ : New.FinPlace F) :
    Function.Injective (fun p : Σ r : ℕ, New.LocInt v₀ ⧸ locIntPowAdd v₀ r ↦
      (QuotientGroup.mk (treeVert v₀ (p.1 : ℤ)
        ((Quotient.out p.2 : New.LocInt v₀) : New.LocField v₀)) :
        GL (Fin 2) (New.LocField v₀) ⧸ K_tree v₀)) := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ h
  rw [QuotientGroup.eq] at h
  obtain ⟨c, hc⟩ := (K_tree_mem_iff v₀ _).mp h
  let k := Matrix.GeneralLinearGroup.scalar (Fin 2) c *
    ((treeVert v₀ (r₁ : ℤ) ((Quotient.out x₁ : R) : K))⁻¹ *
      treeVert v₀ (r₂ : ℤ) ((Quotient.out x₂ : R) : K))
  have hk_mem : k ∈ New.localIntGL (Fin 2) v₀ := hc
  have hk_mat : k.1 = !![c.1 * ϖ ^ ((r₂ : ℤ) - (r₁ : ℤ)),
      c.1 * ϖ ^ (-(r₁ : ℤ)) * (((Quotient.out x₁ : R) : K) - ((Quotient.out x₂ : R) : K)); 0, c.1] := by
    rw [scalar_gl_mul_eq, Units.val_mul, treeVert_inv]
    refine mat_fin2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.smul_apply, smul_eq_mul, treeVert, gl_mk''_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, add_zero]
      change c.1 * (ϖ ^ (-(r₁ : ℤ)) * ϖ ^ (r₂ : ℤ)) = _
      rw [_root_.zpow_neg, zpow_sub₀ hϖ_ne]; ring
    · simp only [Matrix.smul_apply, smul_eq_mul, treeVert, gl_mk''_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one]
      change c.1 * (ϖ ^ (-(r₁ : ℤ)) * -((Quotient.out x₂ : R) : K) +
        ϖ ^ (-(r₁ : ℤ)) * ((Quotient.out x₁ : R) : K)) = _
      ring
    · simp [treeVert]
    · simp [treeVert]
  have hdetk := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).2
  have hk00 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 0
  have hk11 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 1 1
  have hk01 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 1
  rw [Matrix.GeneralLinearGroup.val_det_apply, hk_mat] at hdetk
  rw [hk_mat] at hk00 hk11 hk01
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero] at hdetk hk00 hk11 hk01
  have hmul_det : Valued.v c.1 * Valued.v (c.1 * ϖ ^ ((r₂ : ℤ) - (r₁ : ℤ))) = 1 := by
    rw [← map_mul, show c.1 * (c.1 * ϖ ^ ((r₂ : ℤ) - (r₁ : ℤ))) =
      c.1 * ϖ ^ ((r₂ : ℤ) - (r₁ : ℤ)) * c.1 by ring]
    exact hdetk
  have hvc1 : Valued.v c.1 = 1 := le_antisymm hk11 (by
    by_contra! hlt
    exact absurd hmul_det ((mul_le_of_le_one_right zero_le hk00).trans_lt hlt).ne)
  have hv00_1 : Valued.v (c.1 * ϖ ^ ((r₂ : ℤ) - (r₁ : ℤ))) = 1 := by
    rwa [hvc1, one_mul] at hmul_det
  rw [map_mul, hvc1, one_mul, v_varpi_zpow, ← WithZero.exp_zero, WithZero.exp_inj] at hv00_1
  have hr : r₁ = r₂ := by omega
  subst hr
  rw [map_mul, map_mul, hvc1, one_mul, v_varpi_zpow, neg_neg] at hk01
  have hsub_le : Valued.v (((Quotient.out x₁ : R) : K) - ((Quotient.out x₂ : R) : K)) ≤ WithZero.exp (-(r₁ : ℤ)) := by
    calc Valued.v (((Quotient.out x₁ : R) : K) - ((Quotient.out x₂ : R) : K))
        = WithZero.exp (-(r₁ : ℤ)) *
            (WithZero.exp (r₁ : ℤ) * Valued.v (((Quotient.out x₁ : R) : K) - ((Quotient.out x₂ : R) : K))) := by
              rw [← mul_assoc, ← WithZero.exp_add]; simp
      _ ≤ WithZero.exp (-(r₁ : ℤ)) * 1 := mul_le_mul_of_nonneg_left hk01 zero_le
      _ = WithZero.exp (-(r₁ : ℤ)) := mul_one _
  have hx_eq : x₁ = x₂ := by
    rw [← QuotientAddGroup.out_eq' x₁, ← QuotientAddGroup.out_eq' x₂, QuotientAddGroup.eq]
    change Valued.v ((-(Quotient.out x₁ : R) + (Quotient.out x₂ : R) : R) : K) ≤ WithZero.exp (-(r₁ : ℤ))
    rw [Subring.coe_add, Subring.coe_neg, ← sub_eq_neg_add, Valuation.map_sub_swap]
    exact hsub_le
  subst hx_eq; rfl

omit [IsTotallyReal F] in
lemma treeVert_conj_companion (v₀ : New.FinPlace F) (t n : New.LocField v₀) (s : ℤ)
    (x : New.LocField v₀) :
    (treeVert v₀ s x).inv * !![0, -n; 1, t] * (treeVert v₀ s x).1 =
      !![x, -(New.uniformizer v₀ : New.LocField v₀) ^ (-s) * (x ^ 2 - t * x + n);
        (New.uniformizer v₀ : New.LocField v₀) ^ s, t - x] := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hMs_inv : (treeVert v₀ s x).inv = !![ϖ ^ (-s), ϖ ^ (-s) * x; 0, 1] := by
    apply Matrix.inv_eq_left_inv
    refine mat_fin2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero]
      change ϖ ^ (-s) * ϖ ^ s = 1
      rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, Fin.reduceEq, ↓reduceIte]
      change ϖ ^ (-s) * -x + ϖ ^ (-s) * x = 0
      rw [mul_neg, neg_add_cancel]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hMs_inv]
  refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp only [treeVert, gl_mk''_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  · change (ϖ ^ (-s) * x) * ϖ ^ s = x
    rw [mul_comm _ x, mul_assoc, ← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero, mul_one]
  · ring
  · ring

omit [IsTotallyReal F] in
lemma ell_companion_H_iff (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    {t n : New.LocField v₀} (ht1 : Valued.v t ≤ 1) (hn1 : Valued.v n ≤ 1)
    {Γ : GL (Fin 2) (New.LocField v₀)}
    (hΓ_eq : Γ.1 = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) • !![0, -n; 1, t])
    (g : GL (Fin 2) (New.LocField v₀)) :
    g⁻¹ * Γ * g ∈ H_GL2 v₀ m ↔
      ∀ i j : Fin 2, Valued.v ((g.inv * !![0, -n; 1, t] * g.1) i j) ≤ 1 := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  let C : Matrix (Fin 2) (Fin 2) K := !![0, -n; 1, t]
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hϖm_ne : ϖ ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ hϖ_ne
  have hconj_mat : (g⁻¹ * Γ * g).1 = 1 + ϖ ^ (m : ℤ) • (g.inv * C * g.1) := by
    have hi : (g⁻¹ : GL (Fin 2) K).1 = g.inv := rfl
    rw [Units.val_mul, Units.val_mul, hi, hΓ_eq]
    calc g.inv * (1 + ϖ ^ (m : ℤ) • C) * g.1
        = g.inv * g.1 + ϖ ^ (m : ℤ) • (g.inv * C * g.1) := by
            rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = 1 + ϖ ^ (m : ℤ) • (g.inv * C * g.1) := by rw [g.inv_val]
  constructor
  · intro hmem
    obtain ⟨z, k, hzk⟩ := (mem_H_GL2_iff v₀ m _).mp hmem
    let lam : K := ((z.1 : K) - 1) / ϖ ^ (m : ℤ)
    have hdiff_mat : g.inv * C * g.1 - lam • (1 : Matrix (Fin 2) (Fin 2) K) =
        (z.1 : K) • ((congrShiftMat v₀ m hm k).map (algebraMap R K)) := by
      have hzk_m := congrArg Units.val hzk
      rw [hconj_mat, show (scalarIntGL v₀ z * k.1).1 = (z.1 : K) • k.1.1 from scalar_gl_mul_eq _ _] at hzk_m
      have hk_eq : k.1.1 = 1 + ϖ ^ (m : ℤ) • (congrShiftMat v₀ m hm k).map (algebraMap R K) := by
        refine Matrix.ext fun i j ↦ ?_
        change k.1.1 i j = (1 : Matrix (Fin 2) (Fin 2) K) i j + ϖ ^ (m : ℤ) * ((congrShiftMat v₀ m hm k i j : R) : K)
        dsimp [congrShiftMat]
        rw [zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero m hϖ_ne), add_sub_cancel]
      rw [hk_eq, smul_add, smul_smul, mul_comm (z.1 : K) (ϖ ^ (m : ℤ)), ← smul_smul] at hzk_m
      refine Matrix.ext fun i j ↦ ?_
      have hij := congrFun (congrFun hzk_m i) j
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.sub_apply, Matrix.map_apply] at hij ⊢
      by_cases h_ij : i = j
      · subst h_ij; simp only [↓reduceIte, mul_one] at hij ⊢
        dsimp [lam]; field_simp [hϖm_ne]; linear_combination hij
      · simp only [h_ij, ↓reduceIte, mul_zero, sub_zero, zero_add] at hij ⊢
        exact mul_left_cancel₀ hϖm_ne hij
    have hdet_eq : (g.inv * C * g.1 - lam • (1 : Matrix (Fin 2) (Fin 2) K)).det =
        lam ^ 2 - t * lam + n := by
      have heq : g.inv * C * g.1 - lam • (1 : Matrix (Fin 2) (Fin 2) K) =
          g.inv * (C - lam • (1 : Matrix (Fin 2) (Fin 2) K)) * g.1 := by
        rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, g.inv_val]
      rw [heq, Matrix.det_mul, Matrix.det_mul, mul_comm (g.inv.det * _), ← mul_assoc,
        ← Matrix.det_mul, g.val_inv, Matrix.det_one, one_mul, Matrix.det_fin_two]
      simp only [C, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, sub_zero, zero_sub]
      ring
    have hdet_le1 : Valued.v (lam ^ 2 - t * lam + n) ≤ 1 := by
      rw [← hdet_eq, hdiff_mat, Matrix.det_fin_two]
      have hY : ∀ a b, Valued.v ((z.1 : K) * ((congrShiftMat v₀ m hm k a b : R) : K)) ≤ 1 := fun a b ↦ by
        rw [map_mul, v_unit_eq_one v₀ z, one_mul]
        exact New.mem_LocInt.mp (congrShiftMat v₀ m hm k a b).2
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      exact (Valuation.map_sub _ _ _).trans (max_le
        ((map_mul Valued.v _ _).trans_le (mul_le_one' (hY 0 0) (hY 1 1)))
        ((map_mul Valued.v _ _).trans_le (mul_le_one' (hY 0 1) (hY 1 0))))
    have hlam_le1 : Valued.v lam ≤ 1 := by
      by_contra! hgt
      have hlt_t : Valued.v (t * lam) < Valued.v (lam ^ 2) := by
        rw [map_pow, sq]
        calc Valued.v (t * lam) = Valued.v t * Valued.v lam := map_mul _ _ _
          _ ≤ 1 * Valued.v lam := mul_le_mul_of_nonneg_right ht1 zero_le
          _ = Valued.v lam := one_mul _
          _ < Valued.v lam * Valued.v lam := lt_mul_left (zero_lt_one.trans hgt) hgt
      have hlt_n : Valued.v n < Valued.v (lam ^ 2) := by
        rw [map_pow, sq]
        exact hn1.trans_lt (lt_of_lt_of_le hgt (le_mul_of_one_le_right zero_le hgt.le))
      have hlt_sub : Valued.v (-t * lam + n) < Valued.v (lam ^ 2) := by
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hlt_n)
        simpa [neg_mul] using hlt_t
      have heq_v : Valued.v (lam ^ 2 - t * lam + n) = Valued.v (lam ^ 2) := by
        rw [show lam ^ 2 - t * lam + n = (-t * lam + n) + lam ^ 2 by ring]
        exact v_add_eq_right_of_lt hlt_sub
      rw [heq_v, map_pow, sq] at hdet_le1
      have h1lt : 1 < Valued.v lam * Valued.v lam :=
        hgt.trans_le (le_mul_of_one_le_right zero_le hgt.le)
      exact absurd hdet_le1 (not_le_of_gt h1lt)
    intro i j
    have hij := congrFun (congrFun hdiff_mat i) j
    have heq_ent : (g.inv * C * g.1) i j =
        lam * (1 : Matrix (Fin 2) (Fin 2) K) i j +
          (z.1 : K) * ((congrShiftMat v₀ m hm k i j : R) : K) := by
      change _ = lam * (1 : Matrix (Fin 2) (Fin 2) K) i j +
          (z.1 : K) * algebraMap R K (congrShiftMat v₀ m hm k i j)
      simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_comm] using eq_add_of_sub_eq hij
    rw [heq_ent]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · by_cases hij' : i = j <;> simp [Matrix.one_apply, hij', hlam_le1]
    · rw [map_mul, v_unit_eq_one v₀ z, one_mul]; exact New.mem_LocInt.mp (congrShiftMat v₀ m hm k i j).2
  · intro hle
    have hdet_g : Valued.v ((g⁻¹ * Γ * g).det : K) = 1 := by
      have hdet_eq : ((g⁻¹ * Γ * g).det : K) = (Γ.det : K) := by
        simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [mul_right_comm, inv_mul_cancel₀ g.det.ne_zero, one_mul]
      rw [hdet_eq, Matrix.GeneralLinearGroup.val_det_apply]
      change Valued.v Γ.1.det = 1
      have heq : Γ.1.det = 1 + (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) := by
        rw [Matrix.det_fin_two, hΓ_eq]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.reduceEq, ↓reduceIte]
        ring
      rw [heq]
      have hlt : Valued.v (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) < 1 := by
        have hm1 : WithZero.exp (-(m : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, v_varpi_zpow]; exact (mul_le_of_le_one_right zero_le ht1).trans_lt hm1
        · rw [map_mul, map_pow, v_varpi_zpow]
          exact (mul_le_of_le_one_right zero_le hn1).trans_lt (pow_lt_one₀ zero_le hm1 two_ne_zero)
      exact Valued.v.map_one_add_of_lt hlt
    have hsub_m (i j : Fin 2) : Valued.v (((g⁻¹ * Γ * g).1 - 1) i j) ≤ WithZero.exp (-((m - 1).succ : ℤ)) := by
      rw [hconj_mat, add_sub_cancel_left]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [map_mul, v_varpi_zpow, show ((m - 1).succ : ℤ) = (m : ℤ) by omega]
      exact mul_le_of_le_one_right zero_le (hle i j)
    have h_int : g⁻¹ * Γ * g ∈ New.localIntGL (Fin 2) v₀ := by
      rw [mem_localIntGL_iff_det]
      refine ⟨fun i j ↦ ?_, hdet_g⟩
      rw [hconj_mat, Matrix.add_apply]
      refine (Valuation.map_add _ _ _).trans (max_le (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]) ?_)
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [map_mul, v_varpi_zpow]
      have hm1 : WithZero.exp (-(m : ℤ)) ≤ 1 := WithZero.exp_le_one_iff.mpr (by omega)
      exact (mul_le_of_le_one_right zero_le (hle i j)).trans hm1
    exact Subgroup.mem_sup_right ⟨h_int, hsub_m⟩

omit [IsTotallyReal F] in
lemma ell_companion_conj_eval (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    {t n : New.LocField v₀} (ht1 : Valued.v t ≤ 1) (hn1 : Valued.v n ≤ 1)
    {Γ : GL (Fin 2) (New.LocField v₀)}
    (hΓ_eq : Γ.1 = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) • !![0, -n; 1, t])
    (g : GL (Fin 2) (New.LocField v₀))
    (hle : ∀ i j : Fin 2, Valued.v ((g.inv * !![0, -n; 1, t] * g.1) i j) ≤ 1) :
    fGL2 v₀ m hm ω u hu c₀ (g⁻¹ * Γ * g) =
      ((v₀.q : ℂ) * ((v₀.q : ℂ) - 1))⁻¹ *
        obSum v₀ u c₀ (Matrix.of fun i j ↦
          IsLocalRing.residue (New.LocInt v₀) ⟨(g.inv * !![0, -n; 1, t] * g.1) i j,
            New.mem_LocInt.mpr (hle i j)⟩) := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  let C : Matrix (Fin 2) (Fin 2) K := !![0, -n; 1, t]
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hϖm_ne : ϖ ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ hϖ_ne
  have hconj_mat : (g⁻¹ * Γ * g).1 = 1 + ϖ ^ (m : ℤ) • (g.inv * C * g.1) := by
    have hi : (g⁻¹ : GL (Fin 2) K).1 = g.inv := rfl
    rw [Units.val_mul, Units.val_mul, hi, hΓ_eq]
    calc g.inv * (1 + ϖ ^ (m : ℤ) • C) * g.1
        = g.inv * g.1 + ϖ ^ (m : ℤ) • (g.inv * C * g.1) := by
            rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = 1 + ϖ ^ (m : ℤ) • (g.inv * C * g.1) := by rw [g.inv_val]
  have hmem : g⁻¹ * Γ * g ∈ New.localCongruence (Fin 2) v₀ (m - 1) := by
    have hdet_g : Valued.v ((g⁻¹ * Γ * g).det : K) = 1 := by
      have hdet_eq : ((g⁻¹ * Γ * g).det : K) = (Γ.det : K) := by
        simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [mul_right_comm, inv_mul_cancel₀ g.det.ne_zero, one_mul]
      rw [hdet_eq, Matrix.GeneralLinearGroup.val_det_apply]
      have heq : Γ.1.det = 1 + (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) := by
        rw [Matrix.det_fin_two, hΓ_eq]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.reduceEq, ↓reduceIte]
        ring
      rw [heq]
      have hlt : Valued.v (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) < 1 := by
        have hm1 : WithZero.exp (-(m : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, v_varpi_zpow]; exact (mul_le_of_le_one_right zero_le ht1).trans_lt hm1
        · rw [map_mul, map_pow, v_varpi_zpow]
          exact (mul_le_of_le_one_right zero_le hn1).trans_lt (pow_lt_one₀ zero_le hm1 two_ne_zero)
      exact Valued.v.map_one_add_of_lt hlt
    refine ⟨(mem_localIntGL_iff_det v₀ _).mpr ⟨fun i j ↦ ?_, hdet_g⟩, fun i j ↦ ?_⟩
    · rw [hconj_mat, Matrix.add_apply]
      refine (Valuation.map_add _ _ _).trans (max_le (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]) ?_)
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [map_mul, v_varpi_zpow]
      exact (mul_le_of_le_one_right zero_le (hle i j)).trans (WithZero.exp_le_one_iff.mpr (by omega))
    · change Valued.v (((g⁻¹ * Γ * g).1 - 1) i j) ≤ WithZero.exp (-((m - 1).succ : ℤ))
      rw [hconj_mat, add_sub_cancel_left]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [map_mul, v_varpi_zpow, show ((m - 1).succ : ℤ) = (m : ℤ) by omega]
      exact mul_le_of_le_one_right zero_le (hle i j)
  have heq_1 : g⁻¹ * Γ * g = scalarIntGL v₀ 1 * (⟨g⁻¹ * Γ * g, hmem⟩ : New.localCongruence (Fin 2) v₀ (m - 1)).1 := by
    simp
  rw [heq_1, fGL2_eq_obSum v₀ m hm ω u hu c₀ 1 ⟨g⁻¹ * Γ * g, hmem⟩, map_one, Units.val_one, inv_one, one_mul,
    ObGL2_card v₀ c₀ hc₀]
  have hq1 : 1 ≤ v₀.q := le_of_lt v₀.one_lt_q
  push_cast [hq1]
  congr 2
  ext i j
  change IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨g⁻¹ * Γ * g, hmem⟩ i j) =
    IsLocalRing.residue R ⟨(g.inv * C * g.1) i j, New.mem_LocInt.mpr (hle i j)⟩
  congr 1; apply Subtype.ext
  have hi : (g⁻¹ : GL (Fin 2) K).1 = g.inv := rfl
  change (((g⁻¹ * Γ * g).1 - 1) i j) / ϖ ^ (m : ℤ) = (g.inv * C * g.1) i j
  rw [Units.val_mul, Units.val_mul, hi, hΓ_eq,
    show g.inv * (1 + ϖ ^ (m : ℤ) • C) * g.1 - 1 = ϖ ^ (m : ℤ) • (g.inv * C * g.1) by
      rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        g.inv_val, add_sub_cancel_left]]
  rw [Matrix.smul_apply, smul_eq_mul, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero m hϖ_ne)]

end OrbitalMatching

end Lib.HilbertGalois.LDM
