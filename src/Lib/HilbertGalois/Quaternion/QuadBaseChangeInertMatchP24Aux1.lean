module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP14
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

lemma p24_conj_mem_iff {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hq₀ : Valued.v q₀ = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2))
    (d : ℕ) (x : EllAlg p₀ q₀) (hx : x ≠ 0)
    (hxU : ellToMatGL hirred x hx ∈ ellCentSubgroup hirred ⊓ New.localIntGL (Fin 2) v) :
    ellToMatGL hirred x hx ∈ ellCentSubgroup hirred ⊓
        (New.localIntGL (Fin 2) v).map
          (MulAut.conj (diagGL2 (1 : (New.LocField v)ˣ) (New.uniformizer v ^ d))).toMonoidHom ↔
      Valued.v x.im ≤ WithZero.exp (-(d : ℤ)) := by
  let E := New.LocField v
  let K_v := New.localIntGL (Fin 2) v
  let Z := ellCentSubgroup hirred
  let h_d := diagGL2 (1 : Eˣ) (New.uniformizer v ^ d)
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  have hk_le : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) ≤ 1 := by
    rcases he_ram with rfl | rfl <;> simp
  have hmem_Kv := (ell_Z_closed_and_maxCompact v he_ram hq₀ hp₀ hirred hnorm).2.2.2.2
  have hxK : ellToMatGL hirred x hx ∈ K_v := hxU.2
  have hxK' := (mem_intGL_iff_det_fin2 v _).mp hxK
  have hre_le : Valued.v x.re ≤ 1 := by simpa [ellToMatGL, ellToMat] using hxK'.1 0 0
  have him_le : Valued.v x.im ≤ 1 := by simpa [ellToMatGL, ellToMat] using hxK'.1 1 0
  have hnm1 : Valued.v (ellNm x) = 1 := (hmem_Kv x hx).mp hxK
  have hinv_d : (h_d⁻¹).1 = Matrix.diagonal ![1, ϖ_v.1 ^ (-((d : ℤ)))] := by
    have hu : (ϖ_v ^ d)⁻¹ = ϖ_v ^ (-((d : ℤ))) := by rw [← zpow_natCast, ← zpow_neg]
    change ((diagGL2 (1 : Eˣ) (ϖ_v ^ d))⁻¹).1 = _
    rw [diagGL2_inv, inv_one, hu]
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [diagGL2_val]
  have hd_val : h_d.1 = Matrix.diagonal ![1, (ϖ_v.1 : E) ^ d] := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [h_d, diagGL2_val, ϖ_v]
  constructor
  · rintro ⟨_, hk⟩
    obtain ⟨k, hkK, hconj⟩ := Subgroup.mem_map.mp hk
    have hk_eq : k = h_d⁻¹ * ellToMatGL hirred x hx * h_d := by
      have hconj' : h_d * k * h_d⁻¹ = ellToMatGL hirred x hx := hconj
      calc k = h_d⁻¹ * (h_d * k * h_d⁻¹) * h_d := by group
        _ = h_d⁻¹ * ellToMatGL hirred x hx * h_d := by rw [hconj']
    have h10 : k 1 0 = ϖ_v.1 ^ (-((d : ℤ))) * x.im := by
      rw [hk_eq, Units.val_mul, Units.val_mul, hinv_d, hd_val]
      simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hk10 := ((mem_intGL_iff_det_fin2 v k).mp hkK).1 1 0
    rw [h10, map_mul, map_zpow₀, hϖ_v, ← WithZero.exp_zsmul, smul_eq_mul,
      show (-((d : ℤ)) * -1) = (d : ℤ) by ring] at hk10
    calc Valued.v x.im = WithZero.exp (-(d : ℤ)) * (WithZero.exp (d : ℤ) * Valued.v x.im) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-(d : ℤ)) * 1 := mul_le_mul_of_nonneg_left hk10 zero_le
      _ = WithZero.exp (-(d : ℤ)) := mul_one _
  · intro him_d
    refine ⟨⟨x, hx, rfl⟩, Subgroup.mem_map.mpr ⟨h_d⁻¹ * ellToMatGL hirred x hx * h_d, ?_, by
      change h_d * (h_d⁻¹ * ellToMatGL hirred x hx * h_d) * h_d⁻¹ = ellToMatGL hirred x hx; group⟩⟩
    rw [mem_intGL_iff_det_fin2]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · have hmat : (h_d⁻¹ * ellToMatGL hirred x hx * h_d).1 =
          !![x.re, -q₀ * x.im * (ϖ_v.1 : E) ^ d;
            ϖ_v.1 ^ (-((d : ℤ))) * x.im, x.re + p₀ * x.im] := by
        rw [Units.val_mul, Units.val_mul, hinv_d, hd_val]
        refine Matrix.ext fun a b ↦ ?_
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
        · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
        · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
        · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
          rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
          rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero d ϖ_v.ne_zero), one_mul]
      rw [hmat]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simpa using hre_le
      · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
          Valuation.map_neg Valued.v, hq₀, map_pow, hϖ_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
        exact mul_le_one' (mul_le_one' hk_le him_le)
          (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
      · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
          map_zpow₀, hϖ_v, ← WithZero.exp_zsmul, smul_eq_mul,
          show (-((d : ℤ)) * -1) = (d : ℤ) by ring]
        calc WithZero.exp (d : ℤ) * Valued.v x.im
            ≤ WithZero.exp (d : ℤ) * WithZero.exp (-(d : ℤ)) :=
              mul_le_mul_of_nonneg_left him_d zero_le
          _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
      · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
        rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        simp only [Matrix.of_apply, Matrix.cons_val_one]
        exact Valued.v.map_add_le hre_le
          (by rw [map_mul]; exact mul_le_one' (le_trans hp₀ hk_le) him_le)
    · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
        det_val_inv_GL, map_inv₀, mul_right_comm,
        inv_mul_cancel₀ (Valued.v.ne_zero_iff.mpr (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact h_d.det.ne_zero)),
        one_mul, show (ellToMatGL hirred x hx).1.det = ellNm x from ellToMat_det x, hnm1]

lemma p24_coset_iff {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hq₀ : Valued.v q₀ = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2))
    (d : ℕ) (x₁ x₂ : EllAlg p₀ q₀) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hU₁ : ellToMatGL hirred x₁ hx₁ ∈ ellCentSubgroup hirred ⊓ New.localIntGL (Fin 2) v)
    (hU₂ : ellToMatGL hirred x₂ hx₂ ∈ ellCentSubgroup hirred ⊓ New.localIntGL (Fin 2) v) :
    QuotientGroup.mk
        (s := (ellCentSubgroup hirred ⊓ (New.localIntGL (Fin 2) v).map
          (MulAut.conj (diagGL2 (1 : (New.LocField v)ˣ)
            (New.uniformizer v ^ d))).toMonoidHom).subgroupOf
          (ellCentSubgroup hirred ⊓ New.localIntGL (Fin 2) v))
        ⟨ellToMatGL hirred x₁ hx₁, hU₁⟩ =
      QuotientGroup.mk ⟨ellToMatGL hirred x₂ hx₂, hU₂⟩ ↔
      Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) ≤ WithZero.exp (-(d : ℤ)) := by
  let E := New.LocField v
  let K_v := New.localIntGL (Fin 2) v
  let Z := ellCentSubgroup hirred
  let U := Z ⊓ K_v
  let U_d := Z ⊓ K_v.map (MulAut.conj (diagGL2 (1 : Eˣ) (New.uniformizer v ^ d))).toMonoidHom
  have hmem_Kv := (ell_Z_closed_and_maxCompact v he_ram hq₀ hp₀ hirred hnorm).2.2.2.2
  rw [QuotientGroup.eq]
  change (ellToMatGL hirred x₁ hx₁)⁻¹ * ellToMatGL hirred x₂ hx₂ ∈ U_d ↔ _
  obtain ⟨y₁, hy₁_eq, _⟩ := ellInv_exists hirred hx₁
  have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hy₁_eq; exact one_ne_zero (congrArg EllAlg.re hy₁_eq.symm)
  have hy₁_mat : (ellToMatGL hirred x₁ hx₁)⁻¹ = ellToMatGL hirred y₁ hy₁_ne := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← ellToMatGL_mul hirred hy₁_ne hx₁]; apply Units.ext
    change ellToMat p₀ q₀ (y₁ * x₁) = 1; rw [hy₁_eq]; exact ellToMat_one p₀ q₀
  have hprod_ne : y₁ * x₂ ≠ 0 := fun h0 ↦ by
    have hnm := congrArg ellNm h0
    rw [ellNm_mul, show ellNm (0 : EllAlg p₀ q₀) = 0 from by simp [ellNm]] at hnm
    rcases mul_eq_zero.mp hnm with h1 | h2
    · exact ellNm_ne_zero hirred hy₁_ne h1
    · exact ellNm_ne_zero hirred hx₂ h2
  have hprod_eq : (ellToMatGL hirred x₁ hx₁)⁻¹ * ellToMatGL hirred x₂ hx₂ =
      ellToMatGL hirred (y₁ * x₂) hprod_ne := by
    rw [hy₁_mat, ← ellToMatGL_mul hirred hy₁_ne hx₂]
  have hU_prod : ellToMatGL hirred (y₁ * x₂) hprod_ne ∈ U := by
    rw [← hprod_eq]; exact U.mul_mem (U.inv_mem hU₁) hU₂
  rw [hprod_eq, p24_conj_mem_iff v he_ram hq₀ hp₀ hirred hnorm d _ _ hU_prod]
  have hy₁_val : y₁ = ellCoe p₀ q₀ (ellNm x₁)⁻¹ * ellConj x₁ := by
    have hmul := congrArg (fun z ↦ z * (ellCoe p₀ q₀ (ellNm x₁)⁻¹ * ellConj x₁)) hy₁_eq
    have hr : x₁ * (ellCoe p₀ q₀ (ellNm x₁)⁻¹ * ellConj x₁) = 1 := by
      refine EllAlg.ext ?_ ?_
      · simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, ell_one_re, mul_zero,
          sub_zero, zero_mul, add_zero]
        have hne := ellNm_ne_zero hirred hx₁
        calc x₁.re * ((ellNm x₁)⁻¹ * (x₁.re + p₀ * x₁.im)) - q₀ * x₁.im * ((ellNm x₁)⁻¹ * (-x₁.im))
            = (ellNm x₁)⁻¹ * (x₁.re ^ 2 + p₀ * x₁.re * x₁.im + q₀ * x₁.im ^ 2) := by ring
          _ = (ellNm x₁)⁻¹ * ellNm x₁ := rfl
          _ = 1 := inv_mul_cancel₀ hne
      · simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, ell_one_im, mul_zero,
          zero_mul, sub_zero, add_zero]
        ring
    rw [mul_assoc, hr, mul_one, one_mul] at hmul
    exact hmul
  have him_eq : (y₁ * x₂).im = (ellNm x₁)⁻¹ * (x₁.re * x₂.im - x₁.im * x₂.re) := by
    rw [hy₁_val]
    simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, mul_zero, sub_zero,
      zero_mul, add_zero]
    ring
  have hnm₁ : Valued.v (ellNm x₁) = 1 := (hmem_Kv x₁ hx₁).mp hU₁.2
  rw [him_eq, map_mul, map_inv₀, hnm₁, inv_one, one_mul]

def p24_varpi_pow {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) (m : ℕ) :
    New.LocInt v :=
  ⟨(New.uniformizer v).1 ^ m, by
    change Valued.v ((New.uniformizer v).1 ^ m) ≤ 1
    rw [map_pow, New.v_uniformizer v, ← WithZero.exp_nsmul, nsmul_eq_mul,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega⟩

lemma p24_mulLeft_iff {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m : ℕ) (a : New.LocInt v) :
    a ∈ (AddMonoidHom.mulLeft (p24_varpi_pow v m)).range ↔ Valued.v a.1 ≤ WithZero.exp (-(m : ℤ)) := by
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz]
    change Valued.v (ϖ_v.1 ^ m * z.1) ≤ WithZero.exp (-(m : ℤ))
    rw [map_mul, map_pow, hϖ_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
    calc WithZero.exp ((m : ℤ) * -1) * Valued.v z.1
        ≤ WithZero.exp (-(m : ℤ)) * 1 := by
          rw [show (m : ℤ) * -1 = -(m : ℤ) by ring]
          exact mul_le_mul_of_nonneg_left z.2 zero_le
      _ = WithZero.exp (-(m : ℤ)) := mul_one _
  · intro hle
    have hq : Valued.v (ϖ_v.1 ^ (-((m : ℤ))) * a.1) ≤ 1 := by
      rw [map_mul, map_zpow₀, hϖ_v, ← WithZero.exp_zsmul, smul_eq_mul,
        show -((m : ℤ)) * -1 = (m : ℤ) by ring]
      calc WithZero.exp (m : ℤ) * Valued.v a.1
          ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_left hle zero_le
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    refine ⟨⟨ϖ_v.1 ^ (-((m : ℤ))) * a.1, hq⟩, Subtype.ext ?_⟩
    change ϖ_v.1 ^ m * (ϖ_v.1 ^ (-((m : ℤ))) * a.1) = a.1
    rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ ϖ_v.ne_zero, add_neg_cancel, zpow_zero, one_mul]

lemma p24_Q_card {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) (m : ℕ) :
    Finite (New.LocInt v ⧸ (AddMonoidHom.mulLeft (p24_varpi_pow v m)).range) ∧
      Nat.card (New.LocInt v ⧸ (AddMonoidHom.mulLeft (p24_varpi_pow v m)).range) = v.q ^ m := by
  have hϖ_pow_ne : p24_varpi_pow v m ≠ 0 := fun h0 ↦
    pow_ne_zero m (New.uniformizer v).ne_zero (congrArg Subtype.val h0 : (New.uniformizer v).1 ^ m = 0)
  have hQ_card := card_LocInt_quot_mulLeft v (p24_varpi_pow v m) hϖ_pow_ne
  have hlog_pow : (-(Valued.v (p24_varpi_pow v m).1).log).natAbs = m := by
    change (-(Valued.v ((New.uniformizer v).1 ^ m)).log).natAbs = m
    rw [map_pow, New.v_uniformizer v, ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.log_exp]
    omega
  exact ⟨hQ_card.1, by rw [hQ_card.2, hlog_pow]⟩

lemma p24_U_entry {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hq₀ : Valued.v q₀ = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2))
    (g : GL (Fin 2) (New.LocField v))
    (hg : g ∈ ellCentSubgroup hirred ⊓ New.localIntGL (Fin 2) v) :
    ∃ x : EllAlg p₀ q₀, ∃ hx : x ≠ 0, g = ellToMatGL hirred x hx ∧
      Valued.v x.re ≤ 1 ∧ Valued.v x.im ≤ 1 ∧ Valued.v (ellNm x) = 1 := by
  have hmem_Kv := (ell_Z_closed_and_maxCompact v he_ram hq₀ hp₀ hirred hnorm).2.2.2.2
  obtain ⟨x, hx, rfl⟩ := hg.1
  have hK := (mem_intGL_iff_det_fin2 v _).mp hg.2
  exact ⟨x, hx, rfl, by simpa [ellToMatGL, ellToMat] using hK.1 0 0,
    by simpa [ellToMatGL, ellToMat] using hK.1 1 0, (hmem_Kv x hx).mp hg.2⟩

lemma p24_elt_in_U {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hq₀ : Valued.v q₀ = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2))
    (a b : New.LocInt v) (h1 : Valued.v a.1 = 1 ∨ (e_ram = 1 ∧ Valued.v b.1 = 1)) :
    ∃ hx : (⟨a.1, b.1⟩ : EllAlg p₀ q₀) ≠ 0,
      ellToMatGL hirred ⟨a.1, b.1⟩ hx ∈ ellCentSubgroup hirred ⊓ New.localIntGL (Fin 2) v := by
  have hk_le : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) ≤ 1 := by
    rcases he_ram with rfl | rfl <;> simp
  have hmem_Kv := (ell_Z_closed_and_maxCompact v he_ram hq₀ hp₀ hirred hnorm).2.2.2.2
  have hx : (⟨a.1, b.1⟩ : EllAlg p₀ q₀) ≠ 0 := fun h0 ↦ by
    rcases h1 with ha | ⟨_, hb⟩
    · rw [show a.1 = 0 from congrArg EllAlg.re h0, map_zero] at ha; exact zero_ne_one ha
    · rw [show b.1 = 0 from congrArg EllAlg.im h0, map_zero] at hb; exact zero_ne_one hb
  refine ⟨hx, ⟨⟨a.1, b.1⟩, hx, rfl⟩, (hmem_Kv _ hx).mpr ?_⟩
  rw [hnorm]
  rcases h1 with ha | ⟨he1, hb⟩
  · refine le_antisymm (max_le (by rw [ha, one_pow]) ?_) (le_trans (by rw [ha, one_pow]) (le_max_left _ _))
    exact mul_le_one' hk_le (by rw [sq]; exact mul_le_one' b.2 b.2)
  · refine le_antisymm (max_le (by rw [sq]; exact mul_le_one' a.2 a.2) ?_) ?_
    · rw [he1]; simp only [↓reduceIte, one_mul, sq]; exact mul_le_one' b.2 b.2
    · exact le_trans (by rw [he1]; simp only [↓reduceIte, one_mul, hb, one_pow, le_refl]) (le_max_right _ _)

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
