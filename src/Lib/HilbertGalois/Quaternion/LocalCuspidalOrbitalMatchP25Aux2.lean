module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP25Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma parab_subgroup_index (v₀ : New.FinPlace F) (c : (New.LocField v₀)ˣ)
    (m : ℤ) (hm : m ≤ 0) :
    let K := New.LocField v₀
    let G := GL (Fin 2) K
    let Z : Subgroup G := Subgroup.centralizer {upperMat K c c 1}
    let Kt := K_tree v₀
    let p_rep : G := aMat v₀ m 0
    let H₀ := Z ⊓ Kt
    let H_m := Z ⊓ Kt.map (MulAut.conj p_rep).toMonoidHom
    H₀ ≤ H_m ∧ Nat.card (H_m ⧸ (H₀ ⊓ H_m).subgroupOf H_m) = v₀.q ^ (-m).toNat := by
  intro K G Z Kt p_rep H₀ H_m
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have hH_m_iff (h : G) : h ∈ H_m ↔ ∃ a : Kˣ, ∃ b : K, h = upperMat K a a b ∧
      Valued.v (b / a.1) ≤ WithZero.exp (-m) := by
    simp only [H_m, Subgroup.mem_inf, Subgroup.mem_map]
    constructor
    · rintro ⟨hhZ, y, hyKt, hy_eq⟩
      obtain ⟨a, b, rfl⟩ := (parab_centralizer_iff v₀ c h).mp hhZ
      have hy_mem : p_rep⁻¹ * upperMat K a a b * p_rep ∈ Kt := by
        have : y = p_rep⁻¹ * upperMat K a a b * p_rep := by
          rw [← hy_eq, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
        rwa [← this]
      rw [parab_p_rep_inv_conj, parab_upperMat_mem_K_tree_iff, div_eq_mul_inv,
        show (ϖ ^ (-m) * b) * a.1⁻¹ = ϖ ^ (-m) * (b / a.1) by ring, map_mul, map_zpow₀,
        hϖ_val, withZero_exp_zpow, show -m * -1 = m from by ring] at hy_mem
      refine ⟨a, b, rfl, ?_⟩
      calc Valued.v (b / a.1) = WithZero.exp (-m) * (WithZero.exp m * Valued.v (b / a.1)) := by
            rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
        _ ≤ WithZero.exp (-m) * 1 := mul_le_mul_of_nonneg_left hy_mem zero_le
        _ = WithZero.exp (-m) := mul_one _
    · rintro ⟨a, b, rfl, hba⟩
      refine ⟨(parab_centralizer_iff v₀ c _).mpr ⟨a, b, rfl⟩,
        p_rep⁻¹ * upperMat K a a b * p_rep, ?_,
        by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
      rw [parab_p_rep_inv_conj, parab_upperMat_mem_K_tree_iff, div_eq_mul_inv,
        show (ϖ ^ (-m) * b) * a.1⁻¹ = ϖ ^ (-m) * (b / a.1) by ring, map_mul, map_zpow₀,
        hϖ_val, withZero_exp_zpow, show -m * -1 = m from by ring]
      calc WithZero.exp m * Valued.v (b / a.1)
          ≤ WithZero.exp m * WithZero.exp (-m) := mul_le_mul_of_nonneg_left hba zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
  have hH0_iff (h : G) : h ∈ H₀ ↔ ∃ a : Kˣ, ∃ b : K, h = upperMat K a a b ∧ Valued.v (b / a.1) ≤ 1 := by
    simp only [H₀, Subgroup.mem_inf]
    constructor
    · rintro ⟨hhZ, hhKt⟩
      obtain ⟨a, b, rfl⟩ := (parab_centralizer_iff v₀ c h).mp hhZ
      exact ⟨a, b, rfl, (parab_upperMat_mem_K_tree_iff v₀ a b).mp hhKt⟩
    · rintro ⟨a, b, rfl, hba⟩
      exact ⟨(parab_centralizer_iff v₀ c _).mpr ⟨a, b, rfl⟩,
        (parab_upperMat_mem_K_tree_iff v₀ a b).mpr hba⟩
  have hle : H₀ ≤ H_m := fun h hh => by
    obtain ⟨a, b, rfl, hba⟩ := (hH0_iff h).mp hh
    refine (hH_m_iff _).mpr ⟨a, b, rfl, hba.trans (WithZero.exp_le_exp.mpr (by omega))⟩
  refine ⟨hle, ?_⟩
  let n : ℕ := (-m).toNat
  have hn_eq : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
  let I_n := locIntPowIdeal v₀ n
  let φ : H_m → R ⧸ I_n := fun h =>
    have hba : Valued.v ((h.1.1 0 1 / h.1.1 0 0) * ϖ ^ n) ≤ 1 := by
      obtain ⟨a, b, heq, hle'⟩ := (hH_m_iff h.1).mp h.2
      have hratio : h.1.1 0 1 / h.1.1 0 0 = b / a.1 := by simp [heq, upperMat]
      rw [hratio, map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, hn_eq]
      calc Valued.v (b / a.1) * WithZero.exp ((-m) * -1)
          ≤ WithZero.exp (-m) * WithZero.exp m := by
            rw [show (-m) * -1 = m from by ring]
            exact mul_le_mul_of_nonneg_right hle' zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    QuotientAddGroup.mk ⟨(h.1.1 0 1 / h.1.1 0 0) * ϖ ^ n, New.mem_LocInt.mpr hba⟩
  have hφ_eq (h₁ h₂ : H_m) : φ h₁ = φ h₂ ↔ h₁⁻¹ * h₂ ∈ (H₀ ⊓ H_m).subgroupOf H_m := by
    obtain ⟨a₁, b₁, heq₁, _⟩ := (hH_m_iff h₁.1).mp h₁.2
    obtain ⟨a₂, b₂, heq₂, _⟩ := (hH_m_iff h₂.1).mp h₂.2
    have hratio₁ : h₁.1.1 0 1 / h₁.1.1 0 0 = b₁ / a₁.1 := by simp [heq₁, upperMat]
    have hratio₂ : h₂.1.1 0 1 / h₂.1.1 0 0 = b₂ / a₂.1 := by simp [heq₂, upperMat]
    have hprod : (h₁⁻¹ * h₂).1 = upperMat K (a₁⁻¹ * a₂) (a₁⁻¹ * a₂) (-(a₁.inv * b₁ * a₁.inv) * a₂.1 + a₁.inv * b₂) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, heq₁, heq₂]
      apply Units.ext; refine Matrix.ext fun i j => ?_
      change ((upperMat K a₁ a₁ b₁)⁻¹.1 * (upperMat K a₂ a₂ b₂).1) i j =
        (upperMat K (a₁⁻¹ * a₂) (a₁⁻¹ * a₂) (-(a₁.inv * b₁ * a₁.inv) * a₂.1 + a₁.inv * b₂)).1 i j
      have hinv1 : ((upperMat K a₁ a₁ b₁)⁻¹).1 =
          (upperMat K a₁⁻¹ a₁⁻¹ (-(a₁.inv * b₁ * a₁.inv))).1 := by
        have h := upperMat_inv a₁ a₁ b₁
        simpa using congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K)) h
      rw [hinv1]
      fin_cases i <;> fin_cases j <;>
        simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hratio_prod : (-(a₁.inv * b₁ * a₁.inv) * a₂.1 + a₁.inv * b₂) / (a₁⁻¹ * a₂).1 =
        b₂ / a₂.1 - b₁ / a₁.1 := by
      rw [Units.inv_eq_val_inv a₁, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp [a₁.ne_zero, a₂.ne_zero]
      ring
    dsimp only [φ]
    change QuotientAddGroup.mk (⟨h₁.1.1 0 1 / h₁.1.1 0 0 * ϖ ^ n, New.mem_LocInt.mpr (by
          rw [hratio₁, map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, hn_eq]
          obtain ⟨a', b', heq', hle'⟩ := (hH_m_iff h₁.1).mp h₁.2
          have ha' : a' = a₁ := Units.ext (by
            have h00 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 0) (heq₁.symm.trans heq')
            simpa [upperMat] using h00.symm)
          have hb' : b' = b₁ := by
            have h01 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 1) (heq₁.symm.trans heq')
            simpa [upperMat] using h01.symm
          rw [ha', hb'] at hle'
          calc Valued.v (b₁ / a₁.1) * WithZero.exp ((-m) * -1)
              ≤ WithZero.exp (-m) * WithZero.exp m := by
                rw [show (-m) * -1 = m from by ring]
                exact mul_le_mul_of_nonneg_right hle' zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp)⟩ : R) =
        QuotientAddGroup.mk (⟨h₂.1.1 0 1 / h₂.1.1 0 0 * ϖ ^ n, New.mem_LocInt.mpr (by
          rw [hratio₂, map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, hn_eq]
          obtain ⟨a', b', heq', hle'⟩ := (hH_m_iff h₂.1).mp h₂.2
          have ha' : a' = a₂ := Units.ext (by
            have h00 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 0) (heq₂.symm.trans heq')
            simpa [upperMat] using h00.symm)
          have hb' : b' = b₂ := by
            have h01 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 1) (heq₂.symm.trans heq')
            simpa [upperMat] using h01.symm
          rw [ha', hb'] at hle'
          calc Valued.v (b₂ / a₂.1) * WithZero.exp ((-m) * -1)
              ≤ WithZero.exp (-m) * WithZero.exp m := by
                rw [show (-m) * -1 = m from by ring]
                exact mul_le_mul_of_nonneg_right hle' zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp)⟩ : R) ↔
      h₁⁻¹ * h₂ ∈ (H₀ ⊓ H_m).subgroupOf H_m
    rw [QuotientAddGroup.eq]
    change (-⟨h₁.1.1 0 1 / h₁.1.1 0 0 * ϖ ^ n, _⟩ + ⟨h₂.1.1 0 1 / h₂.1.1 0 0 * ϖ ^ n, _⟩ : R) ∈ I_n ↔
      (h₁⁻¹ * h₂).1 ∈ H₀ ⊓ H_m
    have heqv1 : (-⟨h₁.1.1 0 1 / h₁.1.1 0 0 * ϖ ^ n, New.mem_LocInt.mpr (by
          rw [hratio₁, map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, hn_eq]
          have hle₁' : Valued.v (b₁ / a₁.1) ≤ WithZero.exp (-m) := by
            obtain ⟨a', b', heq', hle'⟩ := (hH_m_iff h₁.1).mp h₁.2
            have ha' : a' = a₁ := Units.ext (by
              have h00 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 0) (heq₁.symm.trans heq')
              simpa [upperMat] using h00.symm)
            have hb' : b' = b₁ := by
              have h01 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 1) (heq₁.symm.trans heq')
              simpa [upperMat] using h01.symm
            rwa [← ha', ← hb']
          calc Valued.v (b₁ / a₁.1) * WithZero.exp ((-m) * -1)
              ≤ WithZero.exp (-m) * WithZero.exp m := by
                rw [show (-m) * -1 = m from by ring]
                exact mul_le_mul_of_nonneg_right hle₁' zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp)⟩ +
        ⟨h₂.1.1 0 1 / h₂.1.1 0 0 * ϖ ^ n, New.mem_LocInt.mpr (by
          rw [hratio₂, map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, hn_eq]
          have hle₂' : Valued.v (b₂ / a₂.1) ≤ WithZero.exp (-m) := by
            obtain ⟨a', b', heq', hle'⟩ := (hH_m_iff h₂.1).mp h₂.2
            have ha' : a' = a₂ := Units.ext (by
              have h00 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 0) (heq₂.symm.trans heq')
              simpa [upperMat] using h00.symm)
            have hb' : b' = b₂ := by
              have h01 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 1) (heq₂.symm.trans heq')
              simpa [upperMat] using h01.symm
            rwa [← ha', ← hb']
          calc Valued.v (b₂ / a₂.1) * WithZero.exp ((-m) * -1)
              ≤ WithZero.exp (-m) * WithZero.exp m := by
                rw [show (-m) * -1 = m from by ring]
                exact mul_le_mul_of_nonneg_right hle₂' zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp)⟩ : R) ∈ I_n ↔
        Valued.v (b₂ / a₂.1 - b₁ / a₁.1) ≤ 1 := by
      change Valued.v (-(h₁.1.1 0 1 / h₁.1.1 0 0 * ϖ ^ n) + h₂.1.1 0 1 / h₂.1.1 0 0 * ϖ ^ n) ≤
        WithZero.exp (-(n : ℤ)) ↔ Valued.v (b₂ / a₂.1 - b₁ / a₁.1) ≤ 1
      rw [hratio₁, hratio₂, show -(b₁ / a₁.1 * ϖ ^ n) + b₂ / a₂.1 * ϖ ^ n =
          (b₂ / a₂.1 - b₁ / a₁.1) * ϖ ^ n by ring,
        map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul,
        show (n : ℤ) * -1 = -(n : ℤ) from by ring]
      have hpos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-(n : ℤ)) := by simp
      calc Valued.v (b₂ / a₂.1 - b₁ / a₁.1) * WithZero.exp (-(n : ℤ)) ≤ WithZero.exp (-(n : ℤ))
          ↔ Valued.v (b₂ / a₂.1 - b₁ / a₁.1) * WithZero.exp (-(n : ℤ)) ≤ 1 * WithZero.exp (-(n : ℤ)) := by
            rw [one_mul]
        _ ↔ Valued.v (b₂ / a₂.1 - b₁ / a₁.1) ≤ 1 := mul_le_mul_iff_left₀ hpos
    rw [heqv1, hprod]
    constructor
    · intro hle'
      exact ⟨(hH0_iff _).mpr ⟨_, _, rfl, by rwa [hratio_prod]⟩,
        (H_m.mul_mem (H_m.inv_mem h₁.2) h₂.2 |> fun hm' => by
          change (h₁⁻¹ * h₂).1 ∈ H_m at hm'; rwa [hprod] at hm')⟩
    · rintro ⟨hh0, _⟩
      obtain ⟨a', b', heq', hba'⟩ := (hH0_iff _).mp hh0
      have ha' : a' = a₁⁻¹ * a₂ := Units.ext (by
        have h00 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 0) heq'
        simpa [upperMat] using h00.symm)
      have hb' : b' = -(a₁.inv * b₁ * a₁.inv) * a₂.1 + a₁.inv * b₂ := by
        have h01 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 1) heq'
        simpa [upperMat] using h01.symm
      rw [ha', hb', hratio_prod] at hba'
      exact hba'
  let e_R : H_m ⧸ (H₀ ⊓ H_m).subgroupOf H_m ≃ R ⧸ I_n :=
    Equiv.ofBijective (fun q => Quotient.liftOn' q φ fun h₁ h₂ hh =>
        (hφ_eq h₁ h₂).mpr ((QuotientGroup.leftRel_apply).mp hh))
      ⟨fun q₁ q₂ h => by
        induction q₁ using Quotient.inductionOn' with | h h₁ =>
        induction q₂ using Quotient.inductionOn' with | h h₂ =>
        exact Quotient.sound' ((QuotientGroup.leftRel_apply).mpr ((hφ_eq h₁ h₂).mp h)),
       fun q => by
        induction q using QuotientAddGroup.induction_on with | _ r =>
        let x : G := upperMat K 1 1 ((r : K) * ϖ ^ (-n : ℤ))
        have hx_mem : x ∈ H_m := by
          rw [hH_m_iff]
          refine ⟨1, (r : K) * ϖ ^ (-n : ℤ), rfl, ?_⟩
          rw [Units.val_one, div_one, map_mul, map_zpow₀, hϖ_val, withZero_exp_zpow,
            show -(n : ℤ) * -1 = (n : ℤ) from by ring, hn_eq]
          simpa [one_mul] using mul_le_mul_of_nonneg_right (New.mem_LocInt.mp r.2)
            (zero_le : 0 ≤ WithZero.exp (-m))
        refine ⟨QuotientGroup.mk ⟨x, hx_mem⟩, ?_⟩
        apply QuotientAddGroup.eq.mpr
        change (-⟨((x.1 0 1 / x.1 0 0) * ϖ ^ n), _⟩ + r : R) ∈ I_n
        have hx_eq : (x.1 0 1 / x.1 0 0) * ϖ ^ n = (r : K) := by
          simp only [x, upperMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Units.val_one, div_one]
          rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero, mul_one]
        change Valued.v (-(x.1 0 1 / x.1 0 0 * ϖ ^ n) + (r : K)) ≤ _
        rw [hx_eq, neg_add_cancel, map_zero]
        exact zero_le⟩
  rw [Nat.card_congr e_R]
  exact (card_fin_locInt_mod_pi_pow v₀ n).2

end SplitVanish

end Lib.HilbertGalois.LCO
