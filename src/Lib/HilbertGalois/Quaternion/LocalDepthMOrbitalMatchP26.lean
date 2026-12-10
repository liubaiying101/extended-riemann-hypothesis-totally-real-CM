module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP24
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP25
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP07
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma ell_companion_S_pos (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    {t n : New.LocField v₀} (ht1 : Valued.v t ≤ 1) (hn1 : Valued.v n ≤ 1)
    {Γ : GL (Fin 2) (New.LocField v₀)}
    (hΓ_eq : Γ.1 = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) • !![0, -n; 1, t])
    (d : ℕ) (hd_pos : 1 ≤ d)
    (hy_nrd : Valued.v n = WithZero.exp (-(d : ℤ)))
    (ht_ord : Valued.v t ≤ WithZero.exp (-(((d + 1) / 2 : ℕ) : ℤ)))
    (hy_min : ∀ a : New.LocInt v₀,
      WithZero.exp (-(d : ℤ)) ≤ Valued.v ((a : New.LocField v₀) ^ 2 - t * (a : New.LocField v₀) + n))
    {r : ℕ} [Fintype (New.LocInt v₀ ⧸ locIntPowAdd v₀ r)] (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    (∑ x_bar : New.LocInt v₀ ⧸ locIntPowAdd v₀ r,
      fGL2 v₀ m hm ω u hu c₀
        ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : New.LocInt v₀) : New.LocField v₀))⁻¹ * Γ *
          treeVert v₀ (r : ℤ) ((Quotient.out x_bar : New.LocInt v₀) : New.LocField v₀))) =
      if r = d then -((v₀.q : ℂ) ^ (d / 2)) / ((v₀.q : ℂ) - 1)
      else if r % 2 = 1 then (v₀.q : ℂ) ^ (r / 2)
      else 0 := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  let C : Matrix (Fin 2) (Fin 2) K := !![0, -n; 1, t]
  have hq0 : (v₀.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v₀.q_ne_zero
  have hqm1 : (v₀.q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v₀.one_lt_q.ne')
  let h := (r + 1) / 2
  have hh_pos : 1 ≤ h := by dsimp [h]; omega
  have hhr : h ≤ r := by dsimp [h]; omega
  have hpoly_le_iff (a : R) :
      Valued.v ((a : K) ^ 2 - t * (a : K) + n) ≤ WithZero.exp (-(r : ℤ)) ↔
        Valued.v (a : K) ≤ WithZero.exp (-((h : ℕ) : ℤ)) := by
    constructor
    · intro hp
      by_contra! hgt
      have ha_ne0 : Valued.v (a : K) ≠ 0 := (lt_of_le_of_lt (by simp) hgt).ne'
      obtain ⟨ga, hga⟩ := WithZero.ne_zero_iff_exists.mp ha_ne0
      rw [← hga, WithZero.exp, WithZero.coe_lt_coe] at hgt
      have hga_gt : -(h : ℤ) < Multiplicative.toAdd ga := Multiplicative.toAdd_lt.mpr hgt
      have hga_le0 : Multiplicative.toAdd ga ≤ 0 := by
        have := New.mem_LocInt.mp a.2
        rw [← hga, ← WithZero.coe_one, WithZero.coe_le_coe] at this
        exact Multiplicative.toAdd_le.mpr this
      have hh : h = (r + 1) / 2 := rfl
      have h2a_gt : -(r : ℤ) < 2 * Multiplicative.toAdd ga := by omega
      have ha2_gt_r : WithZero.exp (-(r : ℤ)) < Valued.v ((a : K) ^ 2) := by
        rw [map_pow, ← hga, ← WithZero.coe_pow, WithZero.exp, WithZero.coe_lt_coe]
        exact Multiplicative.toAdd_lt.mp (by simpa [toAdd_pow, nsmul_eq_mul] using h2a_gt)
      have hlt_n : Valued.v n < Valued.v ((a : K) ^ 2) := by
        rw [hy_nrd]
        exact (WithZero.exp_le_exp.mpr (by omega : -(d : ℤ) ≤ -(r : ℤ))).trans_lt ha2_gt_r
      have hlt_ta : Valued.v (-t * (a : K)) < Valued.v ((a : K) ^ 2) := by
        rw [neg_mul, Valuation.map_neg, map_mul, map_pow, sq]
        have ht_lt_a : Valued.v t < Valued.v (a : K) := by
          refine ht_ord.trans_lt ?_
          rw [← hga, WithZero.exp, WithZero.coe_lt_coe]
          exact Multiplicative.toAdd_lt.mp (by rw [toAdd_ofAdd]; omega)
        exact mul_lt_mul_of_pos_right ht_lt_a (pos_iff_ne_zero.mpr ha_ne0)
      have hlt_rest : Valued.v (-t * (a : K) + n) < Valued.v ((a : K) ^ 2) :=
        (Valuation.map_add _ _ _).trans_lt (max_lt hlt_ta hlt_n)
      have heq_v : Valued.v ((a : K) ^ 2 - t * (a : K) + n) = Valued.v ((a : K) ^ 2) := by
        rw [show (a : K) ^ 2 - t * (a : K) + n = (-t * (a : K) + n) + (a : K) ^ 2 by ring]
        exact v_add_eq_right_of_lt hlt_rest
      rw [heq_v] at hp
      exact not_lt_of_ge hp ha2_gt_r
    · intro ha_le
      have h1 : Valued.v ((a : K) ^ 2) ≤ WithZero.exp (-(r : ℤ)) := by
        rw [map_pow]
        calc Valued.v (a : K) ^ 2 ≤ (WithZero.exp (-(h : ℤ))) ^ 2 := pow_le_pow_left₀ zero_le ha_le 2
          _ = WithZero.exp (-(2 * (h : ℤ))) := by rw [← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; ring
          _ ≤ WithZero.exp (-(r : ℤ)) := WithZero.exp_le_exp.mpr (by dsimp [h]; omega)
      have h2 : Valued.v (t * (a : K)) ≤ WithZero.exp (-(r : ℤ)) := by
        rw [map_mul]
        calc Valued.v t * Valued.v (a : K)
            ≤ WithZero.exp (-(((d + 1) / 2 : ℕ) : ℤ)) * WithZero.exp (-(h : ℤ)) := mul_le_mul' ht_ord ha_le
          _ ≤ WithZero.exp (-(r : ℤ)) := by rw [← WithZero.exp_add, WithZero.exp_le_exp]; dsimp [h]; omega
      have h3 : Valued.v n ≤ WithZero.exp (-(r : ℤ)) := by
        rw [hy_nrd, WithZero.exp_le_exp]; omega
      exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le h1 h2)) h3)
  let q_hom : (R ⧸ locIntPowAdd v₀ r) →+ (R ⧸ locIntPowAdd v₀ h) :=
    QuotientAddGroup.map (locIntPowAdd v₀ r) (locIntPowAdd v₀ h) (AddMonoidHom.id _)
      fun _ hx ↦ le_trans hx (WithZero.exp_le_exp.mpr (by omega))
  have hker_iff (x_bar : R ⧸ locIntPowAdd v₀ r) :
      x_bar ∈ q_hom.ker ↔ Valued.v ((Quotient.out x_bar : R) : K) ≤ WithZero.exp (-(h : ℤ)) := by
    rw [AddMonoidHom.mem_ker]
    have hmk : q_hom x_bar = QuotientAddGroup.mk (Quotient.out x_bar) := by
      conv_lhs => rw [← QuotientAddGroup.out_eq' x_bar]
      rfl
    rw [hmk, qag_eq_zero_iff]; rfl
  have hsupp_r : ∀ x_bar : R ⧸ locIntPowAdd v₀ r, x_bar ∉ q_hom.ker →
      fGL2 v₀ m hm ω u hu c₀
        ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K))⁻¹ * Γ *
          treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K)) = 0 := by
    intro x_bar hnot
    have hnot_H : (treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K))⁻¹ * Γ *
        treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K) ∉ H_GL2 v₀ m := by
      intro hmem
      have h01 := (ell_companion_H_iff v₀ m hm ht1 hn1 hΓ_eq _).mp hmem 0 1
      rw [treeVert_conj_companion] at h01
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Valuation.map_neg, map_mul, v_varpi_zpow, neg_neg] at h01
      have hle_exp : Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n) ≤
          WithZero.exp (-(r : ℤ)) := by
        calc Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)
            = WithZero.exp (-(r : ℤ)) *
                (WithZero.exp (r : ℤ) * Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)) := by
                  rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (-(r : ℤ)) * 1 := mul_le_mul_of_nonneg_left h01 zero_le
          _ = WithZero.exp (-(r : ℤ)) := mul_one _
      exact hnot ((hker_iff x_bar).mpr ((hpoly_le_iff (Quotient.out x_bar)).mp hle_exp))
    rw [fGL2, dite_eq_right hnot_H]
  have hker_le (x_bar : R ⧸ locIntPowAdd v₀ r) (hx : x_bar ∈ q_hom.ker) :
      ∀ i j : Fin 2, Valued.v (((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K)).inv * C *
        (treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K)).1) i j) ≤ 1 := by
    have hx_le := (hker_iff x_bar).mp hx
    have h01 := (hpoly_le_iff (Quotient.out x_bar)).mpr hx_le
    rw [treeVert_conj_companion]
    intro i j; fin_cases i <;> fin_cases j
    · change Valued.v ((Quotient.out x_bar : R) : K) ≤ 1
      exact hx_le.trans (WithZero.exp_le_exp.mpr (by omega))
    · change Valued.v (-ϖ ^ (-(r : ℤ)) * (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)) ≤ 1
      rw [neg_mul, Valuation.map_neg, map_mul, v_varpi_zpow, neg_neg]
      calc WithZero.exp (r : ℤ) * Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)
          ≤ WithZero.exp (r : ℤ) * WithZero.exp (-(r : ℤ)) := mul_le_mul_of_nonneg_left h01 zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · change Valued.v (ϖ ^ (r : ℤ)) ≤ 1
      rw [v_varpi_zpow, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    · change Valued.v (t - ((Quotient.out x_bar : R) : K)) ≤ 1
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · exact ht_ord.trans (WithZero.exp_le_exp.mpr (by omega))
      · exact hx_le.trans (WithZero.exp_le_exp.mpr (by omega))
  have hker_eval (x_bar : R ⧸ locIntPowAdd v₀ r) (hx : x_bar ∈ q_hom.ker) :
      let a : K := ((Quotient.out x_bar : R) : K)
      let z01 := -ϖ ^ (-(r : ℤ)) * (a ^ 2 - t * a + n)
      fGL2 v₀ m hm ω u hu c₀ ((treeVert v₀ (r : ℤ) a)⁻¹ * Γ * treeVert v₀ (r : ℤ) a) =
        if Valued.v z01 < 1 then 1 else -((v₀.q : ℂ) - 1)⁻¹ := by
    intro a z01
    have hle := hker_le x_bar hx
    rw [ell_companion_conj_eval v₀ m hm ω u hu c₀ hc₀ ht1 hn1 hΓ_eq (treeVert v₀ (r : ℤ) a) hle]
    have hx_le := (hker_iff x_bar).mp hx
    have ha_lt : Valued.v a < 1 := hx_le.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
    have h10_lt : Valued.v (ϖ ^ (r : ℤ)) < 1 := by
      rw [v_varpi_zpow, WithZero.exp_lt_one_iff]; omega
    have h11_lt : Valued.v (t - a) < 1 := (Valuation.map_sub _ _ _).trans_lt (max_lt
      (ht_ord.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))) ha_lt)
    have hres01 : ∀ (x01 : R), (x01 : K) = z01 →
        (Matrix.of fun i j ↦ IsLocalRing.residue R ⟨((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) i j,
          New.mem_LocInt.mpr (hle i j)⟩) = !![0, IsLocalRing.residue R x01; 0, 0] := by
      intro x01 hx01
      refine mat_fin2_ext ?_ ?_ ?_ ?_
      · change IsLocalRing.residue R ⟨((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) 0 0, _⟩ = 0
        rw [residue_eq_zero_iff_v_lt_one]
        change Valued.v (((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) 0 0) < 1
        rw [treeVert_conj_companion]
        exact ha_lt
      · change IsLocalRing.residue R ⟨((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) 0 1, _⟩ =
          IsLocalRing.residue R x01
        congr 1; apply Subtype.ext
        change ((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) 0 1 = (x01 : K)
        rw [treeVert_conj_companion, hx01]; rfl
      · change IsLocalRing.residue R ⟨((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) 1 0, _⟩ = 0
        rw [residue_eq_zero_iff_v_lt_one]
        change Valued.v (((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) 1 0) < 1
        rw [treeVert_conj_companion]
        exact h10_lt
      · change IsLocalRing.residue R ⟨((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) 1 1, _⟩ = 0
        rw [residue_eq_zero_iff_v_lt_one]
        change Valued.v (((treeVert v₀ (r : ℤ) a).inv * C * (treeVert v₀ (r : ℤ) a).1) 1 1) < 1
        rw [treeVert_conj_companion]
        exact h11_lt
    let x01 : R := ⟨z01, New.mem_LocInt.mpr (by
      have h := hle 0 1; rw [treeVert_conj_companion] at h; exact h)⟩
    rw [hres01 x01 rfl]
    by_cases hlt1 : Valued.v z01 < 1
    · rw [ite_eq_left hlt1]
      have hr01 : IsLocalRing.residue R x01 = 0 := (residue_eq_zero_iff_v_lt_one x01).mpr hlt1
      rw [hr01, show !![(0 : New.ResField v₀), 0; 0, 0] =
        (0 : New.ResField v₀) • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) from
          mat_fin2_ext (by simp) (by simp) (by simp) (by simp),
        obSum_scalar v₀ u c₀ hc₀ 0, map_zero, toMul_zero, Units.val_one, inv_one, mul_one]
      field_simp [hq0, hqm1]
    · rw [ite_eq_right (fun h ↦ absurd h hlt1)]
      have hr01 : IsLocalRing.residue R x01 ≠ 0 := fun h0 ↦
        hlt1 ((residue_eq_zero_iff_v_lt_one x01).mp h0)
      rw [show !![(0 : New.ResField v₀), IsLocalRing.residue R x01; 0, 0] =
        (0 : New.ResField v₀) • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) +
          !![0, IsLocalRing.residue R x01; 0, 0] from
          mat_fin2_ext (by simp) (by simp) (by simp) (by simp),
        obSum_nilp v₀ u hu_ne c₀ hc₀ 0 hr01, map_zero, toMul_zero, Units.val_one, inv_one, mul_one]
      field_simp [hq0, hqm1]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x_bar ↦ x_bar ∈ q_hom.ker))
    (fun x_bar _ hx ↦ hsupp_r x_bar (by simpa using hx))]
  have hcard_ker : (Finset.univ.filter fun x_bar : R ⧸ locIntPowAdd v₀ r ↦ x_bar ∈ q_hom.ker).card =
      v₀.q ^ (r - h) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_locInt_quot_ker hhr
  by_cases hrd_eq : r = d
  · subst hrd_eq
    rw [ite_eq_left rfl]
    have hconst : ∀ x_bar ∈ Finset.univ.filter (fun x_bar : R ⧸ locIntPowAdd v₀ r ↦ x_bar ∈ q_hom.ker),
        fGL2 v₀ m hm ω u hu c₀
          ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K))⁻¹ * Γ *
            treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K)) = -((v₀.q : ℂ) - 1)⁻¹ := by
      intro x_bar hx
      have hx' : x_bar ∈ q_hom.ker := (Finset.mem_filter.mp hx).2
      rw [hker_eval x_bar hx']
      have hnot_lt : ¬ Valued.v (-ϖ ^ (-(r : ℤ)) * (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)) < 1 := by
        have hge := hy_min (Quotient.out x_bar)
        rw [neg_mul, Valuation.map_neg, map_mul, v_varpi_zpow, neg_neg]
        exact not_lt_of_ge (by
          calc 1 = WithZero.exp (r : ℤ) * WithZero.exp (-(r : ℤ)) := by rw [← WithZero.exp_add]; simp
            _ ≤ WithZero.exp (r : ℤ) * Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n) :=
                mul_le_mul_of_nonneg_left hge zero_le)
      exact ite_eq_right (fun h ↦ absurd h hnot_lt)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_ker, nsmul_eq_mul,
      show r - h = r / 2 by dsimp [h]; omega, Nat.cast_pow]
    ring
  · rw [ite_eq_right (fun h ↦ absurd h hrd_eq)]
    have hr_lt_d : r < d := lt_of_le_of_ne hrd hrd_eq
    by_cases hodd : r % 2 = 1
    · rw [ite_eq_left hodd]
      have hconst : ∀ x_bar ∈ Finset.univ.filter (fun x_bar : R ⧸ locIntPowAdd v₀ r ↦ x_bar ∈ q_hom.ker),
          fGL2 v₀ m hm ω u hu c₀
            ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K))⁻¹ * Γ *
              treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K)) = 1 := by
        intro x_bar hx
        have hx' : x_bar ∈ q_hom.ker := (Finset.mem_filter.mp hx).2
        rw [hker_eval x_bar hx']
        have hlt1 : Valued.v (-ϖ ^ (-(r : ℤ)) * (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)) < 1 := by
          have hx_le := (hker_iff x_bar).mp hx'
          rw [neg_mul, Valuation.map_neg, map_mul, v_varpi_zpow, neg_neg]
          have ha2 : Valued.v (((Quotient.out x_bar : R) : K) ^ 2) ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := by
            rw [map_pow]
            calc Valued.v ((Quotient.out x_bar : R) : K) ^ 2 ≤ (WithZero.exp (-(h : ℤ))) ^ 2 :=
                  pow_le_pow_left₀ zero_le hx_le 2
              _ = WithZero.exp (-(2 * (h : ℤ))) := by rw [← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; ring
              _ ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := WithZero.exp_le_exp.mpr (by dsimp [h]; omega)
          have hta : Valued.v (t * ((Quotient.out x_bar : R) : K)) ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := by
            rw [map_mul]
            calc Valued.v t * Valued.v ((Quotient.out x_bar : R) : K)
                ≤ WithZero.exp (-(((d + 1) / 2 : ℕ) : ℤ)) * WithZero.exp (-(h : ℤ)) :=
                  mul_le_mul' ht_ord hx_le
              _ ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := by
                  rw [← WithZero.exp_add, WithZero.exp_le_exp]; dsimp [h]; omega
          have hn_le : Valued.v n ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := by
            rw [hy_nrd, WithZero.exp_le_exp]; omega
          have hpoly_lt : Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n) ≤
              WithZero.exp (-((r + 1 : ℕ) : ℤ)) :=
            (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le ha2 hta)) hn_le)
          calc WithZero.exp (r : ℤ) * Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)
              ≤ WithZero.exp (r : ℤ) * WithZero.exp (-((r + 1 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left hpoly_lt zero_le
            _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
            _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
        exact ite_eq_left hlt1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_ker, nsmul_eq_mul, mul_one,
        show r - h = r / 2 by dsimp [h]; omega]
      push_cast; rfl
    · rw [ite_eq_right (fun h ↦ absurd h hodd)]
      have heven : r % 2 = 0 := by omega
      have hh_eq : h = r / 2 := by dsimp [h]; omega
      have hh1_le : h + 1 ≤ r := by omega
      let q_hom1 : (R ⧸ locIntPowAdd v₀ r) →+ (R ⧸ locIntPowAdd v₀ (h + 1)) :=
        QuotientAddGroup.map (locIntPowAdd v₀ r) (locIntPowAdd v₀ (h + 1)) (AddMonoidHom.id _)
          fun _ hx ↦ le_trans hx (WithZero.exp_le_exp.mpr (by omega))
      have hker1_iff (x_bar : R ⧸ locIntPowAdd v₀ r) :
          x_bar ∈ q_hom1.ker ↔ Valued.v ((Quotient.out x_bar : R) : K) ≤ WithZero.exp (-((h + 1 : ℕ) : ℤ)) := by
        rw [AddMonoidHom.mem_ker]
        have hmk : q_hom1 x_bar = QuotientAddGroup.mk (Quotient.out x_bar) := by
          conv_lhs => rw [← QuotientAddGroup.out_eq' x_bar]
          rfl
        rw [hmk, qag_eq_zero_iff]; rfl
      let S_ker := Finset.univ.filter fun x_bar : R ⧸ locIntPowAdd v₀ r ↦ x_bar ∈ q_hom.ker
      let S_ker1 := Finset.univ.filter fun x_bar : R ⧸ locIntPowAdd v₀ r ↦ x_bar ∈ q_hom1.ker
      have hS1_sub : S_ker1 ⊆ S_ker := fun x hx ↦ by
        simp only [S_ker, S_ker1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hker_iff]; rw [hker1_iff] at hx
        exact hx.trans (WithZero.exp_le_exp.mpr (by omega))
      have hcard_ker1 : S_ker1.card = v₀.q ^ (r - (h + 1)) := by
        dsimp only [S_ker1]
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_locInt_quot_ker hh1_le
      have hval_in : ∀ x_bar ∈ S_ker1,
          fGL2 v₀ m hm ω u hu c₀
            ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K))⁻¹ * Γ *
              treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K)) = 1 := by
        intro x_bar hx
        have hx1 : x_bar ∈ q_hom1.ker := (Finset.mem_filter.mp hx).2
        have hx0 : x_bar ∈ q_hom.ker := (Finset.mem_filter.mp (hS1_sub hx)).2
        rw [hker_eval x_bar hx0]
        have hx_le := (hker1_iff x_bar).mp hx1
        have ha2 : Valued.v (((Quotient.out x_bar : R) : K) ^ 2) ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := by
          rw [map_pow]
          calc Valued.v ((Quotient.out x_bar : R) : K) ^ 2 ≤ (WithZero.exp (-((h + 1 : ℕ) : ℤ))) ^ 2 :=
                pow_le_pow_left₀ zero_le hx_le 2
            _ = WithZero.exp (-(2 * ((h + 1 : ℕ) : ℤ))) := by
                rw [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, Nat.cast_ofNat]
            _ ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
        have hta : Valued.v (t * ((Quotient.out x_bar : R) : K)) ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := by
          rw [map_mul]
          calc Valued.v t * Valued.v ((Quotient.out x_bar : R) : K)
              ≤ WithZero.exp (-(((d + 1) / 2 : ℕ) : ℤ)) * WithZero.exp (-((h + 1 : ℕ) : ℤ)) :=
                mul_le_mul' ht_ord hx_le
            _ ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega
        have hn_le : Valued.v n ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := by
          rw [hy_nrd, WithZero.exp_le_exp]; omega
        have hlt1 : Valued.v (-ϖ ^ (-(r : ℤ)) * (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)) < 1 := by
          rw [neg_mul, Valuation.map_neg, map_mul, v_varpi_zpow, neg_neg]
          have hpoly := (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le ha2 hta)) hn_le)
          calc WithZero.exp (r : ℤ) * Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)
              ≤ WithZero.exp (r : ℤ) * WithZero.exp (-((r + 1 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left hpoly zero_le
            _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
            _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
        exact ite_eq_left hlt1
      have hval_out : ∀ x_bar ∈ S_ker \ S_ker1,
          fGL2 v₀ m hm ω u hu c₀
            ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K))⁻¹ * Γ *
              treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K)) = -((v₀.q : ℂ) - 1)⁻¹ := by
        intro x_bar hx
        obtain ⟨hx0_m, hx1_m⟩ := Finset.mem_sdiff.mp hx
        have hx0 : x_bar ∈ q_hom.ker := (Finset.mem_filter.mp hx0_m).2
        have hx1 : x_bar ∉ q_hom1.ker := fun h' ↦ hx1_m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        rw [hker_eval x_bar hx0]
        have hx_le := (hker_iff x_bar).mp hx0
        have hx_gt : WithZero.exp (-((h + 1 : ℕ) : ℤ)) < Valued.v ((Quotient.out x_bar : R) : K) :=
          lt_of_not_ge (fun hle ↦ hx1 ((hker1_iff x_bar).mpr hle))
        have ha_eq : Valued.v ((Quotient.out x_bar : R) : K) = WithZero.exp (-(h : ℤ)) := by
          refine le_antisymm hx_le ?_
          have hne0 : Valued.v ((Quotient.out x_bar : R) : K) ≠ 0 :=
            (lt_of_le_of_lt (by simp) hx_gt).ne'
          obtain ⟨ga, hga⟩ := WithZero.ne_zero_iff_exists.mp hne0
          rw [← hga, WithZero.exp, WithZero.coe_lt_coe] at hx_gt
          rw [← hga, WithZero.exp, WithZero.coe_le_coe]
          have hlt : Multiplicative.toAdd (Multiplicative.ofAdd (-((h + 1 : ℕ) : ℤ))) < Multiplicative.toAdd ga :=
            Multiplicative.toAdd_lt.mp hx_gt
          rw [toAdd_ofAdd] at hlt
          have h1 : -((h + 1 : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd ga := hlt
          exact Multiplicative.toAdd_le.mp (by rw [toAdd_ofAdd]; omega)
        have ha2_eq : Valued.v (((Quotient.out x_bar : R) : K) ^ 2) = WithZero.exp (-(r : ℤ)) := by
          rw [map_pow, ha_eq, ← WithZero.exp_nsmul, nsmul_eq_mul]
          congr 1; omega
        have hta_lt : Valued.v (-t * ((Quotient.out x_bar : R) : K)) < WithZero.exp (-(r : ℤ)) := by
          rw [neg_mul, Valuation.map_neg, map_mul, ha_eq]
          calc Valued.v t * WithZero.exp (-(h : ℤ))
              ≤ WithZero.exp (-(((d + 1) / 2 : ℕ) : ℤ)) * WithZero.exp (-(h : ℤ)) :=
                mul_le_mul_of_nonneg_right ht_ord zero_le
            _ < WithZero.exp (-(r : ℤ)) := by rw [← WithZero.exp_add, WithZero.exp_lt_exp]; omega
        have hn_lt : Valued.v n < WithZero.exp (-(r : ℤ)) := by
          rw [hy_nrd, WithZero.exp_lt_exp]; omega
        have hpoly_eq : Valued.v (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n) =
            WithZero.exp (-(r : ℤ)) := by
          rw [show ((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n =
            (-t * ((Quotient.out x_bar : R) : K) + n) + ((Quotient.out x_bar : R) : K) ^ 2 by ring]
          rw [v_add_eq_right_of_lt ((Valuation.map_add _ _ _).trans_lt (max_lt (hta_lt.trans_eq ha2_eq.symm)
            (hn_lt.trans_eq ha2_eq.symm)))]
          exact ha2_eq
        have hnot_lt : ¬ Valued.v (-ϖ ^ (-(r : ℤ)) * (((Quotient.out x_bar : R) : K) ^ 2 - t * ((Quotient.out x_bar : R) : K) + n)) < 1 := by
          rw [neg_mul, Valuation.map_neg, map_mul, v_varpi_zpow, neg_neg, hpoly_eq, ← WithZero.exp_add,
            add_neg_cancel, WithZero.exp_zero]
          exact lt_irrefl 1
        exact ite_eq_right (fun h ↦ absurd h hnot_lt)
      rw [← Finset.sum_sdiff hS1_sub, Finset.sum_congr rfl hval_in, Finset.sum_congr rfl hval_out,
        Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset hS1_sub, hcard_ker, hcard_ker1,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hexp1 : r - h = (r - (h + 1)) + 1 := by omega
      have hsub_le : v₀.q ^ (r - (h + 1)) ≤ v₀.q ^ (r - (h + 1)) * v₀.q :=
        Nat.le_mul_of_pos_right _ v₀.q_pos
      rw [hexp1, pow_succ, Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_pow]
      field_simp [hqm1]; ring

end OrbitalMatching

end Lib.HilbertGalois.LDM
