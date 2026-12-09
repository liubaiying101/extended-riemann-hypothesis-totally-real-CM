module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP54
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP60
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_w_Lmin_sum_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ L_min L_max : ℕ) {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ_eff : GL (Fin 2) (New.LocField w))
    (hnorm_eff : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ_eff * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ_eff)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    {a₀ b₀ : New.LocField w}
    (hγ : γ_eff.1 = !![a₀, b₀ * New.locMap (algebraMap F (quadExtField F d)) rfl Δ; b₀, a₀])
    (ha₀_le : Valued.v a₀ ≤ 1)
    (hb₀_v : Valued.v b₀ = WithZero.exp (L_min : ℤ))
    (hγ_det : Valued.v (γ_eff.det : New.LocField w) = WithZero.exp (-(k : ℤ)))
    (himpossible : ∀ (ℓ_tot : ℤ) (z : New.LocField w),
      (L_min : ℤ) ≤ ℓ_tot →
      Valued.v z ≤ WithZero.exp (-(L_min : ℤ)) →
      Valued.v (b₀ * (New.locMap (algebraMap F (quadExtField F d)) rfl Δ -
          z * New.locMap (quadExtGalAut F d).toRingHom hwσ z) +
        a₀ * (New.locMap (quadExtGalAut F d).toRingHom hwσ z - z)) ≤ WithZero.exp (-ℓ_tot) →
      ℓ_tot ≤ (L_min + L_max : ℤ)) :
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let ι := New.locMap (algebraMap F (quadExtField F d)) rfl
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ_eff
    let c_Δ : ℕ := if Even d_Δ then 1 else 2
    let B₀_w := locIntBallSubgroup w 0
    let P_w (z : New.LocField w) (ℓ_tot : ℤ) : Prop :=
      Valued.v (b₀ * (ι Δ - z * σ z) + a₀ * (σ z - z)) ≤ WithZero.exp (-ℓ_tot)
    (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ_eff * σ_loc q.out)) =
    2 * ∑ j : Fin (L_max + 1),
      (Nat.card {z' : B₀_w ⧸ (locIntBallSubgroup w (j.val : ℤ)).addSubgroupOf B₀_w //
        P_w ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1) ((L_min + j.val : ℕ) : ℤ)} : ℂ) := by
  intro σ σ_loc ι K_w Z_γ c_Δ B₀_w P_w
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have hdet_conj_w (g : GL (Fin 2) (New.LocField w)) :
      Valued.v ((g⁻¹ * γ_eff * σ_loc g).det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      map_mul, map_mul, map_inv₀, show ((σ_loc g).det : New.LocField w) = σ (g.det : New.LocField w) from by
        change (g.1.map σ).det = σ g.1.det; rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp [map_sub, map_mul],
      hσv, mul_right_comm, inv_mul_cancel₀ (Valued.v.zero_iff.not.mpr g.det.ne_zero), one_mul, hγ_det]
  let Pw := glUpperBot w (π ^ (L_min : ℤ)) 1 0
  have hPw_mul (j : ℤ) (z' : New.LocField w) :
      Pw * glUpperBot w (π ^ j) 1 z' =
        glUpperBot w (π ^ ((L_min : ℤ) + j)) 1 ((π : New.LocField w) ^ (L_min : ℤ) * z') := by
    apply Units.ext; refine Matrix.ext fun i j' ↦ ?_
    rw [Units.val_mul]
    fin_cases i <;> fin_cases j' <;>
      simp [Pw, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two, Units.val_zpow_eq_zpow_val,
        zpow_add₀ π.ne_zero]
  let valid (j_fin : Fin (L_max + 1)) (z' : New.LocField w) : Prop :=
    P_w ((π : New.LocField w) ^ (L_min : ℤ) * z') ((L_min + j_fin.val : ℕ) : ℤ)
  have hπL_v : Valued.v ((π : New.LocField w) ^ (L_min : ℤ)) = WithZero.exp (-(L_min : ℤ)) := by
    rw [map_zpow₀, hπv, ← WithZero.exp_zsmul]; congr 1; simp
  have hvalid_ball (j : ℤ) (z' : New.LocField w)
      (hb : matBallFn w k ((Pw * glUpperBot w (π ^ j) 1 z')⁻¹ * γ_eff *
        σ_loc (Pw * glUpperBot w (π ^ j) 1 z')) = 1) :
      ∃ j_fin : Fin (L_max + 1), j = (j_fin.val : ℤ) ∧ Valued.v z' ≤ 1 ∧ valid j_fin z' := by
    have hint : ∀ r c : Fin 2,
        Valued.v (((Pw * glUpperBot w (π ^ j) 1 z')⁻¹ * γ_eff *
          σ_loc (Pw * glUpperBot w (π ^ j) 1 z')).1 r c) ≤ 1 := by
      dsimp only [matBallFn] at hb
      split_ifs at hb with h
      · exact h.1
      · exact (one_ne_zero hb.symm).elim
    rw [hPw_mul] at hint
    have hmat := (elliptic_w_glUpperBot_conj_mat hσ w hwσ hram hπσ hϖ γ_eff hγ
      ((L_min : ℤ) + j) ((π : New.LocField w) ^ (L_min : ℤ) * z')).1
    have h10 := hint 1 0
    have h11 := hint 1 1
    have h01 := hint 0 1
    rw [hmat] at h10 h11 h01
    change Valued.v ((-1 : New.LocField w) ^ ((L_min : ℤ) + j) * b₀ *
        (π : New.LocField w) ^ ((L_min : ℤ) + j)) ≤ 1 at h10
    change Valued.v (a₀ + b₀ * σ ((π : New.LocField w) ^ (L_min : ℤ) * z')) ≤ 1 at h11
    change Valued.v ((π : New.LocField w) ^ (-((L_min : ℤ) + j)) *
        (b₀ * (ι Δ - ((π : New.LocField w) ^ (L_min : ℤ) * z') *
            σ ((π : New.LocField w) ^ (L_min : ℤ) * z')) +
          a₀ * (σ ((π : New.LocField w) ^ (L_min : ℤ) * z') -
            (π : New.LocField w) ^ (L_min : ℤ) * z'))) ≤ 1 at h01
    have hj_ge0 : 0 ≤ j := by
      rw [map_mul, map_mul, map_zpow₀, Valuation.map_neg, Valuation.map_one, one_zpow, one_mul,
        hb₀_v, map_zpow₀, hπv, ← WithZero.exp_zsmul,
        show ((L_min : ℤ) + j) • (-1 : ℤ) = -((L_min : ℤ) + j) by simp,
        ← WithZero.exp_add, WithZero.exp_le_one_iff] at h10
      omega
    have hz'_le : Valued.v z' ≤ 1 := by
      by_contra! hgt
      have hbz_eq : Valued.v (b₀ * σ ((π : New.LocField w) ^ (L_min : ℤ) * z')) = Valued.v z' := by
        rw [map_mul, hσv, map_mul, hb₀_v, hπL_v, ← mul_assoc, ← WithZero.exp_add,
          add_neg_cancel, WithZero.exp_zero, one_mul]
      have hne : Valued.v a₀ ≠ Valued.v (b₀ * σ ((π : New.LocField w) ^ (L_min : ℤ) * z')) :=
        (ha₀_le.trans_lt (hbz_eq ▸ hgt)).ne
      rw [Valued.v.map_add_of_distinct_val hne, max_eq_right (ha₀_le.trans (hbz_eq ▸ hgt.le)), hbz_eq] at h11
      exact hgt.not_ge h11
    have hv_prod : Valued.v (b₀ * (ι Δ - ((π : New.LocField w) ^ (L_min : ℤ) * z') *
          σ ((π : New.LocField w) ^ (L_min : ℤ) * z')) +
        a₀ * (σ ((π : New.LocField w) ^ (L_min : ℤ) * z') -
          (π : New.LocField w) ^ (L_min : ℤ) * z')) ≤ WithZero.exp (-((L_min : ℤ) + j)) := by
      rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
        show (-((L_min : ℤ) + j)) • (-1 : ℤ) = (L_min : ℤ) + j by simp] at h01
      have hm := mul_le_mul_of_nonneg_left h01 (WithZero.exp_pos (a := -((L_min : ℤ) + j))).le
      rwa [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul, mul_one] at hm
    have hz_le : Valued.v ((π : New.LocField w) ^ (L_min : ℤ) * z') ≤ WithZero.exp (-(L_min : ℤ)) := by
      rw [map_mul, hπL_v]
      exact (mul_le_mul_of_nonneg_left hz'_le WithZero.exp_pos.le).trans_eq (mul_one _)
    have hj_le := himpossible ((L_min : ℤ) + j) ((π : New.LocField w) ^ (L_min : ℤ) * z')
      (by omega) hz_le hv_prod
    have hj_nat_lt : j.toNat < L_max + 1 := by omega
    refine ⟨⟨j.toNat, hj_nat_lt⟩, (Int.toNat_of_nonneg hj_ge0).symm, hz'_le, ?_⟩
    dsimp only [valid, P_w]
    rwa [show ((L_min + j.toNat : ℕ) : ℤ) = (L_min : ℤ) + j by omega]
  have hvalid_cong (j_fin : Fin (L_max + 1)) (z₁' z₂' : New.LocField w)
      (hz₁' : Valued.v z₁' ≤ 1) (hz₂' : Valued.v z₂' ≤ 1)
      (hdiff : Valued.v (z₁' - z₂') ≤ WithZero.exp (-(j_fin.val : ℤ))) :
      valid j_fin z₁' ↔ valid j_fin z₂' := by
    let z₁ := (π : New.LocField w) ^ (L_min : ℤ) * z₁'
    let z₂ := (π : New.LocField w) ^ (L_min : ℤ) * z₂'
    have hz₁_le : Valued.v z₁ ≤ WithZero.exp (-(L_min : ℤ)) := by
      dsimp only [z₁]; rw [map_mul, hπL_v]
      exact (mul_le_mul_of_nonneg_left hz₁' WithZero.exp_pos.le).trans_eq (mul_one _)
    have hz₂_le : Valued.v z₂ ≤ WithZero.exp (-(L_min : ℤ)) := by
      dsimp only [z₂]; rw [map_mul, hπL_v]
      exact (mul_le_mul_of_nonneg_left hz₂' WithZero.exp_pos.le).trans_eq (mul_one _)
    have hdz : Valued.v (z₁ - z₂) ≤ WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) := by
      dsimp only [z₁, z₂]; rw [← mul_sub, map_mul, hπL_v]
      calc WithZero.exp (-(L_min : ℤ)) * Valued.v (z₁' - z₂')
          ≤ WithZero.exp (-(L_min : ℤ)) * WithZero.exp (-(j_fin.val : ℤ)) :=
            mul_le_mul_of_nonneg_left hdiff WithZero.exp_pos.le
        _ = WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    have hdiff_expr :
        Valued.v ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) ≤
          WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) := by
      have heq : (b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁)) =
          b₀ * ((z₁ - z₂) * σ z₁ + z₂ * σ (z₁ - z₂)) + a₀ * (σ (z₂ - z₁) - (z₂ - z₁)) := by
        rw [map_sub, map_sub]; ring
      rw [heq]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, hb₀_v]
        have h1 : Valued.v ((z₁ - z₂) * σ z₁) ≤ WithZero.exp (-(L_min : ℤ)) *
            WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) := by
          rw [map_mul, hσv, mul_comm]
          exact mul_le_mul hz₁_le hdz zero_le WithZero.exp_pos.le
        have h2 : Valued.v (z₂ * σ (z₁ - z₂)) ≤ WithZero.exp (-(L_min : ℤ)) *
            WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) := by
          rw [map_mul, hσv]
          exact mul_le_mul hz₂_le hdz zero_le WithZero.exp_pos.le
        have hsum := (Valuation.map_add _ _ _).trans (max_le h1 h2)
        calc WithZero.exp (L_min : ℤ) * Valued.v ((z₁ - z₂) * σ z₁ + z₂ * σ (z₁ - z₂))
            ≤ WithZero.exp (L_min : ℤ) *
                (WithZero.exp (-(L_min : ℤ)) * WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ))) :=
              mul_le_mul_of_nonneg_left hsum WithZero.exp_pos.le
          _ = WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) := by
              rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
      · rw [map_mul]
        have h3 : Valued.v (σ (z₂ - z₁) - (z₂ - z₁)) ≤ WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) := by
          rw [sub_eq_add_neg]
          refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [hσv, show z₂ - z₁ = -(z₁ - z₂) by ring, Valuation.map_neg]; exact hdz
          · rw [Valuation.map_neg, show z₂ - z₁ = -(z₁ - z₂) by ring, Valuation.map_neg]; exact hdz
        calc Valued.v a₀ * Valued.v (σ (z₂ - z₁) - (z₂ - z₁))
            ≤ 1 * WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) :=
              mul_le_mul ha₀_le h3 zero_le zero_le_one
          _ = WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) := one_mul _
    constructor <;> intro hv
    · dsimp only [valid, P_w] at hv ⊢
      rw [show b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂) =
          (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁)) +
            ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
              (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) by ring]
      exact (Valuation.map_add _ _ _).trans (max_le hv hdiff_expr)
    · dsimp only [valid, P_w] at hv ⊢
      rw [show b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁) =
          (b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
              (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le hv (by rw [Valuation.map_neg]; exact hdiff_expr))
  have hball_valid (j_fin : Fin (L_max + 1)) (z' : New.LocField w)
      (hz' : Valued.v z' ≤ 1) (hv : valid j_fin z') :
      matBallFn w k ((Pw * glUpperBot w (π ^ (j_fin.val : ℤ)) 1 z')⁻¹ * γ_eff *
        σ_loc (Pw * glUpperBot w (π ^ (j_fin.val : ℤ)) 1 z')) = 1 := by
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨?_, hdet_conj_w _⟩)
    rw [hPw_mul, (elliptic_w_glUpperBot_conj_mat hσ w hwσ hram hπσ hϖ γ_eff hγ
      ((L_min : ℤ) + (j_fin.val : ℤ)) ((π : New.LocField w) ^ (L_min : ℤ) * z')).1]
    have hbz_le : Valued.v (b₀ * ((π : New.LocField w) ^ (L_min : ℤ) * z')) ≤ 1 := by
      rw [map_mul, map_mul, hb₀_v, hπL_v, ← mul_assoc, ← WithZero.exp_add,
        add_neg_cancel, WithZero.exp_zero, one_mul]
      exact hz'
    have hbσz_le : Valued.v (b₀ * σ ((π : New.LocField w) ^ (L_min : ℤ) * z')) ≤ 1 := by
      rw [map_mul, hσv, ← map_mul]; exact hbz_le
    intro r c; fin_cases r <;> fin_cases c
    · change Valued.v ((-1 : New.LocField w) ^ ((L_min : ℤ) + (j_fin.val : ℤ)) *
        (a₀ - b₀ * ((π : New.LocField w) ^ (L_min : ℤ) * z'))) ≤ 1
      rw [map_mul, map_zpow₀, Valuation.map_neg, Valuation.map_one, one_zpow, one_mul, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le ha₀_le (by rw [Valuation.map_neg]; exact hbz_le))
    · change Valued.v ((π : New.LocField w) ^ (-((L_min : ℤ) + (j_fin.val : ℤ))) *
        (b₀ * (ι Δ - ((π : New.LocField w) ^ (L_min : ℤ) * z') *
            σ ((π : New.LocField w) ^ (L_min : ℤ) * z')) +
          a₀ * (σ ((π : New.LocField w) ^ (L_min : ℤ) * z') -
            (π : New.LocField w) ^ (L_min : ℤ) * z'))) ≤ 1
      rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
        show (-((L_min : ℤ) + (j_fin.val : ℤ))) • (-1 : ℤ) = ((L_min + j_fin.val : ℕ) : ℤ) by simp]
      calc WithZero.exp ((L_min + j_fin.val : ℕ) : ℤ) * Valued.v _
          ≤ WithZero.exp ((L_min + j_fin.val : ℕ) : ℤ) * WithZero.exp (-((L_min + j_fin.val : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left hv WithZero.exp_pos.le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · change Valued.v ((-1 : New.LocField w) ^ ((L_min : ℤ) + (j_fin.val : ℤ)) * b₀ *
        (π : New.LocField w) ^ ((L_min : ℤ) + (j_fin.val : ℤ))) ≤ 1
      rw [map_mul, map_mul, map_zpow₀, Valuation.map_neg, Valuation.map_one, one_zpow, one_mul,
        hb₀_v, map_zpow₀, hπv, ← WithZero.exp_zsmul,
        show ((L_min : ℤ) + (j_fin.val : ℤ)) • (-1 : ℤ) = -((L_min : ℤ) + (j_fin.val : ℤ)) by simp,
        ← WithZero.exp_add, WithZero.exp_le_one_iff]
      omega
    · change Valued.v (a₀ + b₀ * σ ((π : New.LocField w) ^ (L_min : ℤ) * z')) ≤ 1
      exact (Valuation.map_add _ _ _).trans (max_le ha₀_le hbσz_le)
  exact elliptic_w_sum_eq hd hd8 hσ w hwσ hram k d_Δ hΔ_ns hΔ_v δ₀ hδ₀ γ_eff hnorm_eff
    hπv hπσ Pw L_max valid hvalid_ball hvalid_cong hball_valid

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
