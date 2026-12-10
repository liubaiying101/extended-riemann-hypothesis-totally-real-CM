module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
import Lib.HilbertModularForms.Eisenstein.Analytic.InnerLatticeSum
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Convergence, slash covariance, and `u = 0` / `u ≠ 0` splitting of `partialEis`

Establishes absolute convergence (`summable_partialEis`), spectral `GL₂⁺(F)` equivariance
(`partialEis_slashSpectral`), and decomposition into `u = 0` plus `u ≠ 0` inner lattice sums
(`partialEis_split_zero_nonzero`) for `Re(2s + k) > 2`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem absNorm_le_norm_of_mem {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}
    (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hx0 : x ≠ 0) :
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ x *
      ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx) bot_le).trans_eq
      (by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I)])
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hJ0 : J ≠ ⊥ := fun hb ↦ (mul_eq_zero.mp (by rw [← hJ, hb, FractionalIdeal.coeIdeal_bot])).elim
    (fun h ↦ hx0 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)) (Units.ne_zero I⁻¹)
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (↑J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coeIdeal_absNorm]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ0))
  rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton] at h1
  have hIpos : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hprod : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) *
      FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← map_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I), FractionalIdeal.absNorm_one]
  exact_mod_cast (by have hm := mul_le_mul_of_nonneg_left h1 hIpos.le; rwa [mul_one, mul_left_comm, hprod, mul_one] at hm)

omit [NumberField.IsTotallyReal F] in
private theorem exists_unit_ideal_containing (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ : F) :
    ∃ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ x : F, x - u₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) → x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  let J := (L : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀
  refine ⟨Units.mk0 J (fun hb ↦ (Units.ne_zero L) (le_bot_iff.mp (le_sup_left.trans hb.le))), fun x hx ↦ ?_⟩
  simpa using (J : Submodule (𝓞 F) F).add_mem ((le_sup_left : (L : FractionalIdeal (𝓞 F)⁰ F) ≤ J) hx)
    ((le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀ ≤ J) (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ u₀))

/-- Absolute convergence of `partialEis` for `Re(2s + k) > 2`. -/
theorem summable_partialEis {k : ℤ} {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F) (z : HilbertHalfSpace F)
    {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    letI : MulAction U (F × F) := diagUnitAction U
    open Classical in
    Summable fun q : Quotient (MulAction.orbitRel U (F × F)) ↦
      if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q) then
        ‖eisTerm k s (Quotient.out q).1 (Quotient.out q).2 z‖ else 0 := by
  let _ : MulAction U (F × F) := diagUnitAction U
  classical
  obtain ⟨I₁, hI₁⟩ := exists_unit_ideal_containing L₁ u₀; obtain ⟨I₂, hI₂⟩ := exists_unit_ideal_containing L₂ v₀
  have hI_pos : ∀ J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, (0 : ℝ) < (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := fun J ↦
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero J))))
  let δ : ℝ := min (((FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ∏ w : InfinitePlace F, (z w).im)
    ((FractionalIdeal.absNorm (I₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)
  have hδpos : 0 < δ := lt_min (mul_pos (hI_pos I₁) (Finset.prod_pos fun w _ ↦ (z w).im_pos)) (hI_pos I₂)
  have hδ_lb : ∀ u v : F, u ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) → v ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) →
      (u, v) ≠ (0, 0) → δ ≤ ∏ w : InfinitePlace F, ‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)‖ := by
    intro u v hu hv huv
    have hpa (x : F) : ∏ w : InfinitePlace F, |realEmb w x| = |(Algebra.norm ℚ x : ℝ)| := by rw [← Finset.abs_prod, prod_realEmb_eq_norm]
    by_cases hu0 : u = 0
    · refine (min_le_right _ _).trans ((absNorm_le_norm_of_mem hv fun h ↦ huv (Prod.ext hu0 h)).trans ?_)
      rw [← hpa v]; exact le_of_eq (Finset.prod_congr rfl fun w _ ↦ by simp [hu0, Complex.norm_real])
    · refine (min_le_left _ _).trans ?_
      calc ((FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ∏ w : InfinitePlace F, (z w).im
          ≤ |(Algebra.norm ℚ u : ℝ)| * ∏ w : InfinitePlace F, (z w).im := by gcongr; exact absNorm_le_norm_of_mem hu hu0
        _ = ∏ w : InfinitePlace F, (|realEmb w u| * (z w).im) := by rw [← hpa u, Finset.prod_mul_distrib]
        _ ≤ ∏ w : InfinitePlace F, ‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (abs_nonneg _) (z _).im_pos.le) fun w _ ↦ by
              rw [← abs_of_pos (z w).im_pos, ← abs_mul, ← show ((realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)).im = realEmb w u * (z w).im by simp]
              exact Complex.abs_im_le_norm _
  have : Finite ((𝓞 F)ˣ ⧸ U) := @Subgroup.finite_quotient_of_finiteIndex _ _ U hU
  let : Fintype ((𝓞 F)ˣ ⧸ U) := Fintype.ofFinite _
  let cR : ℝ := Finset.univ.inf' Finset.univ_nonempty fun q : (𝓞 F)ˣ ⧸ U ↦
    Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ |realEmb w (((Quotient.out q)⁻¹ : (𝓞 F)ˣ) : F)|
  have hcRpos : 0 < cR := (Finset.lt_inf'_iff _).mpr fun q _ ↦ (Finset.lt_inf'_iff _).mpr fun w _ ↦
    abs_pos.mpr ((map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (Quotient.out q)⁻¹.ne_zero))
  obtain ⟨c_bal, hc_bal, hbal⟩ := exists_totallyPositiveUnit_balance F
  let δ' : ℝ := cR * c_bal * δ ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
  have hδ'pos : 0 < δ' := mul_pos (mul_pos hcRpos hc_bal) (Real.rpow_pos_of_pos hδpos _)
  let K : InfinitePlace F → ℝ := fun w ↦ (δ'⁻¹ + (z w).im⁻¹) * (δ'⁻¹ + 1 + |(z w).re| / (z w).im)
  have hKpos : ∀ w, 0 < K w := fun w ↦ mul_pos (add_pos (inv_pos.mpr hδ'pos) (inv_pos.mpr (z w).im_pos))
    (add_pos_of_pos_of_nonneg (add_pos (inv_pos.mpr hδ'pos) zero_lt_one) (div_nonneg (abs_nonneg _) (z w).im_pos.le))
  let σ : ℝ := 2 * s.re + (k : ℝ); have hσ2 : 1 < σ / 2 := by dsimp only [σ]; linarith
  let M : ℝ := ∏ w : InfinitePlace F, K w ^ (σ / 2)
  let G : ↥(I₁ : FractionalIdeal (𝓞 F)⁰ F) × ↥(I₂ : FractionalIdeal (𝓞 F)⁰ F) → ℝ := fun p ↦
    M * (∏ w : InfinitePlace F, (1 + |realEmb w p.1.1|) ^ (-(σ / 2))) * (∏ w : InfinitePlace F, (1 + |realEmb w p.2.1|) ^ (-(σ / 2)))
  have hG : Summable G :=
    (((summable_prod_inv_one_add_abs_rpow I₁ hσ2).mul_of_nonneg (summable_prod_inv_one_add_abs_rpow I₂ hσ2)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)).mul_left M).congr
      fun p ↦ by dsimp only [G]; ring
  have hstep : ∀ q : Quotient (MulAction.orbitRel U (F × F)), inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q) →
      ∃ p' : ↥(I₁ : FractionalIdeal (𝓞 F)⁰ F) × ↥(I₂ : FractionalIdeal (𝓞 F)⁰ F),
        (⟦(p'.1.1, p'.2.1)⟧ : Quotient (MulAction.orbitRel U (F × F))) = q ∧ ‖eisTerm k s (Quotient.out q).1 (Quotient.out q).2 z‖ ≤ G p' := by
    intro q hq; let p := Quotient.out q
    by_cases hp0 : p = (0, 0)
    · refine ⟨⟨⟨p.1, hI₁ p.1 hq.1⟩, ⟨p.2, hI₂ p.2 hq.2⟩⟩, Quotient.out_eq q, ?_⟩
      simp only [p, hp0, eisTerm, and_self, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun w _ ↦ (Real.rpow_pos_of_pos (hKpos w) _).le)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    · let ζ : InfinitePlace F → ℂ := fun w ↦ (realEmb w p.1 : ℂ) * (z w : ℂ) + (realEmb w p.2 : ℂ)
      let y : InfinitePlace F → ℝ := fun w ↦ ‖ζ w‖
      have hy : ∀ w, 0 < y w := fun w ↦ norm_pos_iff.mpr fun hzw ↦ by
        by_cases hp1 : p.1 = 0
        · simp only [ζ, hp1, map_zero, Complex.ofReal_zero, zero_mul, zero_add] at hzw
          exact (map_ne_zero _).mpr (fun h2 ↦ hp0 (Prod.ext hp1 h2)) (Complex.ofReal_eq_zero.mp hzw)
        · have him := congrArg Complex.im hzw
          simp only [ζ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
          exact mul_ne_zero ((map_ne_zero _).mpr hp1) (z w).im_pos.ne' him
      obtain ⟨ε₀, hε₀pos, hε₀bal⟩ := hbal y hy
      obtain ⟨hU_rep, hq₀⟩ := QuotientGroup.mk_out_eq_mul U ε₀
      let ε : U := hU_rep⁻¹
      have hε_eq : (ε : (𝓞 F)ˣ) = (Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ * ε₀ := by rw [hq₀, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; rfl
      let p' : F × F := ε • p
      have hp'1 : p'.1 ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) := by
        change ((ε.1 : 𝓞 F) : F) * p.1 ∈ _; simpa [Algebra.smul_def] using ((I₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (ε.1 : 𝓞 F) (hI₁ p.1 hq.1)
      have hp'2 : p'.2 ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
        change ((ε.1 : 𝓞 F) : F) * p.2 ∈ _; simpa [Algebra.smul_def] using ((I₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (ε.1 : 𝓞 F) (hI₂ p.2 hq.2)
      have hp'0 : p' ≠ (0, 0) := fun h0 ↦ hp0 <| by
        have hsm : p = ε⁻¹ • p' := (inv_smul_smul ε p).symm
        change p = (((ε⁻¹.1 : 𝓞 F) : F) * p'.1, ((ε⁻¹.1 : 𝓞 F) : F) * p'.2) at hsm; simpa [h0] using hsm
      refine ⟨⟨⟨p'.1, hp'1⟩, ⟨p'.2, hp'2⟩⟩, (Quotient.out_eq q ▸ Quotient.sound ⟨ε, rfl⟩), ?_⟩
      rw [show ‖eisTerm k s p.1 p.2 z‖ = ‖eisTerm k s p'.1 p'.2 z‖ from by
        change ‖eisTerm k s p.1 p.2 z‖ = ‖eisTerm k s (((ε.1 : 𝓞 F) : F) * p.1) (((ε.1 : 𝓞 F) : F) * p.2) z‖
        rw [eisTerm_unit_smul (hUk ε.1 ε.2)]]
      let ζ' : InfinitePlace F → ℂ := fun w ↦ (realEmb w p'.1 : ℂ) * (z w : ℂ) + (realEmb w p'.2 : ℂ)
      have hζ'eq : ∀ w, ζ' w = (realEmb w ((ε.1 : 𝓞 F) : F) : ℂ) * ζ w := fun w ↦ by
        change (realEmb w (((ε.1 : 𝓞 F) : F) * p.1) : ℂ) * (z w : ℂ) + (realEmb w (((ε.1 : 𝓞 F) : F) * p.2) : ℂ) = (realEmb w ((ε.1 : 𝓞 F) : F) : ℂ) * ζ w
        simp only [ζ, map_mul, Complex.ofReal_mul]; ring
      have hδ_y : δ ≤ ∏ w : InfinitePlace F, y w := by
        have h1 : ∏ w : InfinitePlace F, |realEmb w ((ε.1 : 𝓞 F) : F)| = 1 := by
          rw [← Finset.abs_prod, prod_realEmb_eq_norm]
          rcases Int.isUnit_iff.mp (ε.1.isUnit.map (Algebra.norm ℤ)) with hN | hN <;> simp [← Algebra.coe_norm_int (K := F) (ε.1 : 𝓞 F), hN]
        have hnp : ∏ w : InfinitePlace F, ‖ζ' w‖ = ∏ w : InfinitePlace F, y w := by
          rw [show (∏ w : InfinitePlace F, ‖ζ' w‖) = (∏ w : InfinitePlace F, |realEmb w ((ε.1 : 𝓞 F) : F)|) * ∏ w : InfinitePlace F, y w from by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun w _ ↦ by rw [hζ'eq w, norm_mul, Complex.norm_real, Real.norm_eq_abs], h1, one_mul]
        rw [← hnp]; exact hδ_lb p'.1 p'.2 hp'1 hp'2 hp'0
      have hζ'lb : ∀ w : InfinitePlace F, δ' ≤ ‖ζ' w‖ := fun w ↦ by
        have hε₀w : 0 < realEmb w ((ε₀ : 𝓞 F) : F) := (NumberField.isTotallyPositive_iff.mp
          (NumberField.mem_totallyPositiveIntegerUnits.mp hε₀pos)) w (IsTotallyReal.isReal w)
        have hcR_w : cR ≤ |realEmb w (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F)| :=
          le_trans (Finset.inf'_le _ (Finset.mem_univ (ε₀ : (𝓞 F)ˣ ⧸ U))) (Finset.inf'_le _ (Finset.mem_univ w))
        have hmul : |realEmb w ((ε.1 : 𝓞 F) : F)| = |realEmb w (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F)| * realEmb w ((ε₀ : 𝓞 F) : F) := by
          have hcoe : ((ε.1 : 𝓞 F) : F) = (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F) * ((ε₀ : 𝓞 F) : F) := by rw [hε_eq, Units.val_mul]; simp
          rw [hcoe, map_mul, abs_mul, abs_of_pos hε₀w]
        calc δ' = cR * (c_bal * δ ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))) := by dsimp only [δ']; ring
          _ ≤ cR * (c_bal * (∏ v : InfinitePlace F, y v) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδpos.le hδ_y (by positivity)) hc_bal.le) hcRpos.le
          _ ≤ cR * (realEmb w ((ε₀ : 𝓞 F) : F) * y w) := mul_le_mul_of_nonneg_left (hε₀bal w) hcRpos.le
          _ ≤ |realEmb w (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F)| * (realEmb w ((ε₀ : 𝓞 F) : F) * y w) :=
              mul_le_mul_of_nonneg_right hcR_w (mul_nonneg hε₀w.le (norm_nonneg _))
          _ = ‖ζ' w‖ := by rw [hζ'eq w, norm_mul, Complex.norm_real, Real.norm_eq_abs, hmul, mul_assoc]
      have hterm : ∀ w : InfinitePlace F, ‖ζ' w ^ (-k) * ((‖ζ' w‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ ≤
            K w ^ (σ / 2) * (1 + |realEmb w p'.1|) ^ (-(σ / 2)) * (1 + |realEmb w p'.2|) ^ (-(σ / 2)) := fun w ↦ by
        rw [norm_eisTerm_factor_eq (norm_pos_iff.mp (lt_of_lt_of_le hδ'pos (hζ'lb w)))]
        have hu_bd : |realEmb w p'.1| ≤ (z w).im⁻¹ * ‖ζ' w‖ := by
          have him : |(ζ' w).im| = |realEmb w p'.1| * (z w).im := by rw [show (ζ' w).im = realEmb w p'.1 * (z w).im by simp [ζ'], abs_mul, abs_of_pos (z w).im_pos]
          rw [inv_mul_eq_div, le_div_iff₀ (z w).im_pos, ← him]; exact Complex.abs_im_le_norm _
        have hv_bd : |realEmb w p'.2| ≤ (1 + |(z w).re| / (z w).im) * ‖ζ' w‖ := by
          have h1 : |realEmb w p'.2| ≤ |(ζ' w).re| + |realEmb w p'.1| * |(z w).re| := by
            simpa [show (ζ' w).re = realEmb w p'.1 * (z w).re + realEmb w p'.2 by simp [ζ'], abs_mul] using abs_add_le (ζ' w).re (-(realEmb w p'.1 * (z w).re))
          calc |realEmb w p'.2| ≤ ‖ζ' w‖ + ((z w).im⁻¹ * ‖ζ' w‖) * |(z w).re| := h1.trans (by gcongr; exact Complex.abs_re_le_norm _)
            _ = (1 + |(z w).re| / (z w).im) * ‖ζ' w‖ := by ring
        have h1_bd : 1 ≤ δ'⁻¹ * ‖ζ' w‖ := by rw [inv_mul_eq_div, le_div_iff₀ hδ'pos, one_mul]; exact hζ'lb w
        have hprod_bd : (1 + |realEmb w p'.1|) * (1 + |realEmb w p'.2|) ≤ K w * ‖ζ' w‖ ^ 2 := by
          calc (1 + |realEmb w p'.1|) * (1 + |realEmb w p'.2|)
              ≤ ((δ'⁻¹ + (z w).im⁻¹) * ‖ζ' w‖) * ((δ'⁻¹ + 1 + |(z w).re| / (z w).im) * ‖ζ' w‖) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            _ = K w * ‖ζ' w‖ ^ 2 := by dsimp only [K]; ring
        have hr := Real.rpow_le_rpow_of_nonpos (by positivity) hprod_bd (by dsimp [σ]; linarith : -(σ / 2) ≤ 0)
        conv_lhs at hr => rw [Real.mul_rpow (hKpos w).le (sq_nonneg _), ← Real.rpow_natCast ‖ζ' w‖ 2, ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * -(σ / 2) = -σ by push_cast; ring]
        conv_rhs at hr => rw [Real.mul_rpow (by positivity) (by positivity)]
        calc ‖ζ' w‖ ^ (-(2 * s.re + (k : ℝ)))
            = K w ^ (σ / 2) * (K w ^ (-(σ / 2)) * ‖ζ' w‖ ^ (-σ)) := by rw [← mul_assoc, ← Real.rpow_add (hKpos w), add_neg_cancel, Real.rpow_zero, one_mul]
          _ ≤ K w ^ (σ / 2) * ((1 + |realEmb w p'.1|) ^ (-(σ / 2)) * (1 + |realEmb w p'.2|) ^ (-(σ / 2))) := mul_le_mul_of_nonneg_left hr (Real.rpow_pos_of_pos (hKpos w) _).le
          _ = K w ^ (σ / 2) * (1 + |realEmb w p'.1|) ^ (-(σ / 2)) * (1 + |realEmb w p'.2|) ^ (-(σ / 2)) := by ring
      rw [show eisTerm k s p'.1 p'.2 z = ∏ w : InfinitePlace F, ζ' w ^ (-k) * ((‖ζ' w‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) from by simp [eisTerm, Prod.ext_iff.not.mp hp'0, ζ'], norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hterm w).trans_eq (by simp only [G, Finset.prod_mul_distrib, M])
  let S := {q : Quotient (MulAction.orbitRel U (F × F)) | inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q)}
  let f₀ : Quotient (MulAction.orbitRel U (F × F)) → ℝ := fun q ↦ ‖eisTerm k s (Quotient.out q).1 (Quotient.out q).2 z‖
  choose rep hrep_orb hrep_le using fun q : S ↦ hstep q.1 q.2
  have hS : Summable (f₀ ∘ Subtype.val : S → ℝ) :=
    (hG.comp_injective fun q₁ q₂ heq ↦ Subtype.ext (by rw [← hrep_orb q₁, ← hrep_orb q₂, heq])).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrep_le
  exact ((summable_subtype_iff_indicator (f := f₀) (s := S)).mp hS).congr fun q ↦ by simp [Set.indicator_apply, S, f₀]

private theorem term_out_eq {k : ℤ} {U : Subgroup (𝓞 F)ˣ} (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU_inv : ∀ ε ∈ U, ∀ p, inCosetPair L₁ L₂ u₀ v₀ p → inCosetPair L₁ L₂ u₀ v₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2))
    (z : HilbertHalfSpace F) (s : ℂ) (p : F × F) :
    letI : MulAction U (F × F) := diagUnitAction U
    open Classical in
    (if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out (⟦p⟧ : Quotient (MulAction.orbitRel U (F × F)))) then
        eisTerm k s (Quotient.out (⟦p⟧ : Quotient (MulAction.orbitRel U (F × F)))).1 (Quotient.out (⟦p⟧ : Quotient (MulAction.orbitRel U (F × F)))).2 z else 0) =
      (if inCosetPair L₁ L₂ u₀ v₀ p then eisTerm k s p.1 p.2 z else 0) := by
  let _ : MulAction U (F × F) := diagUnitAction U; classical
  obtain ⟨ε, hε⟩ := Quotient.exact (Quotient.out_eq (⟦p⟧ : Quotient (MulAction.orbitRel U (F × F))))
  have hεp : Quotient.out (⟦p⟧ : Quotient (MulAction.orbitRel U (F × F))) = (((ε.1 : 𝓞 F) : F) * p.1, ((ε.1 : 𝓞 F) : F) * p.2) := hε.symm
  rw [hεp, eisTerm_unit_smul (hUk ε.1 ε.2)]
  simp only [show inCosetPair L₁ L₂ u₀ v₀ (((ε.1 : 𝓞 F) : F) * p.1, ((ε.1 : 𝓞 F) : F) * p.2) ↔ inCosetPair L₁ L₂ u₀ v₀ p from
    ⟨fun h ↦ by simpa [← mul_assoc] using hU_inv ε⁻¹.1 ε⁻¹.2 _ h, hU_inv ε.1 ε.2 p⟩]

private theorem summable_partialEis_complex {k : ℤ} {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1) (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F) (z : HilbertHalfSpace F)
    {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    letI : MulAction U (F × F) := diagUnitAction U
    open Classical in
    Summable fun q : Quotient (MulAction.orbitRel U (F × F)) ↦
      if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q) then eisTerm k s (Quotient.out q).1 (Quotient.out q).2 z else 0 := by
  let _ : MulAction U (F × F) := diagUnitAction U; classical
  exact ((summable_partialEis hU hUk L₁ L₂ u₀ v₀ z hs).congr fun q ↦ by split_ifs <;> simp).of_norm

/-- Spectral `GL₂⁺(F)` slash covariance of `partialEis` for `Re(2s + k) > 2`. -/
theorem partialEis_slashSpectral {k : ℤ} {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ L₁' L₂' : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ u₀' v₀' : F}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hU1 : ∀ ε ∈ U, ∀ p, inCosetPair L₁ L₂ u₀ v₀ p →
      inCosetPair L₁ L₂ u₀ v₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2))
    (hU2 : ∀ ε ∈ U, ∀ p, inCosetPair L₁' L₂' u₀' v₀' p →
      inCosetPair L₁' L₂' u₀' v₀' (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2))
    (hmap : ∀ p : F × F, inCosetPair L₁ L₂ u₀ v₀ p ↔
      inCosetPair L₁' L₂' u₀' v₀'
        (p.1 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0,
         p.1 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1))
    (z : HilbertHalfSpace F) {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    slashSpectral k s γ (fun w ↦ partialEis k U L₁ L₂ u₀ v₀ w s) z =
      detNormFactor k γ * (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
        partialEis k U L₁' L₂' u₀' v₀' z s := by
  let _ : MulAction U (F × F) := diagUnitAction U; classical
  have := hU1
  let mulR : GL (Fin 2) F → F × F → F × F := fun g p ↦
    (p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 0,
     p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 1)
  have hmulR_assoc : ∀ g₁ g₂ p, mulR g₂ (mulR g₁ p) = mulR (g₁ * g₂) p := fun g₁ g₂ p ↦ by
    ext <;> simp [mulR, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hmulR_smul : ∀ (g : GL (Fin 2) F) (ε : U) (p : F × F), mulR g (ε • p) = ε • mulR g p := fun g ε p ↦ by
    ext <;> change ((ε.1 : 𝓞 F) : F) * p.1 * _ + ((ε.1 : 𝓞 F) : F) * p.2 * _ = ((ε.1 : 𝓞 F) : F) * _ <;> ring
  let mapR : ∀ g : GL (Fin 2) F, Quotient (MulAction.orbitRel U (F × F)) → Quotient (MulAction.orbitRel U (F × F)) :=
    fun g ↦ Quotient.map (mulR g) fun p₁ p₂ h ↦ by obtain ⟨ε, hε⟩ := h; exact ⟨ε, by rw [← hε]; exact (hmulR_smul _ ε p₂).symm⟩
  have hmapR : ∀ g q, mapR g q = (⟦mulR g (Quotient.out q)⟧ : Quotient (MulAction.orbitRel U (F × F))) := fun g q ↦ by
    conv_lhs => rw [← Quotient.out_eq q]; exact Quotient.map_mk (mulR g) _ (Quotient.out q)
  let e : Quotient (MulAction.orbitRel U (F × F)) ≃ Quotient (MulAction.orbitRel U (F × F)) :=
    { toFun := mapR γ, invFun := mapR γ⁻¹
      left_inv := Quotient.ind fun p ↦ congrArg Quotient.mk'' (by rw [hmulR_assoc, mul_inv_cancel]; ext <;> simp [mulR])
      right_inv := Quotient.ind fun p ↦ congrArg Quotient.mk'' (by rw [hmulR_assoc, inv_mul_cancel]; ext <;> simp [mulR]) }
  have hs1 := summable_partialEis_complex hU hUk L₁ L₂ u₀ v₀ (γ • z) hs; have hs2 := summable_partialEis_complex hU hUk L₁' L₂' u₀' v₀' z hs
  let c := detNormFactor k γ * (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s)
  calc slashSpectral k s γ (fun w ↦ partialEis k U L₁ L₂ u₀ v₀ w s) z
      = ∑' q : Quotient (MulAction.orbitRel U (F × F)), automorphyFactorSpectral k s γ z *
          (if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q) then eisTerm k s (Quotient.out q).1 (Quotient.out q).2 (γ • z) else 0) := (hs1.tsum_mul_left _).symm
    _ = ∑' q : Quotient (MulAction.orbitRel U (F × F)), c *
          (if inCosetPair L₁' L₂' u₀' v₀' (Quotient.out (e q)) then eisTerm k s (Quotient.out (e q)).1 (Quotient.out (e q)).2 z else 0) :=
          tsum_congr fun q ↦ by
            let pR := mulR γ (Quotient.out q)
            have hterm := eisTerm_slashSpectral k s hγ (Quotient.out q).1 (Quotient.out q).2 z
            change automorphyFactorSpectral k s γ z * eisTerm k s (Quotient.out q).1 (Quotient.out q).2 (γ • z) = c * eisTerm k s pR.1 pR.2 z at hterm
            have hrew := term_out_eq hUk hU2 z s pR; rw [← show e q = ⟦pR⟧ from hmapR γ q] at hrew
            rw [mul_ite, mul_zero, hterm, hmap (Quotient.out q),
              show (if inCosetPair L₁' L₂' u₀' v₀' pR then c * eisTerm k s pR.1 pR.2 z else 0) =
                c * (if inCosetPair L₁' L₂' u₀' v₀' pR then eisTerm k s pR.1 pR.2 z else 0) by split_ifs <;> simp, ← hrew]
    _ = c * ∑' q : Quotient (MulAction.orbitRel U (F × F)),
          (fun q' ↦ if inCosetPair L₁' L₂' u₀' v₀' (Quotient.out q') then eisTerm k s (Quotient.out q').1 (Quotient.out q').2 z else 0) (e q) :=
          (hs2.comp_injective e.injective).tsum_mul_left c
    _ = c * partialEis k U L₁' L₂' u₀' v₀' z s := by
          rw [Equiv.tsum_eq e (fun q' ↦ if inCosetPair L₁' L₂' u₀' v₀' (Quotient.out q') then eisTerm k s (Quotient.out q').1 (Quotient.out q').2 z else 0)]; rfl

/-- Decomposition of `partialEis` into its `u = 0` term and `u ≠ 0` inner lattice sums. -/
theorem partialEis_split_zero_nonzero {k : ℤ} {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    letI : MulAction U F := diagUnitActionF U
    open Classical in
    partialEis k U L₁ L₂ u₀ v₀ z s =
      (if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then
        ∑' q : Quotient (MulAction.orbitRel U F),
          if Quotient.out q - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F) then
            eisTerm k s 0 (Quotient.out q) z else 0 else 0) +
      ∑' q : Quotient (MulAction.orbitRel U F),
        if Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then
          innerLatticeSum k L₂ (Quotient.out q) v₀ z s else 0 := by
  let _ : MulAction U (F × F) := diagUnitAction U; let _ : MulAction U F := diagUnitActionF U; classical
  have hcoset_F : ∀ (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ : F), (∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) →
      ∀ ε ∈ U, ∀ x : F, x - x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) → ((ε : 𝓞 F) : F) * x - x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := fun L x₀ hUx ε hε x hx ↦ by
    have hadd := ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem (by
      simpa [Algebra.smul_def] using ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (ε : 𝓞 F) hx) (hUx ε hε)
    rwa [show ((ε : 𝓞 F) : F) * (x - x₀) + (((ε : 𝓞 F) : F) - 1) * x₀ = ((ε : 𝓞 F) : F) * x - x₀ by ring] at hadd
  have hU_pair : ∀ ε ∈ U, ∀ p, inCosetPair L₁ L₂ u₀ v₀ p → inCosetPair L₁ L₂ u₀ v₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2) :=
    fun ε hε p hp ↦ ⟨hcoset_F L₁ u₀ hU1 ε hε p.1 hp.1, hcoset_F L₂ v₀ hU2 ε hε p.2 hp.2⟩
  let Q₂ := Quotient (MulAction.orbitRel U (F × F)); let Q₁ := Quotient (MulAction.orbitRel U F)
  let π : Q₂ → Q₁ := Quotient.map Prod.fst fun p₁ p₂ h ↦ by obtain ⟨ε, hε⟩ := h; exact ⟨ε, congrArg Prod.fst hε⟩
  let q₀ : Q₁ := ⟦(0 : F)⟧
  have hq₀_eq : ∀ x : F, (⟦x⟧ : Q₁) = q₀ ↔ x = 0 := fun x ↦
    ⟨fun h ↦ by obtain ⟨ε, hε⟩ := Quotient.exact h; change ((ε.1 : 𝓞 F) : F) * 0 = x at hε; simpa using hε.symm, by rintro rfl; rfl⟩
  have hπ_out : ∀ q : Q₂, π q = q₀ ↔ (Quotient.out q).1 = 0 := fun q ↦ by
    rw [show π q = (⟦(Quotient.out q).1⟧ : Q₁) from by conv_lhs => rw [← Quotient.out_eq q]; exact Quotient.map_mk Prod.fst _ (Quotient.out q), hq₀_eq]
  let f : Q₂ → ℂ := fun q ↦ if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q) then eisTerm k s (Quotient.out q).1 (Quotient.out q).2 z else 0
  have hf_sum : Summable f := summable_partialEis_complex hU hUk L₁ L₂ u₀ v₀ z hs
  change partialEis k U L₁ L₂ u₀ v₀ z s = _
  rw [show partialEis k U L₁ L₂ u₀ v₀ z s = ∑' q : Q₂, f q from rfl,
    (Summable.tsum_add_tsum_compl (s := {q : Q₂ | π q = q₀}) (hf_sum.subtype _) (hf_sum.subtype _)).symm]
  let e₀ : Q₁ ≃ {q : Q₂ // q ∈ ({q : Q₂ | π q = q₀} : Set Q₂)} :=
    { toFun := fun q₁ ↦ ⟨⟦(0, Quotient.out q₁)⟧, by simp [π, q₀]⟩, invFun := fun q ↦ ⟦(Quotient.out q.1).2⟧
      left_inv := fun q₁ ↦ by
        obtain ⟨ε, hε⟩ := Quotient.exact (Quotient.out_eq (⟦(0, Quotient.out q₁)⟧ : Q₂))
        change (⟦(Quotient.out (⟦(0, Quotient.out q₁)⟧ : Q₂)).2⟧ : Q₁) = q₁
        rw [← congrArg Prod.snd hε]; exact (Quotient.sound (show (MulAction.orbitRel U F).r _ _ from ⟨ε, rfl⟩)).trans (Quotient.out_eq q₁)
      right_inv := fun q ↦ Subtype.ext <| by
        obtain ⟨ε, hε⟩ := Quotient.exact (Quotient.out_eq (⟦(Quotient.out q.1).2⟧ : Q₁))
        refine (Quotient.sound (show (MulAction.orbitRel U (F × F)).r _ _ from ⟨ε, ?_⟩)).trans (Quotient.out_eq q.1)
        change (((ε.1 : 𝓞 F) : F) * (Quotient.out q.1).1, ((ε.1 : 𝓞 F) : F) * (Quotient.out q.1).2) = _
        rw [(hπ_out q.1).mp q.2, mul_zero]; exact Prod.ext rfl hε }
  have hp1 : ∑' q : {q : Q₂ // q ∈ ({q : Q₂ | π q = q₀} : Set Q₂)}, f q.1 =
      if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then ∑' q : Q₁, if Quotient.out q - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F) then eisTerm k s 0 (Quotient.out q) z else 0 else 0 := by
    rw [← e₀.tsum_eq, tsum_congr fun q₁ ↦ show f (e₀ q₁).1 =
        if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ Quotient.out q₁ - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F) then eisTerm k s 0 (Quotient.out q₁) z else 0 from by
      dsimp only [f]; rw [show (e₀ q₁).1 = ⟦(0, Quotient.out q₁)⟧ from rfl, term_out_eq hUk hU_pair z s (0, Quotient.out q₁)]
      simp only [inCosetPair, zero_sub, show -u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) ↔ u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) from Submodule.neg_mem_iff _]]
    split_ifs with hu₀ <;> simp [hu₀]
  let S₁ : Set Q₁ := {q₁ : Q₁ | q₁ ≠ q₀}
  have hrep_ex : ∀ q : Q₂, ∃ ε : U, ((ε.1 : 𝓞 F) : F) * (Quotient.out q).1 = Quotient.out (π q) := fun q ↦
    Quotient.exact (show (⟦Quotient.out (π q)⟧ : Q₁) = ⟦(Quotient.out q).1⟧ by
      rw [Quotient.out_eq (π q)]; conv_lhs => rw [← Quotient.out_eq q]; dsimp only [π]; rw [Quotient.map_mk])
  let εq (q : Q₂) : U := (hrep_ex q).choose
  have hεq (q : Q₂) : ((εq q).1 : 𝓞 F) • (Quotient.out q).1 = Quotient.out (π q) := by simpa [Algebra.smul_def] using (hrep_ex q).choose_spec
  let e₁ : (q₁ : S₁) × F ≃ {q : Q₂ // q ∈ ({q : Q₂ | π q = q₀} : Set Q₂)ᶜ} :=
    { toFun := fun ⟨q₁, v⟩ ↦ ⟨⟦(Quotient.out q₁.1, v)⟧, show π ⟦(Quotient.out q₁.1, v)⟧ ≠ q₀ by have hq₁ : q₁.1 ≠ q₀ := q₁.2; simpa [π, Quotient.out_eq] using hq₁⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨⟨π q, hq⟩, ((εq q).1 : 𝓞 F) • (Quotient.out q).2⟩
      left_inv := fun ⟨⟨q₁, hq₁⟩, v⟩ ↦ by
        let q : Q₂ := ⟦(Quotient.out q₁, v)⟧; have hπq : π q = q₁ := by simp [q, π, Quotient.out_eq]
        obtain ⟨ε', hε'⟩ := Quotient.exact (Quotient.out_eq q)
        have h1 : ((ε'.1 : 𝓞 F) : F) * Quotient.out q₁ = (Quotient.out q).1 := congrArg Prod.fst hε'
        have h2 : ((ε'.1 : 𝓞 F) : F) * v = (Quotient.out q).2 := congrArg Prod.snd hε'
        have hmul1 : (((εq q).1 : 𝓞 F) : F) * (((ε'.1 : 𝓞 F) : F) * Quotient.out q₁) = Quotient.out q₁ := by rw [h1]; simpa [Algebra.smul_def, hπq] using hεq q
        have heq1 : (((εq q).1 : 𝓞 F) : F) * ((ε'.1 : 𝓞 F) : F) = 1 :=
          mul_right_cancel₀ (fun h0 ↦ hq₁ (by rw [← Quotient.out_eq q₁, h0])) ((mul_assoc _ _ _).trans (hmul1.trans (one_mul _).symm))
        ext
        · exact hπq
        · simp only [heq_iff_eq]; change (((εq q).1 : 𝓞 F) : F) * (Quotient.out q).2 = v; rw [← h2, ← mul_assoc, heq1, one_mul]
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext <| (Quotient.sound (show (MulAction.orbitRel U (F × F)).r _ _ from ⟨εq q, by
        change (((εq q).1 : 𝓞 F) • (Quotient.out q).1, ((εq q).1 : 𝓞 F) • (Quotient.out q).2) = _; rw [hεq q]⟩)).trans (Quotient.out_eq q) }
  have hp2 : ∑' q : {q : Q₂ // q ∈ ({q : Q₂ | π q = q₀} : Set Q₂)ᶜ}, f q.1 =
      ∑' q : Q₁, if Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then innerLatticeSum k L₂ (Quotient.out q) v₀ z s else 0 := by
    rw [← e₁.tsum_eq]
    have hsum_sig : Summable fun p : (q₁ : S₁) × F ↦ f (e₁ p).1 := (hf_sum.subtype _).comp_injective e₁.injective
    rw [Summable.tsum_sigma' (fun q₁ ↦ hsum_sig.comp_injective fun v₁ v₂ h ↦ by simpa using h) hsum_sig]
    have hfib_eq : ∀ q₁ : S₁, (∑' v : F, f (e₁ ⟨q₁, v⟩).1) =
        if Quotient.out q₁.1 - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then innerLatticeSum k L₂ (Quotient.out q₁.1) v₀ z s else 0 := fun q₁ ↦ by
      rw [tsum_congr fun v ↦ show f (e₁ ⟨q₁, v⟩).1 =
          if Quotient.out q₁.1 - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ v - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F) then
            eisTerm k s (Quotient.out q₁.1) v z else 0 from by
        dsimp only [f]; rw [show (e₁ ⟨q₁, v⟩).1 = ⟦(Quotient.out q₁.1, v)⟧ from rfl, term_out_eq hUk hU_pair z s (Quotient.out q₁.1, v)]; simp only [inCosetPair]; congr 1]
      by_cases hu₁ : Quotient.out q₁.1 - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)
      · let S₂ : Set F := {v | v - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F)}
        let eL : ↥(L₂ : FractionalIdeal (𝓞 F)⁰ F) ≃ S₂ :=
          { toFun := fun l ↦ ⟨v₀ + l.1, by simp [S₂, l.2]⟩, invFun := fun v ↦ ⟨v.1 - v₀, v.2⟩,
            left_inv := fun l ↦ Subtype.ext (by ring), right_inv := fun v ↦ Subtype.ext (by ring) }
        rw [show (if Quotient.out q₁.1 - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then innerLatticeSum k L₂ (Quotient.out q₁.1) v₀ z s else 0) =
            innerLatticeSum k L₂ (Quotient.out q₁.1) v₀ z s from by simp [hu₁],
          show (fun v : F ↦ if Quotient.out q₁.1 - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ v - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F) then
            eisTerm k s (Quotient.out q₁.1) v z else 0) = S₂.indicator (fun v ↦ eisTerm k s (Quotient.out q₁.1) v z) from by
              ext v; simp [Set.indicator_apply, S₂, hu₁], ← tsum_subtype S₂ (fun v ↦ eisTerm k s (Quotient.out q₁.1) v z), ← eL.tsum_eq]; rfl
      · simp [hu₁]
    simp_rw [hfib_eq]
    have hnz : ∀ q : Q₁, q ∈ S₁ ↔ Quotient.out q ≠ 0 := fun q ↦
      ⟨fun hq h0 ↦ hq (by rw [← Quotient.out_eq q, h0]), fun h0 hq ↦ h0 (by rw [hq, (hq₀_eq _).mp (Quotient.out_eq q₀)])⟩
    rw [tsum_subtype S₁ (fun q ↦ if Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then innerLatticeSum k L₂ (Quotient.out q) v₀ z s else 0)]
    refine tsum_congr fun q ↦ ?_; simp only [Set.indicator_apply, hnz q]
    by_cases h1 : Quotient.out q = 0 <;> by_cases h2 : Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) <;> simp [h1, h2]
  rw [hp1, hp2]

end Lib.HilbertModularForms
