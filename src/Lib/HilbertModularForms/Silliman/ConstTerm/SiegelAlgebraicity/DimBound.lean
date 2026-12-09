module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.FourierTail
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ClassicalSiegelCover
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Polynomial Dimension Bound `dim_ℂ M_k(Γ) = O((k + 1)^g)` (`DimBound`)

Optimizes `s = (d * k) / (2 * π)` in `norm_fourierCoeff_le_of_weightedNorm_le` to yield a linear
Sturm trace cutoff `B(k) = A * k + B₀` and `dim_ℂ M_k(Γ) ≤ C_Γ * (k + 1) ^ g`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section DimBound

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Polynomial dimension bound for classical Hilbert modular forms:**
for any congruence subgroup `Γ ≤ GL₂⁺(F)` containing a principal congruence subgroup `Γ(M_cong)`,
`dim_ℂ M_k(Γ) ≤ C_Γ * (k + 1) ^ g` for all `k : ℕ`. -/
theorem exists_finrank_classicalModularFormSpace_le {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ_pos : Γ ≤ GL2Plus F) (M_cong : (Ideal (𝓞 F))⁰)
    (hcong_le : ∀ γ : GL (Fin 2) F, γ ∈ GL2Plus F →
      diagEmb γ ∈ principalLevel F (Fin 2) M_cong.1 → γ ∈ Γ) :
    ∃ C_Γ : ℕ, ∀ k : ℕ,
      FiniteDimensional ℂ (ClassicalModularFormSpace Γ (k : ℤ)) ∧
      Module.finrank ℂ (ClassicalModularFormSpace Γ (k : ℤ)) ≤
        C_Γ * (k + 1) ^ Module.finrank ℚ F := by
  classical
  have hM0 : M_cong.1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M_cong.2
  obtain ⟨y₀, R, hy₀, hR_pos, hcov⟩ := exists_classical_siegel_cover M_cong hcong_le
  choose M_r hMr0 hMr_conj using fun r : R ↦
    exists_map_conj_principalLevel_le F (diagEmb r.1) hM0
  let I_r (r : R) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    FractionalIdeal.mk0 F ⟨M_r r, mem_nonZeroDivisors_iff_ne_zero.mpr
      (by simpa [Ideal.zero_eq_bot] using hMr0 r)⟩
  have hper_r (k : ℤ) (r : R) {φ : HilbertHalfSpace F → ℂ} (hφ : ClassicalModularForm Γ k φ) :
      IsPeriodic (I_r r) (slash k r.1⁻¹ φ) := by
    intro β hβ z
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ
    obtain ⟨a, haM, rfl⟩ := hβ
    let γ_tr : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F a)
    have hγ_tr_pos : γ_tr ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff]
      simp [γ_tr, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    have hγ_tr_mem : diagEmb γ_tr ∈ principalLevel F (Fin 2) (M_r r) := by
      have heq : diagEmb γ_tr =
          Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] a) := by
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [γ_tr, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      rw [heq]; exact (upperRightHom_algebraMap_mem_principalLevel_iff (hMr0 r)).mpr haM
    have hγ₀_mem : r.1⁻¹ * γ_tr * r.1 ∈ Γ := by
      refine hcong_le _ (mul_mem (mul_mem (inv_mem (hR_pos r.1 r.2)) hγ_tr_pos) (hR_pos r.1 r.2)) ?_
      simpa [map_mul, map_inv] using hMr_conj r ⟨diagEmb γ_tr, hγ_tr_mem, rfl⟩
    have h1 : slash k γ_tr (slash k r.1⁻¹ φ) = slash k r.1⁻¹ φ := by
      rw [← slash_mul k (inv_mem (hR_pos r.1 r.2)) hγ_tr_pos,
        show r.1⁻¹ * γ_tr = (r.1⁻¹ * γ_tr * r.1) * r.1⁻¹ by group,
        slash_mul k (hΓ_pos hγ₀_mem) (inv_mem (hR_pos r.1 r.2)), hφ.2.1 _ hγ₀_mem]
    have h2 := congrFun h1 z
    dsimp only [γ_tr] at h2
    rwa [slash_upperRightHom] at h2
  have hc_pos : 0 < Real.pi * y₀ / 2 := by positivity
  let S_r (r : R) : ℝ :=
    ∑' b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I_r r : FractionalIdeal (𝓞 F)⁰ F)},
      if NumberField.IsTotallyPositive b.1 then
        Real.exp (-(Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b.1) else 0
  have hSr_sum (r : R) := summable_exp_neg_trace_dual (I_r r) hc_pos
  have hSr_nn (r : R) : 0 ≤ S_r r := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  let S_tot : ℝ := 1 + ∑ r : R, S_r r
  have hStot_pos : 0 < S_tot := by
    have : 0 ≤ ∑ r : R, S_r r := Finset.sum_nonneg fun r _ ↦ hSr_nn r
    linarith
  let d : ℝ := Fintype.card (InfinitePlace F)
  let A_lin : ℝ := (2 * d ^ 2) / (Real.pi * y₀) + 1
  let B_0 : ℝ := (2 / (Real.pi * y₀)) * (2 * Real.pi * d + max 0 (Real.log (2 * S_tot))) + 1
  have hA_pos : 0 < A_lin := by positivity
  have hB0_pos : 0 < B_0 := by positivity
  have hvan (k : ℕ) (φ : HilbertHalfSpace F → ℂ) (hφ : ClassicalModularForm Γ (k : ℤ) φ)
      (hzero : ∀ r : R, ∀ b ∈ FractionalIdeal.dual ℤ ℚ (I_r r : FractionalIdeal (𝓞 F)⁰ F),
        (b = 0 ∨ NumberField.IsTotallyPositive b) →
        ∑ w : InfinitePlace F, realEmb w b ≤ A_lin * (k : ℝ) + B_0 →
        fourierCoeff (I_r r) (slash (k : ℤ) r.1⁻¹ φ) b = 0) :
      φ = 0 := by
    have hM_r : ∀ r : R, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : HilbertHalfSpace F, (∀ w, y₀ ≤ (z w).im) →
        classicalWeightedNorm (k : ℤ) (slash (k : ℤ) r.1⁻¹ φ) z ≤ M := fun r ↦
      exists_weightedNorm_bound_on_siegel (hφ.1.slash (k : ℤ) (inv_mem (hR_pos r.1 r.2)))
        (hper_r (k : ℤ) r hφ) (hφ.2.2 r.1⁻¹ (inv_mem (hR_pos r.1 r.2)))
        (Or.inr (hzero r 0 (Submodule.zero_mem _) (Or.inl rfl) (by simp; positivity))) hy₀
    choose M_bd hM_nn hM_le using hM_r
    let S_set : Set ℝ := Set.range (classicalWeightedNorm (k : ℤ) φ)
    have hS_ne : S_set.Nonempty := ⟨_, ⟨fun _ ↦ UpperHalfPlane.I, rfl⟩⟩
    have hS_bdd : BddAbove S_set := by
      refine ⟨∑ r : R, M_bd r, ?_⟩
      rintro _ ⟨z, rfl⟩
      obtain ⟨r, hr, γ_Γ, hγ_Γ, hy⟩ := hcov z
      have heq : classicalWeightedNorm (k : ℤ) φ z =
          classicalWeightedNorm (k : ℤ) (slash (k : ℤ) r⁻¹ φ) ((r * γ_Γ) • z) := by
        rw [classicalWeightedNorm_slash (k : ℤ) r⁻¹,
          ← mul_smul, inv_mul_cancel_left, ← classicalWeightedNorm_slash (k : ℤ) γ_Γ,
          hφ.2.1 γ_Γ hγ_Γ]
      rw [heq]
      exact (hM_le ⟨r, hr⟩ _ hy).trans
        (Finset.single_le_sum (fun x _ ↦ hM_nn x) (Finset.mem_univ (⟨r, hr⟩ : R)))
    let M₀ : ℝ := sSup S_set
    have hM₀_nn : 0 ≤ M₀ :=
      (classicalWeightedNorm_nonneg (k : ℤ) φ (fun _ ↦ UpperHalfPlane.I)).trans
        (le_csSup hS_bdd ⟨fun _ ↦ UpperHalfPlane.I, rfl⟩)
    have hM₀_le (z : HilbertHalfSpace F) : classicalWeightedNorm (k : ℤ) φ z ≤ M₀ :=
      le_csSup hS_bdd ⟨z, rfl⟩
    have h_half (z : HilbertHalfSpace F) : classicalWeightedNorm (k : ℤ) φ z ≤ (1 / 2) * M₀ := by
      obtain ⟨r, hr, γ_Γ, hγ_Γ, hy⟩ := hcov z
      let r' : R := ⟨r, hr⟩
      set z' := (r * γ_Γ) • z
      have heq : classicalWeightedNorm (k : ℤ) φ z =
          classicalWeightedNorm (k : ℤ) (slash (k : ℤ) r⁻¹ φ) z' := by
        rw [classicalWeightedNorm_slash (k : ℤ) r⁻¹,
          ← mul_smul, inv_mul_cancel_left, ← classicalWeightedNorm_slash (k : ℤ) γ_Γ,
          hφ.2.1 γ_Γ hγ_Γ]
      rw [heq]
      let ψ : HilbertHalfSpace F → ℂ := slash (k : ℤ) r⁻¹ φ
      have hhol : IsHolomorphic ψ := hφ.1.slash (k : ℤ) (inv_mem (hR_pos r hr))
      have hper : IsPeriodic (I_r r') ψ := hper_r (k : ℤ) r' hφ
      have hbdd : ψ =O[atImInfty] fun _ ↦ (1 : ℂ) := hφ.2.2 r⁻¹ (inv_mem (hR_pos r hr))
      have hMψ (w : HilbertHalfSpace F) : classicalWeightedNorm (k : ℤ) ψ w ≤ M₀ := by
        rw [classicalWeightedNorm_slash (k : ℤ) r⁻¹]; exact hM₀_le _
      let P_im : ℝ := (∏ w : InfinitePlace F, (z' w).im) ^ (((k : ℤ) : ℝ) / 2)
      have hP_pos : 0 < P_im := Real.rpow_pos_of_pos (Finset.prod_pos fun w _ ↦ (z' w).im_pos) _
      let B : ℝ := A_lin * (k : ℝ) + B_0
      have hbd_term : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I_r r' : FractionalIdeal (𝓞 F)⁰ F)},
          ‖fourierCoeff (I_r r') ψ b.1 * eF b.1 z'‖ ≤
            (M₀ / (2 * S_tot * P_im)) *
              (if NumberField.IsTotallyPositive b.1 then
                Real.exp (-(Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b.1) else 0) := by
        intro b
        by_cases hcond : NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1
        · let t : InfinitePlace F → ℝ := fun w ↦ realEmb w b.1 * (z' w).im
          have ht_pos (w : InfinitePlace F) : 0 < t w :=
            mul_pos (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)) (z' w).im_pos
          let T : ℝ := ∑ w : InfinitePlace F, t w
          have hT_pos : 0 < T := Finset.sum_pos (fun w _ ↦ ht_pos w) Finset.univ_nonempty
          have heF_norm : ‖eF b.1 z'‖ = Real.exp (-2 * Real.pi * T) := by
            simp only [eF, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Finset.mul_sum, T, t]
          have hTy : y₀ * ∑ w : InfinitePlace F, realEmb w b.1 ≤ T := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun w _ ↦ by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hy w)
                (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)).le
          have hpi_B : Real.pi * y₀ / 2 * B ≥ d ^ 2 * (k : ℝ) + 2 * Real.pi * d + Real.log (2 * S_tot) := by
            have h1 : Real.pi * y₀ / 2 * (A_lin * (k : ℝ)) ≥ d ^ 2 * (k : ℝ) := by
              dsimp only [A_lin]
              have hpy : 0 < Real.pi * y₀ := mul_pos Real.pi_pos hy₀
              have h2 : Real.pi * y₀ / 2 * ((2 * d ^ 2) / (Real.pi * y₀)) = d ^ 2 := by
                field_simp [hpy.ne']
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
            have h2 : Real.pi * y₀ / 2 * B_0 ≥ 2 * Real.pi * d + max 0 (Real.log (2 * S_tot)) := by
              dsimp only [B_0]
              have hpy : 0 < Real.pi * y₀ := mul_pos Real.pi_pos hy₀
              have h3 : Real.pi * y₀ / 2 * (2 / (Real.pi * y₀)) = 1 := by field_simp [hpy.ne']
              rw [mul_add, ← mul_assoc, h3, one_mul, mul_one]; linarith [hc_pos]
            linarith [le_max_right (0 : ℝ) (Real.log (2 * S_tot))]
          have htail_exp : Real.exp (d ^ 2 * (k : ℝ) + 2 * Real.pi * d) * Real.exp (-Real.pi * T) ≤
              (2 * S_tot)⁻¹ * Real.exp (-(Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b.1) := by
            rw [← Real.exp_add, ← Real.exp_log (show 0 < 2 * S_tot by positivity),
              ← Real.exp_neg, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hT1 : Real.pi * y₀ * ∑ w : InfinitePlace F, realEmb w b.1 ≤ Real.pi * T := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTy Real.pi_pos.le
            have hT2 : Real.pi * y₀ / 2 * B ≤ Real.pi * y₀ / 2 * ∑ w : InfinitePlace F, realEmb w b.1 :=
              mul_le_mul_of_nonneg_left hcond.2.le hc_pos.le
            linarith
          have hcore : P_im * ‖fourierCoeff (I_r r') ψ b.1 * eF b.1 z'‖ ≤
              M₀ * (2 * S_tot)⁻¹ * Real.exp (-(Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b.1) := by
            rw [norm_mul, heF_norm]
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · have hfc := norm_fourierCoeff_le_of_weightedNorm_le hhol hper hM₀_nn hMψ hcond.1
                (s := 1) zero_lt_one
              have hP1 : P_im = 1 := by simp [P_im]
              rw [hP1, one_mul]
              calc ‖fourierCoeff (I_r r') ψ b.1‖ * Real.exp (-2 * Real.pi * T)
                  ≤ M₀ * Real.exp (2 * Real.pi * d) * Real.exp (-2 * Real.pi * T) := by
                    have hfc' : ‖fourierCoeff (I_r r') ψ b.1‖ ≤ M₀ * Real.exp (2 * Real.pi * d) := by
                      simpa [d] using hfc
                    exact mul_le_mul_of_nonneg_right hfc' (Real.exp_nonneg _)
                _ ≤ M₀ * (Real.exp (d ^ 2 * (0 : ℕ) + 2 * Real.pi * d) * Real.exp (-Real.pi * T)) := by
                    rw [Nat.cast_zero, mul_zero, zero_add, mul_assoc]
                    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (Real.exp_nonneg _)) hM₀_nn
                _ ≤ M₀ * ((2 * S_tot)⁻¹ * Real.exp (-(Real.pi * y₀ / 2) * ∑ w, realEmb w b.1)) :=
                    mul_le_mul_of_nonneg_left (by simpa using htail_exp) hM₀_nn
                _ = _ := by ring
            · let α : ℝ := d * (k : ℝ) / 2
              have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
              have hα_pos : 0 < α := by positivity
              let s : ℝ := α / Real.pi
              have hs_pos : 0 < s := by positivity
              have hfc := norm_fourierCoeff_le_of_weightedNorm_le hhol hper hM₀_nn hMψ hcond.1 hs_pos
              have hprod_le : (∏ w : InfinitePlace F, realEmb w b.1) ^ (((k : ℤ) : ℝ) / 2) * P_im ≤
                  T ^ α := by
                have h1 : ∏ w : InfinitePlace F, t w ≤ T ^ Fintype.card (InfinitePlace F) := by
                  rw [← Finset.card_univ, ← Finset.prod_const (s := Finset.univ) (b := T)]
                  gcongr
                  · exact fun w _ ↦ (ht_pos w).le
                  · exact Finset.single_le_sum (fun v _ ↦ (ht_pos v).le) (Finset.mem_univ _)
                have hbn : 0 ≤ ∏ w : InfinitePlace F, realEmb w b.1 :=
                  Finset.prod_nonneg fun w _ ↦
                    (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)).le
                rw [show (∏ w : InfinitePlace F, realEmb w b.1) ^ (((k : ℤ) : ℝ) / 2) * P_im =
                    (∏ w : InfinitePlace F, t w) ^ (((k : ℤ) : ℝ) / 2) by
                  dsimp only [P_im, t]
                  rw [← Real.mul_rpow hbn (Finset.prod_pos fun w _ ↦ (z' w).im_pos).le,
                    ← Finset.prod_mul_distrib]]
                exact (Real.rpow_le_rpow (Finset.prod_nonneg fun w _ ↦ (ht_pos w).le) h1
                  (by positivity)).trans_eq (by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1
                    dsimp only [α, d]; push_cast; ring)
              have hu_le : T ^ α * s ^ (-α) * Real.exp (-Real.pi * T) ≤ 1 := by
                have h1 : T / s ≤ Real.exp (T / s) := by linarith [Real.add_one_le_exp (T / s)]
                have h2 : (T / s) * Real.exp (-(T / s)) ≤ 1 := by
                  rw [Real.exp_neg]
                  exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
                    (mul_inv_cancel₀ (Real.exp_ne_zero _))
                have h3 : ((T / s) * Real.exp (-(T / s))) ^ α ≤ 1 :=
                  (Real.rpow_le_rpow (by positivity) h2 hα_pos.le).trans_eq (Real.one_rpow α)
                have h4 : ((T / s) * Real.exp (-(T / s))) ^ α =
                    T ^ α * s ^ (-α) * Real.exp (-Real.pi * T) := by
                  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
                    Real.div_rpow hT_pos.le hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le,
                    ← Real.exp_mul]
                  congr 2; dsimp only [s]; field_simp [Real.pi_pos.ne']
                rwa [← h4]
              have hexp_s : Real.exp (2 * Real.pi * d * s) ≤ Real.exp (d ^ 2 * (k : ℝ) + 2 * Real.pi * d) :=
                Real.exp_le_exp.mpr <| by
                  have : 2 * Real.pi * d * s = d ^ 2 * (k : ℝ) := by
                    dsimp only [s, α]; field_simp [Real.pi_pos.ne']
                  nlinarith [Real.pi_pos]
              have hsplit_exp : Real.exp (-2 * Real.pi * T) =
                  Real.exp (-Real.pi * T) * Real.exp (-Real.pi * T) := by
                rw [← Real.exp_add]; congr 1; ring
              calc P_im * (‖fourierCoeff (I_r r') ψ b.1‖ * Real.exp (-2 * Real.pi * T))
                  ≤ P_im * (M₀ * (∏ w : InfinitePlace F, realEmb w b.1) ^ (((k : ℤ) : ℝ) / 2) *
                      s ^ (-α) * Real.exp (2 * Real.pi * d * s) * Real.exp (-2 * Real.pi * T)) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) hP_pos.le
                    simpa [α, d, neg_mul, neg_div] using hfc
                _ = M₀ * (((∏ w : InfinitePlace F, realEmb w b.1) ^ (((k : ℤ) : ℝ) / 2) * P_im) *
                      s ^ (-α) * Real.exp (-Real.pi * T)) *
                      (Real.exp (2 * Real.pi * d * s) * Real.exp (-Real.pi * T)) := by
                    rw [hsplit_exp]; ring
                _ ≤ M₀ * (T ^ α * s ^ (-α) * Real.exp (-Real.pi * T)) *
                      (Real.exp (d ^ 2 * (k : ℝ) + 2 * Real.pi * d) * Real.exp (-Real.pi * T)) := by
                    gcongr
                _ ≤ M₀ * 1 * ((2 * S_tot)⁻¹ * Real.exp (-(Real.pi * y₀ / 2) * ∑ w, realEmb w b.1)) := by
                    gcongr
                _ = M₀ * (2 * S_tot)⁻¹ * Real.exp (-(Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b.1) := by
                    rw [mul_one, mul_assoc]
          rw [ite_eq_left hcond.1]
          have hdiv : M₀ / (2 * S_tot * P_im) = (M₀ * (2 * S_tot)⁻¹) / P_im := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
          rw [hdiv, div_mul_eq_mul_div, le_div_iff₀ hP_pos, mul_comm _ P_im]
          exact hcore
        · have hfc0 : fourierCoeff (I_r r') ψ b.1 = 0 := by
            by_contra hne
            have hsupp := fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd hne
            by_cases hle : ∑ w : InfinitePlace F, realEmb w b.1 ≤ B
            · exact hne (hzero r' b.1 b.2 hsupp hle)
            · rcases hsupp with h0 | htp
              · exact hle (by simp [h0, B]; positivity)
              · exact hcond ⟨htp, not_le.mp hle⟩
          simp only [hfc0, zero_mul, norm_zero]
          refine mul_nonneg (by positivity) (by split_ifs <;> positivity)
      calc classicalWeightedNorm (k : ℤ) ψ z' = P_im * ‖ψ z'‖ := rfl
        _ ≤ P_im * ((M₀ / (2 * S_tot * P_im)) * S_r r') :=
            mul_le_mul_of_nonneg_left
              ((hasSum_fourier_of_isBigO hhol hper hbdd z').norm_le_of_bounded
                ((hSr_sum r').hasSum.mul_left _) hbd_term) hP_pos.le
        _ ≤ P_im * ((M₀ / (2 * S_tot * P_im)) * S_tot) := by
            gcongr
            exact (Finset.single_le_sum (fun x _ ↦ hSr_nn x) (Finset.mem_univ r')).trans
              (by dsimp only [S_tot]; linarith)
        _ = (1 / 2) * M₀ := by field_simp [hP_pos.ne', hStot_pos.ne']
    have hM₀_zero : M₀ = 0 := by
      linarith [csSup_le hS_ne (by rintro _ ⟨z, rfl⟩; exact h_half z)]
    ext z
    have h0 := le_antisymm ((hM₀_le z).trans_eq hM₀_zero) (classicalWeightedNorm_nonneg (k : ℤ) φ z)
    have hP_pos : 0 < (∏ w : InfinitePlace F, (z w).im) ^ (((k : ℤ) : ℝ) / 2) :=
      Real.rpow_pos_of_pos (Finset.prod_pos fun w _ ↦ (z w).im_pos) _
    exact norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hP_pos.ne')
  choose K_r hKr_pos hKr_bd using fun r : R ↦ card_dual_pos_trace_le_poly (I_r r)
  let K_max : ℕ := 1 + ∑ r : R, K_r r
  let C_B : ℕ := Nat.ceil A_lin + Nat.ceil B_0 + 2
  let C_Γ : ℕ := R.card * (2 * K_max * C_B + 1) ^ Module.finrank ℚ F
  refine ⟨C_Γ, fun k ↦ ?_⟩
  let B : ℝ := A_lin * (k : ℝ) + B_0
  have hB_nn : 0 ≤ B := by positivity
  let S (r : R) : Type _ :=
    {b : F // b ∈ FractionalIdeal.dual ℤ ℚ (I_r r : FractionalIdeal (𝓞 F)⁰ F) ∧
      (b = 0 ∨ NumberField.IsTotallyPositive b) ∧ ∑ w : InfinitePlace F, realEmb w b ≤ B}
  have _ (r : R) : Finite (S r) := (finite_dual_pos_trace_le (I_r r) B).to_subtype
  have _ : Finite (Σ r : R, S r) := inferInstance
  let _ : Fintype (Σ r : R, S r) := Fintype.ofFinite _
  let ev : ClassicalModularFormSpace Γ (k : ℤ) →ₗ[ℂ] ((Σ r : R, S r) → ℂ) :=
    { toFun := fun φ idx ↦ fourierCoeff (I_r idx.1) (slash (k : ℤ) idx.1.1⁻¹ φ.1) idx.2.1
      map_add' := fun φ ψ ↦ funext fun idx ↦ by
        have hadd : slash (k : ℤ) idx.1.1⁻¹ (φ.1 + ψ.1) =
            slash (k : ℤ) idx.1.1⁻¹ φ.1 + slash (k : ℤ) idx.1.1⁻¹ ψ.1 := by
          ext z; simp [slash, mul_add]
        rw [Submodule.coe_add, hadd]
        exact fourierCoeff_add (I_r idx.1) (φ.2.1.slash (k : ℤ) (inv_mem (hR_pos idx.1.1 idx.1.2)))
          (ψ.2.1.slash (k : ℤ) (inv_mem (hR_pos idx.1.1 idx.1.2))) idx.2.1
      map_smul' := fun c φ ↦ funext fun idx ↦ by
        have hsm : slash (k : ℤ) idx.1.1⁻¹ (c • φ.1) = c • slash (k : ℤ) idx.1.1⁻¹ φ.1 := by
          ext z; simp [slash, mul_left_comm]
        rw [SetLike.val_smul, hsm]
        exact fourierCoeff_smul (I_r idx.1) c (slash (k : ℤ) idx.1.1⁻¹ φ.1) idx.2.1 }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ0
    exact Subtype.ext (hvan k φ.1 φ.2 fun r b hb hpos htr ↦
      congrFun hφ0 ⟨r, ⟨b, hb, hpos, htr⟩⟩)
  have hfin : FiniteDimensional ℂ (ClassicalModularFormSpace Γ (k : ℤ)) :=
    FiniteDimensional.of_injective ev hev_inj
  refine ⟨hfin, ?_⟩
  have hle1 : Module.finrank ℂ (ClassicalModularFormSpace Γ (k : ℤ)) ≤ Fintype.card (Σ r : R, S r) := by
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hev_inj
  have hceil_le : Nat.ceil B + 1 ≤ C_B * (k + 1) := by
    have hB_le : B ≤ ((Nat.ceil A_lin + Nat.ceil B_0) * (k + 1) : ℕ) := by
      dsimp only [B]; push_cast
      have h1 : A_lin ≤ Nat.ceil A_lin := Nat.le_ceil A_lin
      have h2 : B_0 ≤ Nat.ceil B_0 := Nat.le_ceil B_0
      nlinarith
    have hceil := Nat.ceil_le.mpr hB_le
    dsimp only [C_B]
    have : (Nat.ceil A_lin + Nat.ceil B_0) * (k + 1) + 1 ≤ (Nat.ceil A_lin + Nat.ceil B_0 + 2) * (k + 1) := by
      nlinarith
    omega
  have hcard_sig : Fintype.card (Σ r : R, S r) ≤ C_Γ * (k + 1) ^ Module.finrank ℚ F := by
    rw [← Nat.card_eq_fintype_card, Nat.card_sigma]
    calc ∑ r : R, Nat.card (S r)
        ≤ ∑ r : R, (2 * K_r r * (Nat.ceil B + 1) + 1) ^ Module.finrank ℚ F :=
          Finset.sum_le_sum fun r _ ↦ hKr_bd r B hB_nn
      _ ≤ ∑ _r : R, ((2 * K_max * C_B + 1) * (k + 1)) ^ Module.finrank ℚ F := by
          refine Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_left ?_ _
          have hKr : K_r r ≤ K_max := by
            have := Finset.single_le_sum (f := K_r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
            omega
          calc 2 * K_r r * (Nat.ceil B + 1) + 1
              ≤ 2 * K_max * (C_B * (k + 1)) + (k + 1) := by
                have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hKr) hceil_le
                omega
            _ = (2 * K_max * C_B + 1) * (k + 1) := by ring
      _ = C_Γ * (k + 1) ^ Module.finrank ℚ F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_pow]
          dsimp only [C_Γ]; ring
  exact hle1.trans hcard_sig

end DimBound

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
