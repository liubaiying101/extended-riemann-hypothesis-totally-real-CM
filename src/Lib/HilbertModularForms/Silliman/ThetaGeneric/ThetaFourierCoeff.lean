module

public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaFourierUnit
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaUnitProduct
import Lib.HilbertModularForms.Silliman.Theta.ThetaFourierUnit
import Lib.HilbertModularForms.Silliman.Theta.ThetaUnitProduct
import Lib.HilbertModularForms.Silliman.ThetaGeneric.AdelicSplitJoin

/-!
# Fourier Coefficients of Product Theta Series and `qExp (thetaForm D P)`

Proves `fourierCoeff_submodule_prod` for any `D.σ`-stable `integralAdeles`-submodule `L` with
`1_L ∈ TestFn F (m + m)` using `prime_dvd_card_of_fpf_action` on the diagonal `D.σ`-action,
and proves `qExp_thetaForm` (`const = 1`, `coeff ∈ p ℤ`).
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn UPlusQuot toFUnit cosetRep
  toFUnit_totallyPositive norm_eF_eq integral_unitCube_eF_eq summable_norm_finProd prod_tsum_fin)

section ProductFourier

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem fourierCoeff_submodule_prod {m p : ℕ} [Fact p.Prime] (D : ThetaLatticeData m p F)
    (P : PolarizationData F) (cl : NarrowClassGroup F)
    (L : Submodule (integralAdeles (𝓞 F) F) (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]))
    (hL : (L : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator
      (1 : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) ∈ TestFn F (m + m))
    (hσL : ∀ z ∈ L, (D.σ.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])).mulVec z ∈ L)
    (u : UPlusQuot F → Fˣ) (hu : ∀ g, NumberField.IsTotallyPositive (u g : F))
    (hdual : ∀ x : Fin (m + m) → F, diagVec x ∈ L → ∀ g,
      (u g : F) * Q_mat D.G x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) :
    fourierCoeff (periodIdeal P cl)
        (fun z ↦ ∏ g : UPlusQuot F,
          thetaAdelic D ((L : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
            (diagGLF (u g) 1 • z)) 0 = 1 ∧
      ∀ b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F), b ≠ 0 →
        ∃ n : ℤ,
          fourierCoeff (periodIdeal P cl)
            (fun z ↦ ∏ g : UPlusQuot F,
              thetaAdelic D ((L : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
                (diagGLF (u g) 1 • z)) b =
            ((p : ℂ) * n) := by
  classical
  let Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ := (L : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1
  let I := periodIdeal P cl
  let nG := Fintype.card (UPlusQuot F)
  let eG := (Fintype.equivFin (UPlusQuot F)).symm
  let v : Fin nG → Fˣ := fun i ↦ u (eG i)
  have hv_pos (i : Fin nG) : NumberField.IsTotallyPositive (v i : F) := hu (eG i)
  have hsm (i : Fin nG) (z : HilbertHalfSpace F) (w : InfinitePlace F) :
      ((diagGLF (v i) 1 • z) w : ℂ) = (realEmb w (v i : F) : ℂ) * (z w : ℂ) := by
    change ((toGLReal w (diagGLF (v i) 1) • z w : UpperHalfPlane) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos]
    · rw [UpperHalfPlane.num, UpperHalfPlane.denom]; simp [toGLReal, diagGLF]
    · change 0 < ((realEmb w).mapMatrix (diagGLF (v i) 1).1).det
      rw [← RingHom.map_det]
      simpa [diagGLF, realEmb] using
        NumberField.isTotallyPositive_iff.mp (hv_pos i) w (IsTotallyReal.isReal w)
  let term (i : Fin nG) (z : HilbertHalfSpace F) (x : Fin (m + m) → F) : ℂ :=
    eF ((v i : F) * Q_mat D.G x) z * Φ (diagVec x)
  have hterm_eq (i : Fin nG) (z : HilbertHalfSpace F) (x : Fin (m + m) → F) :
      eF (Q_mat D.G x) (diagGLF (v i) 1 • z) * Φ (diagVec x) = term i z x := by
    congr 1; simp only [eF, hsm]; congr 1; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_; simp [map_mul]; ring
  have hnorm_summ (i : Fin nG) (z : HilbertHalfSpace F) :
      Summable fun x : Fin (m + m) → F ↦ ‖term i z x‖ := by
    refine (summable_norm_thetaTerm D hL (hv_pos i) (fun w ↦ (z w).im)
      fun w ↦ (z w).im_pos).congr fun x ↦ ?_
    simp only [term, norm_mul, norm_eF_eq, Φ]
  have hprod_eq (z : HilbertHalfSpace F) :
      (∏ g : UPlusQuot F, thetaAdelic D Φ (diagGLF (u g) 1 • z)) =
        ∑' X : Fin nG → (Fin (m + m) → F),
          (∏ i : Fin nG, Φ (diagVec (X i))) * eF (∑ i : Fin nG, (v i : F) * Q_mat D.G (X i)) z := by
    rw [← eG.prod_comp]
    have h1 : (∏ i : Fin nG, thetaAdelic D Φ (diagGLF (v i) 1 • z)) =
        ∏ i : Fin nG, ∑' x : Fin (m + m) → F, term i z x := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [thetaAdelic]; exact tsum_congr fun x ↦ hterm_eq i z x
    rw [h1, prod_tsum_fin (fun i x ↦ term i z x) fun i ↦ hnorm_summ i z]
    refine tsum_congr fun X ↦ ?_
    simp only [term, Finset.prod_mul_distrib, mul_comm (∏ i, Φ (diagVec (X i)))]
    congr 1; simp only [eF, ← Complex.exp_sum]; congr 1
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; simp only [map_sum, Complex.ofReal_sum, Finset.sum_mul]
  have hf_all (b : F) (hb : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) :
      fourierCoeff I
          (fun z ↦ ∏ g : UPlusQuot F, thetaAdelic D Φ (diagGLF (u g) 1 • z)) b =
        ∑' X : Fin nG → (Fin (m + m) → F),
          (∏ i : Fin nG, Φ (diagVec (X i))) *
            (if (∑ i : Fin nG, (v i : F) * Q_mat D.G (X i)) = b then (1 : ℂ) else 0) := by
    have hb_dual : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) := by
      rwa [dual_periodIdeal]
    rw [fourierCoeff_of_mem_dual _ hb_dual]
    simp_rw [hprod_eq]
    let F_int (X : Fin nG → (Fin (m + m) → F))
        (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) : ℂ :=
      (∏ i : Fin nG, Φ (diagVec (X i))) *
        (eF (∑ i : Fin nG, (v i : F) * Q_mat D.G (X i)) (realLinComb I t) *
          (eF b (realLinComb I t))⁻¹)
    have hF_eq : (fun t ↦ (∑' X : Fin nG → (Fin (m + m) → F), (∏ i, Φ (diagVec (X i))) *
          eF (∑ i, (v i : F) * Q_mat D.G (X i)) (realLinComb I t)) * (eF b (realLinComb I t))⁻¹) =
        fun t ↦ ∑' X : Fin nG → (Fin (m + m) → F), F_int X t := by
      ext t
      rw [← tsum_mul_right]
      exact tsum_congr fun X ↦ by dsimp only [F_int]; ring
    have hF_int (X : Fin nG → (Fin (m + m) → F)) :
        IntegrableOn (F_int X) (unitCube I) volume :=
      (Continuous.mul continuous_const ((continuous_comp_realLinComb (isHolomorphic_eF _)).mul
        ((continuous_comp_realLinComb (isHolomorphic_eF _)).inv₀ fun _ ↦
          Complex.exp_ne_zero _))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hF_summ :
        Summable fun X : Fin nG → (Fin (m + m) → F) ↦ ∫ t in unitCube I, ‖F_int X t‖ := by
      let C_b : ℝ := Real.exp (2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b)
      have hterm_bd (X : Fin nG → (Fin (m + m) → F)) (t : _) :
          ‖F_int X t‖ = C_b * ∏ i : Fin nG,
            (Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_mat D.G (X i))) *
              ‖Φ (diagVec (X i))‖) := by
        dsimp [F_int]
        rw [norm_mul, norm_mul, norm_inv, norm_eF_eq, norm_eF_eq]
        have him : ∀ w, (realLinComb I t w).im = 1 := fun w ↦ by
          change (realLinComb I t w : ℂ).im = 1
          simp only [realLinComb, UpperHalfPlane.coe_vadd, Complex.add_im, Complex.ofReal_im, zero_add]
          rfl
        simp_rw [him, mul_one]
        have heq_e : Real.exp (-2 * Real.pi * ∑ w, realEmb w (∑ i, (v i : F) * Q_mat D.G (X i))) =
            ∏ i : Fin nG, Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_mat D.G (X i))) := by
          rw [← Real.exp_sum]; congr 1
          simp_rw [map_sum]; rw [Finset.sum_comm, ← Finset.mul_sum]
        have hexp_inv : (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b))⁻¹ = C_b := by
          simp [C_b, Real.exp_neg]
        rw [norm_prod, heq_e, hexp_inv, Finset.prod_mul_distrib]; ring
      have hs_prod := summable_norm_finProd
        (fun i x ↦ ((Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_mat D.G x)) : ℝ) : ℂ) *
          Φ (diagVec x))
        fun i ↦ by
          refine (summable_norm_thetaTerm D hL (hv_pos i) (fun _ ↦ 1) fun _ ↦ zero_lt_one).congr
            fun x ↦ ?_
          simp only [mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Φ]
      refine Summable.of_nonneg_of_le
        (fun _ ↦ setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
          fun _ _ ↦ norm_nonneg _)
        (fun X ↦ le_of_eq <| by calc
          ∫ t in unitCube I, ‖F_int X t‖
            = ∫ _t in unitCube I, C_b * ∏ i : Fin nG,
                (Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_mat D.G (X i))) *
                  ‖Φ (diagVec (X i))‖) :=
              setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
                fun t _ ↦ hterm_bd X t
          _ = C_b * ∏ i : Fin nG,
                (Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_mat D.G (X i))) *
                  ‖Φ (diagVec (X i))‖) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitCube,
                ENNReal.toReal_one, one_mul]
          _ = C_b * ‖∏ i : Fin nG,
                (((Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_mat D.G (X i))) : ℝ) : ℂ) *
                  Φ (diagVec (X i)))‖ := by
              congr 1; rw [norm_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
        (hs_prod.mul_left C_b)
    have hcount : Countable (Fin nG → (Fin (m + m) → F)) := by
      have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
      infer_instance
    rw [hF_eq, ← integral_tsum_of_summable_integral_norm hF_int hF_summ]
    refine tsum_congr fun X ↦ ?_
    by_cases hX : ∀ i : Fin nG, diagVec (X i) ∈ L
    · have hΦX : (∏ i : Fin nG, Φ (diagVec (X i))) = 1 :=
        Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hX i) _
      have hd_mem : (∑ i : Fin nG, (v i : F) * Q_mat D.G (X i)) - b ∈
          FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [dual_periodIdeal]
        exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦ hdual (X i) (hX i) (eG i)) hb
      have he_sub : ∀ z, eF (∑ i, (v i : F) * Q_mat D.G (X i)) z * (eF b z)⁻¹ =
          eF ((∑ i, (v i : F) * Q_mat D.G (X i)) - b) z := fun z ↦ by
        rw [eF, eF, eF, ← Complex.exp_neg, ← Complex.exp_add]; congr 1
        simp only [map_sub, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]; ring
      simp_rw [F_int, he_sub, integral_const_mul, integral_unitCube_eF_eq I hd_mem, sub_eq_zero]
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hX
      have hΦ0 : (∏ i : Fin nG, Φ (diagVec (X i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Set.indicator_of_notMem hi₀ (1 : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ))
      simp [F_int, hΦ0]
  refine ⟨?_, ?_⟩
  · rw [hf_all 0 (Submodule.zero_mem _), tsum_eq_single (0 : Fin nG → (Fin (m + m) → F))]
    · have h0 : diagVec (0 : Fin (m + m) → F) ∈ L := by
        convert L.zero_mem using 1; ext; simp [diagVec]
      have hp : (∏ i : Fin nG, Φ (diagVec (0 : Fin (m + m) → F))) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ Set.indicator_of_mem h0 _
      simp [hp, Q_mat]
    · intro X hXne
      by_cases hXL : ∀ i, diagVec (X i) ∈ L
      · have hne0 : (∑ i : Fin nG, (v i : F) * Q_mat D.G (X i)) ≠ 0 := by
          intro hsum0
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXne
          have hi₀' : X i₀ ≠ 0 := fun h ↦ hi₀ (by simp [h])
          have hpos_i₀ : NumberField.IsTotallyPositive ((v i₀ : F) * Q_mat D.G (X i₀)) :=
            (hv_pos i₀).mul (Q_pos_of_mem_L_unimodular D hi₀')
          let w₀ : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
          have hge0 : ∀ i, 0 ≤ realEmb w₀ ((v i : F) * Q_mat D.G (X i)) := fun i ↦ by
            rw [map_mul]
            refine mul_nonneg
              (NumberField.isTotallyPositive_iff.mp (hv_pos i) w₀ (IsTotallyReal.isReal w₀)).le ?_
            by_cases hXi : X i = 0
            · simp [hXi, Q_mat]
            · exact (NumberField.isTotallyPositive_iff.mp (Q_pos_of_mem_L_unimodular D hXi)
                w₀ (IsTotallyReal.isReal w₀)).le
          have hsumR := congrArg (realEmb w₀) hsum0
          rw [map_sum, map_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hge0 i] at hsumR
          have hlt : 0 < realEmb w₀ ((v i₀ : F) * Q_mat D.G (X i₀)) :=
            NumberField.isTotallyPositive_iff.mp hpos_i₀ w₀ (IsTotallyReal.isReal w₀)
          linarith [hsumR i₀ (Finset.mem_univ i₀)]
        simp [hne0]
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hXL
        have h0 : (∏ i : Fin nG, Φ (diagVec (X i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀)
            (Set.indicator_of_notMem hi₀ (1 : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ))
        simp [h0]
  · intro b hb hb0
    rw [hf_all b hb]
    let S : Set (Fin nG → (Fin (m + m) → F)) :=
      {X | (∀ i, diagVec (X i) ∈ L) ∧ (∑ i : Fin nG, (v i : F) * Q_mat D.G (X i)) = b}
    have hS_fin : S.Finite := by
      let z₁ : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
      have hsumm : Summable fun X : Fin nG → (Fin (m + m) → F) ↦
          ‖(∏ i : Fin nG, Φ (diagVec (X i))) * eF (∑ i, (v i : F) * Q_mat D.G (X i)) z₁‖ := by
        have hs1 := summable_norm_finProd
          (fun i x ↦ ((Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_mat D.G x)) : ℝ) : ℂ) *
            Φ (diagVec x))
          fun i ↦ by
            refine (summable_norm_thetaTerm D hL (hv_pos i) (fun _ ↦ 1) fun _ ↦ zero_lt_one).congr
              fun x ↦ ?_
            simp only [mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _), Φ]
        refine hs1.congr fun X ↦ ?_
        have him : UpperHalfPlane.I.im = 1 := rfl
        rw [norm_mul, norm_eF_eq, norm_prod, norm_prod]
        simp only [z₁, him, mul_one, map_sum]
        simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [Finset.prod_mul_distrib, mul_comm (∏ b, ‖Φ (diagVec (X b))‖)]
        congr 1
        rw [← Real.exp_sum, Finset.sum_comm]
        congr 1; simp [Finset.mul_sum]
      have hne0 : 0 < ‖eF b z₁‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      have hsub : S ⊆ {X | ‖eF b z₁‖ / 2 ≤
          ‖(∏ i : Fin nG, Φ (diagVec (X i))) * eF (∑ i, (v i : F) * Q_mat D.G (X i)) z₁‖} := by
        intro X ⟨hXL, hXb⟩
        have hp : (∏ i : Fin nG, Φ (diagVec (X i))) = 1 :=
          Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hXL i) _
        change ‖eF b z₁‖ / 2 ≤ _
        rw [hp, one_mul, hXb]
        exact half_le_self hne0.le
      exact ((hsumm.tendsto_cofinite_zero.eventually (gt_mem_nhds (half_pos hne0))).filter_mono
        (le_refl _)).subset (fun X hX ↦ by
          have := hsub hX; change ‖eF b z₁‖ / 2 ≤ _ at this; change ¬ _ < _; linarith)
    let Sf : Finset (Fin nG → (Fin (m + m) → F)) := hS_fin.toFinset
    have hts : (∑' X : Fin nG → (Fin (m + m) → F),
          (∏ i : Fin nG, Φ (diagVec (X i))) *
            (if (∑ i : Fin nG, (v i : F) * Q_mat D.G (X i)) = b then (1 : ℂ) else 0)) =
        (Sf.card : ℂ) := by
      rw [tsum_eq_sum (s := Sf) fun X hXS ↦ ?_]
      · calc ∑ X ∈ Sf, (∏ i, Φ (diagVec (X i))) *
              (if (∑ i, (v i : F) * Q_mat D.G (X i)) = b then (1 : ℂ) else 0)
            = ∑ _X ∈ Sf, (1 : ℂ) := Finset.sum_congr rfl fun X hX ↦ by
              have hXS' := (Set.Finite.mem_toFinset _).mp hX
              have hp : (∏ i, Φ (diagVec (X i))) = 1 :=
                Finset.prod_eq_one fun i _ ↦ by
                  dsimp only [Φ]; exact Set.indicator_of_mem (hXS'.1 i) _
              simp [hp, hXS'.2]
          _ = (Sf.card : ℂ) := by simp
      · by_cases hXL : ∀ i, diagVec (X i) ∈ L
        · have hne : (∑ i, (v i : F) * Q_mat D.G (X i)) ≠ b :=
            fun heq ↦ hXS ((Set.Finite.mem_toFinset _).mpr ⟨hXL, heq⟩)
          simp [hne]
        · obtain ⟨i₀, hi₀⟩ := not_forall.mp hXL
          have h0 : (∏ i, Φ (diagVec (X i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
              dsimp only [Φ]; exact Set.indicator_of_notMem hi₀ _
          simp [h0]
    let τ (X : Fin nG → (Fin (m + m) → F)) : Fin nG → (Fin (m + m) → F) :=
      fun i ↦ (D.σ.map (Int.castRingHom F)).mulVec (X i)
    have hτ_mem (X : Fin nG → (Fin (m + m) → F)) (hX : X ∈ Sf) : τ X ∈ Sf := by
      have hXS := (Set.Finite.mem_toFinset _).mp hX
      refine (Set.Finite.mem_toFinset _).mpr ⟨fun i ↦ ?_, ?_⟩
      · have hcomm : diagVec (τ X i) =
            (D.σ.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])).mulVec (diagVec (X i)) := by
          ext j
          simp [τ, diagVec, Matrix.mulVec, dotProduct, map_sum, map_mul, map_intCast]
        rw [hcomm]
        exact hσL _ (hXS.1 i)
      · rw [← hXS.2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [show Q_mat D.G (τ X i) = Q_mat D.G (X i) from D.Q_σ _]
    have hτ_iter (k : ℕ) (X : Fin nG → (Fin (m + m) → F)) (i : Fin nG) :
        (τ^[k] X) i = ((D.σ ^ k).map (Int.castRingHom F)).mulVec (X i) := by
      induction k with
      | zero => simp [Matrix.map_one]
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec]
        exact congrArg ((D.σ.map (Int.castRingHom F)).mulVec) (ih)
    have hτ_pow (X : Fin nG → (Fin (m + m) → F)) (_hX : X ∈ Sf) : τ^[p] X = X := by
      funext i; rw [hτ_iter p X i, D.hσ_pow,
        Matrix.map_one (Int.castRingHom F) (map_zero _) (map_one _), Matrix.one_mulVec]
    have hτ_ne (X : Fin nG → (Fin (m + m) → F)) (hX : X ∈ Sf) : τ X ≠ X := fun heq ↦ by
      have hall0 : ∀ i : Fin nG, X i = 0 := fun i ↦
        D.σ_fpf_of_charZero (X i) (congrFun heq i)
      have hXb := ((Set.Finite.mem_toFinset _).mp hX).2
      simp [hall0, Q_mat] at hXb
      exact hb0 hXb.symm
    obtain ⟨n, hn⟩ := prime_dvd_card_of_fpf_action Sf τ hτ_mem hτ_pow hτ_ne
    refine ⟨n, ?_⟩
    rw [hts, hn]; push_cast; ring

end ProductFourier

section QExpThetaForm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem qExp_thetaForm {m p : ℕ} [Fact p.Prime] (D : ThetaLatticeData m p F)
    (P : PolarizationData F) :
    ∃ q₀ : QExpansion F ℤ,
      QExpansion.map (Int.castRingHom ℂ) q₀ = qExp P (thetaWeight D) (thetaForm D P) ∧
      (∀ 𝔪, (p : ℤ) ∣ q₀.coeff 𝔪) ∧ (∀ cl, q₀.const cl = 1) := by
  have hq : ∀ cl, fourierCoeff (periodIdeal P cl) (thetaUnscaled D P cl) 0 = 1 ∧
      ∀ b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F), b ≠ 0 →
        ∃ n : ℤ, fourierCoeff (periodIdeal P cl) (thetaUnscaled D P cl) b = ((p : ℂ) * n) :=
    fun cl ↦ by
      have hfun : thetaUnscaled D P cl = fun z ↦ ∏ g : UPlusQuot F,
          thetaAdelic D ((L_adelic D (P.t cl) : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
            (diagGLF (toFUnit (cosetRep g)) 1 • z) :=
        funext fun z ↦ by simp only [thetaUnscaled, thetaTwist_apply, thetaComponent]
      rw [hfun]
      exact fourierCoeff_submodule_prod D P cl (L_adelic D (P.t cl))
        (L_adelic_indicator_mem_TestFn D (P.t cl))
        (fun _ hz ↦ σ_mem_L_adelic D (P.t cl) hz)
        (fun g ↦ toFUnit (cosetRep g)) (fun g ↦ toFUnit_totallyPositive (cosetRep g))
        fun x hx g ↦ by
          have hmem := (algebraMap_vec_mem_L_adelic_iff D (P.t cl) x).mp hx
          have hqm := Q_mem_of_mem_L_unimodular D (P.t cl) hmem
          have h1 : (toFUnit (cosetRep g) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
            (FractionalIdeal.mem_one_iff _).mpr ⟨(cosetRep g).1, rfl⟩
          simpa using FractionalIdeal.mul_mem_mul h1 hqm
  have hnorm (cl : NarrowClassGroup F) :
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) * normFactor P (thetaWeight D) cl = 1 := by
    have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))))
    simp only [normFactor, ← Complex.ofReal_mul]
    rw [← Real.rpow_add hpos, show (thetaWeight D : ℝ) / 2 + -(thetaWeight D : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  choose n_fn hn_fn using fun 𝔪 : (Ideal (𝓞 F))⁰ ↦ by
    set cl := posGeneratorClass 𝔪
    set b := posGenerator P 𝔪
    have hb_spec := posGenerator_spec P 𝔪
    have hb_mem : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      refine FractionalIdeal.spanSingleton_le_iff_mem.mp ?_
      rw [hb_spec.2]
      simpa using mul_le_mul_of_nonneg_right
        (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦ FractionalIdeal.coeIdeal_le_one hx)
        zero_le
    have hb0 : b ≠ 0 := fun h ↦ by
      have ht := NumberField.isTotallyPositive_iff.mp hb_spec.1 (Classical.arbitrary _)
        (IsTotallyReal.isReal _)
      dsimp only [b] at h; rw [h, map_zero] at ht; exact lt_irrefl 0 ht
    exact (hq cl).2 b hb_mem hb0
  refine ⟨(fun 𝔪 ↦ (p : ℤ) * n_fn 𝔪, fun _ ↦ 1),
    Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_),
    fun 𝔪 ↦ ⟨n_fn 𝔪, rfl⟩, fun _ ↦ rfl⟩
  · simp only [QExpansion.map, qExp, component_thetaForm, thetaScaled, fourierCoeff_smul]
    change (((p : ℤ) * n_fn 𝔪 : ℤ) : ℂ) = _ * fourierCoeff (periodIdeal P (posGeneratorClass 𝔪))
      (thetaUnscaled D P (posGeneratorClass 𝔪)) (posGenerator P 𝔪) *
      normFactor P (thetaWeight D) (posGeneratorClass 𝔪)
    rw [hn_fn 𝔪]
    calc (((p : ℤ) * n_fn 𝔪 : ℤ) : ℂ) = ((p : ℂ) * (n_fn 𝔪 : ℂ)) * 1 := by push_cast; ring
      _ = ((p : ℂ) * (n_fn 𝔪 : ℂ)) * (_ * normFactor P (thetaWeight D) (posGeneratorClass 𝔪)) := by
          rw [hnorm]
      _ = _ := by ring
  · change (QExpansion.map (Int.castRingHom ℂ) (fun 𝔪 ↦ (p : ℤ) * n_fn 𝔪, fun _ ↦ 1)).const cl = _
    rw [QExpansion.map_const]
    simp only [QExpansion.const, qExp, component_thetaForm, thetaScaled, fourierCoeff_smul,
      (hq cl).1, mul_one, hnorm cl, map_one]

end QExpThetaForm

end Lib.HilbertModularForms.Silliman.ThetaGeneric
