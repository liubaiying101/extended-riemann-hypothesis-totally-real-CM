module

public import Lib.HilbertModularForms.Analytic.Components
public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Silliman.Theta.ThetaFourierUnit
public import Lib.HilbertModularForms.Silliman.Theta.ThetaUnitProduct

/-!
# Fourier Coefficients of Product Theta Series and `qExp (thetaForm P)`

Proves `fourierCoeff_submodule_prod` for any `integralAdeles`-submodule `L` with `1_L ∈ TestFn F 8`,
assembles `thetaForm P ∈ ModularForms (thetaWeight F) (K1 1)`, and proves `qExp_thetaForm`
(`const = 1`, `coeff ∈ 2 ℤ`).
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Theta

section ProductFourier

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem fourierCoeff_submodule_prod (P : PolarizationData F) (cl : NarrowClassGroup F)
    (L : Submodule (integralAdeles (𝓞 F) F) (Fin 8 → 𝔸ᶠ[𝓞 F, F]))
    (hL : (L : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator (1 : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) ∈ TestFn F 8)
    (u : UPlusQuot F → Fˣ) (hu : ∀ g, NumberField.IsTotallyPositive (u g : F))
    (hdual : ∀ x : Fin 8 → F, diag8 x ∈ L → ∀ g, (u g : F) * Q_E8 x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) :
    fourierCoeff (periodIdeal P cl)
        (fun z ↦ ∏ g : UPlusQuot F,
          thetaAdelic ((L : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1) (diagGLF (u g) 1 • z)) 0 = 1 ∧
      ∀ b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F), b ≠ 0 →
        ∃ n : ℤ,
          fourierCoeff (periodIdeal P cl)
            (fun z ↦ ∏ g : UPlusQuot F,
              thetaAdelic ((L : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1) (diagGLF (u g) 1 • z)) b =
            (2 * n : ℂ) := by
  classical
  let Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ := (L : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1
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
  let term (i : Fin nG) (z : HilbertHalfSpace F) (x : Fin 8 → F) : ℂ :=
    eF ((v i : F) * Q_E8 x) z * Φ (diag8 x)
  have hterm_eq (i : Fin nG) (z : HilbertHalfSpace F) (x : Fin 8 → F) :
      eF (Q_E8 x) (diagGLF (v i) 1 • z) * Φ (diag8 x) = term i z x := by
    congr 1; simp only [eF, hsm]; congr 1; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_; simp [map_mul]; ring
  have hnorm_summ (i : Fin nG) (z : HilbertHalfSpace F) :
      Summable fun x : Fin 8 → F ↦ ‖term i z x‖ := by
    refine (summable_norm_thetaTerm hL (hv_pos i) (fun w ↦ (z w).im) fun w ↦ (z w).im_pos).congr fun x ↦ ?_
    simp only [term, norm_mul, norm_eF_eq, Φ]
  have hprod_eq (z : HilbertHalfSpace F) :
      (∏ g : UPlusQuot F, thetaAdelic Φ (diagGLF (u g) 1 • z)) =
        ∑' X : Fin nG → (Fin 8 → F),
          (∏ i : Fin nG, Φ (diag8 (X i))) * eF (∑ i : Fin nG, (v i : F) * Q_E8 (X i)) z := by
    rw [← eG.prod_comp]
    have h1 : (∏ i : Fin nG, thetaAdelic Φ (diagGLF (v i) 1 • z)) =
        ∏ i : Fin nG, ∑' x : Fin 8 → F, term i z x := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [thetaAdelic]; exact tsum_congr fun x ↦ hterm_eq i z x
    rw [h1, prod_tsum_fin (fun i x ↦ term i z x) fun i ↦ hnorm_summ i z]
    refine tsum_congr fun X ↦ ?_
    simp only [term, Finset.prod_mul_distrib, mul_comm (∏ i, Φ (diag8 (X i)))]
    congr 1; simp only [eF, ← Complex.exp_sum]; congr 1
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; simp only [map_sum, Complex.ofReal_sum, Finset.sum_mul]
  have hf_all (b : F) (hb : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) :
      fourierCoeff I
          (fun z ↦ ∏ g : UPlusQuot F, thetaAdelic Φ (diagGLF (u g) 1 • z)) b =
        ∑' X : Fin nG → (Fin 8 → F),
          (∏ i : Fin nG, Φ (diag8 (X i))) *
            (if (∑ i : Fin nG, (v i : F) * Q_E8 (X i)) = b then (1 : ℂ) else 0) := by
    have hb_dual : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) := by
      rwa [dual_periodIdeal]
    rw [fourierCoeff_of_mem_dual _ hb_dual]
    simp_rw [hprod_eq]
    let F_int (X : Fin nG → (Fin 8 → F))
        (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) : ℂ :=
      (∏ i : Fin nG, Φ (diag8 (X i))) *
        (eF (∑ i : Fin nG, (v i : F) * Q_E8 (X i)) (realLinComb I t) * (eF b (realLinComb I t))⁻¹)
    have hF_eq : (fun t ↦ (∑' X : Fin nG → (Fin 8 → F), (∏ i, Φ (diag8 (X i))) *
          eF (∑ i, (v i : F) * Q_E8 (X i)) (realLinComb I t)) * (eF b (realLinComb I t))⁻¹) =
        fun t ↦ ∑' X : Fin nG → (Fin 8 → F), F_int X t := by
      ext t
      rw [← tsum_mul_right]
      exact tsum_congr fun X ↦ by dsimp only [F_int]; ring
    have hF_int (X : Fin nG → (Fin 8 → F)) :
        IntegrableOn (F_int X) (unitCube I) volume :=
      (Continuous.mul continuous_const ((continuous_comp_realLinComb (isHolomorphic_eF _)).mul
        ((continuous_comp_realLinComb (isHolomorphic_eF _)).inv₀ fun _ ↦
          Complex.exp_ne_zero _))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hF_summ : Summable fun X : Fin nG → (Fin 8 → F) ↦ ∫ t in unitCube I, ‖F_int X t‖ := by
      let C_b : ℝ := Real.exp (2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b)
      have hterm_bd (X : Fin nG → (Fin 8 → F)) (t : _) :
          ‖F_int X t‖ = C_b * ∏ i : Fin nG,
            (Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_E8 (X i))) *
              ‖Φ (diag8 (X i))‖) := by
        dsimp [F_int]
        rw [norm_mul, norm_mul, norm_inv, norm_eF_eq, norm_eF_eq]
        have him : ∀ w, (realLinComb I t w).im = 1 := fun w ↦ by
          change (realLinComb I t w : ℂ).im = 1
          simp only [realLinComb, UpperHalfPlane.coe_vadd, Complex.add_im, Complex.ofReal_im, zero_add]
          rfl
        simp_rw [him, mul_one]
        have heq_e : Real.exp (-2 * Real.pi * ∑ w, realEmb w (∑ i, (v i : F) * Q_E8 (X i))) =
            ∏ i : Fin nG, Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_E8 (X i))) := by
          rw [← Real.exp_sum]; congr 1
          simp_rw [map_sum]; rw [Finset.sum_comm, ← Finset.mul_sum]
        have hexp_inv : (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b))⁻¹ = C_b := by
          simp [C_b, Real.exp_neg]
        rw [norm_prod, heq_e, hexp_inv, Finset.prod_mul_distrib]; ring
      have hs_prod := summable_norm_finProd
        (fun i x ↦ ((Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_E8 x)) : ℝ) : ℂ) * Φ (diag8 x))
        fun i ↦ by
          refine (summable_norm_thetaTerm hL (hv_pos i) (fun _ ↦ 1) fun _ ↦ zero_lt_one).congr fun x ↦ ?_
          simp only [mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Φ]
      refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        fun _ _ ↦ norm_nonneg _) (fun X ↦ le_of_eq <| by calc
          ∫ t in unitCube I, ‖F_int X t‖
            = ∫ _t in unitCube I, C_b * ∏ i : Fin nG,
                (Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_E8 (X i))) * ‖Φ (diag8 (X i))‖) :=
              setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ hterm_bd X t
          _ = C_b * ∏ i : Fin nG,
                (Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_E8 (X i))) * ‖Φ (diag8 (X i))‖) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitCube, ENNReal.toReal_one, one_mul]
          _ = C_b * ‖∏ i : Fin nG,
                (((Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_E8 (X i))) : ℝ) : ℂ) *
                  Φ (diag8 (X i)))‖ := by
              congr 1; rw [norm_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
        (hs_prod.mul_left C_b)
    have hcount : Countable (Fin nG → (Fin 8 → F)) := by
      have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
      infer_instance
    rw [hF_eq, ← integral_tsum_of_summable_integral_norm hF_int hF_summ]
    refine tsum_congr fun X ↦ ?_
    by_cases hX : ∀ i : Fin nG, diag8 (X i) ∈ L
    · have hΦX : (∏ i : Fin nG, Φ (diag8 (X i))) = 1 :=
        Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hX i) _
      have hd_mem : (∑ i : Fin nG, (v i : F) * Q_E8 (X i)) - b ∈
          FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [dual_periodIdeal]
        exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦ hdual (X i) (hX i) (eG i)) hb
      have he_sub : ∀ z, eF (∑ i, (v i : F) * Q_E8 (X i)) z * (eF b z)⁻¹ =
          eF ((∑ i, (v i : F) * Q_E8 (X i)) - b) z := fun z ↦ by
        rw [eF, eF, eF, ← Complex.exp_neg, ← Complex.exp_add]; congr 1
        simp only [map_sub, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]; ring
      simp_rw [F_int, he_sub, integral_const_mul, integral_unitCube_eF_eq I hd_mem, sub_eq_zero]
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hX
      have hΦ0 : (∏ i : Fin nG, Φ (diag8 (X i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Set.indicator_of_notMem hi₀ (1 : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ))
      simp [F_int, hΦ0]
  refine ⟨?_, ?_⟩
  · rw [hf_all 0 (Submodule.zero_mem _), tsum_eq_single (0 : Fin nG → (Fin 8 → F))]
    · have h0 : diag8 (0 : Fin 8 → F) ∈ L := by
        convert L.zero_mem using 1; ext; simp [diag8]
      have hp : (∏ i : Fin nG, Φ (diag8 (0 : Fin 8 → F))) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ Set.indicator_of_mem h0 _
      simp [hp, Q_E8]
    · intro X hXne
      by_cases hXL : ∀ i, diag8 (X i) ∈ L
      · have hne0 : (∑ i : Fin nG, (v i : F) * Q_E8 (X i)) ≠ 0 := by
          intro hsum0
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXne
          have hi₀' : X i₀ ≠ 0 := fun h ↦ hi₀ (by simp [h])
          have hpos_i₀ : NumberField.IsTotallyPositive ((v i₀ : F) * Q_E8 (X i₀)) :=
            (hv_pos i₀).mul (Q_E8_pos_of_mem_L_unimodular hi₀')
          let w₀ : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
          have hge0 : ∀ i, 0 ≤ realEmb w₀ ((v i : F) * Q_E8 (X i)) := fun i ↦ by
            rw [map_mul]
            refine mul_nonneg
              (NumberField.isTotallyPositive_iff.mp (hv_pos i) w₀ (IsTotallyReal.isReal w₀)).le ?_
            by_cases hXi : X i = 0
            · simp [hXi, Q_E8]
            · exact (NumberField.isTotallyPositive_iff.mp (Q_E8_pos_of_mem_L_unimodular hXi)
                w₀ (IsTotallyReal.isReal w₀)).le
          have hsumR := congrArg (realEmb w₀) hsum0
          rw [map_sum, map_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hge0 i] at hsumR
          have hlt : 0 < realEmb w₀ ((v i₀ : F) * Q_E8 (X i₀)) :=
            NumberField.isTotallyPositive_iff.mp hpos_i₀ w₀ (IsTotallyReal.isReal w₀)
          linarith [hsumR i₀ (Finset.mem_univ i₀)]
        simp [hne0]
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hXL
        have h0 : (∏ i : Fin nG, Φ (diag8 (X i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀)
            (Set.indicator_of_notMem hi₀ (1 : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ))
        simp [h0]
  · intro b hb hb0
    rw [hf_all b hb]
    let S : Set (Fin nG → (Fin 8 → F)) :=
      {X | (∀ i, diag8 (X i) ∈ L) ∧ (∑ i : Fin nG, (v i : F) * Q_E8 (X i)) = b}
    have hS_fin : S.Finite := by
      let z₁ : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
      have hsumm : Summable fun X : Fin nG → (Fin 8 → F) ↦
          ‖(∏ i : Fin nG, Φ (diag8 (X i))) * eF (∑ i, (v i : F) * Q_E8 (X i)) z₁‖ := by
        have hs1 := summable_norm_finProd
          (fun i x ↦ ((Real.exp (-2 * Real.pi * ∑ w, realEmb w ((v i : F) * Q_E8 x)) : ℝ) : ℂ) * Φ (diag8 x))
          fun i ↦ by
            refine (summable_norm_thetaTerm hL (hv_pos i) (fun _ ↦ 1) fun _ ↦ zero_lt_one).congr fun x ↦ ?_
            simp only [mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Φ]
        refine hs1.congr fun X ↦ ?_
        have him : UpperHalfPlane.I.im = 1 := rfl
        rw [norm_mul, norm_eF_eq, norm_prod, norm_prod]
        simp only [z₁, him, mul_one, map_sum]
        simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [Finset.prod_mul_distrib, mul_comm (∏ b, ‖Φ (diag8 (X b))‖)]
        congr 1
        rw [← Real.exp_sum, Finset.sum_comm]
        congr 1; simp [Finset.mul_sum]
      have hne0 : 0 < ‖eF b z₁‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      have hsub : S ⊆ {X | ‖eF b z₁‖ / 2 ≤
          ‖(∏ i : Fin nG, Φ (diag8 (X i))) * eF (∑ i, (v i : F) * Q_E8 (X i)) z₁‖} := by
        intro X ⟨hXL, hXb⟩
        have hp : (∏ i : Fin nG, Φ (diag8 (X i))) = 1 :=
          Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hXL i) _
        change ‖eF b z₁‖ / 2 ≤ _
        rw [hp, one_mul, hXb]
        exact half_le_self hne0.le
      exact ((hsumm.tendsto_cofinite_zero.eventually (gt_mem_nhds (half_pos hne0))).filter_mono
        (le_refl _)).subset (fun X hX ↦ by
          have := hsub hX; change ‖eF b z₁‖ / 2 ≤ _ at this; change ¬ _ < _; linarith)
    let Sf : Finset (Fin nG → (Fin 8 → F)) := hS_fin.toFinset
    have hts : (∑' X : Fin nG → (Fin 8 → F),
          (∏ i : Fin nG, Φ (diag8 (X i))) *
            (if (∑ i : Fin nG, (v i : F) * Q_E8 (X i)) = b then (1 : ℂ) else 0)) =
        (Sf.card : ℂ) := by
      rw [tsum_eq_sum (s := Sf) fun X hXS ↦ ?_]
      · calc ∑ X ∈ Sf, (∏ i, Φ (diag8 (X i))) *
              (if (∑ i, (v i : F) * Q_E8 (X i)) = b then (1 : ℂ) else 0)
            = ∑ _X ∈ Sf, (1 : ℂ) := Finset.sum_congr rfl fun X hX ↦ by
              have hXS' := (Set.Finite.mem_toFinset _).mp hX
              have hp : (∏ i, Φ (diag8 (X i))) = 1 :=
                Finset.prod_eq_one fun i _ ↦ by dsimp only [Φ]; exact Set.indicator_of_mem (hXS'.1 i) _
              simp [hp, hXS'.2]
          _ = (Sf.card : ℂ) := by simp
      · by_cases hXL : ∀ i, diag8 (X i) ∈ L
        · have hne : (∑ i, (v i : F) * Q_E8 (X i)) ≠ b :=
            fun heq ↦ hXS ((Set.Finite.mem_toFinset _).mpr ⟨hXL, heq⟩)
          simp [hne]
        · obtain ⟨i₀, hi₀⟩ := not_forall.mp hXL
          have h0 : (∏ i, Φ (diag8 (X i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
              dsimp only [Φ]; exact Set.indicator_of_notMem hi₀ _
          simp [h0]
    let pickIdx (X : Fin nG → (Fin 8 → F)) : Fin nG :=
      if h : (Finset.univ.filter fun i : Fin nG ↦ X i ≠ 0).Nonempty then
        (Finset.univ.filter fun i : Fin nG ↦ X i ≠ 0).min' h
      else 0
    let τ (X : Fin nG → (Fin 8 → F)) : Fin nG → (Fin 8 → F) :=
      Function.update X (pickIdx X) (-X (pickIdx X))
    have hne_X (X : Fin nG → (Fin 8 → F)) (hX : X ∈ Sf) :
        (Finset.univ.filter fun i : Fin nG ↦ X i ≠ 0).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ i, X i = 0 := fun i ↦ by
        by_contra hi
        have hm : i ∈ Finset.univ.filter fun j ↦ X j ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hempty] at hm; simp at hm
      have hXb := ((Set.Finite.mem_toFinset _).mp hX).2
      simp [hall0, Q_E8] at hXb; exact hb0 hXb.symm
    have hpick_mem (X : Fin nG → (Fin 8 → F)) (hX : X ∈ Sf) : X (pickIdx X) ≠ 0 := by
      have hne := hne_X X hX
      dsimp only [pickIdx]; simp only [hne, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hτ_filt (X : Fin nG → (Fin 8 → F)) (hX : X ∈ Sf) :
        (Finset.univ.filter fun i : Fin nG ↦ τ X i ≠ 0) =
          Finset.univ.filter fun i : Fin nG ↦ X i ≠ 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ, Function.update_apply]
      split_ifs with hi
      · subst hi; simp [hpick_mem X hX]
      · exact Iff.rfl
    have hτ_pick (X : Fin nG → (Fin 8 → F)) (hX : X ∈ Sf) : pickIdx (τ X) = pickIdx X := by
      dsimp only [pickIdx]
      have hne1 : (Finset.univ.filter fun i : Fin nG ↦ τ X i ≠ 0).Nonempty := by
        rw [hτ_filt X hX]; exact hne_X X hX
      simp only [hne1, hne_X X hX, ↓reduceDIte]; congr 1; exact hτ_filt X hX
    have hτ_mem (X : Fin nG → (Fin 8 → F)) (hX : X ∈ Sf) : τ X ∈ Sf := by
      have hXS := (Set.Finite.mem_toFinset _).mp hX
      refine (Set.Finite.mem_toFinset _).mpr ⟨fun i ↦ ?_, ?_⟩
      · simp only [τ, Function.update_apply]
        split_ifs
        · convert L.neg_mem (hXS.1 (pickIdx X)) using 1; ext; simp [diag8]
        · exact hXS.1 i
      · rw [← hXS.2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [τ, Function.update_apply]
        split_ifs with hi
        · subst hi; simp [Q_E8]
        · rfl
    have hτ_inv (X : Fin nG → (Fin 8 → F)) (hX : X ∈ Sf) : τ (τ X) = X := by
      ext i k
      by_cases hi : i = pickIdx X <;> simp [τ, Function.update_apply, hτ_pick X hX, hi]
    have hτ_ne (X : Fin nG → (Fin 8 → F)) (hX : X ∈ Sf) : τ X ≠ X := fun heq ↦ by
      have h1 := congrFun heq (pickIdx X)
      simp only [τ, Function.update_self] at h1
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (hpick_mem X hX)
      exact hk (CharZero.eq_neg_self_iff.mp (congrFun h1 k).symm)
    obtain ⟨n, hn⟩ := even_card_of_fpf_invol Sf τ hτ_mem hτ_inv hτ_ne
    refine ⟨n, ?_⟩
    rw [hts, hn]; push_cast; ring

end ProductFourier

section ThetaForm
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Global adelic `E_8` theta modular form `Θ_P ∈ M_{k₀}(K₁(1))`. -/
def thetaForm (P : PolarizationData F) : AdelicFn F :=
  ofComponents P (thetaWeight F) 1 (thetaScaled P)
theorem thetaForm_mem_ModularForms (P : PolarizationData F) :
    thetaForm P ∈ ModularForms (thetaWeight F) (K1 (1 : (Ideal (𝓞 F))⁰)) :=
  ofComponents_mem_ModularForms P (thetaScaled_slash_gamma P)
    (thetaScaled_isHolomorphic P) (fun cl _ hγ ↦ thetaScaled_bounded P cl hγ)
theorem component_thetaForm (P : PolarizationData F) (cl : NarrowClassGroup F) :
    component P cl (thetaForm P) = thetaScaled P cl :=
  component_ofComponents P (thetaScaled_slash_gamma P) cl

theorem qExp_thetaForm (P : PolarizationData F) :
    ∃ q₀ : QExpansion F ℤ,
      QExpansion.map (Int.castRingHom ℂ) q₀ = qExp P (thetaWeight F) (thetaForm P) ∧
      (∀ 𝔪, (2 : ℤ) ∣ q₀.coeff 𝔪) ∧ (∀ cl, q₀.const cl = 1) := by
  have hq : ∀ cl, fourierCoeff (periodIdeal P cl) (thetaUnscaled P cl) 0 = 1 ∧
      ∀ b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F), b ≠ 0 →
        ∃ n : ℤ, fourierCoeff (periodIdeal P cl) (thetaUnscaled P cl) b = (2 * n : ℂ) := fun cl ↦ by
    have hfun : thetaUnscaled P cl = fun z ↦ ∏ g : UPlusQuot F,
        thetaAdelic ((L_adelic (P.t cl) : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1)
          (diagGLF (toFUnit (cosetRep g)) 1 • z) :=
      funext fun z ↦ by simp only [thetaUnscaled, thetaTwist_apply, thetaComponent]
    rw [hfun]
    exact fourierCoeff_submodule_prod P cl (L_adelic (P.t cl)) (L_adelic_indicator_mem_TestFn (P.t cl))
      (fun g ↦ toFUnit (cosetRep g)) (fun g ↦ toFUnit_totallyPositive (cosetRep g)) fun x hx g ↦ by
        have hmem := (algebraMap_vec_mem_L_adelic_iff (P.t cl) x).mp hx
        have hq := Q_E8_mem_of_mem_L_unimodular (P.t cl) hmem
        have h1 : (toFUnit (cosetRep g) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
          (FractionalIdeal.mem_one_iff _).mpr ⟨(cosetRep g).1, rfl⟩
        simpa using FractionalIdeal.mul_mem_mul h1 hq
  have hnorm (cl : NarrowClassGroup F) :
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        ((thetaWeight F : ℝ) / 2) : ℝ) : ℂ) * normFactor P (thetaWeight F) cl = 1 := by
    have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))))
    simp only [normFactor, ← Complex.ofReal_mul]
    rw [← Real.rpow_add hpos, show (thetaWeight F : ℝ) / 2 + -(thetaWeight F : ℝ) / 2 = 0 by ring,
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
      have ht := NumberField.isTotallyPositive_iff.mp hb_spec.1 (Classical.arbitrary _) (IsTotallyReal.isReal _)
      dsimp only [b] at h; rw [h, map_zero] at ht; exact lt_irrefl 0 ht
    exact (hq cl).2 b hb_mem hb0
  refine ⟨(fun 𝔪 ↦ 2 * n_fn 𝔪, fun _ ↦ 1), Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_),
    fun 𝔪 ↦ ⟨n_fn 𝔪, rfl⟩, fun _ ↦ rfl⟩
  · simp only [QExpansion.map, qExp, component_thetaForm, thetaScaled, fourierCoeff_smul]
    change ((2 * n_fn 𝔪 : ℤ) : ℂ) = _ * fourierCoeff (periodIdeal P (posGeneratorClass 𝔪))
      (thetaUnscaled P (posGeneratorClass 𝔪)) (posGenerator P 𝔪) *
      normFactor P (thetaWeight F) (posGeneratorClass 𝔪)
    rw [hn_fn 𝔪]
    calc ((2 * n_fn 𝔪 : ℤ) : ℂ) = (2 * (n_fn 𝔪 : ℂ)) * 1 := by push_cast; ring
      _ = (2 * (n_fn 𝔪 : ℂ)) * (_ * normFactor P (thetaWeight F) (posGeneratorClass 𝔪)) := by
          rw [hnorm]
      _ = _ := by ring
  · change (QExpansion.map (Int.castRingHom ℂ) (fun 𝔪 ↦ 2 * n_fn 𝔪, fun _ ↦ 1)).const cl = _
    rw [QExpansion.map_const]
    simp only [QExpansion.const, qExp, component_thetaForm, thetaScaled, fourierCoeff_smul,
      (hq cl).1, mul_one, hnorm cl, map_one]

end ThetaForm

end Lib.HilbertModularForms.Silliman.Theta
