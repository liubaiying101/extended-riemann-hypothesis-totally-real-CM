module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Lib.HilbertGalois.Rational.Gamma0UnfoldingDomain
import Lib.HilbertGalois.Rational.PoincareProps
import Lib.HilbertGalois.Rational.RatClassicalAutomorphy
import Lib.HilbertGalois.Rational.RatClassicalBounds
import Lib.HilbertGalois.Rational.VerticalStripIntegral
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Classical Petersson unfolding of level-`N` Poincaré series

* `petersson_poincareTerm_eq`: pointwise unfolding identity
  `petersson k (poincareTerm k N χ n p) g_cl τ = petersson k (e_n) g_cl (poincareMatrix p • τ)`.
* `peterssonGamma0_poincareSeries`: exact unfolding
  `⟨P_{n, N, χ_ψ}, g_cl⟩_{Γ₀(N)} = ((k - 2)! / (4π n)^{k - 1}) · ratCoeff P k g n`
  via `hasSum_integral_of_dominated_convergence`, `isFundamentalDomain_iUnion_poincareMatrix`,
  `IsFundamentalDomain.setIntegral_eq`, and `setIntegral_petersson_exp_verticalStrip`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix MatrixGroups nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.Rational

private lemma poincareMatrix_bottom {N : ℕ} (p : PoincareRow N) :
    ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (p.1.1 : ℤ)) ∧
    ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.1.2) := by
  by_cases h : p.1.1 = 0
  · have hp := p.2.resolve_right (fun _ ↦ by omega)
    simp [poincareMatrix, h, hp.2]
  · simp [poincareMatrix, h]

private lemma poincareMatrix_mem_Gamma0 {N : ℕ} (p : PoincareRow N) :
    poincareMatrix p ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd, (poincareMatrix_bottom p).1]
  exact p.2.elim (fun h ↦ by simp [h.1]) (fun h ↦ Int.natCast_dvd_natCast.mpr h.2.1)

private lemma poincareDenom_eq (N : ℕ) (p : PoincareRow N) (τ : UpperHalfPlane) :
    ((p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)) =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (poincareMatrix p)) τ := by
  simp [UpperHalfPlane.denom, (poincareMatrix_bottom p).1, (poincareMatrix_bottom p).2]

private lemma poincareDenom_ne_zero {N : ℕ} (p : PoincareRow N) (τ : UpperHalfPlane) :
    ((p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)) ≠ 0 := by
  rw [poincareDenom_eq]
  exact UpperHalfPlane.denom_ne_zero _ τ

/-- Pointwise Petersson unfolding for a single Poincaré coset term `p : PoincareRow N`. -/
theorem petersson_poincareTerm_eq {k n : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) (p : PoincareRow (Ideal.absNorm 𝔫.1))
    (τ : UpperHalfPlane) :
    UpperHalfPlane.petersson (k : ℤ)
        (poincareTerm k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)) n p) (ratClassical g) τ =
      UpperHalfPlane.petersson (k : ℤ)
        (fun w : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (w : ℂ)))
        (ratClassical g) (poincareMatrix p • τ) := by
  let N := Ideal.absNorm 𝔫.1
  let γ : SL(2, ℤ) := poincareMatrix p
  let j : ℂ := (p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)
  have hslash := ratClassical_slash_gamma0 hg (poincareMatrix_mem_Gamma0 p) τ
  rw [(poincareMatrix_bottom p).1, (poincareMatrix_bottom p).2] at hslash
  have hslash' : j ^ (-(k : ℤ)) * ratClassical g (γ • τ) =
      ratDirichletChar 𝔫 ψ (p.1.2 : ZMod N) * ratClassical g τ := by
    simpa [j, N, γ] using hslash
  have him : (((γ • τ : UpperHalfPlane).im : ℝ) : ℂ) ^ (k : ℤ) =
      (j * starRingEnd ℂ j) ^ (-(k : ℤ)) * (τ.im : ℂ) ^ (k : ℤ) := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    have hdet : |(Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val| = 1 := by simp
    have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = j :=
      (poincareDenom_eq N p τ).symm
    change ((Matrix.SpecialLinearGroup.mapGL ℝ γ • τ).im : ℂ) ^ (k : ℤ) = _
    rw [h1, hdet, one_mul, hden, Complex.ofReal_div, div_zpow, zpow_neg,
      div_eq_mul_inv, Complex.mul_conj]
    ring
  rw [UpperHalfPlane.petersson, UpperHalfPlane.petersson]
  rw [poincareTerm, map_mul, map_mul, Complex.conj_conj, map_zpow₀]
  calc (ratDirichletChar 𝔫 ψ (p.1.2 : ZMod N) * (starRingEnd ℂ j) ^ (-(k : ℤ)) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ)))) *
        ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ)
      = (ratDirichletChar 𝔫 ψ (p.1.2 : ZMod N) * ratClassical g τ) *
          (starRingEnd ℂ j) ^ (-(k : ℤ)) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ))) *
          (τ.im : ℂ) ^ (k : ℤ) := by ring
    _ = (j ^ (-(k : ℤ)) * ratClassical g (γ • τ)) * (starRingEnd ℂ j) ^ (-(k : ℤ)) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ))) *
          (τ.im : ℂ) ^ (k : ℤ) := by rw [hslash']
    _ = starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ))) *
          ratClassical g (γ • τ) * ((j * starRingEnd ℂ j) ^ (-(k : ℤ)) * (τ.im : ℂ) ^ (k : ℤ)) := by
        rw [mul_zpow]; ring
    _ = _ := by rw [← him]

private lemma continuous_poincareTerm (k N n : ℕ) (χ : ZMod N → ℂ) (p : PoincareRow N) :
    Continuous (poincareTerm k N χ n p) := by
  unfold poincareTerm
  refine (continuous_const.mul ((Continuous.zpow₀ (by fun_prop) _ fun τ ↦
    Or.inl (poincareDenom_ne_zero p τ)))).mul ?_
  have hsmul : Continuous fun τ : UpperHalfPlane ↦ ((poincareMatrix p • τ : UpperHalfPlane) : ℂ) := by
    change Continuous fun τ : UpperHalfPlane ↦
      ((Matrix.SpecialLinearGroup.mapGL ℝ (poincareMatrix p) • τ : UpperHalfPlane) : ℂ)
    exact UpperHalfPlane.continuous_coe.comp (continuous_const_smul _)
  exact Complex.continuous_exp.comp (continuous_const.mul hsmul)

private lemma isOpen_gamma0FundDom (N : ℕ) : IsOpen (gamma0FundDom N) :=
  isOpen_iUnion fun q ↦ ModularGroup.isOpen_smul_fdo (q.out : SL(2, ℤ))⁻¹

private lemma petersson_exp_gammaInfty_inv {k n : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) (γ : gammaInftyPSL) (τ : UpperHalfPlane) :
    UpperHalfPlane.petersson (k : ℤ)
        (fun w : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (w : ℂ)))
        (ratClassical g) (γ • τ) =
      UpperHalfPlane.petersson (k : ℤ)
        (fun w : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (w : ℂ)))
        (ratClassical g) τ := by
  obtain ⟨a, ha, hγa⟩ := γ.2
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hsmul : γ • τ = (m : ℝ) +ᵥ τ := by
    change (γ : PSL(2, ℤ)) • τ = _
    rw [← hγa, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul]
    ext1
    rw [ModularGroup.coe_T_zpow_smul_eq, UpperHalfPlane.coe_vadd, add_comm]
    simp
  rw [hsmul]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((m : ℝ) +ᵥ τ : UpperHalfPlane) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) := by
    rw [UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add,
      show 2 * Real.pi * Complex.I * (n : ℂ) * ((m : ℝ) : ℂ) =
        ((n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [UpperHalfPlane.petersson, UpperHalfPlane.petersson, hexp, ratClassical_add_int hg m τ,
    UpperHalfPlane.vadd_im]

private lemma measurePreserving_sl_smul (γ : SL(2, ℤ)) :
    MeasurePreserving (fun τ : UpperHalfPlane ↦ γ • τ) volume volume := by
  change MeasurePreserving (fun τ : UpperHalfPlane ↦ Matrix.SpecialLinearGroup.mapGL ℝ γ • τ)
    volume volume
  exact measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ) volume

private lemma measurableEmbedding_sl_smul (γ : SL(2, ℤ)) :
    MeasurableEmbedding (fun τ : UpperHalfPlane ↦ γ • τ) := by
  change MeasurableEmbedding (fun τ : UpperHalfPlane ↦ Matrix.SpecialLinearGroup.mapGL ℝ γ • τ)
  exact measurableEmbedding_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ)

/-- Classical Petersson unfolding: `⟨P_{n, N, χ_ψ}, g_cl⟩_{Γ₀(N)} = ((k - 2)! / (4π n)^{k - 1}) · c_n(g)`. -/
theorem peterssonGamma0_poincareSeries {k n : ℕ} (hk3 : 3 ≤ k) (hn : 1 ≤ n)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (P : PolarizationData ℚ)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    peterssonGamma0 k (Ideal.absNorm 𝔫.1)
        (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)) n) (ratClassical g) =
      ((Nat.factorial (k - 2) : ℂ) / ((4 * Real.pi * (n : ℝ) : ℝ) : ℂ) ^ (k - 1)) *
        ratCoeff P (k : ℤ) g n := by
  set N : ℕ := Ideal.absNorm 𝔫.1
  set χ : DirichletCharacter ℂ N := ratDirichletChar 𝔫 ψ
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)
  set D : Set UpperHalfPlane := gamma0FundDom N
  set e_n : UpperHalfPlane → ℂ :=
    fun w ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (w : ℂ))
  set P_en_g : UpperHalfPlane → ℂ := UpperHalfPlane.petersson (k : ℤ) e_n (ratClassical g)
  set F : PoincareRow N → UpperHalfPlane → ℂ :=
    fun p τ ↦ UpperHalfPlane.petersson (k : ℤ) (poincareTerm k N (⇑χ) n p) (ratClassical g) τ
  set f : UpperHalfPlane → ℂ :=
    UpperHalfPlane.petersson (k : ℤ) (poincareSeries k N (⇑χ) n) (ratClassical g)
  set S : PoincareRow N → Set UpperHalfPlane := fun p ↦ (poincareMatrix p : SL(2, ℤ)) • D
  set U : Set UpperHalfPlane := ⋃ p : PoincareRow N, S p
  have h_cont_g : Continuous (ratClassical g) := continuous_ratClassical hg.1.1
  have hF_cont : ∀ p : PoincareRow N, Continuous (F p) := fun p ↦
    UpperHalfPlane.petersson_continuous (k : ℤ) (continuous_poincareTerm k N n (⇑χ) p) h_cont_g
  have ⟨h_fd_U, h_disj⟩ := isFundamentalDomain_iUnion_poincareMatrix (N := N) hN
  have h_fd_V := isFundamentalDomain_verticalStrip
  have h_inv := petersson_exp_gammaInfty_inv (n := n) hg
  have hV_int : IntegrableOn P_en_g verticalStrip :=
    integrableOn_petersson_exp_verticalStrip hk3 hn h_cont_g (exists_bound_ratClassical hg)
  have hU_int : IntegrableOn P_en_g U := (h_fd_U.integrableOn_iff h_fd_V h_inv).mpr hV_int
  have hS_nmeas : ∀ p : PoincareRow N, NullMeasurableSet (S p) volume := fun p ↦
    ((isOpen_gamma0FundDom N).measurableSet.nullMeasurableSet).smul (poincareMatrix p : SL(2, ℤ))
  have h_bound_sum : ∀ τ : UpperHalfPlane, Summable fun p : PoincareRow N ↦ ‖F p τ‖ := fun τ ↦ by
    have hnorm : ∀ p : PoincareRow N,
        ‖F p τ‖ = ‖poincareTerm k N (⇑χ) n p τ‖ * (‖ratClassical g τ‖ * τ.im ^ (k : ℤ)) := fun p ↦ by
      simp [F, UpperHalfPlane.petersson, abs_of_pos τ.im_pos, mul_assoc]
    simp_rw [hnorm]
    exact (summable_norm_poincareTerm hk3 hN χ hn τ).mul_right _
  have h_bound_meas : AEStronglyMeasurable (fun τ ↦ ∑' p : PoincareRow N, ‖F p τ‖)
      (volume.restrict D) := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun s ↦ ?_) (ae_of_all _ fun τ ↦ (h_bound_sum τ).hasSum)
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have h_bound_fin : HasFiniteIntegral (fun τ ↦ ∑' p : PoincareRow N, ‖F p τ‖)
      (volume.restrict D) := by
    have h_enorm : ∀ τ, ‖∑' p : PoincareRow N, ‖F p τ‖‖ₑ = ∑' p : PoincareRow N, ‖F p τ‖ₑ := fun τ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (h_bound_sum τ)]
      refine tsum_congr fun p ↦ ?_
      rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]
    change ∫⁻ τ in D, ‖∑' p : PoincareRow N, ‖F p τ‖‖ₑ < ⊤
    simp_rw [h_enorm]
    rw [lintegral_tsum fun p ↦ (hF_cont p).eNorm.aemeasurable]
    have h_piece : ∀ p : PoincareRow N,
        ∫⁻ τ in D, ‖F p τ‖ₑ = ∫⁻ w in S p, ‖P_en_g w‖ₑ := fun p ↦ by
      have h_eq_fn : (fun τ ↦ ‖F p τ‖ₑ) = fun τ ↦ ‖P_en_g ((poincareMatrix p : SL(2, ℤ)) • τ)‖ₑ :=
        funext fun τ ↦ congrArg eNorm (petersson_poincareTerm_eq hg p τ)
      rw [h_eq_fn, (measurePreserving_sl_smul (poincareMatrix p)).setLIntegral_comp_emb
        (measurableEmbedding_sl_smul (poincareMatrix p)) (fun w ↦ ‖P_en_g w‖ₑ) D, Set.image_smul]
    simp_rw [h_piece]
    rw [← lintegral_iUnion₀ hS_nmeas h_disj]
    exact hU_int.2
  have h_hasSum_F : ∀ τ : UpperHalfPlane, HasSum (fun p : PoincareRow N ↦ F p τ) (f τ) := fun τ ↦ by
    have hs := ((summable_norm_poincareTerm hk3 hN χ hn τ).of_norm).hasSum
    have hs_conj : HasSum (fun p ↦ starRingEnd ℂ (poincareTerm k N (⇑χ) n p τ))
        (starRingEnd ℂ (∑' p, poincareTerm k N (⇑χ) n p τ)) :=
      hs.map Complex.conjCLE (Complex.conjCLE.continuous)
    simpa [F, f, UpperHalfPlane.petersson, poincareSeries, mul_assoc] using
      hs_conj.mul_right (ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ))
  have h_dom := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun p τ ↦ ‖F p τ‖)
    (fun p ↦ (hF_cont p).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun τ ↦ le_rfl)
    (ae_of_all _ h_bound_sum)
    ⟨h_bound_meas, h_bound_fin⟩
    (ae_of_all _ h_hasSum_F)
  have h_int_eq : ∀ p : PoincareRow N, ∫ τ in D, F p τ = ∫ w in S p, P_en_g w := fun p ↦ by
    have h_eq_fn : (fun τ ↦ F p τ) = fun τ ↦ P_en_g ((poincareMatrix p : SL(2, ℤ)) • τ) :=
      funext fun τ ↦ petersson_poincareTerm_eq hg p τ
    rw [h_eq_fn, ← (measurePreserving_sl_smul (poincareMatrix p)).setIntegral_image_emb
      (measurableEmbedding_sl_smul (poincareMatrix p)) P_en_g D, Set.image_smul]
  calc peterssonGamma0 k N (poincareSeries k N (⇑χ) n) (ratClassical g)
      = ∫ τ in D, f τ := by rw [peterssonGamma0, UpperHalfPlane.peterssonInner_def]
    _ = ∑' p : PoincareRow N, ∫ τ in D, F p τ := h_dom.tsum_eq.symm
    _ = ∑' p : PoincareRow N, ∫ w in S p, P_en_g w := tsum_congr h_int_eq
    _ = ∫ w in U, P_en_g w := (MeasureTheory.integral_iUnion_ae hS_nmeas h_disj hU_int).symm
    _ = ∫ w in verticalStrip, P_en_g w := h_fd_U.setIntegral_eq h_fd_V h_inv
    _ = _ := setIntegral_petersson_exp_verticalStrip hk3 hn 𝔫 ψ P hg

end Lib.HilbertGalois.Rational
