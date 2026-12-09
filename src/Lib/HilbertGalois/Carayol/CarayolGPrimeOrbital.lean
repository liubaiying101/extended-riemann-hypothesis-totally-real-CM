module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeOrbitalTerm
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Native `G'` Global `L¹` Summability and `carayolSimilRatPos` Trace Expansion

Proves `gPrime_orbital_summable_norm` and `gPrime_petersson_trace_eq_tsum_ratPos`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimeSummable

open Classical in
lemma gPrime_orbital_summable_norm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (c : G'CurveComponents D d K) :
    Summable fun γ : carayolSimilRatPos D d ↦
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        ‖gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ γ z‖ := by
  let K_D := D.adelicOrderUnits 𝒪
  let q_c := gPrimeQuatFactor c
  let F_c := gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
  have hF_meas := measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
  let Kc := gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hNeat c
  have hKc := isCompact_gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hKo hNeat c
  have hF_sub := gPrimeFundDomain_subset_compact τ₀ hF hindef hsplit 𝒪 hNeat c
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let ι₀ := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  let b (α : ι₀) : IndefWeightSpace F τ₀ w := e.symm (EuclideanSpace.basisFun ι₀ ℂ α)
  obtain ⟨C_Kc, _, hCK_bd⟩ : ∃ C_Kc > 0, ∀ (v z : UpperHalfPlane), z ∈ Kc →
      ‖carayolBergman1D (w.k τ₀) v z‖ * z.im ^ ((w.k τ₀ : ℝ) / 2) ≤
        C_Kc * ‖carayolBergman1D (w.k τ₀) v UpperHalfPlane.I‖ := by
    by_cases hne : Kc.Nonempty
    · obtain ⟨z_m, _, hmin⟩ := hKc.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
      obtain ⟨z_M, _, hmax⟩ := hKc.exists_isMaxOn hne (UpperHalfPlane.continuous_coe.norm.continuousOn)
      let c₀ : ℝ := min (1 / 3 : ℝ) (z_m.im / (2 * ‖(z_M : ℂ)‖ + 3))
      have hc₀ : 0 < c₀ := lt_min (by norm_num) (div_pos z_m.im_pos (by positivity))
      refine ⟨c₀ ^ (-(w.k τ₀ : ℤ)) * max ‖(z_M : ℂ)‖ 1 ^ ((w.k τ₀ : ℝ) / 2), by positivity, fun v z hz ↦ ?_⟩
      have hvI : ‖(v : ℂ) + Complex.I‖ ≤ ‖(v : ℂ)‖ + 1 := (norm_add_le _ _).trans (by simp)
      have hden : c₀ * ‖(v : ℂ) + Complex.I‖ ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := by
        have hz_le : ‖(z : ℂ)‖ ≤ ‖(z_M : ℂ)‖ := hmax hz
        have hzm_le : z_m.im ≤ z.im := hmin hz
        have hM_nn : 0 ≤ ‖(z_M : ℂ)‖ := norm_nonneg _
        by_cases hbig : 2 * (‖(z_M : ℂ)‖ + 1) ≤ ‖(v : ℂ)‖
        · have h1 : ‖(v : ℂ)‖ / 2 ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := by
            have htri : ‖(v : ℂ)‖ - ‖(z : ℂ)‖ ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := by
              simpa [Complex.norm_conj] using norm_sub_norm_le (v : ℂ) (starRingEnd ℂ (z : ℂ))
            linarith
          have h2 : ‖(v : ℂ) + Complex.I‖ ≤ (3 / 2 : ℝ) * ‖(v : ℂ)‖ := by linarith
          calc c₀ * ‖(v : ℂ) + Complex.I‖ ≤ (1 / 3) * ((3 / 2 : ℝ) * ‖(v : ℂ)‖) :=
                mul_le_mul (min_le_left _ _) h2 (norm_nonneg _) (by norm_num)
            _ = ‖(v : ℂ)‖ / 2 := by ring
            _ ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := h1
        · push Not at hbig
          have h2 : ‖(v : ℂ) + Complex.I‖ ≤ 2 * ‖(z_M : ℂ)‖ + 3 := by linarith
          have him : z_m.im ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := by
            have him_abs : |(v : ℂ).im + (z : ℂ).im| ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := by
              simpa using Complex.abs_im_le_norm ((v : ℂ) - starRingEnd ℂ (z : ℂ))
            rw [abs_of_pos (add_pos (by simpa using v.im_pos) (by simpa using z.im_pos))] at him_abs
            simp only [UpperHalfPlane.coe_im] at him_abs; linarith [v.im_pos]
          calc c₀ * ‖(v : ℂ) + Complex.I‖ ≤ (z_m.im / (2 * ‖(z_M : ℂ)‖ + 3)) * (2 * ‖(z_M : ℂ)‖ + 3) :=
                mul_le_mul (min_le_right _ _) h2 (norm_nonneg _) (by positivity)
            _ = z_m.im := by field_simp [show (2 * ‖(z_M : ℂ)‖ + 3 : ℝ) ≠ 0 by positivity]
            _ ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := him
      have hdiv : ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖⁻¹ ≤
          c₀⁻¹ * ‖(v : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)‖⁻¹ := by
        have hI : starRingEnd ℂ (UpperHalfPlane.I : ℂ) = -Complex.I := by simp
        rw [hI, sub_neg_eq_add, ← mul_inv]
        exact inv_anti₀ (mul_pos hc₀ (norm_pos_iff.mpr (by
          simpa [hI, sub_neg_eq_add] using sub_conj_ne_zero v UpperHalfPlane.I))) hden
      have hberg : ‖carayolBergman1D (w.k τ₀) v z‖ ≤
          c₀ ^ (-(w.k τ₀ : ℤ)) * ‖carayolBergman1D (w.k τ₀) v UpperHalfPlane.I‖ := by
        simp only [carayolBergman1D, norm_mul, norm_pow, norm_div]
        have hp : (‖(2 * Complex.I)‖ / ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖) ^ (w.k τ₀) ≤
            (c₀⁻¹ * (‖(2 * Complex.I)‖ / ‖(v : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)‖)) ^ (w.k τ₀) := by
          refine pow_le_pow_left₀ (by positivity) ?_ (w.k τ₀)
          have hm := mul_le_mul_of_nonneg_left hdiv (norm_nonneg (2 * Complex.I))
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hm
        rw [mul_pow, ← zpow_natCast c₀⁻¹, inv_zpow'] at hp
        simpa [norm_mul, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hp (norm_nonneg (((w.k τ₀ : ℂ) - 1) / (4 * (Real.pi : ℂ))))
      have him : z.im ^ ((w.k τ₀ : ℝ) / 2) ≤ max ‖(z_M : ℂ)‖ 1 ^ ((w.k τ₀ : ℝ) / 2) := by
        refine Real.rpow_le_rpow z.im_pos.le ?_ (by positivity)
        have hzim : z.im ≤ ‖(z : ℂ)‖ := by simpa [abs_of_pos z.im_pos] using Complex.abs_im_le_norm (z : ℂ)
        exact hzim.trans ((hmax hz).trans (le_max_left _ 1))
      exact (mul_le_mul hberg him (by positivity) (by positivity)).trans_eq (by ring)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun _ _ hz ↦ (hne ▸ hz).elim⟩
  have hsum_i (i : ι) : Summable fun γ : carayolSimilRatPos D d ↦
      ∫ z in F_c, ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then a i else 0) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ γ z‖ := by
    by_cases hex : ∃ γ₀ : carayolSimilRatPos D d, c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * (c.out * h i) ∈ K
    · obtain ⟨γ₀, hγ₀⟩ := hex
      obtain ⟨d₀', e₀', hd₀', hγ₀_eq⟩ := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) γ₀.2
      let d₀ : D.plusGroup τ₀ := ⟨d₀', hd₀'⟩
      let M₀ := D.toGL2Real τ₀ hsplit d₀.1
      let P_δ₀ : ℝ := (realEmb τ₀ (D.nrd d₀.1.val)) ^ (2 - c_w) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd d₀.1.val)) ^ (2 - c_w)
      let c₀ : ℝ := ‖(χ (New.principalIdele e₀') : ℂ)⁻¹‖
      let C_tot : ℝ := ‖a i‖ * c₀ * (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ * C_Kc
      let K₁ : Set UpperHalfPlane := (fun z : UpperHalfPlane ↦ M₀ • z) '' Kc
      have hK₁_cpt : IsCompact K₁ := hKc.image (continuous_const_smul _)
      have hsumm_g := ((summable_compact_bergman_barSmul D τ₀ hF hindef hsplit
        𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c hk₀ UpperHalfPlane.I hK₁_cpt).comp_injective
        (injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c)).mul_left C_tot
      let φ : gPrimeGammaStab D d K c.out → carayolSimilRatPos D d := fun η ↦ η.1 * γ₀
      have hφ_inj : Function.Injective φ := (mul_left_injective γ₀).comp Subtype.val_injective
      have hcomp_g : Summable fun η : gPrimeGammaStab D d K c.out ↦
          ∫ z in F_c, ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic (φ η) * (c.out * h i) ∈ K
            then a i else 0) * gPrimeOrbitalTerm D τ₀ hsplit w χ (φ η) z‖ := by
        refine hsumm_g.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun η ↦ ?_
        obtain ⟨d_η, _, hnrd, hη_d, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η
        have hηγ₀ : (φ η).1.val =
            e₀'.val • quatMap (algebraMap F (cmCompositum F d)) (d_η * d₀).1.val := by
          change η.1.1.val * γ₀.1.val = _
          rw [hη_d, hγ₀_eq, mul_smul_comm, ← map_mul]; rfl
        have hint_F : IntegrableOn (fun z : UpperHalfPlane ↦
            ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic (φ η) * (c.out * h i) ∈ K
              then a i else 0) * gPrimeOrbitalTerm D τ₀ hsplit w χ (φ η) z‖) F_c :=
          ((continuous_const.mul (continuous_gPrimeOrbitalTerm D τ₀ hsplit hw_ge hw_par χ hχ_cen
            _)).norm.continuousOn.integrableOn_compact hKc).mono_set hF_sub
        let d_bar := gPrimeToGammaBar τ₀ 𝒪 hNeat c η
        let G_I (u : UpperHalfPlane) : ℝ :=
          ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • u)) UpperHalfPlane.I‖ *
          (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • u)).im ^ ((w.k τ₀ : ℝ) / 2)
        have hGI_cont : Continuous G_I := by
          have hsm_cont : Continuous fun u : UpperHalfPlane ↦
              barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • u) :=
            (barSmulHomeo D τ₀ hsplit K_D q_c d_bar).continuous.comp (continuous_const_smul _)
          have hc1 : Continuous fun u : UpperHalfPlane ↦ carayolBergman1D (w.k τ₀)
              (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • u)) UpperHalfPlane.I :=
            Continuous.mul continuous_const (Continuous.pow (Continuous.div continuous_const
              ((UpperHalfPlane.continuous_coe.comp hsm_cont).sub continuous_const)
              (fun u ↦ sub_conj_ne_zero _ _)) _)
          exact hc1.norm.mul ((UpperHalfPlane.continuous_im.comp hsm_cont).rpow_const
            fun z ↦ Or.inl (UpperHalfPlane.im_ne_zero _))
        have htr_abs (A : IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w) :
            LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) A =
              ∑ α : ι₀, ⟪EuclideanSpace.basisFun ι₀ ℂ α, e (A (b α))⟫_ℂ := by
          have hconj : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) A =
              LinearMap.trace ℂ (EuclideanSpace ℂ ι₀)
                ((e.toLinearMap.comp A).comp e.symm.toLinearMap) := by
            conv_lhs => rw [show A = e.symm.toLinearMap.comp (e.toLinearMap.comp A) from by ext v; simp]
            rw [LinearMap.trace_comp_comm']
          rw [hconj, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι₀ ℂ)]; rfl
        have hpt (z : UpperHalfPlane) (hz : z ∈ Kc) :
            ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic (φ η) * (c.out * h i) ∈ K
              then a i else 0) * gPrimeOrbitalTerm D τ₀ hsplit w χ (φ η) z‖ ≤ C_tot * G_I z := by
          have ha_bd : ‖if c.out⁻¹ * carayolSimilRatPosToAdelic (φ η) * (c.out * h i) ∈ K
              then a i else 0‖ ≤ ‖a i‖ := by split_ifs <;> simp
          have hrep_eq : gPrimePoincareSlashRep D τ₀ hsplit w χ (φ η) z z =
              (χ (New.principalIdele e₀') : ℂ)⁻¹ • poincareSlashRep D τ₀ hsplit w (d_η * d₀) z z :=
            gPrimePoincareSlashRep_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen (d_η * d₀) e₀' hηγ₀ z z
          let c₁ : QuatCurveComponents D τ₀ K_D := Quotient.mk (quatDoubleCosetSetoid D τ₀ K_D) 1
          have hnorm0 := norm_indefWeightUnitaryEquiv_poincareSlashRep D τ₀ hindef hsplit hw_ge hw_par
            le_rfl c₁ (d_η * d₀) 1 z z
          have hnrd_eq : D.nrd (d_η * d₀).1.val = D.nrd d₀.1.val := by
            change D.nrd (d_η.1.val * d₀.1.val) = _; rw [map_mul, hnrd, one_mul]
          have hact_eq : D.toGL2Real τ₀ hsplit (1 : D.plusGroup τ₀).1 •
                (D.toGL2Real τ₀ hsplit (d_η * d₀).1 • z) =
              barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z) := by
            dsimp only [d_bar]; rw [hη_bar, barSmul_mk]
            change D.toGL2Real τ₀ hsplit (1 : D.Carrierˣ) • (D.toGL2Real τ₀ hsplit (d_η.1 * d₀.1) • z) = _
            rw [map_one, one_smul, map_mul, mul_smul]
          have horb_bd : ‖gPrimeOrbitalTerm D τ₀ hsplit w χ (φ η) z‖ ≤
              c₀ * (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ * C_Kc * G_I z := by
            rw [gPrimeOrbitalTerm, hrep_eq, map_smul, smul_eq_mul, htr_abs, norm_mul, norm_mul,
              Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
            have hsum_norm : ‖∑ α : ι₀, ⟪EuclideanSpace.basisFun ι₀ ℂ α,
                  e (poincareSlashRep D τ₀ hsplit w (d_η * d₀) z z (b α))⟫_ℂ‖ * z.im ^ (w.k τ₀) ≤
                ∑ α : ι₀, Real.sqrt P_δ₀ * z.im ^ ((w.k τ₀ : ℝ) / 2) *
                  (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                  ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)) z‖ := by
              refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
              rw [Finset.sum_mul]; refine Finset.sum_le_sum fun α _ ↦ ?_
              have hcs := norm_inner_le_norm (𝕜 := ℂ) (EuclideanSpace.basisFun ι₀ ℂ α)
                (e (poincareSlashRep D τ₀ hsplit w (d_η * d₀) z z (b α)))
              have hb1 : ‖EuclideanSpace.basisFun ι₀ ℂ α‖ = 1 := by simp
              have heb1 : ‖e (b α)‖ = 1 := by simp [b]
              have hn := hnorm0 (b α)
              dsimp only at hn
              rw [Subgroup.coe_one, one_mul, hnrd_eq, hact_eq, heb1, mul_one] at hn
              rw [hb1, one_mul, hn] at hcs
              have him : z.im ^ (-((w.k τ₀ : ℝ) / 2)) * z.im ^ (w.k τ₀) = z.im ^ ((w.k τ₀ : ℝ) / 2) := by
                rw [← Real.rpow_natCast z.im (w.k τ₀), ← Real.rpow_add z.im_pos]; congr 1; ring
              calc ‖⟪EuclideanSpace.basisFun ι₀ ℂ α,
                    e (poincareSlashRep D τ₀ hsplit w (d_η * d₀) z z (b α))⟫_ℂ‖ * z.im ^ (w.k τ₀)
                  ≤ (Real.sqrt P_δ₀ * z.im ^ (-((w.k τ₀ : ℝ) / 2)) *
                      (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                      ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)) z‖) *
                      z.im ^ (w.k τ₀) := mul_le_mul_of_nonneg_right hcs (by positivity)
                _ = Real.sqrt P_δ₀ * z.im ^ ((w.k τ₀ : ℝ) / 2) *
                      (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                      ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)) z‖ := by
                    rw [← him]; ring
            have hck := hCK_bd (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)) z hz
            rw [show ‖(χ (New.principalIdele e₀') : ℂ)⁻¹‖ = c₀ from rfl, mul_assoc]
            calc c₀ * (‖∑ α : ι₀, ⟪EuclideanSpace.basisFun ι₀ ℂ α,
                    e (poincareSlashRep D τ₀ hsplit w (d_η * d₀) z z (b α))⟫_ℂ‖ * z.im ^ (w.k τ₀))
                ≤ c₀ * ∑ α : ι₀, Real.sqrt P_δ₀ * z.im ^ ((w.k τ₀ : ℝ) / 2) *
                    (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                    ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)) z‖ :=
                    mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)
              _ = c₀ * (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ *
                    (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                    (‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)) z‖ *
                      z.im ^ ((w.k τ₀ : ℝ) / 2)) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
              _ ≤ c₀ * (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ *
                    (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                    (C_Kc * ‖carayolBergman1D (w.k τ₀)
                      (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • z)) UpperHalfPlane.I‖) := by
                    gcongr
              _ = c₀ * (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ * C_Kc * G_I z := by
                    dsimp only [G_I]; ring
          calc ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic (φ η) * (c.out * h i) ∈ K
                  then a i else 0) * gPrimeOrbitalTerm D τ₀ hsplit w χ (φ η) z‖
              = ‖if c.out⁻¹ * carayolSimilRatPosToAdelic (φ η) * (c.out * h i) ∈ K
                  then a i else 0‖ * ‖gPrimeOrbitalTerm D τ₀ hsplit w χ (φ η) z‖ := norm_mul _ _
            _ ≤ ‖a i‖ * (c₀ * (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ * C_Kc * G_I z) :=
                mul_le_mul ha_bd horb_bd (norm_nonneg _) (norm_nonneg _)
            _ = C_tot * G_I z := by dsimp only [C_tot]; ring
        have hmono := setIntegral_mono_on hint_F
          (((hGI_cont.continuousOn.integrableOn_compact hKc).mono_set hF_sub).const_mul C_tot)
          hF_meas fun z hz ↦ hpt z (hF_sub hz)
        refine hmono.trans ?_
        rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hm := setIntegral_mono_set (hGI_cont.continuousOn.integrableOn_compact (μ := volume) hKc)
          (ae_of_all _ fun _ ↦ by positivity) (Filter.Eventually.of_forall fun _ hx ↦ hF_sub hx)
        refine hm.trans_eq ?_
        let eδ : UpperHalfPlane ≃ᵐ UpperHalfPlane :=
          ⟨⟨(M₀ • ·), (M₀⁻¹ • ·), inv_smul_smul M₀, smul_inv_smul M₀⟩,
            (continuous_const_smul M₀).measurable, (continuous_const_smul M₀⁻¹).measurable⟩
        have hpre : eδ ⁻¹' K₁ = Kc := eδ.preimage_image Kc
        have hmp := (MeasureTheory.measurePreserving_smul M₀ volume).setIntegral_preimage_emb
          eδ.measurableEmbedding (fun u ↦ ‖carayolBergman1D (w.k τ₀)
            (barSmul D τ₀ hsplit K_D q_c d_bar u) UpperHalfPlane.I‖ *
            (barSmul D τ₀ hsplit K_D q_c d_bar u).im ^ ((w.k τ₀ : ℝ) / 2)) K₁
        rw [show (fun x ↦ M₀ • x) ⁻¹' K₁ = Kc from hpre] at hmp
        simpa [G_I] using hmp
      have hzero_out : ∀ γ : carayolSimilRatPos D d, γ ∉ Set.range φ →
          ∫ z in F_c, ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then a i else 0) *
            gPrimeOrbitalTerm D τ₀ hsplit w χ γ z‖ = 0 := fun γ hng ↦ by
        have hnot : c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∉ K := fun hmem ↦ by
          apply hng
          have hst : c.out⁻¹ * carayolSimilRatPosToAdelic (γ * γ₀⁻¹) * c.out ∈ K := by
            have heq : c.out⁻¹ * carayolSimilRatPosToAdelic (γ * γ₀⁻¹) * c.out =
                (c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i)) *
                  (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * (c.out * h i))⁻¹ := by
              rw [map_mul, map_inv]; group
            rw [heq]; exact K.mul_mem hmem (K.inv_mem hγ₀)
          exact ⟨⟨γ * γ₀⁻¹, hst⟩, by simp [φ]⟩
        simp [hnot]
      exact (Function.Injective.summable_iff hφ_inj hzero_out).mp hcomp_g
    · push Not at hex
      exact summable_zero.congr fun γ ↦ by simp [hex γ]
  refine (summable_sum (s := I) fun i _ ↦ hsum_i i).of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun γ ↦ ?_
  have hint_γ : IntegrableOn (fun z ↦ ‖gPrimeHeckeWeight D K I a h
      (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) *
      gPrimeOrbitalTerm D τ₀ hsplit w χ γ z‖) F_c :=
    ((continuous_const.mul (continuous_gPrimeOrbitalTerm D τ₀ hsplit hw_ge hw_par χ hχ_cen γ)).norm.continuousOn.integrableOn_compact
      hKc).mono_set hF_sub
  have hint_rhs (i : ι) : IntegrableOn (fun z ↦
      ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then a i else 0) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ γ z‖) F_c :=
    ((continuous_const.mul (continuous_gPrimeOrbitalTerm D τ₀ hsplit hw_ge hw_par χ hχ_cen γ)).norm.continuousOn.integrableOn_compact
      hKc).mono_set hF_sub
  have hsum_int (s : Finset ι) : IntegrableOn (fun z ↦ ∑ i ∈ s,
        ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then a i else 0) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ γ z‖) F_c ∧
      ∫ z in F_c, ∑ i ∈ s, ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then a i else 0) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ γ z‖ =
      ∑ i ∈ s, ∫ z in F_c, ‖(if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then a i else 0) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ γ z‖ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrableOn_zero, by rw [integral_zero]⟩
    | @insert a' s ha' ih =>
      simp only [Finset.sum_insert ha']
      exact ⟨(hint_rhs a').add ih.1, (integral_add (hint_rhs a') ih.1).trans (by rw [ih.2])⟩
  rw [← (hsum_int I).2]
  refine setIntegral_mono_on hint_γ (hsum_int I).1 hF_meas fun z _ ↦ ?_
  simp only [gPrimeHeckeWeight, Finset.sum_mul, mul_assoc]
  exact norm_sum_le I _

theorem gPrime_petersson_trace_eq_tsum_ratPos (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hT : ∀ f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K,
      gPrimeHeckeSum D τ₀ d w I a h f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K) :
    LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d w χ K)
        ((gPrimeHeckeSum D τ₀ d w I a h).restrict hT) =
      ∑ᶠ c : G'CurveComponents D d K,
        ∑' γ : carayolSimilRatPos D d,
          ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
            gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) *
              gPrimeOrbitalTerm D τ₀ hsplit w χ γ z := by
  have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
  let _ := Fintype.ofFinite (G'CurveComponents D d K)
  rw [gPrime_petersson_trace_eq_kernel_integral D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen
    hKo hNeat I a h hT]
  simp only [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let F_c := gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
  have hF_meas := measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
  have hF_sub := gPrimeFundDomain_subset_compact τ₀ hF hindef hsplit 𝒪 hNeat c
  have hKc := isCompact_gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hKo hNeat c
  have hterm_int (γ : carayolSimilRatPos D d) : IntegrableOn (fun z ↦
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ γ z) F_c :=
    ((continuous_const.mul (continuous_gPrimeOrbitalTerm D τ₀ hsplit hw_ge hw_par χ hχ_cen γ)).continuousOn.integrableOn_compact
      hKc).mono_set hF_sub
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl (gPrimeQuatFactor c)
  have hcnt : Countable (carayolSimilRatPos D d) := by
    let E := cmCompositum F d
    have : Countable F := Function.Injective.countable (Module.finBasis ℚ F).repr.injective
    have : Countable E := Function.Injective.countable (Module.finBasis ℚ E).repr.injective
    have hcntA : Countable (carayolAlg D E) :=
      Function.Injective.countable (f := fun x : carayolAlg D E ↦ (x.re, x.imI, x.imJ, x.imK))
        fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; simp [h]
    have hcntU : Countable (carayolAlg D E)ˣ :=
      Function.Injective.countable (f := fun u : (carayolAlg D E)ˣ ↦ (u.1, u⁻¹.1))
        fun u₁ u₂ h ↦ Units.ext (congrArg Prod.fst h)
    exact Subtype.countable
  rw [setIntegral_congr_fun hF_meas (fun z _ ↦
    gPrimePoincareKernel_diag_trace_eq D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat I a h c z)]
  exact (integral_tsum_of_summable_integral_norm hterm_int
    (gPrime_orbital_summable_norm D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hKo hNeat I a h c)).symm

end GPrimeSummable

end Lib.HilbertGalois.Carayol
