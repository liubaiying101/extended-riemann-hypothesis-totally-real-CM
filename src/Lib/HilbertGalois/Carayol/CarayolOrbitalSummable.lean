module

public import Lib.HilbertGalois.Carayol.CarayolOrbitalTerm
import Lib.HilbertGalois.Carayol.CarayolQuatDoubleCoset
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Global `L¹(F_c × PlusBar)` Summability and PlusBar Trace Expansion

Proves:
1. `orbitalUnfold_summable_norm`: global `L¹(F_c × PlusBar)` summability for any finite Hecke
   linear combination `indefHeckeSum D τ₀ w I a h` via compact Bergman ratio comparison
   `‖v - z̄‖ ≥ c₀ ‖v + I‖` and `summable_compact_bergman_barSmul`.
2. `petersson_trace_eq_tsum_plusBar`: swaps `∫_{F_c}` and `∑'_{q : PlusBar}` inside
   `petersson_trace_eq_kernel_integral`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section OrbitalSummable

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma norm_sub_conj_ge_mul_norm_add_I {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {v z : UpperHalfPlane} (hz1 : r ≤ z.im) (hz2 : ‖(z : ℂ)‖ ≤ R) :
    min (1 / 3 : ℝ) (r / (2 * R + 3)) * ‖(v : ℂ) + Complex.I‖ ≤
      ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := by
  let c₀ : ℝ := min (1 / 3 : ℝ) (r / (2 * R + 3))
  have hvI : ‖(v : ℂ) + Complex.I‖ ≤ ‖(v : ℂ)‖ + 1 := (norm_add_le _ _).trans (by simp)
  by_cases hbig : 2 * (R + 1) ≤ ‖(v : ℂ)‖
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
    have h2 : ‖(v : ℂ) + Complex.I‖ ≤ 2 * R + 3 := by linarith
    have him : r ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := by
      have him_abs : |(v : ℂ).im + (z : ℂ).im| ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm ((v : ℂ) - starRingEnd ℂ (z : ℂ))
      rw [abs_of_pos (add_pos (by simpa using v.im_pos) (by simpa using z.im_pos))] at him_abs
      simp only [UpperHalfPlane.coe_im] at him_abs; linarith [v.im_pos]
    calc c₀ * ‖(v : ℂ) + Complex.I‖ ≤ (r / (2 * R + 3)) * (2 * R + 3) :=
          mul_le_mul (min_le_right _ _) h2 (norm_nonneg _) (by positivity)
      _ = r := by field_simp [show (2 * R + 3 : ℝ) ≠ 0 by positivity]
      _ ≤ ‖(v : ℂ) - starRingEnd ℂ (z : ℂ)‖ := him

open Classical in
lemma orbitalUnfold_summable_norm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (c : QuatCurveComponents D τ₀ K) :
    Summable fun q : PlusBar D τ₀ K ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
        ‖heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
          orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z‖ := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK c.out
  let F_c := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  have hF_meas := measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  let Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose
  have hKc : IsCompact Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.1
  have hF_sub : F_c ⊆ Kc := quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let ι₀ := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  let b (α : ι₀) : IndefWeightSpace F τ₀ w := e.symm (EuclideanSpace.basisFun ι₀ ℂ α)
  obtain ⟨C_Kc, hCK_pos, hCK_bd⟩ : ∃ C_Kc > 0, ∀ (v z : UpperHalfPlane), z ∈ Kc →
      ‖carayolBergman1D (w.k τ₀) v z‖ * z.im ^ ((w.k τ₀ : ℝ) / 2) ≤
        C_Kc * ‖carayolBergman1D (w.k τ₀) v UpperHalfPlane.I‖ := by
    by_cases hne : Kc.Nonempty
    · obtain ⟨z_m, hzm, hmin⟩ := hKc.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
      obtain ⟨z_M, hzM, hmax⟩ := hKc.exists_isMaxOn hne (UpperHalfPlane.continuous_coe.norm.continuousOn)
      let c₀ : ℝ := min (1 / 3 : ℝ) (z_m.im / (2 * ‖(z_M : ℂ)‖ + 3))
      have hc₀ : 0 < c₀ := lt_min (by norm_num) (div_pos z_m.im_pos (by positivity))
      refine ⟨c₀ ^ (-(w.k τ₀ : ℤ)) * max ‖(z_M : ℂ)‖ 1 ^ ((w.k τ₀ : ℝ) / 2), by positivity, fun v z hz ↦ ?_⟩
      have hden := norm_sub_conj_ge_mul_norm_add_I z_m.im_pos (norm_nonneg _) (v := v) (hmin hz) (hmax hz)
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
  have hsum_i (i : ι) : Summable fun q : PlusBar D τ₀ K ↦
      ∫ z in F_c, ‖(if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then a i else 0) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z‖ := by
    by_cases hex : ∃ δ₀ : D.plusGroup τ₀, c.out⁻¹ * D.diagEmb δ₀.1 * (c.out * h i) ∈ K
    · obtain ⟨δ₀, hδ₀⟩ := hex
      obtain ⟨φ_inj, φ_rng⟩ := plusBar_coset_equiv_gammaBar D τ₀ K hδ₀
      let φ : GammaBar D τ₀ K c.out → PlusBar D τ₀ K := fun η ↦
        Quotient.liftOn' η (fun γ ↦ ((γ.1 * δ₀ : D.plusGroup τ₀) : PlusBar D τ₀ K)) fun a b hab ↦ by
          rcases (QuotientGroup.leftRel_apply).mp hab with ⟨u, hu, hcu⟩
          have hb : b.1.1 = a.1.1 * centralUnit D u :=
            inv_mul_eq_iff_eq_mul.mp (show a.1.1⁻¹ * b.1.1 = centralUnit D u from hcu)
          apply QuotientGroup.eq.mpr; refine ⟨u, hu, ?_⟩
          change (a.1.1 * δ₀.1)⁻¹ * (b.1.1 * δ₀.1) = centralUnit D u
          have hcomm_u : centralUnit D u * δ₀.1 = δ₀.1 * centralUnit D u := by
            apply Units.ext
            change algebraMap F D.Carrier u.val * δ₀.1.val = δ₀.1.val * algebraMap F D.Carrier u.val
            exact Algebra.commutes u.val δ₀.1.val
          rw [hb, mul_inv_rev]
          simp only [mul_assoc, inv_mul_cancel_left]
          rw [hcomm_u, inv_mul_cancel_left]
      let P_δ₀ : ℝ := (realEmb τ₀ (D.nrd δ₀.1.val)) ^ (2 - c_w) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd δ₀.1.val)) ^ (2 - c_w)
      let C_tot : ℝ := ‖a i‖ * (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ * C_Kc
      let K₁ : Set UpperHalfPlane := (fun z : UpperHalfPlane ↦ D.toGL2Real τ₀ hsplit δ₀.1 • z) '' Kc
      have hK₁_cpt : IsCompact K₁ := hKc.image (continuous_const_smul _)
      have hsumm_g := (summable_compact_bergman_barSmul D τ₀ hF hindef hsplit
        𝒪 hKo hK c.out hk₀ UpperHalfPlane.I hK₁_cpt).mul_left C_tot
      have hcomp_g : Summable fun η : GammaBar D τ₀ K c.out ↦
          ∫ z in F_c, ‖(if c.out⁻¹ * D.diagEmb (φ η).out.1 * (c.out * h i) ∈ K then a i else 0) *
            orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ (φ η) z‖ := by
        refine hsumm_g.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun η ↦ ?_
        induction η using QuotientGroup.induction_on with | _ γ =>
        have hφ_eq : φ (γ : GammaBar D τ₀ K c.out) = ((γ.1 * δ₀ : D.plusGroup τ₀) : PlusBar D τ₀ K) := rfl
        have hint_F : IntegrableOn (fun z : UpperHalfPlane ↦
            ‖(if c.out⁻¹ * D.diagEmb (φ (γ : GammaBar D τ₀ K c.out)).out.1 * (c.out * h i) ∈ K then a i else 0) *
              orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ (φ (γ : GammaBar D τ₀ K c.out)) z‖) F_c :=
          ((continuous_const.mul (continuous_orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ _)).norm.continuousOn.integrableOn_compact
            hKc).mono_set hF_sub
        let G_I (u : UpperHalfPlane) : ℝ :=
          ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K c.out (γ : GammaBar D τ₀ K c.out)
            (D.toGL2Real τ₀ hsplit δ₀.1 • u)) UpperHalfPlane.I‖ *
          (barSmul D τ₀ hsplit K c.out (γ : GammaBar D τ₀ K c.out)
            (D.toGL2Real τ₀ hsplit δ₀.1 • u)).im ^ ((w.k τ₀ : ℝ) / 2)
        have hGI_cont : Continuous G_I := by
          have hsm_cont : Continuous fun u : UpperHalfPlane ↦
              barSmul D τ₀ hsplit K c.out (γ : GammaBar D τ₀ K c.out) (D.toGL2Real τ₀ hsplit δ₀.1 • u) :=
            (barSmulHomeo D τ₀ hsplit K c.out (γ : GammaBar D τ₀ K c.out)).continuous.comp
              (continuous_const_smul _)
          have hc1 : Continuous fun u : UpperHalfPlane ↦ carayolBergman1D (w.k τ₀)
              (barSmul D τ₀ hsplit K c.out (γ : GammaBar D τ₀ K c.out) (D.toGL2Real τ₀ hsplit δ₀.1 • u))
              UpperHalfPlane.I :=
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
          rw [hconj, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι₀ ℂ)]
          refine Finset.sum_congr rfl fun α _ ↦ ?_; rfl
        have hpt (z : UpperHalfPlane) (hz : z ∈ Kc) :
            ‖(if c.out⁻¹ * D.diagEmb (φ (γ : GammaBar D τ₀ K c.out)).out.1 * (c.out * h i) ∈ K then a i else 0) *
              orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ (φ (γ : GammaBar D τ₀ K c.out)) z‖ ≤
            C_tot * G_I z := by
          have ha_bd : ‖if c.out⁻¹ * D.diagEmb (φ (γ : GammaBar D τ₀ K c.out)).out.1 * (c.out * h i) ∈ K
              then a i else 0‖ ≤ ‖a i‖ := by split_ifs <;> simp
          have horb_bd : ‖orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ (φ (γ : GammaBar D τ₀ K c.out)) z‖ ≤
              (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ * C_Kc * G_I z := by
            rw [orbitalWeightTerm, hφ_eq, poincareTermBar_mk, htr_abs, norm_mul, Complex.norm_pow,
              Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
            have hsum_norm : ‖∑ α : ι₀, ⟪EuclideanSpace.basisFun ι₀ ℂ α,
                  e (poincareSlashRep D τ₀ hsplit w (γ.1 * δ₀) z z (b α))⟫_ℂ‖ * z.im ^ (w.k τ₀) ≤
                ∑ α : ι₀, Real.sqrt P_δ₀ * z.im ^ ((w.k τ₀ : ℝ) / 2) *
                  (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                  ‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)) z‖ := by
              refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
              rw [Finset.sum_mul]; refine Finset.sum_le_sum fun α _ ↦ ?_
              have hcs := norm_inner_le_norm (𝕜 := ℂ) (EuclideanSpace.basisFun ι₀ ℂ α)
                (e (poincareSlashRep D τ₀ hsplit w (γ.1 * δ₀) z z (b α)))
              have hb1 : ‖EuclideanSpace.basisFun ι₀ ℂ α‖ = 1 := by simp
              have heb1 : ‖e (b α)‖ = 1 := by simp [b]
              rw [hb1, one_mul, norm_indefWeightUnitaryEquiv_poincareSlashRep D τ₀ hindef hsplit
                hw_ge hw_par hK c δ₀ γ z z (b α), heb1, mul_one] at hcs
              have him : z.im ^ (-((w.k τ₀ : ℝ) / 2)) * z.im ^ (w.k τ₀) = z.im ^ ((w.k τ₀ : ℝ) / 2) := by
                rw [← Real.rpow_natCast z.im (w.k τ₀), ← Real.rpow_add z.im_pos]; congr 1; ring
              calc ‖⟪EuclideanSpace.basisFun ι₀ ℂ α, e (poincareSlashRep D τ₀ hsplit w (γ.1 * δ₀) z z (b α))⟫_ℂ‖ * z.im ^ (w.k τ₀)
                  ≤ (Real.sqrt P_δ₀ * z.im ^ (-((w.k τ₀ : ℝ) / 2)) *
                      (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                      ‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)) z‖) *
                    z.im ^ (w.k τ₀) := mul_le_mul_of_nonneg_right hcs (pow_nonneg z.im_pos.le (w.k τ₀))
                _ = Real.sqrt P_δ₀ * (z.im ^ (-((w.k τ₀ : ℝ) / 2)) * z.im ^ (w.k τ₀)) *
                      (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                      ‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)) z‖ := by ring
                _ = _ := by rw [him]
            refine hsum_norm.trans ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G_I, barSmul_mk]
            have hck := hCK_bd (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)) z hz
            calc (Fintype.card ι₀ : ℝ) * (Real.sqrt P_δ₀ * z.im ^ ((w.k τ₀ : ℝ) / 2) *
                  (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)).im ^ ((w.k τ₀ : ℝ) / 2) *
                  ‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)) z‖)
                = (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ *
                    (‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)) z‖ *
                      z.im ^ ((w.k τ₀ : ℝ) / 2)) *
                    (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)).im ^ ((w.k τ₀ : ℝ) / 2) := by ring
              _ ≤ (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ *
                    (C_Kc * ‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)) UpperHalfPlane.I‖) *
                    (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)).im ^ ((w.k τ₀ : ℝ) / 2) := by gcongr
              _ = (Fintype.card ι₀ : ℝ) * Real.sqrt P_δ₀ * C_Kc *
                    (‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)) UpperHalfPlane.I‖ *
                      (D.toGL2Real τ₀ hsplit γ.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • z)).im ^ ((w.k τ₀ : ℝ) / 2)) := by ring
          rw [norm_mul]
          exact (mul_le_mul ha_bd horb_bd (norm_nonneg _) (norm_nonneg _)).trans
            (by simp only [C_tot, mul_assoc]; rfl)
        have hmono := setIntegral_mono_on hint_F
          (((hGI_cont.continuousOn.integrableOn_compact hKc).mono_set hF_sub).const_mul C_tot)
          hF_meas fun z hz ↦ hpt z (hF_sub hz)
        refine hmono.trans ?_
        rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hm := setIntegral_mono_set (hGI_cont.continuousOn.integrableOn_compact (μ := volume) hKc)
          (ae_of_all _ fun _ ↦ by positivity) (Filter.Eventually.of_forall fun _ hx ↦ hF_sub hx)
        refine hm.trans_eq ?_
        let eδ : UpperHalfPlane ≃ᵐ UpperHalfPlane :=
          ⟨⟨(D.toGL2Real τ₀ hsplit δ₀.1 • ·), ((D.toGL2Real τ₀ hsplit δ₀.1)⁻¹ • ·),
            inv_smul_smul _, smul_inv_smul _⟩,
            (continuous_const_smul (D.toGL2Real τ₀ hsplit δ₀.1)).measurable,
            (continuous_const_smul (D.toGL2Real τ₀ hsplit δ₀.1)⁻¹).measurable⟩
        have hpre : eδ ⁻¹' K₁ = Kc := eδ.preimage_image Kc
        have hmp := (MeasureTheory.measurePreserving_smul (D.toGL2Real τ₀ hsplit δ₀.1) volume).setIntegral_preimage_emb
          eδ.measurableEmbedding (fun u ↦ ‖carayolBergman1D (w.k τ₀)
            (barSmul D τ₀ hsplit K c.out (γ : GammaBar D τ₀ K c.out) u) UpperHalfPlane.I‖ *
            (barSmul D τ₀ hsplit K c.out (γ : GammaBar D τ₀ K c.out) u).im ^ ((w.k τ₀ : ℝ) / 2)) K₁
        rw [show (fun x ↦ D.toGL2Real τ₀ hsplit δ₀.1 • x) ⁻¹' K₁ = Kc from hpre] at hmp
        simpa [G_I] using hmp
      have hzero_out : ∀ q : PlusBar D τ₀ K, q ∉ Set.range φ →
          ∫ z in F_c, ‖(if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then a i else 0) *
            orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z‖ = 0 := fun q hnq ↦ by
        rw [← (φ_rng q)] at hnq; simp [hnq]
      exact (Function.Injective.summable_iff φ_inj hzero_out).mp hcomp_g
    · push Not at hex
      exact summable_zero.congr fun q ↦ by simp [hex q.out]
  refine (summable_sum (s := I) fun i _ ↦ hsum_i i).of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun q ↦ ?_
  have hint_q : IntegrableOn (fun z ↦ ‖heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
      orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z‖) F_c :=
    ((continuous_const.mul (continuous_orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q)).norm.continuousOn.integrableOn_compact
      hKc).mono_set hF_sub
  have hint_rhs (i : ι) : IntegrableOn (fun z ↦ ‖(if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then a i else 0) *
      orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z‖) F_c :=
    ((continuous_const.mul (continuous_orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q)).norm.continuousOn.integrableOn_compact
      hKc).mono_set hF_sub
  have hsum_int (s : Finset ι) : IntegrableOn (fun z ↦ ∑ i ∈ s, ‖(if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K
        then a i else 0) * orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z‖) F_c ∧
      ∫ z in F_c, ∑ i ∈ s, ‖(if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then a i else 0) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z‖ =
      ∑ i ∈ s, ∫ z in F_c, ‖(if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then a i else 0) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a' s ha' ih =>
      simp only [Finset.sum_insert ha']
      exact ⟨(hint_rhs a').add ih.1, (integral_add (hint_rhs a') ih.1).trans (by rw [ih.2])⟩
  rw [← (hsum_int I).2]
  refine setIntegral_mono_on hint_q (hsum_int I).1 hF_meas fun z _ ↦ ?_
  simp only [heckeWeight, Finset.sum_mul, mul_assoc]
  exact norm_sum_le I _

theorem petersson_trace_eq_tsum_plusBar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (hT : ∀ f ∈ IndefQuatForms D τ₀ hsplit w K,
      indefHeckeSum D τ₀ w I a h f ∈ IndefQuatForms D τ₀ hsplit w K) :
    LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K)
        ((indefHeckeSum D τ₀ w I a h).restrict hT) =
      ∑ᶠ c : QuatCurveComponents D τ₀ K,
        ∑' q : PlusBar D τ₀ K,
          ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
            heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
              orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z := by
  have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
  let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
  rw [petersson_trace_eq_kernel_integral D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK I a h hT]
  simp only [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let F_c := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  have hF_meas := measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  have hF_sub := quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.1
  have hterm_int (q : PlusBar D τ₀ K) : IntegrableOn (fun z ↦
      heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z) F_c :=
    ((continuous_const.mul (continuous_orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q)).continuousOn.integrableOn_compact
      hKc).mono_set hF_sub
  have hcntF : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).repr.injective
  have hcntD : Countable D.Carrier :=
    Function.Injective.countable (f := fun x : D.Carrier ↦ (x.re, x.imI, x.imJ, x.imK))
      fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; simp [h]
  have hcntU : Countable D.Carrierˣ :=
    Function.Injective.countable (f := fun u : D.Carrierˣ ↦ (u.1, u⁻¹.1))
      fun u₁ u₂ h ↦ Units.ext (congrArg Prod.fst h)
  have hcntP : Countable (PlusBar D τ₀ K) := Quotient.countable
  rw [setIntegral_congr_fun hF_meas (fun z _ ↦
    poincareKernel_diag_trace_eq D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ I a h c z)]
  exact (integral_tsum_of_summable_integral_norm hterm_int
    (orbitalUnfold_summable_norm D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ I a h c)).symm

end OrbitalSummable

end Lib.HilbertGalois.Carayol
