module

public import Lib.HilbertGalois.Carayol.CarayolFormBound
public import Lib.HilbertGalois.Carayol.CarayolPoincareConv
import Lib.HilbertGalois.Carayol.CarayolPoincareSeries
import Lib.HilbertGalois.Carayol.CarayolQuatDoubleCoset
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Poincaré–Bergman Series Membership and Petersson Reproducing Property

Proves:
1. `poincareSeries_slash_equiv` and `poincareSeries_mem_indefQuatForms`:
   `poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ ∈ IndefQuatForms D τ₀ hsplit w K`.
2. `peterssonInner_poincareSeries`:
   `peterssonInner P_{z, c, v₀} f = ⟪e v₀, e (f.1 z c.out)⟫_ℂ`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section PoincareReprod

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

open Classical in
lemma poincareSeries_slash_equiv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (γ : D.Carrierˣ) (hγ : γ ∈ D.plusGroup τ₀) (g : D.QuatAdelic) (y : UpperHalfPlane) :
    indefSlash D τ₀ hsplit w γ
        (fun u ↦ poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ u (D.diagEmb γ * g)) y =
      D.indefWeightRep τ₀ w γ (poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ y g) := by
  let γp : D.plusGroup τ₀ := ⟨γ, hγ⟩
  let γ_bar : PlusBar D τ₀ K := (γp : PlusBar D τ₀ K)
  let s_γ : ℂ := (realEmb τ₀ (D.nrd γ.val) : ℂ) ^ (1 - w.detPow τ₀) *
    (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) y) ^ (-(w.k τ₀ : ℤ))
  have hsum1 := poincareSeries_summable D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z
    (D.toGL2Real τ₀ hsplit γ • y) v₀ (D.diagEmb γ * g)
  have hsum2 := poincareSeries_summable D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z y v₀ g
  have hmk_mul (a b : D.plusGroup τ₀) :
      ((a * b : D.plusGroup τ₀) : PlusBar D τ₀ K) = (a : PlusBar D τ₀ K) * (b : PlusBar D τ₀ K) := rfl
  have hmem (q : PlusBar D τ₀ K) :
      (c.out⁻¹ * D.diagEmb q.out.1 * (D.diagEmb γ * g) ∈ K) ↔
        (c.out⁻¹ * D.diagEmb (q * γ_bar).out.1 * g ∈ K) := by
    have hq_out : (q.out : PlusBar D τ₀ K) = q := QuotientGroup.out_eq' q
    have hqg_out : ((q * γ_bar).out : PlusBar D τ₀ K) = q * γ_bar := QuotientGroup.out_eq' (q * γ_bar)
    have hrel : QuotientGroup.leftRel (plusCentralStab D τ₀ K) (q.out * γp) (q * γ_bar).out := by
      refine QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp ?_)
      rw [hqg_out, hmk_mul, hq_out]
    rw [← mem_plusBar_coset_congr D τ₀ K hrel c.out g]
    simp [γp, Subgroup.coe_mul, map_mul, mul_assoc]
  have hterm (q : PlusBar D τ₀ K) :
      s_γ • poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z (D.toGL2Real τ₀ hsplit γ • y) v₀ =
        D.indefWeightRep τ₀ w γ
          (poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ (q * γ_bar) z y v₀) := by
    have hq_out : (q.out : PlusBar D τ₀ K) = q := QuotientGroup.out_eq' q
    have hqg_out : ((q.out * γp : D.plusGroup τ₀) : PlusBar D τ₀ K) = q * γ_bar := by
      rw [hmk_mul, hq_out]
    conv_lhs => rw [← hq_out, poincareTermBar_mk]
    conv_rhs => rw [← hqg_out, poincareTermBar_mk]
    have hL := poincareSlashRep_slash_left D τ₀ hsplit w γp (q.out * γp) z y v₀
    simpa [indefSlash, s_γ, mul_inv_cancel_right] using hL
  change s_γ • poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀
      (D.toGL2Real τ₀ hsplit γ • y) (D.diagEmb γ * g) = _
  rw [poincareSeries, ← (hsum1.hasSum.const_smul s_γ).tsum_eq]
  have htsum_eq : (∑' q : PlusBar D τ₀ K, s_γ •
        if c.out⁻¹ * D.diagEmb q.out.1 * (D.diagEmb γ * g) ∈ K then
          poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z (D.toGL2Real τ₀ hsplit γ • y) v₀
        else 0) =
      ∑' q : PlusBar D τ₀ K, D.indefWeightRep τ₀ w γ
        (if c.out⁻¹ * D.diagEmb (q * γ_bar).out.1 * g ∈ K then
          poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ (q * γ_bar) z y v₀
        else 0) := by
    refine tsum_congr fun q ↦ ?_
    rw [hmem q]; split_ifs
    · exact hterm q
    · simp
  rw [htsum_eq]
  let R : IndefWeightSpace F τ₀ w →L[ℂ] IndefWeightSpace F τ₀ w :=
    (D.indefWeightRep τ₀ w γ).toContinuousLinearMap
  have hsum2' : Summable fun q : PlusBar D τ₀ K ↦
      if c.out⁻¹ * D.diagEmb (q * γ_bar).out.1 * g ∈ K then
        poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ (q * γ_bar) z y v₀
      else 0 := (Equiv.mulRight γ_bar).summable_iff.mpr hsum2
  change (∑' q : PlusBar D τ₀ K, R _) = R _
  rw [← R.map_tsum hsum2']
  congr 1
  rw [poincareSeries]
  exact (Equiv.mulRight γ_bar).tsum_eq
    (fun q ↦ if c.out⁻¹ * D.diagEmb q.out.1 * g ∈ K then
      poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z y v₀ else 0)

/-- `P_{z, c, v₀}` lies in `IndefQuatForms D τ₀ hsplit w K`. -/
theorem poincareSeries_mem_indefQuatForms (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w) :
    poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ ∈ IndefQuatForms D τ₀ hsplit w K :=
  ⟨fun γ hγ g y ↦ poincareSeries_slash_equiv D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z v₀ γ hγ g y,
   fun _ hu y g ↦ poincareSeries_right_inv D τ₀ hsplit hw_ge hw_par K hZ c z v₀ hu y g,
   fun g j ↦ poincareSeries_holomorphic D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z v₀ g j⟩

private lemma toGL2Real_det_eq_realEmb_nrd'' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (γ : D.Carrierˣ) :
    ((D.toGL2Real τ₀ hsplit γ).det : ℝ) = realEmb τ₀ (D.nrd γ.val) := by
  let φ := Classical.choice hsplit; let x := quatMap (realEmb τ₀) γ.val
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := sub_eq_zero.mp (by
    have hsub := congrArg₂ (· - ·) hM hCH; rw [sub_zero] at hsub; rw [← hsub, sub_smul, sub_smul]; abel)
  have hdet_eq : (φ x).det = quatNrd x := by
    by_cases h : (φ x).trace - quatTrd x = 0
    · rw [h, zero_smul] at hlin
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
      simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00; linarith
    · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
      have hMr : φ x = r • 1 := by
        simpa [smul_smul, h, r, div_eq_inv_mul] using congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      rw [hMr, show x = r • (1 : D.atInfPlace τ₀) from φ.injective (by simpa [map_smul, map_one] using hMr)]
      simp [quatNrd, pow_two]
  change (φ x).det = _; rw [hdet_eq]; simp [x, quatNrd, quatMap, QuatAlg.nrd]

/-- **Petersson Reproducing Property of the Poincaré–Bergman Series**:
`peterssonInner P_{z, c, v₀} f = ⟪e v₀, e (f.1 z c.out)⟫_ℂ`. -/
theorem peterssonInner_poincareSeries (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (f : IndefQuatForms D τ₀ hsplit w K) :
    peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK
      ⟨poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀,
       poincareSeries_mem_indefQuatForms D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z v₀⟩
      f = ⟪indefWeightUnitaryEquiv D τ₀ hindef w v₀,
            indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out)⟫_ℂ := by
  have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
  let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK c.out
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let P := poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀
  let F_c := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  have hF_c_meas := measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  have hcomp_zero (c' : QuatCurveComponents D τ₀ K) (hc' : c' ≠ c) (y : UpperHalfPlane) :
      P y c'.out = 0 := by
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    split_ifs with hmem
    · exfalso; apply hc'
      have hrel : quatDoubleCosetSetoid D τ₀ K c'.out c.out := by
        refine ⟨q.out, ⟨(c.out⁻¹ * D.diagEmb q.out.1 * c'.out)⁻¹, K.inv_mem hmem⟩, ?_⟩
        simp [mul_assoc]
      exact (Quotient.out_eq c').symm.trans ((Quotient.sound hrel).trans (Quotient.out_eq c))
    · rfl
  have hp_single : peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK
        ⟨P, poincareSeries_mem_indefQuatForms D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z v₀⟩ f =
      ∫ y in F_c, ⟪e (P y c.out), e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀) := by
    simp only [peterssonInner, finsum_eq_sum_of_fintype]
    refine Finset.sum_eq_single c (fun c' _ hc' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ c) h)
    simp_rw [hcomp_zero c' hc', map_zero, inner_zero_left, zero_mul, integral_zero]
  have h1_wit : c.out⁻¹ * D.diagEmb (1 : D.plusGroup τ₀).1 * c.out ∈ K := by simp
  let G : UpperHalfPlane → ℂ := fun u ↦
    carayolBergman1D (w.k τ₀) z u * ⟪e v₀, e (f.1 u c.out)⟫_ℂ * (u.im : ℂ) ^ (w.k τ₀)
  let F_t : GammaBar D τ₀ K c.out → UpperHalfPlane → ℂ := fun p y ↦
    ⟪e (poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ
      (gammaBarCosetLift D τ₀ K c.out 1 p) z y v₀), e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀)
  have hF_t_eq (p : GammaBar D τ₀ K c.out) (y : UpperHalfPlane) :
      F_t p y = G (barSmul D τ₀ hsplit K c.out p y) := by
    induction p using QuotientGroup.induction_on with | _ η =>
    have hlift : gammaBarCosetLift D τ₀ K c.out 1 (η : GammaBar D τ₀ K c.out) =
        (η.1 : PlusBar D τ₀ K) := by
      change (((η.1 * 1 : D.plusGroup τ₀) : PlusBar D τ₀ K)) = _; simp
    change ⟪e (poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ (gammaBarCosetLift D τ₀ K c.out 1 _) z y v₀),
        e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀) = _
    rw [hlift, poincareTermBar_mk, barSmul_mk]
    let M := D.toGL2Real τ₀ hsplit η.1.1
    let d_η : ℝ := realEmb τ₀ (D.nrd η.1.1.val)
    have hdη_pos : 0 < d_η := η.1.2
    have hM_det : (M.det : ℝ) = d_η := toGL2Real_det_eq_realEmb_nrd'' D τ₀ hsplit η.1.1
    have hden_sq : ‖UpperHalfPlane.denom M y‖ ^ 2 = d_η * y.im / (M • y).im := by
      have him := UpperHalfPlane.im_smul_eq_div_normSq M y
      rw [hM_det, abs_of_pos hdη_pos] at him
      have hnsq_ne : Complex.normSq (UpperHalfPlane.denom M y) ≠ 0 :=
        (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero M y)).ne'
      rw [← Complex.normSq_eq_norm_sq, eq_div_iff (M • y).im_ne_zero, him]
      field_simp [hnsq_ne]
    have hP_η : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          (realEmb τ.1 (D.nrd η.1.1.val) : ℂ) ^ (2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ))) =
        (d_η : ℂ) ^ (2 - c_w) := by
      have hexp (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
          2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ) = c_w - 2 := by
        have := hw_ge τ.1; have := hw_par τ.1; omega
      have hP_eq : d_η * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd η.1.1.val) = 1 := by
        rw [← prod_realEmb_nrd_eq_one_of_gammaStab hindef hK c.out η,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
        congr 1; exact Finset.prod_bij (fun τ _ ↦ τ.1) (fun τ _ ↦ Finset.mem_erase.mpr ⟨τ.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun τ hτ ↦ ⟨⟨τ, (Finset.mem_erase.mp hτ).1⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ ↦ rfl
      simp_rw [hexp, ← Complex.ofReal_zpow]
      rw [← Complex.ofReal_prod, Finset.prod_zpow, eq_inv_of_mul_eq_one_right hP_eq,
        inv_zpow, ← zpow_neg, neg_sub, Complex.ofReal_zpow]
    have hrep_adj : (d_η : ℂ) ^ (2 - c_w) * ⟪e (D.indefWeightRep τ₀ w η.1.1⁻¹ v₀), e (f.1 y c.out)⟫_ℂ =
        ((d_η : ℂ) ^ (1 - w.detPow τ₀) * (UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ))) *
          ⟪e v₀, e (f.1 (M • y) c.out)⟫_ℂ := by
      have h_in := indefWeightUnitaryEquiv_inner_rep D τ₀ hindef w η.1.1
        (D.indefWeightRep τ₀ w η.1.1⁻¹ v₀) (f.1 y c.out)
      have hv0 : D.indefWeightRep τ₀ w η.1.1 (D.indefWeightRep τ₀ w η.1.1⁻¹ v₀) = v₀ := by
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          one_apply_eq_self]
      have hfy : D.indefWeightRep τ₀ w η.1.1 (f.1 y c.out) =
          ((d_η : ℂ) ^ (1 - w.detPow τ₀) * (UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ))) •
            f.1 (M • y) c.out := by
        rw [← indefQuatForms_component_transform D τ₀ hsplit w K f.2 c.out η y]; rfl
      rw [hv0, hfy, map_smul, inner_smul_right, Complex.ofReal_prod] at h_in
      simp_rw [Complex.ofReal_zpow] at h_in
      exact (hP_η ▸ h_in).symm
    have hconj_den : starRingEnd ℂ ((UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ))) *
          (UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ)) =
        (d_η : ℂ) ^ (-(w.k τ₀ : ℤ)) * (y.im : ℂ) ^ (-(w.k τ₀ : ℤ)) * ((M • y).im : ℂ) ^ (w.k τ₀) := by
      rw [map_zpow₀, ← mul_zpow, Complex.conj_mul', ← Complex.ofReal_pow, hden_sq,
        Complex.ofReal_div, Complex.ofReal_mul, div_zpow, mul_zpow]
      simp only [zpow_neg, zpow_natCast, div_eq_mul_inv, inv_inv]
    have hdη_c : (d_η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdη_pos.ne'
    have hy_c : (y.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr y.im_ne_zero
    have hpow_d : (d_η : ℂ) ^ (1 - w.detPow τ₀) * (d_η : ℂ) ^ (c_w - 2) *
          (d_η : ℂ) ^ (1 - w.detPow τ₀) * (d_η : ℂ) ^ (-(w.k τ₀ : ℤ)) = 1 := by
      rw [← zpow_add₀ hdη_c, ← zpow_add₀ hdη_c, ← zpow_add₀ hdη_c,
        show (1 - w.detPow τ₀) + (c_w - 2) + (1 - w.detPow τ₀) + -(w.k τ₀ : ℤ) = 0 by linarith [hw_par τ₀], zpow_zero]
    have hpow_y : (y.im : ℂ) ^ (-(w.k τ₀ : ℤ)) * (y.im : ℂ) ^ (w.k τ₀) = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hy_c)]
    have hinner_val : ⟪e (D.indefWeightRep τ₀ w η.1.1⁻¹ v₀), e (f.1 y c.out)⟫_ℂ =
        (d_η : ℂ) ^ (c_w - 2) * ((d_η : ℂ) ^ (1 - w.detPow τ₀) *
          (UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ))) * ⟪e v₀, e (f.1 (M • y) c.out)⟫_ℂ := by
      have hmul := congrArg ((d_η : ℂ) ^ (c_w - 2) * ·) hrep_adj
      rw [← mul_assoc, ← zpow_add₀ hdη_c, show c_w - 2 + (2 - c_w) = 0 by ring, zpow_zero, one_mul] at hmul
      linear_combination hmul
    simp only [poincareSlashRep, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, map_smul, inner_smul_left, map_mul, map_zpow₀, Complex.conj_ofReal,
      carayolBergman1D_conj, hinner_val]
    have hpow_tot :
        ((d_η : ℂ) ^ (1 - w.detPow τ₀) * (d_η : ℂ) ^ (c_w - 2) * (d_η : ℂ) ^ (1 - w.detPow τ₀)) *
          (starRingEnd ℂ (UpperHalfPlane.denom M y ^ (-(w.k τ₀ : ℤ))) *
            UpperHalfPlane.denom M y ^ (-(w.k τ₀ : ℤ))) * (y.im : ℂ) ^ (w.k τ₀) =
          ((M • y).im : ℂ) ^ (w.k τ₀) := by
      calc _ = ((d_η : ℂ) ^ (1 - w.detPow τ₀) * (d_η : ℂ) ^ (c_w - 2) * (d_η : ℂ) ^ (1 - w.detPow τ₀) *
                (d_η : ℂ) ^ (-(w.k τ₀ : ℤ))) * ((y.im : ℂ) ^ (-(w.k τ₀ : ℤ)) * (y.im : ℂ) ^ (w.k τ₀)) *
                ((M • y).im : ℂ) ^ (w.k τ₀) := by rw [hconj_den]; ring
        _ = ((M • y).im : ℂ) ^ (w.k τ₀) := by rw [hpow_d, hpow_y]; ring
    calc _ = (carayolBergman1D (w.k τ₀) z (M • y) * ⟪e v₀, e (f.1 (M • y) c.out)⟫_ℂ) *
          (((d_η : ℂ) ^ (1 - w.detPow τ₀) * (d_η : ℂ) ^ (c_w - 2) * (d_η : ℂ) ^ (1 - w.detPow τ₀)) *
            (starRingEnd ℂ (UpperHalfPlane.denom M y ^ (-(w.k τ₀ : ℤ))) *
              UpperHalfPlane.denom M y ^ (-(w.k τ₀ : ℤ))) * (y.im : ℂ) ^ (w.k τ₀)) := by
          dsimp only [M, d_η]; rw [map_zpow₀]; ring
      _ = G (M • y) := by rw [hpow_tot]
  have hc_berg : Continuous fun u : UpperHalfPlane ↦ carayolBergman1D (w.k τ₀) z u :=
    continuous_const.mul (Continuous.pow (continuous_const.div
      (continuous_const.sub (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe))
      (fun u ↦ sub_conj_ne_zero z u)) _)
  have hG_cont : Continuous G :=
    (hc_berg.mul (Continuous.inner continuous_const (e.continuous.comp
      (indefQuatForms_continuous f.2 c.out)))).mul ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow _)
  obtain ⟨C_f, _, hCf⟩ :=
    indefQuatForms_bounded_on_uhp hF hindef hsplit hw_ge hw_par 𝒪 hKo hK f.2 c.out
  have hbd_u (a : ℝ) (ha : 0 ≤ a) (nb : ℝ) (u : UpperHalfPlane) (hb : nb ≤ ‖e (f.1 u c.out)‖) :
      a * (‖carayolBergman1D (w.k τ₀) z u‖ * nb * u.im ^ (w.k τ₀)) ≤
        (a * C_f) * (‖carayolBergman1D (w.k τ₀) z u‖ * u.im ^ ((w.k τ₀ : ℝ) / 2)) := by
    have him : u.im ^ (w.k τ₀) = u.im ^ ((w.k τ₀ : ℝ) / 2) * u.im ^ ((w.k τ₀ : ℝ) / 2) := by
      rw [← Real.rpow_add u.im_pos, add_halves, Real.rpow_natCast]
    calc a * (‖carayolBergman1D (w.k τ₀) z u‖ * nb * u.im ^ (w.k τ₀))
        = (a * (u.im ^ ((w.k τ₀ : ℝ) / 2) * nb)) *
            (‖carayolBergman1D (w.k τ₀) z u‖ * u.im ^ ((w.k τ₀ : ℝ) / 2)) := by rw [him]; ring
      _ ≤ (a * C_f) * (‖carayolBergman1D (w.k τ₀) z u‖ * u.im ^ ((w.k τ₀ : ℝ) / 2)) := by
          have h1 : u.im ^ ((w.k τ₀ : ℝ) / 2) * nb ≤ C_f :=
            (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg u.im_pos.le _)).trans (hCf u)
          gcongr
  have hG_int : Integrable G := by
    refine ((integrable_norm_bergman_mul_im_rpow hk₀ z).const_mul (‖e v₀‖ * C_f)).mono'
      hG_cont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have hnorm : ‖G u‖ ≤ ‖e v₀‖ * (‖carayolBergman1D (w.k τ₀) z u‖ * ‖e (f.1 u c.out)‖ * u.im ^ (w.k τ₀)) := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (e v₀) (e (f.1 u c.out))
      calc ‖G u‖ = ‖carayolBergman1D (w.k τ₀) z u‖ * ‖⟪e v₀, e (f.1 u c.out)⟫_ℂ‖ * u.im ^ (w.k τ₀) := by
            simp [G, Complex.norm_real, Real.norm_of_nonneg u.im_pos.le]
        _ ≤ ‖e v₀‖ * (‖carayolBergman1D (w.k τ₀) z u‖ * ‖e (f.1 u c.out)‖ * u.im ^ (w.k τ₀)) := by
            rw [← mul_assoc (‖e v₀‖), mul_left_comm (‖e v₀‖)]; gcongr
    exact hnorm.trans (hbd_u ‖e v₀‖ (norm_nonneg _) ‖e (f.1 u c.out)‖ u le_rfl)
  have huf := integral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out hG_int
  have hF_sum : Summable fun p : GammaBar D τ₀ K c.out ↦ ∫ y in F_c, ‖F_t p y‖ :=
    huf.1.congr fun p ↦ setIntegral_congr_fun hF_c_meas fun y _ ↦ by rw [hF_t_eq p y]
  have hF_int (p : GammaBar D τ₀ K c.out) : Integrable (F_t p) (volume.restrict F_c) := by
    have hcont : Continuous (F_t p) :=
      (funext (hF_t_eq p) ▸ hG_cont.comp (barSmulHomeo D τ₀ hsplit K c.out p).continuous)
    exact (hcont.continuousOn.integrableOn_compact
      (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.1).mono_set
      (quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
  have htsum_pt (y : UpperHalfPlane) :
      ⟪e (P y c.out), e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀) = ∑' p : GammaBar D τ₀ K c.out, F_t p y := by
    let L_y : IndefWeightSpace F τ₀ w →L[ℝ] ℂ :=
      { toFun := fun x ↦ ⟪e x, e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀)
        map_add' := fun x₁ x₂ ↦ by rw [map_add, inner_add_left, add_mul]
        map_smul' := fun r x ↦ by
          have hrx : r • x = (r : ℂ) • x := by ext j; simp [Complex.real_smul]
          rw [RingHom.id_apply, hrx, e.map_smul, inner_smul_left, Complex.conj_ofReal, mul_assoc,
            Complex.real_smul]
        cont := (Continuous.inner e.continuous continuous_const).mul continuous_const }
    have hsum_y := poincareSeries_summable_gammaBar D τ₀ hF hindef hsplit hk₀ hw_ge hw_par
      𝒪 hKo hK hZ c z y v₀ h1_wit
    change L_y (poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ y c.out) = ∑' p, L_y _
    rw [poincareSeries_eq_tsum_gammaBar D τ₀ hsplit hw_ge hw_par K hZ c z y v₀ h1_wit, L_y.map_tsum hsum_y]
  have hp_uhp : peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK
        ⟨P, poincareSeries_mem_indefQuatForms D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z v₀⟩ f =
      ∫ u : UpperHalfPlane, G u := by
    rw [hp_single, setIntegral_congr_fun hF_c_meas (fun y _ ↦ htsum_pt y),
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum,
      tsum_congr (fun p ↦ setIntegral_congr_fun hF_c_meas fun y _ ↦ hF_t_eq p y), ← huf.2]
  rw [hp_uhp]
  let ι := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  have hi_le (i : ι) (u : UpperHalfPlane) : ‖(e (f.1 u c.out)).ofLp i‖ ≤ ‖e (f.1 u c.out)‖ := by
    have hsq : ‖(e (f.1 u c.out)).ofLp i‖ ^ 2 ≤ ‖e (f.1 u c.out)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(e (f.1 u c.out)).ofLp j‖) (Finset.mem_univ i)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hdiff_sum {s : Finset ι} {g : ι → ℂ → ℂ} (hg : ∀ j ∈ s, DifferentiableOn ℂ (g j) {u : ℂ | 0 < u.im}) :
      DifferentiableOn ℂ (fun u ↦ ∑ j ∈ s, g j u) {u : ℂ | 0 < u.im} := by
    induction s using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha] using (hg a (Finset.mem_insert_self _ _)).fun_add
          (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  have hrep_i (i : ι) :
      ∫ u : UpperHalfPlane, carayolBergman1D (w.k τ₀) z u * (e (f.1 u c.out)).ofLp i *
          (u.im : ℂ) ^ (w.k τ₀) = (e (f.1 z c.out)).ofLp i := by
    have hhol : DifferentiableOn ℂ (fun u : ℂ ↦ (e (f.1 (UpperHalfPlane.ofComplex u) c.out)).ofLp i)
        {u : ℂ | 0 < u.im} := by
      have hexp (u : UpperHalfPlane) :
          (e (f.1 u c.out)).ofLp i = ∑ j : ι, f.1 u c.out j * (e (Pi.single j 1)).ofLp i := by
        have hsum : f.1 u c.out = ∑ j : ι, f.1 u c.out j • Pi.single j (1 : ℂ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hof (s : Finset ι) (v : ι → EuclideanSpace ℂ ι) :
            (∑ j ∈ s, v j).ofLp i = ∑ j ∈ s, (v j).ofLp i := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
        conv_lhs => rw [hsum, map_sum, hof]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [map_smul, mul_comm]
      exact (hdiff_sum fun j _ ↦ (f.2.2.2 c.out j).mul_const _).congr fun u _ ↦ hexp (UpperHalfPlane.ofComplex u)
    exact bergman_reproducing hk₀ z (f := fun u : UpperHalfPlane ↦ (e (f.1 u c.out)).ofLp i) hhol
      fun u ↦ (mul_le_mul_of_nonneg_left (hi_le i u) (Real.rpow_nonneg u.im_pos.le _)).trans (hCf u)
  have hint_i (i : ι) : Integrable (fun u : UpperHalfPlane ↦
      starRingEnd ℂ ((e v₀).ofLp i) *
        (carayolBergman1D (w.k τ₀) z u * (e (f.1 u c.out)).ofLp i * (u.im : ℂ) ^ (w.k τ₀))) := by
    have hcont_i : Continuous (fun u : UpperHalfPlane ↦
        carayolBergman1D (w.k τ₀) z u * (e (f.1 u c.out)).ofLp i * (u.im : ℂ) ^ (w.k τ₀)) :=
      (hc_berg.mul ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp (e.continuous.comp
        (indefQuatForms_continuous f.2 c.out)))).mul ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow _)
    refine ((integrable_norm_bergman_mul_im_rpow hk₀ z).const_mul (‖(e v₀).ofLp i‖ * C_f)).mono'
      (continuous_const.mul hcont_i).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    simpa [Complex.norm_real, Real.norm_of_nonneg u.im_pos.le] using
      hbd_u ‖(e v₀).ofLp i‖ (norm_nonneg _) ‖(e (f.1 u c.out)).ofLp i‖ u (hi_le i u)
  let g_i (i : ι) (u : UpperHalfPlane) : ℂ := starRingEnd ℂ ((e v₀).ofLp i) *
    (carayolBergman1D (w.k τ₀) z u * (e (f.1 u c.out)).ofLp i * (u.im : ℂ) ^ (w.k τ₀))
  have hint_sum (s : Finset ι) : Integrable (fun u ↦ ∑ i ∈ s, g_i i u) ∧
      ∫ u : UpperHalfPlane, ∑ i ∈ s, g_i i u = ∑ i ∈ s, ∫ u : UpperHalfPlane, g_i i u := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_i a).add ih.1, (integral_add (hint_i a) ih.1).trans (by rw [ih.2])⟩
  have hG_sum : ∀ u : UpperHalfPlane, G u = ∑ i : ι, g_i i u := fun u ↦ by
    dsimp [G, g_i]; rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [RCLike.inner_apply]; ring
  simp_rw [hG_sum, (hint_sum Finset.univ).2, g_i, integral_const_mul, hrep_i]
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [e]; simp [RCLike.inner_apply, mul_comm]

end PoincareReprod

end Lib.HilbertGalois.Carayol
