module

public import Lib.HilbertGalois.Carayol.CarayolBergman1D
public import Lib.HilbertGalois.Carayol.CarayolFundDomain
public import Lib.HilbertGalois.Carayol.CarayolUnitaryWeight
import Lib.HilbertGalois.Carayol.CarayolQuatDoubleCoset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Uniform Boundedness, Petersson Inner Product, and Finite-Dimensionality of `IndefQuatForms`

For an indefinite division quaternion algebra `D / F` (`[F : ℚ] ≥ 2`), weight `w` with `3 ≤ w.k τ₀`,
`2 ≤ w.k τ`, and constant parity `2 * w.detPow τ + w.k τ = c_w`, and open level `K ≤ D.adelicOrderUnits 𝒪`:
* `indefWeightNorm_gammaStab_invariant`: `z.im ^ (k₀ / 2) * ‖indefWeightUnitaryEquiv (f z g)‖` is
  `Γ_g`-invariant and hence uniformly bounded on `ℍ` (`indefQuatForms_bounded_on_uhp`).
* `indefQuatForms_bergman_reproducing`: componentwise 1D reproducing formula on `IndefQuatForms`.
* `peterssonInner`, `peterssonCore`: positive-definite Hermitian Petersson inner product.
* `finiteDimensional_indefQuatForms`: `FiniteDimensional ℂ (IndefQuatForms D τ₀ hsplit w K)`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section BoundedAndReproducing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma toGL2Real_det_eq_realEmb_nrd (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (γ : D.Carrierˣ) :
    ((D.toGL2Real τ₀ hsplit γ).det : ℝ) = realEmb τ₀ (D.nrd γ.val) := by
  let φ := Classical.choice hsplit
  let x := quatMap (realEmb τ₀) γ.val
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at this; rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x
        = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) - (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) +
          ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  have hdet_eq : (φ x).det = quatNrd x := by
    by_cases h : (φ x).trace - quatTrd x = 0
    · rw [h, zero_smul] at hlin
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
      simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00; linarith
    · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
      have hMr : φ x = r • 1 := by
        simpa [smul_smul, h, r, div_eq_inv_mul] using congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      have hxr : x = r • (1 : D.atInfPlace τ₀) := φ.injective (by simpa [map_smul, map_one] using hMr)
      rw [hMr, hxr]; simp [quatNrd, pow_two]
  change (φ x).det = _; rw [hdet_eq]; simp [x, quatNrd, quatMap, QuatAlg.nrd]

/-- `Γ_g`-invariance of `z.im ^ (k₀ / 2) * ‖indefWeightUnitaryEquiv (f z g)‖`. -/
theorem indefWeightNorm_gammaStab_invariant {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    {𝒪 : D.QuatOrder} {K : Subgroup D.QuatAdelic} (hK : K ≤ D.adelicOrderUnits 𝒪)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K)
    (g : D.QuatAdelic) (γ : gammaStab D τ₀ K g) (z : UpperHalfPlane) :
    (D.toGL2Real τ₀ hsplit γ.1.1 • z).im ^ ((w.k τ₀ : ℝ) / 2) *
        ‖indefWeightUnitaryEquiv D τ₀ hindef w (f (D.toGL2Real τ₀ hsplit γ.1.1 • z) g)‖ =
      z.im ^ ((w.k τ₀ : ℝ) / 2) *
        ‖indefWeightUnitaryEquiv D τ₀ hindef w (f z g)‖ := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let M := D.toGL2Real τ₀ hsplit γ.1.1
  let d : ℝ := realEmb τ₀ (D.nrd γ.1.1.val)
  have hd_pos : 0 < d := γ.1.2
  have hM_det : (M.det : ℝ) = d := toGL2Real_det_eq_realEmb_nrd D τ₀ hsplit γ.1.1
  have htr := congrArg (fun v ↦ ‖e v‖ ^ 2)
    (indefQuatForms_component_transform D τ₀ hsplit w K hf g γ z)
  have hRHS := norm_sq_indefWeightUnitaryEquiv_rep D τ₀ hindef w γ.1.1 (f z g)
  have hLHS : ‖e (indefSlash D τ₀ hsplit w γ.1.1 (fun u ↦ f u g) z)‖ ^ 2 =
      d ^ (2 - c_w) * ((M • z).im ^ (w.k τ₀) * z.im ^ (-(w.k τ₀ : ℤ)) * ‖e (f (M • z) g)‖ ^ 2) := by
    simp only [indefSlash, map_smul, norm_smul, mul_pow]
    have hn1 : ‖((d : ℂ) ^ (1 - w.detPow τ₀))‖ ^ 2 = d ^ (2 - 2 * w.detPow τ₀) := by
      rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hd_pos.le _),
        ← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
    have hden_sq : ‖UpperHalfPlane.denom M z‖ ^ 2 = d * z.im / (M • z).im := by
      have him := UpperHalfPlane.im_smul_eq_div_normSq M z
      rw [hM_det, abs_of_pos hd_pos] at him
      have hnsq_ne : Complex.normSq (UpperHalfPlane.denom M z) ≠ 0 :=
        (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero M z)).ne'
      rw [← Complex.normSq_eq_norm_sq, eq_div_iff (M • z).im_ne_zero, him]
      field_simp [hnsq_ne]
    have hn2 : ‖(UpperHalfPlane.denom M z) ^ (-(w.k τ₀ : ℤ))‖ ^ 2 =
        d ^ (-(w.k τ₀ : ℤ)) * (M • z).im ^ (w.k τ₀) * z.im ^ (-(w.k τ₀ : ℤ)) := by
      rw [norm_zpow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm (-(w.k τ₀ : ℤ)), _root_.zpow_mul,
        zpow_natCast, hden_sq, zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_pow, mul_pow]
      simp only [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
    rw [norm_mul, mul_pow, hn1, hn2]
    calc d ^ (2 - 2 * w.detPow τ₀) * (d ^ (-(w.k τ₀ : ℤ)) * (M • z).im ^ w.k τ₀ * z.im ^ (-(w.k τ₀ : ℤ))) *
          ‖e (f (M • z) g)‖ ^ 2
        = (d ^ (2 - 2 * w.detPow τ₀) * d ^ (-(w.k τ₀ : ℤ))) *
            ((M • z).im ^ w.k τ₀ * z.im ^ (-(w.k τ₀ : ℤ)) * ‖e (f (M • z) g)‖ ^ 2) := by ring
      _ = d ^ (2 - c_w) * ((M • z).im ^ w.k τ₀ * z.im ^ (-(w.k τ₀ : ℤ)) * ‖e (f (M • z) g)‖ ^ 2) := by
            rw [← zpow_add₀ hd_pos.ne', show 2 - 2 * w.detPow τ₀ + -(w.k τ₀ : ℤ) = 2 - c_w by
              linarith [hw_par τ₀]]
  rw [hLHS, hRHS] at htr
  have hprod_one : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.1.val) = 1 :=
    prod_realEmb_nrd_eq_one_of_gammaStab hindef hK g γ
  have hexp_ram (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
      2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ) = c_w - 2 := by
    have := hw_ge τ.1; have := hw_par τ.1; omega
  have hP_eq : d * (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.1.1.val)) = 1 := by
    rw [← hprod_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
    congr 1
    exact Finset.prod_bij (fun (τ : {τ : InfinitePlace F // τ ≠ τ₀}) _ ↦ τ.1)
      (fun τ _ ↦ Finset.mem_erase.mpr ⟨τ.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun τ hτ ↦ ⟨⟨τ, (Finset.mem_erase.mp hτ).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hP_zpow : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
      (realEmb τ.1 (D.nrd γ.1.1.val)) ^ (2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ)) = d ^ (2 - c_w) := by
    simp_rw [hexp_ram]
    rw [Finset.prod_zpow, eq_inv_of_mul_eq_one_right hP_eq, inv_zpow, ← zpow_neg,
      show -(c_w - 2) = 2 - c_w by ring]
  rw [hP_zpow] at htr
  have hcancel := mul_left_cancel₀ (zpow_ne_zero (2 - c_w) hd_pos.ne') htr
  have hsq : (M • z).im ^ (w.k τ₀) * ‖e (f (M • z) g)‖ ^ 2 = z.im ^ (w.k τ₀) * ‖e (f z g)‖ ^ 2 := by
    have hzinv : z.im ^ (-(w.k τ₀ : ℤ)) * z.im ^ (w.k τ₀) = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ z.im_ne_zero)]
    calc (M • z).im ^ (w.k τ₀) * ‖e (f (M • z) g)‖ ^ 2
        = ((M • z).im ^ w.k τ₀ * z.im ^ (-(w.k τ₀ : ℤ)) * ‖e (f (M • z) g)‖ ^ 2) * z.im ^ (w.k τ₀) := by
            linear_combination ((M • z).im ^ w.k τ₀ * ‖e (f (M • z) g)‖ ^ 2) * hzinv.symm
      _ = ‖e (f z g)‖ ^ 2 * z.im ^ (w.k τ₀) := by rw [hcancel]
      _ = z.im ^ (w.k τ₀) * ‖e (f z g)‖ ^ 2 := mul_comm _ _
  have hrhs_sq (u : UpperHalfPlane) :
      (u.im ^ ((w.k τ₀ : ℝ) / 2) * ‖e (f u g)‖) ^ 2 = u.im ^ (w.k τ₀) * ‖e (f u g)‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (u.im ^ ((w.k τ₀ : ℝ) / 2)) 2, ← Real.rpow_mul u.im_pos.le,
      show ((w.k τ₀ : ℝ) / 2) * (2 : ℕ) = (w.k τ₀ : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by rw [hrhs_sq, hrhs_sq, hsq])

lemma indefWeightNorm_sq_gammaStab_invariant {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    {𝒪 : D.QuatOrder} {K : Subgroup D.QuatAdelic} (hK : K ≤ D.adelicOrderUnits 𝒪)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K)
    (g : D.QuatAdelic) (γ : gammaStab D τ₀ K g) (z : UpperHalfPlane) :
    (D.toGL2Real τ₀ hsplit γ.1.1 • z).im ^ (w.k τ₀) *
        ‖indefWeightUnitaryEquiv D τ₀ hindef w (f (D.toGL2Real τ₀ hsplit γ.1.1 • z) g)‖ ^ 2 =
      z.im ^ (w.k τ₀) *
        ‖indefWeightUnitaryEquiv D τ₀ hindef w (f z g)‖ ^ 2 := by
  have h := congrArg (· ^ 2)
    (indefWeightNorm_gammaStab_invariant hindef hsplit hw_ge hw_par hK hf g γ z)
  have hsq (u : UpperHalfPlane) :
      (u.im ^ ((w.k τ₀ : ℝ) / 2) * ‖indefWeightUnitaryEquiv D τ₀ hindef w (f u g)‖) ^ 2 =
        u.im ^ (w.k τ₀) * ‖indefWeightUnitaryEquiv D τ₀ hindef w (f u g)‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (u.im ^ ((w.k τ₀ : ℝ) / 2)) 2, ← Real.rpow_mul u.im_pos.le,
      show ((w.k τ₀ : ℝ) / 2) * (2 : ℕ) = (w.k τ₀ : ℝ) by push_cast; ring, Real.rpow_natCast]
  simpa only [hsq] using h

lemma indefQuatForms_continuous {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {w : QuatWeight F} {K : Subgroup D.QuatAdelic}
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) (g : D.QuatAdelic) :
    Continuous fun z : UpperHalfPlane ↦ f z g := by
  refine continuous_pi fun i ↦ ?_
  have hc : ContinuousOn (fun z : ℂ ↦ f (UpperHalfPlane.ofComplex z) g i) {z : ℂ | 0 < z.im} :=
    (hf.2.2 g i).continuousOn
  simpa [Function.comp_def] using hc.comp_continuous UpperHalfPlane.continuous_coe fun z ↦ z.im_pos

theorem indefQuatForms_bounded_on_uhp {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) {f : IndefQuatFn D τ₀ w}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) (g : D.QuatAdelic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : UpperHalfPlane,
      z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖indefWeightUnitaryEquiv D τ₀ hindef w (f z g)‖ ≤ C := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let φ : UpperHalfPlane → ℝ := fun z ↦ z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖e (f z g)‖
  have hφ_cont : Continuous φ :=
    (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero).mul
      ((e.continuous.comp (indefQuatForms_continuous hf g)).norm)
  obtain ⟨Kc, hKc, hcov⟩ := exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g
  obtain ⟨γ₀, hγ₀⟩ := hcov UpperHalfPlane.I
  obtain ⟨z₀, _, hz₀⟩ := hKc.exists_isMaxOn ⟨_, hγ₀⟩ hφ_cont.continuousOn
  refine ⟨φ z₀, by dsimp [φ]; positivity, fun z ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hcov z
  rw [← indefWeightNorm_gammaStab_invariant hindef hsplit hw_ge hw_par hK hf g γ z]
  exact hz₀ hγ

theorem indefQuatForms_bergman_reproducing {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) {f : IndefQuatFn D τ₀ w}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) (g : D.QuatAdelic) (z₀ : UpperHalfPlane)
    (i : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
    f z₀ g i = ∫ z : UpperHalfPlane,
      carayolBergman1D (w.k τ₀) z₀ z * f z g i * (z.im : ℂ) ^ (w.k τ₀) := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let esym : EuclideanSpace ℂ _ →L[ℂ] IndefWeightSpace F τ₀ w := e.symm.toContinuousLinearMap
  obtain ⟨C, _, hC⟩ := indefQuatForms_bounded_on_uhp hF hindef hsplit hw_ge hw_par 𝒪 hKo hK hf g
  have hbd : ∀ z : UpperHalfPlane, z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖f z g i‖ ≤ ‖esym‖ * C := fun z ↦
    calc z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖f z g i‖
        ≤ z.im ^ ((w.k τ₀ : ℝ) / 2) * (‖esym‖ * ‖e (f z g)‖) :=
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f z g) i).trans
            (by simpa [esym, e.symm_apply_apply] using esym.le_opNorm (e (f z g))))
            (Real.rpow_nonneg z.im_pos.le _)
      _ = ‖esym‖ * (z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖e (f z g)‖) := by ring
      _ ≤ ‖esym‖ * C := mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
  exact (bergman_reproducing hk₀ z₀ (hf.2.2 g i) hbd).symm

end BoundedAndReproducing

section PeterssonAndFiniteDim

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `Γ`-invariant, `K`-invariant Petersson inner product on `IndefQuatForms D τ₀ hsplit w K`. -/
def peterssonInner (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪)
    (f₁ f₂ : IndefQuatForms D τ₀ hsplit w K) : ℂ :=
  ∑ᶠ c : QuatCurveComponents D τ₀ K,
    ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
      ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f₁.1 z c.out),
        indefWeightUnitaryEquiv D τ₀ hindef w (f₂.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀)

lemma integrableOn_petersson_comp (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪)
    (f₁ f₂ : IndefQuatForms D τ₀ hsplit w K) (c : QuatCurveComponents D τ₀ K) :
    IntegrableOn (fun z : UpperHalfPlane ↦
        ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f₁.1 z c.out),
          indefWeightUnitaryEquiv D τ₀ hindef w (f₂.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀))
      (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) := by
  let Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose
  have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.1
  have hcont : Continuous (fun z : UpperHalfPlane ↦
      ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f₁.1 z c.out),
        indefWeightUnitaryEquiv D τ₀ hindef w (f₂.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀)) :=
    ((Continuous.inner ((indefWeightUnitaryEquiv D τ₀ hindef w).continuous.comp
        (indefQuatForms_continuous f₁.2 c.out))
      ((indefWeightUnitaryEquiv D τ₀ hindef w).continuous.comp
        (indefQuatForms_continuous f₂.2 c.out)))).mul
      ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow (w.k τ₀))
  exact (hcont.continuousOn.integrableOn_compact hKc).mono_set
    (quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)

private lemma uhp_open_measure_pos {U : Set UpperHalfPlane} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume : Measure UpperHalfPlane) U := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hU_c := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hg_meas : Measurable (fun w : ℂ ↦ (((1 / ‖w.im‖₊) ^ 2 : NNReal) : ENNReal)) :=
    ENNReal.continuous_coe.measurable.comp (((measurable_const (a := (1 : NNReal))).div
      (continuous_nnNorm.comp Complex.continuous_im).measurable).pow_const 2)
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero, lintegral_eq_zero_iff hg_meas] at h0
  have h0' := (ae_restrict_iff' hU_c.measurableSet).mp h0
  have hnull : (volume : Measure ℂ) ((UpperHalfPlane.coe : UpperHalfPlane → ℂ) '' U) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [h0'] with w hw hwU
    rcases hwU with ⟨u, hu, rfl⟩
    exact absurd (sq_eq_zero_iff.mp (ENNReal.coe_eq_zero.mp (hw ⟨u, hu, rfl⟩)))
      (div_ne_zero one_ne_zero (nnNorm_ne_zero_iff.mpr u.im_ne_zero))
  exact (hU_c.measure_pos volume (hne.image _)).ne' hnull

private lemma re_inner_self_mul_im_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) (r : ℝ) (k : ℕ) : (⟪v, v⟫_ℂ * (r : ℂ) ^ k).re = ‖v‖ ^ 2 * r ^ k := by
  rw [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact congrArg (· * r ^ k) (by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v)

/-- `InnerProductSpace.Core` for the Petersson inner product on `IndefQuatForms D τ₀ hsplit w K`. -/
@[instance_reducible]
def peterssonCore (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) :
    InnerProductSpace.Core ℂ (IndefQuatForms D τ₀ hsplit w K) where
  inner f₁ f₂ := peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK f₁ f₂
  conj_inner_symm f₁ f₂ := by
    have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
    let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
    simp only [peterssonInner, finsum_eq_sum_of_fintype, starRingEnd_apply, star_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← starRingEnd_apply, ← integral_conj]
    refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
      fun z _ ↦ by simp only [map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm]
  re_inner_nonneg f := by
    have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
    let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
    change 0 ≤ (peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK f f).re
    simp only [peterssonInner, finsum_eq_sum_of_fintype, Complex.re_sum]
    refine Finset.sum_nonneg fun c _ ↦ ?_
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (integrableOn_petersson_comp D τ₀ hF hindef hsplit w 𝒪 hKo hK f f c)]
    refine setIntegral_nonneg (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
      fun z _ ↦ ?_
    rw [Complex.reCLM_apply, re_inner_self_mul_im_pow]
    positivity
  add_left f₁ f₂ g := by
    have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
    let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
    simp only [peterssonInner, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← integral_add (integrableOn_petersson_comp D τ₀ hF hindef hsplit w 𝒪 hKo hK f₁ g c)
      (integrableOn_petersson_comp D τ₀ hF hindef hsplit w 𝒪 hKo hK f₂ g c)]
    refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
      fun z _ ↦ by
      change ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f₁.1 z c.out + f₂.1 z c.out),
          indefWeightUnitaryEquiv D τ₀ hindef w (g.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) = _
      rw [map_add, inner_add_left, add_mul]
  smul_left f₁ f₂ r := by
    have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
    let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
    simp only [peterssonInner, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
      fun z _ ↦ by
      change ⟪indefWeightUnitaryEquiv D τ₀ hindef w (r • f₁.1 z c.out),
          indefWeightUnitaryEquiv D τ₀ hindef w (f₂.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) = _
      rw [map_smul, inner_smul_left]; ring
  definite f hf := by
    have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
    let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
    have hre := congrArg Complex.re hf
    simp only [peterssonInner, finsum_eq_sum_of_fintype, Complex.re_sum, Complex.zero_re] at hre
    let φ (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) : ℝ :=
      ‖indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out)‖ ^ 2 * z.im ^ (w.k τ₀)
    have hφ_eq (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) :
        (⟪indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out),
            indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀)).re = φ c z :=
      re_inner_self_mul_im_pow _ _ _
    have hcomp_zero (c : QuatCurveComponents D τ₀ K) :
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out, φ c z = 0 := by
      have hterm (c' : QuatCurveComponents D τ₀ K) :
          0 ≤ (∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c'.out,
            ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c'.out),
              indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c'.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀)).re := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
          (integrableOn_petersson_comp D τ₀ hF hindef hsplit w 𝒪 hKo hK f f c')]
        exact setIntegral_nonneg (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c'.out)
          fun z _ ↦ by rw [Complex.reCLM_apply, hφ_eq]; positivity
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ hterm c').mp hre c (Finset.mem_univ c)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (integrableOn_petersson_comp D τ₀ hF hindef hsplit w 𝒪 hKo hK f f c)] at hc0
      simpa only [Complex.reCLM_apply, hφ_eq] using hc0
    apply Subtype.ext; change (f : IndefQuatFn D τ₀ w) = 0
    rw [indefQuatForms_eq_zero_iff_components D τ₀ hsplit w K f.2]
    intro c z
    have hφ_cont : Continuous (φ c) := (((indefWeightUnitaryEquiv D τ₀ hindef w).continuous.comp
      (indefQuatForms_continuous f.2 c.out)).norm.pow 2).mul (UpperHalfPlane.continuous_im.pow (w.k τ₀))
    have hφ_int : IntegrableOn (φ c) (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) :=
      (hφ_cont.continuousOn.integrableOn_compact
        (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.1).mono_set
        (quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
    have hlin_tile : ∫⁻ w in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out, ENNReal.ofReal (φ c w) = 0 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun w ↦ by positivity), hcomp_zero c, ENNReal.ofReal_zero]
    have hφ_inv (q : GammaBar D τ₀ K c.out) (w : UpperHalfPlane) : φ c (barSmul D τ₀ hsplit K c.out q w) = φ c w := by
      induction q using QuotientGroup.induction_on with | _ γ =>
      simp only [barSmul_mk, φ, mul_comm (‖_‖ ^ 2)]
      exact indefWeightNorm_sq_gammaStab_invariant hindef hsplit hw_ge hw_par hK f.2 c.out γ w
    have hlin_all : ∫⁻ w : UpperHalfPlane, ENNReal.ofReal (φ c w) = 0 := by
      rw [lintegral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out]
      simp_rw [hφ_inv, hlin_tile, tsum_zero]
    have hφ_ae : ∀ᵐ w : UpperHalfPlane, φ c w = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hφ_cont.measurable.ennreal_ofReal)).mp hlin_all] with w hw
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hw) (by positivity)
    have hφ_zero : φ c z = 0 := by
      by_contra hnz
      have hpos : 0 < φ c z := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
      have hnull : (volume : Measure UpperHalfPlane) {w | 0 < φ c w} = 0 :=
        measure_mono_null (fun w hw ↦ by simp [Set.mem_compl_iff]; exact ne_of_gt hw) hφ_ae
      exact (uhp_open_measure_pos (isOpen_lt continuous_const hφ_cont) ⟨z, hpos⟩).ne' hnull
    have hnorm0 : ‖indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out)‖ = 0 :=
      (mul_eq_zero.mp hφ_zero).elim eq_zero_of_pow_eq_zero (fun h2 ↦ absurd h2 (pow_ne_zero _ z.im_ne_zero))
    exact (indefWeightUnitaryEquiv D τ₀ hindef w).injective (by simpa using norm_eq_zero.mp hnorm0)
end PeterssonAndFiniteDim
end Lib.HilbertGalois.Carayol
