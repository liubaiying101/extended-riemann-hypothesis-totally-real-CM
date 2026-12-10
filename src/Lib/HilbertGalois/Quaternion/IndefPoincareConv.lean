module

public import Lib.HilbertGalois.Quaternion.IndefPoincareTerm
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefPeterssonInner
import Lib.HilbertGalois.Quaternion.IndefPoincareBall
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def indefWeightNormConst (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) : ℝ :=
  Real.sqrt ((∑ idx : IndefWeightIdx τ₀ w, (indefWeightDiag D τ₀ w idx)⁻¹) + 1)

lemma indefWeightNormConst_pos (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) : 0 < indefWeightNormConst D τ₀ w :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (indefWeightDiag_pos D τ₀ w i).le) zero_lt_one)

lemma poincareRawTerm_norm_le (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' q'' : D.QuatAdelic) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q'') (δ : indefProjGamma D τ₀ K q'')
    (y : UpperHalfPlane) :
    ‖poincareRawTerm D τ₀ hsplit w k₀ φ q' q'' z α (plusGroupQuotEquiv D τ₀ K q'' (q₀, δ)).out y‖ ≤
      indefWeightNormConst D τ₀ w * finIdeleNorm (D.adelicNrd q'') ^ (2 - k₀) *
        ‖φ (q'⁻¹ * D.diagEmb q₀.out.1 * q'')‖ *
        ‖(((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ *
        (finIdeleNorm (D.adelicNrd (D.diagEmb q₀.out.1))) ^ (((2 : ℝ) - (k₀ : ℝ)) / 2) *
        ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) *
        z.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (-((w.k τ₀ : ℝ) / 2)) *
        (‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z)
            ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y)‖ *
          ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y).im ^ ((w.k τ₀ : ℝ) / 2)) := by
  let γ := plusGroupQuotEquiv D τ₀ K q'' (q₀, δ)
  change ‖poincareRawTerm D τ₀ hsplit w k₀ φ q' q'' z α γ.out y‖ ≤ _
  let C_d : ℝ := indefWeightNormConst D τ₀ w
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (D.indefCenterUnitsIn τ₀ K) (q₀.out * δ.out.1)
  have hγ_out : γ.out = (q₀.out * δ.out.1) * a.1 := ha
  have ha_comm : D.diagEmb a.1.1 * q'' = q'' * D.diagEmb a.1.1 :=
    (indefCenterUnitsIn_props D τ₀ K a.2 q'').choose_spec.2.2
  have haK : D.diagEmb a.1.1 ∈ K := (indefCenterUnitsIn_props D τ₀ K a.2 q'').choose_spec.2.1
  obtain ⟨u_δ, hu_δ, hconj_δ⟩ := δ.out.2
  have hmul_δ : D.diagEmb δ.out.1.1 * q'' = q'' * u_δ := by
    have h1 : q'' * u_δ * q''⁻¹ = D.diagEmb δ.out.1.1 := hconj_δ
    rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
  have hφ_eq : φ (q'⁻¹ * D.diagEmb γ.out.1 * q'') = φ (q'⁻¹ * D.diagEmb q₀.out.1 * q'') := by
    rw [hγ_out, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul,
      show q'⁻¹ * (D.diagEmb q₀.out.1 * D.diagEmb δ.out.1.1 * D.diagEmb a.1.1) * q'' =
          (q'⁻¹ * D.diagEmb q₀.out.1 * q'') * u_δ * D.diagEmb a.1.1 by
        simp only [mul_assoc]; rw [ha_comm, ← mul_assoc (D.diagEmb δ.out.1.1), hmul_δ]; simp only [mul_assoc],
      hφ.2.1 _ haK, hφ.2.1 u_δ hu_δ]
  have hvec_bd : ‖D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α)‖ ≤
      C_d * (indefWeightScale D τ₀ w γ.out.1⁻¹) ^ (1 / 2 : ℝ) := by
    have hinner_eq : indefWeightInner D τ₀ w
        (D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α))
        (D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α)) =
        (indefWeightScale D τ₀ w γ.out.1⁻¹ : ℂ) := by
      rw [indefWeightInner_rep D τ₀ hcurve w hw γ.out.1⁻¹ _ _, indefWeightInner_basis_self, mul_one]
    have h1 := norm_indefWeight_le D τ₀ w (D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α))
    dsimp only [C_d, indefWeightNormConst]
    rw [hinner_eq, Complex.ofReal_re] at h1
    nth_rw 2 [Real.sqrt_eq_rpow] at h1
    exact h1
  have hscale_half : indefWeightScale D τ₀ w γ.out.1 * (indefWeightScale D τ₀ w γ.out.1⁻¹) ^ (1 / 2 : ℝ) =
      (indefWeightScale D τ₀ w γ.out.1) ^ (1 / 2 : ℝ) := by
    have hs_pos : 0 < indefWeightScale D τ₀ w γ.out.1 := indefWeightScale_pos D τ₀ hcurve w γ.out.1
    have hinv : indefWeightScale D τ₀ w γ.out.1⁻¹ = (indefWeightScale D τ₀ w γ.out.1)⁻¹ :=
      eq_inv_of_mul_eq_one_left (indefWeightScale_inv_mul D τ₀ w γ.out.1)
    rw [hinv, Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]
    nth_rw 1 [← Real.rpow_one (indefWeightScale D τ₀ w γ.out.1)]
    rw [← Real.rpow_add hs_pos]; norm_num
  have hdet_γ_pos : 0 < realEmb τ₀ (D.nrd γ.out.1.val) := γ.out.2
  have hden_norm : ‖UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) y‖ ^ (-(w.k τ₀ : ℤ)) =
      ((D.toGL2Real τ₀ hsplit γ.out.1) • y).im ^ ((w.k τ₀ : ℝ) / 2) *
        (realEmb τ₀ (D.nrd γ.out.1.val)) ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (-((w.k τ₀ : ℝ) / 2)) := by
    have hdet_eq : ((D.toGL2Real τ₀ hsplit γ.out.1).det : ℝ) = realEmb τ₀ (D.nrd γ.out.1.val) := by
      change (Classical.choice hsplit (quatMap (realEmb τ₀) γ.out.1.val)).det = _
      rw [algEquiv_det_eq_quatNrd']; simp [QuatAlg.nrd, quatNrd, quatMap]
    have him := UpperHalfPlane.im_smul_eq_div_normSq (D.toGL2Real τ₀ hsplit γ.out.1) y
    rw [hdet_eq, abs_of_pos hdet_γ_pos, Complex.normSq_eq_norm_sq] at him
    have hpow := congrArg (fun t : ℝ ↦ t ^ ((w.k τ₀ : ℝ) / 2)) him
    have hdn_pos : 0 < ‖UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) y‖ :=
      norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
    rw [div_eq_mul_inv (realEmb τ₀ (D.nrd γ.out.1.val) * y.im),
      Real.mul_rpow (mul_nonneg hdet_γ_pos.le y.im_pos.le) (inv_nonneg.mpr (sq_nonneg _)),
      Real.mul_rpow hdet_γ_pos.le y.im_pos.le, Real.inv_rpow (sq_nonneg _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdn_pos.le,
      show ((2 : ℕ) : ℝ) * ((w.k τ₀ : ℝ) / 2) = (w.k τ₀ : ℝ) by ring,
      ← Real.rpow_neg hdn_pos.le, ← Int.cast_natCast (w.k τ₀), ← Int.cast_neg,
      Real.rpow_intCast, Int.cast_natCast] at hpow
    rw [hpow]
    have h1 : (realEmb τ₀ (D.nrd γ.out.1.val)) ^ ((w.k τ₀ : ℝ) / 2) *
        (realEmb τ₀ (D.nrd γ.out.1.val)) ^ (-((w.k τ₀ : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hdet_γ_pos, add_neg_cancel, Real.rpow_zero]
    have h2 : y.im ^ ((w.k τ₀ : ℝ) / 2) * y.im ^ (-((w.k τ₀ : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add y.im_pos, add_neg_cancel, Real.rpow_zero]
    calc ‖UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) y‖ ^ (-(w.k τ₀ : ℤ))
        = (1 : ℝ) * 1 * ‖UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) y‖ ^ (-(w.k τ₀ : ℤ)) := by ring
      _ = ((realEmb τ₀ (D.nrd γ.out.1.val)) ^ ((w.k τ₀ : ℝ) / 2) *
            (realEmb τ₀ (D.nrd γ.out.1.val)) ^ (-((w.k τ₀ : ℝ) / 2))) *
            (y.im ^ ((w.k τ₀ : ℝ) / 2) * y.im ^ (-((w.k τ₀ : ℝ) / 2))) *
            ‖UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) y‖ ^ (-(w.k τ₀ : ℤ)) := by rw [h1, h2]
      _ = _ := by ring
  have hdet_comb : (realEmb τ₀ (D.nrd γ.out.1.val)) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
      (realEmb τ₀ (D.nrd γ.out.1.val)) ^ (-((w.k τ₀ : ℝ) / 2)) *
      (indefWeightScale D τ₀ w γ.out.1) ^ (1 / 2 : ℝ) =
      (finIdeleNorm (D.adelicNrd (D.diagEmb q₀.out.1))) ^ (((2 : ℝ) - (k₀ : ℝ)) / 2) := by
    have hnrd_other_pos (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : 0 < realEmb τ.1 (D.nrd γ.out.1.val) :=
      nrd_pos_of_ramInfPlace D τ.1 (hcurve.2 τ.1 τ.2) γ.out.1.ne_zero
    have hscale_eq : indefWeightScale D τ₀ w γ.out.1 =
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.out.1.val)) ^ (k₀ - 2) := by
      have hprod_zpow : ∀ s : Finset {τ : InfinitePlace F // τ ≠ τ₀},
          (∏ τ ∈ s, |realEmb τ.1 (D.nrd γ.out.1.val)| ^ ((2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2))) =
          (∏ τ ∈ s, realEmb τ.1 (D.nrd γ.out.1.val)) ^ (k₀ - 2) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert τ t hτ ih =>
          have hpow : (2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2) = k₀ - 2 := by linarith [hconst τ.1]
          rw [Finset.prod_insert hτ, Finset.prod_insert hτ, abs_of_pos (hnrd_other_pos τ), hpow, ih, mul_zpow]
      exact hprod_zpow Finset.univ
    have hfin_γ : finIdeleNorm (D.adelicNrd (D.diagEmb γ.out.1)) =
        finIdeleNorm (D.adelicNrd (D.diagEmb q₀.out.1)) := by
      rw [hγ_out, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul,
        map_mul, map_mul, finIdeleNorm_mul, finIdeleNorm_mul,
        finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K hcpt haK, mul_one]
      have hδ_nrd : finIdeleNorm (D.adelicNrd (D.diagEmb δ.out.1.1)) = 1 := by
        rw [show D.diagEmb δ.out.1.1 = q'' * u_δ * q''⁻¹ by rw [← hmul_δ]; group]
        simp only [map_mul, map_inv, finIdeleNorm_mul,
          finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K hcpt hu_δ]
        have hq_inv' : finIdeleNorm (D.adelicNrd q'')⁻¹ = (finIdeleNorm (D.adelicNrd q''))⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← finIdeleNorm_mul, inv_mul_cancel, finIdeleNorm_one]
        rw [hq_inv', mul_one]
        exact mul_inv_cancel₀ (finIdeleNorm_pos (D.adelicNrd q'')).ne'
      rw [hδ_nrd, mul_one]
    have hprod_fin := finIdeleNorm_diagEmb_mul_prod_realEmb D τ₀ hcurve γ.out
    have hprod_other_pos : 0 < ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.out.1.val) :=
      Finset.prod_pos fun τ _ ↦ hnrd_other_pos τ
    have hsplit_p : (∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.out.1.val)) =
        realEmb τ₀ (D.nrd γ.out.1.val) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.out.1.val) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
      congr 1; exact Finset.prod_subtype (Finset.univ.erase τ₀) (p := fun τ ↦ τ ≠ τ₀)
        (fun _ ↦ by simp) fun τ ↦ realEmb τ (D.nrd γ.out.1.val)
    rw [hsplit_p] at hprod_fin
    have hprod_inv : realEmb τ₀ (D.nrd γ.out.1.val) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.out.1.val) =
        (finIdeleNorm (D.adelicNrd (D.diagEmb γ.out.1)))⁻¹ := eq_inv_of_mul_eq_one_right hprod_fin
    have hpow_z : (realEmb τ₀ (D.nrd γ.out.1.val)) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
        (realEmb τ₀ (D.nrd γ.out.1.val)) ^ (-((w.k τ₀ : ℝ) / 2)) =
        (realEmb τ₀ (D.nrd γ.out.1.val)) ^ (((k₀ : ℝ) - 2) / 2) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hdet_γ_pos]
      congr 1
      have hkc : (2 : ℝ) * (w.detPow τ₀ : ℝ) + (w.k τ₀ : ℝ) = k₀ := by exact_mod_cast hconst τ₀
      push_cast; linarith
    rw [hpow_z, hscale_eq, ← Real.rpow_intCast, ← Real.rpow_mul hprod_other_pos.le]
    rw [show ((k₀ - 2 : ℤ) : ℝ) * (1 / 2 : ℝ) = ((k₀ : ℝ) - 2) / 2 by push_cast; ring,
      ← Real.mul_rpow hdet_γ_pos.le hprod_other_pos.le, hprod_inv,
      Real.inv_rpow (finIdeleNorm_pos _).le, ← Real.rpow_neg (finIdeleNorm_pos _).le, hfin_γ]
    congr 1; ring
  have hbg_smul : ‖bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • y)‖ *
      ((D.toGL2Real τ₀ hsplit γ.out.1) • y).im ^ ((w.k τ₀ : ℝ) / 2) * z.im ^ ((w.k τ₀ : ℝ) / 2) =
      ‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z)
          ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y)‖ *
        ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y).im ^ ((w.k τ₀ : ℝ) / 2) *
        ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) := by
    have hsmul_γ : (D.toGL2Real τ₀ hsplit γ.out.1) • y =
        (D.toGL2Real τ₀ hsplit q₀.out.1) • ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) := by
      have ha_sc : (D.toGL2Real τ₀ hsplit a.1.1) • y = y := by
        obtain ⟨a', ha', _, _⟩ := indefCenterUnitsIn_props D τ₀ K a.2 q''
        rw [ha', toGL2Real_centerUnits, UpperHalfPlane.glScalar_smul]
      rw [hγ_out, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_smul, mul_smul, ha_sc]
    rw [hsmul_γ]
    have hq₀_det : 0 < ((D.toGL2Real τ₀ hsplit q₀.out.1).det : ℝ) := toGL2Real_det_pos D τ₀ hsplit q₀.out.2
    have hz_eq : (D.toGL2Real τ₀ hsplit q₀.out.1) • ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z) = z :=
      smul_inv_smul _ _
    have h := norm_bergmanFactor1D_smul_mul_im (w.k τ₀) hq₀_det
      ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z) ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y)
    rw [hz_eq] at h
    linear_combination h
  have hbg_eq : ‖bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • y)‖ *
      ((D.toGL2Real τ₀ hsplit γ.out.1) • y).im ^ ((w.k τ₀ : ℝ) / 2) =
      ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) * z.im ^ (-((w.k τ₀ : ℝ) / 2)) *
        (‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z)
            ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y)‖ *
          ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y).im ^ ((w.k τ₀ : ℝ) / 2)) := by
    have hz_pos : 0 < z.im ^ ((w.k τ₀ : ℝ) / 2) := Real.rpow_pos_of_pos z.im_pos _
    rw [Real.rpow_neg z.im_pos.le]
    calc ‖bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • y)‖ *
          ((D.toGL2Real τ₀ hsplit γ.out.1) • y).im ^ ((w.k τ₀ : ℝ) / 2)
        = (‖bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • y)‖ *
            ((D.toGL2Real τ₀ hsplit γ.out.1) • y).im ^ ((w.k τ₀ : ℝ) / 2) * z.im ^ ((w.k τ₀ : ℝ) / 2)) *
            (z.im ^ ((w.k τ₀ : ℝ) / 2))⁻¹ := by field_simp [hz_pos.ne']
      _ = _ := by rw [hbg_smul]; ring
  dsimp only [poincareRawTerm]
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left hvec_bd (norm_nonneg _)).trans_eq ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _),
    Complex.norm_conj, norm_zpow]
  rw [Real.norm_of_nonneg hdet_γ_pos.le,
    Real.norm_of_nonneg (indefWeightScale_pos D τ₀ hcurve w γ.out.1).le, hφ_eq, hden_norm]
  calc (finIdeleNorm (D.adelicNrd q'') ^ (2 - k₀) *
          (‖φ (q'⁻¹ * D.diagEmb q₀.out.1 * q'')‖ *
            ‖(((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ *
            realEmb τ₀ (D.nrd γ.out.1.val) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
            (((D.toGL2Real τ₀ hsplit γ.out.1) • y).im ^ ((w.k τ₀ : ℝ) / 2) *
              realEmb τ₀ (D.nrd γ.out.1.val) ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (-((w.k τ₀ : ℝ) / 2))) *
            ‖bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • y)‖ *
            indefWeightScale D τ₀ w γ.out.1)) *
          (C_d * indefWeightScale D τ₀ w γ.out.1⁻¹ ^ (1 / 2 : ℝ))
      = C_d * finIdeleNorm (D.adelicNrd q'') ^ (2 - k₀) *
          ‖φ (q'⁻¹ * D.diagEmb q₀.out.1 * q'')‖ *
          ‖(((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ *
          (realEmb τ₀ (D.nrd γ.out.1.val) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
            realEmb τ₀ (D.nrd γ.out.1.val) ^ (-((w.k τ₀ : ℝ) / 2)) *
            (indefWeightScale D τ₀ w γ.out.1 * indefWeightScale D τ₀ w γ.out.1⁻¹ ^ (1 / 2 : ℝ))) *
          y.im ^ (-((w.k τ₀ : ℝ) / 2)) *
          (‖bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • y)‖ *
            ((D.toGL2Real τ₀ hsplit γ.out.1) • y).im ^ ((w.k τ₀ : ℝ) / 2)) := by ring
    _ = _ := by rw [hscale_half, hdet_comb, hbg_eq]; ring

def poincareBoundTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (k₀ : ℤ)
    (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ)
    (q' : D.QuatAdelic) (q'' : IndefDoubleCoset D τ₀ K) (z y : UpperHalfPlane)
    (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) (δ : indefProjGamma D τ₀ K q''.out) : ℝ :=
  indefWeightNormConst D τ₀ w * finIdeleNorm (D.adelicNrd q''.out) ^ (2 - k₀) *
    ‖φ (q'⁻¹ * D.diagEmb q₀.out.1 * q''.out)‖ *
    ‖(((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ *
    (finIdeleNorm (D.adelicNrd (D.diagEmb q₀.out.1))) ^ (((2 : ℝ) - (k₀ : ℝ)) / 2) *
    ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) *
    z.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (-((w.k τ₀ : ℝ) / 2)) *
    (‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z)
        ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y)‖ *
      ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y).im ^ ((w.k τ₀ : ℝ) / 2))

lemma poincareBoundTerm_nonneg (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (k₀ : ℤ)
    (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ)
    (q' : D.QuatAdelic) (q'' : IndefDoubleCoset D τ₀ K) (z y : UpperHalfPlane)
    (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) (δ : indefProjGamma D τ₀ K q''.out) :
    0 ≤ poincareBoundTerm D τ₀ hsplit w k₀ K φ q' q'' z y q₀ δ := by
  dsimp only [poincareBoundTerm]
  have h0 : 0 ≤ indefWeightNormConst D τ₀ w := (indefWeightNormConst_pos D τ₀ w).le
  have h1 : 0 ≤ finIdeleNorm (D.adelicNrd q''.out) := (finIdeleNorm_pos _).le
  have h2 : 0 ≤ finIdeleNorm (D.adelicNrd (D.diagEmb q₀.out.1)) := (finIdeleNorm_pos _).le
  have h3 : 0 ≤ ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z).im := (UpperHalfPlane.im_pos _).le
  have h4 : 0 ≤ z.im := z.im_pos.le
  have h5 : 0 ≤ y.im := y.im_pos.le
  have h6 : 0 ≤ ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y).im := (UpperHalfPlane.im_pos _).le
  positivity

lemma summable_poincareBoundTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' : D.QuatAdelic) (q'' : IndefDoubleCoset D τ₀ K) (z y : UpperHalfPlane) :
    Summable (fun p : (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) × indefProjGamma D τ₀ K q''.out ↦
      poincareBoundTerm D τ₀ hsplit w k₀ K φ q' q'' z y p.1 p.2) := by
  let _ := indefProjGammaAction D τ₀ hsplit K q''.out
  have hfin := finite_supp_coset_indef D τ₀ K hφ q' q''.out
  rw [summable_prod_of_nonneg (fun p ↦ poincareBoundTerm_nonneg D τ₀ hsplit w k₀ K φ q' q'' z y p.1 p.2)]
  refine ⟨fun q₀ ↦ ?_, summable_of_ne_finset_zero (s := hfin.toFinset) fun q₀ hq₀ ↦ ?_⟩
  · have hsum_q := sum_bergmanFactor1D_pGamma_bound D τ₀ hsplit hcurve hg K hopen hcpt q'' hw₀
      ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z) y
    have hsm (δ : indefProjGamma D τ₀ K q''.out) :
        ‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z)
            ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y)‖ *
          ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y).im ^ ((w.k τ₀ : ℝ) / 2) =
        ‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z) (δ • y)‖ *
          (δ • y).im ^ ((w.k τ₀ : ℝ) / 2) := by
      rw [(indefProjGamma_smul_val D τ₀ hsplit K q''.out δ y).1]
    simp_rw [poincareBoundTerm, hsm]
    exact hsum_q.mul_left _
  · have h0 : φ (q'⁻¹ * D.diagEmb q₀.out.1 * q''.out) = 0 := by
      simpa [Set.Finite.mem_toFinset] using hq₀
    simp [poincareBoundTerm, h0]

lemma poincare_summable (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' : D.QuatAdelic) (q'' : IndefDoubleCoset D τ₀ K) (z y : UpperHalfPlane)
    (α : IndefWeightIdx τ₀ w) :
    Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
      ‖poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out y‖ := by
  let e := plusGroupQuotEquiv D τ₀ K q''.out
  rw [← e.summable_iff]
  change Summable fun p ↦ ‖poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α (e p).out y‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (summable_poincareBoundTerm D τ₀ hsplit hcurve hg w hw₀ k₀ K hopen hcpt hφ q' q'' z y)
  exact poincareRawTerm_norm_le D τ₀ hsplit hcurve w k₀ hconst hw K hcpt hφ q' q''.out z α p.1 p.2 y

def poincareIndefComp (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (k₀ : ℤ)
    (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ) (q' : D.QuatAdelic)
    (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (q'' : IndefDoubleCoset D τ₀ K) (y : UpperHalfPlane) : IndefWeightSpace F τ₀ w :=
  ∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
    poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out y

lemma poincareIndefComp_slash (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' : D.QuatAdelic) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (q'' : IndefDoubleCoset D τ₀ K) (δ : D.plusGroup τ₀)
    (hδ : δ ∈ D.indefCosetStab τ₀ K q''.out) (y : UpperHalfPlane) :
    indefSlash D τ₀ hsplit w δ.1 (poincareIndefComp D τ₀ hsplit w k₀ K φ q' z α q'') y =
      D.indefWeightRep τ₀ w δ.1 (poincareIndefComp D τ₀ hsplit w k₀ K φ q' z α q'' y) := by
  let e : (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) ≃
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) :=
    Equiv.mulRight (QuotientGroup.mk δ)
  have hsum_smul : Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
      poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out ((D.toGL2Real τ₀ hsplit δ.1) • y) :=
    Summable.of_norm (poincare_summable D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hφ
      q' q'' z ((D.toGL2Real τ₀ hsplit δ.1) • y) α)
  have hsum_y : Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
      poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α (e γ).out y :=
    e.summable_iff.mpr (Summable.of_norm (poincare_summable D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hφ
      q' q'' z y α))
  have hterm (γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) :
      indefSlash D τ₀ hsplit w δ.1
          (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out v) y =
        D.indefWeightRep τ₀ w δ.1
          (poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α (e γ).out y) := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (D.indefCenterUnitsIn τ₀ K) (γ.out * δ)
    have he_eq : e γ = QuotientGroup.mk (γ.out * δ) := by
      change γ * QuotientGroup.mk δ = _
      conv_lhs => rw [← QuotientGroup.out_eq' γ]
      rfl
    have hout : (e γ).out = (γ.out * δ) * a.1 := by rw [he_eq]; exact ha
    rw [poincareRawTerm_mul_stab D τ₀ hsplit hcurve w k₀ hconst K hcpt hφ q' q''.out z α γ.out hδ y,
      hout, poincareRawTerm_mul_center D τ₀ hsplit hcurve w k₀ hconst K hcpt hZ hφ
        q' q''.out z α (γ.out * δ) a.2 y]
  have hL_cont : Continuous (D.indefWeightRep τ₀ w δ.1) := LinearMap.continuous_of_finiteDimensional _
  have hS_cont : Continuous fun v : IndefWeightSpace F τ₀ w ↦
      ((realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
        (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y) ^ (-(w.k τ₀ : ℤ))) • v :=
    continuous_const_smul _
  calc indefSlash D τ₀ hsplit w δ.1 (poincareIndefComp D τ₀ hsplit w k₀ K φ q' z α q'') y
      = ((realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
          (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y) ^ (-(w.k τ₀ : ℤ))) •
          ∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
            poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out ((D.toGL2Real τ₀ hsplit δ.1) • y) := rfl
    _ = ∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
          indefSlash D τ₀ hsplit w δ.1
            (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out v) y := by
        simpa only [indefSlash, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
          (hsum_smul.hasSum.map
            (((realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
              (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y) ^ (-(w.k τ₀ : ℤ))) •
              LinearMap.id (R := ℂ) (M := IndefWeightSpace F τ₀ w))
            hS_cont).tsum_eq.symm
    _ = ∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
          D.indefWeightRep τ₀ w δ.1
            (poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α (e γ).out y) :=
        tsum_congr hterm
    _ = D.indefWeightRep τ₀ w δ.1
          (∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
            poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α (e γ).out y) :=
        (hsum_y.hasSum.map (D.indefWeightRep τ₀ w δ.1) hL_cont).tsum_eq
    _ = _ := by
        rw [poincareIndefComp, e.tsum_eq (fun γ ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out y)]

end Lib.HilbertGalois
