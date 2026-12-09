module

public import Lib.HilbertGalois.Quaternion.IndefPeterssonCore
public import Lib.HilbertGalois.Quaternion.IndefPoincareHolo
public import Lib.HilbertGalois.Quaternion.IndefPoincarePairingAux
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma poincareIndefVec_pairing_coset (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' q'' : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) :
    ∫ y : UpperHalfPlane,
        peterssonIntegrandIndef D τ₀ w k₀
          (poincareIndefVec D τ₀ hsplit w k₀ K φ q'.out z α) f y q''.out
        ∂(indefQuotMeasure D τ₀ hsplit K q'') =
      ∑' q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out,
        φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) *
          indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb q₀.out.1 * q''.out)) := by
    let e := plusGroupQuotEquiv D τ₀ K q''.out
    let G := poincarePairingG D τ₀ hsplit w k₀ K φ q' q'' z α f
    have hG_eq (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out)
        (δ : indefProjGamma D τ₀ K q''.out) (y : UpperHalfPlane) :
        ((finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) : ℝ) : ℂ) *
          indefWeightInner D τ₀ w
            (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α (e (q₀, δ)).out y)
            (f y q''.out) * (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) =
          G q₀ ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) := by
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (D.indefCenterUnitsIn τ₀ K) (q₀.out * δ.out.1)
      have he_eq : (e (q₀, δ)).out = (q₀.out * δ.out.1) * a.1 := ha
      rw [he_eq, poincareRawTerm_mul_center D τ₀ hsplit hcurve w k₀ hconst K hcpt hZ hφ
        q'.out q''.out z α (q₀.out * δ.out.1) a.2 y]
      have hslash_p := poincareRawTerm_mul_stab D τ₀ hsplit hcurve w k₀ hconst K hcpt hφ
        q'.out q''.out z α q₀.out δ.out.2 y
      have hterm_eq : poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α (q₀.out * δ.out.1) y =
          D.indefWeightRep τ₀ w δ.out.1.1⁻¹
            (indefSlash D τ₀ hsplit w δ.out.1.1
              (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out v) y) := by
        rw [hslash_p, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        rfl
      obtain ⟨u_δ, hu_δ, hconj_δ⟩ := δ.out.2
      have hmul_δ : D.diagEmb δ.out.1.1 * q''.out = q''.out * u_δ := by
        have h1 : q''.out * u_δ * q''.out⁻¹ = D.diagEmb δ.out.1.1 := hconj_δ
        rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
      have hf_slash : D.indefWeightRep τ₀ w δ.out.1.1 (f y q''.out) =
          indefSlash D τ₀ hsplit w δ.out.1.1 (fun v ↦ f v q''.out) y := by
        have h1 := hf.1 δ.out.1.1 δ.out.1.2 q''.out y
        have h2 : (fun v ↦ f v (D.diagEmb δ.out.1.1 * q''.out)) = fun v ↦ f v q''.out :=
          funext fun v ↦ by rw [hmul_δ, hf.2.1 u_δ hu_δ]
        rw [h2] at h1
        exact h1.symm
      have hinner_rep : indefWeightInner D τ₀ w
            (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α (q₀.out * δ.out.1) y)
            (f y q''.out) =
          (indefWeightScale D τ₀ w δ.out.1.1⁻¹ : ℂ) *
            indefWeightInner D τ₀ w
              (indefSlash D τ₀ hsplit w δ.out.1.1
                (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out v) y)
              (indefSlash D τ₀ hsplit w δ.out.1.1 (fun v ↦ f v q''.out) y) := by
        rw [hterm_eq, ← hf_slash]
        have hrep := indefWeightInner_rep D τ₀ hcurve w hw δ.out.1.1
          (D.indefWeightRep τ₀ w δ.out.1.1⁻¹ (indefSlash D τ₀ hsplit w δ.out.1.1
            (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out v) y))
          (f y q''.out)
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at hrep
        have h1_apply : (1 : IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w)
            (indefSlash D τ₀ hsplit w δ.out.1.1
              (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out v) y) =
            indefSlash D τ₀ hsplit w δ.out.1.1
              (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out v) y := rfl
        rw [h1_apply] at hrep
        have hinv := indefWeightScale_inv_mul D τ₀ w δ.out.1.1
        calc _ = (indefWeightScale D τ₀ w δ.out.1.1⁻¹ : ℂ) *
                ((indefWeightScale D τ₀ w δ.out.1.1 : ℂ) * _) := by
              rw [← mul_assoc, ← Complex.ofReal_mul, hinv, Complex.ofReal_one, one_mul]
          _ = _ := by rw [← hrep]
      have hdet_pos : 0 < realEmb τ₀ (D.nrd δ.out.1.1.val) := δ.out.1.2
      have hdet_ne : (realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hdet_pos.ne'
      have hdet_eq : ((D.toGL2Real τ₀ hsplit δ.out.1.1).det : ℝ) = realEmb τ₀ (D.nrd δ.out.1.1.val) := by
        change (Classical.choice hsplit (quatMap (realEmb τ₀) δ.out.1.1.val)).det = _
        rw [algEquiv_det_eq_quatNrd']; simp [QuatAlg.nrd, quatNrd, quatMap]
      have him_eq : ((((D.toGL2Real τ₀ hsplit δ.out.1.1) • y).im : ℝ) ^ (w.k τ₀ : ℕ) : ℂ) =
          (realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (w.k τ₀ : ℕ) *
            ((Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y) : ℂ) ^ (w.k τ₀))⁻¹ *
            (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
        rw [UpperHalfPlane.im_smul_eq_div_normSq, hdet_eq, abs_of_pos hdet_pos]
        push_cast; rw [div_pow, mul_pow, div_eq_mul_inv]; ring
      have hprod_other : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd δ.out.1.1.val) =
          (realEmb τ₀ (D.nrd δ.out.1.1.val))⁻¹ := by
        have h1 := indefCosetStab_nrd_prod_eq_one D τ₀ hcurve K hcpt δ.out.2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)] at h1
        have hsub : ∏ τ ∈ Finset.univ.erase τ₀, realEmb τ (D.nrd δ.out.1.1.val) =
            ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd δ.out.1.1.val) :=
          Finset.prod_subtype (Finset.univ.erase τ₀) (p := fun τ ↦ τ ≠ τ₀)
            (fun _ ↦ by simp) fun τ ↦ realEmb τ (D.nrd δ.out.1.1.val)
        rw [hsub] at h1
        exact eq_inv_of_mul_eq_one_right h1
      have hscale_inv : (indefWeightScale D τ₀ w δ.out.1.1⁻¹ : ℝ) =
          (realEmb τ₀ (D.nrd δ.out.1.1.val)) ^ (k₀ - 2) := by
        have hinv := eq_inv_of_mul_eq_one_left (indefWeightScale_inv_mul D τ₀ w δ.out.1.1)
        have hpos_τ (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : 0 < realEmb τ.1 (D.nrd δ.out.1.1.val) :=
          nrd_pos_of_ramInfPlace D τ.1 (hcurve.2 τ.1 τ.2) δ.out.1.1.ne_zero
        have hscale_δ : indefWeightScale D τ₀ w δ.out.1.1 =
            (realEmb τ₀ (D.nrd δ.out.1.1.val)) ^ (2 - k₀) := by
          have hprod_zpow : ∀ s : Finset {τ : InfinitePlace F // τ ≠ τ₀},
              (∏ τ ∈ s, |realEmb τ.1 (D.nrd δ.out.1.1.val)| ^ ((2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2))) =
              (∏ τ ∈ s, realEmb τ.1 (D.nrd δ.out.1.1.val)) ^ (k₀ - 2) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert τ t hτ ih =>
              have hpow : (2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2) = k₀ - 2 := by linarith [hconst τ.1]
              rw [Finset.prod_insert hτ, Finset.prod_insert hτ, abs_of_pos (hpos_τ τ), hpow, ih, mul_zpow]
          simp only [indefWeightScale]
          rw [hprod_zpow Finset.univ, hprod_other, inv_zpow, ← zpow_neg]
          congr 1; ring
        rw [hinv, hscale_δ, ← zpow_neg]; congr 1; ring
      have hslash_inner : indefWeightInner D τ₀ w
            (indefSlash D τ₀ hsplit w δ.out.1.1
              (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out v) y)
            (indefSlash D τ₀ hsplit w δ.out.1.1 (fun v ↦ f v q''.out) y) =
          ((realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (2 - 2 * w.detPow τ₀)) *
            ((Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y) : ℂ) ^ (w.k τ₀))⁻¹ *
            indefWeightInner D τ₀ w
              (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y))
              (f ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) q''.out) := by
        simp only [indefSlash, indefWeightInner, Pi.smul_apply, smul_eq_mul, map_mul,
          Complex.conj_ofReal, map_zpow₀, zpow_neg, zpow_natCast]
        have hc1 : ((realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (1 - w.detPow τ₀)) ^ 2 =
            (realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (2 - 2 * w.detPow τ₀) := by
          rw [sq, ← zpow_add₀ hdet_ne]; congr 1; ring
        have hc2 : (conj (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y ^ w.k τ₀)⁻¹) *
            ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y ^ w.k τ₀)⁻¹) =
            ((Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y) : ℂ) ^ (w.k τ₀))⁻¹ := by
          rw [map_inv₀, ← mul_inv_rev, map_pow, ← mul_pow, Complex.mul_conj]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        calc _ = ((realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (1 - w.detPow τ₀)) ^ 2 *
              (conj (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y ^ w.k τ₀)⁻¹ *
                (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y ^ w.k τ₀)⁻¹) *
              ((indefWeightDiag D τ₀ w idx : ℂ) *
                conj (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out
                  ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) idx) *
                f ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) q''.out idx) := by ring
          _ = _ := by rw [hc1, hc2]
      dsimp only [G, poincarePairingG]
      rw [hinner_rep, hscale_inv, hslash_inner, him_eq]
      simp only [Complex.ofReal_zpow]
      have hdet_canc : (realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (k₀ - 2) *
          (realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (2 - 2 * w.detPow τ₀) =
          (realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (w.k τ₀ : ℕ) := by
        rw [← zpow_add₀ hdet_ne, ← zpow_natCast]
        congr 1; linarith [hconst τ₀]
      calc ((finIdeleNorm (D.adelicNrd q''.out) : ℂ) ^ (k₀ - 2)) *
            ((realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (k₀ - 2) *
              ((realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (2 - 2 * w.detPow τ₀) *
                ((Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y) : ℂ) ^ (w.k τ₀))⁻¹ *
                indefWeightInner D τ₀ w
                  (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out
                    ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y))
                  (f ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) q''.out))) *
            ((y.im : ℂ) ^ (w.k τ₀ : ℕ))
          = ((finIdeleNorm (D.adelicNrd q''.out) : ℂ) ^ (k₀ - 2)) *
              indefWeightInner D τ₀ w
                (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out
                  ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y))
                (f ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) q''.out) *
              (((realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (k₀ - 2) *
                  (realEmb τ₀ (D.nrd δ.out.1.1.val) : ℂ) ^ (2 - 2 * w.detPow τ₀)) *
                ((Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.out.1.1) y) : ℂ) ^ (w.k τ₀))⁻¹ *
                ((y.im : ℂ) ^ (w.k τ₀ : ℕ))) := by ring
        _ = _ := by rw [hdet_canc]
    have hG_int (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) :
        Integrable (G q₀) volume :=
      poincarePairingG_integrable D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q' q'' z α hf q₀
    have hfin := finite_supp_coset_indef D τ₀ K hφ q'.out q''.out
    let S_q := hfin.toFinset
    have hpetersson_eq (y : UpperHalfPlane) :
        peterssonIntegrandIndef D τ₀ w k₀
            (poincareIndefVec D τ₀ hsplit w k₀ K φ q'.out z α) f y q''.out =
          ∑ q₀ ∈ S_q, ∑' δ : indefProjGamma D τ₀ K q''.out,
            G q₀ ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) := by
      have hsumm_raw : Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
          poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y :=
        Summable.of_norm (poincare_summable D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hφ
          q'.out q'' z y α)
      have hsumm_term : Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
          ((finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) : ℝ) : ℂ) *
            indefWeightInner D τ₀ w
              (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y)
              (f y q''.out) * (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
        refine Summable.of_norm ?_
        let D_sum : ℝ := ∑ idx : IndefWeightIdx τ₀ w, indefWeightDiag D τ₀ w idx
        let K_y : ℝ := finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) * D_sum * ‖f y q''.out‖ * y.im ^ (w.k τ₀)
        refine ((poincare_summable D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hφ
            q'.out q'' z y α).mul_left K_y).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun γ ↦ ?_
        have hinner_bd : ‖indefWeightInner D τ₀ w
              (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y) (f y q''.out)‖ ≤
            D_sum * (‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y‖ * ‖f y q''.out‖) := by
          calc ‖∑ idx, (indefWeightDiag D τ₀ w idx : ℂ) *
                conj (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y idx) *
                  f y q''.out idx‖
              ≤ ∑ idx, ‖(indefWeightDiag D τ₀ w idx : ℂ) *
                  conj (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y idx) *
                  f y q''.out idx‖ := norm_sum_le _ _
            _ ≤ ∑ idx, indefWeightDiag D τ₀ w idx *
                  (‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y‖ * ‖f y q''.out‖) :=
                Finset.sum_le_sum fun idx _ ↦ by
                  rw [norm_mul, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (indefWeightDiag_pos D τ₀ w idx).le, Complex.norm_conj, mul_assoc]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm _ idx) (norm_le_pi_norm _ idx)
                    (norm_nonneg _) (norm_nonneg _)) (indefWeightDiag_pos D τ₀ w idx).le
            _ = D_sum * (‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y‖ * ‖f y q''.out‖) :=
                (Finset.sum_mul _ _ _).symm
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _),
          norm_pow, Real.norm_of_nonneg y.im_pos.le]
        calc _ ≤ finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) *
                (D_sum * (‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y‖ * ‖f y q''.out‖)) *
                y.im ^ (w.k τ₀) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner_bd
                (zpow_nonneg (finIdeleNorm_pos _).le _)) (pow_nonneg y.im_pos.le _)
          _ = K_y * ‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y‖ := by
              dsimp [K_y]; ring
      have hsumm_prod : Summable (fun p : (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) ×
            indefProjGamma D τ₀ K q''.out ↦
          G p.1 ((D.toGL2Real τ₀ hsplit p.2.out.1.1) • y)) :=
        (e.summable_iff.mpr hsumm_term).congr fun p ↦ hG_eq p.1 p.2 y
      calc peterssonIntegrandIndef D τ₀ w k₀
              (poincareIndefVec D τ₀ hsplit w k₀ K φ q'.out z α) f y q''.out
          = ((finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) : ℝ) : ℂ) *
              (∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
                indefWeightInner D τ₀ w
                  (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y)
                  (f y q''.out)) * (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
            rw [peterssonIntegrandIndef,
              poincareIndefVec_eval D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q'.out z α q'' y,
              poincareIndefComp, indefWeightInner_tsum_left D τ₀ w _ hsumm_raw]
        _ = ∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
              ((finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) : ℝ) : ℂ) *
                indefWeightInner D τ₀ w
                  (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α γ.out y)
                  (f y q''.out) * (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
            rw [← tsum_mul_left, ← tsum_mul_right]
        _ = ∑' p : (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) ×
              indefProjGamma D τ₀ K q''.out,
              G p.1 ((D.toGL2Real τ₀ hsplit p.2.out.1.1) • y) := by
            rw [← e.tsum_eq]; exact tsum_congr fun p ↦ hG_eq p.1 p.2 y
        _ = ∑' q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out,
              ∑' δ : indefProjGamma D τ₀ K q''.out, G q₀ ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) :=
            hsumm_prod.tsum_prod' fun q₀ ↦ hsumm_prod.comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
        _ = ∑ q₀ ∈ S_q, ∑' δ : indefProjGamma D τ₀ K q''.out,
              G q₀ ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y) := by
            refine tsum_eq_sum fun q₀ hq₀ ↦ ?_
            have h0 : φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) = 0 := by
              simpa [S_q, Set.Finite.mem_toFinset] using hq₀
            simp [G, poincarePairingG, poincareRawTerm, h0, indefWeightInner]
    have hreprod (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) :
        ∫ y : UpperHalfPlane, G q₀ y ∂volume =
          φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) *
            indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb q₀.out.1 * q''.out)) :=
      poincarePairingG_reprod D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt q' q'' z α φ hf q₀
    rw [integral_congr_ae (ae_of_all _ hpetersson_eq),
      integral_finsetSum _ fun q₀ _ ↦ (orbitMeasure_unfold_uhp D τ₀ hsplit hcurve hg K hopen hcpt q'' (hG_int q₀)).1]
    calc ∑ q₀ ∈ S_q, ∫ y : UpperHalfPlane,
            (∑' δ : indefProjGamma D τ₀ K q''.out, G q₀ ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y))
            ∂(indefQuotMeasure D τ₀ hsplit K q'')
        = ∑ q₀ ∈ S_q, ∫ y : UpperHalfPlane, G q₀ y ∂volume := by
          refine Finset.sum_congr rfl fun q₀ _ ↦
            (orbitMeasure_unfold_uhp D τ₀ hsplit hcurve hg K hopen hcpt q'' (hG_int q₀)).2.2
      _ = ∑ q₀ ∈ S_q, φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) *
            indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb q₀.out.1 * q''.out)) := by
          refine Finset.sum_congr rfl fun q₀ _ ↦ hreprod q₀
      _ = ∑' q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out,
            φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) *
              indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb q₀.out.1 * q''.out)) := by
          refine (tsum_eq_sum fun q₀ hq₀ ↦ ?_).symm
          have h0 : φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) = 0 := by
            simpa [S_q, Set.Finite.mem_toFinset] using hq₀
          simp [h0]

lemma poincareIndefVec_pairing (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) :
    indefPetersson D τ₀ hsplit w k₀ K
        ⟨poincareIndefVec D τ₀ hsplit w k₀ K φ q'.out z α,
          poincareIndefVec_mem D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q'.out z α⟩
        ⟨f, hf⟩ =
      indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (indefConvOp D τ₀ w K φ f z q'.out) := by
  have : Finite (IndefDoubleCoset D τ₀ K) := finite_indefDoubleCoset D τ₀ hcurve hg K hopen
  let _ : Fintype (IndefDoubleCoset D τ₀ K) := Fintype.ofFinite _
  have hinner_conv : indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (indefConvOp D τ₀ w K φ f z q'.out) =
      ∑' q : D.QuatAdelic ⧸ K,
        φ q.out * indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (q'.out * q.out)) := by
    rw [indefConvOp, tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
        simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq],
      tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
        simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]]
    simp only [indefWeightInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
  let leftMul : (D.QuatAdelic ⧸ K) ≃ (D.QuatAdelic ⧸ K) :=
    { toFun := Quotient.lift (fun g ↦ QuotientGroup.mk (q'.out * g)) fun _ _ h ↦
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
      invFun := Quotient.lift (fun g ↦ QuotientGroup.mk (q'.out⁻¹ * g)) fun _ _ h ↦
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
      left_inv := fun r ↦ QuotientGroup.induction_on r fun g ↦ by change QuotientGroup.mk (q'.out⁻¹ * (q'.out * g)) = _; simp
      right_inv := fun r ↦ QuotientGroup.induction_on r fun g ↦ by change QuotientGroup.mk (q'.out * (q'.out⁻¹ * g)) = _; simp }
  let e_all := leftMul.trans (doubleCosetEquivIndef D τ₀ K)
  have he_term (p : Σ q'' : IndefDoubleCoset D τ₀ K, D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) :
      φ (e_all.symm p).out * indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (q'.out * (e_all.symm p).out)) =
        φ (q'.out⁻¹ * D.diagEmb p.2.out.1 * p.1.out) *
          indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb p.2.out.1 * p.1.out)) := by
    let r := e_all.symm p
    have hr_mk : QuotientGroup.mk (s := K) (q'.out * r.out) =
        QuotientGroup.mk (s := K) (D.diagEmb p.2.out.1 * p.1.out) := by
      have h1 : leftMul r = (doubleCosetEquivIndef D τ₀ K).symm p :=
        leftMul.apply_symm_apply ((doubleCosetEquivIndef D τ₀ K).symm p)
      rwa [← QuotientGroup.out_eq' r] at h1
    let u := (q'.out * r.out)⁻¹ * (D.diagEmb p.2.out.1 * p.1.out)
    have hk : u ∈ K := QuotientGroup.eq.mp hr_mk
    have hk_eq : D.diagEmb p.2.out.1 * p.1.out = q'.out * r.out * u := by dsimp only [u]; group
    have hq_eq : q'.out⁻¹ * D.diagEmb p.2.out.1 * p.1.out = r.out * u := by rw [mul_assoc q'.out⁻¹, hk_eq]; group
    rw [hq_eq, hφ.2.1 u hk, hk_eq, hf.2.1 u hk]
  rw [indefPetersson, tsum_fintype]
  simp_rw [poincareIndefVec_pairing_coset D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q' _ z α hf]
  let S_fib (q'' : IndefDoubleCoset D τ₀ K) := (finite_supp_coset_indef D τ₀ K hφ q'.out q''.out).toFinset
  have hfib_zero (q'' : IndefDoubleCoset D τ₀ K) (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out)
      (hq₀ : q₀ ∉ S_fib q'') :
      φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) *
        indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb q₀.out.1 * q''.out)) = 0 := by
    rw [show φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) = 0 by simpa [S_fib, Set.Finite.mem_toFinset] using hq₀, zero_mul]
  let G_p (p : Σ q'' : IndefDoubleCoset D τ₀ K, D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) : ℂ :=
    φ (q'.out⁻¹ * D.diagEmb p.2.out.1 * p.1.out) *
      indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb p.2.out.1 * p.1.out))
  calc ∑ q'' : IndefDoubleCoset D τ₀ K, ∑' q₀, G_p ⟨q'', q₀⟩
      = ∑ q'' : IndefDoubleCoset D τ₀ K, ∑ q₀ ∈ S_fib q'', G_p ⟨q'', q₀⟩ :=
        Finset.sum_congr rfl fun q'' _ ↦ tsum_eq_sum (hfib_zero q'')
    _ = ∑ p ∈ Finset.univ.sigma S_fib, G_p p := (Finset.sum_sigma Finset.univ S_fib G_p).symm
    _ = ∑' p, G_p p := (tsum_eq_sum fun p hp ↦ hfib_zero p.1 p.2 fun h ↦ hp (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, h⟩)).symm
    _ = ∑' p, φ (e_all.symm p).out * indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (q'.out * (e_all.symm p).out)) :=
        tsum_congr fun p ↦ (he_term p).symm
    _ = ∑' q : D.QuatAdelic ⧸ K, φ q.out * indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (q'.out * q.out)) :=
        Equiv.tsum_eq e_all.symm (fun q : D.QuatAdelic ⧸ K ↦
          φ q.out * indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (q'.out * q.out)))
    _ = _ := hinner_conv.symm

end Lib.HilbertGalois
