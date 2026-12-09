module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeOrbitInv
public import Lib.HilbertGalois.Carayol.CarayolGPrimeStepInv
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Lib.HilbertGalois.Carayol.CarayolGPrimeDatumAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeSplitHecke
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceAux
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Mathlib.Algebra.Order.Star.Real

/-!
# Auxiliary Lemmas for `G'` Hecke/Bergman–Woods Hole Trace Match

Provides:
1. `carayol_gPrime_similActUHP_fixed_classify` & `isEllipticGPrimeConjOrbit_inv`.
2. `SplitGenIdxG'` / `WordIdxG'` finiteness, `wordSumKernelG'_fst_eq_univ`, and
   `wordSumKernelG'_snd_one_eq_one`.
3. `gPrime_split_right_balanced` & `gPrime_utShift_op_span` (`isDual`-uniform `A_full` action).
4. `gPrimeHeckeWeight_pos_support_of_exists`, `powKernelG'_pos_zero_or_one`,
   `powKernelG'_pos_of_ne_zero`, and `gPrime_stepTop_factor_I_pk`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section OrbitClassification

lemma carayol_gPrime_similActUHP_fixed_classify {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} {c : G'CurveComponents D d K}
    {o : G'ConjOrbit D K c.out} {z₀ : UpperHalfPlane}
    (hz₀ : carayolSimilActUHP τ₀ hsplit o.out z₀ = z₀) :
    let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2
    let d₀ : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
    (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0 ∨ IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o := by
  intro h90 d₀
  let M := D.toGL2Real τ₀ hsplit d₀.1
  by_cases hlt : M.val.discr < 0
  · exact Or.inr hlt
  · left
    have hM_det : 0 < M.det.val := by rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2]; exact d₀.2
    have hfix : M • z₀ = z₀ := by simpa [M, d₀, h90, carayolSimilActUHP] using hz₀
    have hcoe : (↑(M • z₀) : ℂ) = (z₀ : ℂ) := congrArg UpperHalfPlane.coe hfix
    rw [UpperHalfPlane.coe_smul_of_det_pos hM_det] at hcoe
    have hden : UpperHalfPlane.denom M z₀ ≠ 0 := UpperHalfPlane.denom_ne_zero M z₀
    have hcross : (M.val 0 0 : ℂ) * (z₀ : ℂ) + (M.val 0 1 : ℂ) =
        (z₀ : ℂ) * ((M.val 1 0 : ℂ) * (z₀ : ℂ) + (M.val 1 1 : ℂ)) := by
      have hc := (eq_div_iff hden).mp hcoe.symm
      rw [UpperHalfPlane.num, UpperHalfPlane.denom] at hc
      simpa using hc.symm
    by_cases hc0 : M.val 1 0 = 0
    · have him := congrArg Complex.im hcross
      simp only [hc0, Complex.ofReal_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, add_zero] at him
      have him_ne : (z₀ : ℂ).im ≠ 0 := z₀.im_ne_zero
      have hda : M.val 1 1 = M.val 0 0 :=
        (mul_right_cancel₀ him_ne (by linarith)).symm
      have hre := congrArg Complex.re hcross
      simp only [hc0, Complex.ofReal_zero, zero_mul, zero_add, hda, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im] at hre
      have hb0 : M.val 0 1 = 0 := by linarith
      rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hda, hc0, hb0]
      ring
    · let w : ℂ := 2 * (M.val 1 0 : ℂ) * (z₀ : ℂ) + ((M.val 1 1 - M.val 0 0 : ℝ) : ℂ)
      have hw_sq : w ^ 2 = (M.val.discr : ℂ) := by
        have hsub : (M.val 1 0 : ℂ) * (z₀ : ℂ) ^ 2 +
            ((M.val 1 1 - M.val 0 0 : ℝ) : ℂ) * (z₀ : ℂ) = (M.val 0 1 : ℂ) := by
          push_cast; linear_combination -hcross
        calc w ^ 2 = 4 * (M.val 1 0 : ℂ) *
              ((M.val 1 0 : ℂ) * (z₀ : ℂ) ^ 2 + ((M.val 1 1 - M.val 0 0 : ℝ) : ℂ) * (z₀ : ℂ)) +
              ((M.val 1 1 - M.val 0 0 : ℝ) : ℂ) ^ 2 := by dsimp only [w]; ring
          _ = 4 * (M.val 1 0 : ℂ) * (M.val 0 1 : ℂ) + ((M.val 1 1 - M.val 0 0 : ℝ) : ℂ) ^ 2 := by
              rw [hsub]
          _ = (M.val.discr : ℂ) := by
              rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
              push_cast; ring
      have hw_im : w.im ≠ 0 := by
        have him : w.im = 2 * M.val 1 0 * z₀.im := by simp [w, mul_assoc]
        rw [him]; exact mul_ne_zero (mul_ne_zero two_ne_zero hc0) z₀.im_ne_zero
      have hsq_im : (w ^ 2).im = 0 := by rw [hw_sq]; simp
      rw [sq, Complex.mul_im] at hsq_im
      have hw_re : w.re = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hw_im
      have hw_re_sq : (w ^ 2).re = -(w.im ^ 2) := by rw [sq, Complex.mul_re, hw_re]; ring
      have hdisc_neg : M.val.discr < 0 := by
        rw [← Complex.ofReal_re M.val.discr, ← hw_sq, hw_re_sq]
        exact neg_lt_zero.mpr (sq_pos_of_ne_zero hw_im)
      exact False.elim (hlt hdisc_neg)

lemma isEllipticGPrimeConjOrbit_inv {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} {c : G'CurveComponents D d K}
    {o : G'ConjOrbit D K c.out} (hEll : IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o) :
    IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out (gPrimeConjOrbitInv D K c.out o) := by
  let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2
  let d₀ : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
  let e₀ := h90.choose_spec.choose
  have hinv_eq := gPrime_ratPos_inv_hilbert90 (γ := o.out) h90.choose_spec.choose_spec.2
  have hell_d : (D.toGL2Real τ₀ hsplit d₀.1⁻¹).IsElliptic := by
    rw [map_inv]
    exact isElliptic_inv (by rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2]; exact d₀.2) hEll
  have hmk : Quotient.mk (MulAction.orbitRel (G'ConjAct D K c.out) (carayolSimilRatPos D d)) o.out⁻¹ =
      gPrimeConjOrbitInv D K c.out o := by
    have h1 : ∀ γ : carayolSimilRatPos D d, gPrimeConjOrbitInv D K c.out
        (Quotient.mk (MulAction.orbitRel (G'ConjAct D K c.out) (carayolSimilRatPos D d)) γ) =
        Quotient.mk (MulAction.orbitRel (G'ConjAct D K c.out) (carayolSimilRatPos D d)) γ⁻¹ := fun _ ↦ rfl
    conv_rhs => rw [← Quotient.out_eq o, h1]
  exact isElliptic_of_conj_gPrime D τ₀ hsplit K c (gPrimeConjOrbitInv D K c.out o) hmk
    (d₀ := ⟨d₀.1⁻¹, plusGroup_inv_det_pos hsplit d₀⟩) (e₀ := e₀⁻¹) hinv_eq hell_d

end OrbitClassification

section StepEvalAndFactor

instance instFiniteSplitGenIdxG' {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S) (s : σ) :
    Finite (SplitGenIdxG' gen s) := by
  dsimp only [SplitGenIdxG']
  split_ifs <;> infer_instance

instance instFiniteWordIdxG' {σ : Type} {I₀ : σ → Type} [∀ s, Finite (I₀ s)] :
    ∀ L : List σ, Finite (WordIdxG' I₀ L)
  | [] => by dsimp only [WordIdxG']; infer_instance
  | s :: L => by
    have := instFiniteWordIdxG' (I₀ := I₀) L
    dsimp only [WordIdxG']; infer_instance

private lemma mem_gPrimeSplitGenFinset {C : Type} [Fintype C] :
    ∀ (b : Bool) (i : if b then C else Unit), i ∈ condCosetFinset b
  | true, i => @Finset.mem_univ C _ i
  | false, () => Finset.mem_singleton_self ()

lemma wordSumKernelG'_mem {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S) (a : ∀ s, SplitGenIdxG' gen s → ℂ)
    (h : ∀ s, SplitGenIdxG' gen s → carayolSimilAdelic D d)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))] :
    ∀ (L : List σ) (p : WordIdxG' (SplitGenIdxG' gen) L),
      p ∈ (wordSumKernelG' (gPrimeSplitGenFinset gen) a h L).1
  | [], () => Finset.mem_singleton_self ()
  | s :: L, (i, p) => Finset.mem_product.mpr
      ⟨mem_gPrimeSplitGenFinset (gen s).isT i, wordSumKernelG'_mem gen a h L p⟩

lemma wordSumKernelG'_snd_one_eq_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s))
    (h : ∀ s, I₀ s → carayolSimilAdelic D d) :
    ∀ (L : List σ) (p : WordIdxG' I₀ L),
      (wordSumKernelG' I (fun _ _ ↦ (1 : ℂ)) h L).2.1 p = 1
  | [], _ => rfl
  | s :: L, (i, p) => by
    dsimp only [wordSumKernelG']
    rw [one_mul, wordSumKernelG'_snd_one_eq_one I h L p]

lemma gPrime_split_right_balanced {D : QuatAlg F} {K K_base : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {a_T a_S : New.FinPlace F → ℂ} {σ : Type} (isDual : Bool)
    (w₁ : New.FinPlace (cmCompositum F d)) (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      χ e_u = 1 ∧ q_u ∈ K_base ∧ Valued.v (e_u.val w₁ - 1) < 1)
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (hmax_gen : ∀ s, IsMaximalCompactAt D K_base ((gen s).w.below F) (gen s).φ_v)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (tw : σ → ℂ) [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (s : σ) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    IsHeckeRightBalancedG' K' (gPrimeSplitGenFinset gen s) (gPrimeSplitGenCoeff gen tw s)
      (gPrimeSplitGenElem isDual gen c_s s) := by
  intro K'
  refine isHeckeRightBalancedG'_cond K' (tw s) _ _ (gen s).isT (fun _ ↦ ?_) (fun _ ↦ ?_)
  · have hcs_fac : (if isDual then (c_s s)⁻¹ else c_s s).1 =
        Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom
          (if isDual then (e_c s)⁻¹ else e_c s) := by
      cases isDual
      · exact hc_fac s
      · simp only [↓reduceIte, Subgroup.coe_inv, hc_fac s, map_inv]
    refine isHeckeRightBalancedG'_mul_central (carayolCMIncl_central hcs_fac) ?_
    have hbT := isHeckeRightBalancedG'_splitT w₁ φ₁ (gen s).w (gen s).hstar (gen s).hne_v₁ (gen s).φ_v
      (fun u hu ↦ let ⟨e_u, q_u, _, hu_eq, _, hq_K, _⟩ := hK₀_compat u hu
        ⟨e_u, q_u, hu_eq, (hmax_gen s).2 q_u hq_K⟩)
      (hK₀_split s)
    cases isDual
    · exact hbT
    · exact isHeckeRightBalancedG'_mul_central
        (carayolSimilS_inv_comm (gen s).w (gen s).hstar (gen s).φ_v) hbT
  · have hcs_sq_fac : ((if isDual then (c_s s)⁻¹ else c_s s) ^ 2).1 =
        Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom
          ((if isDual then (e_c s)⁻¹ else e_c s) ^ 2) := by
      cases isDual
      · simp only [Bool.false_eq_true, ↓reduceIte, Subgroup.coe_pow, hc_fac s, map_pow]
      · simp only [↓reduceIte, Subgroup.coe_pow, Subgroup.coe_inv, hc_fac s, map_inv, map_pow]
    refine isHeckeRightBalancedG'_mul_central (carayolCMIncl_central hcs_sq_fac) ?_
    cases isDual
    · exact isHeckeRightBalancedG'_splitS K' (gen s).w (gen s).hstar (gen s).φ_v
    · exact isHeckeRightBalancedG'_splitS_inv K' (gen s).w (gen s).hstar (gen s).φ_v

lemma gPrime_utShift_op_span {D : QuatAlg F} {τ₀ : InfinitePlace F} {w_base : QuatWeight F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ_ext : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (K₀ : Subgroup (carayolSimilAdelic D d)) (isDual : Bool) (M_det : ℤ)
    [Fintype (DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilUtElem w₁ φ₁ isDual))]
    (f : IndefQuatFn D τ₀ w_base)
    (hf_omega : ∀ (c : (New.𝔸f F)ˣ) z g, f z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f z g) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let c_Ut := carayolUtShift D (w₁.below F) d
    let c_Ut_s := if isDual then c_Ut⁻¹ else c_Ut
    let e_exp := if isDual then M_det else -M_det
    let g_Ut := carayolSimilUtElem w₁ φ₁ isDual
    let α_Ut : ℂ := (((ringChar (New.ResField (w₁.below F)) ^ 4 : ℕ) : ℚ) : ℂ) ^ (-M_det) *
      ((if isDual then (ω_D (carayolUtShiftIdeleF (w₁.below F)))⁻¹
        else ω_D (carayolUtShiftIdeleF (w₁.below F)) : ℂˣ) : ℂ)
    α_Ut ≠ 0 ∧
      gPrimeHeckeSum D τ₀ d w_base Finset.univ
          (fun _ : DecompQuotient K' K' g_Ut ↦ ((carayolSimilScaleVal (c_Ut_s * g_Ut) : ℚ) : ℂ) ^ e_exp)
          (fun v ↦ (v.out : carayolSimilAdelic D d) * (c_Ut_s * g_Ut))
          (carayolSimilExtend f χ) =
        fun z g ↦ α_Ut • gPrimeHeckeOp g_Ut K' (carayolSimilExtend f χ z) g := by
  intro K' c_Ut c_Ut_s e_exp g_Ut α_Ut
  have hp1_ne : (ringChar (New.ResField (w₁.below F)) ^ 4 : ℕ) ≠ 0 :=
    (pow_pos (carayolUtPrime_spec (w₁.below F)).1.pos 4).ne'
  refine ⟨mul_ne_zero (zpow_ne_zero _ (Rat.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp1_ne)))
    (Units.ne_zero _), ?_⟩
  have hgUt_sc : carayolSimilScaleVal g_Ut = 1 := by
    dsimp only [g_Ut, carayolSimilUtElem]
    exact carayolSimilScaleVal_d1ToSimil _
  have hsc_pow : ((carayolSimilScaleVal (c_Ut_s * g_Ut) : ℚ) : ℂ) ^ e_exp =
      (((ringChar (New.ResField (w₁.below F)) ^ 4 : ℕ) : ℚ) : ℂ) ^ (-M_det) := by
    rw [carayolSimilScaleVal_mul, hgUt_sc, mul_one]
    cases isDual
    · simp only [c_Ut_s, e_exp, c_Ut, Bool.false_eq_true, ↓reduceIte, carayolUtShift_scale]
    · simp only [c_Ut_s, e_exp, c_Ut, ↓reduceIte, carayolSimilScaleVal_inv, carayolUtShift_scale,
        Rat.cast_inv, inv_zpow, zpow_neg]
  have hfac_s : c_Ut_s.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom
      (if isDual then (carayolUtShiftIdele (w₁.below F) d)⁻¹ else carayolUtShiftIdele (w₁.below F) d) := by
    cases isDual
    · exact carayolUtShift_fac D (w₁.below F) d
    · simp only [c_Ut_s, c_Ut, ↓reduceIte, Subgroup.coe_inv, map_inv]; rfl
  have hω_ut : (χ (if isDual then (carayolUtShiftIdele (w₁.below F) d)⁻¹
      else carayolUtShiftIdele (w₁.below F) d) : ℂ) =
      ((if isDual then (ω_D (carayolUtShiftIdeleF (w₁.below F)))⁻¹
        else ω_D (carayolUtShiftIdeleF (w₁.below F)) : ℂˣ) : ℂ) := by
    cases isDual <;> simp only [Bool.false_eq_true, ↓reduceIte, map_inv, carayolUtShiftIdele,
      Units.val_inv_eq_inv_val] <;> rw [hχ_ext]
  ext z g τ'
  have hop_eq : gPrimeHeckeOp g_Ut K' (carayolSimilExtend f χ z) g =
      gPrimeHeckeSum D τ₀ d w_base Finset.univ
        (fun _ : DecompQuotient K' K' g_Ut ↦ (1 : ℂ))
        (fun v ↦ (v.out : carayolSimilAdelic D d) * g_Ut) (carayolSimilExtend f χ) z g := by
    change _ = (gPrimeHeckeSum D τ₀ d w_base Finset.univ
        (fun _ : DecompQuotient K' K' g_Ut ↦ (1 : ℂ))
        (fun v ↦ (v.out : carayolSimilAdelic D d) * g_Ut) (carayolSimilExtend f χ)) z g
    rw [gPrimeHeckeSum_heckeOp]
  rw [gPrimeHeckeSum_apply, Pi.smul_apply, smul_eq_mul, hop_eq, gPrimeHeckeSum_apply]
  simp_rw [hsc_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, ← Finset.mul_sum]
  have hterm (v : DecompQuotient K' K' g_Ut) :
      carayolSimilExtend f χ z (g * ((v.out : carayolSimilAdelic D d) * (c_Ut_s * g_Ut))) =
        ((if isDual then (ω_D (carayolUtShiftIdeleF (w₁.below F)))⁻¹
          else ω_D (carayolUtShiftIdeleF (w₁.below F)) : ℂˣ) : ℂ) •
          carayolSimilExtend f χ z (g * ((v.out : carayolSimilAdelic D d) * g_Ut)) := by
    rw [← carayolCMIncl_central hfac_s g_Ut, ← mul_assoc (v.out : carayolSimilAdelic D d),
      ← mul_assoc g, carayolSimilExtend_mul_cmIncl hf_omega hχ_ext hfac_s z _, hω_ut]
  simp_rw [hterm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  dsimp only [α_Ut]; ring

open Classical in
lemma gPrimeHeckeWeight_pos_support_of_exists {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    {ι : Type*} (I : Finset ι) (a a_pos : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hpos : ∀ i ∈ I, a_pos i = 0 ∨ a_pos i = 1)
    (ha : ∀ i ∈ I, a i ≠ 0 → a_pos i = 1) (x : carayolSimilAdelic D d)
    (hex : ∃ i ∈ I, a i ≠ 0 ∧ x * h i ∈ K') :
    gPrimeHeckeWeight D K' I a_pos h x ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [gPrimeHeckeWeight, Complex.re_sum, Complex.zero_re] at hre
  have hnonneg : ∀ i ∈ I, 0 ≤ (if x * h i ∈ K' then a_pos i else 0).re := fun i hi ↦ by
    split_ifs
    · rcases hpos i hi with h_val | h_val <;> simp [h_val]
    · simp
  obtain ⟨i₀, hi₀, hai₀, hmem₀⟩ := hex
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre i₀ hi₀
  simp [hmem₀, ha i₀ hi₀ hai₀] at hzero

lemma powKernelG'_pos_zero_or_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ι : Type} (I : Finset ι) (a : ι → ℂ)
    (h : ι → carayolSimilAdelic D d) (h01 : ∀ i ∈ I, a i = 0 ∨ a i = 1) :
    ∀ (m : ℕ) (p : PowIdxG' ι m), p ∈ (powKernelG' I a h m).1 →
      (powKernelG' I a h m).2.1 p = 0 ∨ (powKernelG' I a h m).2.1 p = 1
  | 0, (), _ => Or.inr rfl
  | m + 1, (i, p), hp => by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rcases h01 i hp1 with h₁ | h₁ <;>
      rcases powKernelG'_pos_zero_or_one I a h h01 m p hp2 with h₂ | h₂ <;>
      simp [powKernelG', h₁, h₂]

lemma powKernelG'_pos_of_ne_zero {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ι : Type} (I : Finset ι) (a₁ a₂ : ι → ℂ)
    (h : ι → carayolSimilAdelic D d) (ha : ∀ i ∈ I, a₁ i ≠ 0 → a₂ i = 1) :
    ∀ (m : ℕ) (p : PowIdxG' ι m), p ∈ (powKernelG' I a₁ h m).1 →
      (powKernelG' I a₁ h m).2.1 p ≠ 0 → (powKernelG' I a₂ h m).2.1 p = 1
  | 0, (), _, _ => rfl
  | m + 1, (i, p), hp, hne => by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    dsimp only [powKernelG'] at hne ⊢
    rw [ha i hp1 (left_ne_zero_of_mul hne),
      powKernelG'_pos_of_ne_zero I a₁ a₂ h ha m p hp2 (right_ne_zero_of_mul hne), one_mul]

lemma gPrime_stepTop_factor_I_pk {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (K' : Subgroup (carayolSimilAdelic D d))
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ) :
    let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
    let pkRG := powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m'
    let I_b := pkRG.1 ×ˢ (Finset.univ : Finset (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)))
    let a_b := fun r : PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
        DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ pkRG.2.1 r.1
    let h_b := fun r : PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
        DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦
      pkRG.2.2 r.1 * ((r.2.out : carayolSimilAdelic D d) *
        (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false))
    letI : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L) := fun _ ↦ Fintype.ofFinite _
    let I_pk := I_b ×ˢ (S_words.sigma fun L ↦ (Finset.univ : Finset (WordIdxG' (SplitGenIdxG' gen) L)))
    let a_pk := fun q : (PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
        DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) ×
        Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦ a_b q.1 * c_w_op q.2.1
    let h_pk := fun q : (PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
        DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) ×
        Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦
      h_b q.1 * (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2
    ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K' I_pk a_pk h_pk x =
        gPrimeHeckeWeight D K' (powKernelG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)).1
          (powKernelG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)).2.1
          (powKernelG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)).2.2 x := by
  intro stepT pkRG I_b a_b h_b I_pk a_pk h_pk x
  rw [← gPrimeHeckeWeight_powRG'_eq_powG' K' stepT.1 stepT.2.1 stepT.2.2 (m' + 1) x]
  let pk_w := gPrimeWordsKernel false gen c_s S_words c_w_op
  have hwords_mem : ∀ p : Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L,
      p ∈ (S_words.sigma fun L ↦ @Finset.univ (WordIdxG' (SplitGenIdxG' gen) L)
          (Fintype.ofFinite _)) ↔ p ∈ pk_w.1 := fun p ↦ by
    simp only [pk_w, gPrimeWordsKernel, Finset.mem_sigma, Finset.mem_univ, and_true,
      wordSumKernelG'_mem]
  unfold gPrimeHeckeWeight
  refine Finset.sum_bij (fun q _ ↦ (q.1.1, (q.1.2, q.2)))
    (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h12 ↦ ?_) (fun r hr ↦ ?_) (fun q _ ↦ ?_)
  · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    obtain ⟨hr1, hu⟩ := Finset.mem_product.mp hq1
    exact Finset.mem_product.mpr ⟨hr1, Finset.mem_product.mpr ⟨hu, (hwords_mem q.2).mp hq2⟩⟩
  · exact Prod.ext (Prod.ext (congrArg (fun p ↦ p.1) h12) (congrArg (fun p ↦ p.2.1) h12))
      (congrArg (fun p ↦ p.2.2) h12)
  · obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hr
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hr2
    exact ⟨((r.1, r.2.1), r.2.2),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hr1, hu⟩, (hwords_mem r.2.2).mpr hw⟩, rfl⟩
  · have ha_eq : a_pk q = (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)).2.1
        (q.1.1, (q.1.2, q.2)) := by
      dsimp only [a_pk, a_b, pkRG, powKernelRG', stepT, gPrimeStepKernelTop, gPrimeWordsKernel]
      rw [one_mul, wordSumKernelG'_snd_one_eq_one, mul_one]
    have hh_eq : h_pk q = (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)).2.2
        (q.1.1, (q.1.2, q.2)) := by
      dsimp only [h_pk, h_b, pkRG, powKernelRG', stepT, gPrimeStepKernelTop, gPrimeWordsKernel]
      rw [mul_assoc]
    rw [ha_eq, hh_eq]

end StepEvalAndFactor

end Lib.HilbertGalois.Carayol