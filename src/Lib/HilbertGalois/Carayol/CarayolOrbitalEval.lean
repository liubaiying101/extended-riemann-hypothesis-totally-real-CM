module

public import Lib.HilbertGalois.Carayol.CarayolOrbital1D
public import Lib.HilbertGalois.Carayol.CarayolOrbitalUnfold
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolOrbitalAux
import Lib.HilbertGalois.Carayol.CarayolOrbitalTile
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Evaluation of Individual Cocompact Conjugation-Orbit Integrals

For `o : ConjOrbit D τ₀ K c.out` and `q₀ := o.out`:
1. Classification trichotomy (`discr = 0` central, `discr < 0` elliptic, `0 < discr` hyperbolic).
2. Central evaluation (`central_orbital_integral_eq`).
3. Elliptic stabilizer finiteness (`finite_elliptic_stabilizer`) and evaluation
   (`elliptic_orbital_integral_eq_carayol`).
4. Hyperbolic polar integration on `1 ≤ ‖w‖ < lam` (`hyperbolic_diag_orbital_integral_Ico_eq_zero`)
   and hyperbolic orbit vanishing (`hyperbolic_orbital_integral_eq_zero_carayol`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section OrbitEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma carayolBergman1D_diag_im_pow (k : ℕ) (z : UpperHalfPlane) :
    carayolBergman1D k z z * (z.im : ℂ) ^ k = ((k : ℂ) - 1) / (4 * (Real.pi : ℂ)) := by
  have hz : (z : ℂ) - starRingEnd ℂ (z : ℂ) = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_im]; ring
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  rw [carayolBergman1D, hz, mul_assoc]
  conv_rhs => rw [← mul_one (((k : ℂ) - 1) / (4 * (Real.pi : ℂ)))]
  congr 1
  rw [show 2 * Complex.I / (2 * Complex.I * (z.im : ℂ)) = (z.im : ℂ)⁻¹ by field_simp [h2i, him],
    inv_pow, inv_mul_cancel₀ (pow_ne_zero k him)]

lemma central_orbital_integral_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (c : QuatCurveComponents D τ₀ K) (q : PlusBar D τ₀ K)
    (hpar : (D.toGL2Real τ₀ hsplit q.out.1).val.discr = 0) :
    let δ := q.out
    let M := D.toGL2Real τ₀ hsplit δ.1
    let s := realEmb τ₀ (D.trd δ.1.1 / 2)
    let constVal : ℂ := ((w.k τ₀ : ℂ) - 1) / (4 * (Real.pi : ℂ)) *
      (Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹) *
      ((if 0 < s then (1 : ℂ) else -1) ^ (w.k τ₀))
    δ.1.1 = algebraMap F D.Carrier (D.trd δ.1.1 / 2) ∧
      MulAction.stabilizer (GammaBar D τ₀ K c.out) q = ⊤ ∧
      ∫ z in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
          (MulAction.stabilizer (GammaBar D τ₀ K c.out) q),
        heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
          orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z =
      heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) * constVal *
        ((volume (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)).toReal : ℂ) := by
  intro δ M s constVal
  obtain ⟨htr, hdet⟩ := toGL2Real_trace_and_det D τ₀ hsplit δ.1
  have htr_sq : D.trd δ.1.1 ^ 2 = 4 * D.nrd δ.1.1 := (realEmb τ₀).injective (by
    have hd : realEmb τ₀ (D.trd δ.1.1 ^ 2 - 4 * D.nrd δ.1.1) = 0 := by
      rw [map_sub, map_pow, map_mul, map_ofNat, ← htr, ← hdet, M.val_det_apply,
        ← Matrix.discr_fin_two]; exact hpar
    exact sub_eq_zero.mp (by simpa [map_sub, map_pow, map_mul, map_ofNat] using hd))
  have hcent := eq_algebraMap_of_trd_sq_eq_four_mul_nrd hF hindef htr_sq
  have hM_scal : M.val = s • 1 :=
    (toGL2Real_scalar_of_trd_sq_eq_four_mul_nrd hF hindef hsplit htr_sq).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, s, map_div₀, map_ofNat])
  have hstab : MulAction.stabilizer (GammaBar D τ₀ K c.out) q = ⊤ := by
    rw [eq_top_iff]; intro r _; rw [MulAction.mem_stabilizer_iff]
    induction r using QuotientGroup.induction_on with | _ γ =>
    rw [show (γ : GammaBar D τ₀ K c.out) • q = plusConj D τ₀ K γ.1 q from rfl]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [plusConj_mk]; congr 1; apply Subtype.ext; apply Units.ext
    change γ.1.1.val * δ.1.val * γ.1.1⁻¹.val = δ.1.val
    rw [hcent, (Algebra.commutes (D.trd δ.1.1 / 2) γ.1.1.val).symm, mul_assoc]
    have hinv : γ.1.1.val * γ.1.1⁻¹.val = 1 := Units.mul_inv _
    rw [hinv, mul_one]
  refine ⟨hcent, hstab, ?_⟩
  have hsub : Subsingleton (GammaBar D τ₀ K c.out ⧸ MulAction.stabilizer (GammaBar D τ₀ K c.out) q) := by
    rw [hstab]; exact QuotientGroup.subsingleton_quotient_top
  let r₀ : GammaBar D τ₀ K c.out ⧸ MulAction.stabilizer (GammaBar D τ₀ K c.out) q :=
    QuotientGroup.mk 1
  have hM_det : 0 < M.det.val := by rw [hdet]; exact δ.2
  have horb (z : UpperHalfPlane) :
      orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z = constVal := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [orbitalWeightTerm_mk, orbitalIntegrand]
    have hs0 : s ≠ 0 := by
      intro h0
      have hd0 : M.val.det ≠ 0 := M.det.ne_zero
      rw [hM_scal, h0, zero_smul, Matrix.det_zero] at hd0
      exact hd0 rfl
    have hsm : M • z = z := by
      apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_smul_of_det_pos hM_det]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, hM_scal, hs0]
    have hden : UpperHalfPlane.denom M z = (s : ℂ) := by simp [UpperHalfPlane.denom, hM_scal]
    have hdet_s : M.det.val = s ^ 2 := by
      change M.val.det = s ^ 2
      rw [hM_scal, Matrix.det_smul, Matrix.det_one]; simp [pow_two]
    have hpow : (Real.sqrt M.det.val : ℂ) ^ (w.k τ₀) * (s : ℂ) ^ (-(w.k τ₀ : ℤ)) =
        (if 0 < s then (1 : ℂ) else -1) ^ (w.k τ₀) := by
      rw [hdet_s, Real.sqrt_sq_eq_abs, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      rcases lt_or_gt_of_ne hs0 with hlt | hgt
      · simp [hlt.not_gt, abs_of_neg hlt, mul_inv_cancel₀ hs0]
      · simp [hgt, abs_of_pos hgt, mul_inv_cancel₀ hs0]
    rw [hsm, hden, show carayolBergman1D (w.k τ₀) z z * (Real.sqrt M.det.val : ℂ) ^ w.k τ₀ *
        (s : ℂ) ^ (-(w.k τ₀ : ℤ)) * (z.im : ℂ) ^ w.k τ₀ =
      (carayolBergman1D (w.k τ₀) z z * (z.im : ℂ) ^ w.k τ₀) *
        ((Real.sqrt M.det.val : ℂ) ^ w.k τ₀ * (s : ℂ) ^ (-(w.k τ₀ : ℤ))) by ring,
      carayolBergman1D_diag_im_pow, hpow]
    dsimp only [constVal]; ring
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit K c.out
  have hD_eq : conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
      (MulAction.stabilizer (GammaBar D τ₀ K c.out) q) =
      barSmul D τ₀ hsplit K c.out r₀.out⁻¹ '' F₀ := by
    rw [conjOrbitFundDomain]; ext w; simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨r, hw⟩; rw [Subsingleton.elim r r₀] at hw; exact hw
    · intro hw; exact ⟨r₀, hw⟩
  have hU_null := measure_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK c.out
  have hF₀_ae : F₀ =ᵐ[volume] F_dom := MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun _ ⟨h1, h2⟩ ↦ False.elim (h2 h1.1)) measure_empty,
     measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩) hU_null⟩
  have he := (barSmulHomeo D τ₀ hsplit K c.out r₀.out⁻¹).toMeasurableEquiv.measurableEmbedding
  have hpre : barSmul D τ₀ hsplit K c.out r₀.out⁻¹ ⁻¹' (barSmul D τ₀ hsplit K c.out r₀.out⁻¹ '' F₀) = F₀ :=
    (barSmulHomeo D τ₀ hsplit K c.out r₀.out⁻¹).injective.preimage_image F₀
  rw [hD_eq]
  calc ∫ w in barSmul D τ₀ hsplit K c.out r₀.out⁻¹ '' F₀,
        heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
          orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q w
      = ∫ z in F₀, heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) * constVal := by
          have := ((measurePreserving_barSmul D τ₀ hsplit K c.out r₀.out⁻¹).setIntegral_preimage_emb
            he (fun w ↦ heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
              orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q w)
            (barSmul D τ₀ hsplit K c.out r₀.out⁻¹ '' F₀)).symm
          rw [hpre] at this; rw [this]
          refine setIntegral_congr_fun ((measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out).diff
            (measurableSet_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK c.out)) fun z _ ↦ ?_
          rw [horb]
    _ = ∫ z in F_dom, heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) * constVal :=
          setIntegral_congr_set hF₀_ae
    _ = heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) * constVal *
          ((volume F_dom).toReal : ℂ) := by
          rw [setIntegral_const, Measure.real_def, Complex.real_smul]; ring

lemma finite_elliptic_stabilizer (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪)
    (c_rep : D.QuatAdelic) (q : PlusBar D τ₀ K)
    (hell : (D.toGL2Real τ₀ hsplit q.out.1).IsElliptic) :
    Finite (MulAction.stabilizer (GammaBar D τ₀ K c_rep) q) := by
  let δ := q.out
  let M := D.toGL2Real τ₀ hsplit δ.1
  have hM_det : 0 < M.det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit δ.1).2]; exact δ.2
  let z₀ := UpperHalfPlane.fixedPt M hell
  have hz₀_fix : M • z₀ = z₀ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hM_det hell).mpr rfl
  have hfin := finite_gammaBar_inter_compact D τ₀ hindef hsplit 𝒪 hKo hK c_rep
    (isCompact_singleton (x := z₀)) (isCompact_singleton (x := z₀))
  have : Finite {r' : GammaBar D τ₀ K c_rep | ∃ w ∈ ({z₀} : Set UpperHalfPlane),
      barSmul D τ₀ hsplit K c_rep r' w ∈ ({z₀} : Set UpperHalfPlane)} := hfin.to_subtype
  refine Finite.of_injective
    (fun r : MulAction.stabilizer (GammaBar D τ₀ K c_rep) q ↦
      (⟨r.1, z₀, rfl, ?_⟩ : {r' : GammaBar D τ₀ K c_rep | ∃ w ∈ ({z₀} : Set UpperHalfPlane),
        barSmul D τ₀ hsplit K c_rep r' w ∈ ({z₀} : Set UpperHalfPlane)}))
    (fun r₁ r₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h))
  rw [Set.mem_singleton_iff]
  have hstab := r.2
  rw [MulAction.mem_stabilizer_iff] at hstab
  have hq : plusConj D τ₀ K r.1.out.1 q = q := by
    rw [← QuotientGroup.out_eq' r.1] at hstab
    exact hstab
  have hrel : QuotientGroup.leftRel (plusCentralStab D τ₀ K)
      (r.1.out.1 * δ * r.1.out.1⁻¹) δ := by
    refine QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp ?_)
    rw [← plusConj_mk, QuotientGroup.out_eq' q]; exact hq
  rcases QuotientGroup.leftRel_apply.mp hrel with ⟨u, _, hu_eq⟩
  have hact_M : M • (barSmul D τ₀ hsplit K c_rep r.1 z₀) = barSmul D τ₀ hsplit K c_rep r.1 z₀ := by
    let Mr := D.toGL2Real τ₀ hsplit r.1.out.1.1
    have hsm : barSmul D τ₀ hsplit K c_rep r.1 z₀ = Mr • z₀ := by
      conv_lhs => rw [← QuotientGroup.out_eq' r.1]
      rfl
    rw [hsm]
    have hconj : Mr * M * Mr⁻¹ = M * D.toGL2Real τ₀ hsplit (centralUnit D u⁻¹) := by
      rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      rw [map_inv]
      exact eq_mul_inv_iff_mul_eq.mpr (inv_mul_eq_iff_eq_mul.mp hu_eq).symm
    have h1 : (Mr * M * Mr⁻¹) • (Mr • z₀) = Mr • (M • z₀) := by simp [mul_smul]
    rw [hconj, mul_smul, toGL2Real_centralUnit, hz₀_fix] at h1
    exact h1
  exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hM_det hell).mp hact_M

lemma elliptic_orbital_integral_eq_carayol (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (c : QuatCurveComponents D τ₀ K) (q : PlusBar D τ₀ K)
    (hell : (D.toGL2Real τ₀ hsplit q.out.1).IsElliptic)
    (hsum : Summable fun r : GammaBar D τ₀ K c.out ⧸ MulAction.stabilizer (GammaBar D τ₀ K c.out) q ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
        ‖heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
          orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q (barSmul D τ₀ hsplit K c.out r.out⁻¹ z)‖) :
    let δ := q.out
    let M := D.toGL2Real τ₀ hsplit δ.1
    let z₀ := UpperHalfPlane.fixedPt M hell
    let ζ := ellipticMultiplier M z₀
    haveI : Finite (MulAction.stabilizer (GammaBar D τ₀ K c.out) q) :=
      finite_elliptic_stabilizer D τ₀ hindef hsplit 𝒪 hKo hK c.out q hell
    ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
        (MulAction.stabilizer (GammaBar D τ₀ K c.out) q),
      heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q w =
      (Nat.card (MulAction.stabilizer (GammaBar D τ₀ K c.out) q) : ℂ)⁻¹ *
        heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
        ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹)) *
        (((Real.sqrt M.det.val : ℂ) ^ (w.k τ₀)) * (UpperHalfPlane.denom M z₀) ^ (-(w.k τ₀ : ℤ)) /
          (1 - ζ⁻¹)) := by
  intro δ M z₀ ζ
  let _ := finite_elliptic_stabilizer D τ₀ hindef hsplit 𝒪 hKo hK c.out q hell
  let H := MulAction.stabilizer (GammaBar D τ₀ K c.out) q
  let G := fun z : UpperHalfPlane ↦
    heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
      orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z
  have hG_cont : Continuous G :=
    continuous_const.mul (continuous_orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q)
  have hG_inv (γ : H) (w : UpperHalfPlane) : G (barSmul D τ₀ hsplit K c.out γ.1 w) = G w := by
    dsimp only [G]; congr 1
    have hq_stab : plusConj D τ₀ K γ.1.out.1 q = q := by
      have hstab : γ.1 • q = q := γ.2
      rw [← QuotientGroup.out_eq' γ.1] at hstab
      exact hstab
    have hsm : barSmul D τ₀ hsplit K c.out γ.1 w = D.toGL2Real τ₀ hsplit γ.1.out.1.1 • w := by
      conv_lhs => rw [← QuotientGroup.out_eq' γ.1]
      rfl
    rw [hsm]; conv_lhs => rw [← hq_stab]
    exact orbitalWeightTerm_conj D τ₀ hsplit hw_ge hw_par K hZ γ.1.out.1 q w
  obtain ⟨_, hmul⟩ := integral_conjOrbitFundDomain_finite_stab D τ₀ hF hindef hsplit
    𝒪 hKo hK c.out H hG_cont hG_inv hsum
  have hcard0 : (Nat.card H : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have hM_det : 0 < M.det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit δ.1).2]; exact δ.2
  have hfull : ∫ z : UpperHalfPlane, G z =
      heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
        ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹)) *
        (((Real.sqrt M.det.val : ℂ) ^ (w.k τ₀)) * (UpperHalfPlane.denom M z₀) ^ (-(w.k τ₀ : ℤ)) /
          (1 - ζ⁻¹)) := by
    have horb (z : UpperHalfPlane) :
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z =
          ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
            LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹)) *
            orbitalIntegrand (w.k τ₀) M z := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact orbitalWeightTerm_mk D τ₀ hsplit hw_ge hw_par K hZ δ z
    simp_rw [G, horb, ← mul_assoc, integral_const_mul]
    rw [(elliptic_orbital_integral_eq hk₀ hM_det hell).2]
  have hmul' : (Nat.card H : ℂ) * ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit
      𝒪 hKo hK c.out H, G w =
      heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
        ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹)) *
        (((Real.sqrt M.det.val : ℂ) ^ (w.k τ₀)) * (UpperHalfPlane.denom M z₀) ^ (-(w.k τ₀ : ℤ)) /
          (1 - ζ⁻¹)) := hmul.symm.trans hfull
  calc ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out H, G w
      = (Nat.card H : ℂ)⁻¹ * ((Nat.card H : ℂ) * ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit
          𝒪 hKo hK c.out H, G w) := by rw [← mul_assoc, inv_mul_cancel₀ hcard0, one_mul]
    _ = _ := by rw [hmul']; ring

end OrbitEval

end Lib.HilbertGalois.Carayol
