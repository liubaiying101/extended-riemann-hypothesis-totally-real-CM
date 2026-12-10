module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolGPrimeOrbitInv
import Lib.HilbertGalois.Carayol.CarayolGPrimeDatumAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceEval
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Mathlib.Algebra.Order.Star.Int

/-!
# Native `G'` Single-Orbit Trace Term Matching Helper

Factors `gPrime_orbit_term_match` out of `CarayolGPrimeOrbitDatum` to keep proof terms small
and well within heartbeats for both `isDual = false` and `isDual = true`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Quaternion NumberField Matrix UpperHalfPlane ComplexConjugate

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

open Classical in
lemma gPrime_orbit_term_match (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} {k : ℕ} (hw_ge : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (𝒪 : D.QuatOrder) {K' : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K') (isDual : Bool) {c_w : ℤ}
    (hc_w : c_w = if isDual then 4 - (k : ℤ) else (k : ℤ))
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hn₁ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hn₂ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K', ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K' I a h (x * u) = gPrimeHeckeWeight D K' I a h x)
    (b : carayolCauchyIdx w τ₀) (c : G'CurveComponents D d K')
    (o : G'ConjOrbit D K' c.out) (ho_ell : IsEllipticGPrimeConjOrbit τ₀ hsplit K' c.out o)
    (N_j : ℕ) (hN_pos : 0 < N_j) (d_use : D.plusGroup τ₀) (e_use : (cmCompositum F d)ˣ)
    (h90 : (if isDual then gPrimeConjOrbitInv D K' c.out o else o).out.1.val =
      e_use.val • quatMap (algebraMap F (cmCompositum F d)) d_use.1.val)
    (hd_ell : (D.toGL2Real τ₀ hsplit d_use.1).IsElliptic)
    (ho_use_ell : IsEllipticGPrimeConjOrbit τ₀ hsplit K' c.out
      (if isDual then gPrimeConjOrbitInv D K' c.out o else o))
    (hell_pt : (realScalarGL (N_j : ℝ) (Nat.cast_pos.mpr hN_pos).ne' *
      D.toGL2Real τ₀ hsplit d_use.1⁻¹).IsElliptic) :
    let o_use := if isDual then gPrimeConjOrbitInv D K' c.out o else o
    let γ_rep : carayolSimilRatPos D d := if isDual then o_use.out⁻¹ else o_use.out
    let δ₀ : D.Carrierˣ := d_use.1⁻¹
    let uN : Fˣ := Units.mk0 (N_j : F) (Nat.cast_ne_zero.mpr hN_pos.ne')
    let γ_pt : D.Carrierˣ := centralUnit D uN * δ₀
    let expN : ℤ := (∑ τ : InfinitePlace F, ((w.k τ : ℤ) - 2)) + ((w.k τ₀ : ℤ) - 2) +
      (∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((k : ℤ) - 2)) -
      2 * ∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, w.detPow _τ.1
    let q_sc : ℂ := ((carayolSimilScaleVal (carayolSimilRatPosToAdelic γ_rep) : ℚ) : ℂ)
    let expQ : ℤ := if isDual then ∑ τ : InfinitePlace F, w.detPow τ else -∑ τ : InfinitePlace F, w.detPow τ
    let c_pt : ℂ := -gPrimeHeckeWeight D K' I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ_rep * c.out) *
      q_sc ^ expQ * (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (D.toGL2Complex τ.1 γ_pt).det.val ^ (-w.detPow τ.1)) * (N_j : ℂ) ^ (-expN)
    let gℝ_pt : GL (Fin 2) ℝ :=
      realScalarGL (N_j : ℝ) (Nat.cast_pos.mpr hN_pos).ne' * D.toGL2Real τ₀ hsplit δ₀
    let μ₁₀ : ℂ := UpperHalfPlane.denom gℝ_pt (UpperHalfPlane.fixedPt gℝ_pt hell_pt)
    let w_top := carayolCauchyWeight w τ₀ b.1
    let w' := if isDual then carayolDualWeight w_top k else w_top
    let χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
    c_pt * (∏ τ : InfinitePlace F, cmEmbAt F d τ ((N_j : cmCompositum F d) * e_use⁻¹.val) ^ (w.k τ - 2)) *
      (if isDual then starRingEnd ℂ μ₁₀ ^ (w.k τ₀ - 1) / (starRingEnd ℂ μ₁₀ - μ₁₀)
       else μ₁₀ ^ (w.k τ₀ - 1) / (μ₁₀ - starRingEnd ℂ μ₁₀)) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w_top) (D.indefWeightRep τ₀ w_top γ_pt) =
      gPrimeEllipticOrbitTerm D τ₀ hsplit w' c_w χ K' I a h c o ho_ell := by
  intro o_use γ_rep δ₀ uN γ_pt expN q_sc expQ c_pt gℝ_pt μ₁₀ w_top w' χ
  let d₀ : D.plusGroup τ₀ := if isDual then ⟨d_use.1⁻¹, plusGroup_inv_det_pos hsplit d_use⟩ else d_use
  let e₀_j : (cmCompositum F d)ˣ := if isDual then e_use⁻¹ else e_use
  have hγ_rep_eq : γ_rep.1.val = e₀_j.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val := by
    cases isDual
    · exact h90
    · exact gPrime_ratPos_inv_hilbert90 h90
  have hd₀_ell : (D.toGL2Real τ₀ hsplit d₀.1).IsElliptic := by
    cases isDual
    · exact hd_ell
    · dsimp only [d₀]; simp only [↓reduceIte]; rw [map_inv]
      exact isElliptic_inv (by rw [(toGL2Real_trace_and_det D τ₀ hsplit d_use.1).2]; exact d_use.2) hd_ell
  let M := D.toGL2Real τ₀ hsplit d₀.1
  have hM_pos : 0 < M.det.val := by rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2]; exact d₀.2
  let z₀ := UpperHalfPlane.fixedPt M hd₀_ell
  let ξ := UpperHalfPlane.denom M z₀
  let η := starRingEnd ℂ ξ
  have hw_top_ge := carayolCauchyWeight_ge_two hw_ge b.2
  have hw_top_par := carayolCauchyWeight_par hw_wt b.2
  have hw'_ge : ∀ τ, 2 ≤ w'.k τ := fun τ ↦ by cases isDual <;> exact hw_top_ge τ
  have hw'_par : ∀ τ, 2 * w'.detPow τ + (w'.k τ : ℤ) = c_w := fun τ ↦ by
    cases isDual
    · simpa [w', hc_w] using hw_top_par τ
    · simpa [w', hc_w] using
        (show 2 * (carayolDualWeight w_top k).detPow τ + ((carayolDualWeight w_top k).k τ : ℤ) =
          4 - (k : ℤ) by linarith [carayolDualWeight_par hw_top_par (k := (k : ℤ)) τ])
  have hk₀' : 3 ≤ w'.k τ₀ := by
    cases isDual <;> simpa [w', w_top, carayolCauchyWeight, carayolDualWeight] using hw3
  have hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u := by
    rw [hc_w]; exact carayolAlgHeckeChar_centralSign hw_wt χ_base hn₁ hn₂ isDual
  have hN0 : (N_j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hq_ne : q_sc ≠ 0 := Rat.cast_ne_zero.mpr (carayolSimilScaleVal_pos _).ne'
  have htrN : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w_top) (D.indefWeightRep τ₀ w_top γ_pt) =
      (N_j : ℂ) ^ (∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((k : ℤ) - 2)) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w') (D.indefWeightRep τ₀ w' d₀.1⁻¹) := by
    rw [show γ_pt = centralUnit D uN * δ₀ from rfl,
      trace_indefWeightRep_nat_smul D τ₀ hw_top_ge hw_top_par hN_pos δ₀]
    cases isDual
    · rfl
    · exact congrArg ((N_j : ℂ) ^ (∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((k : ℤ) - 2)) * ·) (by
        dsimp only [w', d₀]; simp only [↓reduceIte, δ₀, inv_inv]
        exact (trace_indefWeightRep_dual D τ₀ hw_top_ge hw_top_par d_use.1⁻¹).symm)
  have hcm_prod : (∏ τ : InfinitePlace F, cmEmbAt F d τ ((N_j : cmCompositum F d) * e_use⁻¹.val) ^ (w.k τ - 2)) =
      (N_j : ℂ) ^ (∑ τ : InfinitePlace F, ((w.k τ : ℤ) - 2)) *
        ∏ τ : InfinitePlace F, cmEmbAt F d τ e_use⁻¹.val ^ (w.k τ - 2) := by
    simp_rw [show ∀ τ : InfinitePlace F, cmEmbAt F d τ ((N_j : cmCompositum F d) * e_use⁻¹.val) ^ (w.k τ - 2) =
        (N_j : ℂ) ^ (w.k τ - 2) * cmEmbAt F d τ e_use⁻¹.val ^ (w.k τ - 2) from
      fun τ ↦ by rw [map_mul, map_natCast, mul_pow],
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← zpow_natCast, Nat.cast_sum]
    congr 2; refine Finset.sum_congr rfl fun τ _ ↦ ?_; have := hw_ge τ; omega
  have hdet_prod := gPrime_orbit_det_prod D τ₀ (w := w) hN_pos δ₀
  have hN_cancel : (N_j : ℂ) ^ (-expN) *
      (N_j : ℂ) ^ (-2 * ∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, w.detPow _τ.1) *
      (N_j : ℂ) ^ (∑ τ : InfinitePlace F, ((w.k τ : ℤ) - 2)) * (N_j : ℂ) ^ (w.k τ₀ - 2) *
      (N_j : ℂ) ^ (∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((k : ℤ) - 2)) = 1 := by
    rw [← zpow_natCast (N_j : ℂ) (w.k τ₀ - 2), ← zpow_add₀ hN0, ← zpow_add₀ hN0,
      ← zpow_add₀ hN0, ← zpow_add₀ hN0]
    convert zpow_zero (N_j : ℂ); dsimp only [expN]; omega
  have hμ_base := gPrime_orbit_denom_scale hM_pos hd₀_ell hw3 hN_pos isDual
  have hχ_cancel := gPrime_orbit_char_cancel D τ₀ hsplit hw_ge χ_base hn₁ hn₂ isDual
    d₀ e₀_j (gPrime_similNorm_eq_scale hγ_rep_eq)
  have hq_cancel : q_sc ^ expQ *
      q_sc ^ (if isDual then -∑ τ : InfinitePlace F, w.detPow τ else ∑ τ : InfinitePlace F, w.detPow τ) = 1 := by
    rw [← zpow_add₀ hq_ne]; cases isDual <;> simp [expQ]
  have hτ₀_eq := gPrime_orbit_tau0_eq hM_pos hd₀_ell hw3 (w.detPow τ₀) isDual hc_w (hw_wt τ₀)
  have hk0_eq : w'.k τ₀ = w.k τ₀ := by
    cases isDual <;> simp [w', w_top, carayolCauchyWeight, carayolDualWeight]
  have hδ_eq : δ₀ = if isDual then d₀.1 else d₀.1⁻¹ := by cases isDual <;> simp [δ₀, d₀]
  have he_eq : e_use⁻¹ = if isDual then e₀_j else e₀_j⁻¹ := by cases isDual <;> simp [e₀_j]
  have h_conj : gPrimeHeckeWeight D K' I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ_rep * c.out) *
        (χ (New.principalIdele e₀_j) : ℂ)⁻¹ *
        ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w') (D.indefWeightRep τ₀ w' d₀.1⁻¹)) *
        (((Real.sqrt M.det.val : ℂ) ^ (w'.k τ₀)) * ξ ^ (-(w'.k τ₀ : ℤ)) /
          (1 - (ellipticMultiplier M z₀)⁻¹)) =
      gPrimeEllipticOrbitTerm D τ₀ hsplit w' c_w χ K' I a h c o ho_ell := by
    cases isDual
    · exact gPrime_elliptic_term_conj D τ₀ hF hindef hsplit 𝒪 hk₀' hw'_ge hw'_par χ hχ_cen hNeat
        I a h hRight c o (Quotient.out_eq o) d₀ e₀_j hγ_rep_eq hd₀_ell ho_ell
    · exact gPrime_elliptic_term_conj D τ₀ hF hindef hsplit 𝒪 hk₀' hw'_ge hw'_par χ hχ_cen hNeat
        I a h hRight c o (gPrimeConjOrbitInv_out_inv_mk D K' c.out o) d₀ e₀_j hγ_rep_eq hd₀_ell ho_ell
  let gℝ_rhs := realScalarGL (N_j : ℝ) (Nat.cast_pos.mpr hN_pos).ne' * (if isDual then M else M⁻¹)
  have hgℝ_eq :
      realScalarGL (N_j : ℝ) (Nat.cast_pos.mpr hN_pos).ne' * D.toGL2Real τ₀ hsplit d_use.1⁻¹ = gℝ_rhs := by
    cases isDual <;> simp [gℝ_rhs, M, d₀, map_inv]
  have hμ₁₀_eq : μ₁₀ =
      UpperHalfPlane.denom gℝ_rhs (UpperHalfPlane.fixedPt gℝ_rhs (hgℝ_eq ▸ hell_pt)) := by
    have hsub {A B : GL (Fin 2) ℝ} (h : A = B) (hA : A.IsElliptic) :
        UpperHalfPlane.denom A (UpperHalfPlane.fixedPt A hA) =
          UpperHalfPlane.denom B (UpperHalfPlane.fixedPt B (h ▸ hA)) := by
      cases h; rfl
    exact hsub hgℝ_eq hell_pt
  dsimp only [c_pt]
  rw [htrN, hcm_prod, hdet_prod, hμ₁₀_eq, hμ_base, hδ_eq, he_eq]
  calc _ = -gPrimeHeckeWeight D K' I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ_rep * c.out) *
        ((N_j : ℂ) ^ (-expN) *
          (N_j : ℂ) ^ (-2 * ∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, w.detPow _τ.1) *
          (N_j : ℂ) ^ (∑ τ : InfinitePlace F, ((w.k τ : ℤ) - 2)) * (N_j : ℂ) ^ (w.k τ₀ - 2) *
          (N_j : ℂ) ^ (∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((k : ℤ) - 2))) *
        q_sc ^ expQ *
        ((∏ τ : InfinitePlace F, cmEmbAt F d τ (if isDual then e₀_j else e₀_j⁻¹).val ^ (w.k τ - 2)) *
          (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
            (D.toGL2Complex τ.1 (if isDual then d₀.1 else d₀.1⁻¹)).det.val ^ (-w.detPow τ.1))) *
        (if isDual then η ^ (w.k τ₀ - 1) / (η - ξ) else ξ⁻¹ ^ (w.k τ₀ - 1) / (ξ⁻¹ - η⁻¹)) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w') (D.indefWeightRep τ₀ w' d₀.1⁻¹) := by ring
    _ = -gPrimeHeckeWeight D K' I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ_rep * c.out) *
          (χ (New.principalIdele e₀_j) : ℂ)⁻¹ *
          (q_sc ^ expQ * q_sc ^ (if isDual then -∑ τ : InfinitePlace F, w.detPow τ else ∑ τ : InfinitePlace F, w.detPow τ)) *
          ((if isDual then η ^ (w.k τ₀ - 1) / (η - ξ) else ξ⁻¹ ^ (w.k τ₀ - 1) / (ξ⁻¹ - η⁻¹)) *
            (Real.sqrt M.det.val : ℂ) ^ (if isDual then 2 * w.detPow τ₀ else -(2 * w.detPow τ₀))) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w') (D.indefWeightRep τ₀ w' d₀.1⁻¹) := by
        rw [hN_cancel, mul_one, hχ_cancel]; ring
    _ = gPrimeHeckeWeight D K' I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ_rep * c.out) *
          (χ (New.principalIdele e₀_j) : ℂ)⁻¹ *
          ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
            LinearMap.trace ℂ (IndefWeightSpace F τ₀ w') (D.indefWeightRep τ₀ w' d₀.1⁻¹)) *
          (((Real.sqrt M.det.val : ℂ) ^ (w'.k τ₀)) * ξ ^ (-(w'.k τ₀ : ℤ)) /
            (1 - (ellipticMultiplier M z₀)⁻¹)) := by
        rw [hq_cancel, mul_one, hτ₀_eq, hk0_eq]; ring
    _ = gPrimeEllipticOrbitTerm D τ₀ hsplit w' c_w χ K' I a h c o ho_ell := h_conj

end Lib.HilbertGalois.Carayol
