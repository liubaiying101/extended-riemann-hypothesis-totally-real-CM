module

public import Lib.HilbertGalois.Carayol.CarayolBetaPeriodMap
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.HilbertGalois.Carayol.CarayolHolomorphicImmersion
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.FieldTheory.Galois.Complex

/-!
# Joint Analyticity of Carayol Theta Coordinates on `ℍ × V` (Gaussian-Corrected Factor)

Because `carayolHermitianPair` `H_z` is conjugate-linear in its first argument, `(z, v) ↦ H_z(Φ_z l, v)`
is anti-holomorphic in `z` at the split place `τ₀`. Replacing `H_z` by a holomorphic `LatticeForm`
`B_hol z = A₀ ∘L Φ_z⁻¹ + S₀` (where `S₀ = H_{z₀} - A₀ ∘L Φ_{z₀}⁻¹` is symmetric `ℂ`-bilinear, so
`S_z := B_hol z - H_z` is symmetric `ℂ`-bilinear for every `z ∈ ℍ` and `B_hol z₀ = H_{z₀}` is positive
definite) multiplies every `carayolThetaCoord` by the nonvanishing Gaussian factor `exp(S_z(v, v) / 2)`,
yielding a jointly analytic family `c(z, v) * carayolThetaCoord ... t v` with `c(z, v) = c₀(z) * exp(S_z(v, v) / 2)`
a unit for all `v` and all `z` near `z₀`.
-/

@[expose] public section
noncomputable section

open NumberField Complex Submodule UpperHalfPlane
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayolHoloForm_antisymm {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} {α : carayolAlg D (cmCompositum F d)}
    (h0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)).PosDef)
    (hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ α).PosDef)
    (N₁ : ℕ) (z : UpperHalfPlane) (X Y : carayolComplexMatrix F) :
    let H₀ := ((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)
    let A₀ : carayolComplexMatrix F → carayolTangentSpace F → ℂ := fun U v ↦
      (-2 * Real.pi * Complex.I * (N₁ : ℂ) * (Real.sqrt d : ℂ)) * (∑ a : Fin 2, ∑ b : Fin 2, (H₀ b a * U τ₀ a 0 * v τ₀ b 1 + H₀ a b * star (U τ₀ a 0) * v τ₀ b 0)) +
      (-2 * Real.pi * (N₁ : ℂ) * (Real.sqrt d : ℂ)) * ∑ τ ∈ Finset.univ.erase τ₀, (U τ * (Matrix.of (v τ))ᵀ * ramQuatToMat F d τ α).trace
    let Φ (U : carayolComplexMatrix F) : carayolTangentSpace F := fun τ i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) z U τ i j
    A₀ X (Φ Y) - A₀ Y (Φ X) = 2 * Real.pi * Complex.I * (N₁ : ℂ) * (carayolArchRiemann d e₀ α X Y : ℂ) := by
  intro H₀ A₀ Φ
  have hH₀ (a b : Fin 2) : star (H₀ a b) = H₀ b a := congrFun (congrFun h0.isHermitian.eq b) a
  have hΦ₀ (U : carayolComplexMatrix F) (i : Fin 2) : Φ U τ₀ i 0 = U τ₀ i 0 * (z : ℂ) + U τ₀ i 1 ∧ Φ U τ₀ i 1 = star (U τ₀ i 0) * (z : ℂ) + star (U τ₀ i 1) := by
    have h := (splitTangentFun_neg_one_affine_and_analytic (U τ₀)).1 z i; exact ⟨by simpa [Φ, carayolTangentMap] using h.1, by simpa [Φ, carayolTangentMap] using h.2⟩
  let U0 (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := ∑ a : Fin 2, ∑ b : Fin 2, H₀ b a * (A a 0 * star (B b 1) - A a 1 * star (B b 0))
  have hU0_tr : (X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ α).trace = Complex.I * U0 (X τ₀) (Y τ₀) := by
    have hsp : sympJ0C * splitQuatToMat F d e₀ α = Complex.I • H₀ := by simp [H₀, smul_smul]
    rw [show X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ α = Complex.I • (X τ₀ * (-sympJ0C) * (Y τ₀)ᴴ * H₀) by simp only [mul_assoc, hsp, mul_smul_comm],
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (X τ₀ * (-sympJ0C) * (Y τ₀)ᴴ) H₀]; congr 1
    simp only [U0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, sympJ0C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_apply]; ring
  have h0_part : (∑ a : Fin 2, ∑ b : Fin 2, (H₀ b a * X τ₀ a 0 * Φ Y τ₀ b 1 + H₀ a b * star (X τ₀ a 0) * Φ Y τ₀ b 0)) -
      (∑ a : Fin 2, ∑ b : Fin 2, (H₀ b a * Y τ₀ a 0 * Φ X τ₀ b 1 + H₀ a b * star (Y τ₀ a 0) * Φ X τ₀ b 0)) = U0 (X τ₀) (Y τ₀) - U0 (Y τ₀) (X τ₀) := by simp only [hΦ₀, U0, Fin.sum_univ_two]; ring
  have h0_re : -2 * Real.pi * Complex.I * (N₁ : ℂ) * (Real.sqrt d : ℂ) * (U0 (X τ₀) (Y τ₀) - U0 (Y τ₀) (X τ₀)) =
      2 * Real.pi * Complex.I * (N₁ : ℂ) * (2 * ((Complex.I * (Real.sqrt d : ℂ) * (X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ α).trace).re : ℂ)) := by
    have hUc : star (U0 (X τ₀) (Y τ₀)) = -U0 (Y τ₀) (X τ₀) := by simp only [U0, Fin.sum_univ_two, star_add, star_sub, star_mul', star_star, hH₀]; ring
    have hre : (Complex.I * (Real.sqrt d : ℂ) * (Complex.I * U0 (X τ₀) (Y τ₀))).re = -(Real.sqrt d * (U0 (X τ₀) (Y τ₀)).re) := by
      rw [show Complex.I * (Real.sqrt d : ℂ) * (Complex.I * U0 (X τ₀) (Y τ₀)) = -((Real.sqrt d : ℂ) * U0 (X τ₀) (Y τ₀)) by
        calc _ = (Complex.I * Complex.I) * ((Real.sqrt d : ℂ) * U0 (X τ₀) (Y τ₀)) := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring, Complex.neg_re, Complex.re_ofReal_mul]
    have h2re : (2 : ℂ) * ((U0 (X τ₀) (Y τ₀)).re : ℂ) = U0 (X τ₀) (Y τ₀) - U0 (Y τ₀) (X τ₀) := by rw [sub_eq_add_neg, ← hUc, Complex.star_def, Complex.add_conj]; push_cast; ring
    rw [hU0_tr, hre]; push_cast; linear_combination (2 * Real.pi * Complex.I * (N₁ : ℂ) * (Real.sqrt d : ℂ)) * h2re
  have hram_part (τ : InfinitePlace F) (hτ : τ ∈ Finset.univ.erase τ₀) :
      (-2 * Real.pi * (N₁ : ℂ) * (Real.sqrt d : ℂ)) * ((X τ * (Matrix.of (Φ Y τ))ᵀ * ramQuatToMat F d τ α).trace - (Y τ * (Matrix.of (Φ X τ))ᵀ * ramQuatToMat F d τ α).trace) =
      2 * Real.pi * Complex.I * (N₁ : ℂ) * (2 * ((Complex.I * (Real.sqrt d : ℂ) * (X τ * (Y τ)ᴴ * ramQuatToMat F d τ α).trace).re : ℂ)) := by
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hτ).1
    have hΦr (U : carayolComplexMatrix F) : (Matrix.of (Φ U τ))ᵀ = (U τ)ᴴ := by ext i j; simp [Φ, carayolTangentMap, hne, show ¬((0 : ℝ) < -1) by norm_num, Matrix.conjTranspose_apply]
    have hA_herm : (ramQuatToMat F d τ α)ᴴ = ramQuatToMat F d τ α := by
      have hH := (hram τ hne).isHermitian.eq; rw [Matrix.conjTranspose_smul, star_neg, star_one] at hH; exact neg_inj.mp (by simpa [_root_.neg_smul] using hH)
    set c : ℂ := (X τ * (Y τ)ᴴ * ramQuatToMat F d τ α).trace
    have hc_conj : (Y τ * (X τ)ᴴ * ramQuatToMat F d τ α).trace = star c := by rw [← Matrix.trace_conjTranspose, Matrix.trace_mul_comm (Y τ * (X τ)ᴴ)]; simp [Matrix.conjTranspose_mul, hA_herm, mul_assoc]
    have hre : (Complex.I * (Real.sqrt d : ℂ) * c).re = -(Real.sqrt d * c.im) := by simp [Complex.mul_re]
    have him : c - star c = 2 * Complex.I * (c.im : ℂ) := by rw [Complex.star_def, Complex.sub_conj]; push_cast; ring
    rw [hΦr Y, hΦr X, hc_conj, hre, him]; push_cast; ring
  have hsum_sub : (-2 * Real.pi * (N₁ : ℂ) * (Real.sqrt d : ℂ)) * (∑ τ ∈ Finset.univ.erase τ₀, (X τ * (Matrix.of (Φ Y τ))ᵀ * ramQuatToMat F d τ α).trace - ∑ τ ∈ Finset.univ.erase τ₀, (Y τ * (Matrix.of (Φ X τ))ᵀ * ramQuatToMat F d τ α).trace) =
      2 * Real.pi * Complex.I * (N₁ : ℂ) * (2 * ∑ τ ∈ Finset.univ.erase τ₀, ((Complex.I * (Real.sqrt d : ℂ) * (X τ * (Y τ)ᴴ * ramQuatToMat F d τ α).trace).re : ℂ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_congr rfl hram_part, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [A₀, carayolArchRiemann]; push_cast; linear_combination (-2 * Real.pi * Complex.I * (N₁ : ℂ) * (Real.sqrt d : ℂ)) * h0_part + h0_re + hsum_sub

private lemma holomorphic_poincare_analyticAt {V : Type} [New.FinComplexSpace V]
    {L₀ : Submodule ℤ V} [New.IsFullRankLattice L₀] {B₀ : New.ThetaTori.LatticeForm L₀} {χ₀ : V → ℂ}
    [hB₀ : New.IsAppellHumbert B₀ χ₀] (hB₀_herm : ∀ u v, B₀ u v = star (B₀ v u))
    (hB₀_pos : ∀ x ≠ (0 : V), 0 < (B₀ x x).re) (A₁ : New.RealComplexForm V) (S₀ : V →L[ℂ] V →L[ℂ] ℂ)
    (Q₁ Q₀ : V →L[ℝ] V) (z₀ : ℂ) (hQ_z₀ : ∀ x : V, z₀ • Q₁ x + Q₀ x = x)
    (hB₀_eq : ∀ u v : V, A₁ u v + S₀ u v = B₀ u v) (w₀ v₀ : V) :
    let Q (w : ℂ) (x : V) : V := w • Q₁ x + Q₀ x
    let expHol (q : ℂ × V) (l : V) : ℂ := (A₁ w₀ (q.2 - Q q.1 w₀ + Q q.1 l) + S₀ (Q q.1 w₀) (q.2 - Q q.1 w₀ + Q q.1 l)) -
      (A₁ l q.2 + S₀ (Q q.1 l) q.2) - (A₁ l (Q q.1 l) + S₀ (Q q.1 l) (Q q.1 l)) / 2
    AnalyticAt ℂ (fun q : ℂ × V ↦ ∑' l : L₀, Complex.exp (expHol q l) / χ₀ l) (z₀, v₀) := by
  intro Q expHol; let term (q : ℂ × V) (l : L₀) : ℂ := Complex.exp (expHol q l) / χ₀ l
  have hC_sm (L : V →L[ℂ] ℂ) (c : ℝ) (x : V) : L (c • x) = (c : ℂ) * L x := by rw [← Complex.coe_smul, map_smul, smul_eq_mul]
  have hB2 : New.IsAppellHumbert ((2 : ℕ) • B₀) (fun _ ↦ 1) :=
    { re_symm := fun u v ↦ by simp [hB₀.re_symm u v], norm_eq_one := fun _ _ ↦ by simp
      semicharacter := fun l hl m hm ↦ by obtain ⟨k, hk⟩ := hB₀.le_dualLattice hm l hl; simp only [one_mul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, hk]; exact (Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩).symm }
  have hT_pos : ∀ x ≠ (0 : V), 0 < (((2 : ℕ) • B₀) x (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ V) x)).re := fun x hx ↦ by
    rw [show ((2 : ℕ) • B₀) x (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ V) x) = ((1 / 2 : ℝ) : ℂ) * B₀ x x by
      simp only [smul_apply, ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat, hC_sm]; push_cast; ring, Complex.re_ofReal_mul]; linarith [hB₀_pos x hx]
  have hsumm_re : Summable (fun l : L₀ ↦ Real.exp (-(B₀ l l).re / 4)) := by
    refine (Complex.reCLM.summable (hB2.summable_and_analyticAt_tsum (b := (0 : ℂ)) (Filter.Eventually.of_forall fun _ _ ↦ analyticAt_const) hT_pos (0, 0, 0)).1).congr fun l ↦ ?_
    have hBl : B₀ (l : V) (l : V) = ((B₀ (l : V) (l : V)).re : ℂ) := Complex.ext rfl <| by have h := congrArg Complex.im (hB₀_herm l l); simp only [Complex.star_def, Complex.conj_im] at h; simp; linarith
    simp only [Complex.reCLM_apply, zero_apply, smul_apply, ContinuousLinearMap.id_apply, zero_sub, zero_add, div_one, map_zero, nsmul_eq_mul, Nat.cast_ofNat, mul_zero, neg_zero, hC_sm]
    rw [hBl, show -(((1 / 4 : ℝ) : ℂ) * (2 * ((B₀ (l : V) (l : V)).re : ℂ)) / 2) = ((-(B₀ (l : V) (l : V)).re / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re]
  let Ehom (r : ℝ × ℂ × V) (y : ℝ × V) : ℂ := let t : ℂ := ((y.1 * r.1 : ℝ) : ℂ)
    t ^ 2 * (A₁ w₀ (r.2.2 - Q r.2.1 w₀) + S₀ (Q r.2.1 w₀) (r.2.2 - Q r.2.1 w₀)) + t * (A₁ w₀ (Q r.2.1 y.2) + S₀ (Q r.2.1 w₀) (Q r.2.1 y.2) - A₁ y.2 r.2.2 - S₀ (Q r.2.1 y.2) r.2.2) - (A₁ y.2 (Q r.2.1 y.2) + S₀ (Q r.2.1 y.2) (Q r.2.1 y.2)) / 2
  have hEhom_cont : Continuous (fun p : (ℝ × ℂ × V) × (ℝ × V) ↦ (Ehom p.1 p.2).re + (B₀ p.2.2 p.2.2).re / 4) := by
    have hQc : Continuous (fun p : ℂ × V ↦ Q p.1 p.2) := by dsimp [Q]; fun_prop
    have hAc : Continuous (fun p : V × V ↦ A₁ p.1 p.2) := (A₁.continuous.comp continuous_fst).clm_apply continuous_snd
    have hSc : Continuous (fun p : V × V ↦ S₀ p.1 p.2) := (S₀.continuous.comp continuous_fst).clm_apply continuous_snd
    have hQw₀ : Continuous (fun p : (ℝ × ℂ × V) × (ℝ × V) ↦ Q p.1.2.1 w₀) := hQc.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const)
    have hQy : Continuous (fun p : (ℝ × ℂ × V) × (ℝ × V) ↦ Q p.1.2.1 p.2.2) := hQc.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd))
    have hv : Continuous (fun p : (ℝ × ℂ × V) × (ℝ × V) ↦ p.1.2.2) := continuous_snd.comp (continuous_snd.comp continuous_fst)
    have hy2 : Continuous (fun p : (ℝ × ℂ × V) × (ℝ × V) ↦ p.2.2) := continuous_snd.comp continuous_snd
    have ht : Continuous (fun p : (ℝ × ℂ × V) × (ℝ × V) ↦ ((p.2.1 * p.1.1 : ℝ) : ℂ)) := Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_fst))
    exact (Complex.continuous_re.comp ((((ht.pow 2).mul ((hAc.comp (continuous_const.prodMk (hv.sub hQw₀))).add (hSc.comp (hQw₀.prodMk (hv.sub hQw₀))))).add
      (ht.mul (((hAc.comp (continuous_const.prodMk hQy)).add (hSc.comp (hQw₀.prodMk hQy))).sub (hAc.comp (hy2.prodMk hv)) |>.sub (hSc.comp (hQy.prodMk hv))))).sub
      (((hAc.comp (hy2.prodMk hQy)).add (hSc.comp (hQy.prodMk hQy))).div_const 2))).add ((Complex.continuous_re.comp ((B₀.continuous.clm_apply continuous_id).comp hy2)).div_const 4)
  have on_sphere : ∀ᶠ r : ℝ × ℂ × V in nhds (0, z₀, v₀), ∀ y ∈ Metric.sphere (0 : ℝ × V) 1, (Ehom r y).re + (B₀ y.2 y.2).re / 4 < y.1 ^ 2 := by
    refine (isCompact_sphere (0 : ℝ × V) 1).eventually_forall_of_forall_eventually fun ⟨s, x⟩ hy ↦ ContinuousAt.eventually_lt hEhom_cont.continuousAt (by fun_prop) ?_
    rw [show (Ehom (0, z₀, v₀) (s, x)).re + (B₀ x x).re / 4 = -((B₀ x x).re / 4) by simp only [Ehom, Q, mul_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, zero_sub, hQ_z₀, hB₀_eq, Complex.neg_re, Complex.div_ofNat_re]; ring]
    rcases eq_or_ne x 0 with rfl | hx_ne; · simpa using sq_pos_of_ne_zero (fun hs ↦ by simp [hs] at hy)
    · linarith [hB₀_pos x hx_ne, sq_nonneg s]
  obtain ⟨scale, h_scale_pos, near⟩ : ∃ scale > (0 : ℝ), ∀ᶠ q : ℂ × V in nhds (z₀, v₀), ∀ y ∈ Metric.sphere (0 : ℝ × V) 1, (Ehom (scale, q) y).re + (B₀ y.2 y.2).re / 4 < y.1 ^ 2 := on_sphere.curry_nhds.exists_gt
  let g (l : L₀) : ℝ := Real.exp (scale⁻¹ ^ 2) * Real.exp (-(B₀ l l).re / 4)
  have bound : ∀ᶠ q in nhds (z₀, v₀), ∀ l : L₀, ‖term q l‖ ≤ g l := by
    filter_upwards [near] with q hq l
    set r : ℝ := ‖(scale⁻¹, (l : V))‖; have hr_pos : 0 < r := norm_pos_iff.mpr (by simp [h_scale_pos.ne'])
    have hQ_sm (w : ℂ) (c : ℝ) (x : V) : Q w (c • x) = c • Q w x := by simp only [Q, map_smul, smul_add, smul_comm w c]
    have hS_sm (c : ℝ) (x y : V) : S₀ (c • x) y = (c : ℂ) * S₀ x y := by rw [← Complex.coe_smul, map_smul, smul_apply, smul_eq_mul]
    have hE_scale : Ehom (scale, q) (r⁻¹ * scale⁻¹, r⁻¹ • (l : V)) = ((r⁻¹ ^ 2 : ℝ) : ℂ) * expHol q (l : V) := by
      have ht : (r⁻¹ * scale⁻¹ * scale : ℝ) = r⁻¹ := by field_simp [h_scale_pos.ne']
      simp only [Ehom, expHol, ht, hQ_sm, map_add, map_sub, hC_sm, hS_sm, map_smul, smul_apply, Complex.real_smul]; push_cast; ring
    have hB_scale : (B₀ (r⁻¹ • (l : V)) (r⁻¹ • (l : V))).re = r⁻¹ ^ 2 * (B₀ (l : V) (l : V)).re := by simp only [map_smul, smul_apply, hC_sm, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    have hlt := hq _ (show NormedSpace.normalize (scale⁻¹, (l : V)) ∈ Metric.sphere (0 : ℝ × V) 1 by simp [h_scale_pos.ne'])
    rw [show NormedSpace.normalize (scale⁻¹, (l : V)) = (r⁻¹ * scale⁻¹, r⁻¹ • (l : V)) from by simp [NormedSpace.normalize, r, smul_eq_mul], hE_scale, Complex.re_ofReal_mul, hB_scale] at hlt
    have h_re : (expHol q (l : V)).re + (B₀ (l : V) (l : V)).re / 4 ≤ scale⁻¹ ^ 2 := by
      have hpos : 0 < r⁻¹ ^ 2 := by positivity
      nlinarith [mul_pow r⁻¹ scale⁻¹ 2]
    calc ‖term q l‖ = Real.exp (expHol q (l : V)).re := by simp [term, Complex.norm_exp, hB₀.norm_eq_one _ l.prop]
      _ ≤ Real.exp (scale⁻¹ ^ 2 - (B₀ (l : V) (l : V)).re / 4) := Real.exp_le_exp.mpr (by linarith)
      _ = g l := by simp [g, sub_eq_add_neg, Real.exp_add, neg_div]
  borelize V
  have h_diff (q : ℂ × V) (l : L₀) : DifferentiableAt ℂ (fun p : ℂ × V ↦ term p l) q := by
    have hQd (x : V) : DifferentiableAt ℂ (fun p : ℂ × V ↦ Q p.1 x) q := (differentiableAt_fst.smul_const (Q₁ x)).add (differentiableAt_const (Q₀ x))
    have hSd {f₁ f₂ : ℂ × V → V} (h1 : DifferentiableAt ℂ f₁ q) (h2 : DifferentiableAt ℂ f₂ q) : DifferentiableAt ℂ (fun p ↦ S₀ (f₁ p) (f₂ p)) q := (S₀.differentiableAt.comp q h1).clm_apply h2
    have hAd (x : V) {f₂ : ℂ × V → V} (h2 : DifferentiableAt ℂ f₂ q) : DifferentiableAt ℂ (fun p ↦ A₁ x (f₂ p)) q := (A₁ x).differentiableAt.comp q h2
    have hdiv {f : ℂ × V → ℂ} (hf : DifferentiableAt ℂ f q) (c : ℂ) : DifferentiableAt ℂ (fun p ↦ f p / c) q := by
      simpa only [div_eq_mul_inv] using hf.fun_mul (differentiableAt_const c⁻¹)
    have hexp : DifferentiableAt ℂ (fun p : ℂ × V ↦ expHol p l) q :=
      (((hAd w₀ ((differentiableAt_snd.fun_sub (hQd w₀)).fun_add (hQd l))).fun_add (hSd (hQd w₀) ((differentiableAt_snd.fun_sub (hQd w₀)).fun_add (hQd l)))).fun_sub
        ((hAd l differentiableAt_snd).fun_add (hSd (hQd l) differentiableAt_snd))).fun_sub
        (hdiv ((hAd l (hQd l)).fun_add (hSd (hQd l) (hQd l))) 2)
    exact hdiv hexp.cexp (χ₀ l)
  simpa [New.integral_count_eq_tsum] using New.analyticAt_integral (MeasureTheory.integrable_count_iff.2 (hsumm_re.mul_left _).abs) (by fun_prop) (bound.mono fun q hq l ↦ ⟨h_diff q l, hq l⟩)

/-- Joint analyticity on `ℍ × carayolTangentSpace F` of the Carayol theta coordinates
`carayolThetaCoord` up to a nonvanishing projective scalar `c(z, v)` (independent of the dual-torsion
index `t`), obtained by multiplying by `c₀(z) * exp(S_z(v, v) / 2)` for a symmetric `ℂ`-bilinear
correction `S_z` making `B_z z + S_z` holomorphic along `carayolBetaPeriodMap`. -/
theorem exists_analytic_carayolThetaCoord {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (h0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef)
    (hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P.α.val).PosDef)
    {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ P.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (P.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {N₁ : ℕ} (hN₁_pos : 0 < N₁)
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b, carayolAdelicPairing P.α u (N₁ • v) = 1)
    (f : CarayolSignedFrame d e₀)
    (B_z : ∀ z : UpperHalfPlane, New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P.α Q b f z))
    (hB_z : ∀ z u v, B_z z u v = carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z u v)
    (Fcm_z : UpperHalfPlane → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm_z : ∀ z c u, Fcm_z z c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u)
    (hact_z : ∀ z, New.ThetaTori.IsHermitianAction _ (B_z z) (Fcm_z z) (carayolHalfInt F d))
    (hodd_z : ∀ z, Odd (Nat.card (CarayolDualTorsion (B_z z))))
    (eT_z : ∀ z, CarayolDualTorsion (B_z z) ≃+ carayolBaseDualQuot 𝒪 d P.α Q b N₁)
    (heT_compat : ∀ z₁ z₂ (a : carayolAlg D (cmCompositum F d))
      (ha₁ : carayolBetaPeriodMap f z₁ a ∈ (B_z z₁).dualLattice)
      (ha₂ : carayolBetaPeriodMap f z₂ a ∈ (B_z z₂).dualLattice),
      eT_z z₁ (QuotientAddGroup.mk ⟨_, ha₁⟩) = eT_z z₂ (QuotientAddGroup.mk ⟨_, ha₂⟩))
    (Λ₀ : AddSubgroup (carayolBaseDualQuot 𝒪 d P.α Q b N₁))
    (hΛ_z : ∀ z (x : (B_z z).dualLattice), QuotientAddGroup.mk x ∈ Λ₀.comap (eT_z z).toAddMonoidHom ↔
      ∀ y : (B_z z).dualLattice, QuotientAddGroup.mk y ∈ Λ₀.comap (eT_z z).toAddMonoidHom →
        (B_z z).riemannPhase x y = 1)
    (θ₀_z : UpperHalfPlane → carayolTangentSpace F → ℂ)
    (hθ₀_z : ∀ z, θ₀_z z ∈ (B_z z).thetaSpace (L := lagrangianLattice (B_z z) (Λ₀.comap (eT_z z).toAddMonoidHom))
      (carayolRescaledAction (hact_z z) (hodd_z z)).multiplier ∧ θ₀_z z ≠ 0)
    (z₀ : UpperHalfPlane) :
    ∃ c : ℂ × carayolTangentSpace F → ℂ,
      (∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∀ v : carayolTangentSpace F, IsUnit (c (w, v))) ∧
      ∀ (v₀ : carayolTangentSpace F) (t : carayolBaseDualQuot 𝒪 d P.α Q b N₁),
        AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦
          if hw : 0 < p.1.im then c p * carayolThetaCoord (carayolRescaledAction (hact_z ⟨p.1, hw⟩)
            (hodd_z ⟨p.1, hw⟩)) (θ₀_z ⟨p.1, hw⟩) ((eT_z ⟨p.1, hw⟩).symm t) p.2 else 0)
          ((z₀ : ℂ), v₀) := by
  classical
  let _ := hα_unit; let _ := hN₁_pos; let _ := hN₁; let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htw (z : UpperHalfPlane) := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) z
  let Xof (z : UpperHalfPlane) (v : carayolTangentSpace F) : carayolComplexMatrix F := carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (v τ))
  have hXof_add (z : UpperHalfPlane) (u v : carayolTangentSpace F) : Xof z (u + v) = Xof z u + Xof z v := by rw [← (htw z).1 (Xof z u + Xof z v), show carayolTangentMap τ₀ sgn z (Xof z u + Xof z v) = fun τ ↦ Matrix.of ((u + v) τ) by rw [(htw z).2.2.1, (htw z).2.1, (htw z).2.1]; rfl]
  have hXof_smul (z : UpperHalfPlane) (r : ℝ) (v : carayolTangentSpace F) : Xof z (r • v) = r • Xof z v := by rw [← (htw z).1 (r • Xof z v), show carayolTangentMap τ₀ sgn z (r • Xof z v) = fun τ ↦ Matrix.of ((r • v) τ) by rw [(htw z).2.2.2.1, (htw z).2.1]; rfl]
  let Q₁ : carayolTangentSpace F →L[ℝ] carayolTangentSpace F := LinearMap.toContinuousLinearMap ⟨⟨fun v τ i j ↦ if τ = τ₀ then (if j = 0 then Xof z₀ v τ₀ i 0 else star (Xof z₀ v τ₀ i 0)) else 0, fun u v ↦ by ext τ i j; by_cases hτ : τ = τ₀ <;> by_cases hj : j = 0 <;> simp [hτ, hj, hXof_add]⟩, fun r v ↦ by ext τ i j; by_cases hτ : τ = τ₀ <;> by_cases hj : j = 0 <;> simp [hτ, hj, hXof_smul, Complex.real_smul]⟩
  let Q₀ : carayolTangentSpace F →L[ℝ] carayolTangentSpace F := LinearMap.toContinuousLinearMap ⟨⟨fun v τ i j ↦ if τ = τ₀ then (if j = 0 then Xof z₀ v τ₀ i 1 else star (Xof z₀ v τ₀ i 1)) else star (Xof z₀ v τ i j), fun u v ↦ by ext τ i j; by_cases hτ : τ = τ₀ <;> by_cases hj : j = 0 <;> simp [hτ, hj, hXof_add]⟩, fun r v ↦ by ext τ i j; by_cases hτ : τ = τ₀ <;> by_cases hj : j = 0 <;> simp [hτ, hj, hXof_smul, Complex.real_smul]⟩
  let Qw (w : ℂ) : carayolTangentSpace F →L[ℝ] carayolTangentSpace F := w • Q₁ + Q₀
  have hQw_eq (z : UpperHalfPlane) (v : carayolTangentSpace F) : Qw (z : ℂ) v = fun τ i j ↦ carayolTangentMap τ₀ sgn z (Xof z₀ v) τ i j := by
    ext τ i j; by_cases hτ : τ = τ₀
    · subst hτ; have hsp := (splitTangentFun_neg_one_affine_and_analytic (Xof z₀ v τ)).1 z i; fin_cases j <;> simp [Qw, Q₁, Q₀, carayolTangentMap, sgn, hsp.1, hsp.2, mul_comm]
    · simp [Qw, Q₁, Q₀, carayolTangentMap, sgn, hτ, show ¬((0 : ℝ) < -1) by norm_num]
  have hQw_z₀ (v : carayolTangentSpace F) : Qw (z₀ : ℂ) v = v := by rw [hQw_eq]; ext τ i j; exact congrFun (congrFun (congrFun ((htw z₀).2.1 _) τ) i) j
  let Qinv (z : UpperHalfPlane) : carayolTangentSpace F →L[ℝ] carayolTangentSpace F := LinearMap.toContinuousLinearMap ⟨⟨fun v τ i j ↦ carayolTangentMap τ₀ sgn z₀ (Xof z v) τ i j, fun u v ↦ by ext τ i j; simp [hXof_add, (htw z₀).2.2.1]⟩, fun r v ↦ by ext τ i j; simp [hXof_smul, (htw z₀).2.2.2.1]⟩
  have hXof_Qw (z : UpperHalfPlane) (v : carayolTangentSpace F) : Xof z (Qw (z : ℂ) v) = Xof z₀ v := by rw [hQw_eq]; exact (htw z).1 _
  have hQinv_Qw (z : UpperHalfPlane) (v : carayolTangentSpace F) : Qinv z (Qw (z : ℂ) v) = v := by ext τ i j; change carayolTangentMap τ₀ sgn z₀ (Xof z (Qw (z : ℂ) v)) τ i j = v τ i j; rw [hXof_Qw]; exact congrFun (congrFun (congrFun ((htw z₀).2.1 _) τ) i) j
  have hQw_Qinv (z : UpperHalfPlane) (v : carayolTangentSpace F) : Qw (z : ℂ) (Qinv z v) = v := by rw [hQw_eq, show Xof z₀ (Qinv z v) = Xof z v from (htw z₀).1 _]; ext τ i j; exact congrFun (congrFun (congrFun ((htw z).2.1 _) τ) i) j
  have hQw_period (z : UpperHalfPlane) (a : carayolAlg D (cmCompositum F d)) : Qw (z : ℂ) (carayolBetaPeriodMap f z₀ a) = carayolBetaPeriodMap f z a := by rw [hQw_eq, show Xof z₀ (carayolBetaPeriodMap f z₀ a) = fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val from (htw z₀).1 _]; rfl
  have hriem_eq (z : UpperHalfPlane) (u v : carayolTangentSpace F) : (B_z z).riemannForm u v = (N₁ : ℝ) * carayolArchRiemann d e₀ P.α.val (Xof z u) (Xof z v) := by
    rw [New.riemannForm_def, (hact_z z).conj_symm v u, Complex.sub_conj]; simp only [Complex.mul_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    rw [hB_z z u v]; dsimp only [carayolHermitianPair]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, add_zero, zero_add, one_mul]; field_simp [Real.pi_ne_zero]; rfl
  have hriem_Qw (z : UpperHalfPlane) (u v : carayolTangentSpace F) : (B_z z).riemannForm (Qw (z : ℂ) u) (Qw (z : ℂ) v) = (B_z z₀).riemannForm u v := by rw [hriem_eq z, hriem_eq z₀, hXof_Qw, hXof_Qw]
  let H₀ := ((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)
  let A₁_fun (u v : carayolTangentSpace F) : ℂ := (-2 * Real.pi * Complex.I * (N₁ : ℂ) * (Real.sqrt d : ℂ)) * (∑ a : Fin 2, ∑ b : Fin 2, (H₀ b a * Xof z₀ u τ₀ a 0 * v τ₀ b 1 + H₀ a b * star (Xof z₀ u τ₀ a 0) * v τ₀ b 0)) +
    (-2 * Real.pi * (N₁ : ℂ) * (Real.sqrt d : ℂ)) * ∑ τ ∈ Finset.univ.erase τ₀, (Xof z₀ u τ * (Matrix.of (v τ))ᵀ * ramQuatToMat F d τ P.α.val).trace
  let A₁_lin (u : carayolTangentSpace F) : carayolTangentSpace F →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ⟨⟨A₁_fun u, fun v₁ v₂ ↦ by
      dsimp only [A₁_fun]; have htr (τ) : (Xof z₀ u τ * (Matrix.of ((v₁ + v₂) τ))ᵀ * ramQuatToMat F d τ P.α.val).trace = (Xof z₀ u τ * (Matrix.of (v₁ τ))ᵀ * ramQuatToMat F d τ P.α.val).trace + (Xof z₀ u τ * (Matrix.of (v₂ τ))ᵀ * ramQuatToMat F d τ P.α.val).trace := by rw [show (Matrix.of ((v₁ + v₂) τ))ᵀ = (Matrix.of (v₁ τ))ᵀ + (Matrix.of (v₂ τ))ᵀ from rfl, mul_add, add_mul, Matrix.trace_add]
      rw [Finset.sum_congr rfl fun τ _ ↦ htr τ]; simp only [Fin.sum_univ_two, Pi.add_apply, Finset.sum_add_distrib]; ring⟩,
    fun c v ↦ by dsimp only [A₁_fun, RingHom.id_apply, smul_eq_mul]; have htr (τ) : (Xof z₀ u τ * (Matrix.of ((c • v) τ))ᵀ * ramQuatToMat F d τ P.α.val).trace = c * (Xof z₀ u τ * (Matrix.of (v τ))ᵀ * ramQuatToMat F d τ P.α.val).trace := by rw [show (Matrix.of ((c • v) τ))ᵀ = c • (Matrix.of (v τ))ᵀ from rfl, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
                 rw [Finset.sum_congr rfl fun τ _ ↦ htr τ, ← Finset.mul_sum]; simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring⟩
  let A₁ : New.RealComplexForm (carayolTangentSpace F) := LinearMap.toContinuousLinearMap ⟨⟨A₁_lin, fun u₁ u₂ ↦ by
      ext v; change A₁_fun (u₁ + u₂) v = A₁_fun u₁ v + A₁_fun u₂ v; dsimp only [A₁_fun]
      have htr (τ) : (Xof z₀ (u₁ + u₂) τ * (Matrix.of (v τ))ᵀ * ramQuatToMat F d τ P.α.val).trace = (Xof z₀ u₁ τ * (Matrix.of (v τ))ᵀ * ramQuatToMat F d τ P.α.val).trace + (Xof z₀ u₂ τ * (Matrix.of (v τ))ᵀ * ramQuatToMat F d τ P.α.val).trace := by rw [hXof_add, Pi.add_apply, add_mul, add_mul, Matrix.trace_add]
      rw [Finset.sum_congr rfl fun τ _ ↦ htr τ]; simp only [Fin.sum_univ_two, hXof_add, Pi.add_apply, Matrix.add_apply, star_add, Finset.sum_add_distrib]; ring⟩,
    fun r u ↦ by ext v; change A₁_fun (r • u) v = (r : ℂ) * A₁_fun u v; dsimp only [A₁_fun]
                 have htr (τ) : (Xof z₀ (r • u) τ * (Matrix.of (v τ))ᵀ * ramQuatToMat F d τ P.α.val).trace = (r : ℂ) * (Xof z₀ u τ * (Matrix.of (v τ))ᵀ * ramQuatToMat F d τ P.α.val).trace := by rw [hXof_smul, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Complex.real_smul]
                 rw [Finset.sum_congr rfl fun τ _ ↦ htr τ, ← Finset.mul_sum]; simp only [Fin.sum_univ_two, hXof_smul, Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]; ring⟩
  have hA₁_anti (z : UpperHalfPlane) (u v : carayolTangentSpace F) : A₁ u (Qw (z : ℂ) v) - A₁ v (Qw (z : ℂ) u) = 2 * Real.pi * Complex.I * ((B_z z₀).riemannForm u v : ℂ) := by
    have h := carayolHoloForm_antisymm d h0 hram N₁ z (Xof z₀ u) (Xof z₀ v)
    rw [hriem_eq z₀ u v, show A₁ u (Qw (z : ℂ) v) - A₁ v (Qw (z : ℂ) u) = _ from by simp only [A₁, A₁_lin, A₁_fun, H₀, hQw_eq]; rfl]; exact h.trans (by push_cast; ring)
  let S₀R : New.RealComplexForm (carayolTangentSpace F) := B_z z₀ - A₁
  have hS₀_symm (u v : carayolTangentSpace F) : S₀R u v = S₀R v u := by have h2 := hA₁_anti z₀ u v; rw [hQw_z₀, hQw_z₀] at h2; simp only [S₀R, sub_apply]; linear_combination (hact_z z₀).isAppellHumbert.sub_eq_riemannForm u v - h2
  let S₀ : carayolTangentSpace F →L[ℂ] carayolTangentSpace F →L[ℂ] ℂ := { S₀R with map_smul' := fun c u ↦ by ext v; change S₀R (c • u) v = c * S₀R u v; rw [hS₀_symm (c • u) v, map_smul, hS₀_symm v u]; rfl }
  have hB₀_eq (u v : carayolTangentSpace F) : A₁ u v + S₀ u v = B_z z₀ u v := by change A₁ u v + (B_z z₀ u v - A₁ u v) = _; ring
  let B_hol (z : UpperHalfPlane) : New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P.α Q b f z) := A₁.comp (Qinv z) + S₀R
  have hB_hol_Qw (z : UpperHalfPlane) (u v : carayolTangentSpace F) : B_hol z (Qw (z : ℂ) u) v = A₁ u v + S₀ (Qw (z : ℂ) u) v := by simp [B_hol, hQinv_Qw, S₀]
  have hB_hol_z₀ : B_hol z₀ = B_z z₀ := by ext u v; have := hB_hol_Qw z₀ u v; rw [hQw_z₀] at this; rw [this, hB₀_eq]
  have hB_hol_sub (z : UpperHalfPlane) (u v : carayolTangentSpace F) : B_hol z u v - B_hol z v u = 2 * Real.pi * Complex.I * ((B_z z).riemannForm u v : ℂ) := by
    rw [← hQw_Qinv z u, ← hQw_Qinv z v, hB_hol_Qw, hB_hol_Qw, hriem_Qw]; linear_combination hA₁_anti z (Qinv z u) (Qinv z v) + hS₀_symm (Qw (z : ℂ) (Qinv z u)) (Qw (z : ℂ) (Qinv z v))
  have hB_hol_riem (z : UpperHalfPlane) : (B_hol z).riemannForm = (B_z z).riemannForm := LinearMap.ext₂ fun u v ↦ by rw [New.riemannForm_def, hB_hol_sub]; simp [Complex.mul_im]
  have hS_z_symm (z : UpperHalfPlane) (u v : carayolTangentSpace F) : B_hol z u v - B_z z u v = B_hol z v u - B_z z v u := by linear_combination hB_hol_sub z u v - (hact_z z).isAppellHumbert.sub_eq_riemannForm u v
  have hfull (z : UpperHalfPlane) := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P.α Q b f z
  let hres (z : UpperHalfPlane) := carayolRescaledAction (hact_z z) (hodd_z z); let L_z (z : UpperHalfPlane) := lagrangianLattice (B_z z) (Λ₀.comap (eT_z z).toAddMonoidHom)
  have hβ_const (z : UpperHalfPlane) : carayolRescaledBeta (B_z z) (carayolHalfInt F d) = carayolRescaledBeta (B_z z₀) (carayolHalfInt F d) := by simp [carayolRescaledBeta, (Nat.card_congr (eT_z z).toEquiv).trans (Nat.card_congr (eT_z z₀).toEquiv).symm]
  have hFcm_Qw (z : UpperHalfPlane) (a : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) : Fcm_z z a (Qw (z : ℂ) u) = Qw (z : ℂ) (Fcm_z z₀ a u) := by
    rw [hFcm_z, hFcm_z]; conv_rhs => rw [hQw_eq]
    have hx1 : carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (Qw (z : ℂ) u τ)) = Xof z₀ u := hXof_Qw z u
    have hx2 : Xof z₀ (carayolCMActionFun τ₀ sgn d z₀ a u) = fun τ' ↦ cmEmbAt F d τ' (a : cmCompositum F d) • Xof z₀ u τ' := (htw z₀).1 _
    ext τ i j; change carayolCMActionFun τ₀ sgn d z a (Qw (z : ℂ) u) τ i j = carayolTangentMap τ₀ sgn z (Xof z₀ (carayolCMActionFun τ₀ sgn d z₀ a u)) τ i j; rw [hx2]; simp only [carayolCMActionFun, hx1]
  have hχ_Qw (z : UpperHalfPlane) (u : carayolTangentSpace F) : (hres z).multiplier (Qw (z : ℂ) u) = (hres z₀).multiplier u := by simp only [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier, hβ_const, hFcm_Qw, hriem_Qw]
  have hQw_base (z : UpperHalfPlane) (u : carayolTangentSpace F) : u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f z₀ ↔ Qw (z : ℂ) u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f z := by
    have him (z₁ z₂ : UpperHalfPlane) (T : carayolTangentSpace F →L[ℝ] carayolTangentSpace F) (hT : ∀ a, T (carayolBetaPeriodMap f z₁ a) = carayolBetaPeriodMap f z₂ a) :
        ∀ x ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f z₁, T x ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f z₂ := fun x hx ↦
      Submodule.span_induction (fun _ h ↦ by rcases h with ⟨a, ha, rfl⟩; exact hT a ▸ Submodule.subset_span ⟨a, ha, rfl⟩) (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2) (fun n _ _ h1 ↦ by rw [map_zsmul]; exact zsmul_mem h1 n) hx
    exact ⟨him z₀ z (Qw (z : ℂ)) (hQw_period z) u, fun hu ↦ by simpa [hQinv_Qw] using him z z₀ (Qinv z) (fun a ↦ by rw [← hQw_period z a, hQinv_Qw]) _ hu⟩
  have hQw_dual (z : UpperHalfPlane) (u : carayolTangentSpace F) : u ∈ (B_z z₀).dualLattice ↔ Qw (z : ℂ) u ∈ (B_z z).dualLattice :=
    ⟨fun hu l hl ↦ by rw [← hQw_Qinv z l, hriem_Qw]; exact hu _ ((hQw_base z _).mpr (by rwa [hQw_Qinv])), fun hu l hl ↦ by rw [← hriem_Qw z u l]; exact hu _ ((hQw_base z l).mp hl)⟩
  let ΦQ : carayolAlg D (cmCompositum F d) →ₗ[ℚ] carayolTangentSpace F :=
    { toFun := carayolBetaPeriodMap f z₀
      map_add' x y := by
        have hm : (fun τ ↦ carayolRealEmb F d e₀ (x + y) τ * (carayolBetaRightMat f τ).val) = (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) + (fun τ ↦ carayolRealEmb F d e₀ y τ * (carayolBetaRightMat f τ).val) := by
          funext τ; by_cases hτ : τ = τ₀; · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.1, add_mul]
          · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.1, add_mul]
        ext τ i j; change carayolTangentMap τ₀ sgn z₀ _ τ i j = _; rw [hm, (htw z₀).2.2.1]; rfl
      map_smul' q x := by
        have hq : q • x = (q : cmCompositum F d) • x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp [Rat.smul_def]
        have hre : carayolRealEmb F d e₀ (q • x) = (q : ℝ) • carayolRealEmb F d e₀ x := by
          rw [hq]; ext τ i j; by_cases hτ : τ = τ₀; · subst hτ; simp [carayolRealEmb, splitQuatToMat, Complex.real_smul]; ring
          · simp [carayolRealEmb, hτ, ramQuatToMat, Complex.real_smul]; fin_cases i <;> fin_cases j <;> simp <;> ring
        have hm : (fun τ ↦ carayolRealEmb F d e₀ (q • x) τ * (carayolBetaRightMat f τ).val) = (q : ℝ) • (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) := by funext τ; rw [hre]; simp
        ext τ i j; change carayolTangentMap τ₀ sgn z₀ _ τ i j = _; rw [hm, (htw z₀).2.2.2.1]; exact IsScalarTower.algebraMap_smul ℝ q (carayolBetaPeriodMap f z₀ x τ i j) }
  have heT_Qw (z : UpperHalfPlane) (u : carayolTangentSpace F) (hu : u ∈ (B_z z₀).dualLattice) : eT_z z (QuotientAddGroup.mk ⟨Qw (z : ℂ) u, (hQw_dual z u).mp hu⟩) = eT_z z₀ (QuotientAddGroup.mk ⟨u, hu⟩) := by
    have := hfull z₀; have := (hact_z z₀).isAppellHumbert; have := New.isPosRiemann_of_re_pos (hact_z z₀).pos
    obtain ⟨N, hN_ne, hN_mem⟩ := (hact_z z₀).isAppellHumbert.exists_nsmul_mem_of_mem_dualLattice
    have hlat : carayolBetaPeriodLattice 𝒪 d P.α Q b f z₀ = (carayolSelfDualFrameLat 𝒪 d P.α Q b f.x).map (ΦQ.restrictScalars ℤ) := by rw [carayolBetaPeriodLattice, show carayolBetaPeriodMap f z₀ = ⇑(ΦQ.restrictScalars ℤ) from rfl, ← Submodule.map_span, Submodule.span_eq]
    obtain ⟨a₀, _, ha₀⟩ := Submodule.mem_map.mp (hlat ▸ hN_mem u hu); let a : carayolAlg D (cmCompositum F d) := (N : ℚ)⁻¹ • a₀
    have ha_eq : carayolBetaPeriodMap f z₀ a = u := by
      have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne; refine smul_right_injective (carayolTangentSpace F) hN_real ?_; change (N : ℝ) • ΦQ ((N : ℚ)⁻¹ • a₀) = (N : ℝ) • u
      rw [map_smul, ← IsScalarTower.algebraMap_smul ℝ (N : ℚ)⁻¹, smul_smul, show (N : ℝ) * algebraMap ℚ ℝ (N : ℚ)⁻¹ = 1 from by simp [hN_real], one_smul, Nat.cast_smul_eq_nsmul]; exact ha₀
    have hQa : carayolBetaPeriodMap f z a = Qw (z : ℂ) u := by rw [← ha_eq, hQw_period]
    have ha₁ : carayolBetaPeriodMap f z₀ a ∈ (B_z z₀).dualLattice := ha_eq.symm ▸ hu; have ha₂ : carayolBetaPeriodMap f z a ∈ (B_z z).dualLattice := hQa.symm ▸ (hQw_dual z u).mp hu
    have h1 : (⟨carayolBetaPeriodMap f z₀ a, ha₁⟩ : (B_z z₀).dualLattice) = ⟨u, hu⟩ := Subtype.ext ha_eq; have h2 : (⟨carayolBetaPeriodMap f z a, ha₂⟩ : (B_z z).dualLattice) = ⟨Qw (z : ℂ) u, (hQw_dual z u).mp hu⟩ := Subtype.ext hQa
    simpa [h1, h2] using (heT_compat z₀ z a ha₁ ha₂).symm
  have hQw_Lz (z : UpperHalfPlane) (u : carayolTangentSpace F) : u ∈ L_z z₀ ↔ Qw (z : ℂ) u ∈ L_z z := by
    have hmem (w : UpperHalfPlane) (x : carayolTangentSpace F) : x ∈ L_z w ↔ ∃ hx : x ∈ (B_z w).dualLattice, eT_z w (QuotientAddGroup.mk ⟨x, hx⟩) ∈ Λ₀ := by
      simp only [L_z, lagrangianLattice, Submodule.mem_map, Submodule.coe_subtype]; exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.prop, by subst hyx; exact hy⟩, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩
    rw [hmem z₀ u, hmem z (Qw (z : ℂ) u)]; exact ⟨fun ⟨hu, h⟩ ↦ ⟨(hQw_dual z u).mp hu, by rwa [heT_Qw]⟩, fun ⟨hu, h⟩ ↦ ⟨(hQw_dual z u).mpr hu, by rwa [← heT_Qw z u ((hQw_dual z u).mpr hu)]⟩⟩
  have hβ_stab (z : UpperHalfPlane) : ∀ l ∈ L_z z, Fcm_z z (carayolRescaledBeta (B_z z) (carayolHalfInt F d)) l ∈ L_z z := by
    intro l hl; have := hfull z; have := (hact_z z).isAppellHumbert; have := New.isPosRiemann_of_re_pos (hact_z z).pos; have := (hact_z z).isAppellHumbert.finite_dualLattice_quotient
    have hle := (lagrangianLattice_isFullRank_and_selfDual (hres z) (hΛ_z z)).1; have hl_dual : l ∈ (B_z z).dualLattice := by obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hl; exact x.prop
    have hNl : Nat.card (CarayolDualTorsion (B_z z)) • l ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f z := by
      obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk ⟨l, hl_dual⟩ : CarayolDualTorsion (B_z z))
      have h0 : Nat.card (CarayolDualTorsion (B_z z)) • (QuotientAddGroup.mk ⟨l, hl_dual⟩ : CarayolDualTorsion (B_z z)) = 0 := by rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    have hsplit : Fcm_z z (carayolRescaledBeta (B_z z) (carayolHalfInt F d)) l = Fcm_z z (carayolHalfInt F d) (Nat.card (CarayolDualTorsion (B_z z)) • l) - (Nat.card (CarayolDualTorsion (B_z z)) / 2) • l := by
      simp only [carayolRescaledBeta, map_sub, map_nsmul, map_natCast, sub_apply, FunLike.coe_smul, Pi.smul_apply]; rw [← map_nsmul (Fcm_z z (carayolHalfInt F d)) _ l]; rfl
    rw [hsplit]; exact sub_mem (hle ((hact_z z).map_mem (carayolHalfInt F d) _ hNl)) ((L_z z).nsmul_mem hl _)
  have hAH_of (z : UpperHalfPlane) (B' : New.ThetaTori.LatticeForm (L_z z)) (hriem : B'.riemannForm = (B_z z).riemannForm) (hre : ∀ u w, (B' u w).re = (B' w u).re) : New.IsAppellHumbert (L := L_z z) B' (hres z).multiplier := by
    have := hfull z; obtain ⟨_, _, hself⟩ := lagrangianLattice_isFullRank_and_selfDual (hres z) (hΛ_z z)
    rw [show (hres z).multiplier = New.ThetaTori.canonicalMultiplier B' (Fcm_z z (carayolRescaledBeta (B_z z) (carayolHalfInt F d))) by ext x; simp [New.ThetaTori.canonicalMultiplier, hriem]]
    refine New.ThetaTori.isAppellHumbert_canonicalMultiplier (L := L_z z) (B := B') (by simpa [hriem] using (hres z).riemannForm_apply_beta_eq_sub) hre fun l hl m hm ↦ ?_
    rw [hriem]; exact (show Fcm_z z (carayolRescaledBeta (B_z z) (carayolHalfInt F d)) l ∈ (B_z z).dualLattice (L := L_z z) from hself.symm ▸ hβ_stab z l hl) m hm
  have hAH_hol (z : UpperHalfPlane) := hAH_of z (B_hol z) (hB_hol_riem z) (fun u v ↦ by have h := congrArg Complex.re (hB_hol_sub z u v); simp [Complex.mul_re] at h; linarith)
  have hAH_Bz (z : UpperHalfPlane) := hAH_of z (B_z z) rfl (fun u w ↦ by rw [(hact_z z).conj_symm u w, Complex.conj_re])
  have hfull_Lz₀ : New.IsFullRankLattice (L_z z₀) := by have := hfull z₀; exact (lagrangianLattice_isFullRank_and_selfDual (hres z₀) (hΛ_z z₀)).2.1
  obtain ⟨-, -, -, -, w₀, hw₀⟩ := (hAH_Bz z₀).poincareSeries_mem_thetaSpace_and_quotMean (hact_z z₀).pos
  let expHol (q : ℂ × carayolTangentSpace F) (l : carayolTangentSpace F) : ℂ := (A₁ w₀ (q.2 - Qw q.1 w₀ + Qw q.1 l) + S₀ (Qw q.1 w₀) (q.2 - Qw q.1 w₀ + Qw q.1 l)) - (A₁ l q.2 + S₀ (Qw q.1 l) q.2) - (A₁ l (Qw q.1 l) + S₀ (Qw q.1 l) (Qw q.1 l)) / 2
  let Ψ (q : ℂ × carayolTangentSpace F) : ℂ := ∑' l : L_z z₀, Complex.exp (expHol q l) / (hres z₀).multiplier l
  have hΨ_an (v₀ : carayolTangentSpace F) : AnalyticAt ℂ Ψ ((z₀ : ℂ), v₀) := holomorphic_poincare_analyticAt (hB₀ := hAH_Bz z₀) (hact_z z₀).conj_symm (hact_z z₀).pos A₁ S₀ Q₁ Q₀ (z₀ : ℂ) hQw_z₀ hB₀_eq w₀ v₀
  have hΨ_eq (z : UpperHalfPlane) (v : carayolTangentSpace F) : Ψ ((z : ℂ), v) = (B_hol z).poincareSeries (L := L_z z) (hres z).multiplier (Qw (z : ℂ) w₀) v := by
    let eQ : carayolTangentSpace F ≃ carayolTangentSpace F := ⟨Qw (z : ℂ), Qinv z, hQinv_Qw z, hQw_Qinv z⟩
    rw [New.ThetaTori.LatticeForm.poincareSeries, ← (eQ.subtypeEquiv (hQw_Lz z)).tsum_eq]; exact tsum_congr fun l ↦ by simp [New.ThetaTori.LatticeForm.poincareTerm, expHol, eQ, hB_hol_Qw, hχ_Qw]
  let hpos_hol (z : UpperHalfPlane) : Prop := ∀ u ≠ (0 : carayolTangentSpace F), 0 < (B_hol z u u).re
  have hpos_near : ∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∃ hw : 0 < w.im, hpos_hol ⟨w, hw⟩ := by
    have hQc : Continuous (fun p : ℂ × carayolTangentSpace F ↦ Qw p.1 p.2) := by dsimp [Qw]; fun_prop
    have hcont : Continuous (fun p : ℂ × carayolTangentSpace F ↦ (A₁ p.2 (Qw p.1 p.2) + S₀ (Qw p.1 p.2) (Qw p.1 p.2)).re) := Complex.continuous_re.comp (((A₁.continuous.comp continuous_snd).clm_apply hQc).add ((S₀.continuous.comp hQc).clm_apply hQc))
    have hsph : ∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∀ x ∈ Metric.sphere (0 : carayolTangentSpace F) 1, 0 < (A₁ x (Qw w x) + S₀ (Qw w x) (Qw w x)).re :=
      (isCompact_sphere (0 : carayolTangentSpace F) 1).eventually_forall_of_forall_eventually fun x hx ↦ ContinuousAt.eventually_lt continuousAt_const hcont.continuousAt (by simpa [hQw_z₀, hB₀_eq] using (hact_z z₀).pos x (ne_zero_of_mem_unit_sphere ⟨x, hx⟩))
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z₀.im_pos, hsph] with w hw hs
    refine ⟨hw, fun u hu ↦ ?_⟩; set z : UpperHalfPlane := ⟨w, hw⟩; let x := Qinv z u
    have hx : x ≠ 0 := fun h ↦ hu (by rw [← hQw_Qinv z u, show Qinv z u = 0 from h, map_zero]); have hpos_u := hs (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
    have hscale : A₁ (‖x‖⁻¹ • x) (Qw w (‖x‖⁻¹ • x)) + S₀ (Qw w (‖x‖⁻¹ • x)) (Qw w (‖x‖⁻¹ • x)) = ((‖x‖⁻¹ * ‖x‖⁻¹ : ℝ) : ℂ) * (A₁ x (Qw w x) + S₀ (Qw w x) (Qw w x)) := by
      have hC_sm (L : carayolTangentSpace F →L[ℂ] ℂ) (c : ℝ) (v : carayolTangentSpace F) : L (c • v) = (c : ℂ) * L v := by rw [← Complex.coe_smul, map_smul, smul_eq_mul]
      have hS_sm (c : ℝ) (v₁ v₂ : carayolTangentSpace F) : S₀ (c • v₁) v₂ = (c : ℂ) * S₀ v₁ v₂ := by rw [← Complex.coe_smul, map_smul, smul_apply, smul_eq_mul]
      rw [map_smul (Qw w)]; simp only [hC_sm, hS_sm, map_smul, smul_apply, Complex.real_smul]; push_cast; ring
    rw [hscale, Complex.re_ofReal_mul] at hpos_u; have hpos_x : 0 < (A₁ x (Qw (z : ℂ) x) + S₀ (Qw (z : ℂ) x) (Qw (z : ℂ) x)).re := pos_of_mul_pos_right hpos_u (by positivity)
    rwa [← hB_hol_Qw z x (Qw (z : ℂ) x), show Qw (z : ℂ) x = u from hQw_Qinv z u] at hpos_x
  let Gz (z : UpperHalfPlane) (v : carayolTangentSpace F) : ℂ := Complex.exp ((B_hol z v v - B_z z v v) / 2); let theta0 (z : UpperHalfPlane) (v : carayolTangentSpace F) : ℂ := Gz z v * θ₀_z z v
  have hc₀_exists (z : UpperHalfPlane) (hz : hpos_hol z) : ∃ c₀ : ℂ, ∀ v, c₀ * theta0 z v = Ψ ((z : ℂ), v) := by
    have := hfull z; have := (lagrangianLattice_isFullRank_and_selfDual (hres z) (hΛ_z z)).2.1; have hdim := (exists_unique_lagrangianTheta (hres z) (hΛ_z z) (hβ_stab z)).1
    have hmem_back : (fun v ↦ Complex.exp ((B_z z v v - B_hol z v v) / 2) * (B_hol z).poincareSeries (L := L_z z) (hres z).multiplier (Qw (z : ℂ) w₀) v) ∈ (B_z z).thetaSpace (L := L_z z) (hres z).multiplier :=
      (hAH_hol z).exp_mul_mem_thetaSpace (hAH_Bz z) (hB_hol_riem z) (fun _ _ ↦ rfl) (((hAH_hol z).poincareSeries_mem_thetaSpace_and_quotMean hz).2.2.1 _)
    have hspan_top : Submodule.span ℂ {(⟨θ₀_z z, (hθ₀_z z).1⟩ : (B_z z).thetaSpace (L := L_z z) (hres z).multiplier)} = ⊤ := by
      have : FiniteDimensional ℂ ((B_z z).thetaSpace (L := L_z z) (hres z).multiplier) := Module.finite_of_finrank_pos (by omega)
      exact Submodule.eq_top_of_finrank_eq (by rw [hdim, finrank_span_singleton (by simpa [Subtype.ext_iff] using (hθ₀_z z).2)])
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hspan_top.symm ▸ Submodule.mem_top : (⟨_, hmem_back⟩ : (B_z z).thetaSpace (L := L_z z) (hres z).multiplier) ∈ _)
    refine ⟨c₀, fun v ↦ ?_⟩; have hv := congrFun (congrArg Subtype.val hc₀) v; dsimp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at hv; rw [hΨ_eq z v, show theta0 z v = Gz z v * θ₀_z z v from rfl]
    calc c₀ * (Gz z v * θ₀_z z v) = Gz z v * (c₀ * θ₀_z z v) := by ring
      _ = Gz z v * (Complex.exp ((B_z z v v - B_hol z v v) / 2) * (B_hol z).poincareSeries (L := L_z z) (hres z).multiplier (Qw (z : ℂ) w₀) v) := by rw [hv]
      _ = _ := by rw [← mul_assoc, ← Complex.exp_add, ← add_div, sub_add_sub_cancel, sub_self, zero_div, Complex.exp_zero, one_mul]
  let c₀ (z : UpperHalfPlane) : ℂ := if hz : hpos_hol z then (hc₀_exists z hz).choose else 0; let c (p : ℂ × carayolTangentSpace F) : ℂ := if hw : 0 < p.1.im then c₀ ⟨p.1, hw⟩ * Gz ⟨p.1, hw⟩ p.2 else 0
  refine ⟨c, ?_, fun v₀ t ↦ ?_⟩
  · have hΨ_near : ∀ᶠ w : ℂ in nhds (z₀ : ℂ), Ψ (w, w₀) ≠ 0 := (hΨ_an w₀).curry_left.continuousAt.eventually_ne (by rw [hΨ_eq z₀ w₀, hB_hol_z₀, hQw_z₀]; exact hw₀)
    filter_upwards [hpos_near, hΨ_near] with w ⟨hw, hpos⟩ hne v
    have hc₀_ne : c₀ ⟨w, hw⟩ ≠ 0 := left_ne_zero_of_mul <| (by simp only [c₀, hpos, ↓reduceDIte]; exact (hc₀_exists ⟨w, hw⟩ hpos).choose_spec w₀ : c₀ ⟨w, hw⟩ * theta0 ⟨w, hw⟩ w₀ = Ψ (w, w₀)).symm ▸ hne
    simp [c, hw, Gz, hc₀_ne]
  · let u_t : carayolTangentSpace F := (((eT_z z₀).symm t).out : carayolTangentSpace F)
    let g (p : ℂ × carayolTangentSpace F) : ℂ := ((hres z₀).multiplier u_t)⁻¹ * Complex.exp (-(A₁ u_t p.2 + S₀ (Qw p.1 u_t) p.2 + (A₁ u_t (Qw p.1 u_t) + S₀ (Qw p.1 u_t) (Qw p.1 u_t)) / 2)) * Ψ (p.1, p.2 + Qw p.1 u_t)
    have hQ_an (x : carayolTangentSpace F) : AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦ Qw p.1 x) ((z₀ : ℂ), v₀) := (analyticAt_fst.smul analyticAt_const).add analyticAt_const
    have hS₀_an {f₁ f₂ : ℂ × carayolTangentSpace F → carayolTangentSpace F} (hf₁ : AnalyticAt ℂ f₁ ((z₀ : ℂ), v₀)) (hf₂ : AnalyticAt ℂ f₂ ((z₀ : ℂ), v₀)) : AnalyticAt ℂ (fun p ↦ S₀ (f₁ p) (f₂ p)) ((z₀ : ℂ), v₀) :=
      New.analyticAt_of_eventually_differentiableAt <| by filter_upwards [hf₁.eventually_analyticAt, hf₂.eventually_analyticAt] with q h1 h2; exact (S₀.differentiableAt.comp q h1.differentiableAt).clm_apply h2.differentiableAt
    have hg_an : AnalyticAt ℂ g ((z₀ : ℂ), v₀) :=
      (analyticAt_const.mul (((((A₁ u_t).analyticAt _).comp analyticAt_snd).add (hS₀_an (hQ_an u_t) analyticAt_snd) |>.add
        (((((A₁ u_t).analyticAt _).comp (hQ_an u_t)).add (hS₀_an (hQ_an u_t) (hQ_an u_t))).div analyticAt_const two_ne_zero)).neg.cexp)).mul
        ((hΨ_an (v₀ + u_t)).comp_of_eq (analyticAt_fst.prod (analyticAt_snd.add (hQ_an u_t))) (by simp [hQw_z₀]))
    refine hg_an.congr ?_; filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hpos_near] with p ⟨hw, hpos⟩
    set z : UpperHalfPlane := ⟨p.1, hw⟩; simp only [hw, ↓reduceDIte, c]
    have hθ_L : θ₀_z z ∈ (B_z z).thetaSpace (hres z).multiplier := by have := hfull z; have hle := (lagrangianLattice_isFullRank_and_selfDual (hres z) (hΛ_z z)).1; exact ⟨New.differentiable_of_mem_thetaSpace (hθ₀_z z).1, fun l hl v ↦ New.apply_add_of_mem_thetaSpace (hθ₀_z z).1 (hle hl) v⟩
    have hu_t_dual : u_t ∈ (B_z z₀).dualLattice := ((eT_z z₀).symm t).out.prop; have hQu_dual : Qw (z : ℂ) u_t ∈ (B_z z).dualLattice := (hQw_dual z u_t).mp hu_t_dual
    have hclass : (QuotientAddGroup.mk ⟨Qw (z : ℂ) u_t, hQu_dual⟩ : CarayolDualTorsion (B_z z)) = (eT_z z).symm t := by apply (eT_z z).injective; rw [heT_Qw z u_t hu_t_dual, AddEquiv.apply_symm_apply]; simp [u_t]
    have hdiff_mem : (((eT_z z).symm t).out : carayolTangentSpace F) - Qw (z : ℂ) u_t ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f z := by
      have h0 : (QuotientAddGroup.mk ((((eT_z z).symm t).out : (B_z z).dualLattice) - ⟨Qw (z : ℂ) u_t, hQu_dual⟩) : CarayolDualTorsion (B_z z)) = 0 := by rw [QuotientAddGroup.mk_sub, hclass, QuotientAddGroup.out_eq', sub_self]
      rwa [QuotientAddGroup.eq_zero_iff] at h0
    have hshift_eq : carayolThetaCoord (hres z) (θ₀_z z) ((eT_z z).symm t) = (hres z).normShift (Qw (z : ℂ) u_t) (θ₀_z z) := by
      unfold carayolThetaCoord; set l := (((eT_z z).symm t).out : carayolTangentSpace F) - Qw (z : ℂ) u_t; rw [show (((eT_z z).symm t).out : carayolTangentSpace F) = Qw (z : ℂ) u_t + l by simp [l]]
      have hcomp := (hres z).isAppellHumbert.normalizedShift_normalizedShift (hres z).riemannForm_apply_beta_eq_sub (x := Qw (z : ℂ) u_t) (y := l) (f := θ₀_z z)
      rw [(New.ThetaTori.mem_thetaSpace_iff_normalizedShift.mp hθ_L).2 l hdiff_mem, (hres z).riemannPhase_eq_one hQu_dual ((hres z).map_mem _ l hdiff_mem), one_smul] at hcomp; exact hcomp.symm
    have hval : Ψ (p.1, p.2 + Qw p.1 u_t) = c₀ z * (Gz z (p.2 + Qw (z : ℂ) u_t) * θ₀_z z (p.2 + Qw (z : ℂ) u_t)) := by change Ψ ((z : ℂ), p.2 + Qw (z : ℂ) u_t) = c₀ z * theta0 z (p.2 + Qw (z : ℂ) u_t); simp only [c₀, hpos, ↓reduceDIte]; exact ((hc₀_exists z hpos).choose_spec _).symm
    rw [hshift_eq]; simp only [g, hval, New.ThetaTori.IsHermitianAction.normShift, New.ThetaTori.normalizedShift, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, New.thetaShift_apply_apply, hχ_Qw, Gz]
    have hexp_id : Complex.exp (-(A₁ u_t p.2 + S₀ (Qw (z : ℂ) u_t) p.2 + (A₁ u_t (Qw (z : ℂ) u_t) + S₀ (Qw (z : ℂ) u_t) (Qw (z : ℂ) u_t)) / 2)) *
        Complex.exp ((B_hol z (p.2 + Qw (z : ℂ) u_t) (p.2 + Qw (z : ℂ) u_t) - B_z z (p.2 + Qw (z : ℂ) u_t) (p.2 + Qw (z : ℂ) u_t)) / 2) =
        Complex.exp ((B_hol z p.2 p.2 - B_z z p.2 p.2) / 2) * Complex.exp (-(B_z z (Qw (z : ℂ) u_t) p.2 + B_z z (Qw (z : ℂ) u_t) (Qw (z : ℂ) u_t) / 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← hB_hol_Qw, ← hB_hol_Qw]; congr 1; simp only [map_add, add_apply]; linear_combination (hS_z_symm z p.2 (Qw (z : ℂ) u_t)) / 2
    linear_combination (c₀ z * ((hres z₀).multiplier u_t)⁻¹ * θ₀_z z (p.2 + Qw (z : ℂ) u_t)) * hexp_id

end Lib.HilbertGalois.Carayol
