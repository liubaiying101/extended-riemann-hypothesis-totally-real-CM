module

public import Lib.HilbertGalois.Carayol.CarayolBetaPeriodMap
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Complex `G'`-Shimura curve `CarayolSimilCurve` and `carayolFrameShift`

Defines `CarayolSimilCurve D τ₀ hsplit d K' := G'(ℚ)⁺ \ (ℍ × G'(𝔸_f)) / K'` via the Hilbert-90
action of `carayolSimilRatPos D d` on `UpperHalfPlane`, and extracts the real `GL₂⁺(ℝ)` frame
shift `carayolFrameShift` of `carayolBetaRightMat` at `τ₀`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Submodule UpperHalfPlane
open scoped NumberField ComplexOrder Matrix Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SimilCurveDef

/-- Extract `(d₀ ∈ D.plusGroup τ₀, e ∈ E_dˣ)` from `γ ∈ carayolSimilRatPos D d` (`γ = e • ι(d₀)`). -/
lemma carayolSimilRatPos_hilbert90 {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {γ : (carayolAlg D (cmCompositum F d))ˣ} (hγ : γ ∈ carayolSimilRatPos D d) :
    ∃ (d₀ : D.Carrierˣ) (e : (cmCompositum F d)ˣ),
      d₀ ∈ D.plusGroup τ₀ ∧
      γ.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val := by
  let E := cmCompositum F d
  obtain ⟨q₀, hq₀_pos, hq₀⟩ := hγ
  obtain ⟨d₀, e, q, hγ_eq, hnorm⟩ := (mem_carayolSimilRat_iff γ).mp ⟨(Units.mk0 q₀ hq₀_pos.ne' : ℚˣ), hq₀⟩
  have hst_e : carayolStar (⟨e.val, 0, 0, 0⟩ : carayolAlg D E) = ⟨star e.val, 0, 0, 0⟩ := by
    ext <;> simp [carayolStar]
  have hst_ι : carayolStar (quatMap (algebraMap F E) d₀.val) = quatMap (algebraMap F E) (star d₀.val) := by
    have hsf (x : F) : star (algebraMap F E x) = algebraMap F E x := by
      simpa using cmCompositum_star_algebraMap F d x
    ext <;> simp [carayolStar, quatMap, hsf]
  have hmul : γ.val * carayolStar γ.val =
      ⟨algebraMap F E (D.nrd d₀.val) * (e.val * star e.val), 0, 0, 0⟩ := by
    rw [hγ_eq]
    have hsm : ∀ (c : E) (x : carayolAlg D E), c • x = ⟨c, 0, 0, 0⟩ * x := fun c x ↦ by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [Algebra.smul_def]
    rw [hsm, carayolStar_mul (cmCompositum_star_algebraMap F d D.a)
      (cmCompositum_star_algebraMap F d D.b), hst_e, mul_assoc,
      ← mul_assoc (quatMap (algebraMap F E) d₀.val), hst_ι, ← map_mul,
      QuaternionAlgebra.mul_star_eq_coe]
    have hre : (d₀.val * star d₀.val).re = D.nrd d₀.val := rfl
    have hnrd : quatMap (algebraMap F E) (algebraMap F D.Carrier (d₀.val * star d₀.val).re) =
        ⟨algebraMap F E (D.nrd d₀.val), 0, 0, 0⟩ := by
      rw [hre]; ext <;> simp [quatMap]
    change { re := e.val, imI := 0, imJ := 0, imK := 0 } *
        (quatMap (algebraMap F E) (algebraMap F D.Carrier (d₀.val * star d₀.val).re) *
          { re := star e.val, imI := 0, imJ := 0, imK := 0 }) = _
    rw [hnrd]; ext <;> simp [mul_comm, mul_assoc]
  rw [hq₀] at hmul
  have hq_eq : (q : E) = (q₀ : E) := by rw [← hnorm]; exact (congrArg QuaternionAlgebra.re hmul).symm
  have hpos_emb : 0 < (cmEmbAt F d τ₀ (algebraMap F E (D.nrd d₀.val) * (e.val * star e.val))).re := by
    rw [hnorm, hq_eq, map_ratCast]; exact Rat.cast_pos.mpr hq₀_pos
  have he_ne : cmEmbAt F d τ₀ e.val ≠ 0 :=
    (map_ne_zero_iff _ (cmEmbAt F d τ₀).injective).mpr e.ne_zero
  have he_norm : 0 < (cmEmbAt F d τ₀ e.val * star (cmEmbAt F d τ₀ e.val)).re := by
    rw [Complex.star_def, Complex.mul_conj]; exact Complex.normSq_pos.mpr he_ne
  have hF_emb : cmEmbAt F d τ₀ (algebraMap F E (D.nrd d₀.val)) =
      (Lib.HilbertModularForms.realEmb τ₀ (D.nrd d₀.val) : ℂ) := by
    simpa using (cmEmbAt_spec (F := F) d τ₀).1 (D.nrd d₀.val)
  rw [map_mul, map_mul, hF_emb, (cmEmbAt_spec (F := F) d τ₀).2.2 e.val, Complex.re_ofReal_mul] at hpos_emb
  exact ⟨d₀, e, pos_of_mul_pos_left hpos_emb he_norm.le, hγ_eq⟩

private lemma toGL2Real_smul_eq_of_hilbert90 {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    {d₁ d₂ : D.Carrierˣ} {e₁ e₂ : (cmCompositum F d)ˣ}
    (h : e₁.val • quatMap (algebraMap F (cmCompositum F d)) d₁.val =
      e₂.val • quatMap (algebraMap F (cmCompositum F d)) d₂.val)
    (z : UpperHalfPlane) :
    D.toGL2Real τ₀ hsplit d₁ • z = D.toGL2Real τ₀ hsplit d₂ • z := by
  let E := cmCompositum F d
  have hdiv : quatMap (algebraMap F E) (d₁ * d₂⁻¹).val =
      ((e₁.val⁻¹ * e₂.val) • (1 : carayolAlg D E)) := by
    calc quatMap (algebraMap F E) (d₁ * d₂⁻¹).val
        = e₁.val⁻¹ • (e₁.val • quatMap (algebraMap F E) d₁.val * quatMap (algebraMap F E) (d₂⁻¹ : _).val) := by
          rw [Units.val_mul, map_mul, smul_mul_assoc, smul_smul, inv_mul_cancel₀ e₁.ne_zero, one_smul]
      _ = e₁.val⁻¹ • (e₂.val • quatMap (algebraMap F E) d₂.val * quatMap (algebraMap F E) (d₂⁻¹ : _).val) := by rw [h]
      _ = ((e₁.val⁻¹ * e₂.val) • (1 : carayolAlg D E)) := by
          rw [smul_mul_assoc, smul_smul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hinj := (algebraMap F E).injective
  have himI : (d₁ * d₂⁻¹ : D.Carrierˣ).val.imI = 0 := hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imI hdiv)
  have himJ : (d₁ * d₂⁻¹ : D.Carrierˣ).val.imJ = 0 := hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imJ hdiv)
  have himK : (d₁ * d₂⁻¹ : D.Carrierˣ).val.imK = 0 := hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imK hdiv)
  let c : F := (d₁ * d₂⁻¹ : D.Carrierˣ).val.re
  have hc_ne : c ≠ 0 := fun hc0 ↦ (d₁ * d₂⁻¹).ne_zero (QuaternionAlgebra.ext hc0 himI himJ himK)
  have hd_eq : (d₁ * d₂⁻¹ : D.Carrierˣ).val = algebraMap F D.Carrier c :=
    QuaternionAlgebra.ext rfl himI himJ himK
  let r : ℝ := Lib.HilbertModularForms.realEmb τ₀ c
  have hr_ne : r ≠ 0 := (map_ne_zero_iff _ (Lib.HilbertModularForms.realEmb τ₀).injective).mpr hc_ne
  have hmat : (D.toGL2Real τ₀ hsplit (d₁ * d₂⁻¹)).val = r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have halg : quatMap (Lib.HilbertModularForms.realEmb τ₀) (algebraMap F D.Carrier c) =
        algebraMap ℝ (D.atInfPlace τ₀) r := by ext <;> simp [quatMap, Algebra.algebraMap_eq_smul_one, r]
    change (Classical.choice hsplit) (quatMap (Lib.HilbertModularForms.realEmb τ₀) (d₁ * d₂⁻¹).val) = _
    rw [hd_eq, halg, AlgEquiv.commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
  have hact_triv (z' : UpperHalfPlane) : D.toGL2Real τ₀ hsplit (d₁ * d₂⁻¹) • z' = z' := by
    let M := D.toGL2Real τ₀ hsplit (d₁ * d₂⁻¹)
    have hM_det : 0 < M.det.val := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, show M.val = r • 1 from hmat,
        Matrix.det_smul, Matrix.det_one]; simp [sq_pos_iff.mpr hr_ne]
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hM_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, show M.val = r • 1 from hmat]
    field_simp [Complex.ofReal_ne_zero.mpr hr_ne]
  have hmul_eq : d₁ = (d₁ * d₂⁻¹) * d₂ := by simp
  rw [hmul_eq, map_mul, mul_smul, hact_triv]

/-- Left action of `γ ∈ carayolSimilRatPos D d` on `UpperHalfPlane` via `τ₀`. -/
def carayolSimilActUHP {D : QuatAlg F} (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (γ : carayolSimilRatPos D d) (z : UpperHalfPlane) : UpperHalfPlane :=
  D.toGL2Real τ₀ hsplit (carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2).choose • z

theorem carayolSimilActUHP_eq {D : QuatAlg F} (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (γ : carayolSimilRatPos D d) {d₀ : D.Carrierˣ} {e : (cmCompositum F d)ˣ}
    (h : γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val)
    (z : UpperHalfPlane) :
    carayolSimilActUHP τ₀ hsplit γ z = D.toGL2Real τ₀ hsplit d₀ • z :=
  toGL2Real_smul_eq_of_hilbert90 hsplit
    ((carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2).choose_spec.choose_spec.2.symm.trans h) z

theorem carayolSimilActUHP_one {D : QuatAlg F} (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (z : UpperHalfPlane) :
    carayolSimilActUHP τ₀ hsplit (1 : carayolSimilRatPos D d) z = z := by
  simpa using carayolSimilActUHP_eq τ₀ hsplit (1 : carayolSimilRatPos D d) (d₀ := 1) (e := 1) (by simp) z

theorem carayolSimilActUHP_mul {D : QuatAlg F} (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (γ₁ γ₂ : carayolSimilRatPos D d) (z : UpperHalfPlane) :
    carayolSimilActUHP τ₀ hsplit (γ₁ * γ₂) z =
      carayolSimilActUHP τ₀ hsplit γ₁ (carayolSimilActUHP τ₀ hsplit γ₂ z) := by
  obtain ⟨d₁, e₁, -, h₁⟩ := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ₁.2
  obtain ⟨d₂, e₂, -, h₂⟩ := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ₂.2
  have h12 : (γ₁ * γ₂).1.val =
      (e₁ * e₂).val • quatMap (algebraMap F (cmCompositum F d)) (d₁ * d₂).val := by
    change γ₁.1.val * γ₂.1.val = _; rw [h₁, h₂, Units.val_mul, Units.val_mul, map_mul, smul_mul_smul_comm]
  rw [carayolSimilActUHP_eq τ₀ hsplit (γ₁ * γ₂) h12,
    carayolSimilActUHP_eq τ₀ hsplit γ₁ h₁, carayolSimilActUHP_eq τ₀ hsplit γ₂ h₂, map_mul, mul_smul]

/-- Diagonal embedding `G'(ℚ)⁺ →* G'(𝔸_f)`. -/
def carayolSimilDiagEmb {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    carayolSimilRatPos D d →* carayolSimilAdelic D d where
  toFun γ := ⟨Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ.1,
    diagEmbE_mem_carayolSimilAdelic γ.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

/-- Orbit equivalence relation `G'(ℚ)⁺ \ (ℍ × G'(𝔸_f)) / K'`. -/
def carayolSimilCurveSetoid (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (K' : Subgroup (carayolSimilAdelic D d)) :
    Setoid (UpperHalfPlane × carayolSimilAdelic D d) where
  r p q := ∃ (γ : carayolSimilRatPos D d) (k : K'),
    carayolSimilActUHP τ₀ hsplit γ p.1 = q.1 ∧ carayolSimilDiagEmb γ * p.2 * k.1 = q.2
  iseqv :=
    { refl p := ⟨1, 1, carayolSimilActUHP_one τ₀ hsplit d p.1, by simp⟩
      symm := by
        rintro p q ⟨γ, k, hz, hg⟩; refine ⟨γ⁻¹, k⁻¹, ?_, ?_⟩
        · rw [← hz, ← carayolSimilActUHP_mul, inv_mul_cancel, carayolSimilActUHP_one]
        · rw [← hg, map_inv]; simp only [mul_assoc, ← Subgroup.coe_mul, mul_inv_cancel,
            Subgroup.coe_one, mul_one]
          rw [← mul_assoc, inv_mul_cancel, one_mul]
      trans := by
        rintro p q r ⟨γ₁, k₁, hz₁, hg₁⟩ ⟨γ₂, k₂, hz₂, hg₂⟩; refine ⟨γ₂ * γ₁, k₁ * k₂, ?_, ?_⟩
        · rw [carayolSimilActUHP_mul, hz₁, hz₂]
        · rw [← hg₂, ← hg₁, map_mul, Subgroup.coe_mul]; simp only [mul_assoc] }

/-- Complex `G'`-Shimura curve quotient `G'(ℚ)⁺ \ (ℍ × G'(𝔸_f)) / K'`. -/
abbrev CarayolSimilCurve (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (K' : Subgroup (carayolSimilAdelic D d)) : Type _ :=
  Quotient (carayolSimilCurveSetoid D τ₀ hsplit d K')

end SimilCurveDef

section FrameShift

lemma carayol_symp_unitary_decomp (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M * ((-sympJ0C) * Mᴴ * sympJ0C) = 1) :
    ∃ (u : ℂ) (gℝ : GL (Fin 2) ℝ), u * star u = 1 ∧ 0 < gℝ.det.val ∧ M = u • gℝ.val.map (algebraMap ℝ ℂ) := by
  have hJ0 : sympJ0C * (-sympJ0C) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hMJ : M * sympJ0C * Mᴴ = sympJ0C := by
    have h1 : M * (-sympJ0C) * Mᴴ = -sympJ0C := by simpa only [mul_assoc, hJ0, mul_one, one_mul] using congrArg (· * (-sympJ0C)) hM
    simpa [mul_assoc] using congrArg (-·) h1
  have hent (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N * sympJ0C * Nᴴ = sympJ0C) :
      (N 0 0 * star (N 0 1) = N 0 1 * star (N 0 0)) ∧ (N 1 0 * star (N 1 1) = N 1 1 * star (N 1 0)) ∧
      (N 0 0 * star (N 1 1) - N 0 1 * star (N 1 0) = 1) := by
    have h (i j : Fin 2) := congrArg (· i j) hN
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sympJ0C, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, add_zero, mul_one, mul_neg] at h
    have h00 := h 0 0; have h11 := h 1 1; have h01 := h 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11 h01
    exact ⟨eq_of_sub_eq_zero (by linear_combination -h00), eq_of_sub_eq_zero (by linear_combination -h11), by linear_combination -h01⟩
  obtain ⟨h00, -, h01⟩ := hent M hMJ
  have hunit (z : ℂ) (hz : z ≠ 0) : (z / (‖z‖ : ℂ)) * star (z / (‖z‖ : ℂ)) = 1 ∧ star (z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hzz : z * star z = ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
    exact ⟨by rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← Complex.star_def, hzz, div_self (mul_ne_zero hn hn)],
      by rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.star_def, mul_comm (star z) z, hzz, mul_div_cancel_right₀ _ hn]⟩
  obtain ⟨u, hu_norm, ha_im, hb_im⟩ : ∃ u : ℂ, u * star u = 1 ∧ (star u * M 0 0).im = 0 ∧ (star u * M 0 1).im = 0 := by
    by_cases ha : M 0 0 ≠ 0
    · refine ⟨M 0 0 / ‖M 0 0‖, (hunit _ ha).1, by rw [(hunit _ ha).2, Complex.ofReal_im], ?_⟩
      have hc : star (star (M 0 0) * M 0 1) = star (M 0 0) * M 0 1 := by
        calc star (star (M 0 0) * M 0 1) = star (M 0 1) * M 0 0 := by rw [star_mul, star_star]
          _ = M 0 0 * star (M 0 1) := mul_comm _ _
          _ = M 0 1 * star (M 0 0) := h00
          _ = star (M 0 0) * M 0 1 := mul_comm _ _
      have him0 : (star (M 0 0) * M 0 1).im = 0 := by
        have him := congrArg Complex.im hc; rw [Complex.star_def, Complex.conj_im, ← Complex.star_def] at him; linarith
      have hr : star (M 0 0 / (‖M 0 0‖ : ℂ)) * M 0 1 = ((‖M 0 0‖⁻¹ : ℝ) : ℂ) * (star (M 0 0) * M 0 1) := by
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, div_eq_mul_inv, Complex.ofReal_inv]; ring
      rw [hr, Complex.mul_im, him0]; simp
    · have ha0 : M 0 0 = 0 := not_ne_iff.mp ha
      have hb : M 0 1 ≠ 0 := fun hb0 ↦ by simp [ha0, hb0] at h01
      exact ⟨M 0 1 / ‖M 0 1‖, (hunit _ hb).1, by rw [ha0, mul_zero, Complex.zero_im], by rw [(hunit _ hb).2, Complex.ofReal_im]⟩
  let M' : Matrix (Fin 2) (Fin 2) ℂ := star u • M
  have ha'im : (M' 0 0).im = 0 := ha_im
  have hb'im : (M' 0 1).im = 0 := hb_im
  have hM'J : M' * sympJ0C * M'ᴴ = sympJ0C := by
    simp only [M', Matrix.conjTranspose_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul]; rw [hu_norm, one_smul, hMJ]
  obtain ⟨-, h11', h01'⟩ := hent M' hM'J
  have hre : (M' 0 0).re * (M' 1 1).re - (M' 0 1).re * (M' 1 0).re = 1 := by
    simpa [Complex.sub_re, Complex.mul_re, Complex.star_def, ha'im, hb'im] using congrArg Complex.re h01'
  have him1 : (M' 0 0).re * (M' 1 1).im - (M' 0 1).re * (M' 1 0).im = 0 := by
    have h := congrArg Complex.im h01'
    simp only [Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, ha'im, hb'im, Complex.one_im] at h
    linarith
  have him2 : (M' 1 0).im * (M' 1 1).re - (M' 1 0).re * (M' 1 1).im = 0 := by
    have h := congrArg Complex.im (sub_eq_zero.mpr h11')
    simp only [Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_im] at h
    linarith
  have hc'im : (M' 1 0).im = 0 := by linear_combination -(M' 1 0).im * hre + (M' 1 0).re * him1 + (M' 0 0).re * him2
  have hd'im : (M' 1 1).im = 0 := by linear_combination -(M' 1 1).im * hre + (M' 1 1).re * him1 + (M' 0 1).re * him2
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := M'.map Complex.re
  have hB₀_det : B₀.det = 1 := by simp [B₀, Matrix.det_fin_two, hre]
  let gℝ : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero B₀ (by rw [hB₀_det]; exact one_ne_zero)
  refine ⟨u, gℝ, hu_norm, by simp [gℝ, hB₀_det], ?_⟩
  rw [show M = u • M' from (by simp [M', smul_smul]; rw [← Complex.star_def, hu_norm, one_smul] : u • M' = M).symm]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [gℝ, B₀, ha'im, hb'im, hc'im, hd'im]

/-- Extract the positive-determinant real factor `r(f) ∈ GL₂⁺(ℝ)` of `carayolBetaRightMat f τ₀`
for `f = carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g`. -/
def carayolFrameShift {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (g : carayolSimilAdelic D d) :
    { r : GL (Fin 2) ℝ // 0 < r.det.val ∧ ∃ (u : ℂ), u * star u = 1 ∧
      (carayolBetaRightMat (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g) τ₀).val =
        ((Real.sqrt (carayolSimilScaleVal g) : ℂ) * u) • r.val.map (algebraMap ℝ ℂ) } := by
  classical
  let f := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  let c : ℚ := carayolSimilScaleVal g
  have hc_pos : 0 < c := carayolSimilScaleVal_pos g
  have hsc : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hc_pos)).ne'
  let M : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt c : ℂ)⁻¹) • (carayolBetaRightMat f τ₀).val
  have hβ : splitQuatToMat F d e₀ f.β.val = (c : ℂ) • 1 := by
    have hfβ : f.β.val = ⟨(c : cmCompositum F d), 0, 0, 0⟩ := by
      change (c : cmCompositum F d) • (1 : carayolAlg D (cmCompositum F d)) = _; ext <;> simp [Algebra.smul_def]
    simp [hfβ, splitQuatToMat]
  have hR : (carayolBetaRightMat f τ₀).val * ((-sympJ0C) * (carayolBetaRightMat f τ₀).valᴴ * sympJ0C) = (c : ℂ) • 1 := by
    simpa [carayolBetaRightMat, hβ] using f.isPos.1.choose_spec.symm
  have hM : M * ((-sympJ0C) * Mᴴ * sympJ0C) = 1 := by
    simp only [M, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hR]
    have hst : star ((Real.sqrt c : ℂ)⁻¹) = (Real.sqrt c : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt c : ℂ)⁻¹ * ((Real.sqrt c : ℂ)⁻¹ * (c : ℂ)) = 1 := by
      have hsqR : (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * (c : ℝ)) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Rat.cast_pos.mpr hc_pos).le,
          inv_mul_cancel₀ (Rat.cast_ne_zero.mpr hc_pos.ne')]
      simpa using congrArg (algebraMap ℝ ℂ) hsqR
    rw [hst, hsq, one_smul]
  have hdec := carayol_symp_unitary_decomp M hM
  let u := hdec.choose; let r := hdec.choose_spec.choose
  have hspec := hdec.choose_spec.choose_spec
  refine ⟨r, hspec.2.1, u, hspec.1, ?_⟩
  calc (carayolBetaRightMat f τ₀).val = (Real.sqrt c : ℂ) • M := by simp [M, smul_smul, hsc]
    _ = _ := by rw [hspec.2.2, smul_smul]

/-- Canonical shifted upper half-plane coordinate `(carayolFrameShift g)⁻¹ • w`. -/
def carayolCanonZ {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (g : carayolSimilAdelic D d) (w : UpperHalfPlane) : UpperHalfPlane :=
  (carayolFrameShift hindef d (e₀ := e₀) g).1⁻¹ • w

end FrameShift

end Lib.HilbertGalois.Carayol
