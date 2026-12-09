module

public import Lib.HilbertGalois.Quaternion.GL2HyperbolicDiag
public import Lib.HilbertGalois.Quaternion.QuadTwistedHypDiagAux
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.Speed
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Twisted `SL₂(F₀)` diagonalisation and two-cusp height description

* `exists_sl2_twistedDiag_of_isQuadTwistedSplitHyp`: every split-hyperbolic `γ ∈ GL₂⁺(F₀)` is
  `σ`-twisted conjugated by `σ_d ∈ SL₂(F₀)` to `diag(a₁, a₂)` with `σ(aᵢ) aᵢ = μᵢ ∈ Fˣ` (`μ₁ ≠ μ₂`).
* `quadTwistedHypTruncDomain_eq_two_cusps`: identification of `quadTwistedHypTruncDomain F P₀ c γ T`
  with `hypTruncDomain P₀ c (σ(γ) * γ) T` and exact two-cusp height formulas on `w = σ_d • z`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [NumberField F] in
private lemma exists_sl2_cuspOfBottomRow_qthd {K : Type*} [Field K] (κ : P1Cusp K) :
    ∃ σ : GL (Fin 2) K, (σ.det : K) = 1 ∧ cuspOfBottomRow σ = κ := by
  let v := κ.out
  obtain ⟨σ, hdet, h10, h11⟩ : ∃ σ : GL (Fin 2) K, (σ.det : K) = 1 ∧ σ.1 1 0 = v.1.1 ∧ σ.1 1 1 = v.1.2 := by
    rcases v.2 with hx | hy
    · exact ⟨Matrix.GeneralLinearGroup.mk'' !![0, -v.1.1⁻¹; v.1.1, v.1.2]
        (by simp [Matrix.det_fin_two, hx]), by simp [Matrix.det_fin_two, hx], by simp, by simp⟩
    · exact ⟨Matrix.GeneralLinearGroup.mk'' !![v.1.2⁻¹, 0; v.1.1, v.1.2]
        (by simp [Matrix.det_fin_two, hy]), by simp [Matrix.det_fin_two, hy], by simp, by simp⟩
  refine ⟨σ, hdet, ?_⟩
  rw [← Quotient.out_eq κ]
  exact Quotient.sound (by change σ.1 1 0 * v.1.2 = v.1.1 * σ.1 1 1; rw [h10, h11])

omit [NumberField F] in
private lemma diag_fixed_cusps_of_twistedDiag_qthd {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {γ σ_d : GL (Fin 2) (quadExtField F d)} {a₁ a₂ : (quadExtField F d)ˣ} {μ₁ μ₂ : Fˣ}
    (hμ_ne : μ₁ ≠ μ₂)
    (hdiag : quadSigmaGL2 F d σ_d * γ * σ_d⁻¹ = TauCeti.diagGL ![a₁, a₂])
    (ha₁ : algebraMap F (quadExtField F d) μ₁ = quadExtGalAut F d a₁ * a₁)
    (ha₂ : algebraMap F (quadExtField F d) μ₂ = quadExtGalAut F d a₂ * a₂) :
    let μ₁' : (quadExtField F d)ˣ := Units.map (algebraMap F (quadExtField F d)).toMonoidHom μ₁
    let μ₂' : (quadExtField F d)ˣ := Units.map (algebraMap F (quadExtField F d)).toMonoidHom μ₂
    σ_d * (quadSigmaGL2 F d γ * γ) * σ_d⁻¹ = TauCeti.diagGL ![μ₁', μ₂'] ∧ μ₁' ≠ μ₂' ∧
      ∀ κ : P1Cusp (quadExtField F d), γ • κ = quadSigmaCusp F d κ ↔
        κ = cuspOfBottomRow σ_d ∨ κ = cuspOfTopRow σ_d := by
  intro μ₁' μ₂'
  let F₀ := quadExtField F d
  have hN_diag : σ_d * (quadSigmaGL2 F d γ * γ) * σ_d⁻¹ = TauCeti.diagGL ![μ₁', μ₂'] := by
    have h1 : σ_d * quadSigmaGL2 F d γ * (quadSigmaGL2 F d σ_d)⁻¹ =
        quadSigmaGL2 F d (TauCeti.diagGL ![a₁, a₂]) := by
      rw [← hdiag, map_mul, map_mul, map_inv, quadSigmaGL2_involutive F hσ]
    rw [show σ_d * (quadSigmaGL2 F d γ * γ) * σ_d⁻¹ =
      quadSigmaGL2 F d (TauCeti.diagGL ![a₁, a₂]) * TauCeti.diagGL ![a₁, a₂] by rw [← h1, ← hdiag]; group]
    apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [quadSigmaGL2, Matrix.mul_apply, Fin.sum_univ_two, μ₁', μ₂', ha₁, ha₂]
  have hμ'_ne : μ₁' ≠ μ₂' := fun h ↦ hμ_ne (Units.ext ((algebraMap F F₀).injective (congrArg Units.val h)))
  have hσ_row (i : Fin 2) : σ_d • cuspOfRow σ_d i =
      Quotient.mk (p1CuspSetoid F₀) ⟨(if i = 0 then (1 : F₀) else 0, if i = 0 then (0 : F₀) else 1),
        by fin_cases i <;> simp⟩ := by
    apply Quotient.sound
    have h0 : σ_d.1 i 0 * σ_d⁻¹.1 0 0 + σ_d.1 i 1 * σ_d⁻¹.1 1 0 = (if i = 0 then (1 : F₀) else 0) := by
      have hm := congrFun (congrFun σ_d.mul_inv i) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hm; fin_cases i <;> simpa [Matrix.one_apply] using hm
    have h1 : σ_d.1 i 0 * σ_d⁻¹.1 0 1 + σ_d.1 i 1 * σ_d⁻¹.1 1 1 = (if i = 0 then (0 : F₀) else 1) := by
      have hm := congrFun (congrFun σ_d.mul_inv i) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hm; fin_cases i <;> simpa [Matrix.one_apply] using hm
    change (cuspRowAct σ_d ⟨(σ_d.1 i 0, σ_d.1 i 1), _⟩).1.1 * _ = _ * (cuspRowAct σ_d _).1.2
    simp only [cuspRowAct, h0, h1]
  let eTop : P1Cusp F₀ := Quotient.mk (p1CuspSetoid F₀) ⟨(1, 0), Or.inl one_ne_zero⟩
  let eBot : P1Cusp F₀ := Quotient.mk (p1CuspSetoid F₀) ⟨(0, 1), Or.inr one_ne_zero⟩
  have hN_cusps (κ : P1Cusp F₀) :
      (quadSigmaGL2 F d γ * γ) • κ = κ ↔ κ = cuspOfBottomRow σ_d ∨ κ = cuspOfTopRow σ_d := by
    have hconj : (quadSigmaGL2 F d γ * γ) • κ = κ ↔ TauCeti.diagGL ![μ₁', μ₂'] • (σ_d • κ) = σ_d • κ := by
      conv_rhs => rw [← hN_diag, mul_smul, inv_smul_smul, mul_smul]
      exact ⟨fun h ↦ by rw [h], fun h ↦ by simpa [← mul_smul] using congrArg (σ_d⁻¹ • ·) h⟩
    have hsmul_eq (κ₁ κ₂ : P1Cusp F₀) : κ₁ = κ₂ ↔ σ_d • κ₁ = σ_d • κ₂ :=
      ⟨fun h ↦ by rw [h], fun h ↦ by simpa [← mul_smul] using congrArg (σ_d⁻¹ • ·) h⟩
    rw [hconj, hsmul_eq κ (cuspOfBottomRow σ_d), hsmul_eq κ (cuspOfTopRow σ_d),
      show σ_d • cuspOfBottomRow σ_d = eBot from hσ_row 1,
      show σ_d • cuspOfTopRow σ_d = eTop from hσ_row 0]
    induction σ_d • κ using Quotient.inductionOn' with
    | h v =>
      have hdinv : (TauCeti.diagGL ![μ₁', μ₂'])⁻¹ = TauCeti.diagGL ![μ₁'⁻¹, μ₂'⁻¹] :=
        inv_eq_of_mul_eq_one_right (by ext r s; fin_cases r <;> fin_cases s <;> simp [TauCeti.diagGL_coe])
      change Quotient.mk (p1CuspSetoid F₀) (cuspRowAct (TauCeti.diagGL ![μ₁', μ₂']) v) =
        Quotient.mk (p1CuspSetoid F₀) v ↔ _
      simp only [Quotient.eq, p1CuspSetoid, cuspRowAct, hdinv, TauCeti.diagGL_coe,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
        one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      have hdiff : (μ₁'⁻¹ : F₀) - (μ₂'⁻¹ : F₀) ≠ 0 :=
        sub_ne_zero.mpr (inv_injective.ne (fun h ↦ hμ'_ne (Units.ext h)))
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hxy : v.1.1 * v.1.2 * ((μ₁'⁻¹ : F₀) - (μ₂'⁻¹ : F₀)) = 0 := by
          simp only [Units.val_inv_eq_inv_val] at h ⊢; linear_combination h
        rcases mul_eq_zero.mp (mul_eq_zero.mp hxy |>.resolve_right hdiff) with hx | hy
        · exact Or.inl (Quotient.sound (show v.1.1 * 1 = 0 * v.1.2 from by simp [hx]))
        · exact Or.inr (Quotient.sound (show v.1.1 * 0 = 1 * v.1.2 from by simp [hy]))
      · rintro (h | h)
        · have hx : v.1.1 = 0 := by have h' : v.1.1 * 1 = 0 * v.1.2 := Quotient.exact h; simpa using h'
          simp [hx]
        · have hy : v.1.2 = 0 := by have h' : v.1.1 * 0 = 1 * v.1.2 := Quotient.exact h; simpa using h'.symm
          simp [hy]
  refine ⟨hN_diag, hμ'_ne, fun κ ↦ ⟨fun hκ ↦ (hN_cusps κ).mp (by
    rw [mul_smul, hκ, ← quadSigmaCusp_smul, hκ, quadSigmaCusp_involutive F hσ]), ?_⟩⟩
  have hγ_eq : γ = (quadSigmaGL2 F d σ_d)⁻¹ * TauCeti.diagGL ![a₁, a₂] * σ_d := by rw [← hdiag]; group
  have hcusp_fix (i : Fin 2) : γ • cuspOfRow σ_d i = quadSigmaCusp F d (cuspOfRow σ_d i) := by
    let e : P1Cusp F₀ := Quotient.mk (p1CuspSetoid F₀)
      ⟨(if i = 0 then (1 : F₀) else 0, if i = 0 then (0 : F₀) else 1), by fin_cases i <;> simp⟩
    have he_σ : quadSigmaCusp F d e = e := Quotient.sound (by fin_cases i <;> simp)
    have he_diag : TauCeti.diagGL ![a₁, a₂] • e = e := by
      apply Quotient.sound
      have hdinv : (TauCeti.diagGL ![a₁, a₂])⁻¹ = TauCeti.diagGL ![a₁⁻¹, a₂⁻¹] :=
        inv_eq_of_mul_eq_one_right (by ext r s; fin_cases r <;> fin_cases s <;> simp [TauCeti.diagGL_coe])
      change (cuspRowAct (TauCeti.diagGL ![a₁, a₂]) _).1.1 * _ = _ * (cuspRowAct _ _).1.2
      simp only [cuspRowAct, hdinv, TauCeti.diagGL_coe, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      fin_cases i <;> simp
    have hrow_e : σ_d • cuspOfRow σ_d i = e := hσ_row i
    rw [hγ_eq, mul_smul, mul_smul, hrow_e, he_diag, ← he_σ, ← hrow_e, quadSigmaCusp_smul, inv_smul_smul]
  rintro (rfl | rfl)
  · exact hcusp_fix 1
  · exact hcusp_fix 0

/-- **Twisted `SL₂(F₀)` diagonalisation** of any split-hyperbolic `γ ∈ GL₂⁺(F₀)`. -/
theorem exists_sl2_twistedDiag_of_isQuadTwistedSplitHyp {d : ℕ}
    [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {γ : GL (Fin 2) (quadExtField F d)} (hγ_pos : γ ∈ GL2Plus (quadExtField F d))
    (hγ : IsQuadTwistedSplitHyp F d γ) :
    ∃ (σ_d : GL (Fin 2) (quadExtField F d)) (a₁ a₂ : (quadExtField F d)ˣ) (μ₁ μ₂ : Fˣ),
      (σ_d.det : quadExtField F d) = 1 ∧
      quadSigmaGL2 F d σ_d * γ * σ_d⁻¹ = TauCeti.diagGL ![a₁, a₂] ∧
      algebraMap F (quadExtField F d) μ₁ = quadExtGalAut F d a₁ * a₁ ∧
      algebraMap F (quadExtField F d) μ₂ = quadExtGalAut F d a₂ * a₂ ∧ μ₁ ≠ μ₂ ∧
      (∀ w : InfinitePlace (quadExtField F d),
        0 < realEmb w (a₁ : quadExtField F d) * realEmb w (a₂ : quadExtField F d)) ∧
      (∀ κ : P1Cusp (quadExtField F d), γ • κ = quadSigmaCusp F d κ ↔
        κ = cuspOfBottomRow σ_d ∨ κ = cuspOfTopRow σ_d) := by
  let F₀ := quadExtField F d
  obtain ⟨⟨t, D, hdata, τ_hyp, hτ_hyp⟩, κ₁, hκ₁⟩ := hγ
  obtain ⟨σ₁, hσ₁_det, hσ₁_cusp⟩ := exists_sl2_cuspOfBottomRow_qthd κ₁
  let M : GL (Fin 2) F₀ := quadSigmaGL2 F d σ₁ * γ * σ₁⁻¹
  have hM10 : M.1 1 0 = 0 := (quadTwisted_cuspOfBottomRow_fixed_iff F σ₁ γ).mp (hσ₁_cusp.symm ▸ hκ₁)
  have hMdet : (M.det : F₀) = M.1 0 0 * M.1 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hM10]; ring
  let a₁ : F₀ˣ := Units.mk0 (M.1 0 0) (fun h ↦ M.det.ne_zero (by rw [hMdet, h, zero_mul]))
  let a₂ : F₀ˣ := Units.mk0 (M.1 1 1) (fun h ↦ M.det.ne_zero (by rw [hMdet, h, mul_zero]))
  let b : F₀ := M.1 0 1
  obtain ⟨μ₁₀, hμ₁₀⟩ := exists_algebraMap_eq_of_quadExtGalAut_eq F h2 hσ
    (show quadExtGalAut F d (quadExtGalAut F d a₁ * a₁) = quadExtGalAut F d a₁ * a₁ by
      rw [map_mul, quadExtGalAut_sq F hσ, mul_comm])
  obtain ⟨μ₂₀, hμ₂₀⟩ := exists_algebraMap_eq_of_quadExtGalAut_eq F h2 hσ
    (show quadExtGalAut F d (quadExtGalAut F d a₂ * a₂) = quadExtGalAut F d a₂ * a₂ by
      rw [map_mul, quadExtGalAut_sq F hσ, mul_comm])
  let μ₁ : Fˣ := Units.mk0 μ₁₀ (fun h ↦ mul_ne_zero ((map_ne_zero (quadExtGalAut F d)).mpr a₁.ne_zero)
    a₁.ne_zero (by rw [← hμ₁₀, h, map_zero]))
  let μ₂ : Fˣ := Units.mk0 μ₂₀ (fun h ↦ mul_ne_zero ((map_ne_zero (quadExtGalAut F d)).mpr a₂.ne_zero)
    a₂.ne_zero (by rw [← hμ₂₀, h, map_zero]))
  let N_M : GL (Fin 2) F₀ := quadSigmaGL2 F d M * M
  have hNM_conj : N_M = σ₁ * (quadSigmaGL2 F d γ * γ) * σ₁⁻¹ := by
    simp only [N_M, M, map_mul, map_inv, quadSigmaGL2_involutive F hσ]; group
  have hNM00 : N_M.1 0 0 = quadExtGalAut F d a₁ * a₁ := by
    simp [N_M, quadSigmaGL2, Matrix.mul_apply, Fin.sum_univ_two, hM10, a₁]
  have hNM11 : N_M.1 1 1 = quadExtGalAut F d a₂ * a₂ := by
    simp [N_M, quadSigmaGL2, Matrix.mul_apply, Fin.sum_univ_two, hM10, a₂]
  have hNM10 : N_M.1 1 0 = 0 := by simp [N_M, quadSigmaGL2, Matrix.mul_apply, Fin.sum_univ_two, hM10]
  have hdata' := isQuadTwistedNormData_sigma F hσ hdata
  have ht_eq : t = (μ₁ : F) + (μ₂ : F) := (algebraMap F F₀).injective (by
    simp only [μ₁, μ₂, Units.val_mk0]
    rw [hdata'.1, map_add, hμ₁₀, hμ₂₀, ← hNM00, ← hNM11, ← Matrix.trace_fin_two, hNM_conj]
    change Matrix.trace (quadTwistedNormGL2 F d (quadSigmaGL2 F d γ)).1 =
      Matrix.trace (σ₁.1 * (quadSigmaGL2 F d γ * γ).1 * σ₁⁻¹.1)
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
    unfold quadTwistedNormGL2; rw [quadSigmaGL2_involutive F hσ, Matrix.GeneralLinearGroup.coe_mul, Matrix.trace_mul_comm])
  have hD_eq : D = (μ₁ : F) * (μ₂ : F) := (algebraMap F F₀).injective (by
    simp only [μ₁, μ₂, Units.val_mk0]
    rw [hdata'.2, map_mul, hμ₁₀, hμ₂₀, ← hNM00, ← hNM11, ← sub_zero (N_M.1 0 0 * N_M.1 1 1),
      ← mul_zero (N_M.1 0 1), ← hNM10, ← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply,
      hNM_conj]
    simp [quadTwistedNormGL2, map_mul, map_inv, mul_inv_cancel_comm, quadSigmaGL2_involutive F hσ])
  have hμ_ne : μ₁ ≠ μ₂ := fun h ↦ by
    have hsq := congrArg (realEmb τ_hyp) (show t ^ 2 = 4 * D by rw [ht_eq, hD_eq, h]; ring)
    simp only [map_pow, map_mul, map_ofNat] at hsq; linarith
  let d_μ : F₀ := algebraMap F F₀ ((μ₂ : F) - (μ₁ : F))
  have hd_μ_ne : d_μ ≠ 0 := by rw [ne_eq, map_eq_zero]; exact sub_ne_zero.mpr (fun h ↦ hμ_ne (Units.ext h.symm))
  let x : F₀ := -(quadExtGalAut F d a₁ * b + quadExtGalAut F d b * a₂) / d_μ
  let U : GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.mk'' !![1, x; 0, 1] (by simp [Matrix.det_fin_two])
  have hU_det : (U.det : F₀) = 1 := by simp [U, Matrix.det_fin_two]
  have hU_inv : U⁻¹ = Matrix.GeneralLinearGroup.mk'' !![1, -x; 0, 1] (by simp [Matrix.det_fin_two]) :=
    inv_eq_of_mul_eq_one_right (Units.ext (by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [U]))
  have hd_μ_eq : d_μ = quadExtGalAut F d a₂ * a₂ - quadExtGalAut F d a₁ * a₁ := by
    dsimp only [d_μ, μ₁, μ₂]; rw [map_sub]; exact congrArg₂ (· - ·) hμ₂₀ hμ₁₀
  have h01_zero : b + quadExtGalAut F d x * a₂ - x * a₁ = 0 := by
    have hmul_x : d_μ * x = -(quadExtGalAut F d a₁ * b + quadExtGalAut F d b * a₂) :=
      mul_div_cancel₀ _ hd_μ_ne
    have hmul_σx : d_μ * quadExtGalAut F d x = -(a₁ * quadExtGalAut F d b + b * quadExtGalAut F d a₂) := by
      dsimp only [d_μ]
      rw [← (quadExtGalAut F d).commutes ((μ₂ : F) - (μ₁ : F)), ← map_mul]
      change (quadExtGalAut F d) (d_μ * x) = _
      rw [hmul_x, map_neg, map_add, map_mul, map_mul, quadExtGalAut_sq F hσ, quadExtGalAut_sq F hσ]
    apply mul_left_cancel₀ hd_μ_ne; rw [mul_zero]
    linear_combination b * hd_μ_eq + a₂ * hmul_σx - a₁ * hmul_x
  let σ_d : GL (Fin 2) F₀ := U * σ₁
  have hσd_det : (σ_d.det : F₀) = 1 := by simp [σ_d, hU_det, hσ₁_det]
  have hdiag : quadSigmaGL2 F d σ_d * γ * σ_d⁻¹ = TauCeti.diagGL ![a₁, a₂] := by
    rw [show quadSigmaGL2 F d σ_d * γ * σ_d⁻¹ = quadSigmaGL2 F d U * M * U⁻¹ by
      simp only [σ_d, M, map_mul, mul_inv_rev]; group]
    have hU_inv_coe : (U⁻¹).1 = !![1, -x; 0, 1] := by rw [hU_inv]; rfl
    have hσU_coe : (quadSigmaGL2 F d U).1 = !![1, quadExtGalAut F d x; 0, 1] := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2, U]
    have hM_mul (i j : Fin 2) : (quadSigmaGL2 F d U * M * U⁻¹).1 i j =
        ((if i = 0 then M.1 0 0 + quadExtGalAut F d x * M.1 1 0 else M.1 1 0) * (if j = 0 then 1 else -x) +
         (if i = 0 then M.1 0 1 + quadExtGalAut F d x * M.1 1 1 else M.1 1 1) * (if j = 0 then 0 else 1)) := by
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hU_inv_coe, hσU_coe]
      fin_cases i <;> fin_cases j <;> simp
    apply Units.ext; apply Matrix.ext
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [hM_mul 0 0, hM10]; simp [a₁]
    · rw [hM_mul 0 1, hM10]
      have h0 : (if (0 : Fin 2) = 0 then M.1 0 0 + quadExtGalAut F d x * 0 else 0) = M.1 0 0 := by simp
      have h1 : (if (1 : Fin 2) = 0 then (1 : F₀) else -x) = -x := by simp
      have h2 : (if (0 : Fin 2) = 0 then M.1 0 1 + quadExtGalAut F d x * M.1 1 1 else M.1 1 1) =
          M.1 0 1 + quadExtGalAut F d x * M.1 1 1 := by simp
      have h3 : (if (1 : Fin 2) = 0 then (0 : F₀) else 1) = 1 := by simp
      have h4 : (TauCeti.diagGL ![a₁, a₂]).1 0 1 = 0 := by simp
      rw [h0, h1, h2, h3, h4]; dsimp only [a₁, a₂, b] at h01_zero; rw [Units.val_mk0, Units.val_mk0] at h01_zero; linear_combination h01_zero
    · rw [hM_mul 1 0, hM10]; simp
    · rw [hM_mul 1 1, hM10]; simp [a₂]
  have ha_pos : ∀ w : InfinitePlace F₀, 0 < realEmb w (a₁ : F₀) * realEmb w (a₂ : F₀) := fun w ↦ by
    have hdet_eq : (a₁ : F₀) * (a₂ : F₀) = (γ.det : F₀) := by
      have h1 := congrArg (fun g : GL (Fin 2) F₀ ↦ g.det) hdiag
      have hσd_σdet : (quadSigmaGL2 F d σ_d).det = 1 := Units.ext (by
        change ((quadExtGalAut F d).toRingHom.mapMatrix σ_d.1).det = 1
        rw [← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, hσd_det, map_one])
      simp only [map_mul, map_inv, hσd_σdet, show σ_d.det = 1 from Units.ext hσd_det, inv_one,
        one_mul, mul_one, TauCeti.det_diagGL, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      exact congrArg Units.val h1.symm
    rw [← map_mul, hdet_eq]
    exact NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ_pos) w (IsTotallyReal.isReal w)
  exact ⟨σ_d, a₁, a₂, μ₁, μ₂, hσd_det, hdiag, hμ₁₀, hμ₂₀, hμ_ne, ha_pos,
    (diag_fixed_cusps_of_twistedDiag_qthd F hσ hμ_ne hdiag hμ₁₀ hμ₂₀).2.2⟩

/-- Identification of `quadTwistedHypTruncDomain` with `hypTruncDomain` of `σ(γ) * γ` and
exact two-cusp height formulas on `w = σ_d • z`. -/
theorem quadTwistedHypTruncDomain_eq_two_cusps {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (c : NarrowClassGroup (quadExtField F d))
    {γ σ_d : GL (Fin 2) (quadExtField F d)} {a₁ a₂ : (quadExtField F d)ˣ} {μ₁ μ₂ : Fˣ}
    (hσ_d : (σ_d.det : quadExtField F d) = 1) (hμ_ne : μ₁ ≠ μ₂)
    (hdiag : quadSigmaGL2 F d σ_d * γ * σ_d⁻¹ = TauCeti.diagGL ![a₁, a₂])
    (ha₁ : algebraMap F (quadExtField F d) μ₁ = quadExtGalAut F d a₁ * a₁)
    (ha₂ : algebraMap F (quadExtField F d) μ₂ = quadExtGalAut F d a₂ * a₂) (T : ℝ) :
    quadTwistedHypTruncDomain F P₀ c γ T = hypTruncDomain P₀ c (quadSigmaGL2 F d γ * γ) T ∧
    (∀ κ : P1Cusp (quadExtField F d), γ • κ = quadSigmaCusp F d κ ↔
      κ = cuspOfBottomRow σ_d ∨ κ = cuspOfTopRow σ_d) ∧
    (∀ w : HilbertHalfSpace (quadExtField F d),
      siegelHeightCusp P₀ c (σ_d⁻¹ • w) (cuspOfBottomRow σ_d) =
        prodIm w * ((FractionalIdeal.absNorm (rowIdeal P₀ c (σ_d.1 1 0) (σ_d.1 1 1)) : ℝ) ^ 2)) ∧
    (∀ w : HilbertHalfSpace (quadExtField F d),
      siegelHeightCusp P₀ c (σ_d⁻¹ • w) (cuspOfTopRow σ_d) =
        ((FractionalIdeal.absNorm (rowIdeal P₀ c (σ_d.1 0 0) (σ_d.1 0 1)) : ℝ) ^ 2) /
          (prodIm w * ∏ v : InfinitePlace (quadExtField F d),
            (1 + ((w v).re / (w v).im) ^ 2))) ∧
    (FractionalIdeal.absNorm (rowIdeal P₀ c (σ_d.1 1 0) (σ_d.1 1 1)) : ℝ) *
      (FractionalIdeal.absNorm (rowIdeal P₀ c (σ_d.1 0 0) (σ_d.1 0 1)) : ℝ) ≤
      (FractionalIdeal.absNorm (periodIdeal P₀ c :
        FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d)) : ℝ) := by
  obtain ⟨hN_diag, hμ'_ne, hcusps⟩ :=
    diag_fixed_cusps_of_twistedDiag_qthd F hσ hμ_ne hdiag ha₁ ha₂
  obtain ⟨hN_cusps, hbot, htop, hprod⟩ := hypTruncDomain_eq_two_cusps P₀ c hσ_d hμ'_ne hN_diag
  refine ⟨?_, hcusps, hbot, htop, hprod⟩
  ext z; simp only [quadTwistedHypTruncDomain, hypTruncDomain, Set.mem_ofPred_eq]
  exact forall_congr' fun κ ↦ by rw [hcusps κ, hN_cusps κ]

private lemma exists_nat_mul_mem_ideal_qths {d : ℕ}
    (J : FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d))
    (hJ : J ≠ 0) (q : quadExtField F d) : ∃ N : ℕ, N ≠ 0 ∧ (N : quadExtField F d) * q ∈ J := by
  obtain ⟨y, hyJ, hy0⟩ := (J : Submodule (𝓞 (quadExtField F d)) (quadExtField F d)).ne_bot_iff.mp
    (FractionalIdeal.coeToSubmodule_eq_bot.not.mpr hJ)
  obtain ⟨ny, dy, hdy, hyd⟩ := IsFractionRing.div_surjective (A := 𝓞 (quadExtField F d)) y
  obtain ⟨nq, dq, hdq, hqd⟩ := IsFractionRing.div_surjective (A := 𝓞 (quadExtField F d)) q
  have hny_mem : (ny : quadExtField F d) ∈ J := by
    have h := (J : Submodule (𝓞 (quadExtField F d)) (quadExtField F d)).smul_mem dy hyJ
    rwa [Algebra.smul_def, ← hyd, mul_div_cancel₀ _ ((map_ne_zero_iff _
      (IsFractionRing.injective (𝓞 (quadExtField F d)) (quadExtField F d))).mpr (nonZeroDivisors.ne_zero hdy))] at h
  let d₀ : 𝓞 (quadExtField F d) := dq * ny
  have hd₀ : d₀ ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hdq) (fun h0 ↦ hy0 (by rw [← hyd, h0, map_zero, zero_div]))
  have hd₀q : (d₀ : quadExtField F d) * q ∈ J := by
    rw [show (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d)) (dq * ny) * q =
      (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d)) nq *
        (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d)) ny by
      rw [map_mul, ← hqd]; field_simp [(map_ne_zero_iff _
        (IsFractionRing.injective (𝓞 (quadExtField F d)) (quadExtField F d))).mpr (nonZeroDivisors.ne_zero hdq)]]
    exact (J : Submodule (𝓞 (quadExtField F d)) (quadExtField F d)).smul_mem nq hny_mem
  let I : Ideal (𝓞 (quadExtField F d)) := Ideal.span {d₀}
  have : Finite (𝓞 (quadExtField F d) ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I (mt Ideal.span_singleton_eq_bot.mp hd₀)
  let _ : Fintype (𝓞 (quadExtField F d) ⧸ I) := Fintype.ofFinite _; let N : ℕ := Fintype.card (𝓞 (quadExtField F d) ⧸ I)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (show (N : 𝓞 (quadExtField F d)) ∈ I by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (1 : 𝓞 (quadExtField F d) ⧸ I))))
  refine ⟨N, Fintype.card_pos.ne', ?_⟩
  rw [show (N : quadExtField F d) = (c : quadExtField F d) * (d₀ : quadExtField F d) from by
    simpa [mul_comm] using congrArg (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d)) hc, mul_assoc]
  exact (J : Submodule (𝓞 (quadExtField F d)) (quadExtField F d)).smul_mem c hd₀q

/-- Congruence ideal `M ⊆ 𝓞 F` whose positive units congruent to `1 mod M` lie in the image of the
twisted stabilizer of `y`. -/
lemma exists_ideal_subset_range_quadStab {d : ℕ} [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d))
    {y : QuadTwistedQuot F d 𝔫} {σ_d : GL (Fin 2) (quadExtField F d)} {a₁ a₂ : (quadExtField F d)ˣ}
    (hdiag : quadSigmaGL2 F d σ_d * (QuadTwistedQuot.out F y).1 * σ_d⁻¹ = TauCeti.diagGL ![a₁, a₂]) :
    ∃ M : Ideal (𝓞 F), M ≠ ⊥ ∧ ∀ ε : NumberField.totallyPositiveIntegerUnits (K := F), (ε.1 : 𝓞 F) - 1 ∈ M →
      ∃ s : MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y,
        (σ_d * s.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1 =
          algebraMap F (quadExtField F d) ((ε.1 : 𝓞 F) : F) := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫
  have h𝔫₀_ne : (𝔫₀.1 : FractionalIdeal (𝓞 F₀)⁰ F₀) ≠ 0 := by rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫₀.2
  obtain ⟨N₀₀, hN₀₀, h00⟩ := exists_nat_mul_mem_ideal_qths F 1 one_ne_zero (σ_d⁻¹.1 0 0 * σ_d.1 0 0)
  obtain ⟨N₀₁, hN₀₁, h01⟩ := exists_nat_mul_mem_ideal_qths F (periodIdeal P₀ c : FractionalIdeal (𝓞 F₀)⁰ F₀) (periodIdeal P₀ c).ne_zero (σ_d⁻¹.1 0 0 * σ_d.1 0 1)
  obtain ⟨N₁₀, hN₁₀, h10⟩ := exists_nat_mul_mem_ideal_qths F _ (mul_ne_zero (inv_ne_zero (periodIdeal P₀ c).ne_zero) h𝔫₀_ne) (σ_d⁻¹.1 1 0 * σ_d.1 0 0)
  obtain ⟨N₁₁, hN₁₁, h11⟩ := exists_nat_mul_mem_ideal_qths F (𝔫₀.1 : FractionalIdeal (𝓞 F₀)⁰ F₀) h𝔫₀_ne (σ_d⁻¹.1 1 0 * σ_d.1 0 1)
  let N : ℕ := N₀₀ * N₀₁ * N₁₀ * N₁₁
  have hN_ne : (N : 𝓞 F) ≠ 0 := by rw [ne_eq, Nat.cast_eq_zero]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN₀₀ hN₀₁) hN₁₀) hN₁₁
  refine ⟨Ideal.span {(N : 𝓞 F)}, mt Ideal.span_singleton_eq_bot.mp hN_ne, fun ε hsub ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hsub
  let ε₀ : F₀ˣ := Units.map (algebraMap F F₀).toMonoidHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε.1)
  let g : GL (Fin 2) F₀ := σ_d⁻¹ * TauCeti.diagGL ![ε₀, 1] * σ_d
  have hg_entry (i j : Fin 2) : g.1 i j = (if i = j then (1 : F₀) else 0) + ((ε₀ : F₀) - 1) * (σ_d⁻¹.1 i 0 * σ_d.1 0 j) := by
    have hid := congrFun (congrFun σ_d⁻¹.mul_inv i) j; rw [inv_inv] at hid; simp only [Matrix.one_apply] at hid
    simp only [g, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.diagGL_coe, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, zero_add, Units.val_one] at hid ⊢; rw [← hid]; ring
  have hmul_mem (J : FractionalIdeal (𝓞 F₀)⁰ F₀) (a b : ℕ) (q : F₀) (hq : (a : F₀) * q ∈ J) (hN_eq : N = a * b) :
      ((ε₀ : F₀) - 1) * q ∈ J := by
    have hε_sub : (ε₀ : F₀) - 1 = ((algebraMap (𝓞 F) (𝓞 F₀) r : 𝓞 F₀) : F₀) * (N : F₀) := by
      simpa [ε₀, mul_comm, ← IsScalarTower.algebraMap_apply (𝓞 F) F F₀, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 F₀) F₀] using
        congrArg (algebraMap (𝓞 F₀) F₀) (congrArg (algebraMap (𝓞 F) (𝓞 F₀)) hr)
    rw [hε_sub, hN_eq, Nat.cast_mul, show ((algebraMap (𝓞 F) (𝓞 F₀) r : 𝓞 F₀) : F₀) * ((a : F₀) * (b : F₀)) * q =
      ((algebraMap (𝓞 F) (𝓞 F₀) r * (b : 𝓞 F₀) : 𝓞 F₀)) • ((a : F₀) * q) by simp [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ _ hq
  have h1m : (1 : F₀) ∈ (1 : FractionalIdeal (𝓞 F₀)⁰ F₀) := FractionalIdeal.one_mem_one _
  have hdet_g : g.det = ε₀ := by
    simp only [g, map_mul, map_inv, TauCeti.det_diagGL, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    rw [mul_comm (σ_d.det)⁻¹ ε₀, mul_assoc, inv_mul_cancel, mul_one]
  have hg_mem : g ∈ Gamma P₀ 𝔫₀ c := by
    rw [mem_Gamma_iff]; have h11' : g.1 1 1 - 1 ∈ (𝔫₀.1 : FractionalIdeal (𝓞 F₀)⁰ F₀) := by
      rw [hg_entry 1 1, ite_eq_left rfl, add_sub_cancel_left]; exact hmul_mem _ N₁₁ (N₀₀ * N₀₁ * N₁₀) _ h11 (by simp [N]; ring)
    refine ⟨?_, ?_, ?_, ?_, ?_, h11', ⟨Units.map (algebraMap (𝓞 F) (𝓞 F₀)).toMonoidHom ε.1, Units.ext (by
      change (algebraMap (𝓞 F₀) F₀) (algebraMap (𝓞 F) (𝓞 F₀) (ε.1 : 𝓞 F)) = (g.det : F₀)
      rw [hdet_g, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 F₀) F₀, IsScalarTower.algebraMap_apply (𝓞 F) F F₀]; rfl)⟩⟩
    · rw [mem_GL2Plus_iff, hdet_g, NumberField.isTotallyPositive_iff]; intro w _
      change 0 < realEmb w (algebraMap F F₀ ((ε.1 : 𝓞 F) : F)); rw [realEmb_algebraMap_comap_qths]; exact tp_pos_qths F ε _
    · rw [hg_entry 0 0, ite_eq_left rfl]; exact Submodule.add_mem _ h1m (hmul_mem _ N₀₀ (N₀₁ * N₁₀ * N₁₁) _ h00 (by simp [N]; ring))
    · rw [hg_entry 0 1, ite_eq_right zero_ne_one, zero_add]; exact hmul_mem _ N₀₁ (N₀₀ * N₁₀ * N₁₁) _ h01 (by simp [N]; ring)
    · rw [hg_entry 1 0, ite_eq_right one_ne_zero, zero_add]; exact hmul_mem _ N₁₀ (N₀₀ * N₀₁ * N₁₁) _ h10 (by simp [N]; ring)
    · rw [show g.1 1 1 = 1 + (g.1 1 1 - 1) by ring]; exact Submodule.add_mem _ h1m (FractionalIdeal.coeIdeal_le_one h11')
  have hσ_diag_ε : quadSigmaGL2 F d (TauCeti.diagGL ![ε₀, 1]) = TauCeti.diagGL ![ε₀, 1] := by
    apply Units.ext; apply Matrix.ext; intro i j; dsimp only [ε₀, F₀]; fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2, (quadExtGalAut F d).commutes]
  have hgy : quadSigmaGL2 F d g * (QuadTwistedQuot.out F y).1 * g⁻¹ = (QuadTwistedQuot.out F y).1 := by
    have hcomm : TauCeti.diagGL ![ε₀, 1] * TauCeti.diagGL ![a₁, a₂] = TauCeti.diagGL ![a₁, a₂] * TauCeti.diagGL ![ε₀, 1] := by
      apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_coe, mul_comm]
    have hγ_eq : (QuadTwistedQuot.out F y).1 = (quadSigmaGL2 F d σ_d)⁻¹ * TauCeti.diagGL ![a₁, a₂] * σ_d := by rw [← hdiag]; group
    rw [show quadSigmaGL2 F d g * (QuadTwistedQuot.out F y).1 * g⁻¹ =
      (quadSigmaGL2 F d σ_d)⁻¹ * (TauCeti.diagGL ![ε₀, 1] * TauCeti.diagGL ![a₁, a₂] * (TauCeti.diagGL ![ε₀, 1])⁻¹) * σ_d by
      simp only [g, map_mul, map_inv, hσ_diag_ε, ← hdiag]; group, hcomm, mul_inv_cancel_right, ← hγ_eq]
  let q : projGamma P₀ 𝔫₀ c := QuotientGroup.mk ⟨g, hg_mem⟩
  have hqs : q ∈ MulAction.stabilizer (projGamma P₀ 𝔫₀ c) y := by
    show q • y = y; rw [← QuadTwistedQuot.mk_out F y]; change QuadTwistedQuot.mk F 𝔫 (quadTwistedConjPlus F ⟨g, hg_mem.1⟩ _) = _
    congr 1; exact Subtype.ext hgy
  refine ⟨⟨q, hqs⟩, ?_⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫₀).subgroupOf (Gamma P₀ 𝔫₀ c)) ⟨g, hg_mem⟩
  obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp a.2
  rw [show σ_d * (⟨q, hqs⟩ : MulAction.stabilizer (projGamma P₀ 𝔫₀ c) y).1.out.1 * σ_d⁻¹ =
      TauCeti.diagGL ![ε₀, 1] * Matrix.GeneralLinearGroup.scalar (Fin 2) α from by
    rw [show (⟨q, hqs⟩ : MulAction.stabilizer (projGamma P₀ 𝔫₀ c) y).1.out.1 = g * Matrix.GeneralLinearGroup.scalar (Fin 2) α from by
      simpa [← hα] using congrArg (fun x : Gamma P₀ 𝔫₀ c ↦ x.1) ha,
      show σ_d * (g * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * σ_d⁻¹ =
        σ_d * g * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ_d⁻¹) by simp only [mul_assoc], ← scalar_inv_comm_qths F σ_d α]
    simp [g]; group]; simp [ε₀]; rfl

end Lib.HilbertGalois
