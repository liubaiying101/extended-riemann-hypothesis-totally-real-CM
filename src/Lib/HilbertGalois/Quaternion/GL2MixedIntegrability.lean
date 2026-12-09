module

public import Lib.HilbertGalois.Quaternion.GL2Trichotomy
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.BergmanPoincareBall
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballInt
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Data.Matrix.Countable
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Global `L¹` integrability of irreducible/mixed hyperbolic orbits on `hilbertQuotMeasure`

Round-7 ticket:
* `offDiag_of_isMixedOrIrredHyp`: every `γ ∈ GL₂⁺(F)` satisfying `IsMixedOrIrredHyp γ` has no
  `F`-eigenvalues and hence satisfies `(σ * γ * σ⁻¹).1 1 0 ≠ 0` for all `σ ∈ GL₂(F)`.
* `lintegral_mixed_quotMeasure_lt_top`: combines compact `siegelTruncSet` bound
  (`bergmanDiag_norm_bound_siegelTruncSet`), finite cusp orbits (`finite_cuspOrbits`), and
  `lintegral_cuspHoroball_offDiag_lt_top` to prove global `L¹` integrability on `hilbertQuotMeasure`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma conj_trace_det (σ γ : GL (Fin 2) F) :
    Matrix.trace ((σ * γ * σ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) ∧
    ((σ * γ * σ⁻¹ : GL (Fin 2) F).det : F) = (γ.det : F) := by
  refine ⟨?_, congrArg Units.val (by simp only [map_mul, map_inv, mul_inv_cancel_comm])⟩
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    show σ⁻¹.1 * σ.1 = 1 from by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl,
    Matrix.one_mul]

/-- Every `γ ∈ GL₂⁺(F)` satisfying `IsMixedOrIrredHyp γ` has no `F`-eigenvalues and hence fixes no
cusp in `P¹(F)`. -/
theorem offDiag_of_isMixedOrIrredHyp {γ : GL (Fin 2) F} (hγ_pos : γ ∈ GL2Plus F)
    (hγ : IsMixedOrIrredHyp γ) (σ : GL (Fin 2) F) : (σ * γ * σ⁻¹).1 1 0 ≠ 0 := by
  intro h10
  set M : Matrix (Fin 2) (Fin 2) F := ((σ * γ * σ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  obtain ⟨htr_conj, hdet_conj⟩ := conj_trace_det σ γ
  have htr : Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = M 0 0 + M 1 1 := by
    rw [← htr_conj, Matrix.trace_fin_two]
  have hdet : (γ.det : F) = M 0 0 * M 1 1 := by
    rw [← hdet_conj, show ((σ * γ * σ⁻¹ : GL (Fin 2) F).det : F) = M.det from rfl,
      Matrix.det_fin_two, h10, mul_zero, sub_zero]
  have hne : M 0 0 ≠ M 1 1 := by
    intro heq
    obtain ⟨τ, hτ⟩ := hγ.1
    rw [IsHyperbolicAtPlace, htr, hdet, heq] at hτ
    simp only [map_add, map_mul] at hτ
    linarith [sq_nonneg (realEmb τ (M 1 1))]
  apply hγ.2
  refine ⟨hγ_pos, M 0 0, M 1 1, hne, ?_⟩
  rw [Matrix.charpoly_fin_two, htr,
    show (γ : Matrix (Fin 2) (Fin 2) F).det = (γ.det : F) from rfl, hdet]
  simp only [map_add, map_mul]; ring

private lemma isMixedOrIrredHyp_mul_scalar {g : GL (Fin 2) F} (α : Fˣ) :
    IsMixedOrIrredHyp (g * Matrix.GeneralLinearGroup.scalar (Fin 2) α) ↔ IsMixedOrIrredHyp g := by
  let h_fwd : ∀ (x : GL (Fin 2) F) (u : Fˣ),
      IsMixedOrIrredHyp x → IsMixedOrIrredHyp (x * Matrix.GeneralLinearGroup.scalar (Fin 2) u) := by
    intro x u hx
    have htr : Matrix.trace ((x * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) = (u : F) * Matrix.trace (x : Matrix (Fin 2) (Fin 2) F) := by
      simp [Matrix.trace_fin_two, Matrix.GeneralLinearGroup.coe_scalar, mul_add]; ring
    have hdet : ((x * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) F).det : F) =
        (u : F) ^ 2 * (x.det : F) := by
      simp [map_mul, sq, mul_comm]
    refine ⟨?_, ?_⟩
    · obtain ⟨τ, hτ⟩ := hx.1
      refine ⟨τ, ?_⟩
      rw [IsHyperbolicAtPlace, htr, hdet, map_mul, map_mul, map_pow, mul_pow]
      have hu2 : 0 < (realEmb τ (u : F)) ^ 2 :=
        sq_pos_of_ne_zero ((map_ne_zero (realEmb τ)).mpr u.ne_zero)
      have hlt := mul_lt_mul_of_pos_left hτ hu2
      linarith
    · rintro ⟨hxs_pos, μ₁, μ₂, hne, hchar⟩
      apply hx.2
      have hx_pos : x ∈ GL2Plus F := by
        rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]
        intro w hw
        have hpos := NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hxs_pos) w hw
        rw [hdet, map_mul, map_pow] at hpos
        exact pos_of_mul_pos_right hpos (sq_nonneg _)
      have hchar' : Polynomial.X ^ 2 -
            Polynomial.C ((u : F) * Matrix.trace (x : Matrix (Fin 2) (Fin 2) F)) * Polynomial.X +
            Polynomial.C ((u : F) ^ 2 * (x.det : F)) =
          Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) := by
        calc Polynomial.X ^ 2 -
              Polynomial.C ((u : F) * Matrix.trace (x : Matrix (Fin 2) (Fin 2) F)) * Polynomial.X +
              Polynomial.C ((u : F) ^ 2 * (x.det : F))
            = ((x * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) F) :
                Matrix (Fin 2) (Fin 2) F).charpoly := by
              rw [Matrix.charpoly_fin_two,
                show ((x * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) F) :
                  Matrix (Fin 2) (Fin 2) F).det =
                  ((x * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) F).det : F) from rfl,
                htr, hdet]
          _ = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := hchar
          _ = Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) := by
              simp only [map_add, map_mul]; ring
      have htr_eq : (u : F) * Matrix.trace (x : Matrix (Fin 2) (Fin 2) F) = μ₁ + μ₂ := by
        have hc := congrArg (fun p : Polynomial F ↦ p.coeff 1) hchar'
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
        norm_num at hc; linear_combination -hc
      have hdet_eq : (u : F) ^ 2 * (x.det : F) = μ₁ * μ₂ := by
        have hc := congrArg (fun p : Polynomial F ↦ p.coeff 0) hchar'
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
        norm_num at hc; exact hc
      refine ⟨hx_pos, (u⁻¹ : Fˣ) * μ₁, (u⁻¹ : Fˣ) * μ₂,
        fun h ↦ hne (by simpa using congrArg ((u : F) * ·) h), ?_⟩
      rw [Matrix.charpoly_fin_two, show (x : Matrix (Fin 2) (Fin 2) F).det = (x.det : F) from rfl]
      have htr1 : Matrix.trace (x : Matrix (Fin 2) (Fin 2) F) = (u⁻¹ : Fˣ) * μ₁ + (u⁻¹ : Fˣ) * μ₂ := by
        calc Matrix.trace (x : Matrix (Fin 2) (Fin 2) F)
            = (u⁻¹ : Fˣ) * ((u : F) * Matrix.trace (x : Matrix (Fin 2) (Fin 2) F)) := by simp
          _ = (u⁻¹ : Fˣ) * μ₁ + (u⁻¹ : Fˣ) * μ₂ := by rw [htr_eq]; ring
      have hdet1 : (x.det : F) = ((u⁻¹ : Fˣ) * μ₁) * ((u⁻¹ : Fˣ) * μ₂) := by
        calc (x.det : F) = ((u⁻¹ : Fˣ) : F) ^ 2 * ((u : F) ^ 2 * (x.det : F)) := by
              rw [← mul_assoc, ← mul_pow]; simp
          _ = ((u⁻¹ : Fˣ) * μ₁) * ((u⁻¹ : Fˣ) * μ₂) := by rw [hdet_eq]; ring
      rw [htr1, hdet1]; simp only [map_add, map_mul]; ring
  refine ⟨fun h ↦ ?_, h_fwd g α⟩
  have h1 := h_fwd (g * Matrix.GeneralLinearGroup.scalar (Fin 2) α) α⁻¹ h
  rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h1

private lemma isMixedOrIrredHyp_conj (δ g : GL (Fin 2) F) :
    IsMixedOrIrredHyp (δ * g * δ⁻¹) ↔ IsMixedOrIrredHyp g := by
  obtain ⟨htr, hdet⟩ := conj_trace_det δ g
  have hpos : δ * g * δ⁻¹ ∈ GL2Plus F ↔ g ∈ GL2Plus F := by simp only [mem_GL2Plus_iff, hdet]
  have hchar : ((δ * g * δ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).charpoly =
      (g : Matrix (Fin 2) (Fin 2) F).charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two,
      show ((δ * g * δ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
        ((δ * g * δ⁻¹ : GL (Fin 2) F).det : F) from rfl,
      show (g : Matrix (Fin 2) (Fin 2) F).det = (g.det : F) from rfl, htr, hdet]
  simp only [IsMixedOrIrredHyp, IsHyperbolicAtPlace, IsHyperbolicGL2, htr, hdet, hpos, hchar]

private lemma bergmanDiag_pGamma_smul_norm (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c : NarrowClassGroup F)
    (q : projGamma P 𝔫 c) (γ : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) :
    ‖bergmanDiag P k φ c (q • γ).out.1 (q • z)‖ = ‖bergmanDiag P k φ c γ.out.1 z‖ ∧
      (IsMixedOrIrredHyp (q • γ).out.1 ↔ IsMixedOrIrredHyp γ.out.1) := by
  have hq_smul : q • z = q.out.1 • z := (projGamma_smul_val P 𝔫 c q z).1
  have hconj_pos : q.out.1 * γ.out.1 * q.out.1⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp γ.out.2
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F))
    ⟨q.out.1 * γ.out.1 * q.out.1⁻¹, hconj_pos⟩
  have hqγ_eq : (q • γ).out.1 = (q.out.1 * γ.out.1 * q.out.1⁻¹) * a.1.1 := by
    have h1 : q • γ = QuotientGroup.mk ⟨q.out.1 * γ.out.1 * q.out.1⁻¹, hconj_pos⟩ := by
      conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' γ]
      exact Quotient.liftOn₂'_mk'' _ _ q.out γ.out
    rw [h1]; exact congrArg Subtype.val ha
  obtain ⟨⟨α, hα⟩, haK⟩ := a.2
  have hα' : a.1.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
  have haK' : diagEmb a.1.1 ∈ K1 𝔫 := haK
  have ha_cent : a.1.1 ∈ Subgroup.center (GL (Fin 2) F) :=
    Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
      simp [hα', Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  have ha_comm : diagEmb a.1.1 * componentRep P c = componentRep P c * diagEmb a.1.1 :=
    Units.ext (Matrix.ext fun i j ↦ by
      simp [diagEmb, hα', Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal,
        Matrix.diagonal_mul, mul_comm])
  have ha_smul : a.1.1 • (q.out.1 • z) = q.out.1 • z := smul_eq_self_of_mem_center ha_cent _
  have h_aut : ‖automorphyFactor (k : ℤ) ((q.out.1 * γ.out.1 * q.out.1⁻¹) * a.1.1) (q.out.1 • z)‖ =
      ‖automorphyFactor (k : ℤ) (q.out.1 * γ.out.1 * q.out.1⁻¹) (q.out.1 • z)‖ := by
    have h1 := congrArg Complex.re (prodIm_smul_eq k (mul_mem hconj_pos a.1.2) (q.out.1 • z))
    have h2 := congrArg Complex.re (prodIm_smul_eq k hconj_pos (q.out.1 • z))
    rw [mul_smul, ha_smul] at h1
    have hsq (g : GL (Fin 2) F) :
        (automorphyFactor (k : ℤ) g (q.out.1 • z) * conj (automorphyFactor (k : ℤ) g (q.out.1 • z)) *
          ((prodIm (q.out.1 • z)) ^ k : ℂ)).re =
          ‖automorphyFactor (k : ℤ) g (q.out.1 • z)‖ ^ 2 * (prodIm (q.out.1 • z)) ^ k := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    rw [hsq] at h1 h2
    have hpos : 0 < (prodIm (q.out.1 • z)) ^ k := pow_pos (prod_im_pos _) k
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (mul_right_cancel₀ hpos.ne' (h1.symm.trans h2))
  have hφ_a : φ ((componentRep P c)⁻¹ * diagEmb ((q.out.1 * γ.out.1 * q.out.1⁻¹) * a.1.1) * componentRep P c) =
      φ ((componentRep P c)⁻¹ * diagEmb (q.out.1 * γ.out.1 * q.out.1⁻¹) * componentRep P c) := by
    have hEq : (componentRep P c)⁻¹ * (diagEmb (q.out.1 * γ.out.1 * q.out.1⁻¹) * diagEmb a.1.1) *
        componentRep P c =
        ((componentRep P c)⁻¹ * diagEmb (q.out.1 * γ.out.1 * q.out.1⁻¹) * componentRep P c) *
          diagEmb a.1.1 := by
      simp only [mul_assoc, ha_comm]
    rw [map_mul, hEq, hφ.2.1 _ haK']
  refine ⟨?_, ?_⟩
  · rw [hq_smul, hqγ_eq]
    have hmul_a : ‖bergmanDiag P k φ c ((q.out.1 * γ.out.1 * q.out.1⁻¹) * a.1.1) (q.out.1 • z)‖ =
        ‖bergmanDiag P k φ c (q.out.1 * γ.out.1 * q.out.1⁻¹) (q.out.1 • z)‖ := by
      simp only [bergmanDiag, bergmanDiagArch, norm_mul, Complex.norm_conj, hφ_a, mul_smul, ha_smul, h_aut]
    rw [hmul_a, bergmanDiag_conj_smul P k 𝔫 hφ c q.out.2 γ.out.2 z]
  · rw [hqγ_eq, hα', isMixedOrIrredHyp_mul_scalar, isMixedOrIrredHyp_conj]

private lemma continuous_bergmanDiag (P : PolarizationData F) (k : ℕ)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c : NarrowClassGroup F) (γ : GL (Fin 2) F) :
    Continuous (fun z ↦ bergmanDiag P k φ c γ z) := by
  simp only [bergmanDiag, bergmanDiagArch, bergmanKernel, automorphyFactor, bergmanFactor1D, prodIm]
  have hbf (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦
      (((z τ : ℂ) - conj ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ (((UpperHalfPlane.continuous_coe.comp (continuous_apply τ)).sub
      (Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul (toGLReal τ γ)).comp (continuous_apply τ))))).div_const _) _
      fun z ↦ Or.inl (div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hden (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦
      (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp
      (continuous_apply τ))).add continuous_const) _ fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have him : Continuous fun z : HilbertHalfSpace F ↦ ((∏ τ, (z τ).im : ℝ) : ℂ) ^ k := by
    simp_rw [Complex.ofReal_prod]
    have _ (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦ ((z τ).im : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp (continuous_apply τ))
    fun_prop
  exact continuous_const.mul (((continuous_const.mul (by fun_prop)).mul
    (Complex.continuous_conj.comp (continuous_const.mul (by fun_prop)))).mul him)

/-- Global `L¹` integrability of the `IsMixedOrIrredHyp` diagonal Bergman norm sum over
`hilbertQuotMeasure P 𝔫 c`. -/
theorem lintegral_mixed_quotMeasure_lt_top (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) :
    ∫⁻ z, (∑' y : {y : GL2PlusQuot 𝔫 // IsMixedOrIrredHyp y.out.1},
      ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ) ∂(hilbertQuotMeasure P 𝔫 c) < ⊤ := by
  let _ := ‹NumberField.IsTotallyReal F›
  have : Countable F := Function.Injective.countable (Module.Free.chooseBasis ℚ F).equivFun.injective
  have : Countable (GL (Fin 2) F) := Function.Injective.countable Units.val_injective
  have : Countable (GL2PlusQuot 𝔫) := Function.Surjective.countable QuotientGroup.mk_surjective
  have : Countable (P1Cusp F) := Function.Surjective.countable Quotient.mk''_surjective
  let T₀ : ℝ := (FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) + 1
  have hT₀ : (FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) < T₀ := lt_add_one _
  let F_sum : HilbertHalfSpace F → ℝ≥0∞ := fun z ↦
    ∑' y : {y : GL2PlusQuot 𝔫 // IsMixedOrIrredHyp y.out.1}, ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ
  have hF_meas : Measurable F_sum := by
    dsimp only [F_sum]
    have _ := fun y : {y : GL2PlusQuot 𝔫 // IsMixedOrIrredHyp y.out.1} ↦
      (continuous_bergmanDiag P k φ c y.1.out.1).measurable.eNorm
    fun_prop
  have hF_inv (δ : projGamma P 𝔫 c) (z : HilbertHalfSpace F) : F_sum (δ • z) = F_sum z := by
    let e : {y : GL2PlusQuot 𝔫 // IsMixedOrIrredHyp y.out.1} ≃
        {y : GL2PlusQuot 𝔫 // IsMixedOrIrredHyp y.out.1} :=
      { toFun := fun y ↦ ⟨δ • y.1, (bergmanDiag_pGamma_smul_norm P k 𝔫 hφ c δ y.1 z).2.mpr y.2⟩
        invFun := fun y ↦ ⟨δ⁻¹ • y.1, by
          have h := (bergmanDiag_pGamma_smul_norm P k 𝔫 hφ c δ (δ⁻¹ • y.1) z).2
          rw [smul_inv_smul] at h; exact h.mp y.2⟩
        left_inv := fun y ↦ Subtype.ext (inv_smul_smul δ y.1)
        right_inv := fun y ↦ Subtype.ext (smul_inv_smul δ y.1) }
    dsimp only [F_sum]; rw [← e.tsum_eq]
    refine tsum_congr fun y ↦ ?_
    change ‖bergmanDiag P k φ c (δ • y.1).out.1 (δ • z)‖ₑ = ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, (bergmanDiag_pGamma_smul_norm P k 𝔫 hφ c δ y.1 z).1]
  have hcusp_meas (κ : P1Cusp F) : MeasurableSet (cuspHoroball P c κ T₀) := by
    change MeasurableSet {z | T₀ < siegelHeightAt P c z κ.out.1.1 κ.out.1.2}
    refine measurableSet_lt measurable_const ?_
    have hprod_meas : Measurable (prodIm (F := F)) := by unfold prodIm; fun_prop
    have hden_meas : Measurable fun z : HilbertHalfSpace F ↦
        ∏ τ : InfinitePlace F,
          Complex.normSq ((realEmb τ κ.out.1.1 : ℂ) * (z τ : ℂ) + (realEmb τ κ.out.1.2 : ℂ)) := by
      fun_prop
    exact (hprod_meas.mul measurable_const).div hden_meas
  let g : P1Cusp F → HilbertHalfSpace F → ℝ≥0∞ := fun κ z ↦ (cuspHoroball P c κ T₀).indicator F_sum z
  have hg_meas (κ : P1Cusp F) : Measurable (g κ) := hF_meas.indicator (hcusp_meas κ)
  have hg_inv (δ : projGamma P 𝔫 c) (κ : P1Cusp F) (z : HilbertHalfSpace F) :
      g (δ • κ) (δ • z) = g κ z := by
    have hmem : δ • z ∈ cuspHoroball P c (δ • κ) T₀ ↔ z ∈ cuspHoroball P c κ T₀ := by
      induction δ using QuotientGroup.induction_on with
      | H δ₀ =>
        change T₀ < siegelHeightCusp P c (δ₀.1 • z) (δ₀.1 • κ) ↔ T₀ < siegelHeightCusp P c z κ
        rw [siegelHeightCusp_smul P 𝔫 c δ₀.2 z κ]
    dsimp only [g]
    by_cases hz : z ∈ cuspHoroball P c κ T₀
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz, hF_inv]
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  have hcov (z : HilbertHalfSpace F) :
      F_sum z ≤ (siegelTruncSet P c T₀).indicator F_sum z + ∑' κ : P1Cusp F, g κ z := by
    by_cases hz : z ∈ siegelTruncSet P c T₀
    · rw [Set.indicator_of_mem hz]; exact le_self_add
    · simp only [siegelTruncSet, Set.mem_ofPred_eq, not_forall, not_le] at hz
      obtain ⟨x, y, hxy, hlt⟩ := hz
      let κ : P1Cusp F := Quotient.mk (p1CuspSetoid F) ⟨(x, y), hxy⟩
      have hzκ : z ∈ cuspHoroball P c κ T₀ := by
        change T₀ < siegelHeightCusp P c z κ; rwa [siegelHeightCusp_mk]
      exact (le_trans (le_of_eq (Set.indicator_of_mem hzκ F_sum).symm)
        (le_tsum (f := fun κ' : P1Cusp F ↦ g κ' z) κ)).trans le_add_self
  have h_trunc : ∫⁻ z, (siegelTruncSet P c T₀).indicator F_sum z ∂(hilbertQuotMeasure P 𝔫 c) < ⊤ := by
    have : IsFiniteMeasure (hilbertQuotMeasure P 𝔫 c) :=
      isFiniteMeasure_quotMeasureAt (isOpen_level1 F (nonZeroDivisors.ne_zero 𝔫.2))
        (isCompact_level1 F 𝔫.1) (componentRep P c)
    obtain ⟨M, _, hM⟩ := bergmanDiag_norm_bound_siegelTruncSet P hk 𝔫 hφ c T₀
    have hpt : ∀ z, (siegelTruncSet P c T₀).indicator F_sum z ≤ ENNReal.ofReal M := fun z ↦ by
      by_cases hz : z ∈ siegelTruncSet P c T₀
      · rw [Set.indicator_of_mem hz]
        have h1 : F_sum z ≤ ∑' γ : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c γ.out.1 z‖ₑ := by
          dsimp only [F_sum]
          exact tsum_comp_le_tsum_of_injective Subtype.coe_injective
            (fun γ : GL2PlusQuot 𝔫 ↦ ‖bergmanDiag P k φ c γ.out.1 z‖ₑ)
        have hsumm : Summable fun γ : GL2PlusQuot 𝔫 ↦ ‖bergmanDiag P k φ c γ.out.1 z‖ :=
          ((summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z).mul_right
            ‖((prodIm z : ℝ) : ℂ) ^ k‖).congr fun γ ↦ by
            simp only [bergmanDiag, bergmanDiagArch, norm_mul]; ring
        have h2 : (∑' γ : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c γ.out.1 z‖ₑ) ≤ ENNReal.ofReal M := by
          simp_rw [← ofReal_norm]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm]
          exact ENNReal.ofReal_le_ofReal (hM z hz)
        exact h1.trans h2
      · rw [Set.indicator_of_notMem hz]; exact zero_le
    calc ∫⁻ z, (siegelTruncSet P c T₀).indicator F_sum z ∂(hilbertQuotMeasure P 𝔫 c)
        ≤ ∫⁻ _z, ENNReal.ofReal M ∂(hilbertQuotMeasure P 𝔫 c) := lintegral_mono hpt
      _ = ENNReal.ofReal M * hilbertQuotMeasure P 𝔫 c Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let Ω := MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F)
  have hfinΩ : Finite Ω := finite_cuspOrbits P 𝔫 c
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let eOrb : (Σ o : Ω, MulAction.orbit (projGamma P 𝔫 c) o.out) ≃ P1Cusp F :=
    { toFun := fun p ↦ p.2.1
      invFun := fun κ ↦ ⟨Quotient.mk'' κ, ⟨κ, by
        have hmem : (Quotient.mk'' κ).out ∈ MulAction.orbit (projGamma P 𝔫 c) κ :=
          MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (Quotient.mk'' κ)))
        obtain ⟨δ, hδ⟩ := MulAction.mem_orbit_iff.mp hmem
        exact MulAction.mem_orbit_iff.mpr ⟨δ⁻¹, by rw [← hδ, inv_smul_smul]⟩⟩⟩
      left_inv := fun ⟨o, ⟨κ, hκ⟩⟩ ↦ by
        have ho : Quotient.mk'' κ = o :=
          (Quotient.sound (MulAction.orbitRel_apply.mpr hκ)).trans (Quotient.out_eq o)
        subst ho; rfl
      right_inv := fun _ ↦ rfl }
  have h_cusps : ∫⁻ z, (∑' κ : P1Cusp F, g κ z) ∂(hilbertQuotMeasure P 𝔫 c) < ⊤ := by
    have hsplit : (fun z ↦ ∑' κ : P1Cusp F, g κ z) =
        fun z ↦ ∑ o : Ω, ∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, g w.1 z := funext fun z ↦ by
      rw [← eOrb.tsum_eq, tsum_sigma', tsum_fintype]; rfl
    have h_orbit_lt (o : Ω) :
        ∫⁻ z, (∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, g w.1 z) ∂(hilbertQuotMeasure P 𝔫 c) < ⊤ := by
      rw [lintegral_projGamma_orbit_eq_stabilizer P 𝔫 c hg_meas hg_inv o.out]
      let v := o.out.out
      have hσ_ex : ∃ σ : GL (Fin 2) F, σ ∈ GL2Plus F ∧ cuspOfBottomRow σ = o.out := by
        obtain ⟨σ, hdet, h10, h11⟩ :
            ∃ σ : GL (Fin 2) F, σ.det = 1 ∧ σ.1 1 0 = v.1.1 ∧ σ.1 1 1 = v.1.2 := by
          rcases v.2 with hx | hy
          · exact ⟨Matrix.GeneralLinearGroup.mk'' !![0, -v.1.1⁻¹; v.1.1, v.1.2]
                (by simp [Matrix.det_fin_two, hx]), Units.ext (by simp [Matrix.det_fin_two, hx]), by simp, by simp⟩
          · exact ⟨Matrix.GeneralLinearGroup.mk'' !![v.1.2⁻¹, 0; v.1.1, v.1.2]
                (by simp [Matrix.det_fin_two, hy]), Units.ext (by simp [Matrix.det_fin_two, hy]), by simp, by simp⟩
        refine ⟨σ, by rw [mem_GL2Plus_iff, hdet, Units.val_one]; exact NumberField.isTotallyPositive_one, ?_⟩
        change Quotient.mk (p1CuspSetoid F) ⟨(σ.1 1 0, σ.1 1 1), _⟩ = o.out
        rw [← Quotient.out_eq o.out]
        exact Quotient.sound (by change σ.1 1 0 * v.1.2 = v.1.1 * σ.1 1 1; rw [h10, h11])
      obtain ⟨σ, hσ, hκ⟩ := hσ_ex
      rw [← hκ]
      have hbound : ∫⁻ z, g (cuspOfBottomRow σ) z
            ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow σ))) ≤
          ∫⁻ z in cuspHoroball P c (cuspOfBottomRow σ) T₀,
            (∑' y : {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0},
              ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ)
            ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow σ))) := by
        rw [← lintegral_indicator (hcusp_meas (cuspOfBottomRow σ))]
        refine lintegral_mono fun z ↦ ?_
        dsimp only [g, F_sum]
        by_cases hz : z ∈ cuspHoroball P c (cuspOfBottomRow σ) T₀
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          exact tsum_comp_le_tsum_of_injective
            (f := fun y : {y : GL2PlusQuot 𝔫 // IsMixedOrIrredHyp y.out.1} ↦
              (⟨y.1, offDiag_of_isMixedOrIrredHyp y.1.out.2 y.2 σ⟩ :
                {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0}))
            (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun y : {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0} ↦
              ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ)
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      exact hbound.trans_lt (lintegral_cuspHoroball_offDiag_lt_top P hk 𝔫 hφ c hσ hT₀)
    have h_finset_lt (s : Finset Ω) :
        ∫⁻ z, (∑ o ∈ s, ∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, g w.1 z)
          ∂(hilbertQuotMeasure P 𝔫 c) < ⊤ := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert o s ho ih =>
        have h_orb_meas : Measurable fun z ↦ ∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, g w.1 z := by
          have _ := fun w : MulAction.orbit (projGamma P 𝔫 c) o.out ↦ hg_meas w.1; fun_prop
        simp_rw [Finset.sum_insert ho]; rw [lintegral_add_left h_orb_meas]
        exact ENNReal.add_lt_top.mpr ⟨h_orbit_lt o, ih⟩
    rw [hsplit]; exact h_finset_lt Finset.univ
  exact (lintegral_mono hcov).trans_lt
    ((lintegral_add_left (hF_meas.indicator (measurableSet_siegelTruncSet P c T₀)) _).symm ▸
      ENNReal.add_lt_top.mpr ⟨h_trunc, h_cusps⟩)

end Lib.HilbertGalois