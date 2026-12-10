module

public import Lib.HilbertGalois.Quaternion.GL2Trichotomy
public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
public import Lib.HilbertGalois.Quaternion.SiegelTrunc
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.GL2MixedIntegrability
import Lib.HilbertGalois.Quaternion.GL2MixedOrbit
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Data.Matrix.Countable
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Vanishing of irreducible/mixed hyperbolic orbits in the truncated Bergman trace (`k ≥ 3`)

Round-7 thin assembly ticket:
* Passes `T → ∞` via DCT using `lintegral_mixed_quotMeasure_lt_top` + `exists_mem_siegelTruncSet`.
* Unfolds over `projGamma P 𝔫 c`-orbits via `integral_projGamma_orbit_eq_stabilizer`.
* Kills each orbit via `integral_bergmanDiag_mixed_orbit_eq_zero`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma countable_gl2PlusQuot (𝔫 : (Ideal (𝓞 F))⁰) :
    Countable (GL2PlusQuot 𝔫) := by
  have hF : Countable F := by
    let b := Module.Basis.ofVectorSpace ℚ F
    have : Finite (Module.Basis.ofVectorSpaceIndex ℚ F) := Module.Finite.finite_basis b
    exact Function.Injective.countable b.equivFun.injective
  have hM : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstance
  have hGL : Countable (GL (Fin 2) F) :=
    Function.Injective.countable (f := fun g : GL (Fin 2) F ↦ (g.1, g⁻¹.1))
      fun g₁ g₂ h ↦ Units.ext (Prod.ext_iff.mp h).1
  exact Quotient.countable

private noncomputable def orbitSigmaEquiv (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (Σ o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫),
      MulAction.orbit (projGamma P 𝔫 c) o.out) ≃ GL2PlusQuot 𝔫 where
  toFun p := p.2.1
  invFun y := ⟨Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) y,
    ⟨y, (MulAction.orbitRel_apply).mp
      ((MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)).symm
        (Quotient.exact (Quotient.out_eq _)))⟩⟩
  left_inv := fun ⟨o, ⟨y, hy⟩⟩ ↦ by
    have hq : Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) y = o :=
      (Quotient.sound ((MulAction.orbitRel_apply).mpr hy)).trans (Quotient.out_eq o)
    cases hq; rfl
  right_inv _ := rfl

private lemma continuous_bergmanDiagArch (k : ℕ) (γ : GL (Fin 2) F) :
    Continuous (bergmanDiagArch k γ) := by
  have hcoe : ∀ τ, Continuous fun z : HilbertHalfSpace F ↦ (z τ : ℂ) :=
    fun τ ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply τ)
  have hsmul : ∀ τ, Continuous fun z : HilbertHalfSpace F ↦ ((γ • z) τ : ℂ) := fun τ ↦ by
    have : (fun z : HilbertHalfSpace F ↦ ((γ • z) τ : ℂ)) =
        fun z ↦ ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ) :=
      funext fun z ↦ by rw [HilbertModularForms.smul_apply]
    rw [this]
    exact UpperHalfPlane.continuous_coe.comp ((continuous_const_smul _).comp (continuous_apply τ))
  have hbf : ∀ τ, Continuous fun z : HilbertHalfSpace F ↦ bergmanFactor1D k (z τ) ((γ • z) τ) :=
    fun τ ↦ Continuous.zpow₀ (((hcoe τ).sub (Complex.continuous_conj.comp (hsmul τ))).div_const _) _
      fun z ↦ Or.inl <| div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hden : ∀ τ, Continuous fun z : HilbertHalfSpace F ↦
      (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) ^ (-(k : ℤ)) :=
    fun τ ↦ Continuous.zpow₀ ((continuous_const.mul (hcoe τ)).add continuous_const) _
      fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have him : Continuous (prodIm (F := F)) := by unfold prodIm; fun_prop
  have hbk : Continuous fun z : HilbertHalfSpace F ↦ bergmanKernel F k z (γ • z) := by
    unfold bergmanKernel; fun_prop
  have haut : Continuous fun z : HilbertHalfSpace F ↦ automorphyFactor (k : ℤ) γ z := by
    unfold automorphyFactor; fun_prop
  exact (hbk.mul (Complex.continuous_conj.comp haut)).mul ((Complex.continuous_ofReal.comp him).pow k)

omit [NumberField F] [IsTotallyReal F] in
private lemma charpoly_fin_two_eq_iff (A : Matrix (Fin 2) (Fin 2) F) (μ₁ μ₂ : F) :
    A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ↔
      A.trace = μ₁ + μ₂ ∧ A.det = μ₁ * μ₂ := by
  rw [Matrix.charpoly_fin_two]
  refine ⟨fun h ↦ ?_, fun ⟨htr, hdet⟩ ↦ by rw [htr, hdet, map_add, map_mul]; ring⟩
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (fun p : Polynomial F ↦ p.coeff 1) h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    one_ne_zero, sub_mul, mul_sub, Polynomial.coeff_X_mul, Polynomial.coeff_X,
    Polynomial.coeff_C_mul] at h1
  norm_num at h0 h1; exact ⟨by linear_combination -h1, h0⟩

omit [IsTotallyReal F] in
private lemma isHyperbolicGL2_conj_iff {g γ : GL (Fin 2) F} :
    IsHyperbolicGL2 (g * γ * g⁻¹) ↔ IsHyperbolicGL2 γ := by
  have hplus : g * γ * g⁻¹ ∈ GL2Plus F ↔ γ ∈ GL2Plus F := by
    simp only [mem_GL2Plus_iff, map_mul, map_inv, mul_inv_cancel_comm]
  have htr : ((g * γ * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace = γ.1.trace := by
    change Matrix.trace (g.1 * γ.1 * g.inv) = Matrix.trace γ.1
    rw [Matrix.trace_mul_comm (g.1 * γ.1) g.inv, ← mul_assoc, g.inv_val, one_mul]
  have hdet : ((g * γ * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = γ.1.det := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using
      congrArg Units.val (by simp [mul_inv_cancel_comm] : (g * γ * g⁻¹).det = γ.det)
  have hcp : (g * γ * g⁻¹ : GL (Fin 2) F).1.charpoly = γ.1.charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet]
  simp only [IsHyperbolicGL2, hplus, hcp]

private lemma isHyperbolicGL2_scalar_mul_imp {γ : GL (Fin 2) F} (hγ : IsHyperbolicGL2 γ) (a : Fˣ) :
    IsHyperbolicGL2 (γ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) := by
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) a
  have hsmul : (γ * s).1 = (a : F) • γ.1 := by
    ext i j; simp [s, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [mem_GL2Plus_iff, map_mul, Matrix.GeneralLinearGroup.det_scalar, NumberField.isTotallyPositive_iff]
    intro τ hτ; change 0 < realEmb τ ((γ.det : F) * (a : F) ^ Fintype.card (Fin 2))
    rw [map_mul, map_pow, Fintype.card_fin]
    exact mul_pos (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ.1) τ hτ)
      (sq_pos_of_ne_zero ((map_ne_zero (realEmb τ)).mpr a.ne_zero))
  · obtain ⟨μ₁, μ₂, hne, hcp⟩ := hγ.2
    obtain ⟨htr, hdet⟩ := (charpoly_fin_two_eq_iff γ.1 μ₁ μ₂).mp hcp
    exact ⟨(a : F) * μ₁, (a : F) * μ₂, fun h0 ↦ hne (mul_left_cancel₀ a.ne_zero h0),
      (charpoly_fin_two_eq_iff (γ * s).1 _ _).mpr ⟨by rw [hsmul, Matrix.trace_smul, htr, smul_eq_mul]; ring,
        by rw [hsmul, Matrix.det_smul, Fintype.card_fin, hdet]; ring⟩⟩

omit [NumberField F] in
private lemma isHyperbolicAtPlace_conj_iff {g γ : GL (Fin 2) F} (τ : InfinitePlace F) :
    IsHyperbolicAtPlace (g * γ * g⁻¹) τ ↔ IsHyperbolicAtPlace γ τ := by
  have htr : ((g * γ * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace = γ.1.trace := by
    change Matrix.trace (g.1 * γ.1 * g.inv) = Matrix.trace γ.1
    rw [Matrix.trace_mul_comm (g.1 * γ.1) g.inv, ← mul_assoc, g.inv_val, one_mul]
  have hdet : ((g * γ * g⁻¹ : GL (Fin 2) F)).det = γ.det := by simp [mul_inv_cancel_comm]
  simp only [IsHyperbolicAtPlace, htr, hdet]

omit [NumberField F] in
private lemma isHyperbolicAtPlace_scalar_mul_iff {γ : GL (Fin 2) F} (a : Fˣ) (τ : InfinitePlace F) :
    IsHyperbolicAtPlace (γ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) τ ↔
      IsHyperbolicAtPlace γ τ := by
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) a
  have hsmul : (γ * s).1 = (a : F) • γ.1 := by
    ext i j; simp [s, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have htr : ((γ * s : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace = (a : F) * γ.1.trace := by
    rw [hsmul, Matrix.trace_smul, smul_eq_mul]
  have hdet : (((γ * s : GL (Fin 2) F)).det : F) = (γ.det : F) * (a : F) ^ 2 := by
    rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Units.val_mul, Units.val_pow_eq_pow_val,
      Fintype.card_fin]
  have ha_pos : 0 < (realEmb τ (a : F)) ^ 2 := sq_pos_of_ne_zero ((map_ne_zero (realEmb τ)).mpr a.ne_zero)
  unfold IsHyperbolicAtPlace
  change 4 * realEmb τ (((γ * s : GL (Fin 2) F).det : F)) <
      (realEmb τ ((γ * s : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace) ^ 2 ↔
    4 * realEmb τ (γ.det : F) < (realEmb τ γ.1.trace) ^ 2
  rw [htr, hdet, map_mul, map_mul, map_pow]
  rw [show 4 * (realEmb τ (γ.det : F) * realEmb τ (a : F) ^ 2) =
      realEmb τ (a : F) ^ 2 * (4 * realEmb τ (γ.det : F)) by ring,
    show (realEmb τ (a : F) * realEmb τ γ.1.trace) ^ 2 =
      realEmb τ (a : F) ^ 2 * (realEmb τ γ.1.trace) ^ 2 by ring]
  exact mul_lt_mul_iff_right₀ ha_pos

omit [IsTotallyReal F] in
private lemma gl2PlusQuot_smul_eq (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) :
    ∃ a ∈ gl2CenterUnitsIn 𝔫, (δ • y).out.1 = (δ.out.1 * y.out.1 * δ.out.1⁻¹) * a := by
  let γ' : GL2Plus F := ⟨δ.out.1 * y.out.1 * δ.out.1⁻¹, by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
    exact mem_GL2Plus_iff.mp y.out.2⟩
  have hδy_mk : δ • y = QuotientGroup.mk γ' := by
    (conv_lhs => rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' y]); rfl
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) γ'
  exact ⟨a.1.1, Subgroup.mem_subgroupOf.mp a.2, by rw [hδy_mk]; exact congrArg Subtype.val ha⟩

private lemma isMixedOrIrredHyp_smul_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) :
    IsMixedOrIrredHyp (δ • y).out.1 ↔ IsMixedOrIrredHyp y.out.1 := by
  obtain ⟨a, ⟨⟨α, hα⟩, _⟩, hdy⟩ := gl2PlusQuot_smul_eq P 𝔫 c δ y
  rw [hdy, ← hα]
  have hgl2 : IsHyperbolicGL2 ((δ.out.1 * y.out.1 * δ.out.1⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) α) ↔
      IsHyperbolicGL2 y.out.1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ isHyperbolicGL2_scalar_mul_imp (isHyperbolicGL2_conj_iff.mpr h) α⟩
    have h1 := isHyperbolicGL2_scalar_mul_imp h α⁻¹
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h1
    exact isHyperbolicGL2_conj_iff.mp h1
  have hhyp : (∃ τ : InfinitePlace F, IsHyperbolicAtPlace
        ((δ.out.1 * y.out.1 * δ.out.1⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) α) τ) ↔
      ∃ τ : InfinitePlace F, IsHyperbolicAtPlace y.out.1 τ :=
    exists_congr fun τ ↦ (isHyperbolicAtPlace_scalar_mul_iff α τ).trans (isHyperbolicAtPlace_conj_iff τ)
  simp only [IsMixedOrIrredHyp, hgl2, hhyp]

private def mixedIntegrand (P : PolarizationData F) (k : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c : NarrowClassGroup F)
    (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) : ℂ :=
  if IsMixedOrIrredHyp y.out.1 then bergmanDiag P k φ c y.out.1 z else 0

private lemma mixedIntegrand_smul (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) :
    mixedIntegrand P k φ c (δ • y) (δ • z) = mixedIntegrand P k φ c y z := by
  dsimp only [mixedIntegrand]
  by_cases hy : IsMixedOrIrredHyp y.out.1
  · simp only [hy, (isMixedOrIrredHyp_smul_iff P 𝔫 c δ y).mpr hy, ↓reduceIte]
    have hδ_z : δ • z = δ.out.1 • z := by (conv_lhs => rw [← QuotientGroup.out_eq' δ]); rfl
    have hγ'_pos : δ.out.1 * y.out.1 * δ.out.1⁻¹ ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
      exact mem_GL2Plus_iff.mp y.out.2
    obtain ⟨a, ⟨⟨α, hα⟩, haK⟩, hdy⟩ := gl2PlusQuot_smul_eq P 𝔫 c δ y
    have hcomm : diagEmb a * componentRep P c = componentRep P c * diagEmb a := by
      rw [← hα]; apply Units.ext; ext i j; simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    have hφ_a : φ ((componentRep P c)⁻¹ * diagEmb ((δ.out.1 * y.out.1 * δ.out.1⁻¹) * a) * componentRep P c) =
        φ ((componentRep P c)⁻¹ * diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) * componentRep P c) := by
      rw [map_mul, show (componentRep P c)⁻¹ * (diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) * diagEmb a) *
          componentRep P c = ((componentRep P c)⁻¹ * diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) *
          componentRep P c) * diagEmb a by
        calc _ = (componentRep P c)⁻¹ * diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) *
              (diagEmb a * componentRep P c) := by group
          _ = (componentRep P c)⁻¹ * diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) *
              (componentRep P c * diagEmb a) := by rw [hcomm]
          _ = _ := by group]
      exact hφ.2.1 _ haK _
    rw [hδ_z, hdy]
    simp only [bergmanDiag, hφ_a, bergmanDiagArch_mul_center 𝔫 hZ hγ'_pos ⟨⟨α, hα⟩, haK⟩]
    exact bergmanDiag_conj_smul P k 𝔫 hφ c δ.out.2 y.out.2 z
  · simp only [hy, mt (isMixedOrIrredHyp_smul_iff P 𝔫 c δ y).mp hy, ↓reduceIte]

/-- For `k ≥ 3`, the irreducible/mixed real-hyperbolic contribution to the truncated diagonal
Bergman integral over `siegelTruncSet P c T` vanishes as `T → ∞`. -/
theorem tendsto_truncated_bergman_mixed_zero (P : PolarizationData F)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) :
    Tendsto
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup F,
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c))
      atTop
      (nhds 0) := by
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have : Countable (GL2PlusQuot 𝔫) := countable_gl2PlusQuot 𝔫
  have h_tendsto_c (c : NarrowClassGroup F) :
      Tendsto (fun T : ℝ ↦
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c))
        atTop (nhds 0) := by
    let μ := hilbertQuotMeasure P 𝔫 c
    let g_c : HilbertHalfSpace F → ℂ := fun z ↦
      bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ)
    have h_eq (z : HilbertHalfSpace F) : g_c z = ∑' y : GL2PlusQuot 𝔫, mixedIntegrand P k φ c y z := by
      have hsumm_raw : Summable fun γ : GL2PlusQuot 𝔫 ↦
          if IsMixedOrIrredHyp γ.out.1 then
            φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c) *
              bergmanKernel F k z (γ.out.1 • z) * conj (automorphyFactor (k : ℤ) γ.out.1 z)
          else 0 :=
        (summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z).of_norm_bounded fun γ ↦ by
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
      dsimp only [g_c, bergmanPoincareKernelOn]
      rw [← hsumm_raw.tsum_mul_right]
      refine tsum_congr fun y ↦ ?_
      dsimp only [mixedIntegrand, bergmanDiag, bergmanDiagArch]
      split_ifs <;> ring
    have hmeas_y (y : GL2PlusQuot 𝔫) : Measurable (mixedIntegrand P k φ c y) := by
      by_cases hy : IsMixedOrIrredHyp y.out.1
      · have hfn : mixedIntegrand P k φ c y = fun z ↦
            φ ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c) *
              bergmanDiagArch k y.out.1 z :=
          funext fun z ↦ by dsimp only [mixedIntegrand, bergmanDiag]; simp only [hy, ↓reduceIte]
        rw [hfn]; exact (continuous_const.mul (continuous_bergmanDiagArch k y.out.1)).measurable
      · have hfn : mixedIntegrand P k φ c y = fun _ ↦ 0 :=
          funext fun z ↦ by dsimp only [mixedIntegrand]; simp only [hy, ↓reduceIte]
        rw [hfn]; exact measurable_const
    have hg_meas : Measurable g_c := by
      rw [show g_c = fun z ↦ ∑' y : GL2PlusQuot 𝔫, mixedIntegrand P k φ c y z from funext h_eq]
      exact Measurable.tsum hmeas_y
    have h_enorm_eq (z : HilbertHalfSpace F) :
        ∑' y : GL2PlusQuot 𝔫, ‖mixedIntegrand P k φ c y z‖ₑ =
          ∑' y : {y : GL2PlusQuot 𝔫 // IsMixedOrIrredHyp y.out.1},
            ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ := by
      have hsub : ∑' y : {y : GL2PlusQuot 𝔫 // IsMixedOrIrredHyp y.out.1},
            ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ =
          ∑' y : GL2PlusQuot 𝔫,
            ({y : GL2PlusQuot 𝔫 | IsMixedOrIrredHyp y.out.1}).indicator
              (fun y ↦ ‖bergmanDiag P k φ c y.out.1 z‖ₑ) y :=
        tsum_subtype {y : GL2PlusQuot 𝔫 | IsMixedOrIrredHyp y.out.1}
          fun y ↦ ‖bergmanDiag P k φ c y.out.1 z‖ₑ
      rw [hsub]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : IsMixedOrIrredHyp y.out.1 <;> simp [mixedIntegrand, Set.indicator, hy]
    have h_lintegral_all :
        ∫⁻ z, (∑' y : GL2PlusQuot 𝔫, ‖mixedIntegrand P k φ c y z‖ₑ) ∂μ < ⊤ := by
      simp_rw [h_enorm_eq]
      exact lintegral_mixed_quotMeasure_lt_top P hk 𝔫 hφ c
    have hg_int : Integrable g_c μ := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖g_c z‖ₑ ∂μ < ⊤
      refine (lintegral_mono fun z ↦ ?_).trans_lt h_lintegral_all
      rw [h_eq]
      exact eNorm_tsum_le_tsum_eNorm
    have h_sum_lt : (∑' y : GL2PlusQuot 𝔫, ∫⁻ z, ‖mixedIntegrand P k φ c y z‖ₑ ∂μ) < ⊤ := by
      rw [← lintegral_tsum fun y ↦ (hmeas_y y).eNorm.aemeasurable]
      exact h_lintegral_all
    have h_global_zero : ∫ z, g_c z ∂μ = 0 := by
      let e_orb := orbitSigmaEquiv P 𝔫 c
      have hsumm_int : Summable fun y : GL2PlusQuot 𝔫 ↦ ∫ z, mixedIntegrand P k φ c y z ∂μ :=
        Summable.of_eNorm ((tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm _).trans_lt h_sum_lt).ne
      have hint_all := integral_tsum (μ := μ)
        (fun y : GL2PlusQuot 𝔫 ↦ (hmeas_y y).aestronglyMeasurable) h_sum_lt.ne
      have h_sig := (hsumm_int.comp_injective e_orb.injective).tsum_sigma'
        (fun _ ↦ (hsumm_int.comp_injective e_orb.injective).comp_injective
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
      dsimp only [Function.comp_apply] at h_sig
      have he_orb (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫))
          (w : MulAction.orbit (projGamma P 𝔫 c) o.out) : e_orb ⟨o, w⟩ = w.1 := rfl
      rw [show g_c = fun z ↦ ∑' y : GL2PlusQuot 𝔫, mixedIntegrand P k φ c y z from funext h_eq,
        hint_all, ← e_orb.tsum_eq, h_sig]
      simp_rw [he_orb]
      have h_orb_zero (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) :
          ∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, ∫ z, mixedIntegrand P k φ c w.1 z ∂μ = 0 := by
        have hinj : Function.Injective (fun w : MulAction.orbit (projGamma P 𝔫 c) o.out ↦ w.1) :=
          Subtype.coe_injective
        have hfin_o : (∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out,
            ∫⁻ z, ‖mixedIntegrand P k φ c w.1 z‖ₑ ∂μ) < ⊤ :=
          (tsum_comp_le_tsum_of_injective hinj (fun y ↦ ∫⁻ z, ‖mixedIntegrand P k φ c y z‖ₑ ∂μ)).trans_lt h_sum_lt
        have hlt_w := lintegral_tsum (μ := μ)
          fun w : MulAction.orbit (projGamma P 𝔫 c) o.out ↦ (hmeas_y w.1).eNorm.aemeasurable
        have h_orb_lt : ∫⁻ z, (∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out,
            ‖mixedIntegrand P k φ c w.1 z‖ₑ) ∂μ < ⊤ := hlt_w ▸ hfin_o
        have hint_o := integral_tsum (μ := μ)
          (fun w : MulAction.orbit (projGamma P 𝔫 c) o.out ↦ (hmeas_y w.1).aestronglyMeasurable) hfin_o.ne
        rw [← hint_o,
          (integral_projGamma_orbit_eq_stabilizer P 𝔫 c hmeas_y
            (mixedIntegrand_smul P 𝔫 hZ hφ c) o.out (Or.inl h_orb_lt)).2.2.2]
        have hstab_int := (integral_projGamma_orbit_eq_stabilizer P 𝔫 c hmeas_y
          (mixedIntegrand_smul P 𝔫 hZ hφ c) o.out (Or.inl h_orb_lt)).2.2.1
        by_cases hy : IsMixedOrIrredHyp o.out.out.1
        · have hfn : mixedIntegrand P k φ c o.out = bergmanDiag P k φ c o.out.out.1 :=
            funext fun z ↦ by dsimp only [mixedIntegrand]; simp only [hy, ↓reduceIte]
          rw [hfn] at hstab_int ⊢
          exact integral_bergmanDiag_mixed_orbit_eq_zero P hk 𝔫 hZ hφ c o.out hy.1 hstab_int
        · simp_rw [show ∀ z, mixedIntegrand P k φ c o.out z = 0 from
            fun z ↦ by dsimp only [mixedIntegrand]; simp only [hy, ↓reduceIte]]
          simp
      simp_rw [h_orb_zero, tsum_zero]
    rw [← h_global_zero]
    rw [show (fun T : ℝ ↦ ∫ z in siegelTruncSet P c T, g_c z ∂μ) =
        fun T : ℝ ↦ ∫ z, (siegelTruncSet P c T).indicator g_c z ∂μ from
      funext fun T ↦ (integral_indicator (measurableSet_siegelTruncSet P c T)).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g_c z‖)
      (Eventually.of_forall fun T ↦ hg_int.aestronglyMeasurable.indicator (measurableSet_siegelTruncSet P c T))
      (Eventually.of_forall fun T ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _)
      hg_int.norm (ae_of_all _ fun z ↦ ?_)
    obtain ⟨T₀, hT₀⟩ := exists_mem_siegelTruncSet P c z
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop T₀).mono fun T hT ↦
      (Set.indicator_of_mem (hT₀ T hT) g_c).symm)
  simp_rw [tsum_fintype]
  simpa using tendsto_finsetSum Finset.univ fun c _ ↦ h_tendsto_c c

end Lib.HilbertGalois
