module

public import Lib.HilbertModularForms.Hecke.CosetDecomp
public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Tactic.TypeStar

/-!
# Analytic level lowering and local upper-unipotent invariance

Defines `IsSupportedOnDvd` and `levelLower k 𝔭`, proves `levelRaise_levelLower_eq`,
`levelLower_levelRaise_eq`, and `qExp_const_eq_zero_of_mem_CuspForms`, and states local
upper-unipotent right-invariance `rightTranslate_upperRight_inv_of_isSupportedOnDvd` for cusp
forms supported on multiples of `𝔭`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Divisibility of `idealDiv 𝔫 𝔮` into `𝔫`. -/
theorem idealDiv_dvd_self {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h : 𝔮.1 ∣ 𝔫.1) :
    (idealDiv 𝔫 𝔮).1 ∣ 𝔫.1 :=
  ⟨𝔮.1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec h)⟩

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Predicate that `f`'s DK `q`-expansion is supported on multiples of `𝔮`. -/
def IsSupportedOnDvd (P : PolarizationData F) (k : ℤ) (𝔮 : (Ideal (𝓞 F))⁰)
    (f : AdelicFn F) : Prop :=
  ∀ 𝔪 : (Ideal (𝓞 F))⁰, ¬ 𝔮.1 ∣ 𝔪.1 → (qExp P k f).coeff 𝔪 = 0

/-- Analytic level lowering `f ↦ (N 𝔭)^{k/2} · R(diag(ϖ_𝔭, 1)) f`, the exact left/right inverse
of `levelRaise k (primeIdeal0 𝔭)` on `K₁`-invariant forms. -/
def levelLower (k : ℤ) (𝔭 : HeightOneSpectrum (𝓞 F)) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) •
    rightTranslate (diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1)

omit [IsTotallyReal F] in
private theorem local_diagGL_one_mul (a b : 𝔸ᶠ[𝓞 F, F]ˣ) :
    diagGL a 1 * diagGL b 1 = diagGL (a * b) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply]

omit [IsTotallyReal F] in
private theorem levelRaise_levelLower_aux (k : ℤ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (((Ideal.absNorm (primeIdeal0 𝔭).1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
      (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) = 1 := by
  have hpos : (0 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (by simpa [Ideal.zero_eq_bot] using 𝔭.ne_bot))
  have hv : (primeIdeal0 𝔭).1 = 𝔭.asIdeal := rfl
  rw [hv, ← Complex.ofReal_mul, ← Real.rpow_add hpos, neg_div, neg_add_cancel,
    Real.rpow_zero, Complex.ofReal_one]

theorem levelRaise_levelLower_eq {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔭 : HeightOneSpectrum (𝓞 F)) {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k (primeIdeal0 𝔭) (levelLower k 𝔭 f) = f := by
  have hu : (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔭)))⁻¹ *
      primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, toFractionalIdeal_idealIdele]
    have hp := toFractionalIdeal_primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime
    erw [hp]; exact inv_mul_cancel _
  ext z g
  simp only [levelRaise, levelLower, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, rightTranslate]
  rw [mul_comm (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ),
    levelRaise_levelLower_aux k 𝔭, one_mul, mul_assoc g, local_diagGL_one_mul]
  exact mem_invariantSubmodule_iff.mp hf.1.1.2 _ (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) z g

theorem levelLower_levelRaise_eq {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔭 : HeightOneSpectrum (𝓞 F)) {g : AdelicFn F} (hg : g ∈ ModularForms k (K1 𝔫)) :
    levelLower k 𝔭 (levelRaise k (primeIdeal0 𝔭) g) = g := by
  have hu : primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime *
      (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔭)))⁻¹ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, toFractionalIdeal_idealIdele]
    have hp := toFractionalIdeal_primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime
    erw [hp]; exact mul_inv_cancel _
  ext z h
  simp only [levelLower, levelRaise, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, rightTranslate]
  rw [levelRaise_levelLower_aux k 𝔭, one_mul, mul_assoc h, local_diagGL_one_mul]
  exact mem_invariantSubmodule_iff.mp hg.1.1.2 _ (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) z h

theorem qExp_const_eq_zero_of_mem_CuspForms (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫))
    (c : NarrowClassGroup F) : (qExp P k f).const c = 0 :=
  const_eq_zero_of_mem_CuspForms P hf c

private theorem isPeriodic_comp (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (cl : NarrowClassGroup F) :
    IsPeriodic (periodIdeal P cl) (component P cl f) := fun β hβ z ↦ by
  have hs := congrFun (component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫 cl β).mpr hβ)) z
  dsimp [unipotentAdd] at hs; erw [slash_upperRightHom] at hs; exact hs

private theorem unitInvariant_comp (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (cl : NarrowClassGroup F) {ε : (𝓞 F)ˣ}
    (hε : ε ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (z : HilbertHalfSpace F) :
    component P cl f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = component P cl f z := by
  have hεnorm : Algebra.norm ℚ ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = 1 := by
    simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε (NumberField.mem_totallyPositiveIntegerUnits.mp hε)
  have hdet : (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1).det =
      Units.map (algebraMap (𝓞 F) F).toMonoidHom ε := Units.ext (by simp [diagGLF])
  have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1)) (z w) = 1 := by
    simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
  have hs := congrFun (component_slash_eq P hf (diag_unit_mem_Gamma P 𝔫 cl hε)) z
  rw [slash, automorphyFactor, detNormFactor, hdet, hεnorm, Finset.prod_eq_one fun w _ ↦ by rw [hden w, one_zpow]] at hs; simpa using hs

private theorem mem_mul_prime_of_fourierCoeff_ne_zero (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F}
    (hf : f ∈ CuspForms k (K1 𝔫)) (hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔭) f)
    (c : NarrowClassGroup F) {b : F} (hb : b ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F))
    (hfc : fourierCoeff (periodIdeal P c) (component P c f) b ≠ 0) :
    b ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F) * (𝔭.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
  rcases fourierCoeff_support_totallyPositive (component_isHolomorphic P c hf.1) (isPeriodic_comp P hf.1 c)
      (component_isBigO P c hf.1) (fun _ hε ↦ unitInvariant_comp P hf.1 c hε) hfc with rfl | hbpos
  · exact Submodule.zero_mem _
  · have hb0 : b ≠ 0 := fun h ↦ by have := NumberField.isTotallyPositive_iff.mp hbpos (Classical.arbitrary _) (IsTotallyReal.isReal _); simp [h] at this
    set 𝔪 := idealOfPosElem P c b; have hspec := idealOfPosElem_spec P c hb hb0
    have hc : posGeneratorClass 𝔪 = c := by
      have hmk : NarrowClassGroup.mk0 𝔪 = c⁻¹ := by
        rw [← NarrowClassGroup.mk_mk0, show FractionalIdeal.mk0 F 𝔪 = toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * (P.t c)⁻¹ from
          Units.ext (by simpa [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal] using hspec), map_mul, map_inv, P.mk_t,
          ← NarrowClassGroup.mkPrincipal_apply, NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hbpos, one_mul]
      simp [posGeneratorClass, hmk]
    have hgen := posGenerator_spec P 𝔪
    have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ b = FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P 𝔪) := by
      rw [hgen.2, hc, hspec, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp
    have hu' : ((u : 𝓞 F) : F) * b = posGenerator P 𝔪 := by simpa [Units.smul_def, Algebra.smul_def] using hu
    have hupos : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
      rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]; intro w hw
      have h2 := NumberField.isTotallyPositive_iff.mp hgen.1 w hw; rw [← hu', map_mul] at h2
      exact pos_of_mul_pos_left h2 (NumberField.isTotallyPositive_iff.mp hbpos w hw).le
    have hfc_eq := hu' ▸ fourierCoeff_unit_mul (component_isHolomorphic P c hf.1) (isPeriodic_comp P hf.1 c) hupos (unitInvariant_comp P hf.1 c hupos) b
    have hnf : normFactor P k c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t c))))) _).ne'
    have hq_ne : (qExp P k f).coeff 𝔪 ≠ 0 := by
      change fourierCoeff (periodIdeal P (posGeneratorClass 𝔪)) (component P (posGeneratorClass 𝔪) f) (posGenerator P 𝔪) * normFactor P k (posGeneratorClass 𝔪) ≠ 0
      rw [hc, hfc_eq]; exact mul_ne_zero hfc hnf
    have hdvd : (primeIdeal0 𝔭).1 ∣ 𝔪.1 := by by_contra hndvd; exact hq_ne (hsupp 𝔪 hndvd)
    exact (show FractionalIdeal.spanSingleton (𝓞 F)⁰ b ≤ (P.t c : FractionalIdeal (𝓞 F)⁰ F) * (𝔭.asIdeal : FractionalIdeal (𝓞 F)⁰ F) by
      rw [hsp, hgen.2, hc, mul_comm (P.t c : FractionalIdeal (𝓞 F)⁰ F)]
      exact mul_le_mul_left ((FractionalIdeal.coeIdeal_le_coeIdeal (K := F)).mpr (Ideal.le_of_dvd hdvd)) _) (FractionalIdeal.mem_spanSingleton_self _ _)

private theorem component_addReal_eq_of_isSupportedOnDvd (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F}
    (hf : f ∈ CuspForms k (K1 𝔫)) (hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔭) f) (c : NarrowClassGroup F) {β : F}
    (hβ : β ∈ ((periodIdeal P c * (FractionalIdeal.mk0 F (primeIdeal0 𝔭))⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) : component P c f (addReal β z) = component P c f z := by
  let J := periodIdeal P c * (FractionalIdeal.mk0 F (primeIdeal0 𝔭))⁻¹
  have hdualJ : FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) = (P.t c : FractionalIdeal (𝓞 F)⁰ F) * (𝔭.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.dual_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0,
      mul_inv, inv_inv, ← mul_assoc, ← FractionalIdeal.dual_eq_mul_inv, dual_periodIdeal]; rfl
  refine (hasSum_fourier (component_isHolomorphic P c hf.1) (isPeriodic_comp P hf.1 c) (component_isBigO P c hf.1)
    (fun _ hε ↦ unitInvariant_comp P hf.1 c hε) (addReal β z)).unique ((hasSum_fourier (component_isHolomorphic P c hf.1)
    (isPeriodic_comp P hf.1 c) (component_isBigO P c hf.1) (fun _ hε ↦ unitInvariant_comp P hf.1 c hε) z).congr_fun fun b ↦ ?_)
  by_cases hfc : fourierCoeff (periodIdeal P c) (component P c f) b.1 = 0
  · rw [hfc, zero_mul, zero_mul]
  · exact congrArg (_ * ·) (eF_addReal_eq (hdualJ.symm ▸ mem_mul_prime_of_fourierCoeff_ne_zero P hf hsupp c (dual_periodIdeal P c ▸ b.2) hfc) hβ z)

omit [IsTotallyReal F] in
private theorem singlePlaceGL_upperRightHom (𝔭 : HeightOneSpectrum (𝓞 F)) (x : New.LocField 𝔭) :
    singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom x) = Matrix.GeneralLinearGroup.upperRightHom (single F 𝔭 x) := by
  classical
  apply Units.ext; apply Matrix.ext; intro i j; apply DFunLike.coe_injective; funext v
  change (if h : v = 𝔭 then h ▸ (Matrix.GeneralLinearGroup.upperRightHom x : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j else if i = j then 1 else 0) = _
  by_cases hv : v = 𝔭
  · subst hv; fin_cases i <;> fin_cases j <;> simp [single_apply_self]
  · fin_cases i <;> fin_cases j <;> simp [hv, single_apply_of_ne hv]

private theorem component_rightTranslate_upperRight_eq (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F}
    (hf : f ∈ CuspForms k (K1 𝔫)) (hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔭) f)
    (c : NarrowClassGroup F) (a : New.LocInt 𝔭) (z : HilbertHalfSpace F) :
    let ϖ : New.LocField 𝔭 := ((primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭
    f z (componentRep P c * singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (ϖ⁻¹ * (a : New.LocField 𝔭)))) = f z (componentRep P c) := by
  intro ϖ; let ϖ_id := primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime
  have hϖ_toF : toFractionalIdeal ϖ_id = FractionalIdeal.mk0 F (primeIdeal0 𝔭) := toFractionalIdeal_primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime
  let x_ad : 𝔸ᶠ[𝓞 F, F] := single F 𝔭 (ϖ⁻¹ * (a : New.LocField 𝔭)); let z_ad : 𝔸ᶠ[𝓞 F, F] := (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * x_ad
  let U : Set 𝔸ᶠ[𝓞 F, F] := (fun t : 𝔸ᶠ[𝓞 F, F] ↦ (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (z_ad - t)) ⁻¹' (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  obtain ⟨β, hy⟩ := (denseRange_algebraMap (𝓞 F) F).exists_mem_open (s := U)
    ((isOpen_integralAdeles (𝓞 F) F).preimage (continuous_const.mul (continuous_const.sub continuous_id))) ⟨z_ad, by simp [U, zero_mem]⟩
  let y : 𝔸ᶠ[𝓞 F, F] := (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (z_ad - algebraMap F 𝔸ᶠ[𝓞 F, F] β); have hy_int : y ∈ integralAdeles (𝓞 F) F := hy
  have hcancel : (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * y + algebraMap F 𝔸ᶠ[𝓞 F, F] β = (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * x_ad := by
    dsimp only [y, z_ad]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]
  have hrep : componentRep P c * Matrix.GeneralLinearGroup.upperRightHom x_ad =
      diagEmb (Matrix.GeneralLinearGroup.upperRightHom β) * componentRep P c * Matrix.GeneralLinearGroup.upperRightHom y := by
    apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [componentRep, diagGL, diagEmb, Matrix.mul_apply, Fin.sum_univ_two, hcancel]
  have hϖ_int : (ϖ_id : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by rw [← toFractionalIdeal_le_one_iff, hϖ_toF, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
  have hϖx_int : (ϖ_id : 𝔸ᶠ[𝓞 F, F]) * x_ad ∈ integralAdeles (𝓞 F) F := by
    rw [mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v = 𝔭
    · subst hv; rw [single_apply_self, show (ϖ_id : 𝔸ᶠ[𝓞 F, F]) v = ϖ from rfl, ← mul_assoc, mul_inv_cancel₀ (coe_units_apply_ne_zero ϖ_id v), one_mul]; exact a.2
    · rw [single_apply_of_ne hv, mul_zero]; exact zero_mem _
  have hβ_mem : -β ∈ ((periodIdeal P c * (FractionalIdeal.mk0 F (primeIdeal0 𝔭))⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    refine Submodule.neg_mem _ ?_
    change β ∈ ((periodIdeal P c * (FractionalIdeal.mk0 F (primeIdeal0 𝔭))⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
    rw [← algebraMap_mem_finiteAdelicIdeal_iff, mem_finiteAdelicIdeal_iff (P.ϖ c * ϖ_id⁻¹) (by rw [map_mul, map_inv, P.toFractionalIdeal_ϖ, hϖ_toF]; rfl)]
    have hxy : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] β = x_ad - y := by
      dsimp only [y, z_ad]; rw [mul_sub, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; ring
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, hxy, mul_sub]; exact sub_mem hϖx_int (mul_mem hϖ_int hy_int)
  rw [singlePlaceGL_upperRightHom, apply_eq_slash_inv_component P hf.1 (by simp [mem_GL2Plus_iff]) (upperRightHom_mem_level1 hy_int 𝔫.1) hrep z,
    show (Matrix.GeneralLinearGroup.upperRightHom β)⁻¹ = Matrix.GeneralLinearGroup.upperRightHom (-β) from
      inv_eq_of_mul_eq_one_left (Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp), slash_upperRightHom]
  exact component_addReal_eq_of_isSupportedOnDvd P hf hsupp c hβ_mem z

omit [IsTotallyReal F] in
private theorem conj_upperRight_mem_K1 {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 (𝔫 * primeIdeal0 𝔭 * primeIdeal0 𝔭)) (a : New.LocInt 𝔭) :
    let ϖ : New.LocField 𝔭 := ((primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭
    ∃ (a' : New.LocInt 𝔭) (k' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), k' ∈ K1 𝔫 ∧
      u * singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (ϖ⁻¹ * (a : New.LocField 𝔭))) =
        singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (ϖ⁻¹ * (a' : New.LocField 𝔭))) * k' := by
  classical
  intro ϖ; let 𝔭0 := primeIdeal0 𝔭; let 𝔪 := 𝔫 * 𝔭0 * 𝔭0; let ϖ_id := primeUniformizer 𝔭0 𝔭.isPrime
  have hϖ_toF : toFractionalIdeal ϖ_id = FractionalIdeal.mk0 F 𝔭0 := toFractionalIdeal_primeUniformizer 𝔭0 𝔭.isPrime
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  have h𝔪_le_𝔫 : 𝔪.1 ≤ 𝔫.1 := Ideal.mul_le_left.trans Ideal.mul_le_left
  obtain ⟨hu_int, _, hu_c, _⟩ := mem_level1_iff.mp hu; let u₀₀ : New.LocField 𝔭 := (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 𝔭
  have hu₀₀_val : Valued.v u₀₀ = 1 := by
    obtain ⟨hd1, hd2⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp (det_K1 𝔪 ▸ Subgroup.mem_map_of_mem _ hu)
    have hdet1 : Valued.v ((u.det : 𝔸ᶠ[𝓞 F, F]) 𝔭) = 1 := by
      have h1 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mp (mem_integralAdeles.mp hd1 𝔭)
      have h2 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mp (mem_integralAdeles.mp hd2 𝔭); rw [valued_coe_units_inv_apply] at h2
      have h3 := mul_le_mul' (le_refl (Valued.v ((u.det : 𝔸ᶠ[𝓞 F, F]) 𝔭))) h2
      rw [mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero u.det 𝔭)), mul_one] at h3; exact le_antisymm h1 h3
    have hint_le (i j) := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mp (mem_integralAdeles.mp (hu_int i j) 𝔭)
    have hc_lt : Valued.v ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔭) < 1 :=
      lt_of_le_of_lt (valued_le_of_mem_completedIdeal (k := 1) (by simpa [𝔪, 𝔭0] using Ideal.mul_le_right) hu_c) (by simp)
    have hbc_lt : Valued.v ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 𝔭 * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔭) < 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_left' (hint_le 0 1)).trans_lt hc_lt
    have had_eq : u₀₀ * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔭 = (u.det : 𝔸ᶠ[𝓞 F, F]) 𝔭 +
        (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 𝔭 * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔭 := by
      have : (u.det : 𝔸ᶠ[𝓞 F, F]) 𝔭 = u₀₀ * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔭 -
          (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 𝔭 * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔭 := by
        simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, u₀₀]
      linear_combination -this
    have had1 : Valued.v u₀₀ * Valued.v ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔭) = 1 := by
      rw [← map_mul, had_eq, Valued.v.map_add_of_distinct_val (by rw [hdet1]; exact hbc_lt.ne'), max_eq_left (by rw [hdet1]; exact hbc_lt.le), hdet1]
    exact le_antisymm (hint_le 0 0) (by have := mul_le_of_le_one_right' (a := Valued.v u₀₀) (hint_le 1 1); rwa [had1] at this)
  have hu₀₀_ne : u₀₀ ≠ 0 := Valued.v.ne_zero_iff.mp (by rw [hu₀₀_val]; exact one_ne_zero)
  let f_α : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F := fun v ↦ if h : v = 𝔭 then h ▸ u₀₀ else 1
  have hfin_ne : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ≠ 𝔭 := Filter.eventually_cofinite.mpr (by simp)
  let α_ad : 𝔸ᶠ[𝓞 F, F] := ⟨f_α, by filter_upwards [hfin_ne] with v hv; simp [f_α, hv, one_mem]⟩
  have hα_unit : IsUnit α_ad := isUnit_iff.mpr
    ⟨fun v ↦ if hv : v = 𝔭 then by subst hv; change f_α v ≠ 0; simp [f_α, hu₀₀_ne] else by change f_α v ≠ 0; simp [f_α, hv],
     by filter_upwards [hfin_ne] with v hv; change Valued.v (f_α v) = 1; simp [f_α, hv]⟩
  let α_u : 𝔸ᶠ[𝓞 F, F]ˣ := hα_unit.unit; have hα_apply (v : HeightOneSpectrum (𝓞 F)) : (α_u : 𝔸ᶠ[𝓞 F, F]) v = f_α v := rfl
  have hα_int : α_u ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem, mem_integralAdeles, mem_integralAdeles]
    constructor <;> intro v <;> rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    · exact if hv : v = 𝔭 then by subst hv; rw [hα_apply]; simp [f_α, hu₀₀_val] else by rw [hα_apply]; simp [f_α, hv]
    · rw [valued_coe_units_inv_apply, hα_apply]; exact if hv : v = 𝔭 then by subst hv; simp [f_α, hu₀₀_val] else by simp [f_α, hv]
  let u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := u * (diagGL α_u 1)⁻¹
  have hu' : u' ∈ K1 𝔪 := (K1 𝔪).mul_mem hu ((K1 𝔪).inv_mem (diagGL_mem_K1_of_mem_integralUnits 𝔪 hα_int))
  have hdiag_inv : (diagGL α_u 1)⁻¹ = diagGL α_u⁻¹ 1 :=
    inv_eq_of_mul_eq_one_left (by rw [local_diagGL_one_mul, inv_mul_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL])
  have hu'00 : (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 𝔭 = 1 := by
    rw [show (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 = (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * ((α_u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) by
      dsimp only [u']; rw [Units.val_mul, hdiag_inv]; simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two],
      FiniteAdeleRing.mul_apply, coe_units_inv_apply, hα_apply]; simp [f_α, u₀₀, mul_inv_cancel₀ hu₀₀_ne]
  let a' : New.LocInt 𝔭 := ⟨u₀₀ * (a : New.LocField 𝔭), mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mpr hu₀₀_val.le) a.2⟩
  let x_ad : 𝔸ᶠ[𝓞 F, F] := single F 𝔭 (ϖ⁻¹ * (a : New.LocField 𝔭)); let x'_ad : 𝔸ᶠ[𝓞 F, F] := single F 𝔭 (ϖ⁻¹ * (a' : New.LocField 𝔭))
  have hcomm : diagGL α_u 1 * Matrix.GeneralLinearGroup.upperRightHom x_ad = Matrix.GeneralLinearGroup.upperRightHom x'_ad * diagGL α_u 1 := by
    have hx_eq : (α_u : 𝔸ᶠ[𝓞 F, F]) * x_ad = x'_ad := by
      apply DFunLike.coe_injective; funext v; rw [FiniteAdeleRing.mul_apply, hα_apply]
      by_cases hv : v = 𝔭
      · subst hv; simp [f_α, x_ad, x'_ad, a', single_apply_self]; ring
      · simp [f_α, x_ad, x'_ad, hv, single_apply_of_ne hv]
    apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, hx_eq]
  let k₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (Matrix.GeneralLinearGroup.upperRightHom x'_ad)⁻¹ * u' * Matrix.GeneralLinearGroup.upperRightHom x'_ad
  have hx'_fa : x'_ad ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔭0)⁻¹ := by
    rw [mem_finiteAdelicIdeal_iff ϖ_id⁻¹ (by rw [map_inv, hϖ_toF]), inv_inv, mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v = 𝔭
    · subst hv; rw [single_apply_self, show (ϖ_id : 𝔸ᶠ[𝓞 F, F]) v = ϖ from rfl, ← mul_assoc, mul_inv_cancel₀ (coe_units_apply_ne_zero ϖ_id v), one_mul]; exact a'.2
    · rw [single_apply_of_ne hv, mul_zero]; exact zero_mem _
  obtain ⟨hu'_int, hu'_inv, hu'_c, hu'_d⟩ := mem_level1_iff.mp hu'
  have hϖ_int : (ϖ_id : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by rw [← toFractionalIdeal_le_one_iff, hϖ_toF, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
  have hI𝔪_eq : FractionalIdeal.mk0 F 𝔪 = FractionalIdeal.mk0 F 𝔫 * FractionalIdeal.mk0 F 𝔭0 * FractionalIdeal.mk0 F 𝔭0 := Units.ext (by simp [𝔪, FractionalIdeal.coe_mk0])
  have hmul_fa : ∀ {z : 𝔸ᶠ[𝓞 F, F]}, z ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔪) →
      x'_ad * z ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔫 * FractionalIdeal.mk0 F 𝔭0) := fun hz ↦ by
    have h1 := mul_mem_finiteAdelicIdeal hx'_fa (hI𝔪_eq ▸ hz)
    convert h1 using 2; rw [mul_comm (FractionalIdeal.mk0 F 𝔫) (FractionalIdeal.mk0 F 𝔭0), mul_assoc, inv_mul_cancel_left, mul_comm]
  have hfa_le_𝔫 : ∀ {z : 𝔸ᶠ[𝓞 F, F]}, z ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔫 * FractionalIdeal.mk0 F 𝔭0) → z ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔫) := fun {z} hz ↦ by
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff (t * ϖ_id) (by rw [map_mul, ht, hϖ_toF])] at hz; rw [mem_finiteAdelicIdeal_iff t ht]
    rw [show ((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * z = (ϖ_id : 𝔸ᶠ[𝓞 F, F]) * ((((t * ϖ_id)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * z) by
      rw [← mul_assoc, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]]; exact mul_mem hϖ_int hz
  have hfa_int : ∀ {z : 𝔸ᶠ[𝓞 F, F]}, z ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔫) → z ∈ integralAdeles (𝓞 F) F := fun hz ↦ by
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫); rw [mem_finiteAdelicIdeal_iff t ht] at hz
    simpa [← mul_assoc] using mul_mem ((toFractionalIdeal_le_one_iff t).mp (by rw [ht, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)) hz
  have hxc_fa1 := hmul_fa (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔪0 hu'_c); have hxc_fa := hfa_le_𝔫 hxc_fa1
  have hxc_int : x'_ad * (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ integralAdeles (𝓞 F) F := hfa_int hxc_fa
  have hxxc_int : x'_ad * (x'_ad * (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) ∈ integralAdeles (𝓞 F) F :=
    hfa_int (by have h1 := mul_mem_finiteAdelicIdeal hx'_fa hxc_fa1; convert h1 using 2; rw [mul_comm (FractionalIdeal.mk0 F 𝔫), inv_mul_cancel_left])
  have hxd_int : x'_ad * ((u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) ∈ integralAdeles (𝓞 F) F :=
    hfa_int (hfa_le_𝔫 (hmul_fa (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔪0 hu'_d)))
  have hxad_sub : x'_ad * ((u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) =
      -(x'_ad * ((u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1)) := by
    apply DFunLike.coe_injective; funext v; by_cases hv : v = 𝔭
    · subst hv; simp only [FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, New.finAdele_neg_apply, hu'00]; ring
    · simp [x'_ad, FiniteAdeleRing.mul_apply, New.finAdele_neg_apply, single_apply_of_ne hv]
  have hk₀_eq : (k₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![(u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - x'_ad * (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0,
      (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 - x'_ad * ((u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) - x'_ad * (x'_ad * (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0);
      (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 + x'_ad * (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0] := by
    have hinv_ur : (Matrix.GeneralLinearGroup.upperRightHom x'_ad)⁻¹ = Matrix.GeneralLinearGroup.upperRightHom (-x'_ad) :=
      inv_eq_of_mul_eq_one_left (Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    apply Matrix.ext; intro i j; dsimp only [k₀]; rw [Units.val_mul, Units.val_mul, hinv_ur]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · ring
    · linear_combination hxad_sub
    · ring
  have hk₀_int : ∀ i j, (k₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := fun i j ↦ by
    rw [hk₀_eq]; fin_cases i <;> fin_cases j <;> dsimp only
    · exact sub_mem (hu'_int 0 0) hxc_int
    · exact sub_mem (sub_mem (hu'_int 0 1) hxd_int) hxxc_int
    · exact hu'_int 1 0
    · exact add_mem (hu'_int 1 1) hxc_int
  have hk₀_mem : k₀ ∈ K1 𝔫 := by
    rw [mem_level1_iff]
    have hdet_k₀ : k₀.det = u'.det := by dsimp only [k₀]; rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    have hdet_inv : (((k₀.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
      rw [show (((k₀.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = Matrix.det (↑u'⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) by
        rw [hdet_k₀, ← map_inv, Matrix.GeneralLinearGroup.val_det_apply], Matrix.det_fin_two]
      exact sub_mem (mul_mem (hu'_inv 0 0) (hu'_inv 1 1)) (mul_mem (hu'_inv 0 1) (hu'_inv 1 0))
    have hinv_eq : (↑k₀⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = (((k₀.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • Matrix.adjugate (k₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_unit]
    refine ⟨hk₀_int, fun i j ↦ ?_, ?_, ?_⟩
    · rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> dsimp only <;> exact mul_mem hdet_inv (by first | exact hk₀_int _ _ | exact neg_mem (hk₀_int _ _))
    · exact (Subtype.ext (by change (k₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = _; rw [hk₀_eq]; rfl) :
        (⟨_, hk₀_int 1 0⟩ : integralAdeles (𝓞 F) F) = ⟨_, hu'_int 1 0⟩) ▸ completedIdeal_mono F h𝔪_le_𝔫 hu'_c
    · exact (Subtype.ext (by change (k₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1 = _; rw [hk₀_eq]; dsimp; ring) :
        (⟨_, hk₀_int 1 1⟩ - 1 : integralAdeles (𝓞 F) F) = (⟨_, hu'_int 1 1⟩ - 1) + ⟨_, hxc_int⟩) ▸
          Ideal.add_mem _ (completedIdeal_mono F h𝔪_le_𝔫 hu'_d) ((coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0 ⟨_, hxc_int⟩).mp hxc_fa)
  refine ⟨a', k₀ * diagGL α_u 1, (K1 𝔫).mul_mem hk₀_mem (diagGL_mem_K1_of_mem_integralUnits 𝔫 hα_int), ?_⟩
  rw [singlePlaceGL_upperRightHom, singlePlaceGL_upperRightHom, show u = u' * diagGL α_u 1 by simp [u'], mul_assoc u', hcomm, ← mul_assoc u',
    ← show Matrix.GeneralLinearGroup.upperRightHom x'_ad * k₀ = u' * Matrix.GeneralLinearGroup.upperRightHom x'_ad by dsimp only [k₀]; rw [← mul_assoc, mul_inv_cancel_left], mul_assoc]

/-- A cusp form supported on multiples of `𝔭` is right-invariant under the local upper-unipotent
subgroup `[[1, 𝔭⁻¹ Ô_𝔭], [0, 1]]` at `𝔭`. -/
theorem rightTranslate_upperRight_inv_of_isSupportedOnDvd (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F}
    (hf : f ∈ CuspForms k (K1 𝔫)) (hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔭) f)
    (a : New.LocInt 𝔭) :
    let ϖ : New.LocField 𝔭 :=
      ((primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭
    rightTranslate (singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom
      (ϖ⁻¹ * (a : New.LocField 𝔭)))) f = f := by
  intro ϖ; ext z g
  obtain ⟨c, ⟨γ, hγ, u, hu, hg⟩, -⟩ := exists_eq_mul_componentRep_mul P (𝔫 * primeIdeal0 𝔭 * primeIdeal0 𝔭) g
  obtain ⟨a', k', hk', huk⟩ := conj_upperRight_mem_K1 hu a
  have hg_eq := apply_eq_slash_inv_component P hf.1 hγ (level1_mono F (Ideal.mul_le_left.trans Ideal.mul_le_left) hu) hg z
  let h' := singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (ϖ⁻¹ * (a' : New.LocField 𝔭)))
  change f z (g * singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (ϖ⁻¹ * (a : New.LocField 𝔭)))) = f z g
  rw [hg_eq]; conv_lhs => rw [hg, mul_assoc (diagEmb γ * componentRep P c), huk, ← mul_assoc]
  rw [mem_invariantSubmodule_iff.mp hf.1.1.1.2 k' hk']
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ⁻¹ (inv_mem hγ) (diagEmb γ * componentRep P c * h')) z
  have hcomp : (fun w ↦ f w (diagEmb γ⁻¹ * (diagEmb γ * componentRep P c * h'))) = component P c f := funext fun w ↦ by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact component_rightTranslate_upperRight_eq P hf hsupp c a' w
  rw [hcomp] at haut; exact haut.symm

end TotallyReal

end Lib.HilbertModularForms
