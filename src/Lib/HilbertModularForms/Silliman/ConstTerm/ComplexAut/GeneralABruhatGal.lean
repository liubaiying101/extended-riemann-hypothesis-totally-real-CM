module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatCore
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatMod
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralAFourier
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GalTensorAction
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtPolyWhitehead
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QSeriesBridge
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# General-`A` `Gal`-Equivariance of `q`-Series via Bruhat + `evE21Q_O_gal` (`GeneralABruhatGal`)

Proves `slash_bruhat_gal_qExp` (`c ≠ 0`) and assembles `slash_generalA_gal_qExp` for ANY
`A ∈ GL2Plus F` and any `I`-periodic, `U²`-invariant lattice `I`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain Module NumberField Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section GeneralABruhatGal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Bruhat (`c ≠ 0`) branch of `slash_generalA_gal_qExp`. -/
theorem slash_bruhat_gal_qExp (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    {τ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : τ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    {f f_τ : AdelicFn F}
    (hf : f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (hf_τ : f_τ ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (hq : qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f_τ =
      QExpansion.map τ.toRingHom (qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f))
    {A₀ : GL (Fin 2) F} (hA₀ : A₀ ∈ GL2Plus F)
    (ha : (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    {D M₀ M_W M_t c_σ : ℕ} (hD : 0 < D) (hEven : Even D) (hmD : m_glob P 𝔫 ∣ D)
    (hM0 : 0 < M₀) (hMW : 0 < M_W) (hMt : 0 < M_t)
    (hMW_D : M_W ∣ (D / 2)) (hM0W_D : M₀ * M_W ∣ D) (hMt_D : M_t ∣ D)
    (hc_pos : 0 < c_σ) (hcop : Nat.Coprime c_σ D)
    (hζσ : τ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    (hc_mod : c_σ ≡ galCycloChar (ep_fn P 𝔫 cl) (resGal P 𝔫 cl σ_gal) [MOD m_ext (ep_fn P 𝔫 cl)])
    {r c' : F}
    (hr_eq : r + (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0 / (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (c_σ : F) * c')
    (hb_fam : ∀ b' ∈ extAllBFam (ep_fn P 𝔫 cl), ∀ n ∈ ({1, 4} : Finset ℕ),
      (M₀ : F) * ((n : F) * (ep_fn P 𝔫 cl).e * b') ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha_fam : ∀ a' ∈ extAllAFam (ep_fn P 𝔫 cl), (M_W : F) * a' ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1_u : ∀ n ∈ ({1, 4} : Finset ℕ),
      (M_W : F) ^ 2 * c' * (2 * (n : F) * (ep_fn P 𝔫 cl).e)⁻¹ * 1 ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hcross_u : ∀ b' ∈ extAllBFam (ep_fn P 𝔫 cl), ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * (ep_fn P 𝔫 cl).e * b') * (M_W : F) * c' *
        ((n : F) * (ep_fn P 𝔫 cl).e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hD_quad_u : ∀ b' ∈ extAllBFam (ep_fn P 𝔫 cl), ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
      ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * (ep_fn P 𝔫 cl).e * b') ^ 2 /
        ((n : F) * (ep_fn P 𝔫 cl).e) * c') ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hMt_mem : (M_t : F) * ((A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 *
      (A₀ : Matrix (Fin 2) (Fin 2) F) 0 1 / (A₀.det : F)) ∈
      FractionalIdeal.dual ℤ ℚ (extE21Lattice (ep_fn P 𝔫 cl) M_W : FractionalIdeal (𝓞 F)⁰ F))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {U : Subgroup (𝓞 F)ˣ} (hU : U.index ≠ 0)
    (hper1 : IsPeriodic I (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (E21 r * A₀) (component P cl f)))
    (hper2 : IsPeriodic I (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
      (conjDiagCσ c_σ hc_pos.ne' (E21 r * A₀)) (component P cl f_τ)))
    (hunit1 : ∀ u ∈ U, ∀ z,
      slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (E21 r * A₀) (component P cl f)
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
        slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (E21 r * A₀) (component P cl f) z)
    (hunit2 : ∀ u ∈ U, ∀ z,
      slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (conjDiagCσ c_σ hc_pos.ne' (E21 r * A₀))
        (component P cl f_τ)
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
        slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (conjDiagCσ c_σ hc_pos.ne' (E21 r * A₀))
          (component P cl f_τ) z) :
    TateCuspData.mapFormalQSeries τ.toRingHom
      (⟨fun ν ↦ fourierCoeff I (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
        (E21 r * A₀) (component P cl f)) ν.1⟩ : FormalQSeries F (dualFracUnit I) ℂ) =
      ⟨fun ν ↦ fourierCoeff I (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
        (conjDiagCσ c_σ hc_pos.ne' (E21 r * A₀)) (component P cl f_τ)) ν.1⟩ := by
  let ep := ep_fn P 𝔫 cl
  let Dcl := D_cl P 𝔫 d_glob cl
  let W : ℤ := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
  let σ_ext := resGal P 𝔫 cl σ_gal
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  let z := (anFullEquiv hF P 𝔫 hd).symm fun c' ↦ ⟨component P c' f, component_mem_pkg hF P 𝔫 hd hf c'⟩
  let z_τ := (anFullEquiv hF P 𝔫 hd).symm fun c' ↦ ⟨component P c' f_τ, component_mem_pkg hF P 𝔫 hd hf_τ c'⟩
  let w := compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z)
  let w' := compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z_τ)
  have hw_gal : w' = galCancelLeft ep Dcl τ σ_ext (σ_ℂ_ιO_ext hcompat) w :=
    modSubspace_galRingEquiv_of_qExp hF P 𝔫 hd hcompat hf hf_τ hq cl
  have hφ_eq := component_eq_compAnRight hF P 𝔫 hd cl hf
  have hφ'_eq := component_eq_compAnRight hF P 𝔫 hd cl hf_τ
  let a := (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0
  let b := (A₀ : Matrix (Fin 2) (Fin 2) F) 0 1
  let δ := (A₀.det : F)
  let t := a * b / δ
  have hδ : NumberField.IsTotallyPositive δ := mem_GL2Plus_iff.mp hA₀
  have hda : δ / a ≠ 0 := div_ne_zero (isTotallyPositive_ne_zero hδ) ha
  let Dmat := diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) hda)
  let B := E12 t * Dmat
  let B_σ := E12 ((c_σ : F) * t) * Dmat
  have hDmat : Dmat ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, show (Dmat.det : F) = δ by
      simp [Dmat, diagGLF, TauCeti.det_diagGL]; exact mul_div_cancel₀ _ ha]
    exact hδ
  have hB : B ∈ GL2Plus F := mul_mem (E12_mem_GL2Plus t) hDmat
  have hB_σ : B_σ ∈ GL2Plus F := mul_mem (E12_mem_GL2Plus _) hDmat
  let A₁ := E21 r * A₀
  let A_σ := conjDiagCσ c_σ hc_pos.ne' A₁
  have hA₁ : A₁ ∈ GL2Plus F := mul_mem (E21_mem_GL2Plus r) hA₀
  have hAσ : A_σ ∈ GL2Plus F := conjDiagCσ_mem_GL2Plus c_σ hc_pos.ne' hA₁
  let c₁ : F := (c_σ : F) * c'
  have hA1_eq : A₁ = E21 c₁ * B := by
    dsimp only [A₁]
    rw [bruhat_rightDiag_eq A₀ ha, ← mul_assoc, E21_add, hr_eq]
  have hAσ_eq : A_σ = E21 c' * B_σ := by
    dsimp only [A_σ]
    rw [hA1_eq, conjDiagCσ_mul, conjDiagCσ_E21, conjDiagCσ_mul, conjDiagCσ_E12, conjDiagCσ_diagGLF]
    have hcc : (c_σ : F)⁻¹ * c₁ = c' := by
      dsimp only [c₁]; rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc_pos.ne'), one_mul]
    rw [hcc]
  obtain ⟨hc1_c1, hcross_c1, -⟩ :=
    e21Mod_int_scale ep (c_σ : ℤ) hc1_u hcross_u hD_quad_u
  simp only [Int.cast_natCast] at hc1_c1 hcross_c1
  have : Finite (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)}) :=
    finite_idealQuot (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hM0.ne'))
  have : Finite (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) :=
    finite_idealQuot (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hMW.ne'))
  have : Finite (dualOneZ F ⧸ dualOneMulSubmod F M_W) := finite_dualOne_quot F hMW
  let : Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)}) := Fintype.ofFinite _
  let : Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) := Fintype.ofFinite _
  let : Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W) := Fintype.ofFinite _
  have hmD_ext : m_ext ep ∣ D := by
    let : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
    exact dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ m_ext (ep_fn P 𝔫 x)) (Finset.mem_univ cl)) hmD
  have hyp : E21ModHyp ep τ M₀ M_W D c_σ c' :=
    ⟨hD, hEven, hζσ, hcop, hmD_ext, hMW, hMW_D, hM0W_D, hb_fam, ha_fam, hc1_u, hcross_u, hD_quad_u⟩
  obtain ⟨n, a_s, s_sec, hw_sum⟩ := exists_fin_tmul_w P 𝔫 cl w
  have hw'_sum : w' = ∑ i : Fin n, τ (a_s i) ⊗ₜ[O_ext ep] galLExtSec ep Dcl σ_ext (s_sec i) := by
    rw [hw_gal, hw_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      galCancelLeft_tmul ep Dcl τ σ_ext (σ_ℂ_ιO_ext hcompat) (a_s i) (s_sec i)
  obtain ⟨degD, Denom, Num, hDenom_hom, hNum_hom, hDen_σ_ne, heq_τ, heq'_τ⟩ :=
    exists_homog_combo_of_sum ep (D_cl_pos P 𝔫 hd cl) a_s s_sec τ σ_ext
  have hφ_sum (z' : HilbertHalfSpace F) :
      component P cl f z' = ∑ i : Fin n, a_s i *
        (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep Dcl (s_sec i).val)).1 z' := by
    rw [hφ_eq]; change (compAnRight hF P 𝔫 hd cl w).1 z' = _
    rw [hw_sum, map_sum, sum_classicalSubgroupForms_apply']
    exact Finset.sum_congr rfl fun i _ ↦ by rw [compAnRight_tmul]
  have hφ'_sum (z' : HilbertHalfSpace F) :
      component P cl f_τ z' = ∑ i : Fin n, τ (a_s i) *
        (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl)
          (extBaseSectionC ep Dcl (galLExtSec ep Dcl σ_ext (s_sec i)).val)).1 z' := by
    rw [hφ'_eq]; change (compAnRight hF P 𝔫 hd cl w').1 z' = _
    rw [hw'_sum, map_sum, sum_classicalSubgroupForms_apply']
    exact Finset.sum_congr rfl fun i _ ↦ by rw [compAnRight_tmul]
  have hW_sum : W + ((degD * W0_val F : ℕ) : ℤ) = (((degD + Dcl) * W0_val F : ℕ) : ℤ) := by
    have hW_D : W = ((Dcl * W0_val F : ℕ) : ℤ) := (congrArg Nat.cast (D_cl_mul_W0 P 𝔫 d_glob cl)).symm
    rw [hW_D]; push_cast; ring
  let W_den : ℤ := ((degD * W0_val F : ℕ) : ℤ)
  let W_num : ℤ := (((degD + Dcl) * W0_val F : ℕ) : ℤ)
  let u := a ^ 2 / δ
  have hu : NumberField.IsTotallyPositive u := isTotallyPositive_sq_div ha hδ
  let L_E21 := extE21Lattice ep M_W
  let uM : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ u * (L_E21 : FractionalIdeal (𝓞 F)⁰ F))
      (span_mul_unit (isTotallyPositive_ne_zero hu) L_E21)
  let huM : (uM : FractionalIdeal (𝓞 F)⁰ F) =
    FractionalIdeal.spanSingleton (𝓞 F)⁰ u * (L_E21 : FractionalIdeal (𝓞 F)⁰ F) := rfl
  let D₁ : FormalQSeries F uM ℂ := FormalQSeries.constHom (borelDiagFactor_rat W_den a (δ / a) : ℂ) *
    scaleQ u hu L_E21 uM huM (twistQ t (evE21Q_O ep M_W c₁ Denom))
  let N₁ : FormalQSeries F uM ℂ := FormalQSeries.constHom (borelDiagFactor_rat W_num a (δ / a) : ℂ) *
    scaleQ u hu L_E21 uM huM (twistQ t (∑ i : Fin n, FormalQSeries.constHom (a_s i) *
      evE21Q_O ep M_W c₁ (Num i)))
  let D₂ : FormalQSeries F uM ℂ := FormalQSeries.constHom (borelDiagFactor_rat W_den a (δ / a) : ℂ) *
    scaleQ u hu L_E21 uM huM (twistQ ((c_σ : F) * t) (evE21Q_O ep M_W c' (σPoly ep σ_ext Denom)))
  let N₂ : FormalQSeries F uM ℂ := FormalQSeries.constHom (borelDiagFactor_rat W_num a (δ / a) : ℂ) *
    scaleQ u hu L_E21 uM huM (twistQ ((c_σ : F) * t) (∑ i : Fin n, FormalQSeries.constHom (τ (a_s i)) *
      evE21Q_O ep M_W c' (σPoly ep σ_ext (Num i))))
  have hD1_conv : IsConvergentQSeries D₁ (slash W_den (E21 c₁ * B) (evHol_O ep Denom).1) := by
    rw [slash_mul W_den (E21_mem_GL2Plus c₁) hB]
    exact isConvergentQSeries_slash_borel (even_W0_mul degD) ha hδ t L_E21 uM huM
      (isConvergentQSeries_evE21Q_O_homog ep hM0 hMW c₁ hb_fam ha_fam hc1_c1 hcross_c1 Denom hDenom_hom)
  have hN1_conv : IsConvergentQSeries N₁ (slash W_num B (fun z' ↦ ∑ i : Fin n,
      a_s i * slash W_num (E21 c₁) (evHol_O ep (Num i)).1 z')) :=
    isConvergentQSeries_slash_borel (even_W0_mul (degD + Dcl)) ha hδ t L_E21 uM huM
      (isConvergentQSeries_sum Finset.univ fun (i : Fin n) _ ↦
        hasSum_formalQSeries_mul (isConvergentQSeries_constHom (M := L_E21) (a_s i))
          (isConvergentQSeries_evE21Q_O_homog ep hM0 hMW c₁ hb_fam ha_fam hc1_c1 hcross_c1
            (Num i) (hNum_hom i)))
  have hD2_conv : IsConvergentQSeries D₂
      (slash W_den (E21 c' * B_σ) (evHol_O ep (σPoly ep σ_ext Denom)).1) := by
    rw [slash_mul W_den (E21_mem_GL2Plus c') hB_σ]
    exact isConvergentQSeries_slash_borel (even_W0_mul degD) ha hδ ((c_σ : F) * t) L_E21 uM huM
      (isConvergentQSeries_evE21Q_O_homog ep hM0 hMW c' hb_fam ha_fam hc1_u hcross_u
        (σPoly ep σ_ext Denom) (σPoly_isHomogeneous' ep σ_ext Denom hDenom_hom))
  have hN2_conv : IsConvergentQSeries N₂ (slash W_num B_σ (fun z' ↦ ∑ i : Fin n,
      τ (a_s i) * slash W_num (E21 c') (evHol_O ep (σPoly ep σ_ext (Num i))).1 z')) :=
    isConvergentQSeries_slash_borel (even_W0_mul (degD + Dcl)) ha hδ ((c_σ : F) * t) L_E21 uM huM
      (isConvergentQSeries_sum Finset.univ fun (i : Fin n) _ ↦
        hasSum_formalQSeries_mul (isConvergentQSeries_constHom (M := L_E21) (τ (a_s i)))
          (isConvergentQSeries_evE21Q_O_homog ep hM0 hMW c' hb_fam ha_fam hc1_u hcross_u
            (σPoly ep σ_ext (Num i)) (σPoly_isHomogeneous' ep σ_ext (Num i) (hNum_hom i))))
  let F₁ : FormalQSeries F (dualFracUnit I) ℂ := ⟨fun ν ↦ fourierCoeff I (slash W A₁ (component P cl f)) ν.1⟩
  let F₂ : FormalQSeries F (dualFracUnit I) ℂ := ⟨fun ν ↦ fourierCoeff I (slash W A_σ (component P cl f_τ)) ν.1⟩
  have hF1_conv : IsConvergentQSeries F₁ (slash W A₁ (component P cl f)) :=
    isConvergentQSeries_of_unitInv hF hU ((hf.1.2 (componentRep P cl)).slash W hA₁) hper1 hunit1
  have hF2_conv : IsConvergentQSeries F₂ (slash W A_σ (component P cl f_τ)) :=
    isConvergentQSeries_of_unitInv hF hU ((hf_τ.1.2 (componentRep P cl)).slash W hAσ) hper2 hunit2
  let L_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 ((uM : FractionalIdeal (𝓞 F)⁰ F) ⊔ (dualFracUnit I : FractionalIdeal (𝓞 F)⁰ F))
      (sup_frac_ne_zero uM (dualFracUnit I))
  have hL_le : (uM : FractionalIdeal (𝓞 F)⁰ F) ≤ (L_sup : FractionalIdeal (𝓞 F)⁰ F) := le_sup_left
  have hR_le : (dualFracUnit I : FractionalIdeal (𝓞 F)⁰ F) ≤ (L_sup : FractionalIdeal (𝓞 F)⁰ F) := le_sup_right
  let embU := formalQSeriesEmbed hL_le ℂ
  let embI := formalQSeriesEmbed hR_le ℂ
  have hid1 (z' : HilbertHalfSpace F) :
      slash W A₁ (component P cl f) z' * slash W_den (E21 c₁ * B) (evHol_O ep Denom).1 z' =
        slash W_num B (fun z'' ↦ ∑ i : Fin n,
          a_s i * slash W_num (E21 c₁) (evHol_O ep (Num i)).1 z'') z' := by
    have h1 := slash_homog_combo_eq' ep hW_sum (component P cl f) a_s Denom Num
      (fun z'' ↦ by rw [hφ_sum z'']; exact heq_τ z'') c₁
    have hsl_fn := congrFun (slash_add_weight W W_den B (slash W (E21 c₁) (component P cl f))
      (slash W_den (E21 c₁) (evHol_O ep Denom).1)) z'
    rw [hW_sum, show (fun z'' ↦ slash W (E21 c₁) (component P cl f) z'' *
        slash W_den (E21 c₁) (evHol_O ep Denom).1 z'') =
        fun z'' ↦ ∑ i : Fin n, a_s i * slash W_num (E21 c₁) (evHol_O ep (Num i)).1 z'' from funext h1] at hsl_fn
    rw [hA1_eq, slash_mul W (E21_mem_GL2Plus c₁) hB, slash_mul W_den (E21_mem_GL2Plus c₁) hB]
    exact hsl_fn.symm
  have hid2 (z' : HilbertHalfSpace F) :
      slash W A_σ (component P cl f_τ) z' *
          slash W_den (E21 c' * B_σ) (evHol_O ep (σPoly ep σ_ext Denom)).1 z' =
        slash W_num B_σ (fun z'' ↦ ∑ i : Fin n,
          τ (a_s i) * slash W_num (E21 c') (evHol_O ep (σPoly ep σ_ext (Num i))).1 z'') z' := by
    have h2 := slash_homog_combo_eq' ep hW_sum (component P cl f_τ) (fun i ↦ τ (a_s i))
      (σPoly ep σ_ext Denom) (fun i ↦ σPoly ep σ_ext (Num i))
      (fun z'' ↦ by rw [hφ'_sum z'']; exact heq'_τ z'') c'
    have hsl_fn := congrFun (slash_add_weight W W_den B_σ (slash W (E21 c') (component P cl f_τ))
      (slash W_den (E21 c') (evHol_O ep (σPoly ep σ_ext Denom)).1)) z'
    rw [hW_sum, show (fun z'' ↦ slash W (E21 c') (component P cl f_τ) z'' *
        slash W_den (E21 c') (evHol_O ep (σPoly ep σ_ext Denom)).1 z'') =
        fun z'' ↦ ∑ i : Fin n, τ (a_s i) *
          slash W_num (E21 c') (evHol_O ep (σPoly ep σ_ext (Num i))).1 z'' from funext h2] at hsl_fn
    rw [hAσ_eq, slash_mul W (E21_mem_GL2Plus c') hB_σ, slash_mul W_den (E21_mem_GL2Plus c') hB_σ]
    exact hsl_fn.symm
  have hser1 : embI F₁ * embU D₁ = embU N₁ :=
    formalQSeries_eq_of_isConvergentQSeries_eq
      (hasSum_formalQSeries_mul (isConvergentQSeries_embed hR_le hF1_conv) (isConvergentQSeries_embed hL_le hD1_conv))
      fun z' ↦ by rw [hid1 z']; exact isConvergentQSeries_embed hL_le hN1_conv z'
  have hser2 : embI F₂ * embU D₂ = embU N₂ :=
    formalQSeries_eq_of_isConvergentQSeries_eq
      (hasSum_formalQSeries_mul (isConvergentQSeries_embed hR_le hF2_conv) (isConvergentQSeries_embed hL_le hD2_conv))
      fun z' ↦ by rw [hid2 z']; exact isConvergentQSeries_embed hL_le hN2_conv z'
  have hmapD : TateCuspData.mapFormalQSeries τ.toRingHom D₁ = D₂ := by
    dsimp only [D₁, D₂]
    have hτ_den : τ.toRingHom (borelDiagFactor_rat W_den a (δ / a) : ℂ) =
        (borelDiagFactor_rat W_den a (δ / a) : ℂ) := by simp
    rw [map_mul, mapFormalQSeries_constHom, hτ_den, scaleQ_map,
      twistQ_map_of_mem hMt hMt_D hD hζσ hMt_mem,
      evE21Q_O_gal ep σ_ext hyp hc_mod (σ_ℂ_ιO_ext hcompat) Denom]
  have hmapN : TateCuspData.mapFormalQSeries τ.toRingHom N₁ = N₂ := by
    dsimp only [N₁, N₂]
    have hτ_num : τ.toRingHom (borelDiagFactor_rat W_num a (δ / a) : ℂ) =
        (borelDiagFactor_rat W_num a (δ / a) : ℂ) := by simp
    rw [map_mul, mapFormalQSeries_constHom, hτ_num, scaleQ_map,
      twistQ_map_of_mem hMt hMt_D hD hζσ hMt_mem]
    refine congrArg (FormalQSeries.constHom (borelDiagFactor_rat W_num a (δ / a) : ℂ) * ·) <|
      congrArg (scaleQ u hu L_E21 uM huM) <| congrArg (twistQ ((c_σ : F) * t)) ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, mapFormalQSeries_constHom, evE21Q_O_gal ep σ_ext hyp hc_mod (σ_ℂ_ιO_ext hcompat) (Num i)]
    rfl
  have hD2_ne : D₂ ≠ 0 := fun h0 ↦ hDen_σ_ne <| by
    have h1 : slash W_den (E21 c' * B_σ) (evHol_O ep (σPoly ep σ_ext Denom)).1 = 0 :=
      isConvergentQSeries_zero_eq hD2_conv h0
    ext z'
    have hinv := congrFun (congrArg (slash W_den (E21 c' * B_σ)⁻¹) h1) z'
    rw [← slash_mul W_den (mul_mem (E21_mem_GL2Plus c') hB_σ)
        (inv_mem (mul_mem (E21_mem_GL2Plus c') hB_σ)),
      mul_inv_cancel, slash_one] at hinv
    exact hinv.trans (by simp [slash])
  have hembD2_ne : embU D₂ ≠ 0 :=
    fun h0 ↦ hD2_ne (formalQSeriesEmbed_injective _ ℂ (h0.trans (map_zero _).symm))
  have hser1_τ := congrArg (TateCuspData.mapFormalQSeries τ.toRingHom) hser1
  dsimp only [embI, embU] at hser1_τ hser2 ⊢
  simp only [map_mul, formalQSeriesEmbed_map', hmapD, hmapN] at hser1_τ
  let : IsDomain (FormalQSeries F L_sup ℂ) := isDomain_formalQSeries
  exact formalQSeriesEmbed_injective hR_le ℂ (mul_right_cancel₀ hembD2_ne (hser1_τ.trans hser2.symm))

/-- Core general-`A` `Gal`-reciprocity theorem on any periodic `U²`-invariant lattice `I`. -/
theorem slash_generalA_gal_qExp (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    {τ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : τ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    {f f_τ : AdelicFn F}
    (hf : f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (hf_τ : f_τ ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (hq : qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f_τ =
      QExpansion.map τ.toRingHom (qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f))
    {A : GL (Fin 2) F} (hA : A ∈ GL2Plus F) {N_extra D : ℕ}
    (hmod : GeneralAModSpec P 𝔫 d_glob cl A N_extra D)
    {c_σ : ℕ} (hc_pos : 0 < c_σ) (hcop : Nat.Coprime c_σ D)
    (hζσ : τ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    (hc_mod_all : ∀ cl' : NarrowClassGroup F,
      c_σ ≡ galCycloChar (ep_fn P 𝔫 cl') (resGal P 𝔫 cl' σ_gal) [MOD m_ext (ep_fn P 𝔫 cl')]) :
    ∃ (s r : F),
      s ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ∧
      r ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (let A₁ := E21 r * (E12 s * A)
       let A_σ := conjDiagCσ c_σ hc_pos.ne' A₁
       A₁ ∈ GL2Plus F ∧ A_σ ∈ GL2Plus F ∧
       (∃ u_bez : ℤ, (A₁ : Matrix (Fin 2) (Fin 2) F) 1 0 =
         (c_σ : F) * ((u_bez : F) * ((E12 s * A : Matrix (Fin 2) (Fin 2) F) 1 0))) ∧
       (∀ (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {U : Subgroup (𝓞 F)ˣ}, U.index ≠ 0 →
         let W := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
         IsPeriodic I (slash W A₁ (component P cl f)) →
         IsPeriodic I (slash W A_σ (component P cl f_τ)) →
         (∀ u ∈ U, ∀ z,
           slash W A₁ (component P cl f)
             (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
             slash W A₁ (component P cl f) z) →
         (∀ u ∈ U, ∀ z,
           slash W A_σ (component P cl f_τ)
             (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
             slash W A_σ (component P cl f_τ) z) →
         TateCuspData.mapFormalQSeries τ.toRingHom
           (⟨fun ν ↦ fourierCoeff I (slash W A₁ (component P cl f)) ν.1⟩ :
             FormalQSeries F (dualFracUnit I) ℂ) =
           ⟨fun ν ↦ fourierCoeff I (slash W A_σ (component P cl f_τ)) ν.1⟩)) := by
  obtain ⟨s, hs, ha, h0_br, hne_br⟩ := hmod.exists_shift
  let A₀ := E12 s * A
  have hA₀ : A₀ ∈ GL2Plus F := mul_mem (E12_mem_GL2Plus s) hA
  by_cases hc : (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  · obtain ⟨M_t, hMt_pos, hMt_D, ht_mem⟩ := h0_br hc
    refine ⟨s, 0, hs, Submodule.zero_mem _, ?_, ?_, ⟨0, by simp [A₀, hc, E21_zero]⟩, ?_⟩
    · rw [E21_zero, one_mul]; exact hA₀
    · rw [E21_zero, one_mul]; exact conjDiagCσ_mem_GL2Plus c_σ hc_pos.ne' hA₀
    · intro I U hU _ hper1 hper2 hunit1 hunit2
      simp only [E21_zero, one_mul] at hper1 hper2 hunit1 hunit2 ⊢
      exact slash_upper_gal_qExp hF P 𝔫 hd cl hcompat hf hf_τ hq hA₀ ha hc hmod.hD_pos hMt_pos
        hMt_D hc_pos hζσ ht_mem I hU hper1 hper2 hunit1 hunit2
  · obtain ⟨M₀, M_W, m₀, M_t, hM0, hMW, hm0, hMt, hMW_D, hM0W_D, hm0_D, hMt_D,
        hb_fam, ha_fam, hc1, hcross, hD_quad, hm0_mem, hMt_mem⟩ := hne_br hc
    let I_per : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
      Units.mk0 ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
        (mul_ne_zero (inv_ne_zero (Units.ne_zero _))
          (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔫.2)))
    obtain ⟨u_bez, r, hr_mem, hr_eq⟩ := exists_E21_left_mul_gcd I_per
      ((A₀ : Matrix (Fin 2) (Fin 2) F) 1 0 / (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0)
      hm0 hm0_mem (hcop.coprime_dvd_right hm0_D)
    obtain ⟨hc1_u, hcross_u, hD_quad_u⟩ :=
      e21Mod_int_scale (ep_fn P 𝔫 cl) u_bez hc1 hcross hD_quad
    have hA₁ : E21 r * A₀ ∈ GL2Plus F := mul_mem (E21_mem_GL2Plus r) hA₀
    have hdiv_c : ((E21 r * A₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 =
        (c_σ : F) * ((u_bez : F) * (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0) := by
      have ha' : (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := ha
      have hm10 : ((E21 r * A₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 =
          r * (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 + (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0 := by
        simp [E21_coe, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hm10]
      have hmul := congrArg (· * (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0) hr_eq
      field_simp [ha'] at hmul
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    refine ⟨s, r, hs, hr_mem, hA₁, conjDiagCσ_mem_GL2Plus c_σ hc_pos.ne' hA₁, ⟨u_bez, hdiv_c⟩,
      fun I U hU hper1 hper2 hunit1 hunit2 ↦
        slash_bruhat_gal_qExp hF P 𝔫 hd cl hcompat hf hf_τ hq hA₀ ha hmod.hD_pos hmod.hEven hmod.hmD
          hM0 hMW hMt hMW_D hM0W_D hMt_D hc_pos hcop hζσ (hc_mod_all cl) hr_eq hb_fam ha_fam
          hc1_u hcross_u hD_quad_u hMt_mem I hU hper1 hper2 hunit1 hunit2⟩

end GeneralABruhatGal

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
