module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQMaps
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtQExpPeriod
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.FormalQEmbed
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Global `q`-Expansion Compatibility on `K_glob ⊗ LFull` (`ExtGlobalQExp`)

1. `fourierCoeff_anComp_eq`: any `z` in `ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LComp cl)` whose analytic
   evaluation `φ = (anCompEquiv z).1` is `(periodIdeal P cl)`-periodic and `U⁺`-invariant satisfies
   `fourierCoeff (periodIdeal P cl) φ ν.1 * normFactor = (qLComp_ℂ z).coeff ν`.
2. `qExp_eq_of_anFullEquiv_eq_modularForms`: matches `qExp P _ f` with `qLFull_ℂ z` when `anFullEquiv z`
   equals `component P · f` for `f ∈ ModularForms _ (K1 𝔫')`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ComponentFourierCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_fin_tmul_O_ext {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (ep : ExtParams P 𝔫 cl) (D : ℕ)
    (z : letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep D) :
    let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    ∃ (n : ℕ) (c : Fin n → ℂ) (s : Fin n → LExtSec ep D),
      z = ∑ i : Fin n, c i ⊗ₜ[O_ext ep] s i := by
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  induction z using TensorProduct.inductionOn with
  | tmul a s => exact ⟨1, fun _ ↦ a, fun _ ↦ s, by simp⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨n₁, c₁, s₁, rfl⟩ := h₁
    obtain ⟨n₂, c₂, s₂, rfl⟩ := h₂
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append s₁ s₂, ?_⟩
    rw [Fin.sum_univ_add]; congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- **Fourier / `q`-expansion matching on `ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LComp cl)`:**
whenever `(anCompEquiv ... z).1` is `(periodIdeal P cl)`-periodic and `U⁺`-invariant, its DK-weighted
Fourier coefficients equal `qLComp_ℂ ... z`. -/
theorem fourierCoeff_anComp_eq (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl))
    (hper : IsPeriodic (periodIdeal P cl) (anCompEquiv hF P 𝔫 hd cl z).1)
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F), ∀ τ,
      (anCompEquiv hF P 𝔫 hd cl z).1
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • τ) =
        (anCompEquiv hF P 𝔫 hd cl z).1 τ)
    (ν : PosSupport (P.t cl)) :
    fourierCoeff (periodIdeal P cl) (anCompEquiv hF P 𝔫 hd cl z).1 ν.1 *
        normFactor P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl =
      (qLComp_ℂ P 𝔫 d_glob cl z).coeff ν := by
  let ep := ep_fn P 𝔫 cl
  let D := extIndexInOne ep * d_cl P 𝔫 d_glob cl
  let φ := (anCompEquiv hF P 𝔫 hd cl z).1
  have hmem := (anCompEquiv hF P 𝔫 hd cl z).2
  have hhol : IsHolomorphic φ := (mem_classicalSubgroupForms_iff.mp hmem).2.1
  have hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ) := by
    have h1 := (mem_classicalSubgroupForms_iff.mp hmem).2.2 1 (one_mem _)
    have hsl : slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (1 : GL (Fin 2) F) φ = φ := by
      ext τ; simp [slash, automorphyFactor, detNormFactor]
    rwa [hsl] at h1
  let F_φ : FormalQSeries F (P.t cl) ℂ := ⟨fun μ ↦ fourierCoeff (periodIdeal P cl) φ μ.1⟩
  have hF_conv : IsConvergentQSeries F_φ φ :=
    isConvergentQSeries_of_isPeriodic P cl hhol hper hbdd hunit
  let z' := compCancelLeft P 𝔫 d_glob cl z
  obtain ⟨n, c, s, hz'⟩ := exists_fin_tmul_O_ext ep D z'
  choose Q G hQ_ne hQ_conv hQG_conv using fun i : Fin n ↦
    exists_convergent_mul_eq_qOExt hF ep (pkg_fn hF P 𝔫 cl) (d_cl_pos P 𝔫 hd cl) (s i).val
  let Q_prod : FormalQSeries F (rmExtQLattice ep) ℂ := ∏ i : Fin n, Q i
  let G_prod : HilbertHalfSpace F → ℂ := fun τ ↦ ∏ i : Fin n, G i τ
  have hQ_prod_ne : Q_prod ≠ 0 := by
    let : IsDomain (FormalQSeries F (rmExtQLattice ep) ℂ) := isDomain_formalQSeries
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hQ_ne i
  have hQ_prod_conv : IsConvergentQSeries Q_prod G_prod :=
    isConvergentQSeries_prod Finset.univ (f := Q) (Ffn := G) fun i _ ↦ hQ_conv i
  have hterm_conv (i : Fin n) : IsConvergentQSeries
      (Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1))
      (fun τ ↦ c i * (an_ext hF ep (pkg_fn hF P 𝔫 cl) (d_cl_pos P 𝔫 hd cl)
        (extBaseSectionC ep D (s i).val)).1 τ * G_prod τ) := by
    have hsplit_Q : Q_prod = Q i * ∏ j ∈ Finset.univ.erase i, Q j :=
      (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i)).symm
    have hsplit_G (τ) : G_prod τ = G i τ * ∏ j ∈ Finset.univ.erase i, G j τ :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ G j τ) (Finset.mem_univ i)).symm
    have hrest : IsConvergentQSeries (∏ j ∈ Finset.univ.erase i, Q j)
        (fun τ ↦ ∏ j ∈ Finset.univ.erase i, G j τ) :=
      isConvergentQSeries_prod (Finset.univ.erase i) (f := Q) (Ffn := G) fun j _ ↦ hQ_conv j
    have hc_conv : IsConvergentQSeries (FormalQSeries.constHom (M := rmExtQLattice ep) (c i)) (fun _ ↦ c i) :=
      isConvergentQSeries_constHom (M := rmExtQLattice ep) (c i)
    have hmul_eq : Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1) =
        FormalQSeries.constHom (c i) * ((Q i * TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1) *
          ∏ j ∈ Finset.univ.erase i, Q j) := by
      rw [Algebra.smul_def, hsplit_Q]
      change (Q i * ∏ j ∈ Finset.univ.erase i, Q j) * (FormalQSeries.constHom (c i) * _) = _
      ring
    rw [hmul_eq]
    have h1 := hasSum_formalQSeries_mul hc_conv (hasSum_formalQSeries_mul (hQG_conv i) hrest)
    intro τ; obtain ⟨hs, hh⟩ := h1 τ; refine ⟨hs, ?_⟩
    dsimp only; rw [hsplit_G τ]; convert hh using 1; dsimp only; ring
  have hRHS_conv : IsConvergentQSeries (Q_prod * q_compCancel ep D z') (fun τ ↦ φ τ * G_prod τ) := by
    have hq_sum : Q_prod * q_compCancel ep D z' =
        ∑ i : Fin n, Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1) := by
      rw [hz', map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [q_compCancel_tmul]
    have hφ_sum (τ) : φ τ * G_prod τ = ∑ i : Fin n, c i *
        (an_ext hF ep (pkg_fn hF P 𝔫 cl) (d_cl_pos P 𝔫 hd cl)
          (extBaseSectionC ep D (s i).val)).1 τ * G_prod τ := by
      let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      have hφ_eq : φ = (compAnRight hF P 𝔫 hd cl z').1 := rfl
      have hcomp_sum : compAnRight hF P 𝔫 hd cl z' =
          ∑ i : Fin n, compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i) :=
        (congrArg (compAnRight hF P 𝔫 hd cl) hz').trans (map_sum _ _ _)
      rw [hφ_eq, hcomp_sum]
      have hsum_val : (∑ i : Fin n, compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)).1 τ =
          ∑ i : Fin n, (compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)).1 τ := by
        let s_fun : Fin n → ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀
            ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) :=
          fun i ↦ compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)
        change (∑ i ∈ (Finset.univ : Finset (Fin n)), s_fun i).1 τ =
          ∑ i ∈ (Finset.univ : Finset (Fin n)), (s_fun i).1 τ
        induction (Finset.univ : Finset (Fin n)) using Finset.induction with
        | empty => simp
        | @insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact congrArg ((s_fun i).1 τ + ·) ih
      calc (∑ i : Fin n, compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)).1 τ * G_prod τ
          = (∑ i : Fin n, (compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)).1 τ) * G_prod τ := by
              rw [hsum_val]
        _ = ∑ i : Fin n, (compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)).1 τ * G_prod τ :=
              Finset.sum_mul _ _ _
        _ = ∑ i : Fin n, c i * (an_ext hF ep (pkg_fn hF P 𝔫 cl) (d_cl_pos P 𝔫 hd cl)
              (extBaseSectionC ep D (s i).val)).1 τ * G_prod τ :=
              Finset.sum_congr rfl fun i _ ↦ congrArg (· * G_prod τ)
                ((congrFun (compAnRight_tmul hF P 𝔫 hd cl (c i) (s i)) τ).trans rfl)
    rw [hq_sum]
    have hS := isConvergentQSeries_sum Finset.univ
      (f := fun i ↦ Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1))
      (Ffn := fun i τ ↦ c i * (an_ext hF ep (pkg_fn hF P 𝔫 cl) (d_cl_pos P 𝔫 hd cl)
        (extBaseSectionC ep D (s i).val)).1 τ * G_prod τ)
      fun i _ ↦ hterm_conv i
    intro τ; obtain ⟨hs, hh⟩ := hS τ; exact ⟨hs, by simpa [hφ_sum τ] using hh⟩
  let M_both_frac : FractionalIdeal (𝓞 F)⁰ F :=
    (rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ⊔ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  have hM_ne : M_both_frac ≠ 0 := fun h0 ↦ Units.ne_zero (P.t cl)
    (le_bot_iff.mp (le_sup_right.trans h0.le))
  let M_both : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 M_both_frac hM_ne
  have hle1 : (rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ≤ (M_both : FractionalIdeal (𝓞 F)⁰ F) := le_sup_left
  have hle2 : (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ≤ (M_both : FractionalIdeal (𝓞 F)⁰ F) := le_sup_right
  let emb1 := formalQSeriesEmbed hle1 ℂ
  let emb2 := formalQSeriesEmbed hle2 ℂ
  have hL : IsConvergentQSeries (emb2 F_φ * emb1 Q_prod) (fun τ ↦ φ τ * G_prod τ) :=
    hasSum_formalQSeries_mul (isConvergentQSeries_embed hle2 hF_conv) (isConvergentQSeries_embed hle1 hQ_prod_conv)
  have hR : IsConvergentQSeries (emb1 (q_compCancel ep D z') * emb1 Q_prod) (fun τ ↦ φ τ * G_prod τ) := by
    rw [← map_mul, mul_comm]; exact isConvergentQSeries_embed hle1 hRHS_conv
  have hser := formalQSeries_eq_of_isConvergentQSeries_eq hL hR
  have hnz_emb : emb1 Q_prod ≠ 0 := fun h0 ↦
    hQ_prod_ne (formalQSeriesEmbed_injective hle1 ℂ (h0.trans (map_zero _).symm))
  let : IsDomain (FormalQSeries F M_both ℂ) := isDomain_formalQSeries
  have hfin := mul_right_cancel₀ hnz_emb hser
  have hc := congrArg (fun u : FormalQSeries F M_both ℂ ↦ u.coeff ⟨ν.1, hle2 ν.2.1, ν.2.2⟩) hfin
  change (if h : ν.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) then F_φ.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    (if h : ν.1 ∈ (rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F) then
      (q_compCancel ep D z').coeff ⟨ν.1, h, ν.2.2⟩ else 0) at hc
  rw [dite_eq_left_of_eq_true (eq_true ν.2.1),
    dite_eq_left_of_eq_true (eq_true (polarization_le_rmExtQLattice ep ν.2.1))] at hc
  rw [qLComp_ℂ_eq_normFactor_mul]
  exact congrArg (· * normFactor P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl) hc |>.trans (mul_comm _ _)

private def projComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob)) →ₗ[ℂ]
      (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl)) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  LinearMap.baseChange ℂ (LinearMap.baseChange (K_glob P 𝔫) (LinearMap.proj cl))

private lemma anFullEquiv_eq_anCompEquiv_proj (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob)
    (z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob))
    (cl : NarrowClassGroup F) :
    anFullEquiv hF P 𝔫 hd z cl = anCompEquiv hF P 𝔫 hd cl (projComp P 𝔫 d_glob cl z) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    induction y using TensorProduct.inductionOn with
    | tmul k l =>
      rw [anFullEquiv_proj]
      dsimp only [projComp]; rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]; rfl
    | add y₁ y₂ hy₁ hy₂ => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hy₁, hy₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, Pi.add_apply, hz₁, hz₂]

private lemma qLFull_ℂ_eq_qLComp_ℂ_proj (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (d_glob : ℕ)
    (z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob)) :
    (∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (qLFull_ℂ P 𝔫 d_glob z).1 𝔪 =
        (qLComp_ℂ P 𝔫 d_glob (posGeneratorClass 𝔪) (projComp P 𝔫 d_glob (posGeneratorClass 𝔪) z)).coeff
          ⟨posGenerator P 𝔪, FractionalIdeal.spanSingleton_le_iff_mem.mp <| by
            rw [(posGenerator_spec P 𝔪).2]
            simpa using mul_le_mul_of_nonneg_right
              (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦
                FractionalIdeal.coeIdeal_le_one hx) zero_le,
            Or.inr (posGenerator_spec P 𝔪).1⟩) ∧
      (∀ cl : NarrowClassGroup F,
        (qLFull_ℂ P 𝔫 d_glob z).2 cl =
          (qLComp_ℂ P 𝔫 d_glob cl (projComp P 𝔫 d_glob cl z)).coeff (PosSupport.zero (P.t cl))) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    induction y using TensorProduct.inductionOn with
    | tmul k l =>
      refine ⟨fun 𝔪 ↦ ?_, fun cl ↦ ?_⟩ <;>
        · dsimp only [projComp]
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, qLFull_ℂ_tmul, qLFull_K_tmul,
            qLComp_ℂ_tmul, qLComp_K_tmul]
          simp [QExpansion.map, Algebra.smul_def, qLFull]
    | add y₁ y₂ hy₁ hy₂ =>
      refine ⟨fun 𝔪 ↦ ?_, fun cl ↦ ?_⟩
      · simp only [TensorProduct.tmul_add, map_add, Prod.fst_add, Pi.add_apply]; exact congrArg₂ (· + ·) (hy₁.1 𝔪) (hy₂.1 𝔪)
      · simp only [TensorProduct.tmul_add, map_add, Prod.snd_add, Pi.add_apply]; exact congrArg₂ (· + ·) (hy₁.2 cl) (hy₂.2 cl)
  | add z₁ z₂ hz₁ hz₂ =>
    refine ⟨fun 𝔪 ↦ ?_, fun cl ↦ ?_⟩
    · simp only [map_add, Prod.fst_add, Pi.add_apply]; exact congrArg₂ (· + ·) (hz₁.1 𝔪) (hz₂.1 𝔪)
    · simp only [map_add, Prod.snd_add, Pi.add_apply]; exact congrArg₂ (· + ·) (hz₁.2 cl) (hz₂.2 cl)

/-- Global `q`-expansion matching for modular forms in `ModularForms _ (K1 𝔫')` lying in the image
of `anFullEquiv`. -/
theorem qExp_eq_of_anFullEquiv_eq_modularForms (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 𝔫' : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob)
    {z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob)}
    {f : AdelicFn F} (hf : f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫'))
    (heq : ∀ cl : NarrowClassGroup F, (anFullEquiv hF P 𝔫 hd z cl).1 = component P cl f) :
    qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f = qLFull_ℂ P 𝔫 d_glob z := by
  have hper (cl : NarrowClassGroup F) : IsPeriodic (periodIdeal P cl) (component P cl f) :=
    fun β hβ τ ↦ by
      have h := component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫' cl β).mpr hβ)
      change slash _ (Matrix.GeneralLinearGroup.upperRightHom β) (component P cl f) = _ at h
      exact (slash_upperRightHom _ β (component P cl f) τ).symm.trans (congrFun h τ)
  have hunit (cl : NarrowClassGroup F) :
      ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F), ∀ τ,
        component P cl f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • τ) =
          component P cl f τ := fun ε hε τ ↦ by
    have hεpos := NumberField.mem_totallyPositiveIntegerUnits.mp hε
    have hnorm : Algebra.norm ℚ ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = 1 := by
      simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε hεpos
    have h := congrFun (component_slash_eq P hf (diag_unit_mem_Gamma P 𝔫' cl hε)) τ
    have hsl : slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1) (component P cl f) τ =
        component P cl f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • τ) := by
      have hdet : (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1).det =
          Units.map (algebraMap (𝓞 F) F).toMonoidHom ε := Units.ext <| by simp [diagGLF]
      have hn1 : detNormFactor ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
          (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1) = 1 := by
        rw [detNormFactor, hdet, hnorm]; simp
      have hdn (w : InfinitePlace F) :
          UpperHalfPlane.denom (toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1)) (τ w) = 1 := by
        simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
      simp only [slash, automorphyFactor, hdn, one_zpow, Finset.prod_const_one, mul_one]
      rw [hn1, one_mul]
    exact hsl.symm.trans h
  have hq := qLFull_ℂ_eq_qLComp_ℂ_proj P 𝔫 d_glob z
  refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_)
  · have hm := fourierCoeff_anComp_eq hF P 𝔫 hd (posGeneratorClass 𝔪)
      (projComp P 𝔫 d_glob (posGeneratorClass 𝔪) z)
      (by rw [← anFullEquiv_eq_anCompEquiv_proj, heq]; exact hper _)
      (by rw [← anFullEquiv_eq_anCompEquiv_proj, heq]; exact hunit _)
      ⟨posGenerator P 𝔪, FractionalIdeal.spanSingleton_le_iff_mem.mp <| by
        rw [(posGenerator_spec P 𝔪).2]
        simpa using mul_le_mul_of_nonneg_right
          (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦
            FractionalIdeal.coeIdeal_le_one hx) zero_le,
        Or.inr (posGenerator_spec P 𝔪).1⟩
    rw [← anFullEquiv_eq_anCompEquiv_proj, heq] at hm
    exact hm.trans (hq.1 𝔪).symm
  · have hc := fourierCoeff_anComp_eq hF P 𝔫 hd cl (projComp P 𝔫 d_glob cl z)
      (by rw [← anFullEquiv_eq_anCompEquiv_proj, heq]; exact hper cl)
      (by rw [← anFullEquiv_eq_anCompEquiv_proj, heq]; exact hunit cl) (PosSupport.zero (P.t cl))
    rw [← anFullEquiv_eq_anCompEquiv_proj, heq] at hc
    exact hc.trans (hq.2 cl).symm

end ComponentFourierCompat

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
