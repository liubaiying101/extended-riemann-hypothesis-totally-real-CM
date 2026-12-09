module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQMaps
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtPolyWhitehead
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.FormalQEmbed
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GlobalSubspaceBase
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QSeriesTwists
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtQExpPeriod
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Convergent `q`-Series Cancellation and `E₁₂` / `diag(u, 1)` Invariance (`QSeriesBridge`)

1. `exists_Q_prod_of_w`: bundles denominator multiplier `(Q_prod, G_prod)` for any `w`.
2. `q_compCancel_eq_embed_fourier`: matches `q_compCancel ep D w` with the Fourier series `F_φ` of
   `φ = (compAnRight ... w).1` when `φ` is `Gamma P 𝔫 cl`-invariant.
3. `slash_E12_of_series_eq` & `slash_diagU1_of_series_eq`: transfers `E₁₂(b)` and `diag(u, 1)`
   invariance to `φ'` via `q_compCancel ep D w' = emb (mapFormalQSeries σ_ℂ F_φ)`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
  TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section BridgeHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

lemma exists_fin_tmul_w (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (cl : NarrowClassGroup F)
    (w : let ep := ep_fn P 𝔫 cl; letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep (D_cl P 𝔫 d_glob cl)) :
    let ep := ep_fn P 𝔫 cl
    let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    ∃ (n : ℕ) (c : Fin n → ℂ) (s : Fin n → LExtSec ep (D_cl P 𝔫 d_glob cl)),
      w = ∑ i : Fin n, c i ⊗ₜ[O_ext ep] s i := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  induction w using TensorProduct.inductionOn with
  | tmul a s => exact ⟨1, fun _ ↦ a, fun _ ↦ s, by simp⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨n₁, c₁, s₁, rfl⟩ := h₁; obtain ⟨n₂, c₂, s₂, rfl⟩ := h₂
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append s₁ s₂, ?_⟩
    rw [Fin.sum_univ_add]; congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Denominator multiplier `(Q_prod, G_prod)` making `Q_prod * q_compCancel ep D w` converge
to `φ * G_prod`. -/
lemma exists_Q_prod_of_w (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (w : let ep := ep_fn P 𝔫 cl; letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep (D_cl P 𝔫 d_glob cl))
    {φ : HilbertHalfSpace F → ℂ} (hφ : φ = (compAnRight hF P 𝔫 hd cl w).1) :
    let ep := ep_fn P 𝔫 cl
    ∃ (Q_prod : FormalQSeries F (rmExtQLattice ep) ℂ) (G_prod : HolomorphicHalfSpaceRing F),
      Q_prod ≠ 0 ∧ G_prod ≠ 0 ∧ IsConvergentQSeries Q_prod G_prod.1 ∧
      IsConvergentQSeries (Q_prod * q_compCancel ep (D_cl P 𝔫 d_glob cl) w)
        (fun τ ↦ φ τ * G_prod.1 τ) := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  obtain ⟨n, c, s, hw⟩ := exists_fin_tmul_w P 𝔫 cl w
  choose degD_i Denom_i Num_i _ _ hQne_i hq_i heq_i using fun i : Fin n ↦
    exists_homog_ratio_of_sO ep (D_cl_pos P 𝔫 hd cl) (s i)
  let Denom : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) := ∏ i : Fin n, Denom_i i
  let rest (i : Fin n) : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) :=
    ∏ k ∈ Finset.univ.erase i, Denom_i k
  have hDenom_Qne : evQ_O ep Denom ≠ 0 := by
    let : IsDomain (FormalQSeries F (rmExtQLattice ep) (O_ext ep)) := isDomain_formalQSeries
    change evQ_O ep (∏ i, Denom_i i) ≠ 0; rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hQne_i i
  let Q_prod : FormalQSeries F (rmExtQLattice ep) ℂ :=
    TateCuspData.mapFormalQSeries (ιO_ext ep) (evQ_O ep Denom)
  let G_prod : HolomorphicHalfSpaceRing F := evHol_O ep Denom
  have hQ_prod_ne : Q_prod ≠ 0 := fun h0 ↦ hDenom_Qne <| FormalQSeries.ext <| funext fun ν ↦
    hιO_ext ep ((congrArg (fun S : FormalQSeries F (rmExtQLattice ep) ℂ ↦ S.coeff ν) h0).trans
      (map_zero _).symm)
  have hG_ne : G_prod ≠ 0 := evHol_O_ne_zero_of_evQ_O_ne_zero ep hDenom_Qne
  have hQ_prod_conv : IsConvergentQSeries Q_prod G_prod.1 := isConvergentQSeries_evQ_O ep Denom
  have hterm (i : Fin n) : IsConvergentQSeries
      (Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1))
      (fun τ ↦ c i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl)
        (extBaseSectionC ep D (s i).val)).1 τ * G_prod.1 τ) := by
    have hsplit : Denom = rest i * Denom_i i := by
      dsimp only [Denom, rest]
      rw [← Finset.mul_prod_erase Finset.univ Denom_i (Finset.mem_univ i), mul_comm]
    have hq_mul : Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1) =
        FormalQSeries.constHom (c i) *
          TateCuspData.mapFormalQSeries (ιO_ext ep) (evQ_O ep (rest i * Num_i i)) := by
      have hq' : (qOExt ep D (s i).val).1 * evQ_O ep Denom = evQ_O ep (rest i * Num_i i) := by
        rw [hsplit, map_mul (evQ_O ep), map_mul (evQ_O ep), ← hq_i i]; ring
      calc Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1)
          = FormalQSeries.constHom (c i) *
              (TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1 *
                TateCuspData.mapFormalQSeries (ιO_ext ep) (evQ_O ep Denom)) := by
            rw [Algebra.smul_def]
            change Q_prod * (FormalQSeries.constHom (c i) *
              TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1) =
              FormalQSeries.constHom (c i) *
                (TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1 * Q_prod)
            ring
        _ = FormalQSeries.constHom (c i) *
              TateCuspData.mapFormalQSeries (ιO_ext ep) (evQ_O ep (rest i * Num_i i)) := by
            rw [← map_mul (TateCuspData.mapFormalQSeries (ιO_ext ep)), hq']
    have hhol_mul (τ) : c i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl)
          (extBaseSectionC ep D (s i).val)).1 τ * G_prod.1 τ =
        c i * (evHol_O ep (rest i * Num_i i)).1 τ := by
      have h1 := congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) (heq_i i)
      have hm : (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val) *
            evHol_O ep (Denom_i i)).1 τ =
          (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 τ *
            (evHol_O ep (Denom_i i)).1 τ := rfl
      rw [hm] at h1
      change c i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 τ *
          (evHol_O ep Denom).1 τ = _
      rw [hsplit, map_mul, map_mul]
      change c i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 τ *
          ((evHol_O ep (rest i)).1 τ * (evHol_O ep (Denom_i i)).1 τ) =
        c i * ((evHol_O ep (rest i)).1 τ * (evHol_O ep (Num_i i)).1 τ)
      linear_combination (c i * (evHol_O ep (rest i)).1 τ) * h1
    rw [hq_mul]
    have hc_conv := isConvergentQSeries_constHom (M := rmExtQLattice ep) (c i)
    have h1 := hasSum_formalQSeries_mul hc_conv (isConvergentQSeries_evQ_O ep (rest i * Num_i i))
    intro τ; exact ⟨(h1 τ).1, by dsimp only; rw [hhol_mul τ]; exact (h1 τ).2⟩
  have hq_sum : Q_prod * q_compCancel ep D w =
      ∑ i : Fin n, Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1) := by
    rw [hw, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [q_compCancel_tmul]
  have hφ_sum (τ) : φ τ * G_prod.1 τ = ∑ i : Fin n, c i *
      (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 τ * G_prod.1 τ := by
    have hcomp_sum : compAnRight hF P 𝔫 hd cl w =
        ∑ i : Fin n, compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i) :=
      (congrArg (compAnRight hF P 𝔫 hd cl) hw).trans (map_sum _ _ _)
    rw [hφ, hcomp_sum]
    have hsum_val : (∑ i : Fin n, compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)).1 τ =
        ∑ i : Fin n, (compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)).1 τ := by
      let f_i := fun i ↦ compAnRight hF P 𝔫 hd cl (c i ⊗ₜ[O_ext ep] s i)
      change (∑ i ∈ Finset.univ, f_i i).1 τ = ∑ i ∈ Finset.univ, (f_i i).1 τ
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp
      | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih
    rw [hsum_val, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * G_prod.1 τ)
      (congrFun (compAnRight_tmul hF P 𝔫 hd cl (c i) (s i)) τ)
  refine ⟨Q_prod, G_prod, hQ_prod_ne, hG_ne, hQ_prod_conv, ?_⟩
  rw [hq_sum]
  have hS := isConvergentQSeries_sum Finset.univ
    (f := fun i : Fin n ↦ Q_prod * (c i • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D (s i).val).1))
    (Ffn := fun i τ ↦ c i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 τ * G_prod.1 τ)
    (fun i _ ↦ hterm i)
  intro τ; exact ⟨(hS τ).1, by simpa [hφ_sum τ] using (hS τ).2⟩

lemma q_compCancel_eq_embed_fourier (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (w : let ep := ep_fn P 𝔫 cl; letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep (D_cl P 𝔫 d_glob cl))
    (hγ_inv : ∀ γ ∈ Gamma P 𝔫 cl,
      slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) γ (compAnRight hF P 𝔫 hd cl w).1 =
        (compAnRight hF P 𝔫 hd cl w).1) :
    let ep := ep_fn P 𝔫 cl
    let F_φ : FormalQSeries F (P.t cl) ℂ :=
      ⟨fun μ ↦ fourierCoeff (periodIdeal P cl) (compAnRight hF P 𝔫 hd cl w).1 μ.1⟩
    IsConvergentQSeries F_φ (compAnRight hF P 𝔫 hd cl w).1 ∧
    q_compCancel ep (D_cl P 𝔫 d_glob cl) w =
      formalQSeriesEmbed (polarization_le_rmExtQLattice ep) ℂ F_φ := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let W := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
  let φ := (compAnRight hF P 𝔫 hd cl w).1
  have hmem := (compAnRight hF P 𝔫 hd cl w).2
  have hhol : IsHolomorphic φ := (mem_classicalSubgroupForms_iff.mp hmem).2.1
  have hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ) := by
    have h1 := (mem_classicalSubgroupForms_iff.mp hmem).2.2 1 (one_mem _)
    rwa [slash_one] at h1
  have hper : IsPeriodic (periodIdeal P cl) φ := fun b hb τ ↦ by
    have heq := congrFun (hγ_inv (E12 b) (E12_mem_gamma P 𝔫 cl hb)) τ
    have hur : E12 b = Matrix.GeneralLinearGroup.upperRightHom b := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E12_coe]
    rw [slash_E12_eq, hur, upperRightHom_smul] at heq
    exact heq
  have hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F), ∀ τ,
      φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • τ) = φ τ := fun ε hε τ ↦ by
    have hdg : diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 = diagU1 ε := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF, diagU1_coe]
    have heq := congrFun (hγ_inv (diagU1 ε) (diagU1_mem_gamma P 𝔫 cl hε)) τ
    rw [slash_diagU1_eq W hε] at heq; rwa [hdg]
  let F_φ : FormalQSeries F (P.t cl) ℂ := ⟨fun μ ↦ fourierCoeff (periodIdeal P cl) φ μ.1⟩
  have hF_conv : IsConvergentQSeries F_φ φ :=
    isConvergentQSeries_of_isPeriodic P cl hhol hper hbdd hunit
  obtain ⟨Q_prod, G_prod, hQ_ne, -, hQ_conv, hQG_conv⟩ :=
    exists_Q_prod_of_w hF P 𝔫 hd cl w rfl
  let emb := formalQSeriesEmbed (polarization_le_rmExtQLattice ep) ℂ
  have hL : IsConvergentQSeries (Q_prod * emb F_φ) (fun τ ↦ φ τ * G_prod.1 τ) := by
    have h := hasSum_formalQSeries_mul hQ_conv (isConvergentQSeries_embed (polarization_le_rmExtQLattice ep) hF_conv)
    intro τ; exact ⟨(h τ).1, by convert (h τ).2 using 1; ring⟩
  have hser := formalQSeries_eq_of_isConvergentQSeries_eq hQG_conv hL
  let : IsDomain (FormalQSeries F (rmExtQLattice ep) ℂ) := isDomain_formalQSeries
  exact ⟨hF_conv, mul_left_cancel₀ hQ_ne hser⟩

private lemma hol_cancel_of_prod_eq {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {G_prod φ_h : HolomorphicHalfSpaceRing F} (hG_ne : G_prod ≠ 0)
    (hγ_inv : ∀ τ : HilbertHalfSpace F, ∃ τ', γ • τ' = τ)
    (heq : ∀ τ : HilbertHalfSpace F, G_prod.1 (γ • τ) * (φ_h.1 τ * G_prod.1 τ) =
      G_prod.1 τ * (φ_h.1 (γ • τ) * G_prod.1 (γ • τ))) :
    ∀ τ : HilbertHalfSpace F, φ_h.1 (γ • τ) = φ_h.1 τ := by
  let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let G_sh : HolomorphicHalfSpaceRing F :=
    ⟨fun τ ↦ G_prod.1 (γ • τ), by
      have h := G_prod.2.slash 0 hγ
      have hz (τ : HilbertHalfSpace F) : slash 0 γ G_prod.1 τ = G_prod.1 (γ • τ) := by
        simp [slash, automorphyFactor, detNormFactor]
      rwa [show (fun τ ↦ G_prod.1 (γ • τ)) = slash 0 γ G_prod.1 from (funext hz).symm]⟩
  let φ_sh : HolomorphicHalfSpaceRing F :=
    ⟨fun τ ↦ φ_h.1 (γ • τ), by
      have h := φ_h.2.slash 0 hγ
      have hz (τ : HilbertHalfSpace F) : slash 0 γ φ_h.1 τ = φ_h.1 (γ • τ) := by
        simp [slash, automorphyFactor, detNormFactor]
      rwa [show (fun τ ↦ φ_h.1 (γ • τ)) = slash 0 γ φ_h.1 from (funext hz).symm]⟩
  have hGsh_ne : G_sh ≠ 0 := fun h0 ↦ hG_ne <| Subtype.ext <| funext fun τ ↦ by
    obtain ⟨τ', rfl⟩ := hγ_inv τ
    exact congrFun (congrArg Subtype.val h0) τ'
  have hring : G_sh * (φ_h * G_prod) = G_prod * (φ_sh * G_sh) :=
    Subtype.ext (funext heq)
  have hring' : (G_prod * G_sh) * φ_h = (G_prod * G_sh) * φ_sh := by
    calc (G_prod * G_sh) * φ_h = G_sh * (φ_h * G_prod) := by ring
      _ = G_prod * (φ_sh * G_sh) := hring
      _ = (G_prod * G_sh) * φ_sh := by ring
  have hφ_eq := mul_left_cancel₀ (mul_ne_zero hG_ne hGsh_ne) hring'
  exact fun τ ↦ (congrFun (congrArg Subtype.val hφ_eq) τ).symm

lemma slash_E12_of_series_eq (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (σ_ℂ : ℂ ≃+* ℂ) (F_φ : FormalQSeries F (P.t cl) ℂ)
    (w' : let ep := ep_fn P 𝔫 cl; letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep (D_cl P 𝔫 d_glob cl))
    (hq' : q_compCancel (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) w' =
      formalQSeriesEmbed (polarization_le_rmExtQLattice (ep_fn P 𝔫 cl)) ℂ
        (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ))
    {b : F} (hb : b ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)) :
    slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (E12 b) (compAnRight hF P 𝔫 hd cl w').1 =
      (compAnRight hF P 𝔫 hd cl w').1 := by
  let ep := ep_fn P 𝔫 cl
  let φ' := (compAnRight hF P 𝔫 hd cl w').1
  let φ'_h : HolomorphicHalfSpaceRing F :=
    ⟨φ', (mem_classicalSubgroupForms_iff.mp (compAnRight hF P 𝔫 hd cl w').2).2.1⟩
  obtain ⟨Q'_prod, G'_prod, -, hG'_ne, hQ'_conv, hQG'_conv⟩ :=
    exists_Q_prod_of_w hF P 𝔫 hd cl w' rfl
  let embF' := formalQSeriesEmbed (polarization_le_rmExtQLattice ep) ℂ
    (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ)
  have hser_eq : twistQ b Q'_prod * (Q'_prod * embF') = Q'_prod * twistQ b (Q'_prod * embF') := by
    rw [map_mul (twistQ b), twistQ_embed_eq_self P 𝔫 cl hb]; ring
  have hLHS : IsConvergentQSeries (twistQ b Q'_prod * (Q'_prod * embF'))
      (fun τ ↦ G'_prod.1 (E12 b • τ) * (φ' τ * G'_prod.1 τ)) := by
    rw [show embF' = q_compCancel ep (D_cl P 𝔫 d_glob cl) w' from hq'.symm]
    exact hasSum_formalQSeries_mul (isConvergentQSeries_twistQ b hQ'_conv) hQG'_conv
  have hRHS : IsConvergentQSeries (Q'_prod * twistQ b (Q'_prod * embF'))
      (fun τ ↦ G'_prod.1 τ * (φ' (E12 b • τ) * G'_prod.1 (E12 b • τ))) := by
    rw [show embF' = q_compCancel ep (D_cl P 𝔫 d_glob cl) w' from hq'.symm]
    exact hasSum_formalQSeries_mul hQ'_conv (isConvergentQSeries_twistQ b hQG'_conv)
  rw [hser_eq] at hLHS
  have hpt : ∀ τ, G'_prod.1 (E12 b • τ) * (φ' τ * G'_prod.1 τ) =
      G'_prod.1 τ * (φ' (E12 b • τ) * G'_prod.1 (E12 b • τ)) :=
    fun τ ↦ (hLHS τ).2.unique (hRHS τ).2
  have he12_inv (τ : HilbertHalfSpace F) : ∃ τ', E12 b • τ' = τ :=
    ⟨E12 (-b) • τ, by
      rw [← mul_smul, show E12 b * E12 (-b) = 1 from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E12_coe], one_smul]⟩
  ext τ; rw [slash_E12_eq]
  exact hol_cancel_of_prod_eq (E12_mem_GL2Plus b) hG'_ne he12_inv (φ_h := φ'_h) hpt τ

lemma slash_diagU1_of_series_eq (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (σ_ℂ : ℂ ≃+* ℂ) {F_φ : FormalQSeries F (P.t cl) ℂ}
    {φ : HilbertHalfSpace F → ℂ} (hF_conv : IsConvergentQSeries F_φ φ)
    (w' : let ep := ep_fn P 𝔫 cl; letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep (D_cl P 𝔫 d_glob cl))
    (hq' : q_compCancel (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) w' =
      formalQSeriesEmbed (polarization_le_rmExtQLattice (ep_fn P 𝔫 cl)) ℂ
        (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ))
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hφ_u : ∀ τ, φ (diagU1 u • τ) = φ τ) :
    slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (diagU1 u) (compAnRight hF P 𝔫 hd cl w').1 =
      (compAnRight hF P 𝔫 hd cl w').1 := by
  let ep := ep_fn P 𝔫 cl
  let φ' := (compAnRight hF P 𝔫 hd cl w').1
  let φ'_h : HolomorphicHalfSpaceRing F :=
    ⟨φ', (mem_classicalSubgroupForms_iff.mp (compAnRight hF P 𝔫 hd cl w').2).2.1⟩
  have hF_u : unitTwistQ hu F_φ = F_φ :=
    formalQSeries_eq_of_isConvergentQSeries_eq
      (fun τ ↦ by have h := isConvergentQSeries_unitTwistQ hu hF_conv τ; dsimp only at h; rwa [hφ_u τ] at h)
      hF_conv
  have hemb_u : unitTwistQ hu (formalQSeriesEmbed (polarization_le_rmExtQLattice ep) ℂ
      (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ)) =
      formalQSeriesEmbed (polarization_le_rmExtQLattice ep) ℂ
        (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ) := by
    ext ν
    have hu_mem : ((u⁻¹ : (𝓞 F)ˣ) : F) * ν.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ↔
        ν.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      constructor
      · intro h
        have hs := ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (u : 𝓞 F) h
        have hc : ((u : 𝓞 F) : F) * ((u⁻¹ : (𝓞 F)ˣ) : F) = 1 := by norm_cast; simp
        rw [Algebra.smul_def, ← mul_assoc] at hs
        change ((u : 𝓞 F) : F) * ((u⁻¹ : (𝓞 F)ˣ) : F) * ν.1 ∈ _ at hs
        rwa [hc, one_mul] at hs
      · intro h
        have hs := ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (u⁻¹ : (𝓞 F)ˣ).1 h
        change ((u⁻¹ : (𝓞 F)ˣ) : F) * ν.1 ∈ _
        rwa [← Algebra.smul_def]
    have hc_mem (h₁) (h₂) :
        (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ).coeff
          ⟨((u⁻¹ : (𝓞 F)ˣ) : F) * ν.1, h₁, (mul_posSupport_mem (inv_mem hu) ν).2⟩ =
        (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ).coeff ⟨ν.1, h₂, ν.2.2⟩ := by
      have h_eq : (unitTwistQ hu F_φ).coeff ⟨ν.1, h₂, ν.2.2⟩ = F_φ.coeff ⟨ν.1, h₂, ν.2.2⟩ :=
        congrArg (fun S : FormalQSeries F (P.t cl) ℂ ↦ S.coeff ⟨ν.1, h₂, ν.2.2⟩) hF_u
      exact congrArg σ_ℂ h_eq
    change (if h : _ then (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ).coeff
        ⟨((u⁻¹ : (𝓞 F)ˣ) : F) * ν.1, h, (mul_posSupport_mem (inv_mem hu) ν).2⟩ else 0) =
      if h : _ then (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ).coeff
        ⟨ν.1, h, ν.2.2⟩ else 0
    by_cases hν : ν.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left_of_eq_true (eq_true (hu_mem.mpr hν)),
        dite_eq_left_of_eq_true (eq_true hν)]
      exact hc_mem (hu_mem.mpr hν) hν
    · rw [dite_eq_right_of_eq_false (eq_false (mt hu_mem.mp hν)),
        dite_eq_right_of_eq_false (eq_false hν)]
  obtain ⟨Q'_prod, G'_prod, -, hG'_ne, hQ'_conv, hQG'_conv⟩ :=
    exists_Q_prod_of_w hF P 𝔫 hd cl w' rfl
  let embF' := formalQSeriesEmbed (polarization_le_rmExtQLattice ep) ℂ
    (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ)
  have hser_eq : unitTwistQ hu Q'_prod * (Q'_prod * embF') =
      Q'_prod * unitTwistQ hu (Q'_prod * embF') := by
    rw [map_mul (unitTwistQ hu), hemb_u]; ring
  have hLHS : IsConvergentQSeries (unitTwistQ hu Q'_prod * (Q'_prod * embF'))
      (fun τ ↦ G'_prod.1 (diagU1 u • τ) * (φ' τ * G'_prod.1 τ)) := by
    rw [show embF' = q_compCancel ep (D_cl P 𝔫 d_glob cl) w' from hq'.symm]
    exact hasSum_formalQSeries_mul (isConvergentQSeries_unitTwistQ hu hQ'_conv) hQG'_conv
  have hRHS : IsConvergentQSeries (Q'_prod * unitTwistQ hu (Q'_prod * embF'))
      (fun τ ↦ G'_prod.1 τ * (φ' (diagU1 u • τ) * G'_prod.1 (diagU1 u • τ))) := by
    rw [show embF' = q_compCancel ep (D_cl P 𝔫 d_glob cl) w' from hq'.symm]
    exact hasSum_formalQSeries_mul hQ'_conv (isConvergentQSeries_unitTwistQ hu hQG'_conv)
  rw [hser_eq] at hLHS
  have hpt : ∀ τ, G'_prod.1 (diagU1 u • τ) * (φ' τ * G'_prod.1 τ) =
      G'_prod.1 τ * (φ' (diagU1 u • τ) * G'_prod.1 (diagU1 u • τ)) :=
    fun τ ↦ (hLHS τ).2.unique (hRHS τ).2
  have hu_inv (τ : HilbertHalfSpace F) : ∃ τ', diagU1 u • τ' = τ :=
    ⟨diagU1 u⁻¹ • τ, by
      rw [← mul_smul, show diagU1 u * diagU1 u⁻¹ = 1 from
        Units.ext (by
          simp [diagU1_coe, Matrix.one_fin_two]
          rw [Algebra.smul_def, mul_inv_cancel₀ ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne u.ne_zero)]),
        one_smul]⟩
  ext τ; rw [slash_diagU1_eq _ hu]
  exact hol_cancel_of_prod_eq (diagU1_mem_GL2Plus hu) hG'_ne hu_inv (φ_h := φ'_h) hpt τ

end BridgeHelpers

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
