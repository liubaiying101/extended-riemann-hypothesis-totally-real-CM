module

public import Lib.HilbertModularForms.Silliman.Rationality.Descent.InvarianceInterface
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.WeightKStep
import Lib.HilbertModularForms.Geometry.Engine.GaloisDescentQExp
import Lib.HilbertModularForms.Silliman.Rationality.Descent.BasisProduct
import Lib.HilbertModularForms.Silliman.Rationality.Descent.GaloisDescentQExp
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQExp
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ModularFormsDiv
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weight-`k` Shift-and-Divide Rationality Descent (`WeightKDescent`)

Second half of the weight-`k` shift-and-divide engine:
1. `weightK_descent_core`: combines `exists_mH_fixed`, `shiftedSubspace_spanned`,
   `exists_qExp_descent_of_mul_const_one`, `bddDenom_of_mul_and_pow_bddDenom`, and
   `mem_intSpan_of_galoisStable_bddDenom` to prove integral spanning for any `U_k` (`ModularForms`
   or `CuspForms`).
2. `clause1_of_shiftForm`: discharges both `IntegralLatticeFull P k 𝔫` and
   `qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ` at fixed level `𝔫` and
   arbitrary weight `k ≥ 2` given `S3M3InvarianceInput` and a bounded-denominator shifting form.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section WeightKDescentCore

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem weightK_descent_core (hM3 : S3M3InvarianceInput)
    (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {k : ℤ} (hk : 2 ≤ k)
    {H_sh : AdelicFn F} (hH_mem : H_sh ∈ ModularForms (w_sh_val P 𝔫 k) (K1 𝔫))
    (hH_const : (qExp P (w_sh_val P 𝔫 k) H_sh).const = fun _ ↦ 1)
    {qH : QExpansion F ℚ} {dH : ℤ} (hdH : dH ≠ 0)
    (hqH : QExpansion.map (algebraMap ℚ ℂ) qH = qExp P (w_sh_val P 𝔫 k) H_sh)
    (hqH_bdd : (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.2 cl))
    (U_k : Submodule ℂ (AdelicFn F)) (hU_le : U_k ≤ ModularForms k (K1 𝔫))
    (V_W : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      Submodule ℂ (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 k.toNat))
    (hVW_le : V_W ≤ modSubspace hF P 𝔫 (show 0 < k.toNat by omega))
    (hVW_span : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ z ∈ V_W, z ∈ Submodule.span ℂ
        ((fun m : MFull P 𝔫 k.toNat ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
          {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V_W}))
    (hVW_gal : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ (σ : Gal(K_glob P 𝔫/ℚ)) (m : MFull P 𝔫 k.toNat),
        (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V_W →
        (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 k.toNat σ m ∈ V_W)
    (hPow_mem : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ f ∈ U_k, ∃ zF ∈ V_W,
        ∀ cl, (anFullEquiv hF P 𝔫 (show 0 < k.toNat by omega) zF cl).1 =
          component P cl (powFn f (W_tot P 𝔫)))
    (hDiv : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ (zG : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 (shift_mult P 𝔫 k))
        (zF : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 k.toNat),
        zG ∈ modSubspace hF P 𝔫 (shift_mult_pos P 𝔫 k) → zF ∈ V_W →
        (∀ cl τ, (anFullEquiv hF P 𝔫 (shift_mult_pos P 𝔫 k) zG cl).1 τ ^ W_tot P 𝔫 =
          (anFullEquiv hF P 𝔫 (show 0 < k.toNat by omega) zF cl).1 τ *
            component P cl H_sh τ ^ W_tot P 𝔫) →
        ∃ f ∈ U_k, ∀ cl, component P cl (mulFn f H_sh) =
          (anFullEquiv hF P 𝔫 (shift_mult_pos P 𝔫 k) zG cl).1) :
    qExpImage P k U_k ≤ Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) (qExpImage P k U_k).toAddSubgroup :
        Set (QExpansion F ℤ))) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  have : IsCyclotomicExtension {m_glob P 𝔫} ℚ (K_glob P 𝔫) :=
    CyclotomicField.isCyclotomicExtension (m_glob P 𝔫) ℚ
  have : IsGalois ℚ (K_glob P 𝔫) :=
    IsCyclotomicExtension.isGalois {m_glob P 𝔫} ℚ (K_glob P 𝔫)
  let W := W_tot P 𝔫
  have hW1 : 1 ≤ W := le_trans (by norm_num) (two_le_W_tot P 𝔫)
  let d_sh := shift_mult P 𝔫 k
  have hd_sh : 0 < d_sh := shift_mult_pos P 𝔫 k
  let w_sh := w_sh_val P 𝔫 k
  have hw4 : 4 ≤ w_sh := four_le_w_sh_val P 𝔫 hk
  let kN := k.toNat
  have hkN_pos : 0 < kN := by omega
  have hkN_eq : (kN : ℤ) = k := Int.toNat_of_nonneg (by omega)
  let wN := w_sh.toNat
  have hwN_pos : 0 < wN := by omega
  have hwN_eq : (wN : ℤ) = w_sh := Int.toNat_of_nonneg (by omega)
  have hdeg_add : kN + wN = W * d_sh := by
    have hZ : ((kN + wN : ℕ) : ℤ) = ((W * d_sh : ℕ) : ℤ) := by
      have h := add_w_sh_val P 𝔫 k
      dsimp only [W, d_sh, w_sh] at *
      push_cast at h ⊢
      rw [hkN_eq, hwN_eq, h, mul_comm]
    exact_mod_cast hZ
  have hdeg_pow : (W - 1 + 1) * d_sh = W * d_sh := by rw [Nat.sub_add_cancel hW1]
  have hwt_kW : ((W : ℤ) * k) = ((kN * W : ℕ) : ℤ) := by push_cast; rw [hkN_eq]; ring
  have hwt_sum : k + w_sh = ((d_sh * W : ℕ) : ℤ) := add_w_sh_val P 𝔫 k
  have hqH_const : qH.2 = fun _ ↦ 1 := funext fun cl ↦ by
    have h1 := congrFun (congrArg Prod.snd hqH) cl
    change algebraMap ℚ ℂ (qH.2 cl) = (qExp P w_sh H_sh).const cl at h1
    rw [hH_const] at h1
    exact (algebraMap ℚ ℂ).injective (h1.trans (map_one _).symm)
  let qH_K : QExpansion F (K_glob P 𝔫) := QExpansion.map (algebraMap ℚ (K_glob P 𝔫)) qH
  have hqH_K_const : qH_K.2 = fun _ ↦ 1 := funext fun cl ↦ by
    change algebraMap ℚ (K_glob P 𝔫) (qH.2 cl) = 1; rw [hqH_const, map_one]
  have hqH_K_map : QExpansion.map (ιK_glob P 𝔫) qH_K = qExp P w_sh H_sh := by
    rw [← QExpansion.map_comp, RingHom.ext_rat ((ιK_glob P 𝔫).comp _) (algebraMap ℚ ℂ), hqH]
  have hqH_K_gal (σ : Gal(K_glob P 𝔫/ℚ)) : QExpansion.map σ.toRingHom qH_K = qH_K := by
    dsimp only [qH_K]
    rw [← QExpansion.map_comp, show σ.toRingHom.comp (algebraMap ℚ (K_glob P 𝔫)) =
      algebraMap ℚ (K_glob P 𝔫) from RingHom.ext_rat _ _]
  have hqH_K_bdd : (∀ 𝔪, ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) = (dH : K_glob P 𝔫) * qH_K.1 𝔪) ∧
      (∀ cl, ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) = (dH : K_glob P 𝔫) * qH_K.2 cl) :=
    ⟨fun 𝔪 ↦ let ⟨n, hn⟩ := hqH_bdd.1 𝔪
      ⟨(n : O_glob P 𝔫), by simpa [qH_K, QExpansion.map] using congrArg (algebraMap ℚ (K_glob P 𝔫)) hn⟩,
     fun cl ↦ let ⟨n, hn⟩ := hqH_bdd.2 cl
      ⟨(n : O_glob P 𝔫), by simpa [qH_K, QExpansion.map] using congrArg (algebraMap ℚ (K_glob P 𝔫)) hn⟩⟩
  obtain ⟨m_H, hmH_an, hmH_gal⟩ := exists_mH_fixed hM3 hF P 𝔫 hk hH_mem hqH
  let V_k := shiftedSubspace hF P 𝔫 k H_sh U_k
  have hVk_span : V_k = Submodule.span ℂ
      ((fun m : MFull P 𝔫 d_sh ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
        {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V_k}) :=
    shiftedSubspace_spanned hM3 hF P 𝔫 hk hH_mem m_H hmH_an U_k hU_le V_W hVW_span hPow_mem hDiv
  -- Every K_glob-point m ∈ V_k gives qf ∈ QExpansion F K_glob with Gal-stability + bdd denom
  have hK_point_good (m : MFull P 𝔫 d_sh) (hm : (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V_k) :
      ∃ qf : QExpansion F (K_glob P 𝔫),
        (∀ f ∈ U_k, (∀ cl, (anFullEquiv hF P 𝔫 hd_sh ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) cl).1 =
            component P cl (mulFn f H_sh)) → qExp P k f = QExpansion.map (ιK_glob P 𝔫) qf) ∧
        (∀ σ : Gal(K_glob P 𝔫/ℚ),
          QExpansion.map ((ιK_glob P 𝔫).comp σ.toRingHom) qf ∈ qExpImage P k U_k) ∧
        (∃ d : ℤ, d ≠ 0 ∧
          (∀ 𝔪, ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) = (d : K_glob P 𝔫) * qf.1 𝔪) ∧
          (∀ cl, ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) = (d : K_glob P 𝔫) * qf.2 cl)) := by
    obtain ⟨f, hf, hmf⟩ := hm
    have hfM : f ∈ ModularForms k (K1 𝔫) := hU_le hf
    have hmul_M : mulFn f H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
      hwt_sum ▸ mulFn_mem_ModularForms hfM hH_mem
    have hqG_eq : QExpansion.mul P (qExp P k f) (QExpansion.map (ιK_glob P 𝔫) qH_K) =
        QExpansion.map (ιK_glob P 𝔫) (qLFull_K P 𝔫 d_sh m) := by
      rw [hqH_K_map, ← qExp_mulFn P hfM hH_mem, hwt_sum,
        qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul_M hmf,
        qLFull_ℂ_tmul, one_smul]
    obtain ⟨qf, hqf_map, hqf_mul⟩ :=
      exists_qExp_descent_of_mul_const_one P (ιK_glob P 𝔫) hqH_K_const hqG_eq
    obtain ⟨zF, hzF_mem, hzF_an⟩ := hPow_mem f hf
    have hfW_M : powFn f W ∈ ModularForms ((kN * W : ℕ) : ℤ) (K1 𝔫) := by
      rw [← hwt_kW]; exact powFn_mem_ModularForms hfM hW1
    have hzF_q : qLFull_ℂ P 𝔫 kN zF = QExpansion.map (ιK_glob P 𝔫) (qExpPowPos P qf (W - 1)) := by
      rw [← qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hkN_pos hfW_M hzF_an,
        ← hwt_kW, qExp_powFn P hfM hW1, ← hqf_map, ← QExpansion.map_powPos]
    obtain ⟨mF, hmF_eq, hmF_V, hmF_q⟩ :=
      exists_K_point_of_qExp_in_K hF P 𝔫 hkN_pos V_W hVW_le hVW_span hzF_mem hzF_q
    have hpow_K : castMFull P 𝔫 hdeg_pow (powPosLFull_K P 𝔫 d_sh (W - 1) m) =
        castMFull P 𝔫 hdeg_add (mulLFull_K P 𝔫 kN wN mF m_H) := by
      apply one_tmul_injective (K := K_glob P 𝔫)
      apply (anFullEquiv hF P 𝔫 (mul_pos (by omega : 0 < W) hd_sh)).injective
      ext cl τ
      have h1 : (1 : ℂ) ⊗ₜ[K_glob P 𝔫] castMFull P 𝔫 hdeg_pow (powPosLFull_K P 𝔫 d_sh (W - 1) m) =
          castMFullℂ P 𝔫 hdeg_pow (powPosLFull_ℂ P 𝔫 d_sh (W - 1) ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m)) := by
        rw [powPosLFull_ℂ_one_tmul, castMFullℂ_tmul]
      have h2 : (1 : ℂ) ⊗ₜ[K_glob P 𝔫] castMFull P 𝔫 hdeg_add (mulLFull_K P 𝔫 kN wN mF m_H) =
          castMFullℂ P 𝔫 hdeg_add (mulLFull_ℂ P 𝔫 kN wN zF ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H)) := by
        rw [← hmF_eq, mulLFull_ℂ_tmul, one_mul, castMFullℂ_tmul]
      dsimp only
      rw [h1, h2]
      have hL := congrFun (anFullEquiv_cast hF P 𝔫 hdeg_pow
        (Nat.mul_pos (Nat.succ_pos (W - 1)) hd_sh)
        (powPosLFull_ℂ P 𝔫 d_sh (W - 1) ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m)) cl) τ
      have hR := congrFun (anFullEquiv_cast hF P 𝔫 hdeg_add (add_pos hkN_pos hwN_pos)
        (mulLFull_ℂ P 𝔫 kN wN zF ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H)) cl) τ
      rw [hL, hR, anFullEquiv_powPos hF P 𝔫 hd_sh (W - 1), Nat.sub_add_cancel hW1,
        anFullEquiv_mul hF P 𝔫 hkN_pos hwN_pos, hmf cl, hzF_an cl, hmH_an cl]
      change (component P cl f τ * component P cl H_sh τ) ^ W =
        component P cl f τ ^ W * component P cl H_sh τ ^ W
      rw [mul_pow]
    refine ⟨qf, fun f' hf' hmf' ↦ ?_, fun σ ↦ ?_, ?_⟩
    · have hmul' : mulFn f' H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
        hwt_sum ▸ mulFn_mem_ModularForms (hU_le hf') hH_mem
      have hq' : QExpansion.mul P (qExp P k f') (qExp P w_sh H_sh) =
          QExpansion.mul P (qExp P k f) (qExp P w_sh H_sh) := by
        rw [← qExp_mulFn P (hU_le hf') hH_mem, ← qExp_mulFn P hfM hH_mem, hwt_sum,
          qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul' hmf',
          qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul_M hmf]
      exact (qExp_mul_right_cancel_const_one P hH_const hq').trans hqf_map.symm
    · have hpow_σ := congrArg (galLFull_K P 𝔫 (W * d_sh) σ) hpow_K
      rw [galLFull_K_cast, galLFull_K_cast, galLFull_K_powPos, galLFull_K_mul, hmH_gal] at hpow_σ
      have hσm_mod : (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_sh σ m ∈ modSubspace hF P 𝔫 hd_sh :=
        hM3.modSubspace_gal hF P 𝔫 hd_sh σ m ⟨mulFn f H_sh, hmul_M, hmf⟩
      have hσmF_V : (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 kN σ mF ∈ V_W := hVW_gal σ mF hmF_V
      have hpow_pt (cl : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
          (anFullEquiv hF P 𝔫 hd_sh ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_sh σ m) cl).1 τ ^ W =
            (anFullEquiv hF P 𝔫 hkN_pos ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 kN σ mF) cl).1 τ *
              component P cl H_sh τ ^ W := by
        have hEq := congrFun (congrArg (fun u : MFull P 𝔫 (W * d_sh) ↦
          (anFullEquiv hF P 𝔫 (mul_pos (by omega : 0 < W) hd_sh)
            ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] u) cl).1) hpow_σ) τ
        have h1 : (1 : ℂ) ⊗ₜ[K_glob P 𝔫] castMFull P 𝔫 hdeg_pow
              (powPosLFull_K P 𝔫 d_sh (W - 1) (galLFull_K P 𝔫 d_sh σ m)) =
            castMFullℂ P 𝔫 hdeg_pow (powPosLFull_ℂ P 𝔫 d_sh (W - 1)
              ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_sh σ m)) := by
          rw [powPosLFull_ℂ_one_tmul, castMFullℂ_tmul]
        have h2 : (1 : ℂ) ⊗ₜ[K_glob P 𝔫] castMFull P 𝔫 hdeg_add
              (mulLFull_K P 𝔫 kN wN (galLFull_K P 𝔫 kN σ mF) m_H) =
            castMFullℂ P 𝔫 hdeg_add (mulLFull_ℂ P 𝔫 kN wN
              ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 kN σ mF) ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H)) := by
          rw [mulLFull_ℂ_tmul, one_mul, castMFullℂ_tmul]
        rw [h1, h2] at hEq
        have hL := congrFun (anFullEquiv_cast hF P 𝔫 hdeg_pow
          (Nat.mul_pos (Nat.succ_pos (W - 1)) hd_sh)
          (powPosLFull_ℂ P 𝔫 d_sh (W - 1) ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_sh σ m)) cl) τ
        have hR := congrFun (anFullEquiv_cast hF P 𝔫 hdeg_add (add_pos hkN_pos hwN_pos)
          (mulLFull_ℂ P 𝔫 kN wN ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 kN σ mF)
            ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H)) cl) τ
        rw [hL, hR, anFullEquiv_powPos hF P 𝔫 hd_sh (W - 1), Nat.sub_add_cancel hW1,
          anFullEquiv_mul hF P 𝔫 hkN_pos hwN_pos, hmH_an cl] at hEq
        exact hEq
      obtain ⟨f_σ, hf_σ, hfσ_eq⟩ := hDiv ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_sh σ m)
        ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 kN σ mF) hσm_mod hσmF_V hpow_pt
      have hmul_σ : mulFn f_σ H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
        hwt_sum ▸ mulFn_mem_ModularForms (hU_le hf_σ) hH_mem
      have hq_σ : QExpansion.mul P (qExp P k f_σ) (qExp P w_sh H_sh) =
          QExpansion.mul P (QExpansion.map ((ιK_glob P 𝔫).comp σ.toRingHom) qf) (qExp P w_sh H_sh) := by
        rw [← qExp_mulFn P (hU_le hf_σ) hH_mem, hwt_sum,
          qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul_σ (fun cl ↦ (hfσ_eq cl).symm),
          qLFull_ℂ_tmul, one_smul, qLFull_K_gal, ← hqf_mul, QExpansion.map_mul, QExpansion.map_mul,
          hqH_K_gal, hqH_K_map, ← QExpansion.map_comp]
      exact (mem_qExpImage_iff P k (hU_le.trans (ModularForms_le_holomorphic k (K1 𝔫)))).mpr
        ⟨f_σ, hf_σ, qExp_mul_right_cancel_const_one P hH_const hq_σ⟩
    · obtain ⟨dG, hdG, hG1, hG2⟩ := qLFull_K_bddDenom P 𝔫 d_sh m
      obtain ⟨dF, hdF, hF1, hF2⟩ := qLFull_K_bddDenom P 𝔫 kN mF
      have hbdd := bddDenom_of_mul_and_pow_bddDenom P hW1 hqf_mul hmF_q.symm hqH_K_const
        hdH hdG hdF hqH_K_bdd ⟨hG1, hG2⟩ ⟨hF1, hF2⟩
      exact ⟨dF, hdF, hbdd.1, hbdd.2⟩
  -- Assemble via mem_intSpan_of_galoisStable_bddDenom
  let L_int := Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
    (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) (qExpImage P k U_k).toAddSubgroup :
      Set (QExpansion F ℤ)))
  intro c hc
  obtain ⟨f, hf, rfl⟩ := (mem_qExpImage_iff P k (hU_le.trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp hc
  have hmul_M : mulFn f H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
    hwt_sum ▸ mulFn_mem_ModularForms (hU_le hf) hH_mem
  let z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_sh :=
    (anFullEquiv hF P 𝔫 hd_sh).symm fun cl ↦
      ⟨component P cl (mulFn f H_sh), hM3.component_mem_pkg hF P 𝔫 hd_sh hmul_M cl⟩
  have hz_an (cl : NarrowClassGroup F) :
      (anFullEquiv hF P 𝔫 hd_sh z cl).1 = component P cl (mulFn f H_sh) := by
    dsimp only [z]; rw [(anFullEquiv hF P 𝔫 hd_sh).apply_symm_apply]
  have hz_Vk : z ∈ Submodule.span ℂ
      ((fun m : MFull P 𝔫 d_sh ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
        {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V_k}) := hVk_span ▸ ⟨f, hf, hz_an⟩
  suffices hgen : ∀ z' ∈ Submodule.span ℂ
      ((fun m : MFull P 𝔫 d_sh ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
        {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V_k}),
      ∀ g ∈ U_k, (∀ cl, (anFullEquiv hF P 𝔫 hd_sh z' cl).1 = component P cl (mulFn g H_sh)) →
        qExp P k g ∈ L_int from hgen z hz_Vk f hf hz_an
  intro z' hz'
  induction hz' using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨m, hm, rfl⟩
    obtain ⟨qf, hqf_eq, hqf_gal, d, hd, h1, h2⟩ := hK_point_good m hm
    intro g hg hmg
    rw [hqf_eq g hg hmg]
    exact mem_intSpan_of_galoisStable_bddDenom (ιK_glob P 𝔫) (qExpImage P k U_k) qf
      hqf_gal d hd h1 h2
  | zero =>
    intro g hg h0
    have hmul0 : mulFn g H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
      hwt_sum ▸ mulFn_mem_ModularForms (hU_le hg) hH_mem
    have hq0 : QExpansion.mul P (qExp P k g) (qExp P w_sh H_sh) = QExpansion.mul P 0 (qExp P w_sh H_sh) := by
      rw [← qExp_mulFn P (hU_le hg) hH_mem, hwt_sum,
        qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul0 h0, map_zero, map_zero,
        LinearMap.zero_apply]
    rw [qExp_mul_right_cancel_const_one P hH_const hq0]; exact L_int.zero_mem
  | add x y hx hy ihx ihy =>
    obtain ⟨gx, hgx, hgx_eq⟩ : x ∈ V_k := hVk_span ▸ hx
    obtain ⟨gy, hgy, hgy_eq⟩ : y ∈ V_k := hVk_span ▸ hy
    intro g hg hadd
    have hmul_g : mulFn g H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
      hwt_sum ▸ mulFn_mem_ModularForms (hU_le hg) hH_mem
    have hmul_xy : mulFn (gx + gy) H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
      hwt_sum ▸ mulFn_mem_ModularForms (hU_le (U_k.add_mem hgx hgy)) hH_mem
    have hcomp_eq : ∀ cl, component P cl (mulFn g H_sh) = component P cl (mulFn (gx + gy) H_sh) := fun cl ↦ by
      rw [← hadd cl, map_add, Pi.add_apply, Submodule.coe_add, hgx_eq cl, hgy_eq cl]
      ext τ; simp [component, mulFn]; ring
    have hadd_q : qExp P k (gx + gy) = qExp P k gx + qExp P k gy :=
      (qExpLinear P k).map_add ⟨gx, ModularForms_le_holomorphic _ _ (hU_le hgx)⟩
        ⟨gy, ModularForms_le_holomorphic _ _ (hU_le hgy)⟩
    have hq_mul : QExpansion.mul P (qExp P k g) (qExp P w_sh H_sh) =
        QExpansion.mul P (qExp P k gx + qExp P k gy) (qExp P w_sh H_sh) := by
      rw [← hadd_q, ← qExp_mulFn P (hU_le hg) hH_mem, ← qExp_mulFn P (hU_le (U_k.add_mem hgx hgy)) hH_mem,
        hwt_sum, qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul_g hadd,
        qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul_xy
          (fun cl ↦ (hadd cl).trans (hcomp_eq cl))]
    rw [qExp_mul_right_cancel_const_one P hH_const hq_mul]
    exact L_int.add_mem (ihx gx hgx hgx_eq) (ihy gy hgy hgy_eq)
  | smul a x hx ihx =>
    obtain ⟨gx, hgx, hgx_eq⟩ : x ∈ V_k := hVk_span ▸ hx
    intro g hg hsmul
    have hmul_g : mulFn g H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
      hwt_sum ▸ mulFn_mem_ModularForms (hU_le hg) hH_mem
    have hmul_x : mulFn (a • gx) H_sh ∈ ModularForms ((d_sh * W : ℕ) : ℤ) (K1 𝔫) :=
      hwt_sum ▸ mulFn_mem_ModularForms (hU_le (U_k.smul_mem a hgx)) hH_mem
    have hcomp_eq : ∀ cl, component P cl (mulFn g H_sh) = component P cl (mulFn (a • gx) H_sh) := fun cl ↦ by
      rw [← hsmul cl, map_smul, Pi.smul_apply, Submodule.coe_smul, hgx_eq cl]
      ext τ; simp [component, mulFn, smul_eq_mul]; ring
    have hsm_q : qExp P k (a • gx) = a • qExp P k gx :=
      (qExpLinear P k).map_smul a ⟨gx, ModularForms_le_holomorphic _ _ (hU_le hgx)⟩
    have hq_mul : QExpansion.mul P (qExp P k g) (qExp P w_sh H_sh) =
        QExpansion.mul P (a • qExp P k gx) (qExp P w_sh H_sh) := by
      rw [← hsm_q, ← qExp_mulFn P (hU_le hg) hH_mem, ← qExp_mulFn P (hU_le (U_k.smul_mem a hgx)) hH_mem,
        hwt_sum, qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul_g hsmul,
        qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd_sh hmul_x
          (fun cl ↦ (hsmul cl).trans (hcomp_eq cl))]
    rw [qExp_mul_right_cancel_const_one P hH_const hq_mul]
    exact L_int.smul_mem a (ihx gx hgx hgx_eq)

/-- **Fixed-level arbitrary-weight Clause 1 from `S3M3InvarianceInput` + a shifting form `H_sh`:**
discharges BOTH `IntegralLatticeFull P k 𝔫` and `qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ`. -/
theorem clause1_of_shiftForm (hM3 : S3M3InvarianceInput)
    (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {k : ℤ} (hk : 2 ≤ k)
    {H_sh : AdelicFn F} (hH_mem : H_sh ∈ ModularForms (w_sh_val P 𝔫 k) (K1 𝔫))
    (hH_const : (qExp P (w_sh_val P 𝔫 k) H_sh).const = fun _ ↦ 1)
    {qH : QExpansion F ℚ} {dH : ℤ} (hdH : dH ≠ 0)
    (hqH : QExpansion.map (algebraMap ℚ ℂ) qH = qExp P (w_sh_val P 𝔫 k) H_sh)
    (hqH_bdd : (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.2 cl)) :
    IntegralLatticeFull P k 𝔫 ∧
      qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  have hW1 : 1 ≤ W_tot P 𝔫 := le_trans (by norm_num) (two_le_W_tot P 𝔫)
  have hkN_pos : 0 < k.toNat := by omega
  have hwt_kW : ((W_tot P 𝔫 : ℤ) * k) = ((k.toNat * W_tot P 𝔫 : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
  have hwt_sum : k + w_sh_val P 𝔫 k = ((shift_mult P 𝔫 k * W_tot P 𝔫 : ℕ) : ℤ) :=
    add_w_sh_val P 𝔫 k
  have hH_ne : ∀ cl, ∃ τ₀, component P cl H_sh τ₀ ≠ 0 :=
    component_ne_zero_of_const_one P hH_const
  constructor
  · exact weightK_descent_core hM3 hF P 𝔫 hk hH_mem hH_const hdH hqH hqH_bdd
      (ModularForms k (K1 𝔫)) le_rfl (modSubspace hF P 𝔫 hkN_pos) le_rfl
      (hM3.modSubspace_spanned hF P 𝔫 hkN_pos) (hM3.modSubspace_gal hF P 𝔫 hkN_pos)
      (fun f hf ↦ by
        have hfw : powFn f (W_tot P 𝔫) ∈ ModularForms ((k.toNat * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫) := by
          rw [← hwt_kW]; exact powFn_mem_ModularForms hf hW1
        refine ⟨(anFullEquiv hF P 𝔫 hkN_pos).symm fun cl ↦
            ⟨component P cl (powFn f (W_tot P 𝔫)), hM3.component_mem_pkg hF P 𝔫 hkN_pos hfw cl⟩,
          ⟨powFn f (W_tot P 𝔫), hfw, fun cl ↦ by rw [(anFullEquiv hF P 𝔫 hkN_pos).apply_symm_apply]⟩,
          fun cl ↦ by rw [(anFullEquiv hF P 𝔫 hkN_pos).apply_symm_apply]⟩)
      (fun zG zF ⟨G, hG, hGz⟩ ⟨Fw, hFw, hFwz⟩ hpow ↦ by
        have hFw' : Fw ∈ ModularForms ((W_tot P 𝔫 : ℤ) * k) (K1 𝔫) := hwt_kW.symm ▸ hFw
        have hG' : G ∈ ModularForms (k + w_sh_val P 𝔫 k) (K1 𝔫) := hwt_sum.symm ▸ hG
        obtain ⟨f, hf, hfeq⟩ := mem_ModularForms_of_mul_eq P hW1
          (G := fun cl ↦ (anFullEquiv hF P 𝔫 (shift_mult_pos P 𝔫 k) zG cl).1) hH_mem hFw' hH_ne
          (fun cl γ hγ ↦ by rw [hGz cl]; exact component_slash_eq P hG' hγ)
          (fun cl ↦ by rw [hGz cl]; exact component_isHolomorphic P cl hG')
          (fun cl τ ↦ by rw [← hFwz cl]; exact hpow cl τ)
        exact ⟨f, hf, hfeq⟩)
  · exact weightK_descent_core hM3 hF P 𝔫 hk hH_mem hH_const hdH hqH hqH_bdd
      (CuspForms k (K1 𝔫)) (CuspForms_le_ModularForms k (K1 𝔫))
      (cuspSubspace hF P 𝔫 hkN_pos) (cuspSubspace_le_modSubspace hF P 𝔫 hkN_pos)
      (hM3.cuspSubspace_spanned hF P 𝔫 hkN_pos) (hM3.cuspSubspace_gal hF P 𝔫 hkN_pos)
      (fun f hf ↦ by
        have hfw : powFn f (W_tot P 𝔫) ∈ CuspForms ((k.toNat * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫) := by
          rw [← hwt_kW]; exact powFn_mem_CuspForms hf hW1
        refine ⟨(anFullEquiv hF P 𝔫 hkN_pos).symm fun cl ↦
            ⟨component P cl (powFn f (W_tot P 𝔫)), hM3.component_mem_pkg hF P 𝔫 hkN_pos hfw.1 cl⟩,
          ⟨powFn f (W_tot P 𝔫), hfw, fun cl ↦ by rw [(anFullEquiv hF P 𝔫 hkN_pos).apply_symm_apply]⟩,
          fun cl ↦ by rw [(anFullEquiv hF P 𝔫 hkN_pos).apply_symm_apply]⟩)
      (fun zG zF ⟨G, hG, hGz⟩ ⟨Fw, hFw, hFwz⟩ hpow ↦ by
        have hFw' : Fw ∈ CuspForms ((W_tot P 𝔫 : ℤ) * k) (K1 𝔫) := hwt_kW.symm ▸ hFw
        have hG' : G ∈ ModularForms (k + w_sh_val P 𝔫 k) (K1 𝔫) := hwt_sum.symm ▸ hG
        obtain ⟨f, hf, hfeq⟩ := mem_CuspForms_of_mul_eq P hW1
          (G := fun cl ↦ (anFullEquiv hF P 𝔫 (shift_mult_pos P 𝔫 k) zG cl).1) hH_mem hFw' hH_ne
          (fun cl γ hγ ↦ by rw [hGz cl]; exact component_slash_eq P hG' hγ)
          (fun cl ↦ by rw [hGz cl]; exact component_isHolomorphic P cl hG')
          (fun cl τ ↦ by rw [← hFwz cl]; exact hpow cl τ)
        exact ⟨f, hf, hfeq⟩)

end WeightKDescentCore

end Lib.HilbertModularForms.Silliman.Rationality.Descent
