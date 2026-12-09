module

public import Lib.HilbertModularForms.Silliman.Rationality.Descent.BasisProduct
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.GaloisDescentQExp
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.InvarianceInterface
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.QExpDivision
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ModularFormsDiv
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQExp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Adelic Powers, Shifting-Form Descent `m_H`, and `Aut(ℂ / K_glob)`-Descent of `V_k` (`WeightKStep`)

First half of the weight-`k` shift-and-divide engine:
1. `powFn`, `powFn_mem_ModularForms`, `powFn_mem_CuspForms`, `qExp_powFn`, and
   `component_ne_zero_of_const_one`.
2. `exists_mH_fixed`: descends `H_sh ^ W` to a `Gal(K_glob/ℚ)`-fixed point `m_H ∈ MFull P 𝔫 wN`.
3. `shiftedSubspace` & `shiftedSubspace_spanned`: proves the shifted subspace `f ↦ f * H_sh`
   inside `ℂ ⊗[K_glob] MFull P 𝔫 (shift_mult P 𝔫 k)` is `Aut(ℂ / K_glob)`-stable and spanned over
   `ℂ` by its `K_glob`-rational points.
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

section AdelicPowers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Pointwise `n`-th power of an adelic function. -/
def powFn (f : AdelicFn F) (n : ℕ) : AdelicFn F :=
  fun z g ↦ (f z g) ^ n

lemma powFn_mem_ModularForms {k : ℤ} {K : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 F) F))}
    {f : AdelicFn F}
    (hf : f ∈ ModularForms k K) : ∀ {n : ℕ}, 1 ≤ n → powFn f n ∈ ModularForms ((n : ℤ) * k) K := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have h1 : powFn f 1 = f := by ext z g; simp [powFn]
      simpa [h1] using hf
    · have hmul : powFn f (m + 1 + 1) = mulFn f (powFn f (m + 1)) := by
        ext z g; simp [powFn, mulFn, pow_succ']
      have hwt : (((m + 1 + 1 : ℕ) : ℤ) * k) = k + ((m + 1 : ℕ) : ℤ) * k := by push_cast; ring
      rw [hmul, hwt]
      exact mulFn_mem_ModularForms hf (ih (Nat.succ_pos m))

lemma powFn_mem_CuspForms {k : ℤ} {K : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 F) F))}
    {f : AdelicFn F}
    (hf : f ∈ CuspForms k K) : ∀ {n : ℕ}, 1 ≤ n → powFn f n ∈ CuspForms ((n : ℤ) * k) K := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have h1 : powFn f 1 = f := by ext z g; simp [powFn]
      simpa [h1] using hf
    · have hmul : powFn f (m + 1 + 1) = mulFn f (powFn f (m + 1)) := by
        ext z g; simp [powFn, mulFn, pow_succ']
      have hwt : (((m + 1 + 1 : ℕ) : ℤ) * k) = k + ((m + 1 : ℕ) : ℤ) * k := by push_cast; ring
      rw [hmul, hwt]
      exact mulFn_mem_CuspForms_left hf (powFn_mem_ModularForms hf.1 (Nat.succ_pos m))

lemma qExp_powFn (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    ∀ {n : ℕ}, 1 ≤ n → qExp P ((n : ℤ) * k) (powFn f n) = qExpPowPos P (qExp P k f) (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have h1 : powFn f 1 = f := by ext z g; simp [powFn]
      simp [h1, qExpPowPos]
    · have hmul : powFn f (m + 1 + 1) = mulFn f (powFn f (m + 1)) := by
        ext z g; simp [powFn, mulFn, pow_succ']
      have hwt : (((m + 1 + 1 : ℕ) : ℤ) * k) = k + ((m + 1 : ℕ) : ℤ) * k := by push_cast; ring
      rw [hmul, hwt, qExp_mulFn P hf (powFn_mem_ModularForms hf (Nat.succ_pos m)),
        ih (Nat.succ_pos m)]
      rfl

lemma component_ne_zero_of_const_one (P : PolarizationData F) {w : ℤ} {H : AdelicFn F}
    (hconst : (qExp P w H).const = fun _ ↦ 1) (cl : NarrowClassGroup F) :
    ∃ τ₀ : HilbertHalfSpace F, component P cl H τ₀ ≠ 0 := by
  by_contra hall; push Not at hall
  have hzero : component P cl H = 0 := funext hall
  have hc0 : fourierCoeff (periodIdeal P cl) (0 : HilbertHalfSpace F → ℂ) 0 = 0 := by
    simp
  have h1 := congrFun hconst cl
  change fourierCoeff (periodIdeal P cl) (component P cl H) 0 * normFactor P w cl = 1 at h1
  rw [hzero, hc0, zero_mul] at h1
  exact zero_ne_one h1

lemma autTensorAction_mem_of_spanned {K M : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup M] [Module K M] {V : Submodule ℂ (ℂ ⊗[K] M)}
    (hspan : ∀ z ∈ V, z ∈ Submodule.span ℂ
      ((fun m : M ↦ (1 : ℂ) ⊗ₜ[K] m) '' {m | (1 : ℂ) ⊗ₜ[K] m ∈ V}))
    (σ : ℂ ≃ₐ[K] ℂ) {z : ℂ ⊗[K] M} (hz : z ∈ V) :
    autTensorAction σ z ∈ V := by
  have hz' := hspan z hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨m, hm, rfl⟩
    rwa [autTensorAction_tmul, map_one]
  | zero => rw [map_zero]; exact V.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact V.add_mem h₁ h₂
  | smul c _ _ h => rw [autTensorAction_smul]; exact V.smul_mem _ h

end AdelicPowers

section ShiftedSubspaceAndMH

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Shifted subspace `{z | ∃ f ∈ U_k, anFullEquiv z = component (f * H_sh)}` inside
`ℂ ⊗[K_glob] MFull P 𝔫 (shift_mult P 𝔫 k)`. -/
def shiftedSubspace (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (k : ℤ) (H_sh : AdelicFn F) (U_k : Submodule ℂ (AdelicFn F)) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    Submodule ℂ (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 (shift_mult P 𝔫 k)) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  { carrier := {z | ∃ f ∈ U_k, ∀ cl,
      (anFullEquiv hF P 𝔫 (shift_mult_pos P 𝔫 k) z cl).1 = component P cl (mulFn f H_sh)}
    zero_mem' := ⟨0, U_k.zero_mem, fun cl ↦ by ext τ; simp [mulFn, component]⟩
    add_mem' := by
      rintro _ _ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
      refine ⟨f₁ + f₂, U_k.add_mem hf₁ hf₂, fun cl ↦ funext fun τ ↦ ?_⟩
      simp only [map_add, Pi.add_apply, Submodule.coe_add, h₁, h₂, component, LinearMap.coe_mk,
        AddHom.coe_mk, mulFn]
      ring
    smul_mem' := by
      rintro c _ ⟨f, hf, h⟩
      refine ⟨c • f, U_k.smul_mem c hf, fun cl ↦ funext fun τ ↦ ?_⟩
      simp only [map_smul, Pi.smul_apply, Submodule.coe_smul, h, component, LinearMap.coe_mk,
        AddHom.coe_mk, mulFn, smul_eq_mul]
      ring }

/-- Descends `H_sh ^ W` to a `Gal(K_glob/ℚ)`-fixed `K_glob`-rational point `m_H ∈ MFull P 𝔫 wN`. -/
theorem exists_mH_fixed (hM3 : S3M3InvarianceInput) (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {k : ℤ} (hk : 2 ≤ k)
    {H_sh : AdelicFn F} (hH_mem : H_sh ∈ ModularForms (w_sh_val P 𝔫 k) (K1 𝔫))
    {qH : QExpansion F ℚ}
    (hqH : QExpansion.map (algebraMap ℚ ℂ) qH = qExp P (w_sh_val P 𝔫 k) H_sh) :
    let wN := (w_sh_val P 𝔫 k).toNat
    have hwN : 0 < wN := by have := four_le_w_sh_val P 𝔫 hk; omega
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∃ m_H : MFull P 𝔫 wN,
      (∀ cl, (anFullEquiv hF P 𝔫 hwN ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H) cl).1 =
        component P cl (powFn H_sh (W_tot P 𝔫))) ∧
      (∀ σ : Gal(K_glob P 𝔫/ℚ), galLFull_K P 𝔫 wN σ m_H = m_H) := by
  intro wN hwN
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  set W := W_tot P 𝔫
  have hW1 : 1 ≤ W := le_trans (by norm_num) (two_le_W_tot P 𝔫)
  have hw4 : 4 ≤ w_sh_val P 𝔫 k := four_le_w_sh_val P 𝔫 hk
  have hwN_eq : (wN : ℤ) = w_sh_val P 𝔫 k := Int.toNat_of_nonneg (by omega)
  have hwt_wW : ((W : ℤ) * w_sh_val P 𝔫 k) = ((wN * W : ℕ) : ℤ) := by
    push_cast; rw [hwN_eq]; ring
  let qH_K : QExpansion F (K_glob P 𝔫) := QExpansion.map (algebraMap ℚ (K_glob P 𝔫)) qH
  have hι_rat : (ιK_glob P 𝔫).comp (algebraMap ℚ (K_glob P 𝔫)) = algebraMap ℚ ℂ :=
    RingHom.ext_rat _ _
  have hqH_K_map : QExpansion.map (ιK_glob P 𝔫) qH_K = qExp P (w_sh_val P 𝔫 k) H_sh := by
    rw [← QExpansion.map_comp, hι_rat, hqH]
  have hqH_K_gal (σ : Gal(K_glob P 𝔫/ℚ)) : QExpansion.map σ.toRingHom qH_K = qH_K := by
    dsimp only [qH_K]
    rw [← QExpansion.map_comp, show σ.toRingHom.comp (algebraMap ℚ (K_glob P 𝔫)) =
      algebraMap ℚ (K_glob P 𝔫) from RingHom.ext_rat _ _]
  have hHW_mem : powFn H_sh W ∈ ModularForms ((wN * W : ℕ) : ℤ) (K1 𝔫) := by
    rw [← hwt_wW]; exact powFn_mem_ModularForms hH_mem hW1
  let z_H : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 wN :=
    (anFullEquiv hF P 𝔫 hwN).symm fun cl ↦
      ⟨component P cl (powFn H_sh W), hM3.component_mem_pkg hF P 𝔫 hwN hHW_mem cl⟩
  have hzH_an (cl : NarrowClassGroup F) :
      (anFullEquiv hF P 𝔫 hwN z_H cl).1 = component P cl (powFn H_sh W) := by
    dsimp only [z_H]; rw [(anFullEquiv hF P 𝔫 hwN).apply_symm_apply]
  have hzH_mod : z_H ∈ modSubspace hF P 𝔫 hwN := ⟨powFn H_sh W, hHW_mem, hzH_an⟩
  have hzH_q : qLFull_ℂ P 𝔫 wN z_H = QExpansion.map (ιK_glob P 𝔫) (qExpPowPos P qH_K (W - 1)) := by
    rw [← qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hwN hHW_mem hzH_an,
      ← hwt_wW, qExp_powFn P hH_mem hW1, ← hqH_K_map, ← QExpansion.map_powPos]
  obtain ⟨m_H, hmH_eq, hmH_mod, hmH_q⟩ := exists_K_point_of_qExp_in_K hF P 𝔫 hwN
    (modSubspace hF P 𝔫 hwN) le_rfl (hM3.modSubspace_spanned hF P 𝔫 hwN) hzH_mod hzH_q
  refine ⟨m_H, fun cl ↦ by rw [hmH_eq, hzH_an cl], fun σ ↦ ?_⟩
  apply qLFull_K_injOn_modSubspace hF P 𝔫 hwN
    (hM3.modSubspace_gal hF P 𝔫 hwN σ m_H hmH_mod) hmH_mod
  rw [qLFull_K_gal, hmH_q, QExpansion.map_powPos, hqH_K_gal]

/-- Proves `shiftedSubspace` is `Aut(ℂ / K_glob)`-stable and spanned over `ℂ` by its `K_glob`-points. -/
theorem shiftedSubspace_spanned (hM3 : S3M3InvarianceInput) (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {k : ℤ} (hk : 2 ≤ k)
    {H_sh : AdelicFn F} (hH_mem : H_sh ∈ ModularForms (w_sh_val P 𝔫 k) (K1 𝔫))
    (m_H : MFull P 𝔫 (w_sh_val P 𝔫 k).toNat)
    (hmH_an : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      have hwN : 0 < (w_sh_val P 𝔫 k).toNat := by have := four_le_w_sh_val P 𝔫 hk; omega
      ∀ cl, (anFullEquiv hF P 𝔫 hwN ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H) cl).1 =
        component P cl (powFn H_sh (W_tot P 𝔫)))
    (U_k : Submodule ℂ (AdelicFn F)) (hU_le : U_k ≤ ModularForms k (K1 𝔫))
    (V_W : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      Submodule ℂ (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 k.toNat))
    (hVW_span : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ z ∈ V_W, z ∈ Submodule.span ℂ
        ((fun m : MFull P 𝔫 k.toNat ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
          {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V_W}))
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
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    shiftedSubspace hF P 𝔫 k H_sh U_k = Submodule.span ℂ
      ((fun m : MFull P 𝔫 (shift_mult P 𝔫 k) ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
        {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ shiftedSubspace hF P 𝔫 k H_sh U_k}) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let W := W_tot P 𝔫
  have hW1 : 1 ≤ W := le_trans (by norm_num) (two_le_W_tot P 𝔫)
  let d_sh := shift_mult P 𝔫 k
  have hd_sh : 0 < d_sh := shift_mult_pos P 𝔫 k
  let kN := k.toNat
  have hkN_pos : 0 < kN := by omega
  let wN := (w_sh_val P 𝔫 k).toNat
  have hw4 : 4 ≤ w_sh_val P 𝔫 k := four_le_w_sh_val P 𝔫 hk
  have hwN_pos : 0 < wN := by omega
  have hdeg_add : kN + wN = W * d_sh := by
    have hZ : ((kN + wN : ℕ) : ℤ) = ((W * d_sh : ℕ) : ℤ) := by
      have h := add_w_sh_val P 𝔫 k
      dsimp only [kN, wN, W, d_sh]
      push_cast at h ⊢
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), h, mul_comm]
    exact_mod_cast hZ
  have hdeg_pow : (W - 1 + 1) * d_sh = W * d_sh := by rw [Nat.sub_add_cancel hW1]
  have hwt_sum : k + w_sh_val P 𝔫 k = ((d_sh * W : ℕ) : ℤ) := add_w_sh_val P 𝔫 k
  have : Module.Finite (K_glob P 𝔫) (MFull P 𝔫 d_sh) := finite_MFull P 𝔫 d_sh
  refine autTensorAction_span_descent (card_le_aleph0_of_numberField (K_glob P 𝔫)) _ fun σ z hz ↦ ?_
  obtain ⟨f, hf, hzf⟩ := hz
  obtain ⟨zF, hzF_mem, hzF_an⟩ := hPow_mem f hf
  let z_H : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 wN := (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H
  have hpow_C : castMFullℂ P 𝔫 hdeg_pow (powPosLFull_ℂ P 𝔫 d_sh (W - 1) z) =
      castMFullℂ P 𝔫 hdeg_add (mulLFull_ℂ P 𝔫 kN wN zF z_H) := by
    apply (anFullEquiv hF P 𝔫 (mul_pos (by omega : 0 < W) hd_sh)).injective
    ext cl τ
    have hL := congrFun (anFullEquiv_cast hF P 𝔫 hdeg_pow
      (Nat.mul_pos (Nat.succ_pos (W - 1)) hd_sh) (powPosLFull_ℂ P 𝔫 d_sh (W - 1) z) cl) τ
    have hR := congrFun (anFullEquiv_cast hF P 𝔫 hdeg_add (add_pos hkN_pos hwN_pos)
      (mulLFull_ℂ P 𝔫 kN wN zF z_H) cl) τ
    have hmH_cl := congrFun (hmH_an cl) τ
    rw [hL, hR, anFullEquiv_powPos hF P 𝔫 hd_sh (W - 1), Nat.sub_add_cancel hW1,
      anFullEquiv_mul hF P 𝔫 hkN_pos hwN_pos, hzf cl, hzF_an cl]
    change (component P cl (mulFn f H_sh) τ) ^ W =
      component P cl (powFn f W) τ * (anFullEquiv hF P 𝔫 hwN_pos ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H) cl).1 τ
    rw [hmH_cl]
    change (component P cl f τ * component P cl H_sh τ) ^ W =
      component P cl f τ ^ W * component P cl H_sh τ ^ W
    rw [mul_pow]
  have hpow_σ := congrArg (autTensorAction σ) hpow_C
  rw [autTensorAction_cast, autTensorAction_cast, autTensorAction_powPos, autTensorAction_mul] at hpow_σ
  have hzH_fix : autTensorAction σ z_H = z_H := by
    dsimp only [z_H]; rw [autTensorAction_tmul, map_one]
  rw [hzH_fix] at hpow_σ
  have hσz_mod : autTensorAction σ z ∈ modSubspace hF P 𝔫 hd_sh :=
    autTensorAction_mem_of_spanned (hM3.modSubspace_spanned hF P 𝔫 hd_sh) σ
      ⟨mulFn f H_sh, hwt_sum ▸ mulFn_mem_ModularForms (hU_le hf) hH_mem, hzf⟩
  have hσzF_V : autTensorAction σ zF ∈ V_W :=
    autTensorAction_mem_of_spanned hVW_span σ hzF_mem
  have hpow_pt (cl : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
      (anFullEquiv hF P 𝔫 hd_sh (autTensorAction σ z) cl).1 τ ^ W =
        (anFullEquiv hF P 𝔫 hkN_pos (autTensorAction σ zF) cl).1 τ *
          component P cl H_sh τ ^ W := by
    have hEq := congrFun (congrArg (fun u ↦ (anFullEquiv hF P 𝔫
      (mul_pos (by omega : 0 < W) hd_sh) u cl).1) hpow_σ) τ
    have hL := congrFun (anFullEquiv_cast hF P 𝔫 hdeg_pow
      (Nat.mul_pos (Nat.succ_pos (W - 1)) hd_sh)
      (powPosLFull_ℂ P 𝔫 d_sh (W - 1) (autTensorAction σ z)) cl) τ
    have hR := congrFun (anFullEquiv_cast hF P 𝔫 hdeg_add (add_pos hkN_pos hwN_pos)
      (mulLFull_ℂ P 𝔫 kN wN (autTensorAction σ zF) z_H) cl) τ
    have hmH_cl := congrFun (hmH_an cl) τ
    rw [hL, hR, anFullEquiv_powPos hF P 𝔫 hd_sh (W - 1), Nat.sub_add_cancel hW1,
      anFullEquiv_mul hF P 𝔫 hkN_pos hwN_pos] at hEq
    change (anFullEquiv hF P 𝔫 hd_sh (autTensorAction σ z) cl).1 τ ^ W =
      (anFullEquiv hF P 𝔫 hkN_pos (autTensorAction σ zF) cl).1 τ *
        (anFullEquiv hF P 𝔫 hwN_pos ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m_H) cl).1 τ at hEq
    rw [hmH_cl] at hEq
    exact hEq
  obtain ⟨f', hf', hf'_eq⟩ := hDiv (autTensorAction σ z) (autTensorAction σ zF)
    hσz_mod hσzF_V hpow_pt
  exact ⟨f', hf', fun cl ↦ (hf'_eq cl).symm⟩

end ShiftedSubspaceAndMH

end Lib.HilbertModularForms.Silliman.Rationality.Descent
