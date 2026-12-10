module

public import Lib.HilbertModularForms.Analytic.GroupRing
public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.DiamondThetaQExp
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.IwasawaAndCusps
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.OddLatticeInst
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.SylowCongruence
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Basic

/-!
# Level-`1` Hasse-Invariant Lift `RouteCppHasseLiftProp` for All Primes `p`

Proves `routeCppHasseLift_unconditional : RouteCppHasseLiftProp` for every prime
`p` (odd and `p = 2`, including `p ∣ d_F`), every totally real number field `F` (`[F : ℚ] ≥ 1`,
arbitrary narrow class number `h⁺(F)`), every polarization `P : PolarizationData F`, and every
exponent `m : ℕ`, using the even unimodular lattice `Λ_p = E_8 ⊗_ℤ Δ_p` (`oddPrimeThetaLatticeData`)
with fixed-point-free order-`p` isometry `σ = I_8 ⊗ ζ_p` and the `p`-Sylow norm construction.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.Theta Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

section Main

private lemma padicInt_hom_eq_of_rat (p : ℕ) [Fact p.Prime] (y : ℤ_[p]) (q : ℚ)
    (h : algebraMap ℤ_[p] ℚ_[p] y = algebraMap ℚ ℚ_[p] q) (φ : ℤ_[p] →+* ℂ) :
    φ y = algebraMap ℚ ℂ q := by
  have hq : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  have h2 : algebraMap ℤ_[p] ℚ_[p] ((q.den : ℤ_[p]) * y) =
      algebraMap ℤ_[p] ℚ_[p] (q.num : ℤ_[p]) := by
    rw [map_mul, map_natCast, h, ← map_natCast (algebraMap ℚ ℚ_[p]), ← map_mul, hq,
      map_intCast, map_intCast]
  have hy_int : (q.den : ℤ_[p]) * y = (q.num : ℤ_[p]) :=
    IsFractionRing.injective ℤ_[p] ℚ_[p] h2
  have hC : (q.den : ℂ) * φ y = (q.num : ℂ) := by
    simpa only [map_mul, map_natCast, map_intCast] using congrArg φ hy_int
  have hCq : (q.den : ℂ) * algebraMap ℚ ℂ q = (q.num : ℂ) := by
    simpa only [map_mul, map_natCast, map_intCast] using congrArg (algebraMap ℚ ℂ) hq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz) (hC.trans hCq.symm)

private lemma mkAdelicCusp_one_mem_CuspPUnram (p : ℕ) {F : Type} [Field F] [NumberField F]
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    mkAdelicCusp (1 : (Ideal (𝓞 F))⁰) g ∈ CuspPUnram p 1 := fun v ↦ by
  have hexp : (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).exponent v = 0 := by
    by_contra hne
    have hdvd := (Modulus.mem_support_iff _ v).mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne)
    exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa using hdvd)))
  simp [hexp]

/-- **Unconditional Route C++ Hasse-invariant lift for every prime `p` and every totally real `F`:**
constructs level-`1`, trivial-character integral `q`-expansions `V ≡ 1 (mod p^m)` with constant
terms `cV ≡ 1 (mod p^m)` matching `normConstTerm` at all `ℂ`-specializations. -/
theorem routeCppHasseLift_unconditional : RouteCppHasseLiftProp := by
  intro p _ F _ _ _ P m
  let D := oddPrimeThetaLatticeData p F
  obtain ⟨r, hr⟩ := thetaWeight_eq_mul_two_pow D
  let k₀ : ℕ := oddPrimeRank p * 2 ^ r
  have hk₀_val : thetaWeight D = (k₀ : ℤ) := by
    rw [hr]; exact_mod_cast rfl
  have hk₀_pos : 0 < k₀ := mul_pos (oddPrimeRank_pos p) (pow_pos (by norm_num) r)
  have hk₀_even : Even k₀ := (even_oddPrimeRank p).mul_right (2 ^ r)
  let Θ := thetaForm D P
  have hΘ_mem : Θ ∈ ModularForms k₀ (K1 1) := by
    rw [← hk₀_val]; exact thetaForm_mem_ModularForms D P
  have hΘ_q : ∀ a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰),
      ∃ qa : QExpansion F ℤ,
        QExpansion.map (Int.castRingHom ℂ) qa = qExp P k₀ (diamondAct1 a Θ) ∧
        (∀ 𝔪, (p : ℤ) ∣ qa.coeff 𝔪) ∧ (∀ cl, qa.const cl = 1) := fun a ↦ by
    rw [← hk₀_val]; exact qExp_diamondAct1_thetaForm D P a
  have hΘ_g : ∀ g, constTermMap P p k₀ 1 Θ g = 1 := fun g ↦ by
    rw [← hk₀_val]; exact constTermMap_thetaForm D P g
  obtain ⟨N₀, hN₀⟩ := hasseLift_sylow_norm_p P p hk₀_pos hk₀_even hΘ_mem hΘ_q hΘ_g m
  refine ⟨k₀, N₀ + 1, hk₀_pos, Nat.succ_le_succ (Nat.zero_le N₀), fun k' hk'_pos hk'_dvd ↦ ?_⟩
  have hk'_dvd' : (p ^ N₀ * k₀) ∣ k' := by
    have h1 : p ^ N₀ * k₀ ∣ k₀ * (p - 1) * p ^ (N₀ + 1) := by
      refine ⟨(p - 1) * p, ?_⟩
      rw [pow_succ]; ring
    exact dvd_trans h1 hk'_dvd
  obtain ⟨V, hV_mem, hV_dia, ⟨qV, hqV_mem, hqV_c, hqV_0, ⟨qQ, hqQ_C, hqQ_p⟩⟩, hV_g⟩ :=
    hN₀ k' hk'_pos hk'_dvd'
  have hk'_even : Even (k' : ℤ) := by
    have hk₀_dvd : k₀ ∣ k' := dvd_trans (dvd_mul_left k₀ (p ^ N₀)) hk'_dvd'
    obtain ⟨t, ht⟩ := hk₀_dvd
    obtain ⟨a, ha⟩ := hk₀_even
    exact ⟨(a * t : ℕ), by exact_mod_cast (show k' = a * t + a * t by rw [ht, ha]; ring)⟩
  have hqV_map (φ : ℤ_[p] →+* ℂ) : QExpansion.map φ qV = qExp P k' V := by
    rw [← hqQ_C]
    ext 𝔪
    · change φ (qV.coeff 𝔪) = algebraMap ℚ ℂ (qQ.coeff 𝔪)
      have hp_eq := congrArg (fun q : QExpansion F ℚ_[p] ↦ q.coeff 𝔪) hqQ_p
      simp only [QExpansion.map_coeff] at hp_eq
      exact padicInt_hom_eq_of_rat p _ _ hp_eq.symm φ
    · change φ (qV.const 𝔪) = algebraMap ℚ ℂ (qQ.const 𝔪)
      have hp_eq := congrArg (fun q : QExpansion F ℚ_[p] ↦ q.const 𝔪) hqQ_p
      simp only [QExpansion.map_const] at hp_eq
      exact padicInt_hom_eq_of_rat p _ _ hp_eq.symm φ
  have hV_char : V ∈ ModularFormsChar k' 1 1 := by
    refine ⟨hV_mem, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro 𝔞
    exact LinearMap.mem_ker.mpr (by simp [hV_dia 𝔞])
  refine ⟨qV, fun _ ↦ (1 : ℤ_[p]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hqV_mem, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro φ
    change QExpansion.map φ qV ∈
      qExpImage P k' (ModularFormsChar k' 1 ((Units.map φ.toMonoidHom).comp 1))
    have hψ : (Units.map φ.toMonoidHom).comp
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℤ_[p]ˣ) = 1 := by
      ext a; simp
    have hle : ModularFormsChar (k' : ℤ) (1 : (Ideal (𝓞 F))⁰)
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ≤ holomorphicSubmodule :=
      inf_le_left.trans (ModularForms_le_holomorphic k' (K1 1))
    rw [hψ, mem_qExpImage_iff P k' hle]
    exact ⟨V, hV_char, (hqV_map φ).symm⟩
  · intro 𝔪
    exact dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) (hqV_c 𝔪)
  · intro c
    rw [hqV_0 c, sub_self]; exact dvd_zero _
  · refine ⟨fun g hg ↦ False.elim (hg (mkAdelicCusp_one_mem_CuspPUnram p g)),
      fun _ _ _ ↦ rfl, fun g b _ ↦ ?_⟩
    simp [borelSign, hk'_even]
  · intro g; rw [sub_self]; exact Ideal.zero_mem _
  · intro φ f hf hfq 𝒜
    have hf_mem : f ∈ ModularForms (k' : ℤ) (K1 1) := hf.1
    have hfeq : qExp P k' f = qExp P k' V := hfq.trans (hqV_map φ)
    have hfv : f = V := qExp_injOn P k' 1 hf_mem hV_mem hfeq
    rw [hfv, map_one]
    have hg1 := hV_g (cuspRepToGL P 𝒜)
    simp only [constTermMap, mkAdelicCusp_one_mem_CuspPUnram, ↓reduceIte,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hV_mem,
      ← normConstTerm_eq_diffNorm_mul_adelicNormConstTerm] at hg1
    exact hg1

end Main

end Lib.HilbertModularForms.Silliman.ThetaGeneric
