module

public import Lib.HilbertModularForms.Silliman.Theta.DiamondModOne
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.DiamondThetaDecomp
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaFourierCoeff
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaUnitProduct
import Lib.HilbertModularForms.Silliman.Theta.DiamondThetaDecomp
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# `qExp` of `diamondAct1 a (thetaForm D P)`

Proves `qExp_diamondAct1_thetaForm`: for every `a : NarrowRayClassGroup 1` and prime `p`,
`diamondAct1 a (thetaForm D P)` has an integral `q`-expansion `qa : QExpansion F ℤ` with
`(p : ℤ) ∣ qa.coeff 𝔪` and `qa.const cl = 1`, using `σ_mem_scaledL` for `D.σ`-stability.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (UPlusQuot toFUnit cosetRep
  toFUnit_totallyPositive diamond_det_ideal rep1 diamondAct1)

section DiamondQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem qExp_diamondAct1_thetaForm {m p : ℕ} [Fact p.Prime] (D : ThetaLatticeData m p F)
    (P : PolarizationData F) (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰)) :
    ∃ qa : QExpansion F ℤ,
      QExpansion.map (Int.castRingHom ℂ) qa =
        qExp P (thetaWeight D) (diamondAct1 a (thetaForm D P)) ∧
      (∀ 𝔪, (p : ℤ) ∣ qa.coeff 𝔪) ∧ (∀ cl, qa.const cl = 1) := by
  let x := primeToIdele (1 : (Ideal (𝓞 F))⁰) (rep1 a)
  have hcomp_sc (cl : NarrowClassGroup F) :
      fourierCoeff (periodIdeal P cl) (component P cl (diamondAct1 a (thetaForm D P))) 0 *
          normFactor P (thetaWeight D) cl = 1 ∧
        ∀ b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F), b ≠ 0 →
          ∃ n : ℤ,
            fourierCoeff (periodIdeal P cl) (component P cl (diamondAct1 a (thetaForm D P))) b *
              normFactor P (thetaWeight D) cl = ((p : ℂ) * n) := by
    obtain ⟨cl', ⟨γ, hγ, k, hk, hg⟩, _⟩ :=
      exists_eq_mul_componentRep_mul P 1 (componentRep P cl * scalarGL x)
    have hL'_Test := scaledL_indicator_mem_TestFn D x (P.t cl')
    have hdet_id := diamond_det_ideal P hk hg
    have hcomp_eq := diamondAct1_thetaForm_component D P a cl cl' hγ hk hg
    have hq_fc := fourierCoeff_submodule_prod D P cl (scaledL D x (P.t cl')) hL'_Test
      (fun _ hz ↦ σ_mem_scaledL D x (P.t cl') hz)
      (fun i ↦ toFUnit (cosetRep i) * γ.det⁻¹)
      (fun i ↦ (toFUnit_totallyPositive (cosetRep i)).mul
        (by have h := mem_GL2Plus_iff.mp (inv_mem hγ); simpa only [map_inv] using h))
      fun y hy i ↦ by
        have hy_ad : Q_mat D.G (diagVec y) ∈
            finiteAdelicIdeal ((toFractionalIdeal x) ^ 2 * (P.t cl')) := by
          have hyL := (mem_scaledL_iff D x (P.t cl') (diagVec y)).mp hy
          have hq1 := Q_mem_finiteAdelicIdeal_of_mem_L_adelic D (P.t cl') hyL
          rw [Q_mat_smul] at hq1
          have hq2 := mul_mem_finiteAdelicIdeal (coe_mem_finiteAdelicIdeal (x ^ 2)) hq1
          have hx2 : (((x ^ 2 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) *
              (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ^ 2) = 1 := by
            rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
          rw [← mul_assoc, hx2, one_mul, map_pow] at hq2
          exact hq2
        have hy_F : Q_mat D.G y ∈ ((toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) ^ 2 *
            (P.t cl' : FractionalIdeal (𝓞 F)⁰ F)) := by
          change Q_mat D.G y ∈ ((toFractionalIdeal x ^ 2 * P.t cl' :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
          rw [← algebraMap_mem_finiteAdelicIdeal_iff]
          simpa [map_Q_mat D.G (algebraMap F 𝔸ᶠ[𝓞 F, F]) y] using hy_ad
        rw [← hdet_id] at hy_F
        have hmul := FractionalIdeal.mul_mem_mul
          ((FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mpr
            ⟨(cosetRep i).1, by simp [Algebra.smul_def, toFUnit]⟩ :
            ((toFUnit (cosetRep i) : F)) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (1 : F))
          (FractionalIdeal.mul_mem_mul
            (by rw [coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _ :
              ((γ.det⁻¹ : Fˣ) : F) ∈ (toPrincipalIdeal (𝓞 F) F γ.det⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
            hy_F)
        have h1_id : FractionalIdeal.spanSingleton (𝓞 F)⁰ (1 : F) = 1 := by
          rw [← Units.val_one, ← coe_toPrincipalIdeal, map_one, Units.val_one]
        have hid1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (1 : F) *
            ((toPrincipalIdeal (𝓞 F) F γ.det⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
              ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) *
                (toPrincipalIdeal (𝓞 F) F γ.det : FractionalIdeal (𝓞 F)⁰ F))) =
            (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [h1_id, one_mul, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
            mul_comm (P.t cl : FractionalIdeal (𝓞 F)⁰ F), ← mul_assoc,
            ← map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), ← Units.val_mul, inv_mul_cancel,
            Units.val_one, h1_id, one_mul]
        rw [hid1] at hmul; simpa [mul_assoc] using hmul
    simp_rw [hcomp_eq, fourierCoeff_smul]
    have hnorm : ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) * normFactor P (thetaWeight D) cl = 1 := by
      have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
        exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
          (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
      simp only [normFactor, ← Complex.ofReal_mul]
      rw [← Real.rpow_add hpos, show (thetaWeight D : ℝ) / 2 + -(thetaWeight D : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, Complex.ofReal_one]
    refine ⟨?_, fun b hb hb0 ↦ ?_⟩
    · rw [hq_fc.1, mul_one, hnorm]
    · obtain ⟨n, hn⟩ := hq_fc.2 b hb hb0
      refine ⟨n, ?_⟩
      rw [hn, mul_assoc, mul_comm _ (normFactor P (thetaWeight D) cl), ← mul_assoc, hnorm, one_mul]
  choose n_fn hn_fn using fun 𝔪 : (Ideal (𝓞 F))⁰ ↦ by
    set cl := posGeneratorClass 𝔪
    set b := posGenerator P 𝔪
    have hb_spec := posGenerator_spec P 𝔪
    have hb_mem : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      refine FractionalIdeal.spanSingleton_le_iff_mem.mp ?_
      rw [hb_spec.2]
      simpa using mul_le_mul_of_nonneg_right
        (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦ FractionalIdeal.coeIdeal_le_one hx)
        zero_le
    have hb0 : b ≠ 0 := fun h ↦ by
      have ht := NumberField.isTotallyPositive_iff.mp hb_spec.1 (Classical.arbitrary _)
        (IsTotallyReal.isReal _)
      dsimp only [b] at h; rw [h, map_zero] at ht; exact lt_irrefl 0 ht
    exact (hcomp_sc cl).2 b hb_mem hb0
  refine ⟨(fun 𝔪 ↦ (p : ℤ) * n_fn 𝔪, fun _ ↦ 1),
    Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_),
    fun 𝔪 ↦ ⟨n_fn 𝔪, rfl⟩, fun _ ↦ rfl⟩
  · change (((p : ℤ) * n_fn 𝔪 : ℤ) : ℂ) =
      fourierCoeff (periodIdeal P (posGeneratorClass 𝔪))
        (component P (posGeneratorClass 𝔪) (diamondAct1 a (thetaForm D P))) (posGenerator P 𝔪) *
        normFactor P (thetaWeight D) (posGeneratorClass 𝔪)
    rw [hn_fn 𝔪]; push_cast; ring
  · change (Int.castRingHom ℂ) 1 =
      fourierCoeff (periodIdeal P cl) (component P cl (diamondAct1 a (thetaForm D P))) 0 *
        normFactor P (thetaWeight D) cl
    rw [(hcomp_sc cl).1, map_one]

end DiamondQExp

end Lib.HilbertModularForms.Silliman.ThetaGeneric
