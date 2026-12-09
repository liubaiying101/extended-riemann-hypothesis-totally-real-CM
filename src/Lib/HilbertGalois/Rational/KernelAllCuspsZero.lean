module

public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
public import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelGammaCoords
import Lib.HilbertGalois.Rational.KernelLiftProps
import Lib.HilbertGalois.Rational.KernelOmegaAtInfty
import Lib.HilbertGalois.Rational.KernelOmegaMAutomorphy
import Lib.HilbertGalois.Rational.KernelOmegaMHolomorphic
import Lib.HilbertGalois.Rational.KernelOmegaSeries
import Lib.HilbertGalois.Rational.KernelOmegaTauProps
import Lib.HilbertGalois.Rational.KernelPolyProps
import Lib.HilbertGalois.Rational.RatClassicalAutomorphy
import Lib.HilbertGalois.Rational.RatClassicalBounds
import Lib.HilbertGalois.Rational.RealQuadKoecherCusp
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ModularForms.Hilbert.CuspUnits

/-!
# Cuspidal vanishing of `kernelLiftFun ∣_k γ` at every cusp `γ ∈ GL₂⁺(K_d)`

* `exists_cusp_stabilizer`: for any `γ ∈ GL₂⁺(K_d)`, produces a lattice `I_γ` and finite-index
  unit subgroup `U_γ = cuspUnitsOne (L) (L)` stabilizing `slash k γ (kernelLiftFun ...)` and
  `slash k γ (kernelOmegaM ... m)`.
* `fourierCoeff_zero_slash_kernelOmegaM`: vanishing of the constant term of `ω_m ∣_k γ` at height
  `Y → ∞` via monotonicity + `2 D Y²` lower bound on `‖Q_{γᵀ M γ^σ}(x + i(Y,Y))‖²`.
* `fourierCoeff_zero_slash_kernelLiftFun`: Fubini on `unitCube I_γ × gamma0FundDom N` + termwise
  `m`-sum gives `fourierCoeff I_γ (slash k γ (kernelLiftFun ...)) 0 = 0`.
* `tendsto_slash_kernelLiftFun_atImInfty`: combines `RealQuadKoecherCusp` to prove
  `Tendsto (slash k γ (kernelLiftFun ...)) atImInfty (𝓝 0)` for all `γ ∈ GL₂⁺(K_d)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix MatrixGroups nonZeroDivisors NumberField Topology Pointwise

namespace Lib.HilbertGalois.Rational

private lemma fracOne_mul {F : Type*} [Field F] {z x : F} (hz : z ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hx : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) : z * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by simpa only [one_mul] using FractionalIdeal.mul_mem_mul hz hx

private lemma ratDirichletChar_norm_eq_one_of_sub_mem {d : ℕ} [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {δ : 𝓞 (realQuadField d)} (hδ : δ - 1 ∈ (liftLevel d (dLevel d 𝔫)).1) :
    ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) = 1 := by
  let N := Ideal.absNorm 𝔫.1; obtain ⟨𝔮, h𝔮⟩ := dvd_dLevel d 𝔫; obtain ⟨m, hm⟩ : N ∣ Ideal.absNorm (dLevel d 𝔫).1 := by rw [h𝔮, map_mul]; exact dvd_mul_right _ _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (by rwa [liftLevel_eq_span_absNorm] at hδ)
  have hδ_eq : δ = 1 + (N : 𝓞 (realQuadField d)) * ((m : 𝓞 (realQuadField d)) * r) := eq_add_of_sub_eq' (by rw [hr]; push_cast [hm]; ring)
  let B := Module.Free.chooseBasis ℤ (𝓞 (realQuadField d))
  have hmat : (Int.castRingHom (ZMod N)).mapMatrix (Algebra.leftMulMatrix B δ) = (Int.castRingHom (ZMod N)).mapMatrix (Algebra.leftMulMatrix B 1) := by
    ext i j; simp [hδ_eq, map_add, map_mul, map_natCast, Matrix.mul_apply, Matrix.natCast_apply, Matrix.one_apply, ZMod.natCast_self]
  have hnorm_mod : (realQuadNorm d δ : ZMod N) = (realQuadNorm d 1 : ZMod N) := by
    simp only [realQuadNorm, Algebra.norm_eq_matrix_det B]; change (Int.castRingHom (ZMod N)) (Algebra.leftMulMatrix B δ).det = (Int.castRingHom (ZMod N)) (Algebra.leftMulMatrix B 1).det; rw [RingHom.map_det, RingHom.map_det, hmat]
  simp only [hnorm_mod, show realQuadNorm d (1 : 𝓞 (realQuadField d)) = 1 by simp [realQuadNorm], Int.cast_one, map_one]

private lemma exists_denom_mul_mem_one {d : ℕ} (γ : GL (Fin 2) (realQuadField d)) :
    ∃ D : 𝓞 (realQuadField d), D ≠ 0 ∧ (∀ i j : Fin 2, (D : realQuadField d) * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j ∈ (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))) ∧
      (∀ i j : Fin 2, (D : realQuadField d) * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ i j ∈ (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))) := by
  have hden : ∀ M : Matrix (Fin 2) (Fin 2) (realQuadField d), ∃ D : 𝓞 (realQuadField d), D ≠ 0 ∧
      ∀ i j : Fin 2, (D : realQuadField d) * M i j ∈ (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := fun M ↦ by
    choose s hs0 hsm using fun p : Fin 2 × Fin 2 ↦ show ∃ s : 𝓞 (realQuadField d), s ≠ 0 ∧ (s : realQuadField d) * M p.1 p.2 ∈ (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) from by
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (𝓞 (realQuadField d))⁰ (M p.1 p.2); refine ⟨s.1, nonZeroDivisors.ne_zero s.2, (FractionalIdeal.mem_one_iff (𝓞 (realQuadField d))⁰).mpr ⟨r, ?_⟩⟩
      dsimp only at hrs; have := IsLocalization.mk'_spec' (realQuadField d) r s; rwa [hrs, eq_comm] at this
    refine ⟨∏ p, s p, Finset.prod_ne_zero_iff.mpr fun p _ ↦ hs0 p, fun i j ↦ ?_⟩
    rw [show ((∏ p, s p : 𝓞 (realQuadField d)) : realQuadField d) = ((∏ p ∈ Finset.univ.erase (i, j), s p : 𝓞 (realQuadField d)) : realQuadField d) * (s (i, j) : realQuadField d) by
      push_cast; rw [← Finset.mul_prod_erase Finset.univ (fun p ↦ (s p : realQuadField d)) (Finset.mem_univ (i, j)), mul_comm], mul_assoc]
    exact fracOne_mul ((FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩) (hsm (i, j))
  obtain ⟨D₁, hD₁0, hD₁⟩ := hden γ; obtain ⟨D₂, hD₂0, hD₂⟩ := hden (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹
  exact ⟨D₁ * D₂, mul_ne_zero hD₁0 hD₂0, fun i j ↦ by push_cast; rw [mul_assoc, mul_left_comm]; exact fracOne_mul ((FractionalIdeal.mem_one_iff _).mpr ⟨D₂, rfl⟩) (hD₁ i j),
    fun i j ↦ by push_cast; rw [mul_assoc]; exact fracOne_mul ((FractionalIdeal.mem_one_iff _).mpr ⟨D₁, rfl⟩) (hD₂ i j)⟩

/-- For any `γ ∈ GL₂⁺(K_d)`, there exists a lattice `I` and finite-index unit subgroup `U`
such that `γ · upperRightHom β · γ⁻¹ ∈ Γ_1(𝔫')` (`β ∈ I`) and
`γ · diag(u, u⁻¹) · γ⁻¹ ∈ Γ_1(𝔫')` (`u ∈ U`). -/
theorem exists_cusp_stabilizer {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ GL2Plus (realQuadField d)) :
    ∃ (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) (U : Subgroup (𝓞 (realQuadField d))ˣ), U.index ≠ 0 ∧
      (∀ β ∈ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)), γ * Matrix.GeneralLinearGroup.upperRightHom β * γ⁻¹ ∈ Gamma P' 𝔫' 1) ∧
      (∀ u ∈ U, let uF := Units.map (algebraMap (𝓞 (realQuadField d)) (realQuadField d)).toMonoidHom u; γ * diagGLF uF uF⁻¹ * γ⁻¹ ∈ Gamma P' 𝔫' 1) := by
  let _ := hγ; have hd : d.Prime := Fact.out; obtain ⟨D, hD0, hDγ, hDγ'⟩ := exists_denom_mul_mem_one γ
  obtain ⟨n₀, hn₀_mem, hn₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫'.2 : 𝔫'.1 ≠ ⊥)
  have hs_ne : realQuadSqrtMem d ≠ 0 := fun h0 ↦ hd.ne_zero (Nat.cast_injective (R := New.Ω) (by
    have hsq := realQuadSqrt_sq d; have h0' : realQuadSqrt d = 0 := by simpa [realQuadSqrtMem] using congrArg Subtype.val h0
    rw [h0', zero_pow two_ne_zero] at hsq; simpa using hsq.symm))
  have hs0 : realQuadSqrtInt d ≠ 0 := fun h0 ↦ hs_ne (by simpa [h0] using (show (realQuadSqrtInt d : realQuadField d) = realQuadSqrtMem d from rfl).symm)
  let L₀ : 𝓞 (realQuadField d) := D ^ 2 * realQuadSqrtInt d * n₀; let J : Ideal (𝓞 (realQuadField d)) := Ideal.span {L₀}
  have hJ0 : J ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD0) hs0) hn₀0)
  let I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ := FractionalIdeal.mk0 _ ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩
  let U : Subgroup (𝓞 (realQuadField d))ˣ := TauCeti.HilbertCusp.cuspUnitsOne J J; have hU_fin : U.FiniteIndex := TauCeti.HilbertCusp.finiteIndex_cuspUnitsOne hJ0 hJ0
  have hper_eq : (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) = FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (realQuadSqrtMem d)⁻¹ := by
    rw [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, ht1, Units.val_one, inv_one, one_mul, realQuad_dual_one_eq hd hd8]
  have hinv_per_eq : ((periodIdeal P' 1)⁻¹ : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) = FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (realQuadSqrtMem d) := by
    rw [hper_eq, FractionalIdeal.spanSingleton_inv, inv_inv]
  have hentry : ∀ {x : realQuadField d}, x ∈ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ∀ i j k l : Fin 2,
      let p := x * ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ k l)
      p ∈ (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) ∧ p ∈ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) ∧
      p ∈ ((periodIdeal P' 1)⁻¹ : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) * (𝔫'.1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) ∧ p ∈ (𝔫'.1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
    intro x hx i j k l; dsimp only; rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hx; obtain ⟨y, hy, rfl⟩ := hx; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have hprod : ((L₀ * r : 𝓞 (realQuadField d)) : realQuadField d) * ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ k l) =
        (realQuadSqrtInt d : realQuadField d) * ((n₀ : realQuadField d) * ((r : realQuadField d) * (((D : realQuadField d) *
          (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j) * ((D : realQuadField d) * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ k l)))) := by dsimp only [L₀]; push_cast; ring
    have hrest := fracOne_mul ((FractionalIdeal.mem_one_iff _).mpr ⟨r, rfl⟩) (fracOne_mul (hDγ i j) (hDγ' k l))
    have h_n : (n₀ : realQuadField d) * ((r : realQuadField d) * (((D : realQuadField d) * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j) *
        ((D : realQuadField d) * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ k l))) ∈ (𝔫'.1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
      simpa only [mul_one] using FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).mpr ⟨n₀, hn₀_mem, rfl⟩) hrest
    have h_1 : ((L₀ * r : 𝓞 (realQuadField d)) : realQuadField d) * ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ k l) ∈
        (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by rw [hprod]; exact fracOne_mul ((FractionalIdeal.mem_one_iff _).mpr ⟨realQuadSqrtInt d, rfl⟩) (fracOne_mul ((FractionalIdeal.mem_one_iff _).mpr ⟨n₀, rfl⟩) hrest)
    refine ⟨h_1, ?_, by rw [hprod, hinv_per_eq]; exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) h_n,
      by rw [hprod]; simpa only [one_mul] using FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_one_iff _).mpr ⟨realQuadSqrtInt d, rfl⟩) h_n⟩
    rw [hper_eq, FractionalIdeal.mem_spanSingleton]; obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp h_1; refine ⟨z * realQuadSqrtInt d, ?_⟩
    rw [← hz, Algebra.smul_def]; change (z : realQuadField d) * realQuadSqrtMem d * (realQuadSqrtMem d)⁻¹ = (z : realQuadField d); rw [mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
  have hmul_id : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ = 1 := by simp
  refine ⟨I, U, hU_fin.index_ne_zero, fun β hβ ↦ ?_, fun u hu ↦ ?_⟩
  · let δ := γ * Matrix.GeneralLinearGroup.upperRightHom β * γ⁻¹
    have hdet : δ.det = 1 := by simp only [δ, map_mul, map_inv, show (Matrix.GeneralLinearGroup.upperRightHom β).det = 1 from Units.ext (by simp [Matrix.GeneralLinearGroup.upperRightHom]), mul_one, mul_inv_cancel]
    have hij : ∀ i j : Fin 2, (δ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j = (if i = j then 1 else 0) + β * ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i 0 * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ 1 j) := fun i j ↦ by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (realQuadField d) ↦ M i j) hmul_id; simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at h0
      simp only [δ, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.upperRightHom]; simp; linear_combination h0
    rw [mem_Gamma_iff]; refine ⟨mem_GL2Plus_iff.mpr (by rw [congrArg Units.val hdet]; exact NumberField.isTotallyPositive_one),
      by rw [hij 0 0]; simp only [↓reduceIte]; exact Submodule.add_mem _ (FractionalIdeal.one_mem_one _) (hentry hβ 0 0 1 0).1, by rw [hij 0 1]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact (hentry hβ 0 0 1 1).2.1,
      by rw [hij 1 0]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact (hentry hβ 1 0 1 0).2.2.1, by rw [hij 1 1]; simp only [↓reduceIte]; exact Submodule.add_mem _ (FractionalIdeal.one_mem_one _) (hentry hβ 1 0 1 1).1,
      by rw [hij 1 1]; simp only [↓reduceIte, add_sub_cancel_left]; exact (hentry hβ 1 0 1 1).2.2.2, ⟨1, by rw [hdet]; simp⟩⟩
  · intro uF; let δ := γ * diagGLF uF uF⁻¹ * γ⁻¹
    have hdet : δ.det = 1 := by simp only [δ, map_mul, map_inv, show (diagGLF uF uF⁻¹).det = 1 from Units.ext (by simp [diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two]), mul_one, mul_inv_cancel]
    have hu_mem : ∀ v ∈ U, ((v : 𝓞 (realQuadField d)) : realQuadField d) - 1 ∈ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := fun v hv ↦ by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      exact ⟨(v : 𝓞 (realQuadField d)) - 1, (TauCeti.HilbertCusp.mem_cuspUnitsOne.mp hv).1, by simp⟩
    have hu1 : ((uF : realQuadField d) - 1) ∈ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by simpa [uF] using hu_mem u hu
    have hu1' : (((uF⁻¹ : (realQuadField d)ˣ) : realQuadField d) - 1) ∈ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by simpa [uF] using hu_mem u⁻¹ (U.inv_mem hu)
    have hij : ∀ i j : Fin 2, (δ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j = (if i = j then 1 else 0) + ((uF : realQuadField d) - 1) * ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i 0 * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ 0 j) +
        (((uF⁻¹ : (realQuadField d)ˣ) : realQuadField d) - 1) * ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i 1 * (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))⁻¹ 1 j) := fun i j ↦ by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (realQuadField d) ↦ M i j) hmul_id; simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at h0
      simp only [δ, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_two, diagGLF, TauCeti.diagGL_coe, Matrix.diagonal_apply, Fin.isValue]; simp; linear_combination h0
    rw [mem_Gamma_iff]; refine ⟨mem_GL2Plus_iff.mpr (by rw [congrArg Units.val hdet]; exact NumberField.isTotallyPositive_one),
      by rw [hij 0 0]; simp only [↓reduceIte]; exact Submodule.add_mem _ (Submodule.add_mem _ (FractionalIdeal.one_mem_one _) (hentry hu1 0 0 0 0).1) (hentry hu1' 0 1 1 0).1,
      by rw [hij 0 1]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact Submodule.add_mem _ (hentry hu1 0 0 0 1).2.1 (hentry hu1' 0 1 1 1).2.1,
      by rw [hij 1 0]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact Submodule.add_mem _ (hentry hu1 1 0 0 0).2.2.1 (hentry hu1' 1 1 1 0).2.2.1,
      by rw [hij 1 1]; simp only [↓reduceIte]; exact Submodule.add_mem _ (Submodule.add_mem _ (FractionalIdeal.one_mem_one _) (hentry hu1 1 0 0 1).1) (hentry hu1' 1 1 1 1).1,
      by rw [hij 1 1]; simp only [↓reduceIte, add_assoc, add_sub_cancel_left]; exact Submodule.add_mem _ (hentry hu1 1 0 0 1).2.2.2 (hentry hu1' 1 1 1 1).2.2.2, ⟨1, by rw [hdet]; simp⟩⟩

private lemma kernelPolyMatrix_normSq_eq {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)] (M : Matrix (Fin 2) (Fin 2) (realQuadField d)) (z : HilbertHalfSpace (realQuadField d)) :
    let w₁ := realQuadPosPlace d; let w₂ := realQuadNegPlace d
    let A := realEmb w₁ (M 0 0); let B₁ := realEmb w₁ (M 0 1); let B₂ := realEmb w₁ (M 1 0); let C := realEmb w₁ (M 1 1); let x₁ := (z w₁ : ℂ).re; let y₁ := (z w₁ : ℂ).im; let x₂ := (z w₂ : ℂ).re; let y₂ := (z w₂ : ℂ).im
    ‖kernelPolyMatrix d M z‖ ^ 2 = (y₁ * y₂ * A) ^ 2 + y₁ ^ 2 * (A * x₂ + B₁) ^ 2 + y₂ ^ 2 * (A * x₁ + B₂) ^ 2 + (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C) ^ 2 + 2 * y₁ * y₂ * (-realEmb w₁ M.det) := by
  have hdet := congrArg (realEmb (realQuadPosPlace d)) (Matrix.det_fin_two M); simp only [map_sub, map_mul] at hdet; rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [kernelPolyMatrix]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]; linear_combination 2 * (z (realQuadPosPlace d) : ℂ).im * (z (realQuadNegPlace d) : ℂ).im * hdet

private lemma continuous_realLinComb_and_af {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)] (k : ℕ) (γ : GL (Fin 2) (realQuadField d)) (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) :
    Continuous (realLinComb I) ∧ Continuous (fun t ↦ automorphyFactor (k : ℤ) γ (realLinComb I t)) := by
  have hrl : Continuous (realLinComb I) := continuous_pi fun w ↦ continuous_induced_rng.mpr (by change Continuous fun t ↦ (realLinComb I t w : ℂ); simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop)
  exact ⟨hrl, continuous_const.mul <| continuous_finsetProd _ fun w _ ↦ Continuous.zpow₀ (by simp only [UpperHalfPlane.denom]; exact (continuous_const.mul (UpperHalfPlane.continuous_coe.comp ((continuous_apply w).comp hrl))).add continuous_const) _ fun _ ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)⟩

private lemma unitCube_slash_bounds {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)] (k : ℕ) {γ : GL (Fin 2) (realQuadField d)} (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) :
    ∃ R δ A₀ : ℝ, 0 < δ ∧ 0 ≤ A₀ ∧ ∀ t ∈ unitCube I, (fun w ↦ (((γ • realLinComb I t) w : UpperHalfPlane) : ℂ)) ∈ kernelBox d R δ ∧ ‖automorphyFactor (k : ℤ) γ (realLinComb I t)‖ ≤ A₀ := by
  have hK : IsCompact (unitCube I) := isCompact_univ_pi fun _ ↦ isCompact_Icc; have hne : (unitCube I).Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩; obtain ⟨hrl, hAF⟩ := continuous_realLinComb_and_af k γ I
  have hsmul : Continuous fun t ↦ γ • realLinComb I t := continuous_pi fun w ↦ (continuous_const_smul (toGLReal w γ)).comp ((continuous_apply w).comp hrl)
  have hw_min : ∀ w, ∃ δw > 0, ∀ t ∈ unitCube I, δw ≤ ((γ • realLinComb I t) w).im := fun w ↦ by obtain ⟨t₀, _, ht₀⟩ := hK.exists_isMinOn hne (UpperHalfPlane.continuous_im.comp ((continuous_apply w).comp hsmul)).continuousOn; exact ⟨((γ • realLinComb I t₀) w).im, ((γ • realLinComb I t₀) w).im_pos, fun t ht ↦ ht₀ ht⟩
  have hw_bd : ∀ w, ∃ Rw : ℝ, ∀ t ∈ unitCube I, max |((γ • realLinComb I t) w : ℂ).re| ((γ • realLinComb I t) w).im ≤ Rw := fun w ↦ (hK.exists_bound_of_continuousOn (((Complex.continuous_re.comp (UpperHalfPlane.continuous_coe.comp ((continuous_apply w).comp hsmul))).abs).max (UpperHalfPlane.continuous_im.comp ((continuous_apply w).comp hsmul))).continuousOn).imp fun R hR t ht ↦ (le_abs_self _).trans (hR t ht)
  choose δw hδw_pos hδw using hw_min; choose Rw hRw using hw_bd; obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn hAF.continuousOn
  refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty Rw), Finset.univ.inf' Finset.univ_nonempty δw, max A₀ 0, (Finset.lt_inf'_iff _).mpr fun w _ ↦ hδw_pos w, le_max_right _ _, fun t ht ↦ ⟨fun w ↦ ?_, (hA₀ t ht).trans (le_max_left _ _)⟩⟩
  have hRw_le := (hRw w t ht).trans ((Finset.le_sup' Rw (Finset.mem_univ w)).trans (le_max_right (0 : ℝ) _)); exact ⟨(le_max_left _ _).trans hRw_le, (Finset.inf'_le δw (Finset.mem_univ w)).trans (hδw w t ht), (le_max_right _ _).trans hRw_le⟩

/-- Vanishing of the constant term of `ω_m ∣_k γ` at every cusp `γ ∈ GL₂⁺(K_d)`. -/
theorem fourierCoeff_zero_slash_kernelOmegaM {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ GL2Plus (realQuadField d))
    {I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ} {m : ℕ} (hm : 1 ≤ m) (hper : IsPeriodic I (slash (k : ℤ) γ (kernelOmegaM d k 𝔫 ψ m))) :
    fourierCoeff I (slash (k : ℤ) γ (kernelOmegaM d k 𝔫 ψ m)) 0 = 0 := by
  have hd : d.Prime := Fact.out; let K := realQuadField d; obtain ⟨hN, hf', -, -⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  let M' : KernelVec d → Matrix (Fin 2) (Fin 2) K := fun X ↦ (γ : Matrix (Fin 2) (Fin 2) K)ᵀ * kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X * (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K)
  have hterm_eq : ∀ (X : kernelFiber d 𝔫 ψ m) (z : HilbertHalfSpace K), automorphyFactor (k : ℤ) γ z * kernelTerm d k 𝔫 ψ X.1 (γ • z) = detNormFactor (k : ℤ) γ * kernelWeight d 𝔫 ψ X.1 * (kernelPolyMatrix d (M' X.1) z) ^ (-(k : ℤ)) ∧ kernelPolyMatrix d (M' X.1) z ≠ 0 := fun X z ↦ by
    obtain ⟨hne, huniv⟩ := realQuad_places_univ hd; have hprod : ∏ w : InfinitePlace K, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k : ℤ)) = (UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) * UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d))) ^ (-(k : ℤ)) := by rw [show (∏ w : InfinitePlace K, _) = ∏ w ∈ Finset.univ, _ from rfl, huniv, Finset.prod_pair hne, mul_zpow]
    have hmob := kernelPolyMatrix_mobius hd (kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1) hγ z; have hQ_ne := kernelPoly_ne_zero hd hd8 hN hf' (by rw [X.2]; exact mul_pos (Int.natCast_pos.mpr hd.pos) (Int.natCast_pos.mpr hm)) (γ • z)
    exact ⟨by rw [automorphyFactor, kernelTerm, kernelPoly, hprod, mul_assoc, mul_left_comm ((_ * _) ^ (-(k : ℤ))), ← mul_zpow, hmob]; dsimp only [M']; ring, by rw [← hmob]; exact mul_ne_zero (mul_ne_zero (UpperHalfPlane.denom_ne_zero _ _) (UpperHalfPlane.denom_ne_zero _ _)) hQ_ne⟩
  let Δ : ℝ := (Algebra.norm ℚ (γ.det : K) : ℝ) * ((kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (m : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos (Rat.cast_pos.mpr (NumberField.norm_pos_of_isTotallyPositive γ.det.ne_zero (mem_GL2Plus_iff.mp hγ))) (mul_pos (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf'))) (sq_pos_of_pos (Nat.cast_pos.mpr hd.pos))) (Nat.cast_pos.mpr hm))
  have hdet_eq : ∀ X : kernelFiber d 𝔫 ψ m, -realEmb (realQuadPosPlace d) (M' X.1).det = Δ := fun X ↦ by
    have hnorm_det : realEmb (realQuadPosPlace d) (γ : Matrix (Fin 2) (Fin 2) K).det * realEmb (realQuadPosPlace d) (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K).det = (Algebra.norm ℚ (γ.det : K) : ℝ) := by
      have hσ : (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K).det = quadGalAut d (γ.det : K) := by change ((quadGalAut d).toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) K)).det = _; rw [← RingHom.map_det]; rfl
      rw [hσ, ← realEmb_negPlace_eq_posPlace_conj hd, ← Matrix.GeneralLinearGroup.val_det_apply γ, ← realQuad_norm_eq_mul_embs hd]
    have hq : (kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast X.2
    simp only [M', Matrix.det_mul, Matrix.det_transpose, kernelMatrix_det hd hd8 hN, map_mul, map_neg, map_pow, map_natCast, map_intCast, hq]; linear_combination (kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (m : ℝ) * hnorm_det
  obtain ⟨R, δ, A₀, hδ, hA₀, hbox⟩ := unitCube_slash_bounds k I (γ := γ); obtain ⟨C₀, _, hmaj⟩ := exists_box_majorant_kernelTermOnC (d := d) (k := k) hd8 hk3 𝔫 ψ hδ; obtain ⟨u, hu_sum, _, _, hu_bd⟩ := hmaj hm
  let C_term : ℝ := ‖detNormFactor (k : ℤ) γ‖ * (kernelUnramRad 𝔫 ψ : ℝ) * (2 * Δ) ^ (-(k : ℝ) / 2)
  have hbound : ∀ (t : _) (_ : t ∈ unitCube I) {Y : ℝ} (_ : 1 ≤ Y) (X : kernelFiber d 𝔫 ψ m), ‖automorphyFactor (k : ℤ) γ (realLinCombAt I (fun _ ↦ Y) (fun _ ↦ by linarith) t) * kernelTerm d k 𝔫 ψ X.1 (γ • realLinCombAt I (fun _ ↦ Y) (fun _ ↦ by linarith) t)‖ ≤ A₀ * u X ∧
      ‖automorphyFactor (k : ℤ) γ (realLinCombAt I (fun _ ↦ Y) (fun _ ↦ by linarith) t) * kernelTerm d k 𝔫 ψ X.1 (γ • realLinCombAt I (fun _ ↦ Y) (fun _ ↦ by linarith) t)‖ ≤ C_term * Y ^ (-(k : ℝ)) := by
    intro t ht Y hY X; let z₀ := realLinComb I t; let zY := realLinCombAt I (fun _ ↦ Y) (fun _ ↦ by linarith) t; let w₁ := realQuadPosPlace d; let w₂ := realQuadNegPlace d; have h0 := hterm_eq X z₀; have h1 := hterm_eq X zY
    have hsq0 := kernelPolyMatrix_normSq_eq (M' X.1) z₀; have hsqY := kernelPolyMatrix_normSq_eq (M' X.1) zY; dsimp only at hsq0 hsqY; rw [hdet_eq X] at hsq0 hsqY
    have hre : ∀ w, (z₀ w : ℂ).re = (zY w : ℂ).re := fun w ↦ by simp [z₀, zY, realLinComb, realLinCombAt, UpperHalfPlane.coe_vadd]
    have hy0 : ∀ w, (z₀ w : ℂ).im = 1 := fun w ↦ by simp [z₀, realLinComb, UpperHalfPlane.coe_vadd]
    have hyY : ∀ w, (zY w : ℂ).im = Y := fun w ↦ by simp [zY, realLinCombAt]
    have hY2 : (1 : ℝ) ≤ Y ^ 2 := by nlinarith
    have hY4 : (1 : ℝ) ≤ (Y * Y) ^ 2 := by nlinarith
    have hsq_le : ‖kernelPolyMatrix d (M' X.1) z₀‖ ^ 2 ≤ ‖kernelPolyMatrix d (M' X.1) zY‖ ^ 2 := by
      rw [hsq0, hsqY, ← hre w₁, ← hre w₂, hy0, hy0, hyY, hyY]; dsimp only [w₁, w₂]
      nlinarith [mul_nonneg (sub_nonneg.mpr hY4) (sq_nonneg (realEmb (realQuadPosPlace d) (M' X.1 0 0))), mul_nonneg (sub_nonneg.mpr hY2) (sq_nonneg (realEmb (realQuadPosPlace d) (M' X.1 0 0) * (z₀ (realQuadNegPlace d) : ℂ).re + realEmb (realQuadPosPlace d) (M' X.1 0 1))),
        mul_nonneg (sub_nonneg.mpr hY2) (sq_nonneg (realEmb (realQuadPosPlace d) (M' X.1 0 0) * (z₀ (realQuadPosPlace d) : ℂ).re + realEmb (realQuadPosPlace d) (M' X.1 1 0))), hΔ_pos]
    have hpow_le : ‖(kernelPolyMatrix d (M' X.1) zY) ^ (-(k : ℤ))‖ ≤ ‖(kernelPolyMatrix d (M' X.1) z₀) ^ (-(k : ℤ))‖ := by
      rw [norm_zpow, norm_zpow, ← Real.rpow_intCast _ (-(k : ℤ)), ← Real.rpow_intCast _ (-(k : ℤ))]; exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr h0.2) (by simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq_le) (by simp)
    have hlow : 2 * Δ * Y ^ 2 ≤ ‖kernelPolyMatrix d (M' X.1) zY‖ ^ 2 := by
      rw [hsqY, hyY, hyY]; nlinarith [sq_nonneg (Y * Y * realEmb (realQuadPosPlace d) (M' X.1 0 0)), mul_nonneg (sq_nonneg Y) (sq_nonneg (realEmb (realQuadPosPlace d) (M' X.1 0 0) * (zY (realQuadNegPlace d) : ℂ).re + realEmb (realQuadPosPlace d) (M' X.1 0 1))),
        mul_nonneg (sq_nonneg Y) (sq_nonneg (realEmb (realQuadPosPlace d) (M' X.1 0 0) * (zY (realQuadPosPlace d) : ℂ).re + realEmb (realQuadPosPlace d) (M' X.1 1 0))),
        sq_nonneg (realEmb (realQuadPosPlace d) (M' X.1 0 0) * (zY (realQuadPosPlace d) : ℂ).re * (zY (realQuadNegPlace d) : ℂ).re + realEmb (realQuadPosPlace d) (M' X.1 0 1) * (zY (realQuadPosPlace d) : ℂ).re + realEmb (realQuadPosPlace d) (M' X.1 1 0) * (zY (realQuadNegPlace d) : ℂ).re + realEmb (realQuadPosPlace d) (M' X.1 1 1))]
    have hpow_Y : ‖(kernelPolyMatrix d (M' X.1) zY) ^ (-(k : ℤ))‖ ≤ (2 * Δ) ^ (-(k : ℝ) / 2) * Y ^ (-(k : ℝ)) := by
      rw [norm_zpow, ← Real.rpow_intCast _ (-(k : ℤ)), Int.cast_neg, Int.cast_natCast, show -(k : ℝ) = 2 * (-(k : ℝ) / 2) by ring, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) zero_le_two)).trans_eq (by rw [Real.mul_rpow (by positivity) (sq_nonneg Y), ← Real.rpow_natCast Y 2, ← Real.rpow_mul (by linarith)]; congr 3; ring)
    refine ⟨calc _ = ‖detNormFactor (k : ℤ) γ‖ * ‖kernelWeight d 𝔫 ψ X.1‖ * ‖(kernelPolyMatrix d (M' X.1) zY) ^ (-(k : ℤ))‖ := by rw [h1.1, norm_mul, norm_mul]
        _ ≤ ‖detNormFactor (k : ℤ) γ‖ * ‖kernelWeight d 𝔫 ψ X.1‖ * ‖(kernelPolyMatrix d (M' X.1) z₀) ^ (-(k : ℤ))‖ := by gcongr
        _ = ‖automorphyFactor (k : ℤ) γ z₀ * kernelTerm d k 𝔫 ψ X.1 (γ • z₀)‖ := by rw [h0.1, norm_mul, norm_mul]
        _ ≤ A₀ * u X := by rw [norm_mul]; exact mul_le_mul (hbox t ht).2 (hu_bd X _ (hbox t ht).1) (norm_nonneg _) hA₀,
      by rw [h1.1, norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (norm_kernelWeight_le 𝔫 ψ X.1) (norm_nonneg _)) hpow_Y (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [C_term]; ring)⟩
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  have hAu_sum : Summable fun X ↦ A₀ * u X := hu_sum.mul_left A₀; obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.mp hAu_sum.hasSum (ε / 2) (half_pos hε)).exists
  have htail : ∑' X : {X : kernelFiber d 𝔫 ψ m // X ∉ F}, A₀ * u X.1 < ε / 2 := by
    have h1 := hAu_sum.sum_add_tsum_compl (s := F); change ∑ x ∈ F, A₀ * u x + ∑' X : {X : kernelFiber d 𝔫 ψ m // X ∉ F}, A₀ * u X.1 = ∑' x, A₀ * u x at h1; rw [Real.dist_eq, abs_sub_comm] at hF; linarith [(abs_lt.mp hF).2, h1]
  have hY_tend : Tendsto (fun Y : ℝ ↦ ((F.card : ℝ) * C_term) * Y ^ (-(k : ℝ))) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)).const_mul ((F.card : ℝ) * C_term)
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (hY_tend.eventually_lt_const (half_pos hε)); let Y : ℝ := max 1 Y₀; have hY1 : 1 ≤ Y := le_max_left _ _; have hy : 0 < Y := by linarith
  have hphi_bd : ∀ t ∈ unitCube I, ‖slash (k : ℤ) γ (kernelOmegaM d k 𝔫 ψ m) (realLinCombAt I (fun _ ↦ Y) (fun _ ↦ hy) t)‖ ≤ ε := fun t ht ↦ by
    let zY := realLinCombAt I (fun _ ↦ Y) (fun _ ↦ hy) t; have hsum_raw : Summable fun X : kernelFiber d 𝔫 ψ m ↦ kernelTerm d k 𝔫 ψ X.1 (γ • zY) := ((summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm (γ • zY)).of_norm
    have hsum_zY : Summable fun X : kernelFiber d 𝔫 ψ m ↦ automorphyFactor (k : ℤ) γ zY * kernelTerm d k 𝔫 ψ X.1 (γ • zY) := hsum_raw.mul_left _
    have htail_bd : ‖∑' X : {X : kernelFiber d 𝔫 ψ m // X ∉ F}, automorphyFactor (k : ℤ) γ zY * kernelTerm d k 𝔫 ψ X.1.1 (γ • zY)‖ ≤ ∑' X : {X : kernelFiber d 𝔫 ψ m // X ∉ F}, A₀ * u X.1 := (norm_tsum_le_tsum_norm (hsum_zY.subtype _).norm).trans ((hsum_zY.subtype _).norm.tsum_le_tsum (fun X ↦ (hbound t ht hY1 X.1).1) (hAu_sum.subtype _))
    rw [slash, kernelOmegaM, ← hsum_raw.tsum_mul_left, ← hsum_zY.sum_add_tsum_compl (s := F)]
    calc _ ≤ ‖∑ X ∈ F, automorphyFactor (k : ℤ) γ zY * kernelTerm d k 𝔫 ψ X.1 (γ • zY)‖ + ‖∑' X : {X : kernelFiber d 𝔫 ψ m // X ∉ F}, automorphyFactor (k : ℤ) γ zY * kernelTerm d k 𝔫 ψ X.1.1 (γ • zY)‖ := norm_add_le _ _
      _ ≤ (∑ _X ∈ F, C_term * Y ^ (-(k : ℝ))) + (∑' X : {X : kernelFiber d 𝔫 ψ m // X ∉ F}, A₀ * u X.1) := add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ ↦ (hbound t ht hY1 X).2)) htail_bd
      _ ≤ (F.card : ℝ) * C_term * Y ^ (-(k : ℝ)) + ε / 2 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]; linarith
      _ ≤ ε := by linarith [hY₀ Y (le_max_right _ _)]
  rw [fourierCoeff_eq_integral_shift ((isHolomorphic_kernelOmegaM hd8 hk3 𝔫 ψ hm).slash (k : ℤ) hγ) hper (Submodule.zero_mem _) (fun _ ↦ Y) (fun _ ↦ hy)]
  simp_rw [eF, map_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, inv_one, mul_one]
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [volume_unitCube I]; exact ENNReal.one_lt_top) hphi_bd; have hv : (volume : Measure _) (unitCube I) = 1 := volume_unitCube I; rwa [Measure.real_def, hv, ENNReal.toReal_one, mul_one] at hle

private lemma integrableOn_kernelLift_prod {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) {γ : GL (Fin 2) (realQuadField d)}
    (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) {R δ A₀ : ℝ} (hδ : 0 < δ) (hA₀ : 0 ≤ A₀)
    (hbox : ∀ t ∈ unitCube I, (fun w ↦ (((γ • realLinComb I t) w : UpperHalfPlane) : ℂ)) ∈ kernelBox d R δ ∧ ‖automorphyFactor (k : ℤ) γ (realLinComb I t)‖ ≤ A₀) :
    IntegrableOn (Function.uncurry fun t (τ : UpperHalfPlane) ↦ automorphyFactor (k : ℤ) γ (realLinComb I t) *
      (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ (γ • realLinComb I t) τ) * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ))) (unitCube I ×ˢ gamma0FundDom (Ideal.absNorm 𝔫.1)) := by
  let N := Ideal.absNorm 𝔫.1; have : NeZero N := ⟨absNorm_ne_zero_of_mem 𝔫⟩; have := Subgroup.instFiniteIndexWithCenter (CongruenceSubgroup.Gamma0 N); have : Finite (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter) := inferInstance
  obtain ⟨C_Ω, hC_Ω, hΩ_bd⟩ := exists_kernelOmegaConj_slash_bound hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hδ; obtain ⟨M_g, hM_g, hg_bd⟩ := exists_bound_ratClassical hg
  have hg_cont := continuous_ratClassical (ModularFormsChar_le (k : ℤ) 𝔫 ψ (CuspFormsChar_le_ModularFormsChar _ _ _ hg))
  obtain ⟨hrl_cont, hAF_cont⟩ := continuous_realLinComb_and_af k γ I; let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))
  rw [IntegrableOn, Measure.volume_eq_prod (α := ι → ℝ) (β := UpperHalfPlane), show unitCube I ×ˢ gamma0FundDom N = ⋃ q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter, unitCube I ×ˢ (((q.out : SL(2, ℤ)))⁻¹ • ModularGroup.fdo) from Set.prod_iUnion]
  change IntegrableOn _ _ ((volume : Measure (ι → ℝ)).prod (volume : Measure UpperHalfPlane)); rw [integrableOn_finite_iUnion]; intro q; set γ' : SL(2, ℤ) := (q.out : SL(2, ℤ))⁻¹
  have hmp := (MeasurePreserving.id (volume : Measure (ι → ℝ))).prod (measurePreserving_smul γ' (volume : Measure UpperHalfPlane))
  have hme : MeasurableEmbedding (Prod.map (id : (ι → ℝ) → ι → ℝ) fun τ₀ : UpperHalfPlane ↦ γ' • τ₀) :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_const_smul γ')
  have himg : unitCube I ×ˢ (γ' • (ModularGroup.fdo : Set UpperHalfPlane)) = (Prod.map id fun τ₀ : UpperHalfPlane ↦ γ' • τ₀) '' (unitCube I ×ˢ ModularGroup.fdo) := by
    ext ⟨t, τ⟩; simp only [Set.mem_prod, Set.mem_smul_set, Set.mem_image, Prod.ext_iff]
    exact ⟨fun ⟨ht, b, hb, hb'⟩ ↦ ⟨(t, b), ⟨ht, hb⟩, rfl, hb'⟩, fun ⟨⟨_, b⟩, ⟨ht, hb⟩, h1, h2⟩ ↦ ⟨h1 ▸ ht, b, hb, h2⟩⟩
  rw [himg, hmp.integrableOn_image hme]
  have hvol : ((volume : Measure (ι → ℝ)).prod (volume : Measure UpperHalfPlane)) (unitCube I ×ˢ ModularGroup.fdo) < ⊤ := by rw [Measure.prod_prod, volume_unitCube, one_mul]; exact (measure_mono ModularGroup.fdo_subset_fd).trans_lt ModularGroup.volume_fd_lt_top
  have hsmul_cont : Continuous fun τ₀ : UpperHalfPlane ↦ γ' • τ₀ := by simp only [MulAction.compHom_smul_def]; exact continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ')
  have hm_cont : ∀ m : ℕ, Continuous fun p : (ι → ℝ) × UpperHalfPlane ↦ kernelOmegaM d k 𝔫 ψ (m + 1) (γ • realLinComb I p.1) := fun m ↦ by
    have h1 : Continuous fun t ↦ (γ • realLinComb I t : HilbertHalfSpace (realQuadField d)) := continuous_pi fun w ↦ (continuous_const_smul (toGLReal w γ)).comp ((continuous_apply w).comp hrl_cont)
    have hcoe : Continuous fun p : (ι → ℝ) × UpperHalfPlane ↦ fun w ↦ (((γ • realLinComb I p.1) w : UpperHalfPlane) : ℂ) := continuous_pi fun w ↦ UpperHalfPlane.continuous_coe.comp (((continuous_apply w).comp h1).comp continuous_fst)
    rw [show (fun p : (ι → ℝ) × UpperHalfPlane ↦ kernelOmegaM d k 𝔫 ψ (m + 1) (γ • realLinComb I p.1)) = (fun z : InfinitePlace (realQuadField d) → ℂ ↦ kernelOmegaM d k 𝔫 ψ (m + 1) fun w ↦ UpperHalfPlane.ofComplex (z w)) ∘ fun p w ↦ (((γ • realLinComb I p.1) w : UpperHalfPlane) : ℂ) from funext fun p ↦ congrArg _ (funext fun w ↦ (UpperHalfPlane.ofComplex_apply _).symm)]
    exact (isHolomorphic_kernelOmegaM hd8 hk3 𝔫 ψ (Nat.succ_pos m)).continuousOn.comp_continuous hcoe fun p w ↦ ((γ • realLinComb I p.1) w).im_pos
  have hker_meas : AEStronglyMeasurable (fun p : (ι → ℝ) × UpperHalfPlane ↦ kernelOmegaConj d k 𝔫 ψ (γ • realLinComb I p.1) (γ' • p.2)) (((volume : Measure (ι → ℝ)).prod volume).restrict (unitCube I ×ˢ ModularGroup.fdo)) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun n ↦ (Continuous.measurable (continuous_finsetSum _ fun m _ ↦ ((continuous_const.mul (continuous_star.comp (hm_cont m))).mul (Complex.continuous_exp.comp (continuous_const.mul (UpperHalfPlane.continuous_coe.comp (hsmul_cont.comp continuous_snd))))))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ((summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ (γ • realLinComb I p.1) (γ' • p.2)).2.of_norm).hasSum.tendsto_sum_nat)
  have hmeas : AEStronglyMeasurable (fun p : (ι → ℝ) × UpperHalfPlane ↦ automorphyFactor (k : ℤ) γ (realLinComb I p.1) * (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ (γ • realLinComb I p.1) (γ' • p.2)) * ratClassical g (γ' • p.2) * ((γ' • p.2).im : ℂ) ^ (k : ℤ)))
      (((volume : Measure (ι → ℝ)).prod volume).restrict (unitCube I ×ˢ ModularGroup.fdo)) :=
    (hAF_cont.comp continuous_fst).aestronglyMeasurable.mul (((continuous_star.comp_aestronglyMeasurable hker_meas).mul ((hg_cont.comp hsmul_cont).comp continuous_snd).aestronglyMeasurable).mul ((Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp (hsmul_cont.comp continuous_snd))).zpow₀ (k : ℤ) fun p ↦ Or.inl (Complex.ofReal_ne_zero.mpr (γ' • p.2).im_pos.ne')).aestronglyMeasurable)
  refine IntegrableOn.of_bound hvol hmeas (A₀ * (C_Ω * M_g * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2))) ?_
  filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod ModularGroup.isOpen_fdo.measurableSet)] with p ⟨ht, hτ₀⟩
  have hj_bd := hΩ_bd (γ • realLinComb I p.1) (fun w ↦ (hbox p.1 ht).1 w |>.2.1) γ' p.2 hτ₀; set j : ℂ := ((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (p.2 : ℂ) + ((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)
  have hj0 : j ≠ 0 := by simpa [j, UpperHalfPlane.denom, algebraMap_int_eq] using UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ') p.2
  have him : (γ' • p.2).im = p.2.im / ‖j‖ ^ 2 := by have h1 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ γ') p.2; change (γ' • p.2).im = _; rw [MulAction.compHom_smul_def, h1]; simp [j, UpperHalfPlane.denom, algebraMap_int_eq, Complex.normSq_eq_norm_sq]
  have hτ_im_ge : Real.sqrt 3 / 2 ≤ p.2.im := by have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (ModularGroup.fdo_subset_fd hτ₀); exact (abs_le_of_sq_le_sq' (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num; linarith) p.2.im_pos.le).2
  have hf_le : ‖kernelOmegaConj d k 𝔫 ψ (γ • realLinComb I p.1) (γ' • p.2)‖ ≤ ‖j‖ ^ (k : ℝ) * C_Ω * p.2.im ^ (1 - (k : ℝ)) := by
    rw [show kernelOmegaConj d k 𝔫 ψ (γ • realLinComb I p.1) (γ' • p.2) = j ^ (k : ℤ) * (j ^ (-(k : ℤ)) * kernelOmegaConj d k 𝔫 ψ (γ • realLinComb I p.1) (γ' • p.2)) by rw [← mul_assoc, ← zpow_add₀ hj0, add_neg_cancel, zpow_zero, one_mul], norm_mul, norm_zpow, ← Real.rpow_intCast ‖j‖ (k : ℤ), Int.cast_natCast, mul_assoc]; exact mul_le_mul_of_nonneg_left hj_bd (by positivity)
  have him_pow : ‖j‖ ^ (k : ℝ) * (γ' • p.2).im ^ ((k : ℝ) / 2) = p.2.im ^ ((k : ℝ) / 2) := by rw [him, Real.div_rpow p.2.im_pos.le (sq_nonneg ‖j‖), ← Real.rpow_natCast ‖j‖ 2, ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, mul_div_cancel₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hj0) _).ne']
  have hg_im : ‖ratClassical g (γ' • p.2)‖ * (γ' • p.2).im ^ (k : ℝ) ≤ M_g * (γ' • p.2).im ^ ((k : ℝ) / 2) := by rw [show (γ' • p.2).im ^ (k : ℝ) = (γ' • p.2).im ^ ((k : ℝ) / 2) * (γ' • p.2).im ^ ((k : ℝ) / 2) by rw [← Real.rpow_add (γ' • p.2).im_pos]; congr 1; ring, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hg_bd (γ' • p.2)) (Real.rpow_nonneg (γ' • p.2).im_pos.le _)
  have hpet_bd : ‖starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ (γ • realLinComb I p.1) (γ' • p.2)) * ratClassical g (γ' • p.2) * ((γ' • p.2).im : ℂ) ^ (k : ℤ)‖ ≤ C_Ω * M_g * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (γ' • p.2).im_pos.le, ← Real.rpow_intCast, Int.cast_natCast, mul_assoc]
    calc _ ≤ (‖j‖ ^ (k : ℝ) * C_Ω * p.2.im ^ (1 - (k : ℝ))) * (M_g * (γ' • p.2).im ^ ((k : ℝ) / 2)) := mul_le_mul hf_le hg_im (by positivity) (by positivity)
      _ = C_Ω * M_g * ((‖j‖ ^ (k : ℝ) * (γ' • p.2).im ^ ((k : ℝ) / 2)) * p.2.im ^ (1 - (k : ℝ))) := by ring
      _ = C_Ω * M_g * p.2.im ^ (1 - (k : ℝ) / 2) := by rw [him_pow, ← Real.rpow_add p.2.im_pos]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hτ_im_ge (by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk3; linarith)) (mul_nonneg hC_Ω.le hM_g)
  change ‖automorphyFactor (k : ℤ) γ (realLinComb I p.1) * _‖ ≤ _; rw [norm_mul]; exact mul_le_mul (hbox p.1 ht).2 hpet_bd (norm_nonneg _) hA₀

/-- Vanishing of the constant term of `I(g) ∣_k γ` at every cusp `γ ∈ GL₂⁺(K_d)`. -/
theorem fourierCoeff_zero_slash_kernelLiftFun {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ GL2Plus (realQuadField d))
    {I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ} (hper : IsPeriodic I (slash (k : ℤ) γ (kernelLiftFun d k 𝔫 ψ g))) (hper_m : ∀ m : ℕ, 1 ≤ m → IsPeriodic I (slash (k : ℤ) γ (kernelOmegaM d k 𝔫 ψ m))) :
    fourierCoeff I (slash (k : ℤ) γ (kernelLiftFun d k 𝔫 ψ g)) 0 = 0 := by
  let _ := hper; let D := gamma0FundDom (Ideal.absNorm 𝔫.1)
  let Φ (t : _) (τ : UpperHalfPlane) : ℂ := automorphyFactor (k : ℤ) γ (realLinComb I t) * (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ (γ • realLinComb I t) τ) * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ))
  obtain ⟨R, δ, A₀, hδ, hA₀, hbox⟩ := unitCube_slash_bounds k I (γ := γ); have hprod_int := integrableOn_kernelLift_prod hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hg I hδ hA₀ hbox
  have hswap : ∫ t in unitCube I, ∫ τ in D, Φ t τ = ∫ τ in D, ∫ t in unitCube I, Φ t τ := by
    have hint_prod : Integrable (Function.uncurry Φ) ((volume.restrict (unitCube I)).prod (volume.restrict D)) := by rw [Measure.prod_restrict]; exact hprod_int
    exact (integral_prod (f := Function.uncurry Φ) hint_prod).symm.trans (integral_prod_symm _ hint_prod)
  have hinner : ∀ τ : UpperHalfPlane, ∫ t in unitCube I, Φ t τ = 0 := fun τ ↦ by
    let τ' : UpperHalfPlane := ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.im_pos⟩
    let c (m : ℕ) : ℂ := ((m + 1 : ℕ) : ℂ) ^ (k - 1) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)) * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ)
    let Ψ (m : ℕ) (t : _) : ℂ := c m * slash (k : ℤ) γ (kernelOmegaM d k 𝔫 ψ (m + 1)) (realLinComb I t)
    have hpt : ∀ t, Φ t τ = ∑' m : ℕ, Ψ m t := fun t ↦ by
      have hs := (summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ (γ • realLinComb I t) τ').1.of_norm
      have h1 : Φ t τ = (automorphyFactor (k : ℤ) γ (realLinComb I t) * kernelOmega d k 𝔫 ψ (γ • realLinComb I t) τ') * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ) := by dsimp only [Φ]; rw [conj_kernelOmegaConj_eq_kernelOmega hd8 hk3 𝔫 ψ (γ • realLinComb I t) τ]; ring
      rw [h1, kernelOmega, ← hs.tsum_mul_left, ← (hs.mul_left _).tsum_mul_right, ← ((hs.mul_left _).mul_right _).tsum_mul_right]; exact tsum_congr fun m ↦ by dsimp only [Ψ, c, slash]; ring
    obtain ⟨C₀, _, hC₀_bd⟩ := (summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).2 (R := R) hδ; let r : ℝ := Real.exp (-2 * Real.pi * τ.im)
    have hgp : Summable fun m : ℕ ↦ (m : ℝ) ^ k * r ^ m := summable_pow_mul_geometric_of_norm_lt_one k
      (by rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, τ.im_pos])
    have hsum_maj : Summable fun m : ℕ ↦ (A₀ * C₀ * ‖ratClassical g τ‖ * τ.im ^ (k : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1)) := ((summable_nat_add_iff 1).2 hgp).mul_left _
    have hnorm_sum : Summable fun m : ℕ ↦ ∫ t in unitCube I, ‖Ψ m t‖ := by
      refine hsum_maj.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
      have hle : ∀ t ∈ unitCube I, ‖‖Ψ m t‖‖ ≤ (A₀ * C₀ * ‖ratClassical g τ‖ * τ.im ^ (k : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1)) := fun t ht ↦ by
        rw [norm_norm]
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hpow : ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := calc
          _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity)
          _ = _ := by rw [Real.rpow_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ))‖ = r ^ (m + 1) := by rw [Complex.norm_exp, show (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)).re = ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * τ.im) by simp [τ', Complex.mul_re, Complex.mul_im]; ring, Real.exp_natCast_mul]
        dsimp only [Ψ, c, slash]; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, hexp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg τ.im_pos.le, ← Real.rpow_intCast, Int.cast_natCast]
        calc _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * r ^ (m + 1) * ‖ratClassical g τ‖ * τ.im ^ (k : ℝ) * (A₀ * (C₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) := by gcongr; exact (hbox t ht).2; exact hC₀_bd (Nat.succ_pos m) _ (hbox t ht).1
          _ = (A₀ * C₀ * ‖ratClassical g τ‖ * τ.im ^ (k : ℝ)) * ((((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * r ^ (m + 1)) := by ring
          _ ≤ _ := by gcongr
      have hi := MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [volume_unitCube I]; exact ENNReal.one_lt_top) hle
      have hv : (volume : Measure _) (unitCube I) = 1 := volume_unitCube I
      rw [Real.norm_of_nonneg (setIntegral_nonneg (show MeasurableSet (unitCube I) from MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ norm_nonneg _), Measure.real_def, hv, ENNReal.toReal_one, mul_one] at hi; exact hi
    have hint_m : ∀ m : ℕ, Integrable (Ψ m) (volume.restrict (unitCube I)) := fun m ↦ ((integrableOn_fourierIntegrand I ((isHolomorphic_kernelOmegaM hd8 hk3 𝔫 ψ (Nat.succ_pos m)).slash (k : ℤ) hγ) 0).const_mul (c m)).congr (ae_of_all _ fun t ↦ by simp only [Ψ, eF, map_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, inv_one, mul_one])
    rw [setIntegral_congr_fun (show MeasurableSet (unitCube I) from MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ hpt t, ← integral_tsum_of_summable_integral_norm hint_m hnorm_sum]; refine (tsum_congr fun m ↦ ?_).trans tsum_zero; dsimp only [Ψ]; rw [integral_const_mul]
    have h0 := fourierCoeff_zero_slash_kernelOmegaM hd8 hk3 𝔫 ψ hγ (Nat.succ_pos m) (hper_m (m + 1) (Nat.succ_pos m))
    rw [fourierCoeff_of_mem_dual _ (Submodule.zero_mem _)] at h0; simp_rw [eF, map_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, inv_one, mul_one] at h0; rw [h0, mul_zero]
  rw [fourierCoeff_of_mem_dual _ (Submodule.zero_mem _)]
  simp_rw [eF, map_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, inv_one, mul_one, slash, kernelLiftFun, peterssonGamma0, UpperHalfPlane.peterssonInner_def, UpperHalfPlane.petersson]
  rw [setIntegral_congr_fun (show MeasurableSet (unitCube I) from MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ (integral_const_mul _ _).symm, hswap]; simp_rw [hinner, integral_zero]

/-- Cuspidal decay `I(g) ∣_k γ` along `atImInfty` for every `γ ∈ GL₂⁺(K_d)`. -/
theorem tendsto_slash_kernelLiftFun_atImInfty {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ GL2Plus (realQuadField d)) :
    Tendsto (slash (k : ℤ) γ (kernelLiftFun d k 𝔫 ψ g)) Lib.HilbertModularForms.atImInfty (𝓝 0) := by
  let 𝔫' := liftLevel d (dLevel d 𝔫); let K := realQuadField d; obtain ⟨I, U, hU_idx, hI_stab, hU_stab⟩ := exists_cusp_stabilizer hd8 𝔫' P' ht1 hγ
  have : U.FiniteIndex := ⟨hU_idx⟩; let U' : Subgroup (𝓞 K)ˣ := U ⊓ NumberField.totallyPositiveIntegerUnits
  have hslash_one : ∀ (φ : HilbertHalfSpace K → ℂ) (hφ : ∀ δ ∈ Gamma0 P' 𝔫' 1, ∀ (d11 : 𝓞 K), (δ : Matrix (Fin 2) (Fin 2) K) 1 1 = d11 → slash (k : ℤ) δ φ = fun z ↦ ratDirichletChar 𝔫 ψ (realQuadNorm d d11 : ZMod (Ideal.absNorm 𝔫.1)) * φ z)
      {δ : GL (Fin 2) K} (hδ : δ ∈ Gamma P' 𝔫' 1), slash (k : ℤ) δ φ = φ := fun φ hφ δ hδ ↦ by
    obtain ⟨-, -, -, -, h11, h11_sub, -⟩ := (mem_Gamma_iff P' 𝔫' 1).mp hδ; obtain ⟨d11, hd11⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp h11; rw [FractionalIdeal.mem_coeIdeal] at h11_sub; obtain ⟨r, hr, hdr⟩ := h11_sub
    have hd11_sub : d11 - 1 ∈ 𝔫'.1 := (IsFractionRing.injective (𝓞 K) K (by simpa [K, hd11] using hdr.symm) : d11 - 1 = r) ▸ hr; rw [hφ δ (Gamma_le_Gamma0 P' 𝔫' 1 hδ) d11 hd11.symm, ratDirichletChar_norm_eq_one_of_sub_mem 𝔫 ψ hd11_sub]; simp
  have hper_of : ∀ (φ : HilbertHalfSpace K → ℂ) (hφ : ∀ δ ∈ Gamma0 P' 𝔫' 1, ∀ (d11 : 𝓞 K), (δ : Matrix (Fin 2) (Fin 2) K) 1 1 = d11 → slash (k : ℤ) δ φ = fun z ↦ ratDirichletChar 𝔫 ψ (realQuadNorm d d11 : ZMod (Ideal.absNorm 𝔫.1)) * φ z),
      IsPeriodic I (slash (k : ℤ) γ φ) := fun φ hφ β hβ z ↦ by
    let δ := γ * Matrix.GeneralLinearGroup.upperRightHom β * γ⁻¹; have hδ := hI_stab β hβ; have hup : Matrix.GeneralLinearGroup.upperRightHom β ∈ GL2Plus K := by simp [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.upperRightHom]
    have h1 := slash_mul (k : ℤ) hγ hup φ; have h2 := slash_mul (k : ℤ) ((mem_Gamma_iff P' 𝔫' 1).mp hδ).1 hγ φ; rw [show γ * Matrix.GeneralLinearGroup.upperRightHom β = δ * γ by simp [δ]] at h1
    have h4 := congrFun (by rw [← h1, h2, hslash_one φ hφ hδ] : slash (k : ℤ) (Matrix.GeneralLinearGroup.upperRightHom β) (slash (k : ℤ) γ φ) = slash (k : ℤ) γ φ) z; rwa [slash_upperRightHom] at h4
  have hper := hper_of _ fun δ hδ d11 hd11 ↦ funext fun z ↦ kernelLiftFun_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 hδ d11 hd11 g z
  have hper_m := fun m (hm : 1 ≤ m) ↦ hper_of _ fun δ hδ d11 hd11 ↦ funext fun z ↦ kernelOmegaM_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 hδ d11 hd11 hm z
  have hzero := fourierCoeff_zero_slash_kernelLiftFun hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hg hγ hper hper_m
  have hunit : ∀ u ∈ U', ∀ z, slash (k : ℤ) γ (kernelLiftFun d k 𝔫 ψ g) (diagGLF (Units.map (algebraMap (𝓞 K) K).toMonoidHom (u ^ 2)) 1 • z) = slash (k : ℤ) γ (kernelLiftFun d k 𝔫 ψ g) z := fun u hu z ↦ by
    let uF := Units.map (algebraMap (𝓞 K) K).toMonoidHom u; let M := diagGLF uF uF⁻¹; have hM_det : (M.det : K) = 1 := by simp [M, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two]
    have hM_gl : M ∈ GL2Plus K := mem_GL2Plus_iff.mpr (hM_det ▸ NumberField.isTotallyPositive_one); have hδ := hU_stab u hu.1; have h1 := slash_mul (k : ℤ) hγ hM_gl (kernelLiftFun d k 𝔫 ψ g); have h2 := slash_mul (k : ℤ) ((mem_Gamma_iff P' 𝔫' 1).mp hδ).1 hγ (kernelLiftFun d k 𝔫 ψ g)
    rw [show γ * M = (γ * M * γ⁻¹) * γ by simp] at h1; have hslash_M : slash (k : ℤ) M (slash (k : ℤ) γ (kernelLiftFun d k 𝔫 ψ g)) = slash (k : ℤ) γ (kernelLiftFun d k 𝔫 ψ g) := by rw [← h1, h2, hslash_one _ (fun δ' hδ' d11 hd11 ↦ funext fun w ↦ kernelLiftFun_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 hδ' d11 hd11 g w) hδ]
    have haut : automorphyFactor (k : ℤ) M z = 1 := by
      have hu_norm : (Algebra.norm ℚ (uF : K) : ℝ) = 1 := by have h1' := Units.norm_eq_one_of_isTotallyPositive u (NumberField.mem_totallyPositiveIntegerUnits.mp hu.2); have h2' : ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℚ) = Algebra.norm ℚ (uF : K) := Algebra.coe_norm_int _; exact_mod_cast h2'.symm.trans (by exact_mod_cast h1')
      have hprod : ∏ w : InfinitePlace K, (UpperHalfPlane.denom (toGLReal w M) (z w)) ^ (-(k : ℤ)) = 1 := by
        have hdiag : ∀ w : InfinitePlace K, toGLReal w M = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom uF, Units.map (realEmb w).toMonoidHom uF⁻¹] := fun w ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, M, diagGLF]
        let powHom : ℂ →* ℂ := { toFun := (· ^ (-(k : ℤ))), map_one' := one_zpow _, map_mul' := fun x y ↦ mul_zpow x y _ }
        have hden : ∀ w : InfinitePlace K, (UpperHalfPlane.denom (toGLReal w M) (z w)) ^ (-(k : ℤ)) = powHom (realEmb w ((uF : K)⁻¹) : ℂ) := fun w ↦ by rw [hdiag w]; simp [UpperHalfPlane.denom, powHom]
        simp_rw [hden]; rw [← map_prod powHom]; obtain ⟨hne, huniv⟩ := realQuad_places_univ (Fact.out : d.Prime)
        rw [show (∏ w : InfinitePlace K, (realEmb w ((uF : K)⁻¹) : ℂ)) = ((∏ w ∈ Finset.univ, (realEmb w (uF : K))⁻¹ : ℝ) : ℂ) by simp only [map_inv₀]; push_cast; rfl,
          Finset.prod_inv_distrib, huniv, Finset.prod_pair hne, ← realQuad_norm_eq_mul_embs Fact.out (uF : K), hu_norm, inv_one, Complex.ofReal_one, map_one]
      rw [automorphyFactor, detNormFactor, hM_det, map_one, hprod]; simp
    have hsmul : M • z = diagGLF (Units.map (algebraMap (𝓞 K) K).toMonoidHom (u ^ 2)) 1 • z := by
      ext w; have hdet1 : 0 < ((toGLReal w M).det : ℝ) := toGLReal_det_pos hM_gl w
      have hdet2 : 0 < ((toGLReal w (diagGLF (uF ^ 2) 1)).det : ℝ) := toGLReal_det_pos (mem_GL2Plus_iff.mpr (by
        simp only [diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, Units.val_pow_eq_pow_val]
        exact NumberField.isTotallyPositive_sq uF.ne_zero)) w
      have hdiag1 : toGLReal w M = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom uF, Units.map (realEmb w).toMonoidHom uF⁻¹] := by ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, M, diagGLF]
      have hdiag2 : toGLReal w (diagGLF (uF ^ 2) 1) = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom (uF ^ 2), 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
      rw [Lib.HilbertModularForms.smul_apply, Lib.HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet1, map_pow, UpperHalfPlane.coe_smul_of_det_pos hdet2, hdiag1, hdiag2]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, sq]; field_simp [Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr uF.ne_zero)]
    have hres := congrFun hslash_M z; rwa [slash, haut, one_mul, hsmul] at hres
  exact tendsto_atImInfty_of_unitSubgroup_and_zero ((isHolomorphic_kernelLiftFun hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hg).slash (k : ℤ) hγ) hper U'.index_ne_zero hunit hzero

end Lib.HilbertGalois.Rational
