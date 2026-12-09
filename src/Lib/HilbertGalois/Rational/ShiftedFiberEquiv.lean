module

public import Lib.HilbertGalois.Rational.ShiftedBasis
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelGammaAction
import Lib.HilbertGalois.Rational.KernelPolyProps
import Lib.HilbertGalois.Rational.KernelWeightInvariance
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertGalois.Rational.SquareClassMatrixProps
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Shifted fiber bijection and weight equivariance
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain Module NumberField Lib.HilbertModularForms UpperHalfPlane
  TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

lemma shiftedFiber_equiv {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d), ∃ b, b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) (m : ℕ) :
    let 𝔫' := liftLevel d (dLevel d 𝔫); let 𝔟 := squareClassIdeal d 𝔫' hsurj c
    let γ := squareClassMatrix d 𝔫' hsurj c
    ∃ e : kernelFiber d 𝔫 ψ m ≃ shiftedFiber d 𝔫 ψ 𝔟 m,
      (∀ X : kernelFiber d 𝔫 ψ m, scaledShiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) (e X).1 =
          (γ⁻¹ : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ * kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 *
            (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) (realQuadField d))) ∧
      (∀ X : kernelFiber d 𝔫 ψ m, charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * kernelWeight d 𝔫 ψ X.1 = kernelWeight d 𝔫 ψ (e X).1) := by
  have hd : d.Prime := Fact.out; let K := realQuadField d
  let 𝔫' := liftLevel d (dLevel d 𝔫); let 𝔟 := squareClassIdeal d 𝔫' hsurj c
  let B := Ideal.absNorm 𝔟.1; let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ; let N₁' := kernelCofactor 𝔫 ψ
  let γ := squareClassMatrix d 𝔫' hsurj c; obtain ⟨hN, hf', _, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hB_ne : B ≠ 0 := absNorm_quadIdeal_ne_zero 𝔟; have hB0 : (B : K) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne
  have hN0 : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫; have hsq := (realQuadSqrtMem_sq_and_ne hd).1
  have hγ_det := (squareClassMatrix_spec d 𝔫' hsurj c).1
  have hγinv_det : (γ⁻¹).det = 1 := by simp only [map_inv]; rw [show γ.det = 1 from hγ_det, inv_one]
  obtain ⟨p₁, q₁, r₁, s₁, hp₁, hq₁, hr₁, hs₁, hp₁B, hs₁1, h00, h01, h10, h11⟩ := exists_squareClassMatrix_inv_coords hd8 𝔫 hsurj c
  obtain ⟨hchar, hcop, hndvd, hmul_conj⟩ := charOnIdeal_liftNebentypus_squareClass 𝔫 ψ hsurj c
  obtain ⟨hdvd1, hdvd2, hconj_sq', hdvd_Y, hdvd_n, hdvd_tr⟩ := quadIdeal_div_lemmas hd hd8 𝔟
  have hnorm_coe : ∀ x : 𝓞 K, (realQuadNorm d x : K) = (x : K) * (realQuadConj d x : K) := fun x ↦ by
    simpa only [map_mul, map_intCast] using (congrArg (algebraMap (𝓞 K) K) (realQuadConj_mul_self hd hd8 x)).symm
  have htrace_coe : ∀ x : 𝓞 K, (realQuadTrace d x : K) = (x : K) + (realQuadConj d x : K) := fun x ↦ by
    simpa only [map_add, map_intCast] using (congrArg (algebraMap (𝓞 K) K) (realQuadConj_add_self hd hd8 x)).symm
  have hN' : (N : K) = (f' : K) * N₁' := by exact_mod_cast hN.symm
  have hrc : ∀ z : 𝓞 (realQuadField d), (realQuadConj d z : realQuadField d) = quadGalAut d (z : realQuadField d) := fun _ ↦ rfl
  have hsig : ∀ (g : GL (Fin 2) K) i j,
      (sigmaGL2 d g : Matrix (Fin 2) (Fin 2) K) i j = quadGalAut d ((g : Matrix (Fin 2) (Fin 2) K) i j) := fun _ _ _ ↦ rfl
  have eta2 : ∀ M : Matrix (Fin 2) (Fin 2) K, M = !![M 0 0, M 0 1; M 1 0, M 1 1] := fun M ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hq₁' : realQuadConj d q₁ ∈ (conjIdeal d 𝔟).1 := (mem_conjIdeal_iff hd 𝔟 _).mpr (by simpa [realQuadConj_involutive hd] using hq₁)
  have hs₁' : realQuadConj d s₁ ∈ (conjIdeal d 𝔟).1 := (mem_conjIdeal_iff hd 𝔟 _).mpr (by simpa [realQuadConj_involutive hd] using hs₁)
  have hr₁' : realQuadConj d r₁ ∈ 𝔟.1 := (mem_conjIdeal_iff hd 𝔟 r₁).mp hr₁
  have hp₁' : realQuadConj d p₁ ∈ 𝔟.1 := (mem_conjIdeal_iff hd 𝔟 p₁).mp hp₁
  have hmem2 : ∀ {u v : 𝓞 K}, u ∈ (conjIdeal d 𝔟).1 → v ∈ (conjIdeal d 𝔟).1 → u * v ∈ shiftedSqConjIdeal d 𝔟 :=
    fun hu hv ↦ by rw [shiftedSqConjIdeal, sq]; exact Ideal.mul_mem_mul hu hv
  let toShifted (X : KernelVec d) : KernelVec d :=
    ⟨(X.a * realQuadNorm d p₁ - (d : ℤ) * realQuadTrace d (p₁ * realQuadConj d r₁ * X.y) - (N₁' : ℤ) * (d : ℤ) ^ 2 * X.c * realQuadNorm d r₁) / (B : ℤ),
     -(X.a • ((N : 𝓞 K) ^ 2 * (d : 𝓞 K) * p₁ * realQuadConj d q₁)) +
        (N : 𝓞 K) ^ 2 * (d : 𝓞 K) ^ 2 * r₁ * realQuadConj d q₁ * realQuadConj d X.y +
        p₁ * realQuadConj d s₁ * X.y + X.c • ((N₁' : 𝓞 K) * (d : 𝓞 K) * r₁ * realQuadConj d s₁),
     (-((N : ℤ) ^ 3 * (f' : ℤ) * (d : ℤ) ^ 2 * X.a * realQuadNorm d q₁) +
        (N : ℤ) * (f' : ℤ) * (d : ℤ) * realQuadTrace d (q₁ * realQuadConj d s₁ * X.y) + X.c * realQuadNorm d s₁) / (B : ℤ)⟩
  have hto_mem : ∀ X, (toShifted X).y ∈ shiftedSqConjIdeal d 𝔟 := fun X ↦ by
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
    · rw [zsmul_eq_mul, show (X.a : 𝓞 K) * ((N : 𝓞 K) ^ 2 * (d : 𝓞 K) * p₁ * realQuadConj d q₁) =
        ((X.a : 𝓞 K) * (N : 𝓞 K) ^ 2 * (d : 𝓞 K)) * (p₁ * realQuadConj d q₁) by ring]
      exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (hmem2 hp₁ hq₁'))
    · rw [show (N : 𝓞 K) ^ 2 * (d : 𝓞 K) ^ 2 * r₁ * realQuadConj d q₁ * realQuadConj d X.y =
        ((N : 𝓞 K) ^ 2 * (d : 𝓞 K) ^ 2) * (r₁ * realQuadConj d q₁) * realQuadConj d X.y by ring]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hmem2 hr₁ hq₁'))
    · exact Ideal.mul_mem_right _ _ (hmem2 hp₁ hs₁')
    · rw [zsmul_eq_mul, show (X.c : 𝓞 K) * ((N₁' : 𝓞 K) * (d : 𝓞 K) * r₁ * realQuadConj d s₁) =
        ((X.c : 𝓞 K) * (N₁' : 𝓞 K) * (d : 𝓞 K)) * (r₁ * realQuadConj d s₁) by ring]
      exact Ideal.mul_mem_left _ _ (hmem2 hr₁ hs₁')
  have hto_a : ∀ X : KernelVec d, (B : ℤ) ∣ X.a * realQuadNorm d p₁ - (d : ℤ) * realQuadTrace d (p₁ * realQuadConj d r₁ * X.y) -
      (N₁' : ℤ) * (d : ℤ) ^ 2 * X.c * realQuadNorm d r₁ := fun X ↦
    dvd_sub (dvd_sub (dvd_mul_of_dvd_right (hdvd_n p₁ (Or.inr hp₁)) _) (dvd_mul_of_dvd_right (hdvd_tr X.y hr₁' hp₁) _))
      (dvd_mul_of_dvd_right (hdvd_n r₁ (Or.inr hr₁)) _)
  have hto_c : ∀ X : KernelVec d, (B : ℤ) ∣ -((N : ℤ) ^ 3 * (f' : ℤ) * (d : ℤ) ^ 2 * X.a * realQuadNorm d q₁) +
      (N : ℤ) * (f' : ℤ) * (d : ℤ) * realQuadTrace d (q₁ * realQuadConj d s₁ * X.y) + X.c * realQuadNorm d s₁ := fun X ↦
    dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right (hdvd_n q₁ (Or.inl hq₁)) _))
      (dvd_mul_of_dvd_right (by rw [mul_comm q₁ (realQuadConj d s₁)]; exact hdvd_tr X.y hq₁ hs₁') _))
      (dvd_mul_of_dvd_right (hdvd_n s₁ (Or.inl hs₁)) _)
  have hto_mat : ∀ X, scaledShiftedMatrix d N f' B (toShifted X) =
      (γ⁻¹ : Matrix (Fin 2) (Fin 2) K)ᵀ * kernelMatrix d N f' X * (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K) := fun X ↦ by
    have ha_coe : ((toShifted X).a : K) / B = (X.a : K) * ((p₁ : K) / B) * ((realQuadConj d p₁ : K) / B) -
        d * (((p₁ : K) / B) * ((realQuadConj d r₁ : K) / B) * X.y + ((realQuadConj d p₁ : K) / B) * ((r₁ : K) / B) * realQuadConj d X.y) -
        N₁' * d ^ 2 * X.c * ((r₁ : K) / B) * ((realQuadConj d r₁ : K) / B) := by
      have h0 : ((toShifted X).a : K) * B = (X.a * realQuadNorm d p₁ - (d : ℤ) * realQuadTrace d (p₁ * realQuadConj d r₁ * X.y) -
          (N₁' : ℤ) * (d : ℤ) ^ 2 * X.c * realQuadNorm d r₁ : ℤ) := by
        simpa [mul_comm (B : K)] using congrArg (Int.cast : ℤ → K) (Int.mul_ediv_cancel' (hto_a X))
      have hdiv : ((toShifted X).a : K) / B = ((toShifted X).a : K) * B / (B : K) ^ 2 := by field_simp [hB0]
      rw [hdiv]; push_cast at h0 ⊢; rw [h0, hnorm_coe, hnorm_coe, htrace_coe]; push_cast
      simp only [map_mul, realQuadConj_involutive hd]; field_simp [hB0]; ring
    have hc_coe : (B : K) * (toShifted X).c = -((N : K) ^ 3 * f' * d ^ 2 * X.a * q₁ * realQuadConj d q₁) +
        (N : K) * f' * d * (q₁ * (realQuadConj d s₁ : K) * X.y + realQuadConj d q₁ * s₁ * realQuadConj d X.y) + X.c * s₁ * realQuadConj d s₁ := by
      have h0 := congrArg (Int.cast : ℤ → K) (Int.mul_ediv_cancel' (hto_c X))
      push_cast at h0 ⊢; rw [h0, hnorm_coe, hnorm_coe, htrace_coe]; push_cast; simp only [map_mul, realQuadConj_involutive hd]; ring
    have hy_coe : ((toShifted X).y : K) / B = -((N : K) ^ 2 * d * X.a * ((p₁ : K) / B) * realQuadConj d q₁) +
        (N : K) ^ 2 * d ^ 2 * ((r₁ : K) / B) * realQuadConj d q₁ * realQuadConj d X.y + ((p₁ : K) / B) * realQuadConj d s₁ * X.y +
        N₁' * d * X.c * ((r₁ : K) / B) * realQuadConj d s₁ := by
      dsimp only [toShifted]; push_cast; simp_rw [zsmul_eq_mul]; field_simp [hB0]
    have hy_conj : quadGalAut d ((toShifted X).y : K) / B = -((N : K) ^ 2 * d * X.a * ((realQuadConj d p₁ : K) / B) * q₁) +
        (N : K) ^ 2 * d ^ 2 * ((realQuadConj d r₁ : K) / B) * q₁ * X.y + ((realQuadConj d p₁ : K) / B) * s₁ * realQuadConj d X.y +
        N₁' * d * X.c * ((realQuadConj d r₁ : K) / B) * s₁ := by
      rw [← hrc]; dsimp only [toShifted]
      simp only [map_add, map_neg, map_zsmul, map_mul, map_pow, map_natCast, realQuadConj_involutive hd]
      simp_rw [zsmul_eq_mul]; field_simp [hB0]
    have hγm : (γ⁻¹ : Matrix (Fin 2) (Fin 2) K) = !![(p₁ : K) / B, (N : K) * realQuadSqrtMem d * q₁; (N : K) * d * realQuadSqrtMem d * ((r₁ : K) / B), (s₁ : K)] := by
      dsimp only [γ, B, N, 𝔟, 𝔫']
      rw [← Matrix.coe_units_inv, eta2 (((squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K),
        h00, h01, h10, h11]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have hσm : (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K) = !![(realQuadConj d p₁ : K) / B, -(N : K) * realQuadSqrtMem d * realQuadConj d q₁;
        -(N : K) * d * realQuadSqrtMem d * ((realQuadConj d r₁ : K) / B), (realQuadConj d s₁ : K)] := by
      rw [eta2 (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K), hsig, hsig, hsig, hsig, Matrix.coe_units_inv, hγm]
      simp [map_div₀, map_mul, map_natCast, quadGalAut_sqrt hd, ← hrc]
    have hk : kernelMatrix d N f' X = !![(N : K) * f' * d * X.a, (f' : K) * realQuadSqrtMem d * X.y; (f' : K) * (-realQuadSqrtMem d) * quadGalAut d X.y, (X.c : K)] := by
      rw [eta2 (kernelMatrix d N f' X)]; simp [kernelMatrix]
    rw [hγm, hσm, hk, kMat_conj (N : K) f' N₁' d (realQuadSqrtMem d) hsq hN']
    refine Matrix.ext fun | 0, 0 => ?_ | 0, 1 => ?_ | 1, 0 => ?_ | 1, 1 => ?_ <;> dsimp [scaledShiftedMatrix]
    · rw [mul_div_assoc, ha_coe]; simp only [hrc]
    · rw [hy_coe]; simp only [hrc]
    · rw [← hrc X.y, hy_conj]
    · rw [hc_coe]; simp only [hrc]
  have hγ_adj : (γ : Matrix (Fin 2) (Fin 2) K) = ((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).adjugate := by
    have hdet1 : ((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1 := by simpa using congrArg Units.val hγinv_det
    have hgi : ((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * (γ : Matrix (Fin 2) (Fin 2) K) = 1 := by simp
    calc (γ : Matrix (Fin 2) (Fin 2) K) = 1 * _ := (one_mul _).symm
      _ = (((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).adjugate * _) * _ := by rw [Matrix.adjugate_mul, hdet1, one_smul]
      _ = _ := by rw [mul_assoc, hgi, mul_one]
  let fromShifted (X : KernelVec d) (hX : X.y ∈ shiftedSqConjIdeal d 𝔟) : KernelVec d :=
    ⟨X.a * (realQuadNorm d s₁ / (B : ℤ)) + (d : ℤ) * realQuadTrace d (quotIntSq B _ (hdvd2 (by rw [sq]; exact Ideal.mul_mem_mul hs₁ hr₁') hX)) -
        (N₁' : ℤ) * (d : ℤ) ^ 2 * X.c * (realQuadNorm d r₁ / (B : ℤ)),
     X.a • ((N : 𝓞 K) ^ 2 * (d : 𝓞 K) * quotInt B _ (hdvd1 hs₁ hq₁')) +
        (N : 𝓞 K) ^ 2 * (d : 𝓞 K) ^ 2 * quotIntSq B _ (hdvd2 (hconj_sq' X.y hX) (hmem2 hr₁ hq₁')) +
        quotIntSq B _ (hdvd2 (by rw [sq]; exact Ideal.mul_mem_mul hs₁ hp₁') hX) - X.c • ((N₁' : 𝓞 K) * (d : 𝓞 K) * quotInt B _ (hdvd1 hp₁' hr₁)),
     -((N : ℤ) ^ 3 * (f' : ℤ) * (d : ℤ) ^ 2 * X.a * (realQuadNorm d q₁ / (B : ℤ))) -
       (N : ℤ) * (f' : ℤ) * (d : ℤ) * realQuadTrace d (quotIntSq B _ (hdvd2 (hconj_sq' X.y hX) (hmem2 hp₁ hq₁'))) +
       X.c * (realQuadNorm d p₁ / (B : ℤ))⟩
  have hfrom_mat : ∀ (X : KernelVec d) (hX : X.y ∈ shiftedSqConjIdeal d 𝔟),
      kernelMatrix d N f' (fromShifted X hX) = (γ : Matrix (Fin 2) (Fin 2) K)ᵀ * scaledShiftedMatrix d N f' B X * (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) := fun X hX ↦ by
    have hdn : ∀ {x : 𝓞 K}, x ∈ 𝔟.1 ∨ x ∈ (conjIdeal d 𝔟).1 → ((realQuadNorm d x / (B : ℤ) : ℤ) : K) = (x : K) * realQuadConj d x / B := fun hx ↦ by
      rw [eq_div_iff hB0, ← hnorm_coe]; exact_mod_cast Int.ediv_mul_cancel (hdvd_n _ hx)
    have hq1 : ∀ {z : 𝓞 (realQuadField d)} (h : (Ideal.absNorm 𝔟.1 : 𝓞 (realQuadField d)) ∣ z), (quotInt B z h : K) = (z : K) / B := fun h ↦ quotInt_coe hB0 h
    have hq2 : ∀ {z : 𝓞 (realQuadField d)} (h : (((Ideal.absNorm 𝔟.1 : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d)) ∣ z), (quotIntSq B z h : K) = (z : K) / (B : K) ^ 2 := fun h ↦ quotIntSq_coe hB0 h
    have halg : ∀ x : 𝓞 (realQuadField d), algebraMap (𝓞 (realQuadField d)) (realQuadField d) x = (x : realQuadField d) := fun _ ↦ rfl
    have ha_coe : ((fromShifted X hX).a : K) = ((X.a : K) / B) * s₁ * realQuadConj d s₁ -
        d * ((s₁ : K) * (-((realQuadConj d r₁ : K) / B)) * ((X.y : K) / B) + realQuadConj d s₁ * (-((r₁ : K) / B)) * (realQuadConj d X.y / B)) -
        N₁' * d ^ 2 * ((B : K) * X.c) * (-((r₁ : K) / B)) * (-((realQuadConj d r₁ : K) / B)) := by
      dsimp only [fromShifted]; push_cast; rw [hdn (Or.inl hs₁), hdn (Or.inr hr₁), htrace_coe]; simp_rw [hrc]; rw [hq2]
      simp only [map_div₀, map_mul, map_pow, map_natCast, halg, ← hrc, realQuadConj_involutive hd]; field_simp [hB0]; ring
    have hy_coe : ((fromShifted X hX).y : K) = -((N : K) ^ 2 * d * ((X.a : K) / B) * s₁ * (-realQuadConj d q₁)) +
        (N : K) ^ 2 * d ^ 2 * (-((r₁ : K) / B)) * (-realQuadConj d q₁) * (realQuadConj d X.y / B) +
        s₁ * ((realQuadConj d p₁ : K) / B) * ((X.y : K) / B) + N₁' * d * ((B : K) * X.c) * (-((r₁ : K) / B)) * ((realQuadConj d p₁ : K) / B) := by
      rw [← halg]; dsimp only [fromShifted]; simp only [map_sub, map_add, map_zsmul, map_mul, map_pow, map_natCast, halg]
      erw [hq1, hq1, hq2, hq2]; simp only [map_mul, halg]; simp_rw [zsmul_eq_mul]; field_simp [hB0]; ring
    have hy_conj : quadGalAut d ((fromShifted X hX).y : K) = -((N : K) ^ 2 * d * ((X.a : K) / B) * realQuadConj d s₁ * (-q₁)) +
        (N : K) ^ 2 * d ^ 2 * (-((realQuadConj d r₁ : K) / B)) * (-q₁) * ((X.y : K) / B) +
        realQuadConj d s₁ * ((p₁ : K) / B) * (realQuadConj d X.y / B) + N₁' * d * ((B : K) * X.c) * (-((realQuadConj d r₁ : K) / B)) * ((p₁ : K) / B) := by
      rw [← hrc]; dsimp only [fromShifted]; simp only [map_sub, map_add, map_zsmul, map_mul, map_pow, map_natCast]
      simp_rw [show ∀ z : 𝓞 (realQuadField d), algebraMap (𝓞 (realQuadField d)) (realQuadField d) (realQuadConj d z) = quadGalAut d (z : realQuadField d) from fun _ ↦ rfl]
      rw [hq1, hq1, hq2, hq2]; simp only [map_div₀, map_mul, map_pow, map_natCast, halg, ← hrc, realQuadConj_involutive hd]
      simp_rw [zsmul_eq_mul]; field_simp [hB0]; ring
    have hc_coe : ((fromShifted X hX).c : K) = -((N : K) ^ 3 * f' * d ^ 2 * ((X.a : K) / B) * (-q₁) * (-realQuadConj d q₁)) +
        (N : K) * f' * d * ((-q₁) * ((realQuadConj d p₁ : K) / B) * ((X.y : K) / B) + (-realQuadConj d q₁) * ((p₁ : K) / B) * (realQuadConj d X.y / B)) +
        ((B : K) * X.c) * ((p₁ : K) / B) * ((realQuadConj d p₁ : K) / B) := by
      dsimp only [fromShifted]; push_cast; rw [hdn (Or.inl hq₁), hdn (Or.inr hp₁), htrace_coe]; simp_rw [hrc]; rw [hq2]
      simp only [map_div₀, map_mul, map_pow, map_natCast, halg, ← hrc, realQuadConj_involutive hd]; field_simp [hB0]; ring
    have hγm : (γ : Matrix (Fin 2) (Fin 2) K) = !![(s₁ : K), (N : K) * realQuadSqrtMem d * (-q₁); (N : K) * d * realQuadSqrtMem d * (-(r₁ : K) / B), (p₁ : K) / B] := by
      rw [hγ_adj, eta2 ((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)]
      dsimp only [γ, B, N, 𝔟, 𝔫']; rw [h00, h01, h10, h11, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have hσm : (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) = !![(realQuadConj d s₁ : K), -(N : K) * realQuadSqrtMem d * (-realQuadConj d q₁);
        -(N : K) * d * realQuadSqrtMem d * (-(realQuadConj d r₁ : K) / B), (realQuadConj d p₁ : K) / B] := by
      rw [eta2 (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K), hsig, hsig, hsig, hsig, hγm]
      simp [map_div₀, map_mul, map_neg, map_natCast, quadGalAut_sqrt hd, ← hrc]
    have hs_mat : scaledShiftedMatrix d N f' B X = !![(N : K) * f' * d * ((X.a : K) / B), (f' : K) * realQuadSqrtMem d * ((X.y : K) / B);
        (f' : K) * (-realQuadSqrtMem d) * (quadGalAut d (X.y : K) / B), (B : K) * X.c] := by
      rw [eta2 (scaledShiftedMatrix d N f' B X)]; simp [scaledShiftedMatrix]; ring
    rw [hγm, hσm, hs_mat, kMat_conj (N : K) f' N₁' d (realQuadSqrtMem d) hsq hN']
    refine Matrix.ext fun | 0, 0 => ?_ | 0, 1 => ?_ | 1, 0 => ?_ | 1, 1 => ?_ <;> dsimp [kernelMatrix]
    · rw [ha_coe]; simp only [hrc]; ring
    · rw [hy_coe]; simp only [hrc]; ring
    · rw [hy_conj]; simp only [hrc]; ring
    · rw [hc_coe]; simp only [hrc]
  have hcoeff_ne : -((kernelModulus 𝔫 ψ : K) ^ 2 * d) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hf')) (Nat.cast_ne_zero.mpr hd.ne_zero))
  have hto_q : ∀ X : kernelFiber d 𝔫 ψ m, shiftedQuadLat d N₁' B (toShifted X.1) = (d : ℤ) * m := fun X ↦ by
    have hd_eq := congrArg Matrix.det (hto_mat X.1)
    rw [scaledShiftedMatrix_det hd hd8 hN hB_ne (hdvd_Y _ (hto_mem X.1)), ← Matrix.coe_units_inv γ, det_conj_eq_one γ⁻¹ _ hγinv_det, kernelMatrix_det hd hd8 hN] at hd_eq
    have hq_eq : (shiftedQuadLat d (kernelCofactor 𝔫 ψ) B (toShifted X.1) : K) = (kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 : K) :=
      mul_left_cancel₀ hcoeff_ne (by simp only [neg_mul]; exact hd_eq)
    exact Int.cast_injective (hq_eq.trans (by exact_mod_cast X.2))
  have hfrom_q : ∀ X' : shiftedFiber d 𝔫 ψ 𝔟 m, kernelQuadLat d N₁' (fromShifted X'.1 X'.2.1) = (d : ℤ) * m := fun X' ↦ by
    have hd_eq := congrArg Matrix.det (hfrom_mat X'.1 X'.2.1)
    rw [kernelMatrix_det hd hd8 hN, det_conj_eq_one γ _ hγ_det, scaledShiftedMatrix_det hd hd8 hN hB_ne (hdvd_Y _ X'.2.1)] at hd_eq
    have hq_eq : (kernelQuadLat d (kernelCofactor 𝔫 ψ) (fromShifted X'.1 X'.2.1) : K) = (shiftedQuadLat d (kernelCofactor 𝔫 ψ) B X'.1 : K) :=
      mul_left_cancel₀ hcoeff_ne (by simp only [neg_mul]; exact hd_eq)
    exact Int.cast_injective (hq_eq.trans (by exact_mod_cast X'.2.2))
  let e : kernelFiber d 𝔫 ψ m ≃ shiftedFiber d 𝔫 ψ 𝔟 m :=
    { toFun := fun X ↦ ⟨toShifted X.1, hto_mem X.1, hto_q X⟩
      invFun := fun X' ↦ ⟨fromShifted X'.1 X'.2.1, hfrom_q X'⟩
      left_inv := fun X ↦ Subtype.ext (kernelMatrix_injective hd.ne_zero hN0 hf' (by
        change kernelMatrix d N f' (fromShifted (toShifted X.1) (hto_mem X.1)) = kernelMatrix d N f' X.1
        rw [hfrom_mat _ (hto_mem _), hto_mat]
        calc (γ : Matrix (Fin 2) (Fin 2) K)ᵀ * ((γ⁻¹ : Matrix (Fin 2) (Fin 2) K)ᵀ * kernelMatrix d N f' X.1 * (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K)) *
              (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K)
            = ((γ⁻¹ : Matrix (Fin 2) (Fin 2) K) * (γ : Matrix (Fin 2) (Fin 2) K))ᵀ * kernelMatrix d N f' X.1 *
                ((sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K) * (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K)) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = 1ᵀ * kernelMatrix d N f' X.1 * 1 := by
              rw [show (γ⁻¹ : Matrix (Fin 2) (Fin 2) K) * (γ : Matrix (Fin 2) (Fin 2) K) = 1 from by simp,
                  show (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K) * (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) = 1 from by simp]
          _ = _ := by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]))
      right_inv := fun X' ↦ Subtype.ext (scaledShiftedMatrix_injective hd hN0 hf' hB_ne (by
        change scaledShiftedMatrix d N f' B (toShifted (fromShifted X'.1 X'.2.1)) = scaledShiftedMatrix d N f' B X'.1
        rw [hto_mat, hfrom_mat _ X'.2.1]
        calc (γ⁻¹ : Matrix (Fin 2) (Fin 2) K)ᵀ * ((γ : Matrix (Fin 2) (Fin 2) K)ᵀ * scaledShiftedMatrix d N f' B X'.1 * (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K)) *
              (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K)
            = ((γ : Matrix (Fin 2) (Fin 2) K) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) K))ᵀ * scaledShiftedMatrix d N f' B X'.1 *
                ((sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) * (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K)) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = 1ᵀ * scaledShiftedMatrix d N f' B X'.1 * 1 := by
              rw [show (γ : Matrix (Fin 2) (Fin 2) K) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) K) = 1 from by simp,
                  show (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) * (sigmaGL2 d γ⁻¹ : Matrix (Fin 2) (Fin 2) K) = 1 from by simp]
          _ = _ := by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])) }
  refine ⟨e, fun X ↦ hto_mat X.1, fun X ↦ ?_⟩
  have hlev : charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * kernelLevelWeight 𝔫 ψ X.1.c = kernelLevelWeight 𝔫 ψ (toShifted X.1).c := by
    have hs₁_norm : ((N * d : ℕ) : ℤ) ∣ realQuadNorm d s₁ - 1 := by
      have hmem : (realQuadNorm d s₁ - 1 : 𝓞 K) ∈ 𝔫'.1 := by
        rw [← realQuadConj_mul_self hd hd8 s₁, show s₁ * realQuadConj d s₁ - 1 = (s₁ - 1) * realQuadConj d s₁ + (realQuadConj d s₁ - 1) by ring]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hs₁1) ?_
        have h1 : realQuadConj d (s₁ - 1) ∈ Ideal.map (realQuadConj d) 𝔫'.1 := Ideal.mem_map_of_mem _ hs₁1
        have hmap : Ideal.map (realQuadConj d) 𝔫'.1 = 𝔫'.1 := by rw [liftLevel_eq_span_absNorm, Ideal.map_span, Set.image_singleton, map_natCast]
        rw [map_sub, map_one] at h1; exact hmap ▸ h1
      rw [liftLevel_eq_span_absNorm, absNorm_dLevel hd.ne_zero 𝔫] at hmem
      exact int_dvd_of_quadInt_dvd hd hd8 (by simpa using Ideal.mem_span_singleton.mp hmem)
    have hcongr : (f' : ℤ) ∣ X.1.c - (B : ℤ) * (toShifted X.1).c := by
      rw [Int.mul_ediv_cancel' (hto_c X.1)]
      have hs₁_norm' : (N : ℤ) * (d : ℤ) ∣ realQuadNorm d s₁ - 1 := by push_cast at hs₁_norm; exact hs₁_norm
      obtain ⟨t, ht⟩ := dvd_trans (show (f' : ℤ) ∣ (N : ℤ) from ⟨N₁', by dsimp only [N, f', N₁']; exact_mod_cast hN.symm⟩)
        (dvd_trans (dvd_mul_right _ _) hs₁_norm')
      refine ⟨(N : ℤ) ^ 3 * d ^ 2 * X.1.a * realQuadNorm d q₁ - N * d * realQuadTrace d (q₁ * realQuadConj d s₁ * X.1.y) - X.1.c * t, ?_⟩; linear_combination -X.1.c * ht
    have hBc : ((Ideal.absNorm 𝔟.1 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = (Ideal.absNorm 𝔟.1 : ZMod (Ideal.absNorm 𝔫.1)) := Int.cast_natCast _
    rw [hchar, kernelLevelWeight_congr_mul 𝔫 ψ hcop.of_mul_right_left hcongr, ← mul_assoc, hBc, hmul_conj, one_mul]
  have hgen : kernelGenusChar d N₁' (toShifted X.1) = kernelGenusChar d N₁' X.1 := by
    let φ := realQuadModD hd hd8
    have hφ_span : ∀ x y : 𝓞 K, x - y ∈ 𝔫'.1 → φ x = φ y := fun x y hxy ↦ by
      rw [liftLevel_eq_span_absNorm, absNorm_dLevel hd.ne_zero 𝔫, Ideal.mem_span_singleton] at hxy
      obtain ⟨w, hw⟩ := hxy; have h0 := congrArg φ hw
      simp only [map_sub, map_mul, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, sub_eq_zero] at h0; exact h0
    have hp_mod : φ p₁ = (B : ZMod d) := by simpa [map_natCast] using hφ_span p₁ (B : 𝓞 K) hp₁B
    have hs_mod : φ s₁ = 1 := by simpa [map_one] using hφ_span s₁ 1 hs₁1
    have hB_zmod : (B : ZMod d) ≠ 0 := fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff B d).mp h0)
    have hmod := realQuadModD_conj_norm_trace hd hd8
    have ha_mod : ((toShifted X.1).a : ZMod d) = (B : ZMod d) * (X.1.a : ZMod d) := by
      have h0 := congrArg (Int.cast : ℤ → ZMod d) (Int.mul_ediv_cancel' (hto_a X.1))
      push_cast at h0; rw [(hmod p₁).2.1, hp_mod, ZMod.natCast_self] at h0; exact mul_left_cancel₀ hB_zmod (by linear_combination h0)
    have hy_mod : φ (toShifted X.1).y = (B : ZMod d) * φ X.1.y := by
      dsimp only [toShifted]; simp only [map_add, map_neg, map_zsmul, map_mul, map_pow, map_natCast, hp_mod, ZMod.natCast_self]
      dsimp only [φ]; rw [(hmod s₁).1, hs_mod]; simp_rw [zsmul_eq_mul]; ring
    have hc_mod : (B : ZMod d) * ((toShifted X.1).c : ZMod d) = (X.1.c : ZMod d) := by
      have h0 := congrArg (Int.cast : ℤ → ZMod d) (Int.mul_ediv_cancel' (hto_c X.1))
      push_cast at h0; rw [(hmod s₁).2.1, hs_mod, ZMod.natCast_self] at h0; linear_combination h0
    have hlegB : legendreSym d (B : ℤ) = 1 := legendreSym_absNorm_eq_one hd8 𝔟 hndvd
    have hleg_mul : ∀ u v : ℤ, ((u : ZMod d) = (B : ZMod d) * (v : ZMod d)) → legendreSym d u = legendreSym d v := fun u v huv ↦ by
      have heq : legendreSym d u = legendreSym d ((B : ℤ) * v) := by
        dsimp only [legendreSym]; rw [show (u : ZMod d) = (((B : ℤ) * v : ℤ) : ZMod d) by push_cast; exact huv]
      rw [heq, legendreSym.mul, hlegB, one_mul]
    have ha_iff : (d : ℤ) ∣ (toShifted X.1).a ↔ (d : ℤ) ∣ X.1.a := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ha_mod, mul_eq_zero, or_iff_right hB_zmod]
    have hc_iff : (d : ℤ) ∣ (toShifted X.1).c ↔ (d : ℤ) ∣ X.1.c := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hc_mod, mul_eq_zero, or_iff_right hB_zmod]
    have hy_iff : realQuadSqrtInt d ∣ (toShifted X.1).y ↔ realQuadSqrtInt d ∣ X.1.y := by
      rw [← realQuadModD_eq_zero_iff hd hd8, ← realQuadModD_eq_zero_iff hd hd8]; change φ (toShifted X.1).y = 0 ↔ φ X.1.y = 0; rw [hy_mod, mul_eq_zero, or_iff_right hB_zmod]
    by_cases ha : (d : ℤ) ∣ X.1.a
    · have ha' := ha_iff.mpr ha
      by_cases hy : realQuadSqrtInt d ∣ X.1.y
      · have hy' := hy_iff.mpr hy
        by_cases hc : (d : ℤ) ∣ X.1.c
        · simp [kernelGenusChar, ha, ha', hy, hy', hc, hc_iff.mpr hc]
        · have hc' := mt hc_iff.mp hc; simp only [kernelGenusChar, ha, ha', hy, hy', hc, hc', not_true_eq_false, not_false_eq_true, ↓reduceIte, and_self]
          exact (hleg_mul X.1.c (toShifted X.1).c hc_mod.symm).symm
      · simp [kernelGenusChar, ha, ha', hy, mt hy_iff.mp hy]
    · simp only [kernelGenusChar, ha, mt ha_iff.mp ha, not_false_eq_true, ↓reduceIte]; exact hleg_mul _ _ (by push_cast; rw [ha_mod]; ring)
  change charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * (kernelLevelWeight 𝔫 ψ X.1.c * (kernelGenusChar d N₁' X.1 : ℂ)) =
    kernelLevelWeight 𝔫 ψ (toShifted X.1).c * (kernelGenusChar d N₁' (toShifted X.1) : ℂ)
  rw [← mul_assoc, hlev, hgen]


end Lib.HilbertGalois.Rational
