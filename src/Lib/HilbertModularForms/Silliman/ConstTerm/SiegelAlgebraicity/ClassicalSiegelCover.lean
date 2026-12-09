module

public import Lib.HilbertModularForms.Analytic.Adelic
public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.RingTheory.DedekindDomain.Different
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Classical Siegel Cover and Dual-Lattice Counting (`ClassicalSiegelCover`)

1. `classicalWeightedNorm` & `classicalWeightedNorm_slash`: slash-invariance of
   `(∏_w Im z_w)^{k/2} * ‖φ z‖` on `ℍ^F`.
2. `exists_classical_siegel_cover`: finite Siegel cover `R ⊆ GL₂⁺(F)` for any congruence subgroup
   `Γ ≤ GL₂⁺(F)` containing a principal congruence subgroup `Γ(M_cong)`.
3. `card_dual_pos_trace_le_poly`: `O((⌈B⌉ + 1)^g)` lattice-point count for
   `{b ∈ I^∨ | b = 0 ∨ b ≫ 0, Tr(b) ≤ B}`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section ClassicalSiegelCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Classical weighted norm `(∏_w Im z_w)^{k/2} * ‖φ z‖` on `ℍ^F`. -/
def classicalWeightedNorm (k : ℤ) (φ : HilbertHalfSpace F → ℂ) (z : HilbertHalfSpace F) : ℝ :=
  (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) * ‖φ z‖

omit [NumberField.IsTotallyReal F] in
lemma classicalWeightedNorm_nonneg (k : ℤ) (φ : HilbertHalfSpace F → ℂ) (z : HilbertHalfSpace F) :
    0 ≤ classicalWeightedNorm k φ z :=
  mul_nonneg (Real.rpow_nonneg (Finset.prod_pos fun w _ ↦ (z w).im_pos).le _) (norm_nonneg _)

/-- Slash-invariance of `classicalWeightedNorm` for every `γ : GL (Fin 2) F`. -/
lemma classicalWeightedNorm_slash (k : ℤ) (γ : GL (Fin 2) F)
    (φ : HilbertHalfSpace F → ℂ) (z : HilbertHalfSpace F) :
    classicalWeightedNorm k (slash k γ φ) z = classicalWeightedNorm k φ (γ • z) := by
  unfold classicalWeightedNorm slash automorphyFactor detNormFactor
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), norm_prod]
  have hprod_im : ∏ w : InfinitePlace F, ((γ • z) w).im =
      |(Algebra.norm ℚ (γ.det : F) : ℝ)| * (∏ w : InfinitePlace F, (z w).im) /
        (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^ 2 := by
    have hw (w : InfinitePlace F) : ((γ • z) w).im =
        |realEmb w (γ.det : F)| * (z w).im /
          ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ ^ 2 := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
      congr 2
      have hdet : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
        change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
          realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
        rw [RingHom.map_det]
      rw [hdet]
    simp_rw [hw, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
      ← Finset.abs_prod]
    rw [prod_realEmb_eq_norm]
  have hdet_pos : 0 < |(Algebra.norm ℚ (γ.det : F) : ℝ)| := by
    rw [abs_pos, Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero
  have him_pos : 0 < ∏ w : InfinitePlace F, (z w).im := Finset.prod_pos fun w _ ↦ (z w).im_pos
  have hden_pos : 0 < ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ :=
    Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have hpow : (∏ w : InfinitePlace F, ((γ • z) w).im) ^ ((k : ℝ) / 2) =
      |(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((k : ℝ) / 2) *
        (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) *
        ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w) ^ (-k)‖ := by
    rw [hprod_im, Real.div_rpow (mul_nonneg hdet_pos.le him_pos.le) (sq_nonneg _),
      Real.mul_rpow hdet_pos.le him_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le,
      show (2 : ℕ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, div_eq_mul_inv,
      ← Real.rpow_neg hden_pos.le, ← Int.cast_neg, Real.rpow_intCast]
    congr 1
    simp_rw [norm_zpow, Finset.prod_zpow]
  rw [hpow]; ring

/-- Finite Siegel cover of `ℍ^F` for a congruence subgroup `Γ ≤ GL₂⁺(F)` containing `Γ(M_cong)`. -/
theorem exists_classical_siegel_cover {Γ : Subgroup (GL (Fin 2) F)}
    (M_cong : (Ideal (𝓞 F))⁰)
    (hcong_le : ∀ γ : GL (Fin 2) F, γ ∈ GL2Plus F →
      diagEmb γ ∈ principalLevel F (Fin 2) M_cong.1 → γ ∈ Γ) :
    ∃ (y₀ : ℝ) (R : Finset (GL (Fin 2) F)), 0 < y₀ ∧ (∀ r ∈ R, r ∈ GL2Plus F) ∧
      ∀ z : HilbertHalfSpace F, ∃ r ∈ R, ∃ γ_Γ ∈ Γ,
        ∀ w : InfinitePlace F, y₀ ≤ (((r * γ_Γ) • z) w).im := by
  classical
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  obtain ⟨C, hC, hmink⟩ := exists_minkowski_denom_bound F
  obtain ⟨c_dir, hc_dir, hbal⟩ := exists_totallyPositiveUnit_balance F
  have hM0 : M_cong.1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M_cong.2
  obtain ⟨U, hU⟩ := exists_finset_integralGL_cover (F := F) M_cong.1 hM0
  let H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := Finset.univ.biUnion fun cl : NarrowClassGroup F ↦
    U.image fun u₀ ↦ diagGL (idealIdele (P.t cl)) (idealIdele (P.t cl))⁻¹ * integralGL F (Fin 2) u₀
  let normT : NarrowClassGroup F → ℝ :=
    fun cl ↦ (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ)
  have hnormT_pos : ∀ cl, 0 < normT cl := fun cl ↦ Rat.cast_pos.mpr <| lt_of_le_of_ne
    (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  let N₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty normT
  have hN₀_pos : 0 < N₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun cl _ ↦ hnormT_pos cl
  let d : ℕ := Fintype.card (InfinitePlace F)
  have hpow_pos : 0 < N₀ ^ 2 / C ^ d := div_pos (sq_pos_of_pos hN₀_pos) (pow_pos hC d)
  let y₀ : ℝ := c_dir * (N₀ ^ 2 / C ^ d) ^ (1 / (d : ℝ))
  have hy₀ : 0 < y₀ := mul_pos hc_dir (Real.rpow_pos_of_pos hpow_pos _)
  have hcov_H : ∀ z : HilbertHalfSpace F, ∃ γ ∈ GL2Plus F, ∃ h ∈ H,
      ∃ u ∈ principalLevel F (Fin 2) M_cong.1,
        diagEmb γ = h * u ∧ ∀ w : InfinitePlace F, y₀ ≤ ((γ • z) w).im := fun z ↦ by
    obtain ⟨c, d₀, hcd, hcd_bd⟩ := hmink z
    obtain ⟨cl, γ_sl, u_int, hγ_sl_det, ⟨α, hα_pos, hα_norm, h10, h11⟩, hdiag_sl⟩ :=
      exists_sl2_completion_of_int_pair P hcd
    have hγ_sl_pos : γ_sl ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, hγ_sl_det]; exact NumberField.isTotallyPositive_one
    let y : InfinitePlace F → ℝ := fun w ↦ ((γ_sl • z) w).im
    have hy_pos : ∀ w, 0 < y w := fun w ↦ ((γ_sl • z) w).im_pos
    have hy_lb (w : InfinitePlace F) : (realEmb w α) ^ 2 / C ≤ y w := by
      have hαw_pos : 0 < realEmb w α :=
        NumberField.isTotallyPositive_iff.mp hα_pos w (IsTotallyReal.isReal w)
      have hdenom : UpperHalfPlane.denom (toGLReal w γ_sl) (z w) =
          ((realEmb w α)⁻¹ : ℂ) * ((realEmb w (c : F) : ℂ) * (z w : ℂ) + (realEmb w (d₀ : F) : ℂ)) := by
        simp [UpperHalfPlane.denom, toGLReal, h10, h11, mul_add, mul_assoc]
      have hnsq_pos : 0 < Complex.normSq
          ((realEmb w (c : F) : ℂ) * (z w : ℂ) + (realEmb w (d₀ : F) : ℂ)) := by
        have hpos := UpperHalfPlane.normSq_denom_pos (toGLReal w γ_sl) (z w).im_ne_zero
        rw [hdenom, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal] at hpos
        exact pos_of_mul_pos_right hpos (inv_nonneg.mpr (mul_self_nonneg _))
      have him_eq : y w = (realEmb w α) ^ 2 * ((z w).im / Complex.normSq
          ((realEmb w (c : F) : ℂ) * (z w : ℂ) + (realEmb w (d₀ : F) : ℂ))) := by
        dsimp only [y]
        rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq,
          show ((toGLReal w γ_sl).det : ℝ) = 1 by
            simp [toGLReal, Matrix.GeneralLinearGroup.map_det, hγ_sl_det],
          abs_one, one_mul, hdenom, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal, ← sq]
        field_simp [hαw_pos.ne', hnsq_pos.ne']
      have hfrac : 1 / C ≤ (z w).im / Complex.normSq
          ((realEmb w (c : F) : ℂ) * (z w : ℂ) + (realEmb w (d₀ : F) : ℂ)) := by
        rw [div_le_div_iff₀ hC hnsq_pos, one_mul]; linarith [(div_le_iff₀ (z w).im_pos).mp (hcd_bd w)]
      rw [him_eq, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
    have hprod_lb : N₀ ^ 2 / C ^ d ≤ ∏ w : InfinitePlace F, y w := by
      have h1 : N₀ ≤ (Algebra.norm ℚ α : ℝ) :=
        (Finset.inf'_le normT (Finset.mem_univ cl)).trans (Rat.cast_le.mpr hα_norm)
      have h2 : N₀ ^ 2 / C ^ d ≤ (∏ w : InfinitePlace F, realEmb w α) ^ 2 / C ^ d := by
        rw [prod_realEmb_eq_norm]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hN₀_pos.le h1 2) (pow_nonneg hC.le d)
      refine h2.trans ?_
      rw [show (∏ w : InfinitePlace F, realEmb w α) ^ 2 / C ^ d =
          ∏ w : InfinitePlace F, (realEmb w α) ^ 2 / C by
        simp [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, d]]
      gcongr with w; exact hy_lb w
    obtain ⟨ε, hε, hbal_w⟩ := hbal y hy_pos
    let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
    let γ_u : GL (Fin 2) F := diagGLF εF 1
    have hγ_u_pos : γ_u ∈ GL2Plus F := by
      simpa [mem_GL2Plus_iff, γ_u, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, εF] using
        NumberField.mem_totallyPositiveIntegerUnits.mp hε
    let ε_int : (integralAdeles (𝓞 F) F)ˣ :=
      Units.map (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)).toMonoidHom ε
    let u_ε : GL (Fin 2) (integralAdeles (𝓞 F) F) := TauCeti.diagGL ![ε_int, 1]
    obtain ⟨u₀, hu₀, hk⟩ := hU (u_ε * u_int)
    let k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := integralGL F (Fin 2) (u₀⁻¹ * (u_ε * u_int))
    let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
      diagGL (idealIdele (P.t cl)) (idealIdele (P.t cl))⁻¹ * integralGL F (Fin 2) u₀
    refine ⟨γ_u * γ_sl, mul_mem hγ_u_pos hγ_sl_pos, h,
      Finset.mem_biUnion.mpr ⟨cl, Finset.mem_univ _, Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩⟩,
      k, hk, ?_, fun w ↦ ?_⟩
    · have hcomm : diagEmb γ_u * diagGL (idealIdele (P.t cl)) (idealIdele (P.t cl))⁻¹ =
          diagGL (idealIdele (P.t cl)) (idealIdele (P.t cl))⁻¹ * integralGL F (Fin 2) u_ε := by
        have halg : algebraMap F 𝔸ᶠ[𝓞 F, F] ((ε : 𝓞 F) : F) =
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (ε : 𝓞 F) :=
          (IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] (ε : 𝓞 F)).symm
        apply Units.ext; apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [diagEmb, γ_u, diagGLF, diagGL, u_ε, εF, ε_int, halg]
        exact mul_comm _ _
      have hsplit : integralGL F (Fin 2) u_ε * integralGL F (Fin 2) u_int =
          integralGL F (Fin 2) u₀ * k := by
        rw [← map_mul, ← map_mul, mul_inv_cancel_left]
      rw [map_mul, hdiag_sl, ← mul_assoc, hcomm, mul_assoc, hsplit, ← mul_assoc]
    · have him_u : ((γ_u • (γ_sl • z)) w).im = realEmb w ((ε : 𝓞 F) : F) * y w := by
        have hε_pos : 0 < realEmb w ((ε : 𝓞 F) : F) := NumberField.isTotallyPositive_iff.mp
          (NumberField.mem_totallyPositiveIntegerUnits.mp hε) w (IsTotallyReal.isReal w)
        have hdiag : toGLReal w γ_u = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom εF, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, γ_u, diagGLF]
        rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq,
          show ((toGLReal w γ_u).det : ℝ) = realEmb w ((ε : 𝓞 F) : F) by rw [hdiag]; simp [εF],
          show UpperHalfPlane.denom (toGLReal w γ_u) ((γ_sl • z) w) = 1 by
            rw [hdiag]; simp [UpperHalfPlane.denom],
          Complex.normSq_one, div_one, abs_of_pos hε_pos]
      rw [mul_smul, him_u]
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hpow_pos.le hprod_lb (by positivity)) hc_dir.le).trans (hbal_w w)
  let pH (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Prop :=
    ∃ γ ∈ GL2Plus F, ∃ u ∈ principalLevel F (Fin 2) M_cong.1, diagEmb γ = h * u
  let pick (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : GL (Fin 2) F :=
    if hp : pH h then Classical.choose hp else 1
  have hpick_pos (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : pick h ∈ GL2Plus F := by
    dsimp only [pick]; split_ifs with hp
    · exact (Classical.choose_spec hp).1
    · exact one_mem _
  let R : Finset (GL (Fin 2) F) := H.image pick
  refine ⟨y₀, R, hy₀, fun r hr ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hr; exact hpick_pos h
  · obtain ⟨γ, hγ, h, hh, u, hu, hγeq, hy⟩ := hcov_H z
    have hp : pH h := ⟨γ, hγ, u, hu, hγeq⟩
    have hspec := Classical.choose_spec hp
    let r : GL (Fin 2) F := pick h
    have hr_eq : r = Classical.choose hp := dite_eq_left hp
    have hr_pos : r ∈ GL2Plus F := hpick_pos h
    obtain ⟨u_r, hu_r, hreq⟩ := hspec.2
    rw [← hr_eq] at hreq
    refine ⟨r, Finset.mem_image_of_mem pick hh, r⁻¹ * γ, ?_, ?_⟩
    · refine hcong_le (r⁻¹ * γ) (mul_mem (inv_mem hr_pos) hγ) ?_
      rw [map_mul, map_inv, hreq, hγeq]
      simpa [mul_assoc] using mul_mem (inv_mem hu_r) hu
    · simpa [mul_assoc] using hy

/-- Lattice-point count bound: for any fractional ideal `I`, the number of `b ∈ I^∨` with
`b = 0 ∨ b ≫ 0` and `Tr(b) ≤ B` is `≤ (2 * K * (⌈B⌉ + 1) + 1) ^ Module.finrank ℚ F`. -/
lemma card_dual_pos_trace_le_poly (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (B : ℝ), 0 ≤ B →
      Nat.card {b : F // b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) ∧
        (b = 0 ∨ NumberField.IsTotallyPositive b) ∧ ∑ w : InfinitePlace F, realEmb w b ≤ B} ≤
        (2 * K * (Nat.ceil B + 1) + 1) ^ Module.finrank ℚ F := by
  classical
  let e := basisOfFractionalIdeal F I
  let K_real : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty
    fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
  let K : ℕ := Nat.ceil K_real + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : K_real ≤ (K : ℝ) := (Nat.le_ceil K_real).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨K, hK_pos, fun B hB ↦ ?_⟩
  let N : ℕ := K * (Nat.ceil B + 1)
  let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let Box : Type _ := ι → Finset.Icc (-(N : ℤ)) (N : ℤ)
  let S := {b : F // b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) ∧
    (b = 0 ∨ NumberField.IsTotallyPositive b) ∧ ∑ w : InfinitePlace F, realEmb w b ≤ B}
  have hcoord (b : S) (j : ι) : dualEquiv I ⟨b.1, b.2.1⟩ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    have hnn (w : InfinitePlace F) : 0 ≤ realEmb w b.1 :=
      b.2.2.1.elim (fun h ↦ by simp [h]) fun hp ↦
        (NumberField.isTotallyPositive_iff.mp hp w (IsTotallyReal.isReal w)).le
    have htr : ((dualEquiv I ⟨b.1, b.2.1⟩ j : ℤ) : ℝ) =
        ∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) := by
      exact_mod_cast (show ((dualEquiv I ⟨b.1, b.2.1⟩ j : ℤ) : ℂ) =
          ((∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) : ℝ) : ℂ) by
        rw [← Rat.cast_intCast, dualEquiv_apply I ⟨b.1, b.2.1⟩ j, trace_eq_sum_realEmb,
          Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
    have habs : |(dualEquiv I ⟨b.1, b.2.1⟩ j : ℝ)| ≤ (N : ℝ) := by
      calc |(dualEquiv I ⟨b.1, b.2.1⟩ j : ℝ)|
          = |∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j)| := by rw [htr]
        _ ≤ ∑ w : InfinitePlace F, |realEmb w b.1 * realEmb w (e j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w : InfinitePlace F, realEmb w b.1 * |realEmb w (e j)| :=
            Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hnn w)]
        _ ≤ ∑ w : InfinitePlace F, realEmb w b.1 * K_real := by
            refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn w)
            refine (Finset.single_le_sum (f := fun i ↦ |realEmb w (e i)|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans ?_
            exact (Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ i, |realEmb w (e i)|)
              (Finset.mem_univ w)).trans (le_max_right _ _)
        _ = (∑ w : InfinitePlace F, realEmb w b.1) * K_real := (Finset.sum_mul _ _ _).symm
        _ ≤ B * K_real := mul_le_mul_of_nonneg_right b.2.2.2 (by positivity)
        _ ≤ (Nat.ceil B + 1 : ℝ) * (K : ℝ) :=
            mul_le_mul ((Nat.le_ceil B).trans (by linarith)) hK_ge (by positivity) (by positivity)
        _ = (N : ℝ) := by dsimp only [N]; push_cast; ring
    have hle := abs_le.mp (show |(dualEquiv I ⟨b.1, b.2.1⟩ j : ℤ)| ≤ (N : ℤ) by exact_mod_cast habs)
    exact Finset.mem_Icc.mpr hle
  let φ : S → Box := fun b j ↦ ⟨dualEquiv I ⟨b.1, b.2.1⟩ j, hcoord b j⟩
  have hφ_inj : Function.Injective φ := fun b₁ b₂ h ↦ Subtype.ext <| by
    have heq : dualEquiv I ⟨b₁.1, b₁.2.1⟩ = dualEquiv I ⟨b₂.1, b₂.2.1⟩ :=
      funext fun j ↦ congrArg Subtype.val (congrFun h j)
    exact congrArg (fun x : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦ x.1)
      ((dualEquiv I).injective heq)
  have hcard_le : Nat.card S ≤ Fintype.card Box := by
    have _ : Finite S := Finite.of_injective φ hφ_inj
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective φ hφ_inj
  have hbox_card : Fintype.card Box = (2 * N + 1) ^ Module.finrank ℚ F := by
    rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc,
      show Fintype.card ι = Module.finrank ℚ F from (Module.finrank_eq_card_basis e).symm]
    congr 1; omega
  exact hcard_le.trans_eq (by simpa [N, mul_assoc] using hbox_card)

end ClassicalSiegelCover

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
