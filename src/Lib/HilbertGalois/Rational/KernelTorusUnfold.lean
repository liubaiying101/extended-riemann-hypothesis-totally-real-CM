module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
public import Lib.HilbertGalois.Rational.KernelFourierDefs
public import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelKloostermanCoprime
import Lib.HilbertGalois.Rational.KernelOmegaMAutomorphy
import Lib.HilbertGalois.Rational.KernelPolyProps
import Lib.HilbertGalois.Rational.KernelZeroFourier
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertGalois.Rational.ResidueIntegral
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Torus unfolding of the `a > 0` sub-sum `ω_m^{(+)}(z)`

* `integral_basisEmbRealEquiv_periodIdeal_one`: change of variables from `basisOfFractionalIdeal`
  coordinates on `periodIdeal P' 1 = 𝔡⁻¹` to `ℝ²` with Jacobian `1 / covol(𝔡⁻¹) = √d`.
* `fourierCoeff_kernelOmegaMPos`: unfolding `y = y₀ + N a₁ w'` (`β = -w / √d ∈ 𝔡⁻¹`) turns
  `fourierCoeff (periodIdeal P' 1) (kernelOmegaMPos d k 𝔫 ψ m) ν` into
  `∑' a : ℕ, √d · kernelKloosterman(m, a + 1, ν) · kernelArchIntegral(...)`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Module NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private abbrev yCoord (d : ℕ) (hd8 : d % 8 = 1) (u B : ℤ) : 𝓞 (realQuadField d) :=
  (u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8

private lemma int_mod_div (u : ℤ) {M : ℤ} (hM : 0 < M) : ((u % M).toNat : ℤ) + M * (u / M) = u := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg u hM.ne'), add_comm, Int.mul_ediv_add_emod]

private lemma periodIdeal_one_eq {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) :
    (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) = FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (realQuadSqrtMem d)⁻¹ := by
  rw [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, ht1, Units.val_one, inv_one, one_mul, realQuad_dual_one_eq hd hd8]

private lemma abs_det_basisEmb_periodIdeal_one {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (eι : Fin 2 ≃ Free.ChooseBasisIndex ℤ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)))
    (eW : Fin 2 ≃ InfinitePlace (realQuadField d)) (heW0 : eW 0 = realQuadPosPlace d) (heW1 : eW 1 = realQuadNegPlace d) :
    |(Matrix.of fun i j : Fin 2 ↦ realEmb (eW i) (basisOfFractionalIdeal (realQuadField d) (periodIdeal P' 1) (eι j))).det| = (Real.sqrt d)⁻¹ := by
  let I := periodIdeal P' 1; let bI := basisOfFractionalIdeal (realQuadField d) I
  let b₀ : Fin 2 → realQuadField d := ![(realQuadSqrtMem d)⁻¹, (realQuadOmega d hd8 : realQuadField d) * (realQuadSqrtMem d)⁻¹]; have hI_eq := periodIdeal_one_eq hd hd8 P' ht1
  have hbI_span : ∀ j : Fin 2, ∃ c : Fin 2 → ℤ, bI (eι j) = ∑ k : Fin 2, (c k : realQuadField d) * b₀ k := fun j ↦ by
    have hmem : bI (eι j) ∈ FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (realQuadSqrtMem d)⁻¹ :=
      hI_eq ▸ (mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)).mp (Submodule.subset_span ⟨eι j, rfl⟩)
    rw [FractionalIdeal.mem_spanSingleton] at hmem; obtain ⟨r, hr⟩ := hmem; obtain ⟨⟨u, B⟩, hr_eq, -⟩ := exists_unique_int_omega hd hd8 r
    have hr' : (r : realQuadField d) = (u : realQuadField d) + (B : realQuadField d) * realQuadOmega d hd8 := (by simpa using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) hr_eq)
    refine ⟨![u, B], ?_⟩; rw [← hr, Algebra.smul_def]; change (r : realQuadField d) * _ = _; rw [hr', Fin.sum_univ_two]; simp [b₀]; ring
  have hb₀_mem : ∀ k : Fin 2, b₀ k ∈ (I : Set (realQuadField d)) := fun k ↦ by
    change b₀ k ∈ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)); rw [hI_eq, FractionalIdeal.mem_spanSingleton]
    fin_cases k; exact ⟨1, by simp [b₀, Algebra.smul_def]⟩; exact ⟨realQuadOmega d hd8, rfl⟩
  have hb₀_span : ∀ k : Fin 2, ∃ d' : Fin 2 → ℤ, b₀ k = ∑ j : Fin 2, (d' j : realQuadField d) * bI (eι j) := fun k ↦ by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ((mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)).mpr (hb₀_mem k))
    refine ⟨fun j ↦ c (eι j), ?_⟩; rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), ← eι.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by simp [bI, ← Int.cast_smul_eq_zsmul (realQuadField d)]
  choose P hP using hbI_span; choose Q hQ using hb₀_span; let Pm : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun k j ↦ P j k; let Qm : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun j k ↦ Q k j
  have hQP : Qm * Pm = 1 := by
    ext j' j
    have hrep : bI (eι j) = ∑ i : Fin 2, (((Qm * Pm) i j : ℤ) : ℚ) • bI (eι i) := by
      calc bI (eι j) = ∑ k, (Pm k j : realQuadField d) * b₀ k := hP j
        _ = ∑ k, (Pm k j : realQuadField d) * ∑ i, (Qm i k : realQuadField d) * bI (eι i) := Finset.sum_congr rfl fun k _ ↦ by rw [hQ k]; rfl
        _ = ∑ i, (((Qm * Pm) i j : ℤ) : ℚ) • bI (eι i) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mul_apply, Qm, Pm, Matrix.of_apply, Int.cast_sum, Int.cast_mul, Algebra.smul_def, eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    let b' := bI.reindex eι.symm; have hcoeff := congrArg (fun x : realQuadField d ↦ Finsupp.lapply (R := ℚ) j' (b'.repr x)) hrep
    simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul, show ∀ i, bI (eι i) = b' i from fun i ↦ by simp [b'], b'.repr_self_apply, mul_ite, mul_one, mul_zero] at hcoeff
    exact Int.cast_injective (α := ℚ) (by simpa [Matrix.one_apply, eq_comm] using hcoeff.symm)
  have hP_det : |(Pm.map (Int.cast : ℤ → ℝ)).det| = 1 := by
    have h1 : Qm.det * Pm.det = 1 := (by simpa [Matrix.det_mul] using congrArg Matrix.det hQP); rw [show Pm.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix Pm from rfl, ← RingHom.map_det]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> simp [hp]
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ realEmb (eW i) (b₀ k)
  have hM_eq : (Matrix.of fun i j : Fin 2 ↦ realEmb (eW i) (bI (eι j))) = M₀ * Pm.map (Int.cast : ℤ → ℝ) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, M₀, Pm, Matrix.map_apply, hP j, map_sum, map_mul, map_intCast]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  obtain ⟨hp_s, hn_s⟩ := realEmb_pos_neg_sqrt hd; have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)
  have hM₀_det : M₀.det = (Real.sqrt d)⁻¹ := by
    have hw1 : realEmb (realQuadPosPlace d) (realQuadOmega d hd8 : realQuadField d) = (1 + Real.sqrt d) / 2 := (by change realEmb (realQuadPosPlace d) ((1 + realQuadSqrtMem d) / 2) = _; simp [map_div₀, map_add, map_one, map_ofNat, hp_s])
    have hw2 : realEmb (realQuadNegPlace d) (realQuadOmega d hd8 : realQuadField d) = (1 - Real.sqrt d) / 2 := (by change realEmb (realQuadNegPlace d) ((1 + realQuadSqrtMem d) / 2) = _; simp [map_div₀, map_add, map_one, map_ofNat, hn_s]; ring)
    rw [Matrix.det_fin_two]; simp only [M₀, Matrix.of_apply, heW0, heW1, b₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_inv₀, hp_s, hn_s, hw1, hw2]
    have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d); field_simp [hsqrt_pos.ne']; ring
  rw [hM_eq, Matrix.det_mul, abs_mul, hP_det, mul_one, hM₀_det, abs_of_pos (inv_pos.mpr hsqrt_pos)]

private lemma integrable_and_integral_basisEmb {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) {f : (InfinitePlace (realQuadField d) → ℝ) → ℂ}
    (hf : Integrable (fun p : ℝ × ℝ ↦ f (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2))) :
    Integrable (fun t : Free.ChooseBasisIndex ℤ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ ↦ f (basisEmbRealEquiv (periodIdeal P' 1) t)) ∧
    ∫ t : Free.ChooseBasisIndex ℤ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ, f (basisEmbRealEquiv (periodIdeal P' 1) t) =
      (Real.sqrt d : ℂ) * ∫ x₁ : ℝ, ∫ x₂ : ℝ, f (fun w ↦ if w = realQuadPosPlace d then x₁ else x₂) := by
  let I := periodIdeal P' 1; let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)); obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
  have hcard : Fintype.card ι = 2 := (by rw [card_chooseBasis_eq_card_infinitePlace I, ← Finset.card_univ (α := InfinitePlace (realQuadField d)), huniv, Finset.card_pair hne]); let eι : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let eW : Fin 2 ≃ InfinitePlace (realQuadField d) :=
    { toFun := fun i ↦ if i = 0 then realQuadPosPlace d else realQuadNegPlace d, invFun := fun w ↦ if w = realQuadPosPlace d then 0 else 1,
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm], right_inv := fun w ↦ by have hw : w = realQuadPosPlace d ∨ w = realQuadNegPlace d := (by simpa [huniv] using Finset.mem_univ w); rcases hw with rfl | rfl <;> simp [hne.symm] }
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ realEmb (eW i) (basisOfFractionalIdeal (realQuadField d) I (eι j)); have hM_abs : |M.det| = (Real.sqrt d)⁻¹ := abs_det_basisEmb_periodIdeal_one hd hd8 P' ht1 eι eW rfl rfl
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos); have hM_det : M.det ≠ 0 := fun h ↦ by rw [h, abs_zero] at hM_abs; exact (inv_pos.mpr hsqrt_pos).ne' hM_abs.symm
  let g : (Fin 2 → ℝ) → ℂ := fun p ↦ f (fun w ↦ if w = realQuadPosPlace d then p 0 else p 1); have hg_int : Integrable g := ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).mpr hf; let Φ := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) eι
  have hcomp_eq : (fun u : Fin 2 → ℝ ↦ f (basisEmbRealEquiv I (Φ u))) = fun u ↦ g (Matrix.toLin' M u) := by
    ext u; dsimp only [g]; congr 1; ext w
    have hlin : ∀ i : Fin 2, (Matrix.toLin' M u) i = basisEmbRealEquiv I (Φ u) (eW i) := fun i ↦ by rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, basisEmbRealEquiv_apply, ← eι.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by simp [M, Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, mul_comm]
    have hw : w = realQuadPosPlace d ∨ w = realQuadNegPlace d := (by simpa [huniv] using Finset.mem_univ w); rcases hw with rfl | rfl <;> simp [hne.symm, hlin 0, hlin 1] <;> rfl
  have hME : MeasurableEmbedding (Matrix.toLin' M) := ((Matrix.toLin' M).equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hM_det)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hgM_int : Integrable (fun u : Fin 2 → ℝ ↦ g (Matrix.toLin' M u)) := (by rw [show (fun u ↦ g (Matrix.toLin' M u)) = g ∘ Matrix.toLin' M from rfl, ← hME.integrable_map_iff, Real.map_matrix_volume_pi_eq_smul_volume_pi hM_det]; exact hg_int.smul_measure ENNReal.ofReal_lt_top.ne)
  refine ⟨?_, ?_⟩
  · rw [← (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) eι).integrable_comp_emb Φ.measurableEmbedding]; change Integrable (fun u : Fin 2 → ℝ ↦ f (basisEmbRealEquiv I (Φ u))); rwa [hcomp_eq]
  · have hRHS : ∫ x₁ : ℝ, ∫ x₂ : ℝ, f (fun w ↦ if w = realQuadPosPlace d then x₁ else x₂) = ∫ p : Fin 2 → ℝ, g p := (by rw [← integral_prod _ hf, show (volume.prod volume : Measure (ℝ × ℝ)) = volume from rfl, ← (volume_preserving_finTwoArrow ℝ).integral_comp' (g := fun p : ℝ × ℝ ↦ f (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2))]; rfl)
    have hLHS : ∫ t : ι → ℝ, f (basisEmbRealEquiv I t) = ∫ u : Fin 2 → ℝ, g (Matrix.toLin' M u) := (by rw [← (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) eι).integral_comp']; exact integral_congr_ae (ae_of_all _ fun u ↦ congrFun hcomp_eq u))
    rw [hLHS, hRHS, ← hME.integral_map g, Real.map_matrix_volume_pi_eq_smul_volume_pi hM_det, integral_smul_measure, abs_inv, hM_abs, inv_inv, ENNReal.toReal_ofReal hsqrt_pos.le, Complex.real_smul]

/-- Change of variables from `basisOfFractionalIdeal (periodIdeal P' 1)` coordinates to `ℝ²`
with Jacobian `1 / covol(𝔡⁻¹) = √d` (`P'.t 1 = 1`). -/
theorem integral_basisEmbRealEquiv_periodIdeal_one {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {f : (InfinitePlace (realQuadField d) → ℝ) → ℂ}
    (hf : Integrable (fun p : ℝ × ℝ ↦
      f (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2))) :
    ∫ t : Free.ChooseBasisIndex ℤ
        (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ,
        f (basisEmbRealEquiv (periodIdeal P' 1) t) =
      (Real.sqrt d : ℂ) *
        ∫ x₁ : ℝ, ∫ x₂ : ℝ, f (fun w ↦ if w = realQuadPosPlace d then x₁ else x₂) :=
  (integrable_and_integral_basisEmb Fact.out hd8 P' ht1 hf).2

private lemma integral_add_tsum_unitCube {ι : Type*} [Fintype ι] [DecidableEq ι] {h : (ι → ℝ) → ℂ} (hh : Integrable h) (t₀ : ι → ℝ) :
    (∑' n : ι → ℤ, ∫ t in Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1), h (t + t₀ + fun i ↦ (n i : ℝ))) = ∫ t : ι → ℝ, h t := by
  let D : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1; let S : (ι → ℤ) → Set (ι → ℝ) := fun n ↦ Set.pi Set.univ fun i ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun m n hmn ↦ Set.disjoint_left.mpr fun x hm hn ↦ hmn <| funext fun i ↦ (Int.floor_eq_iff.mpr (hm i (Set.mem_univ i))).symm.trans (Int.floor_eq_iff.mpr (hn i (Set.mem_univ i)))
  have hSuniv : ⋃ n : ι → ℤ, S n = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨fun i ↦ ⌊x i⌋, fun i _ ↦ ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩
  have hS_eq : ∀ n : ι → ℤ, ∫ t in S n, h (t + t₀) = ∫ t in Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1), h (t + t₀ + fun i ↦ (n i : ℝ)) := fun n ↦ by
    let a : ι → ℝ := fun i ↦ (n i : ℝ)
    have him : (fun t ↦ t + a) '' D = S n := (by ext x; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico, S, D]; exact ⟨fun ⟨t, ht, htx⟩ i ↦ by rw [← htx]; exact ⟨by simp [a]; linarith [ht i], by simp [a]; linarith [ht i]⟩, fun hx ↦ ⟨x - a, fun i ↦ ⟨by simp [a]; linarith [hx i], by simp [a]; linarith [hx i]⟩, sub_add_cancel x a⟩⟩)
    rw [← him, (measurePreserving_add_right volume a).setIntegral_image_emb (measurableEmbedding_addRight a) _ D]
    exact (setIntegral_congr_set (by rw [volume_pi]; exact Measure.pi_Ico_ae_eq_pi_Icc : D =ᵐ[volume] Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1)).trans (setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ by dsimp [a]; ring_nf)
  simp_rw [← hS_eq]; rw [← integral_iUnion (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) hSdisj (by rw [hSuniv]; exact (hh.comp_add_right t₀).integrableOn), hSuniv, setIntegral_univ]; exact integral_add_right_eq_self h t₀

private lemma realQuadNorm_add_mul {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (y₀ w' : 𝓞 (realQuadField d)) (M : ℤ) :
    realQuadNorm d (y₀ + (M : 𝓞 (realQuadField d)) * w') = realQuadNorm d y₀ + M * realQuadTrace d (y₀ * realQuadConj d w') + M ^ 2 * realQuadNorm d w' := by
  apply Int.cast_injective (α := 𝓞 (realQuadField d)); rw [← realQuadConj_mul_self hd hd8, map_add, map_mul, map_intCast]
  have htr : (realQuadTrace d (y₀ * realQuadConj d w') : 𝓞 (realQuadField d)) = y₀ * realQuadConj d w' + realQuadConj d y₀ * w' := (by rw [← realQuadConj_add_self hd hd8, map_mul, realQuadConj_involutive hd]); push_cast; rw [htr, ← realQuadConj_mul_self hd hd8 y₀, ← realQuadConj_mul_self hd hd8 w']; ring

private lemma kernelWeight_shift_M {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {m a₁ : ℕ} (ha₁ : 1 ≤ a₁) (y₀ w' : 𝓞 (realQuadField d)) (hdvd : ((kernelCofactor 𝔫 ψ * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) :
    let y := y₀ + ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : 𝓞 (realQuadField d)) * w'
    kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), y, -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((kernelCofactor 𝔫 ψ * a₁ : ℕ) : ℤ))⟩ =
      kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), y₀, -((realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) / ((kernelCofactor 𝔫 ψ * a₁ : ℕ) : ℤ))⟩ := by
  have hd : d.Prime := Fact.out; obtain ⟨hN, _, hN₁', _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ; let N₁' := kernelCofactor 𝔫 ψ; let y := y₀ + ((N * a₁ : ℕ) : 𝓞 (realQuadField d)) * w'; let D : ℤ := ((N₁' * a₁ : ℕ) : ℤ)
  have hD_pos : 0 < D := Int.natCast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hN₁') ha₁); have hM_eq : ((N * a₁ : ℕ) : ℤ) = (f' : ℤ) * D := (by dsimp [N, f', N₁', D]; rw [← hN]; push_cast; ring)
  have hy_norm : realQuadNorm d y = realQuadNorm d y₀ + (f' : ℤ) * D * realQuadTrace d (y₀ * realQuadConj d w') + ((f' : ℤ) * D) ^ 2 * realQuadNorm d w' := (by rw [show y = y₀ + (((f' : ℤ) * D : ℤ) : 𝓞 (realQuadField d)) * w' by dsimp only [y]; rw [← Int.cast_natCast (N * a₁), hM_eq], realQuadNorm_add_mul hd hd8])
  have hdvd_y : D ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) := (by rw [show realQuadNorm d y + (d : ℤ) * (m : ℤ) = (realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) + D * ((f' : ℤ) * realQuadTrace d (y₀ * realQuadConj d w') + (f' : ℤ) ^ 2 * D * realQuadNorm d w') by rw [hy_norm]; ring]; exact hdvd.add (dvd_mul_right D _))
  let c₀ := -((realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) / D); let c := -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / D)
  have hc_sub : c - c₀ = -((f' : ℤ) * realQuadTrace d (y₀ * realQuadConj d w') + (f' : ℤ) ^ 2 * D * realQuadNorm d w') := (by apply mul_left_cancel₀ hD_pos.ne'; dsimp only [c, c₀]; rw [mul_sub, mul_neg, mul_neg, Int.mul_ediv_cancel' hdvd, Int.mul_ediv_cancel' hdvd_y, hy_norm]; ring)
  have hlev : kernelLevelWeight 𝔫 ψ c = kernelLevelWeight 𝔫 ψ c₀ := (by have h := kernelLevelWeight_congr_mul 𝔫 ψ isCoprime_one_left (c := c₀) (c' := c) (by rw [one_mul, hc_sub, dvd_neg]; exact ⟨realQuadTrace d (y₀ * realQuadConj d w') + (f' : ℤ) * D * realQuadNorm d w', by dsimp [f']; ring⟩); rwa [Int.cast_one, map_one, map_one, one_mul] at h)
  have hgen : kernelGenusChar d N₁' ⟨(a₁ : ℤ), y, c⟩ = kernelGenusChar d N₁' ⟨(a₁ : ℤ), y₀, c₀⟩ := by
    unfold kernelGenusChar; dsimp only; by_cases hda : (d : ℤ) ∣ (a₁ : ℤ)
    · simp only [hda, ↓reduceIte, not_true_eq_false]
      have hsq_d : realQuadSqrtInt d ∣ ((N * a₁ : ℕ) : 𝓞 (realQuadField d)) := (by obtain ⟨k, hk⟩ := hda; have hsq : realQuadSqrtInt d ^ 2 = (d : 𝓞 (realQuadField d)) := Subtype.ext (Subtype.ext (realQuadSqrt_sq d)); exact dvd_trans ⟨realQuadSqrtInt d, by rw [← sq, hsq]⟩ ⟨(N : 𝓞 (realQuadField d)) * (k : 𝓞 (realQuadField d)), by exact_mod_cast (by rw [hk]; ring : (N * a₁ : ℤ) = d * (N * k))⟩)
      have hdvd_y_iff : realQuadSqrtInt d ∣ y ↔ realQuadSqrtInt d ∣ y₀ := ⟨fun h ↦ by simpa [y] using dvd_sub h (dvd_mul_of_dvd_left hsq_d w'), fun h ↦ dvd_add h (dvd_mul_of_dvd_left hsq_d w')⟩
      by_cases hy₀ : realQuadSqrtInt d ∣ y₀
      · have hmod0 : realQuadModD hd hd8 y₀ = 0 := (realQuadModD_eq_zero_iff hd hd8 y₀).mpr hy₀
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (by rw [(realQuadModD_conj_norm_trace hd hd8 (y₀ * realQuadConj d w')).2.2, map_mul, hmod0, zero_mul, mul_zero])
        have hc_d : (d : ℤ) ∣ c - c₀ := (by rw [hc_sub, dvd_neg]; exact dvd_add (dvd_mul_of_dvd_right ⟨t, ht⟩ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa [D] using dvd_mul_of_dvd_right hda (N₁' : ℤ)) _) _))
        have hc_zmod : (c : ZMod d) = (c₀ : ZMod d) := (ZMod.intCast_eq_intCast_iff_dvd_sub c c₀ d).mpr (dvd_sub_comm.mp hc_d)
        have hcd_iff : (d : ℤ) ∣ c ↔ (d : ℤ) ∣ c₀ := (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hc_zmod]); simp only [hdvd_y_iff, hy₀, hcd_iff, true_and, legendreSym, hc_zmod]
      · simp [hdvd_y_iff, hy₀]
    · simp [hda]
  simp only [kernelWeight]; rw [hlev, hgen]

private def posFiberAtEquiv {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (m a : ℕ) :
    ({ p : Finset.range (Ideal.absNorm 𝔫.1 * (a + 1)) × Finset.range (Ideal.absNorm 𝔫.1 * (a + 1)) // ((kernelCofactor 𝔫 ψ * (a + 1) : ℕ) : ℤ) ∣ realQuadNorm d (yCoord d hd8 p.1.1 p.2.1) + (d : ℤ) * (m : ℤ) } × 𝓞 (realQuadField d)) ≃ { X : kernelFiber d 𝔫 ψ m // X.1.a = (a + 1 : ℤ) } :=
  let N := Ideal.absNorm 𝔫.1; let N₁' := kernelCofactor 𝔫 ψ; let M := N * (a + 1); let D : ℤ := ((N₁' * (a + 1) : ℕ) : ℤ)
  have hM_pos : 0 < (M : ℤ) := Int.natCast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)) (Nat.succ_pos a))
  have hMD : D ∣ (M : ℤ) := ⟨(kernelModulus 𝔫 ψ : ℤ), by dsimp [D, M, N, N₁']; rw [← (kernelModulus_mul_cofactor 𝔫 ψ).1]; push_cast; ring⟩
  { toFun := fun ⟨⟨⟨⟨p, _⟩, ⟨q, _⟩⟩, hdvd⟩, w'⟩ ↦
      let y₀ := yCoord d hd8 p q; let y := y₀ + ((M : ℕ) : 𝓞 (realQuadField d)) * w'
      have hdvd_y : D ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) := (by have hn := realQuadNorm_add_mul hd hd8 y₀ w' (M : ℤ); have hy' : y = y₀ + ((M : ℤ) : 𝓞 (realQuadField d)) * w' := (by simp [y]); rw [show realQuadNorm d y + (d : ℤ) * (m : ℤ) = (realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) + (M : ℤ) * (realQuadTrace d (y₀ * realQuadConj d w') + (M : ℤ) * realQuadNorm d w') by rw [← hy'] at hn; rw [hn]; ring]; exact hdvd.add (dvd_trans hMD (dvd_mul_right (M : ℤ) _)))
      ⟨⟨⟨((a + 1 : ℕ) : ℤ), y, -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / D)⟩, by dsimp only [kernelQuadLat]; have hD_eq : (N₁' : ℤ) * ((a + 1 : ℕ) : ℤ) = D := (Int.natCast_mul N₁' (a + 1)).symm; have hcD : D * (-((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / D)) = -(realQuadNorm d y + (d : ℤ) * (m : ℤ)) := (by rw [mul_neg, Int.mul_ediv_cancel' hdvd_y]); rw [hD_eq]; linarith⟩, rfl⟩
    invFun := fun X ↦
      let u := (exists_unique_int_omega hd hd8 X.1.1.y).choose.1; let B := (exists_unique_int_omega hd hd8 X.1.1.y).choose.2; have hspec : X.1.1.y = yCoord d hd8 u B := (exists_unique_int_omega hd hd8 X.1.1.y).choose_spec.1
      let p := (u % (M : ℤ)).toNat; let q := (B % (M : ℤ)).toNat; have hp_lt : p < M := (Int.toNat_lt (Int.emod_nonneg u hM_pos.ne')).mpr (Int.emod_lt_of_pos u hM_pos); have hq_lt : q < M := (Int.toNat_lt (Int.emod_nonneg B hM_pos.ne')).mpr (Int.emod_lt_of_pos B hM_pos)
      let y₀ := yCoord d hd8 p q; let w' := yCoord d hd8 (u / (M : ℤ)) (B / (M : ℤ))
      have hy_eq : X.1.1.y = y₀ + ((M : ℤ) : 𝓞 (realQuadField d)) * w' := (by (conv_lhs => rw [hspec, ← int_mod_div u hM_pos, ← int_mod_div B hM_pos]); dsimp only [y₀, w', yCoord]; push_cast; ring)
      have hdvd_y : D ∣ realQuadNorm d X.1.1.y + (d : ℤ) * (m : ℤ) := ⟨-X.1.1.c, by have h2 := X.1.2; dsimp only [kernelQuadLat] at h2; rw [X.2] at h2; dsimp [D]; linarith⟩
      have hdvd₀ : D ∣ realQuadNorm d y₀ + (d : ℤ) * (m : ℤ) := (by have hn := realQuadNorm_add_mul hd hd8 y₀ w' (M : ℤ); rw [hy_eq, hn] at hdvd_y; obtain ⟨k, hk⟩ := hMD; rw [show realQuadNorm d y₀ + (M : ℤ) * realQuadTrace d (y₀ * realQuadConj d w') + (M : ℤ) ^ 2 * realQuadNorm d w' + (d : ℤ) * (m : ℤ) = (realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) + D * (k * realQuadTrace d (y₀ * realQuadConj d w') + k ^ 2 * D * realQuadNorm d w') by rw [hk]; ring] at hdvd_y; exact (dvd_add_left (dvd_mul_right D _)).mp hdvd_y)
      ⟨⟨⟨⟨p, Finset.mem_range.mpr hp_lt⟩, ⟨q, Finset.mem_range.mpr hq_lt⟩⟩, hdvd₀⟩, w'⟩
    left_inv := fun ⟨⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, _⟩, w'⟩ ↦ by
      obtain ⟨⟨u₁, B₁⟩, hw'_eq, -⟩ := exists_unique_int_omega hd hd8 w'; dsimp only at hw'_eq
      have hy_rep : yCoord d hd8 p q + ((M : ℕ) : 𝓞 (realQuadField d)) * w' = yCoord d hd8 ((p : ℤ) + (M : ℤ) * u₁) ((q : ℤ) + (M : ℤ) * B₁) := (by rw [hw'_eq]; dsimp only [yCoord]; push_cast; ring)
      have hpair := (exists_unique_int_omega hd hd8 (yCoord d hd8 p q + ((M : ℕ) : 𝓞 (realQuadField d)) * w')).choose_spec.2 ((p : ℤ) + (M : ℤ) * u₁, (q : ℤ) + (M : ℤ) * B₁) hy_rep
      have hp_c := congrArg Prod.fst hpair.symm; have hq_c := congrArg Prod.snd hpair.symm; dsimp only at hp_c hq_c; have hp_lt : (p : ℤ) < M := (by exact_mod_cast Finset.mem_range.mp hp); have hq_lt : (q : ℤ) < M := (by exact_mod_cast Finset.mem_range.mp hq)
      dsimp only; refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))) ?_
      · dsimp only; rw [hp_c, add_comm, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg p) hp_lt]; exact Int.toNat_natCast p
      · dsimp only; rw [hq_c, add_comm, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg q) hq_lt]; exact Int.toNat_natCast q
      · dsimp only [yCoord]; rw [hp_c, hq_c, add_comm (p : ℤ), Int.mul_add_ediv_left _ _ hM_pos.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg p) hp_lt, add_zero, add_comm (q : ℤ), Int.mul_add_ediv_left _ _ hM_pos.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg q) hq_lt, add_zero, ← hw'_eq]
    right_inv := fun X ↦ by
      let u := (exists_unique_int_omega hd hd8 X.1.1.y).choose.1; let B := (exists_unique_int_omega hd hd8 X.1.1.y).choose.2; have hspec : X.1.1.y = yCoord d hd8 u B := (exists_unique_int_omega hd hd8 X.1.1.y).choose_spec.1
      have hy : yCoord d hd8 ((u % (M : ℤ)).toNat) ((B % (M : ℤ)).toNat) + ((M : ℕ) : 𝓞 (realQuadField d)) * yCoord d hd8 (u / (M : ℤ)) (B / (M : ℤ)) = X.1.1.y := (by (conv_rhs => rw [hspec, ← int_mod_div u hM_pos, ← int_mod_div B hM_pos]); dsimp only [yCoord]; push_cast; ring)
      have hc : -((realQuadNorm d X.1.1.y + (d : ℤ) * (m : ℤ)) / D) = X.1.1.c := (by have h2 := X.1.2; dsimp only [kernelQuadLat] at h2; rw [X.2] at h2; have hD_ne : D ≠ 0 := (by dsimp [D]; exact_mod_cast (mul_ne_zero (kernelModulus_mul_cofactor 𝔫 ψ).2.2.1 (Nat.succ_ne_zero a))); rw [show realQuadNorm d X.1.1.y + (d : ℤ) * (m : ℤ) = D * (-X.1.1.c) by dsimp [D]; linarith, Int.mul_ediv_cancel_left _ hD_ne, neg_neg])
      apply Subtype.ext; apply Subtype.ext; dsimp only; ext; exacts [X.2.symm, by exact_mod_cast hy, by rw [hy]; exact hc] }

private lemma beta_sum_eq {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) (w' : 𝓞 (realQuadField d)) :
    ∃ n : Free.ChooseBasisIndex ℤ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ,
      ∑ i, (n i : realQuadField d) * basisOfFractionalIdeal (realQuadField d) (periodIdeal P' 1) i = -(realQuadConj d w' : realQuadField d) * (realQuadSqrtMem d)⁻¹ := by
  have hmem : -(realQuadConj d w' : realQuadField d) * (realQuadSqrtMem d)⁻¹ ∈ (periodIdeal P' 1 : Set (realQuadField d)) := (by change -(realQuadConj d w' : realQuadField d) * (realQuadSqrtMem d)⁻¹ ∈ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)); rw [periodIdeal_one_eq hd hd8 P' ht1, FractionalIdeal.mem_spanSingleton]; exact ⟨-realQuadConj d w', by simp [Algebra.smul_def]⟩)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ((mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := periodIdeal P' 1)).mpr hmem)
  refine ⟨fun i ↦ c i, ?_⟩; rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; exact Finset.sum_congr rfl fun i _ ↦ by simp [← Int.cast_smul_eq_zsmul (realQuadField d)]

private def betaPeriodEquiv {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) :
    𝓞 (realQuadField d) ≃ (Free.ChooseBasisIndex ℤ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ) :=
  let I := periodIdeal P' 1; let bI := basisOfFractionalIdeal (realQuadField d) I
  have hs_ne : realQuadSqrtMem d ≠ 0 := fun h0 ↦ hd.ne_zero (Nat.cast_injective (R := realQuadField d) (by rw [← (Subtype.ext (realQuadSqrt_sq d) : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d)), h0, zero_pow two_ne_zero, Nat.cast_zero]))
  have hn_mem : ∀ n : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ, ∃ r : 𝓞 (realQuadField d), (r : realQuadField d) * (realQuadSqrtMem d)⁻¹ = ∑ i, (n i : realQuadField d) * bI i := fun n ↦ by
    have hmem : (∑ i, (n i : realQuadField d) * bI i) ∈ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := (by change (∑ i, (n i : realQuadField d) * bI i) ∈ (I : Set (realQuadField d)); rw [← mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)]; exact Submodule.sum_mem (Submodule.span ℤ (Set.range bI)) fun i _ ↦ by simpa [← Int.cast_smul_eq_zsmul (realQuadField d)] using Submodule.smul_mem (Submodule.span ℤ (Set.range bI)) (n i) (Submodule.subset_span ⟨i, rfl⟩))
    have hmem' : (∑ i, (n i : realQuadField d) * bI i) ∈ FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (realQuadSqrtMem d)⁻¹ := periodIdeal_one_eq hd hd8 P' ht1 ▸ hmem; rw [FractionalIdeal.mem_spanSingleton] at hmem'; obtain ⟨r, hr⟩ := hmem'; exact ⟨r, by simpa [Algebra.smul_def] using hr⟩
  { toFun := fun w' ↦ Classical.choose (beta_sum_eq hd hd8 P' ht1 w'), invFun := fun n ↦ -realQuadConj d (Classical.choose (hn_mem n))
    left_inv := fun w' ↦ by
      have h1 := (Classical.choose_spec (hn_mem (Classical.choose (beta_sum_eq hd hd8 P' ht1 w')))).trans (Classical.choose_spec (beta_sum_eq hd hd8 P' ht1 w'))
      have hr : Classical.choose (hn_mem (Classical.choose (beta_sum_eq hd hd8 P' ht1 w'))) = -realQuadConj d w' := Subtype.ext (mul_right_cancel₀ (inv_ne_zero hs_ne) h1); dsimp only; rw [hr, map_neg, neg_neg, realQuadConj_involutive hd]
    right_inv := fun n ↦ by
      let r := Classical.choose (hn_mem n); have hconj : -(realQuadConj d (-realQuadConj d r) : realQuadField d) * (realQuadSqrtMem d)⁻¹ = ∑ i, (n i : realQuadField d) * bI i := (by simp only [map_neg, realQuadConj_involutive hd, neg_neg]; exact Classical.choose_spec (hn_mem n))
      have heq : ∑ i, (Classical.choose (beta_sum_eq hd hd8 P' ht1 (-realQuadConj d r)) i : ℚ) • bI i = ∑ i, (n i : ℚ) • bI i := (by simp only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast]; exact (Classical.choose_spec (beta_sum_eq hd hd8 P' ht1 (-realQuadConj d r))).trans hconj)
      ext i; dsimp only; have hrepr := congrArg (fun x : realQuadField d ↦ Finsupp.lapply (R := ℚ) i (bI.repr x)) heq
      simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul, bI.repr_self_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr; exact Int.cast_injective (α := ℚ) hrepr }

private lemma unfold_summand_eq {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) (m a : ℕ) (ν y₀ w' : 𝓞 (realQuadField d))
    (hdvd : ((kernelCofactor 𝔫 ψ * (a + 1) : ℕ) : ℤ) ∣ realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) (t : Free.ChooseBasisIndex ℤ (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ) :
    let I := periodIdeal P' 1; let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ; let N₁' := kernelCofactor 𝔫 ψ
    let a₁ := a + 1; let M := N * a₁; let y := y₀ + ((M : ℕ) : 𝓞 (realQuadField d)) * w'; let D : ℤ := ((N₁' * a₁ : ℕ) : ℤ)
    let c := -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / D); let c₀ := -((realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) / D); let w₁ := realQuadPosPlace d; let w₂ := realQuadNegPlace d
    let v₀ : InfinitePlace (realQuadField d) → ℝ := fun w ↦ if w = w₁ then -realEmb w₂ (y₀ : realQuadField d) / ((M : ℝ) * Real.sqrt d) else realEmb w₁ (y₀ : realQuadField d) / ((M : ℝ) * Real.sqrt d)
    let v := basisEmbRealEquiv I (t + (basisEmbRealEquiv I).symm v₀ + fun j ↦ (betaPeriodEquiv Fact.out hd8 P' ht1 w' j : ℝ)); let A : ℝ := ((N * f' * d * a₁ : ℕ) : ℝ); let R : ℝ := (m : ℝ) / ((M : ℕ) : ℝ) ^ 2
    kernelTerm d k 𝔫 ψ ⟨(a₁ : ℤ), y, c⟩ (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹ =
      kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), y₀, c₀⟩ * Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν y₀ : ℂ) / (M : ℂ))) *
        (((A : ℂ) * ((v w₁ : ℂ) + Complex.I) * ((v w₂ : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((realEmb w₁ (ν : realQuadField d) : ℂ) * ((v w₁ : ℂ) + Complex.I) + (realEmb w₂ (ν : realQuadField d) : ℂ) * ((v w₂ : ℂ) + Complex.I)))) := by
  have hd : d.Prime := Fact.out; obtain ⟨hN, hf', hN₁', _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  let I := periodIdeal P' 1; let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ; let N₁' := kernelCofactor 𝔫 ψ; let a₁ := a + 1; let M := N * a₁; let y := y₀ + ((M : ℕ) : 𝓞 (realQuadField d)) * w'; let D : ℤ := ((N₁' * a₁ : ℕ) : ℤ); let c := -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / D)
  let v₀ : InfinitePlace (realQuadField d) → ℝ := fun w ↦ if w = realQuadPosPlace d then -realEmb (realQuadNegPlace d) (y₀ : realQuadField d) / ((M : ℝ) * Real.sqrt d) else realEmb (realQuadPosPlace d) (y₀ : realQuadField d) / ((M : ℝ) * Real.sqrt d)
  let n := betaPeriodEquiv hd hd8 P' ht1 w'; let v := basisEmbRealEquiv I (t + (basisEmbRealEquiv I).symm v₀ + fun j ↦ (n j : ℝ)); let A : ℝ := ((N * f' * d * a₁ : ℕ) : ℝ); let R : ℝ := (m : ℝ) / ((M : ℕ) : ℝ) ^ 2
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)) (Nat.succ_pos a)); have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)
  obtain ⟨hne, huniv⟩ := realQuad_places_univ hd; obtain ⟨hp_s, hn_s⟩ := realEmb_pos_neg_sqrt hd; let β : realQuadField d := -(realQuadConj d w' : realQuadField d) * (realQuadSqrtMem d)⁻¹
  have hβ_emb : ∀ w, basisEmbRealEquiv I (fun j ↦ (n j : ℝ)) w = realEmb w β := fun w ↦ by dsimp only [n, betaPeriodEquiv]; rw [basisEmbRealEquiv_apply, ← congrArg (realEmb w) (Classical.choose_spec (beta_sum_eq hd hd8 P' ht1 w')), map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_mul, map_intCast]; rfl
  have hv_apply : ∀ w, v w = basisEmbRealEquiv I t w + v₀ w + realEmb w β := fun w ↦ by simp only [v, map_add, Pi.add_apply]; rw [hβ_emb w, congr_fun ((basisEmbRealEquiv I).apply_symm_apply v₀) w]
  have hβ1 : realEmb (realQuadPosPlace d) β = -realEmb (realQuadNegPlace d) (w' : realQuadField d) / Real.sqrt d := (by have h1 : realEmb (realQuadPosPlace d) (realQuadConj d w' : realQuadField d) = realEmb (realQuadNegPlace d) (w' : realQuadField d) := (by change realEmb (realQuadPosPlace d) (quadGalAut d (w' : realQuadField d)) = _; exact (realEmb_negPlace_eq_posPlace_conj hd (w' : realQuadField d)).symm); dsimp only [β]; rw [map_mul, map_neg, map_inv₀, hp_s, h1, div_eq_mul_inv])
  have hβ2 : realEmb (realQuadNegPlace d) β = realEmb (realQuadPosPlace d) (w' : realQuadField d) / Real.sqrt d := (by have h2 : realEmb (realQuadNegPlace d) (realQuadConj d w' : realQuadField d) = realEmb (realQuadPosPlace d) (w' : realQuadField d) := (by change realEmb (realQuadNegPlace d) (quadGalAut d (w' : realQuadField d)) = _; rw [realEmb_negPlace_eq_posPlace_conj hd, quadGalAut_sq hd]); dsimp only [β]; rw [map_mul, map_neg, map_inv₀, hn_s, h2]; ring)
  have hy1 : realEmb (realQuadPosPlace d) (y : realQuadField d) = realEmb (realQuadPosPlace d) (y₀ : realQuadField d) + (M : ℝ) * realEmb (realQuadPosPlace d) (w' : realQuadField d) := by simp [y]
  have hy2 : realEmb (realQuadNegPlace d) (y : realQuadField d) = realEmb (realQuadNegPlace d) (y₀ : realQuadField d) + (M : ℝ) * realEmb (realQuadNegPlace d) (w' : realQuadField d) := by simp [y]
  have hv1 : v (realQuadPosPlace d) = basisEmbRealEquiv I t (realQuadPosPlace d) - realEmb (realQuadNegPlace d) (y : realQuadField d) / ((M : ℝ) * Real.sqrt d) := (by rw [hv_apply]; simp only [v₀, ↓reduceIte, hβ1, hy2]; field_simp [hM_pos.ne', hsqrt_pos.ne']; ring)
  have hv2 : v (realQuadNegPlace d) = basisEmbRealEquiv I t (realQuadNegPlace d) + realEmb (realQuadPosPlace d) (y : realQuadField d) / ((M : ℝ) * Real.sqrt d) := (by rw [hv_apply]; simp only [v₀, hne.symm, ↓reduceIte, hβ2, hy1]; field_simp [hM_pos.ne', hsqrt_pos.ne']; ring)
  have hz1 : (realLinComb I t (realQuadPosPlace d) : ℂ) = (basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) + Complex.I := by simp [realLinComb, UpperHalfPlane.coe_vadd]
  have hz2 : (realLinComb I t (realQuadNegPlace d) : ℂ) = (basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) + Complex.I := by simp [realLinComb, UpperHalfPlane.coe_vadd]
  have hM_eq : ((M : ℕ) : ℤ) = (f' : ℤ) * D := (by dsimp [M, N, f', N₁', D]; rw [← hN]; push_cast; ring)
  have hdvd_y : D ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) := (by have hn := realQuadNorm_add_mul hd hd8 y₀ w' (M : ℤ); have hy' : y = y₀ + ((M : ℤ) : 𝓞 (realQuadField d)) * w' := (by simp [y]); rw [← hy'] at hn; rw [hM_eq] at hn; rw [show realQuadNorm d y + (d : ℤ) * (m : ℤ) = (realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) + D * ((f' : ℤ) * realQuadTrace d (y₀ * realQuadConj d w') + (f' : ℤ) ^ 2 * D * realQuadNorm d w') by rw [hn]; ring]; exact hdvd.add (dvd_mul_right D _))
  have hc_real : (c : ℝ) = -(realEmb (realQuadPosPlace d) (y : realQuadField d) * realEmb (realQuadNegPlace d) (y : realQuadField d) + (d : ℝ) * (m : ℝ)) / (D : ℝ) := (by have hD_pos : (0 : ℝ) < D := (by positivity [Nat.pos_of_ne_zero hN₁']); have hnorm : (realQuadNorm d y : ℝ) = realEmb (realQuadPosPlace d) (y : realQuadField d) * realEmb (realQuadNegPlace d) (y : realQuadField d) := (by rw [← realQuad_norm_eq_mul_embs hd (y : realQuadField d)]; exact_mod_cast (Algebra.coe_norm_int y : ((realQuadNorm d y : ℤ) : ℚ) = _)); have h' : (D : ℝ) * (c : ℝ) = -((realQuadNorm d y : ℝ) + (d : ℝ) * (m : ℝ)) := (by exact_mod_cast (show D * c = -(realQuadNorm d y + (d : ℤ) * (m : ℤ)) by dsimp only [c]; rw [mul_neg, Int.mul_ediv_cancel' hdvd_y])); rw [hnorm] at h'; exact eq_div_of_mul_eq hD_pos.ne' (by linarith))
  have hpoly : kernelPoly d N f' ⟨(a₁ : ℤ), y, c⟩ (realLinComb I t) = (A : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) * ((v (realQuadNegPlace d) : ℂ) + Complex.I) - (A * R : ℂ) := by
    have ht1_eq : (basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) = (v (realQuadPosPlace d) : ℂ) + (realEmb (realQuadNegPlace d) (y : realQuadField d) : ℂ) / ((M : ℂ) * (Real.sqrt d : ℂ)) := (by exact_mod_cast (by linarith [hv1] : basisEmbRealEquiv I t (realQuadPosPlace d) = v (realQuadPosPlace d) + realEmb (realQuadNegPlace d) (y : realQuadField d) / ((M : ℝ) * Real.sqrt d)))
    have ht2_eq : (basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) = (v (realQuadNegPlace d) : ℂ) - (realEmb (realQuadPosPlace d) (y : realQuadField d) : ℂ) / ((M : ℂ) * (Real.sqrt d : ℂ)) := (by exact_mod_cast (by linarith [hv2] : basisEmbRealEquiv I t (realQuadNegPlace d) = v (realQuadNegPlace d) - realEmb (realQuadPosPlace d) (y : realQuadField d) / ((M : ℝ) * Real.sqrt d)))
    have hconj_y : realEmb (realQuadPosPlace d) (quadGalAut d (y : realQuadField d)) = realEmb (realQuadNegPlace d) (y : realQuadField d) := (realEmb_negPlace_eq_posPlace_conj hd (y : realQuadField d)).symm
    have hN_C : (N : ℂ) = (f' : ℂ) * (N₁' : ℂ) := (by exact_mod_cast hN.symm); have hd_C : (d : ℂ) = (Real.sqrt d : ℂ) ^ 2 := (by exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg d)).symm)
    have hf'_C : (f' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf'; have hN₁'_C : (N₁' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁'; have ha₁_C : (a₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a); have hs_C : (Real.sqrt d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    simp only [kernelPoly, kernelPolyMatrix, kernelMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, hz1, hz2, ht1_eq, ht2_eq, map_mul, map_neg, map_natCast, map_intCast, hconj_y, hp_s, hc_real]
    dsimp only [A, R, M, D]; push_cast; rw [hN_C, hd_C]; field_simp [hf'_C, hN₁'_C, ha₁_C, hs_C]; ring
  have hwt := kernelWeight_shift_M hd8 𝔫 ψ (Nat.succ_pos a) y₀ w' hdvd; have hβ_mem : β ∈ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := (by rw [periodIdeal_one_eq hd hd8 P' ht1, FractionalIdeal.mem_spanSingleton]; exact ⟨-realQuadConj d w', by simp [β, Algebra.smul_def]⟩)
  obtain ⟨m_int, hm_int⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mp (mem_dual_periodIdeal_one hd8 P' ht1 ν) β hβ_mem
  have htr_β : (realEmb (realQuadPosPlace d) (ν : realQuadField d) : ℂ) * (realEmb (realQuadPosPlace d) β : ℂ) + (realEmb (realQuadNegPlace d) (ν : realQuadField d) : ℂ) * (realEmb (realQuadNegPlace d) β : ℂ) = (m_int : ℂ) := by
    have h1 : (∑ w : InfinitePlace (realQuadField d), (realEmb w ((ν : realQuadField d) * β) : ℂ)) = (realEmb (realQuadPosPlace d) (ν : realQuadField d) : ℂ) * (realEmb (realQuadPosPlace d) β : ℂ) + (realEmb (realQuadNegPlace d) (ν : realQuadField d) : ℂ) * (realEmb (realQuadNegPlace d) β : ℂ) := (by rw [huniv, Finset.sum_pair hne]; simp [map_mul])
    rw [← h1, ← trace_eq_sum_realEmb ((ν : realQuadField d) * β)]; change ((Algebra.traceForm ℚ (realQuadField d) (ν : realQuadField d) β : ℚ) : ℂ) = (m_int : ℂ); rw [← hm_int]; simp
  have hsympC : (realEmb (realQuadPosPlace d) (ν : realQuadField d) : ℂ) * (v₀ (realQuadPosPlace d) : ℂ) + (realEmb (realQuadNegPlace d) (ν : realQuadField d) : ℂ) * (v₀ (realQuadNegPlace d) : ℂ) = (realQuadSymp d ν y₀ : ℂ) / (M : ℂ) := (by exact_mod_cast (by simp only [v₀, ↓reduceIte, hne.symm, realQuadSymp_realEmb hd hd8 ν y₀]; field_simp [hM_pos.ne', hsqrt_pos.ne'] : realEmb (realQuadPosPlace d) (ν : realQuadField d) * v₀ (realQuadPosPlace d) + realEmb (realQuadNegPlace d) (ν : realQuadField d) * v₀ (realQuadNegPlace d) = (realQuadSymp d ν y₀ : ℝ) / (M : ℝ)))
  have heF_eq : (eF (ν : realQuadField d) (realLinComb I t))⁻¹ = Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν y₀ : ℂ) / (M : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * ((realEmb (realQuadPosPlace d) (ν : realQuadField d) : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) + (realEmb (realQuadNegPlace d) (ν : realQuadField d) : ℂ) * ((v (realQuadNegPlace d) : ℂ) + Complex.I))) := by
    have heF_sum : ∑ w : InfinitePlace (realQuadField d), (realEmb w (ν : realQuadField d) : ℂ) * (realLinComb I t w : ℂ) = (realEmb (realQuadPosPlace d) (ν : realQuadField d) : ℂ) * ((basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) + Complex.I) + (realEmb (realQuadNegPlace d) (ν : realQuadField d) : ℂ) * ((basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) + Complex.I) := (by rw [huniv, Finset.sum_pair hne, hz1, hz2])
    rw [eF, heF_sum, ← Complex.exp_neg, ← Complex.exp_add]; have hv1' : (v (realQuadPosPlace d) : ℂ) = (basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) + (v₀ (realQuadPosPlace d) : ℂ) + (realEmb (realQuadPosPlace d) β : ℂ) := (by exact_mod_cast hv_apply (realQuadPosPlace d)); have hv2' : (v (realQuadNegPlace d) : ℂ) = (basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) + (v₀ (realQuadNegPlace d) : ℂ) + (realEmb (realQuadNegPlace d) β : ℂ) := (by exact_mod_cast hv_apply (realQuadNegPlace d))
    have hexp_eq : -(2 * Real.pi * Complex.I * ((realEmb (realQuadPosPlace d) (ν : realQuadField d) : ℂ) * ((basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) + Complex.I) + (realEmb (realQuadNegPlace d) (ν : realQuadField d) : ℂ) * ((basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) + Complex.I))) =
        2 * Real.pi * Complex.I * ((realQuadSymp d ν y₀ : ℂ) / (M : ℂ)) + -2 * Real.pi * Complex.I * ((realEmb (realQuadPosPlace d) (ν : realQuadField d) : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) + (realEmb (realQuadNegPlace d) (ν : realQuadField d) : ℂ) * ((v (realQuadNegPlace d) : ℂ) + Complex.I)) + (m_int : ℂ) * (2 * Real.pi * Complex.I) := (by rw [hv1', hv2']; linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hsympC + (2 * (Real.pi : ℂ) * Complex.I) * htr_β)
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [kernelTerm]; rw [hwt, hpoly, heF_eq]; ring

/-- Torus unfolding of `ω_m^{(+)}(z)` into `kernelKloosterman` × `kernelArchIntegral`. -/
theorem fourierCoeff_kernelOmegaMPos {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {m : ℕ} (hm : 1 ≤ m) (ν : 𝓞 (realQuadField d)) :
    fourierCoeff (periodIdeal P' 1) (kernelOmegaMPos d k 𝔫 ψ m) (ν : realQuadField d) =
      ∑' a : ℕ, (Real.sqrt d : ℂ) * kernelKloosterman d hd8 𝔫 ψ m (a + 1) ν *
        kernelArchIntegral k
          ((Ideal.absNorm 𝔫.1 * kernelModulus 𝔫 ψ * d * (a + 1) : ℕ) : ℝ)
          ((m : ℝ) / ((Ideal.absNorm 𝔫.1 * (a + 1) : ℕ) : ℝ) ^ 2)
          (realEmb (realQuadPosPlace d) (ν : realQuadField d))
          (realEmb (realQuadNegPlace d) (ν : realQuadField d)) := by
  have hd : d.Prime := Fact.out; obtain ⟨hN, hf', hN₁', _⟩ := kernelModulus_mul_cofactor 𝔫 ψ; have hN0 : Ideal.absNorm 𝔫.1 ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  let ι := Free.ChooseBasisIndex ℤ ((periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))); let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ; let N₁' := kernelCofactor 𝔫 ψ
  rw [fourierCoeff_of_mem_dual _ (mem_dual_periodIdeal_one hd8 P' ht1 ν)]
  let F_int : { X : kernelFiber d 𝔫 ψ m // 0 < X.1.a } → (ι → ℝ) → ℂ := fun X t ↦ kernelTerm d k 𝔫 ψ X.1.1 (realLinComb (periodIdeal P' 1) t) * (eF (ν : realQuadField d) (realLinComb (periodIdeal P' 1) t))⁻¹
  have h_eq_tsum : ∀ t, kernelOmegaMPos d k 𝔫 ψ m (realLinComb (periodIdeal P' 1) t) * (eF (ν : realQuadField d) (realLinComb (periodIdeal P' 1) t))⁻¹ = ∑' X, F_int X t := fun t ↦ ((summable_norm_kernelOmegaMPos hd8 hk3 𝔫 ψ hm (realLinComb (periodIdeal P' 1) t)).of_norm.tsum_mul_right _).symm; simp_rw [h_eq_tsum]
  have hF_int : ∀ X, Integrable (F_int X) (volume.restrict (unitCube (periodIdeal P' 1))) := fun X ↦ by
    have hdm : 0 < kernelQuadLat d N₁' X.1.1 := (by rw [X.1.2]; exact mul_pos (Int.natCast_pos.mpr hd.pos) (Int.natCast_pos.mpr hm))
    have hcont : Continuous (F_int X) := by
      refine (Continuous.mul continuous_const (Continuous.zpow₀ ?_ _ fun t ↦ Or.inl (kernelPoly_ne_zero hd hd8 hN hf' hdm _))).mul ?_
      · simp only [kernelPoly, kernelPolyMatrix, realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop
      · refine Continuous.inv₀ ?_ fun _ ↦ Complex.exp_ne_zero _; unfold eF; simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop
    exact hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hbox : ∃ R : ℝ, ∀ t ∈ unitCube (periodIdeal P' 1), (fun w ↦ (realLinComb (periodIdeal P' 1) t w : ℂ)) ∈ kernelBox d R 1 := by
    have hc : Continuous (fun t : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace (realQuadField d) ↦ |(realLinComb (periodIdeal P' 1) t w : ℂ).re|) := (by refine Continuous.finset_sup'_apply Finset.univ_nonempty fun w _ ↦ ?_; simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop)
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMaxOn ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ hc.continuousOn
    refine ⟨max (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace (realQuadField d) ↦ |(realLinComb (periodIdeal P' 1) t₀ w : ℂ).re|) 1, fun t ht w ↦ ?_⟩
    have hle := le_trans (Finset.le_sup' (fun w : InfinitePlace (realQuadField d) ↦ |(realLinComb (periodIdeal P' 1) t w : ℂ).re|) (Finset.mem_univ w)) (ht₀ ht)
    have him : (realLinComb (periodIdeal P' 1) t w).im = 1 := (by simp [realLinComb]); exact ⟨hle.trans (le_max_left _ _), him.ge, him.le.trans (le_max_right _ _)⟩
  obtain ⟨R₀, hR₀⟩ := hbox; obtain ⟨_, _, hu⟩ := exists_box_majorant_kernelTermOnC (k := k) hd8 hk3 𝔫 ψ zero_lt_one; obtain ⟨u, hu_sum, _, _, hu_bd⟩ := hu hm
  let Ce : ℝ := Real.exp (2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d))
  have hF_sum : Summable fun X : { X : kernelFiber d 𝔫 ψ m // 0 < X.1.a } ↦ ∫ t in unitCube (periodIdeal P' 1), ‖F_int X t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun X ↦ ?_) ((hu_sum.mul_left Ce).comp_injective fun _ _ h ↦ Subtype.ext h)
    have hle : ∀ t ∈ unitCube (periodIdeal P' 1), ‖F_int X t‖ ≤ Ce * u X.1 := fun t ht ↦ by
      have he : ‖(eF (ν : realQuadField d) (realLinComb (periodIdeal P' 1) t))⁻¹‖ = Ce := (by rw [norm_inv, ← realLinCombAt_one (periodIdeal P' 1) t, norm_eF_realLinCombAt]; simp [Ce, Real.exp_neg, neg_mul])
      have hk_term : ‖kernelTerm d k 𝔫 ψ X.1.1 (realLinComb (periodIdeal P' 1) t)‖ ≤ u X.1 := hu_bd X.1 (fun w ↦ (realLinComb (periodIdeal P' 1) t w : ℂ)) (hR₀ t ht)
      simpa [F_int, norm_mul, he, mul_comm] using mul_le_mul_of_nonneg_right hk_term (by positivity : 0 ≤ Ce)
    calc ∫ t in unitCube (periodIdeal P' 1), ‖F_int X t‖ ≤ ∫ _ in unitCube (periodIdeal P' 1), Ce * u X.1 := setIntegral_mono_on (hF_int X).norm (integrableOn_const (hs := by rw [volume_unitCube]; simp)) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hle
      _ = Ce * u X.1 := by rw [setIntegral_const, Measure.real_def, volume_unitCube]; simp
  let : Countable (KernelVec d) := Function.Injective.countable (f := fun X : KernelVec d ↦ (X.a, (exists_unique_int_omega hd hd8 X.y).choose, X.c)) fun ⟨a1, y1, c1⟩ ⟨a2, y2, c2⟩ h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨hyc, rfl⟩; congr 1; exact (exists_unique_int_omega hd hd8 y1).choose_spec.1.trans (by rw [hyc]; exact (exists_unique_int_omega hd hd8 y2).choose_spec.1.symm)
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]; have hSumX : Summable fun X : { X : kernelFiber d 𝔫 ψ m // 0 < X.1.a } ↦ ∫ t in unitCube (periodIdeal P' 1), F_int X t := hF_sum.of_norm_bounded fun X ↦ norm_integral_le_integral_norm _
  let eSplit : (Σ a : ℕ, { X : kernelFiber d 𝔫 ψ m // X.1.a = (a + 1 : ℤ) }) ≃ { X : kernelFiber d 𝔫 ψ m // 0 < X.1.a } :=
    ⟨fun ⟨_, X⟩ ↦ ⟨X.1, by rw [X.2]; positivity⟩, fun X ↦ ⟨(X.1.1.a - 1).toNat, ⟨X.1, by omega⟩⟩,
     fun ⟨a, X⟩ ↦ by rcases X with ⟨X, hX⟩; exact (show ∀ (k : ℕ) (hk : k = a) (p : X.1.a = (k + 1 : ℤ)), (⟨k, ⟨X, p⟩⟩ : Σ b : ℕ, { Y : kernelFiber d 𝔫 ψ m // Y.1.a = (b + 1 : ℤ) }) = ⟨a, ⟨X, hX⟩⟩ by rintro k rfl p; rfl) _ (by dsimp only; omega) _, fun _ ↦ Subtype.ext rfl⟩
  have hSum_split : Summable fun p ↦ ∫ t in unitCube (periodIdeal P' 1), F_int (eSplit p) t := hSumX.comp_injective eSplit.injective
  rw [← eSplit.tsum_eq, hSum_split.tsum_sigma]; refine tsum_congr fun a ↦ ?_
  let eAt := posFiberAtEquiv hd hd8 𝔫 ψ m a; have hSum_at : Summable fun p ↦ ∫ t in unitCube (periodIdeal P' 1), F_int (eSplit ⟨a, eAt p⟩) t := (hSum_split.sigma_factor a).comp_injective eAt.injective
  rw [← eAt.tsum_eq, hSum_at.tsum_prod, tsum_fintype]; let a₁ := a + 1; let M := N * a₁; let A : ℝ := ((N * f' * d * a₁ : ℕ) : ℝ); let R : ℝ := (m : ℝ) / ((M : ℕ) : ℝ) ^ 2; let ν₁ := realEmb (realQuadPosPlace d) (ν : realQuadField d); let ν₂ := realEmb (realQuadNegPlace d) (ν : realQuadField d)
  let h_arch : (InfinitePlace (realQuadField d) → ℝ) → ℂ := fun v ↦ ((A : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) * ((v (realQuadNegPlace d) : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) + (ν₂ : ℂ) * ((v (realQuadNegPlace d) : ℂ) + Complex.I)))
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ h_arch (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2)) := by
    have h_eq : (fun p : ℝ × ℝ ↦ h_arch (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2)) = fun p : ℝ × ℝ ↦ ((A : ℂ) * ((p.1 : ℂ) + Complex.I) * ((p.2 : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((p.1 : ℂ) + Complex.I) + (ν₂ : ℂ) * ((p.2 : ℂ) + Complex.I))) := (by ext p; simp [h_arch, (realQuad_places_univ hd).1.symm])
    rw [h_eq]; exact integrable_kernelArch_prod (by omega) (by positivity [Nat.pos_of_ne_zero hN0, Nat.pos_of_ne_zero hf', hd.pos]) (by positivity [hm, Nat.pos_of_ne_zero hN0]) ν₁ ν₂
  obtain ⟨h_arch_int, h_arch_eq⟩ := integrable_and_integral_basisEmb hd hd8 P' ht1 h_prod_int
  have h_each : ∀ pq : { p : Finset.range M × Finset.range M // ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d (yCoord d hd8 p.1.1 p.2.1) + (d : ℤ) * (m : ℤ) },
      (∑' w' : 𝓞 (realQuadField d), ∫ t in unitCube (periodIdeal P' 1), F_int (eSplit ⟨a, eAt (pq, w')⟩) t) =
        kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), yCoord d hd8 pq.1.1.1 pq.1.2.1, -((realQuadNorm d (yCoord d hd8 pq.1.1.1 pq.1.2.1) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ * Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν (yCoord d hd8 pq.1.1.1 pq.1.2.1) : ℂ) / (M : ℂ))) * ((Real.sqrt d : ℂ) * kernelArchIntegral k A R ν₁ ν₂) := fun ⟨⟨p, q⟩, hdvd⟩ ↦ by
    let y₀ := yCoord d hd8 p.1 q.1; let v₀ : InfinitePlace (realQuadField d) → ℝ := fun w ↦ if w = realQuadPosPlace d then -realEmb (realQuadNegPlace d) (y₀ : realQuadField d) / ((M : ℝ) * Real.sqrt d) else realEmb (realQuadPosPlace d) (y₀ : realQuadField d) / ((M : ℝ) * Real.sqrt d)
    have hfun : ∀ w' : 𝓞 (realQuadField d), (∫ t in unitCube (periodIdeal P' 1), F_int (eSplit ⟨a, eAt (⟨(p, q), hdvd⟩, w')⟩) t) =
        (kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), y₀, -((realQuadNorm d y₀ + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ * Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν y₀ : ℂ) / (M : ℂ)))) *
          ∫ t in unitCube (periodIdeal P' 1), h_arch (basisEmbRealEquiv (periodIdeal P' 1) (t + (basisEmbRealEquiv (periodIdeal P' 1)).symm v₀ + fun j ↦ (betaPeriodEquiv hd hd8 P' ht1 w' j : ℝ))) := fun w' ↦ by
      rw [← integral_const_mul]; exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ unfold_summand_eq hd8 𝔫 ψ P' ht1 m a ν y₀ w' hdvd t
    simp_rw [hfun]; rw [tsum_mul_left, (betaPeriodEquiv hd hd8 P' ht1).tsum_eq (fun n : ι → ℤ ↦ ∫ t in unitCube (periodIdeal P' 1), h_arch (basisEmbRealEquiv (periodIdeal P' 1) (t + (basisEmbRealEquiv (periodIdeal P' 1)).symm v₀ + fun j ↦ (n j : ℝ))))]
    simp_rw [unitCube]; rw [integral_add_tsum_unitCube h_arch_int ((basisEmbRealEquiv (periodIdeal P' 1)).symm v₀), h_arch_eq]
    have h_ka : (∫ x₁ : ℝ, ∫ x₂ : ℝ, h_arch (fun w ↦ if w = realQuadPosPlace d then x₁ else x₂)) = kernelArchIntegral k A R ν₁ ν₂ := (by simp [h_arch, (realQuad_places_univ hd).1.symm, kernelArchIntegral]); rw [h_ka]
  simp_rw [h_each, ← Finset.sum_mul]
  let Q : ℕ → ℕ → Prop := fun p q ↦ ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d (yCoord d hd8 p q) + (d : ℤ) * (m : ℤ)
  let Wf' : ℕ → ℕ → ℂ := fun p q ↦ kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), yCoord d hd8 p q, -((realQuadNorm d (yCoord d hd8 p q) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ * Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν (yCoord d hd8 p q) : ℂ) / (M : ℂ)))
  have hKlo : (∑ pq : { pq : Finset.range M × Finset.range M // Q pq.1.1 pq.2.1 }, Wf' pq.1.1.1 pq.1.2.1) = kernelKloosterman d hd8 𝔫 ψ m (a + 1) ν := by
    have h_coe : ∀ g : ℕ → ℂ, (∑ x : Finset.range M, g x.1) = ∑ x ∈ Finset.range M, g x := fun g ↦
      Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have h_in : ∀ p : ℕ, (∑ q : Finset.range M, if Q p q.1 then Wf' p q.1 else 0) = ∑ q ∈ Finset.range M, if Q p q then Wf' p q else 0 := fun p ↦ h_coe (fun q ↦ if Q p q then Wf' p q else 0)
    rw [← Finset.sum_subtype (Finset.univ.filter fun pq : Finset.range M × Finset.range M ↦ Q pq.1.1 pq.2.1) (fun _ ↦ by simp) (fun pq ↦ Wf' pq.1.1 pq.2.1), Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [h_in]; rw [h_coe (fun p ↦ ∑ q ∈ Finset.range M, if Q p q then Wf' p q else 0)]; unfold kernelKloosterman
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      dsimp only [Q, Wf', yCoord]; simp only [Int.cast_natCast]; split_ifs <;> rfl
  change (∑ pq : { pq : Finset.range M × Finset.range M // Q pq.1.1 pq.2.1 }, Wf' pq.1.1.1 pq.1.2.1) * ((Real.sqrt d : ℂ) * kernelArchIntegral k A R ν₁ ν₂) = _; rw [hKlo]; ring

end Lib.HilbertGalois.Rational
