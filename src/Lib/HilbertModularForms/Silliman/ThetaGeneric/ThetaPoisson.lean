module

public import Lib.HilbertModularForms.Silliman.Theta.ThetaPoisson
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaGaussian
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesBasic
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.WeilFinite
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.WeilFiniteStabilizer

/-!
# Finite Adelic Fourier Transform and `S`-Inversion of `thetaAdelic` for `ThetaLatticeData`

Evaluates `weilFinite D slSwap (boxIndicator I x₀)` via `Theta.integral_addChar_finiteAdelicIdeal`,
and applies lattice Poisson summation on `LatReal F m` together with `fourier_thetaGaussian_swap`
to prove `slash_m_thetaAdelic_swap_box`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding
open scoped Classical FourierTransform Matrix nonZeroDivisors NumberField Real
  RealInnerProductSpace SchwartzMap

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (boxIndicator boxIndicator_mem_TestFn
  muVec integral_muVec_pi_mul slSwap integral_addChar_finiteAdelicIdeal)

section FiniteFourierAndPoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem weilFinite_slSwap_box {m p : ℕ} (D : ThetaLatticeData m p F)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ v : Fin (m + m) → F) :
    weilFinite D (slSwap (F := F)) (boxIndicator I x₀) (diagVec v) =
      if ∀ i, (D.G.map (Int.castRingHom F) *ᵥ v) i ∈
          FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then
        ((ZLattice.covolume (latD D I) : ℂ)⁻¹) *
          Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, toLat D v⟫)
      else 0 := by
  have hΦ := boxIndicator_mem_TestFn (F := F) I x₀
  rw [weilFinite_slSwap D hΦ]
  dsimp only
  let u : Fin (m + m) → F := D.G.map (Int.castRingHom F) *ᵥ v
  have hB (y : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) :
      B_mat D.G y (diagVec v) = ∑ i : Fin (m + m), y i * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i) := by
    rw [B_mat_eq_dot]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [u, Matrix.mulVec, dotProduct, diagVec, Matrix.map_apply, eq_intCast, map_sum,
      map_mul, map_intCast]
  have h_integrand (y : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) :
      (finiteAdeleAddChar F (-(B_mat D.G y (diagVec v))) : ℂ) * boxIndicator I x₀ y =
        ∏ i : Fin (m + m),
          ((finiteAdeleAddChar F (-(y i * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
            (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
              (y i - algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i))) := by
    rw [hB y, ← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, circle_coe_prod, boxIndicator,
      ← Finset.prod_mul_distrib]
  have hfactor :
      (∫ y : Fin (m + m) → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(B_mat D.G y (diagVec v))) : ℂ) * boxIndicator I x₀ y
          ∂(muVec F (m + m))) =
        ∏ i : Fin (m + m), ∫ t : 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(t * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
            (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
              (t - algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i)) ∂(finiteAdeleHaar F) := by
    simp_rw [h_integrand]
    exact integral_muVec_pi_mul _ fun i ↦ integrable_addChar_indicator_sub I (u i) (x₀ i)
  have hshift_1d (i : Fin (m + m)) :
      (∫ t : 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(t * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
            (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
              (t - algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i)) ∂(finiteAdeleHaar F)) =
        (finiteAdeleAddChar F
            (-(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i) * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
          (if u i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then
            ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹
          else 0) := by
    rw [← MeasureTheory.integral_add_right_eq_self _ (algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i)),
      ← integral_addChar_finiteAdelicIdeal I (u i), ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [add_sub_cancel_right]
    rw [add_mul, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  rw [hfactor]
  simp_rw [hshift_1d]
  by_cases hu : ∀ i, u i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hprod_eq : (∏ i : Fin (m + m),
          (finiteAdeleAddChar F
              (-(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i) * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
            (if u i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then
              ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ else 0)) =
        (∏ i : Fin (m + m),
            (finiteAdeleAddChar F (-(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i * u i))) : ℂ)) *
          ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ ^ (m + m) := by
      simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hu _) h), map_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin]
    rw [hprod_eq]
    have hcov : ((|(NumberField.discr F : ℝ)| ^ m : ℝ)⁻¹ : ℂ) *
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ ^ (m + m) =
        ((ZLattice.covolume (latD D I) : ℂ)⁻¹) := by
      have hcovI : ZLattice.covolume (E := mixedSpace F) (idealLattice F I) =
          ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
            Real.sqrt |(NumberField.discr F : ℝ)| := by
        rw [NumberField.mixedEmbedding.covolume_idealLattice,
          show InfinitePlace.nrComplexPlaces F = 0 from by
            simp [InfinitePlace.nrComplexPlaces,
              not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal _)]]
        simp [Real.sqrt_eq_rpow]
      rw [covolume_latD, hcovI, mul_pow,
        show (Real.sqrt |(NumberField.discr F : ℝ)|) ^ (m + m) =
          |(NumberField.discr F : ℝ)| ^ m by
        rw [show m + m = 2 * m by omega, pow_mul, Real.sq_sqrt (abs_nonneg _)]]
      push_cast; ring
    have hphase : (∏ i : Fin (m + m),
          (finiteAdeleAddChar F (-(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i * u i))) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, toLat D v⟫) := by
      have hsum_ad : ∑ i : Fin (m + m), -(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i * u i)) =
          algebraMap F 𝔸ᶠ[𝓞 F, F] (-B_mat D.G x₀ v) := by
        rw [Finset.sum_neg_distrib, ← map_sum, ← map_neg]
        congr 1; simp only [u, B_mat_eq_dot, dotProduct]
      rw [← circle_coe_prod, ← AddChar.map_sum_eq_prod, hsum_ad, finiteAdeleAddChar_algebraMap,
        TauCeti.numberFieldTraceChar_apply, Real.fourierChar_apply]
      congr 1
      have htr : (Algebra.trace ℚ F (-B_mat D.G x₀ v) : ℝ) = -⟪toLat D x₀, toLat D v⟫ := by
        rw [map_neg, Rat.cast_neg, neg_inj, inner_toLat]
      have htrC := congrArg Complex.ofReal htr
      simp only [Complex.ofReal_ratCast, Complex.ofReal_neg] at htrC
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ratCast]
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * htrC
    rw [← mul_assoc, mul_comm _ (∏ i : Fin (m + m), _), mul_assoc, hcov, hphase]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    push Not at hu
    obtain ⟨i₀, hi₀⟩ := hu
    rw [mul_eq_zero]
    right
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi₀, mul_zero]

theorem slash_m_thetaAdelic_swap_box {m p : ℕ} (D : ThetaLatticeData m p F)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ : Fin (m + m) → F) :
    slash (m : ℤ) (swapSL_F (F := F) : GL (Fin 2) F) (thetaAdelic D (boxIndicator I x₀)) =
      thetaAdelic D (weilFinite D (slSwap (F := F)) (boxIndicator I x₀)) := by
  ext z
  dsimp only [slash]
  have hauto : automorphyFactor (m : ℤ) (swapSL_F (F := F) : GL (Fin 2) F) z =
      ∏ w : InfinitePlace F, (z w : ℂ) ^ (-(m : ℤ)) := by
    have hdet1 : (swapSL_F (F := F) : GL (Fin 2) F).det = 1 := by
      ext; change (swapSL_F (F := F)).1.det = 1; simp [swapSL_F]
    have hd : ∀ w : InfinitePlace F,
        UpperHalfPlane.denom (toGLReal w (swapSL_F (F := F))) (z w) = (z w : ℂ) := fun w ↦ by
      have h10 : (toGLReal w (swapSL_F (F := F))).1 1 0 = 1 := by
        change realEmb w (swapSL_F.1 1 0) = 1; simp [swapSL_F]
      have h11 : (toGLReal w (swapSL_F (F := F))).1 1 1 = 0 := by
        change realEmb w (swapSL_F.1 1 1) = 0; simp [swapSL_F]
      rw [UpperHalfPlane.denom]
      change ↑((toGLReal w (swapSL_F (F := F))).1 1 0) * (z w : ℂ) +
        ↑((toGLReal w (swapSL_F (F := F))).1 1 1) = (z w : ℂ)
      rw [h10, h11]; simp
    simp only [automorphyFactor, detNormFactor, hdet1, Units.val_one, map_one, Rat.cast_one,
      abs_one, Real.one_rpow, Complex.ofReal_one, one_mul, hd, zpow_neg]
  rw [hauto, thetaAdelic_box_eq]
  have hG : (∑' y : Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F),
        eF (Q_mat D.G (x₀ + fun i ↦ (y i : F))) ((swapSL_F (F := F) : GL (Fin 2) F) • z)) =
      ∑' ℓ : latD D I,
        thetaGaussian D ((swapSL_F (F := F) : GL (Fin 2) F) • z) (toLat D x₀ + ℓ.1) := by
    rw [← (equivLatD D I).tsum_eq]
    refine tsum_congr fun y ↦ ?_
    rw [← thetaGaussian_toLat, toLat_add]; rfl
  rw [hG, SchwartzMap.tsum_eq_tsum_dual_fourier
    (thetaGaussian D ((swapSL_F (F := F) : GL (Fin 2) F) • z)) (latD D I) (toLat D x₀)]
  have heven_neg :
      (∑' v : ZLattice.dual (latD D I),
          𝓕 (thetaGaussian D ((swapSL_F (F := F) : GL (Fin 2) F) • z) : LatReal F m → ℂ)
              (v : LatReal F m) *
            Complex.exp (2 * Real.pi * Complex.I * ⟪toLat D x₀, (v : LatReal F m)⟫)) =
        ∑' v : ZLattice.dual (latD D I),
          Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, (v : LatReal F m)⟫) *
            𝓕 (thetaGaussian D ((swapSL_F (F := F) : GL (Fin 2) F) • z) : LatReal F m → ℂ)
              (v : LatReal F m) := by
    rw [← (Equiv.neg (ZLattice.dual (latD D I))).tsum_eq]
    refine tsum_congr fun v ↦ ?_
    have hfour_neg :
        𝓕 (thetaGaussian D ((swapSL_F (F := F) : GL (Fin 2) F) • z) : LatReal F m → ℂ)
            (-(v : LatReal F m)) =
          𝓕 (thetaGaussian D ((swapSL_F (F := F) : GL (Fin 2) F) • z) : LatReal F m → ℂ)
            (v : LatReal F m) := by
      simp only [Real.fourier_eq]
      rw [← MeasureTheory.integral_neg_eq_self]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        simp [thetaGaussian_even, inner_neg_left, inner_neg_right])
    simp only [Equiv.neg_apply, Submodule.coe_neg, inner_neg_right, Complex.ofReal_neg,
      hfour_neg]
    rw [mul_comm]; congr 2; ring
  rw [heven_neg]
  simp_rw [fourier_thetaGaussian_swap]
  have hprod_cancel :
      (∏ w : InfinitePlace F, (z w : ℂ) ^ (-(m : ℤ))) *
        (∏ w : InfinitePlace F, (z w : ℂ) ^ (m : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ ↦ by
      rw [← zpow_add₀ (UpperHalfPlane.ne_zero (z w))]; simp
  have hswap :
      (∑' v : ZLattice.dual (latD D I),
        Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, (v : LatReal F m)⟫) *
          ((∏ w : InfinitePlace F, (z w : ℂ) ^ (m : ℤ)) * thetaGaussian D z v.1)) =
      (∏ w : InfinitePlace F, (z w : ℂ) ^ (m : ℤ)) *
        ∑' v : ZLattice.dual (latD D I),
          Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, (v : LatReal F m)⟫) *
            thetaGaussian D z v.1 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun _ ↦ (mul_left_comm _ _ _).symm
  have h_rearr : ∀ a b c d : ℂ, a * (b * (c * d)) = b * ((a * c) * d) := fun _ _ _ _ ↦ by ring
  rw [hswap, h_rearr, hprod_cancel, one_mul, ← tsum_mul_left]
  have hrearr_tsum :
      (∑' v : ZLattice.dual (latD D I),
          (ZLattice.covolume (latD D I) : ℂ)⁻¹ *
            (Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, (v : LatReal F m)⟫) *
              thetaGaussian D z v.1)) =
        ∑' v : ZLattice.dual (latD D I),
          (ZLattice.covolume (latD D I) : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, (v : LatReal F m)⟫) *
              thetaGaussian D z v.1 :=
    tsum_congr fun _ ↦ (mul_assoc _ _ _).symm
  rw [hrearr_tsum]
  symm
  dsimp only [thetaAdelic]
  simp_rw [weilFinite_slSwap_box]
  let P (v : Fin (m + m) → F) : Prop :=
    ∀ i, (D.G.map (Int.castRingHom F) *ᵥ v) i ∈
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  let S : Set (Fin (m + m) → F) := {v | P v}
  have htsum_sub :
      (∑' v : Fin (m + m) → F, eF (Q_mat D.G v) z *
          if P v then
            ((ZLattice.covolume (latD D I) : ℂ)⁻¹) *
              Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, toLat D v⟫)
          else 0) =
        ∑' v : S,
          ((ZLattice.covolume (latD D I) : ℂ)⁻¹) *
            Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, toLat D v.1⟫) *
              eF (Q_mat D.G v.1) z := by
    symm
    rw [tsum_subtype S (fun v ↦
      ((ZLattice.covolume (latD D I) MeasureTheory.volume : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * ⟪toLat D x₀, toLat D v⟫) *
          eF (Q_mat D.G v) z)]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : P v
    · rw [Set.indicator_of_mem (show v ∈ S from hv),
        ite_eq_left_iff.mpr fun h ↦ absurd hv h]
      rw [mul_comm (eF (Q_mat D.G v) z)]
    · simp [Set.indicator_of_notMem (show v ∉ S from hv),
        ite_eq_right_iff.mpr fun h ↦ absurd h hv]
  rw [htsum_sub]
  have hmem_dual (v : S) : toLat D v.1 ∈ ZLattice.dual (latD D I) :=
    (mem_dual_latD_iff D I _).mpr ⟨_, v.2, by
      congr 1
      rw [Matrix.mulVec_mulVec,
        show ((D.G_GL⁻¹).map (Int.castRingHom F) : Matrix (Fin (m + m)) (Fin (m + m)) F) =
          D.G_GL.inv.map (Int.castRingHom F) from rfl,
        ← Matrix.map_mul, show D.G = D.G_GL.val from rfl, D.G_GL.inv_val,
        Matrix.map_one (Int.castRingHom F) (map_zero _) (map_one _), Matrix.one_mulVec]⟩
  let eqvDual : S ≃ ZLattice.dual (latD D I) :=
    { toFun := fun v ↦ ⟨toLat D v.1, hmem_dual v⟩
      invFun := fun y ↦
        let u := Classical.choose ((mem_dual_latD_iff D I y.1).mp y.2)
        ⟨(D.G_GL⁻¹).map (Int.castRingHom F) *ᵥ u, by
          intro i
          have hspec := Classical.choose_spec ((mem_dual_latD_iff D I y.1).mp y.2)
          rw [Matrix.mulVec_mulVec,
            show ((D.G_GL⁻¹).map (Int.castRingHom F) : Matrix (Fin (m + m)) (Fin (m + m)) F) =
              D.G_GL.inv.map (Int.castRingHom F) from rfl,
            ← Matrix.map_mul, show D.G = D.G_GL.val from rfl, D.G_GL.val_inv,
            Matrix.map_one (Int.castRingHom F) (map_zero _) (map_one _), Matrix.one_mulVec]
          exact hspec.1 i⟩
      left_inv := fun v ↦ Subtype.ext <| toLat_injective D <|
        (Classical.choose_spec ((mem_dual_latD_iff D I (toLat D v.1)).mp (hmem_dual v))).2
      right_inv := fun y ↦ Subtype.ext <|
        (Classical.choose_spec ((mem_dual_latD_iff D I y.1).mp y.2)).2 }
  rw [← eqvDual.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  dsimp only [eqvDual, Equiv.coe_fn_mk]
  rw [thetaGaussian_toLat]

end FiniteFourierAndPoisson

end Lib.HilbertModularForms.Silliman.ThetaGeneric
