module

public import Lib.HilbertGalois.Quaternion.QuadTwistedArchIntegral
public import Lib.HilbertGalois.Quaternion.QuadTwistedEllBookSign
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedEllOrbit
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Archimedean twisted elliptic product and centralizer sign invariance

* `quadArchProd`: `∏_τ ellOrbital1D k (ellOrientSign (σ(γ)γ) (s τ) * ellAngle (σ(γ)γ) (s τ))`.
* `quadTwistedArch_mul_center`, `quadArchProd_conj_mul_center`: invariance under twisted
  `GL₂⁺(F₀)`-conjugation and central units in `gl2CenterUnitsIn (quadExtLevel F d 𝔫)`.
* `quadArchProd_twistedConj_eq`: sign transformation under `γ₁ ↦ s⁻¹ γ₁ σ(s)` with
  `σ`-invariant `detSign s = liftSign F d ε`.
* `quadArchProd_sign_conj_centralizer`: invariance of the sign-twisted archimedean product under
  the twisted projective centralizer `quadTwistedProjCentralizer F d 𝔫 γ₁`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

private lemma scalar_comm_qes {K : Type*} [Field K] (a : Kˣ) (M : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a * M =
      M * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

lemma quadTwistedArch_mul_center {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {γ a : GL (Fin 2) (quadExtField F d)} (hγ : γ ∈ GL2Plus (quadExtField F d))
    (ha : a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedArch F k (γ * a) z = quadTwistedArch F k γ z := by
  have ha_pos : a ∈ GL2Plus (quadExtField F d) :=
    detSign_eq_one_iff.mp (detSign_gl2CenterUnitsIn (quadExtLevel F d 𝔫) ha)
  have ha_smul : a • z = z := by
    obtain ⟨⟨α, rfl⟩, _⟩ := ha
    exact smul_eq_self_of_mem_center
      (Subgroup.mem_center_iff.mpr fun M ↦ (scalar_comm_qes α M).symm) z
  simp only [quadTwistedArch]
  rw [mul_smul, ha_smul, automorphyFactor_mul_of_mem (k : ℤ) hγ ha_pos z, ha_smul,
    automorphyFactor_gl2CenterUnitsIn k (quadExtLevel F d 𝔫) hZ₀ ha z, mul_one]

variable [NumberField.IsTotallyReal F]

/-- Twisted archimedean product over the infinite places of `F`. -/
def quadArchProd (k : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : ℂ :=
  ∏ τ : InfinitePlace F, ellOrbital1D k
    (ellOrientSign (quadSigmaGL2 F d γ * γ) (quadPlaceSection F d τ) *
      ellAngle (quadSigmaGL2 F d γ * γ) (quadPlaceSection F d τ))

lemma quadArchProd_conj_mul_center
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {γ δ a : GL (Fin 2) (quadExtField F d)}
    (hγ : IsQuadTwistedElliptic F d γ) (hγ_pos : γ ∈ GL2Plus (quadExtField F d))
    (hδ : δ ∈ GL2Plus (quadExtField F d)) (ha : a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) :
    quadArchProd F k (quadSigmaGL2 F d δ * γ * δ⁻¹ * a) = quadArchProd F k γ := by
  set γ' := quadSigmaGL2 F d δ * γ * δ⁻¹ with hγ'_def
  have hγ'_pos : γ' ∈ GL2Plus (quadExtField F d) :=
    mul_mem (mul_mem (quadSigmaGL2_mem_GL2Plus F hδ) hγ_pos) (inv_mem hδ)
  have hγ'_ell : IsQuadTwistedElliptic F d γ' := by
    refine (quadTwisted_type_of_rel F h2 hσ 𝔫 ⟨quadSigmaGL2 F d δ, 1, ?_⟩).2.2.mp hγ
    rw [quadSigmaGL2_involutive F hσ]; simp [γ']
  have hγ'a_pos : γ' * a ∈ GL2Plus (quadExtField F d) :=
    mul_mem hγ'_pos (detSign_eq_one_iff.mp (detSign_gl2CenterUnitsIn (quadExtLevel F d 𝔫) ha))
  have hγ'a_ell : IsQuadTwistedElliptic F d (γ' * a) :=
    (quadTwisted_type_of_rel F h2 hσ 𝔫 ⟨1, ⟨a, ha⟩, by simp⟩).2.2.mp hγ'_ell
  have hmul : quadArchProd F k (γ' * a) = quadArchProd F k γ' := by
    rw [quadArchProd, quadArchProd,
      ← (integral_quadTwistedArch F h2 hσ hk hγ'a_pos (hγ'a_ell.sigma_mul_elliptic F hσ)).2,
      ← (integral_quadTwistedArch F h2 hσ hk hγ'_pos (hγ'_ell.sigma_mul_elliptic F hσ)).2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      quadTwistedArch_mul_center F 𝔫 hZ₀ hγ'_pos ha z)
  rw [hmul]; refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hN : quadSigmaGL2 F d γ' * γ' = (δ⁻¹)⁻¹ * (quadSigmaGL2 F d γ * γ) * δ⁻¹ := by
    simp only [γ', map_mul, map_inv, quadSigmaGL2_involutive F hσ]; group
  have hdp : 0 < realEmb (quadPlaceSection F d τ) ((δ⁻¹ : GL (Fin 2) (quadExtField F d)).det :
      quadExtField F d) := by
    simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using
      (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp (inv_mem hδ)))
        (quadPlaceSection F d τ) (IsTotallyReal.isReal _)
  rw [hN, ellAngle_conj, ellOrientSign_conj (hγ.sigma_mul_elliptic F hσ),
    ite_eq_left_iff.mpr fun h ↦ absurd hdp h, one_mul]

lemma quadArchProd_twistedConj_eq
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℕ} {γ₁ s : GL (Fin 2) (quadExtField F d)} {ε : SignVec F}
    (hγ₁ : IsQuadTwistedElliptic F d γ₁) (hs : detSign s = liftSign F d ε) :
    quadArchProd F k (s⁻¹ * γ₁ * quadSigmaGL2 F d s) =
      ∏ τ : InfinitePlace F, ellOrbital1D k
        (((ε τ : ℤ) : ℝ) * ellOrientSign (quadSigmaGL2 F d γ₁ * γ₁) (quadPlaceSection F d τ) *
          ellAngle (quadSigmaGL2 F d γ₁ * γ₁) (quadPlaceSection F d τ)) := by
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hN : quadSigmaGL2 F d (s⁻¹ * γ₁ * quadSigmaGL2 F d s) *
      (s⁻¹ * γ₁ * quadSigmaGL2 F d s) =
      (quadSigmaGL2 F d s)⁻¹ * (quadSigmaGL2 F d γ₁ * γ₁) * quadSigmaGL2 F d s := by
    simp only [map_mul, map_inv, quadSigmaGL2_involutive F hσ]; group
  rw [hN, ellAngle_conj, ellOrientSign_conj (hγ₁.sigma_mul_elliptic F hσ)]
  have hds : detSign (quadSigmaGL2 F d s) (quadPlaceSection F d τ) = ε τ := by
    rw [detSign_quadSigmaGL2, hs, liftSign_sigma, liftSign_section]
  change ellOrbital1D k ((if 0 < realEmb (quadPlaceSection F d τ)
      ((quadSigmaGL2 F d s).det : quadExtField F d) then (1 : ℝ) else -1) * _ * _) = _
  have hds' : sgn1 (realEmb (quadPlaceSection F d τ)
      ((quadSigmaGL2 F d s).det : quadExtField F d)) = ε τ := hds
  dsimp only [sgn1] at hds'
  by_cases hp : 0 < realEmb (quadPlaceSection F d τ)
      ((quadSigmaGL2 F d s).det : quadExtField F d)
  · simp only [hp, ite_true] at hds' ⊢; rw [← hds']; simp
  · simp only [hp, ite_false] at hds' ⊢; rw [← hds']; simp

lemma quadArchProd_sign_conj_centralizer
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {γ₁ : GL (Fin 2) (quadExtField F d)} (hγ₁ : IsQuadTwistedElliptic F d γ₁)
    {t : GL (Fin 2) (quadExtField F d)} (ht : t ∈ quadTwistedProjCentralizer F d 𝔫 γ₁)
    (ε : SignVec F) :
    (∏ τ : InfinitePlace F, ellOrbital1D k
        ((((detSignF F d t * ε) τ : ℤ) : ℝ) *
          ellOrientSign (quadSigmaGL2 F d γ₁ * γ₁) (quadPlaceSection F d τ) *
          ellAngle (quadSigmaGL2 F d γ₁ * γ₁) (quadPlaceSection F d τ))) =
      ∏ τ : InfinitePlace F, ellOrbital1D k
        (((ε τ : ℤ) : ℝ) *
          ellOrientSign (quadSigmaGL2 F d γ₁ * γ₁) (quadPlaceSection F d τ) *
          ellAngle (quadSigmaGL2 F d γ₁ * γ₁) (quadPlaceSection F d τ)) := by
  set N' := quadSigmaGL2 F d γ₁ * γ₁ with hN'_def
  have hN'_ell : IsTotallyImaginaryElliptic N' := hγ₁.sigma_mul_elliptic F hσ
  obtain ⟨⟨α, hα⟩, hαK⟩ := (quadTwistedProjCentralizer F d 𝔫 γ₁).inv_mem ht
  have ht_conj : t⁻¹ * γ₁ * quadSigmaGL2 F d t = Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₁ := by
    have h1 : t⁻¹ * γ₁ * (quadSigmaGL2 F d t⁻¹)⁻¹ * γ₁⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
    rw [map_inv, inv_inv] at h1
    rw [← h1, mul_assoc, inv_mul_cancel_right]
  let α' : (quadExtField F d)ˣ := Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α
  let u : (quadExtField F d)ˣ := α' * α
  have hconj_N : (quadSigmaGL2 F d t)⁻¹ * N' * quadSigmaGL2 F d t =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u * N' := by
    have hσt := congrArg (quadSigmaGL2 F d) ht_conj
    simp only [map_mul, map_inv, quadSigmaGL2_involutive F hσ, quadSigmaGL2_scalar] at hσt
    calc (quadSigmaGL2 F d t)⁻¹ * N' * quadSigmaGL2 F d t
        = ((quadSigmaGL2 F d t)⁻¹ * quadSigmaGL2 F d γ₁ * t) *
            (t⁻¹ * γ₁ * quadSigmaGL2 F d t) := by simp only [N']; group
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) α' * quadSigmaGL2 F d γ₁) *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₁) := by rw [hσt, ht_conj]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) α' *
            (quadSigmaGL2 F d γ₁ * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * γ₁ := by group
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) α' *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) α * quadSigmaGL2 F d γ₁) * γ₁ := by
          rw [← scalar_comm_qes α (quadSigmaGL2 F d γ₁)]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) u * N' := by
          simp only [u, map_mul, N']; group
  have hu2 : (u : quadExtField F d) ^ 2 = 1 := by
    have hd := congrArg Matrix.GeneralLinearGroup.det hconj_N
    rw [det_conj, map_mul Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 2) u) N',
      Matrix.GeneralLinearGroup.det_scalar] at hd
    exact congrArg Units.val (mul_right_cancel (by simpa using hd.symm : u ^ 2 * N'.det = 1 * N'.det))
  have hσt_det (τ : InfinitePlace F) :
      detSign (quadSigmaGL2 F d t) (quadPlaceSection F d τ) = detSignF F d t τ := by
    rw [detSign_quadSigmaGL2, detSign_sigma_inv_of_projCentralizer F 𝔫 ht]; rfl
  rcases sq_eq_one_iff.mp hu2 with hu1 | hum
  · have hu_eq : u = 1 := Units.ext hu1
    have ht_pos : detSignF F d t = 1 := funext fun τ ↦ by
      rw [← hσt_det τ]
      have h1 := ellOrientSign_conj hN'_ell (quadSigmaGL2 F d t) (quadPlaceSection F d τ)
      rw [hconj_N, hu_eq, map_one, one_mul] at h1
      have hor : ellOrientSign N' (quadPlaceSection F d τ) ≠ 0 := by
        dsimp [ellOrientSign]; split_ifs <;> norm_num
      have hs := mul_right_cancel₀ hor (by simpa using h1.symm :
        (if 0 < realEmb (quadPlaceSection F d τ) ((quadSigmaGL2 F d t).det : quadExtField F d)
          then (1 : ℝ) else -1) * ellOrientSign N' (quadPlaceSection F d τ) =
          1 * ellOrientSign N' (quadPlaceSection F d τ))
      change sgn1 (realEmb (quadPlaceSection F d τ)
        ((quadSigmaGL2 F d t).det : quadExtField F d)) = 1
      by_cases hp : 0 < realEmb (quadPlaceSection F d τ)
          ((quadSigmaGL2 F d t).det : quadExtField F d)
      · dsimp only [sgn1]; simp only [hp, ite_true]
      · simp only [hp, ite_false] at hs; norm_num at hs
    simp [ht_pos]
  · have htr0 : Matrix.trace (N' : Matrix (Fin 2) (Fin 2) (quadExtField F d)) = 0 := by
      have htr2 : Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin 2) u * N' :
          GL (Fin 2) (quadExtField F d)) : Matrix (Fin 2) (Fin 2) (quadExtField F d)) =
          -Matrix.trace (N' : Matrix (Fin 2) (Fin 2) (quadExtField F d)) := by
        simp [Matrix.trace_fin_two, hum]; ring
      have htr1 := (trace_conj N' (quadSigmaGL2 F d t)).symm.trans (by rw [hconj_N, htr2])
      exact (mul_eq_zero.mp (by linear_combination htr1 :
        (2 : quadExtField F d) * _ = 0)).resolve_left two_ne_zero
    have ht_neg : ∀ τ : InfinitePlace F, detSignF F d t τ = -1 := fun τ ↦ by
      rw [← hσt_det τ]
      have h1 := ellOrientSign_conj hN'_ell (quadSigmaGL2 F d t) (quadPlaceSection F d τ)
      have h10 : (((quadSigmaGL2 F d t)⁻¹ * N' * quadSigmaGL2 F d t :
          GL (Fin 2) (quadExtField F d)).1 1 0) = -(N'.1 1 0) := by
        rw [hconj_N]; simp [hum, Matrix.GeneralLinearGroup.coe_scalar]
      have hor_neg : ellOrientSign ((quadSigmaGL2 F d t)⁻¹ * N' * quadSigmaGL2 F d t)
          (quadPlaceSection F d τ) = -ellOrientSign N' (quadPlaceSection F d τ) := by
        dsimp only [ellOrientSign]; rw [h10, map_neg]
        by_cases hp : 0 < realEmb (quadPlaceSection F d τ) (N'.1 1 0)
        · simp [hp, (neg_neg_of_pos hp).not_gt]
        · simp [hp, neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp)
            (by simpa [toGLReal] using ell_one_zero_ne_zero hN'_ell (quadPlaceSection F d τ)))]
      have hor0 : ellOrientSign N' (quadPlaceSection F d τ) ≠ 0 := by
        dsimp [ellOrientSign]; split_ifs <;> norm_num
      have hs : (if 0 < realEmb (quadPlaceSection F d τ)
          ((quadSigmaGL2 F d t).det : quadExtField F d) then (1 : ℝ) else -1) = -1 :=
        mul_right_cancel₀ hor0 (by rw [← h1, hor_neg]; ring)
      change sgn1 (realEmb (quadPlaceSection F d τ)
        ((quadSigmaGL2 F d t).det : quadExtField F d)) = -1
      by_cases hp : 0 < realEmb (quadPlaceSection F d τ)
          ((quadSigmaGL2 F d t).det : quadExtField F d)
      · simp only [hp, ite_true] at hs; norm_num at hs
      · dsimp only [sgn1]; simp only [hp, ite_false]
    have hnorm_α : (Algebra.norm ℚ (α : quadExtField F d) : ℝ) =
        (-1 : ℝ) ^ Fintype.card (InfinitePlace F) := by
      rw [← prod_realEmb_eq_norm, ← (quadPlacePairEquiv F h2 hσ).prod_comp,
        Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      calc ∏ τ : InfinitePlace F,
            (realEmb (quadPlaceSection F d τ) (α : quadExtField F d) *
              realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) (α : quadExtField F d))
          = ∏ τ : InfinitePlace F, (-1 : ℝ) := Finset.prod_congr rfl fun τ _ ↦ by
              rw [realEmb_quadSigmaInfPlace F, RingHom.comp_apply, ← map_mul, mul_comm]
              change realEmb (quadPlaceSection F d τ) (u : quadExtField F d) = -1
              rw [hum, map_neg, map_one]
        _ = (-1 : ℝ) ^ Fintype.card (InfinitePlace F) := by rw [Finset.prod_const, Finset.card_univ]
    have hpow1 : ((-1 : ℂ) ^ k) ^ Fintype.card (InfinitePlace F) = 1 := by
      let z₀ : HilbertHalfSpace (quadExtField F d) := fun _ ↦ ⟨Complex.I, by simp⟩
      have haut := automorphyFactor_gl2CenterUnitsIn k (quadExtLevel F d 𝔫) hZ₀
        ⟨⟨α, rfl⟩, hα ▸ hαK⟩ z₀
      rw [automorphyFactor_scalar] at haut
      by_cases hpos : 0 < Algebra.norm ℚ (α : quadExtField F d)
      · have hposR : (0 : ℝ) < (-1 : ℝ) ^ Fintype.card (InfinitePlace F) := by
          rw [← hnorm_α]; exact_mod_cast hpos
        have hev : Even (Fintype.card (InfinitePlace F)) := by
          rcases Nat.even_or_odd (Fintype.card (InfinitePlace F)) with h | h
          · exact h
          · rw [h.neg_one_pow] at hposR; linarith
        rw [← pow_mul, (hev.mul_left k).neg_one_pow]
      · simp only [hpos, ite_false, zpow_natCast] at haut
        rw [haut, one_pow]
    have hpi : ellOrbital1D k (Real.pi / 2) = (-1 : ℂ) ^ k * ellOrbital1D k (-(Real.pi / 2)) := by
      rw [ellOrbital1D_neg_pi_div_two hk, ← mul_assoc, ← pow_add, ← two_mul,
        (even_two_mul k).neg_one_pow, one_mul]
    have hprod : (∏ τ : InfinitePlace F, ellOrbital1D k ((((detSignF F d t * ε) τ : ℤ) : ℝ) *
            ellOrientSign N' (quadPlaceSection F d τ) * ellAngle N' (quadPlaceSection F d τ))) =
        ∏ τ : InfinitePlace F, ((-1 : ℂ) ^ k * ellOrbital1D k (((ε τ : ℤ) : ℝ) *
            ellOrientSign N' (quadPlaceSection F d τ) * ellAngle N' (quadPlaceSection F d τ))) := by
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [Pi.mul_apply, ht_neg τ, show ellAngle N' (quadPlaceSection F d τ) = Real.pi / 2 by
        simp [ellAngle, htr0, Real.arccos_zero]]
      have hor_pm : ellOrientSign N' (quadPlaceSection F d τ) = 1 ∨
          ellOrientSign N' (quadPlaceSection F d τ) = -1 := by
        dsimp [ellOrientSign]; split_ifs <;> simp
      rcases Int.units_eq_one_or (ε τ) with h1 | h1 <;> rcases hor_pm with h2' | h2' <;>
        [rw [h1, h2']; rw [h1, h2']; rw [h1, h2']; rw [h1, h2']] <;>
        simp only [Int.cast_one, Int.cast_neg, Units.val_one, Units.val_neg, one_mul, neg_one_mul,
          mul_one, mul_neg, neg_neg] <;>
        first | exact ellOrbital1D_neg_pi_div_two hk | exact hpi
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hpow1, one_mul]

end Lib.HilbertGalois
