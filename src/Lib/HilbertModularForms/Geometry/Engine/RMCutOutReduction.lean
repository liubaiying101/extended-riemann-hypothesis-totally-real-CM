module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
public import Lib.HilbertModularForms.Geometry.Engine.RMSmallForms
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Reduction of the RM Theta Embedding Is Cut Out by Level Points

Under `HasGoodReduction` at `v`, the reduced theta vectors `(θ_s z)_s` are cut out
(`New.Variety.ThetaNull.IsCutOutAt`) at any field point whose level-point coordinates are the
reductions of the theta vectors at the level-`r ^ i · r² n` torsion points, with ranks
`rmThetaRank P e n r` in the degrees `r ^ j` (CM-free analogue of
`New.ThetaTori.ThetaTorus.isCutOutAt_reduction`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Complex NNReal NumberField Submodule MvPolynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
  New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rm_surjective_map_homogeneous {σ A B : Type} [CommSemiring A] [CommSemiring B]
    {φ : A →+* B} (hφ : Function.Surjective φ) (d : ℕ) :
    Function.Surjective fun f : homogeneousSubmodule σ A d ↦
      (⟨f.val.map φ, f.property.map φ⟩ : homogeneousSubmodule σ B d) :=
  fun ⟨_, hg⟩ ↦
    let ⟨f, hf, hfg⟩ := hg.exists_map_eq hφ
    ⟨⟨f, hf⟩, Subtype.ext hfg⟩

theorem rm_finrank_imageMod_eq_rmThetaRank (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {v : Valuation ℂ ℝ≥0} {k : Type} [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ)
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r) (c : RMLevelIndex P e (r * r * n)) (j : ℕ)
    (J : Ideal (MvPolynomial (RMLevelIndex P e (r * r * n)) k))
    (h_ideal : ∀ f : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j),
      f.val.map φ ∈ J ↔ RMIsSmallForm P e n r τ v c j f) :
    Module.finrank k (imageMod J (homogeneousSubmodule (RMLevelIndex P e (r * r * n)) k (r ^ j))) =
      rmThetaRank P e n r j := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he hN0
  let red : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j) →ₛₗ[φ]
      MvPolynomial (RMLevelIndex P e (r * r * n)) k ⧸ J :=
    { toFun f := Ideal.Quotient.mk J (f.val.map φ)
      map_add' := by simp
      map_smul' a f := by
        have h_alg :
            algebraMap k (MvPolynomial (RMLevelIndex P e (r * r * n)) k ⧸ J) (φ a) =
              Ideal.Quotient.mk J (C (φ a)) := rfl
        simp [Algebra.smul_def, h_alg] }
  have h_range : imageMod J (homogeneousSubmodule (RMLevelIndex P e (r * r * n)) k (r ^ j)) =
      span k (Set.range red) := by
    rw [← (imageMod ..).span_eq, map_coe, Set.image_eq_range,
      ← (rm_surjective_map_homogeneous hφ _).range_comp]
    rfl
  have h_zero (f : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j)) :
      red f = 0 ↔
        LatticeForm.thetaNorm (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ) v
            (aeval (rmLevelThetaCoord P e n r τ) f.val) <
          LatticeForm.thetaNorm (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ) v
            (rmLevelThetaCoord P e n r τ c ^ r ^ j) := by
    rw [thetaNorm_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.trans (h_ideal f)
  have h_ball :
      ((aeval (rmLevelThetaCoord P e n r τ)).toLinearMap.domRestrict
          (homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j))).range =
        HasGoodReduction.normBall (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ)
            (rmMultiplier e (r * r * n) τ ^ r ^ j) v
          (rmLevelThetaCoord P e n r τ c ^ r ^ j) :=
    rm_range_aeval_eq_normBall P he hn hr τ G c j
  rw [h_range, (G.pow j).finrank_reduction_eq
    (thetaSpace.pow (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ c) _)
    (pow_ne_zero _ (rmLevelThetaCoord_ne_zero P he hn hr τ c)) h_ball hφ h_zero]
  exact finrank_thetaSpace_pow_nsmul P he hn.pos.ne' hr.pos.ne' τ j

theorem rmLevelLift_represents_dualLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {i j : ℕ} (hj : j ≤ i) {u : RMComplexSpace F}
    (hu : u ∈ rmDualLattice P e (r ^ j * (r * r * n)) τ) :
    ∃ l : RMLevelIndex P e (r ^ i * (r * r * n)), rmLevelLift P e (r ^ i * (r * r * n)) τ l - u ∈ rmLattice P τ := by
  have hM : r ^ i * (r * r * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne')
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  exact exists_rmLevelLift_sub_mem P he hM τ
    (rmDualLattice_le_of_dvd P e (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow r hj) _) τ hu)

theorem rmIsCutOutAt_reduction (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (i : ℕ) {v : Valuation ℂ ℝ≥0} {k : Type} [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ)
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r)
    {q : RMComplexSpace F → RMLevelIndex P e (r * r * n) → v.valuationSubring}
    {p : RMLevelIndex P e (r ^ i * (r * r * n)) → RMLevelIndex P e (r * r * n) → v.valuationSubring}
    (hq : ∀ z : RMComplexSpace F, IsIntegralCoords (fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s z) (q z))
    (hp : ∀ l : RMLevelIndex P e (r ^ i * (r * r * n)),
      IsIntegralCoords (fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ l)) (p l))
    {S : AlgebraicGeometry.Scheme.{0}} {t : AlgebraicGeometry.Spec (CommRingCat.of k) ⟶ S}
    {N : RMLevelIndex P e (r ^ i * (r * r * n)) → LineBundle S (RMLevelIndex P e (r * r * n))}
    (hN : ∀ l : RMLevelIndex P e (r ^ i * (r * r * n)), (N l).IsHomogeneousCoords t fun s : RMLevelIndex P e (r * r * n) ↦ φ (p l s)) :
    IsCutOutAt r i (rmThetaRank P e n r) N t (Set.range fun z : RMComplexSpace F ↦ φ ∘ q z) := by
  intro chart h_chart c
  let J : Ideal (MvPolynomial (RMLevelIndex P e (r * r * n)) k) :=
    ⨅ pt ∈ {pt ∈ Set.range (fun z : RMComplexSpace F ↦ φ ∘ q z) | pt c ≠ 0},
      RingHom.ker (MvPolynomial.eval fun s : RMLevelIndex P e (r * r * n) ↦ pt s / pt c)
  have h_ideal (j : ℕ)
      (f : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j)) :
      f.val.map φ ∈ J ↔ RMIsSmallForm P e n r τ v c j f := by
    simp +contextual [J,
      rmIsSmallForm_iff_forall_eval_map_eq_zero_of_ne_zero P he hn hr τ hφ G hq,
      f.property.eval₂_const_mul, div_eq_inv_mul]
  have h_lift (d : ℕ) :
      Function.Surjective fun f : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring d ↦
        (⟨f.val.map φ, f.property.map φ⟩ : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) k d) :=
    rm_surjective_map_homogeneous hφ d
  refine ⟨by simp +contextual, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · exact rm_finrank_imageMod_eq_rmThetaRank P he hn hr τ hφ G c j J (h_ideal j)
  · have h_repr : ∀ u ∈ rmDualLattice P e (r ^ j * (r * r * n)) τ,
        ∃ l : RMLevelIndex P e (r ^ i * (r * r * n)),
          rmLevelLift P e (r ^ i * (r * r * n)) τ l - u ∈ rmLattice P τ :=
      fun _ hu ↦ rmLevelLift_represents_dualLattice P he hn hr τ hj hu
    intro f₀ hf₀
    obtain ⟨f, hf⟩ := h_lift (r ^ j) ⟨f₀, hf₀⟩
    obtain rfl : f.val.map φ = f₀ := congrArg Subtype.val hf
    refine (h_ideal j f).trans
      ((rmIsSmallForm_iff_forall_eval_map_eq_zero P he hn hr τ hφ G c j h_repr hp f).trans ?_)
    have h_unit (b : RMLevelIndex P e (r ^ i * (r * r * n))) : φ (p b (chart b)) ≠ 0 :=
      ((hN b (chart b)).left.mp (h_chart b)).ne_zero
    simp [hN _ _, h_unit, f.property.eval₂_const_mul, Function.comp_def, mul_comm (φ _)]

end Lib.HilbertModularForms.Geometry.Engine
