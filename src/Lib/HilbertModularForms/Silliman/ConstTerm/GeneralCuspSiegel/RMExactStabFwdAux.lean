module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalRigidity
public import Lib.HilbertModularForms.Silliman.Rationality.UniformisationOrbit
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Auxiliary Uniformisation & Appell–Humbert Lemmas for `RMExactStabFwd` (`RMExactStabFwdAux`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex FractionalIdeal IsDedekindDomain Limits
  MonoidalCategory CartesianMonoidalCategory NumberField NumberField.InfinitePlace Over
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality
  New New.LineBundle New.ThetaTori New.Variety
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section ForwardAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma rmPeriodMap_mem_rmLattice_iff {𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {τ : HilbertHalfSpace F} {v : Fin 2 → F} :
    rmPeriodMap τ v ∈ rmLattice 𝔠 τ ↔ v ∈ polarizationLattice (𝔠 : FractionalIdeal (𝓞 F)⁰ F) := by
  refine ⟨?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
  rintro ⟨w, hw, hvw⟩
  obtain ⟨pl⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h0 := (rmCoord_rmPeriodMap τ w pl).1.symm.trans
    ((congrArg (rmCoordX τ pl) hvw).trans (rmCoord_rmPeriodMap τ v pl).1)
  have h1 := (rmCoord_rmPeriodMap τ w pl).2.symm.trans
    ((congrArg (rmCoordY τ pl) hvw).trans (rmCoord_rmPeriodMap τ v pl).2)
  have heq : w = v := funext fun j ↦ by
    fin_cases j
    · exact (realEmb pl).injective h0
    · exact (realEmb pl).injective h1
  exact heq ▸ hw

lemma rm_same_fiber_map
    {𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice 𝔠 p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex 𝔠 e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure 𝔠 he hn hr hr1 i ιO} (X : RMConcreteFamily 𝔠 he hn hr hr1 i ιO C)
    {η₁ η₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hη : η₂ = η₁)
    (u₁ : Uniformisation (X.fiber η₁) (RMComplexSpace F))
    (u₂ : Uniformisation (X.fiber η₂) (RMComplexSpace F))
    (hs₁ : ∀ d z, u₁.expMap (rmIntAction d z) = d • u₁.expMap z)
    (hs₂ : ∀ d z, u₂.expMap (rmIntAction d z) = d • u₂.expMap z)
    {B₁ : RealComplexForm (RMComplexSpace F)} {χ₁ : RMComplexSpace F → ℂ} {θ₁}
    {B₂ : RealComplexForm (RMComplexSpace F)} {χ₂ : RMComplexSpace F → ℂ} {θ₂}
    (hθ₁ : HasThetaCoords u₁.lattice (atGeneric u₁.expMap) (X.fiberBundle η₁) B₁ χ₁ θ₁)
    (hθ₂ : HasThetaCoords u₂.lattice (atGeneric u₂.expMap) (X.fiberBundle η₂) B₂ χ₂ θ₂)
    (s₁ s₂ : RMLevelIndex 𝔠 e (r ^ i * (r * r * n)) → RMComplexSpace F)
    (hsec₁ : ∀ ω, u₁.expMap (s₁ ω) = X.fiberSections η₁ ω)
    (hsec₂ : ∀ ω, u₂.expMap (s₂ ω) = X.fiberSections η₂ ω) :
    ∃ Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F,
      (∀ d z, Φ (rmIntAction d z) = rmIntAction d (Φ z)) ∧
      (∀ z ∈ u₁.lattice, Φ z ∈ u₂.lattice) ∧
      (∀ x y, B₂.riemannForm (Φ x) (Φ y) = B₁.riemannForm x y) ∧
      (∀ l ∈ u₁.lattice, χ₁ l = χ₂ (Φ l)) ∧
      (∀ ω, Φ (s₁ ω) - s₂ ω ∈ u₂.lattice) ∧
      (∀ z₁ z₂, (u₂.expMap z₂).left ≫ (X.toFamily η₂).left =
          (u₁.expMap z₁).left ≫ (X.toFamily η₁).left → Φ z₁ - z₂ ∈ u₂.lattice) := by
  subst hη
  obtain ⟨Φ, hΦ⟩ := u₂.universal u₁.expMap (u₁.immersive 0).1
  have hcomm : ∀ d z, Φ (rmIntAction d z) = rmIntAction d (Φ z) := fun d z ↦ by
    have hc : Φ.comp (rmIntAction d) = (rmIntAction d).comp Φ :=
      u₂.linear_ext fun y ↦ by simp only [ContinuousLinearMap.comp_apply, hΦ, hs₁, hs₂]
    exact congrArg (fun T : RMComplexSpace F →L[ℂ] RMComplexSpace F ↦ T z) hc
  have hlat : ∀ z ∈ u₁.lattice, Φ z ∈ u₂.lattice := fun z hz ↦ by
    rw [u₂.eq_zero_iff, hΦ]; exact (u₁.eq_zero_iff z).mp hz
  have hθ₂' := hθ₂.pull (e' := atGeneric u₁.expMap) (f := 𝟙 _) Φ
    (fun z ↦ by dsimp only [atGeneric_eq]; rw [Category.comp_id, hΦ]) hlat
  have hpic : (X.fiberBundle η₂).picClass = ((X.fiberBundle η₂).pull (𝟙 _)).picClass := by
    rw [← Pic.pull_picClass (X.fiberBundle η₂) (𝟙 _), Pic.pull_id]
  obtain ⟨w, hw⟩ := picClass_eq_iff.mp hpic
  have hper (l : RMComplexSpace F) (hl : l ∈ u₁.lattice) (z : RMComplexSpace F) :
      atGeneric u₁.expMap (z + l) = atGeneric u₁.expMap z := by
    rw [atGeneric, atGeneric, map_add, (u₁.eq_zero_iff l).mp hl, add_zero]
  obtain ⟨hrf, hχ, -⟩ := hθ₁.riemannForm_eq_of_isFrame hθ₂' hw (fun z ↦ (u₁.immersive z).1) hper
  refine ⟨Φ, hcomm, hlat, fun x y ↦ ?_, hχ, fun ω ↦ ?_, fun z₁ z₂ hz ↦ ?_⟩
  · have := congrArg (fun E : LinearMap.BilinForm ℝ (RMComplexSpace F) ↦ E x y) hrf
    simpa only [riemannForm_pullForm] using this.symm
  · rw [u₂.eq_zero_iff, map_sub, hΦ, hsec₁, hsec₂, sub_self]
  · rw [u₂.eq_zero_iff, map_sub, hΦ, sub_eq_zero]
    apply (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) η₂).pointEquiv.injective
    apply OverMorphism.ext
    rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply]
    exact hz.symm

lemma trace_even_of_rmMultiplier_eq {e : F} {N : ℕ} (hN : Odd N)
    {τ₁ τ₂ : HilbertHalfSpace F} {u u' : Fin 2 → F}
    (hmul : rmMultiplier e N τ₁ (rmPeriodMap τ₁ u) = rmMultiplier e N τ₂ (rmPeriodMap τ₂ u'))
    (hint : ∃ m₀ : ℤ, Algebra.trace ℚ F (e * (u' 0 * u' 1 - u 0 * u 1)) = m₀) :
    ∃ m : ℤ, Algebra.trace ℚ F (e * (u' 0 * u' 1 - u 0 * u 1)) = 2 * m := by
  rw [rmMultiplier, rmMultiplier, Complex.exp_eq_exp_iff_exists_int] at hmul
  obtain ⟨k, hk⟩ := hmul
  have hsum (τ : HilbertHalfSpace F) (v : Fin 2 → F) :
      (∑ w : InfinitePlace F,
        (((N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ v) *
          rmCoordY τ w (rmPeriodMap τ v) : ℝ) : ℂ)) =
      (((N : ℝ) * (Algebra.trace ℚ F (e * (v 0 * v 1)) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]; congr 1
    rw [← sum_realEmb_eq_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [(rmCoord_rmPeriodMap τ v w).1, (rmCoord_rmPeriodMap τ v w).2, map_mul, map_mul]; ring
  rw [hsum τ₁ u, hsum τ₂ u'] at hk
  have hpi : (Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hC : (((N : ℝ) * (Algebra.trace ℚ F (e * (u' 0 * u' 1)) : ℝ) : ℝ) : ℂ) -
      (((N : ℝ) * (Algebra.trace ℚ F (e * (u 0 * u 1)) : ℝ) : ℝ) : ℂ) = -2 * (k : ℂ) :=
    mul_left_cancel₀ hpi (by linear_combination -hk)
  have hR : (N : ℝ) * (Algebra.trace ℚ F (e * (u' 0 * u' 1 - u 0 * u 1)) : ℝ) = -2 * (k : ℝ) := by
    have h1 : (N : ℝ) * (Algebra.trace ℚ F (e * (u' 0 * u' 1)) : ℝ) -
        (N : ℝ) * (Algebra.trace ℚ F (e * (u 0 * u 1)) : ℝ) = -2 * (k : ℝ) :=
      Complex.ofReal_injective (by push_cast at hC ⊢; exact hC)
    rw [mul_sub, map_sub, Rat.cast_sub, mul_sub]; exact h1
  have hQ : (N : ℚ) * Algebra.trace ℚ F (e * (u' 0 * u' 1 - u 0 * u 1)) = -2 * (k : ℚ) := by
    exact_mod_cast hR
  obtain ⟨m₀, hm₀⟩ := hint
  rw [hm₀] at hQ
  have hZ : (N : ℤ) * m₀ = -2 * k := by exact_mod_cast hQ
  have hcop : IsCoprime (2 : ℤ) (N : ℤ) := by
    obtain ⟨t, rfl⟩ := hN
    exact ⟨-t, 1, by push_cast; ring⟩
  obtain ⟨m, rfl⟩ : (2 : ℤ) ∣ m₀ := hcop.dvd_of_dvd_mul_left ⟨-k, by linarith⟩
  exact ⟨m, by rw [hm₀]; push_cast; ring⟩

lemma det_eq_sq_of_riemannForm_eq {e p_F : F} (he0 : e ≠ 0) {N : ℕ} (hN : N ≠ 0)
    {β : GL (Fin 2) F} (hβ_pos : β ∈ GL2Plus F) {τ : HilbertHalfSpace F}
    (hrf : ∀ x y, (rmAutomorphyForm e N (β • τ)).riemannForm
      (rmMoebiusMap p_F β τ x) (rmMoebiusMap p_F β τ y) =
      (rmAutomorphyForm e N τ).riemannForm x y) :
    (β.det : F) = p_F ^ 2 := by
  have htr (t : F) : Algebra.trace ℚ F (e * (p_F ^ 2 * (β.det : F)⁻¹ - 1) * t) = 0 := by
    have h := hrf (rmPeriodMap τ ![0, t]) (rmPeriodMap τ ![1, 0])
    rw [rmMoebiusMap_rmPeriodMap _ hβ_pos, rmMoebiusMap_rmPeriodMap _ hβ_pos,
      rmAutomorphyForm_riemannForm_periodMap, rmAutomorphyForm_riemannForm_periodMap] at h
    have hQ : Algebra.trace ℚ F (e * ((p_F • (![0, t] ᵥ* ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) 1 *
        (p_F • (![1, 0] ᵥ* ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) 0 -
        (p_F • (![0, t] ᵥ* ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) 0 *
        (p_F • (![1, 0] ᵥ* ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) 1)) =
        Algebra.trace ℚ F (e * (![0, t] 1 * ![1, 0] 0 - ![0, t] 0 * ![1, 0] 1)) := by
      rw [← Matrix.coe_units_inv β] at h
      exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN) h
    have hdet_inv : ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = (β.det : F)⁻¹ := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val]
    have harg : (p_F • (![0, t] ᵥ* ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) 1 *
        (p_F • (![1, 0] ᵥ* ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) 0 -
        (p_F • (![0, t] ᵥ* ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) 0 *
        (p_F • (![1, 0] ᵥ* ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) 1 =
        p_F ^ 2 * (β.det : F)⁻¹ * t := by
      rw [← hdet_inv, Matrix.det_fin_two]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]; ring
    rw [harg] at hQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero] at hQ
    rw [show e * (p_F ^ 2 * (β.det : F)⁻¹ - 1) * t =
      e * (p_F ^ 2 * (β.det : F)⁻¹ * t) - e * t by ring, map_sub, hQ, sub_self]
  by_contra hne
  let z := e * (p_F ^ 2 * (β.det : F)⁻¹ - 1)
  have hz : z ≠ 0 := mul_ne_zero he0 fun h0 ↦ hne <| by
    have h1 := congrArg (· * (β.det : F)) (sub_eq_zero.mp h0)
    rw [mul_assoc, inv_mul_cancel₀ β.det.ne_zero, mul_one, one_mul] at h1; exact h1.symm
  have h1 := htr z⁻¹
  have htr1 : Algebra.trace ℚ F (1 : F) = (Module.finrank ℚ F : ℚ) := by
    rw [← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  rw [show e * (p_F ^ 2 * (β.det : F)⁻¹ - 1) * z⁻¹ = 1 from mul_inv_cancel₀ hz, htr1] at h1
  exact (Module.finrank_pos (R := ℚ) (M := F)).ne' (Nat.cast_eq_zero.mp h1)

omit [NumberField.IsTotallyReal F] in
lemma sub_rmLevelLift_mem_polLattice (P : PolarizationData F) (c : NarrowClassGroup F)
    (e : F) (L : ℕ) {x y : F} (hx : x ∈ rmDualIdeal0 (P.t c) e L) (hy : y ∈ rmDualIdeal1 e L) :
    let ω : RMLevelIndex (P.t c) e L := (Submodule.Quotient.mk ⟨x, hx⟩, Submodule.Quotient.mk ⟨y, hy⟩)
    ![x, y] - rmLevelLiftVec (P.t c) e L ω ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  intro ω
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · change x - (if ω.1 = 0 then 0 else rmThetaLift (P.t c) e L ω.1) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
    by_cases h0 : ω.1 = 0
    · rw [ite_eq_left h0, sub_zero]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 (P.t c) e L))).mp h0
    · rw [ite_eq_right h0]
      exact (Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 (P.t c) e L))).mp
        (Quotient.out_eq ω.1).symm
  · rw [← coe_periodIdeal P c]
    change y - (if ω.2 = 0 then 0 else rmDualLift1 (P.t c) e L ω.2) ∈
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
    by_cases h0 : ω.2 = 0
    · rw [ite_eq_left h0, sub_zero]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 (P.t c)).submoduleOf (rmDualIdeal1 e L))).mp h0
    · rw [ite_eq_right h0]
      exact (Submodule.Quotient.eq ((rmLatIdeal1 (P.t c)).submoduleOf (rmDualIdeal1 e L))).mp
        (Quotient.out_eq ω.2).symm

end ForwardAux

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
