module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.CuspThetaZDeriv
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.JacobianUnit
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Standard `∞` RM Theta `z`-Derivative Formal `q`-Series (`P3.ThetaZDeriv`)

1. `rmLevelThetaZDerivQSeries`: formal `q`-series of `(2πi)⁻¹ ∂_{e⁻¹ b''} θ_s(τ, z)|_{z=0}`
   over any commutative ring `R` with unit `ζ : Rˣ`.
2. `rmLevelThetaZDerivQSeries_zero`: vanishes identically at `s = 0` over any `R` (incl. char 2).
3. `rmLevelThetaZDerivQSeries_map`: functorial under ring homomorphisms `R →+* S`.
4. `rmLevelThetaZDerivQSeries_voronoi_support` & `rmLevelThetaZDerivQSeries_voronoi_coeff`:
   coset support and exact leading term matching `invMulP_pairing P he c b''` (`u_k = 1`).
-/

@[expose] public section

noncomputable section

open NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section ThetaZDerivSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Formal `q`-series of `(2πi)⁻¹ ∂_{e⁻¹ b''} (rmLevelThetaCoord)|_{z=0}`
over any commutative ring `R` equipped with a root of unity `ζ : Rˣ`. -/
def rmLevelThetaZDerivQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (s : RMLevelIndex P e (r * r * n)) (b'' : F) {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R where
  coeff ν := ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s ν.1).toFinset,
    ((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) +
        (r : F) * rmLevelU0 P e (r * r * n) s) * b'')).num : R) *
      ((ζ ^ rmLevelPhaseInt P e n r s x : Rˣ) : R)

theorem rmLevelThetaZDerivQSeries_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (s : RMLevelIndex P e (r * r * n)) (b'' : F) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (ζ : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmLevelThetaZDerivQSeries P he hn hr s b'' ζ) =
      rmLevelThetaZDerivQSeries P he hn hr s b'' (Units.map φ.toMonoidHom ζ) := by
  ext ν; change φ (∑ x ∈ _, _) = ∑ x ∈ _, _; rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, map_intCast]
  have h : ∀ u : Rˣ, φ (u : R) = ((Units.map φ.toMonoidHom u : Sˣ) : S) := fun _ ↦ rfl
  rw [h, map_zpow]

theorem rmLevelThetaZDerivQSeries_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (b'' : F) {R : Type*} [CommRing R] (ζ : Rˣ) :
    rmLevelThetaZDerivQSeries P he hn hr 0 b'' ζ = 0 := by
  classical
  ext ν
  change ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0 ν.1).toFinset, _ = 0
  have hcoeff : ((n : F) / 2) * e ≠ 0 :=
    mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn.pos.ne') two_ne_zero)
      (ne_zero_of_isTotallyPositive he.2.1)
  have hu0 : rmLevelU0 P e (r * r * n) 0 = 0 := by simp [rmLevelU0]
  have hu1 : rmLevelU1 P e (r * r * n) 0 = 0 := by simp [rmLevelU1]
  let S := (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0 ν.1).toFinset
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmLevelQuadExp, hu0, mul_zero,
      add_zero] at hx ⊢
    simpa [neg_sq] using hx
  have hterm (x : 𝓞 F) :
      ((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) + (r : F) * rmLevelU0 P e (r * r * n) 0) *
          b'')).num : R) * ((ζ ^ rmLevelPhaseInt P e n r 0 x : Rˣ) : R) =
        ((Algebra.trace ℚ F (((r * n : ℕ) : F) * (x : F) * b'')).num : R) := by
    have hph : rmLevelPhaseInt P e n r 0 x = 0 := by simp [rmLevelPhaseInt, hu0, hu1]
    simp [hu0, hph]
  rcases S.eq_empty_or_nonempty with h_emp | ⟨x₀, hx₀⟩
  · change ∑ x ∈ S, _ = 0; rw [h_emp, Finset.sum_empty]
  · by_cases hx0 : x₀ = 0
    · have hS : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx0 ▸ hx₀, fun x hx ↦ by
        simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmLevelQuadExp, hu0, mul_zero,
          add_zero] at hx hx₀
        subst hx0
        have hx' : (x : F) ^ 2 = 0 :=
          mul_left_cancel₀ hcoeff (by simpa [ZeroMemClass.coe_zero] using hx.trans hx₀.symm)
        exact Subtype.ext (sq_eq_zero_iff.mp hx')⟩
      rw [show (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0 ν.1).toFinset = S from rfl,
        hS, Finset.sum_singleton, hterm 0]; simp
    · have hne : x₀ ≠ -x₀ := fun h ↦ hx0 <| by
        have h' : (x₀ : F) = -(x₀ : F) := congrArg Subtype.val h
        exact Subtype.ext (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp h'))
      have hS : S = {x₀, -x₀} := by
        refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmLevelQuadExp, hu0, mul_zero,
            add_zero] at hx hx₀
          have hsq : (x : F) ^ 2 = (x₀ : F) ^ 2 := mul_left_cancel₀ hcoeff (hx.trans hx₀.symm)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext (by
              change (x : F) = ((-x₀ : 𝓞 F) : F); rw [show ((-x₀ : 𝓞 F) : F) = -(x₀ : F) from rfl, h]))))
        · rcases Finset.mem_insert.mp hx with rfl | hmem
          · exact hx₀
          · rw [Finset.mem_singleton.mp hmem]; exact hneg x₀ hx₀
      rw [show (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0 ν.1).toFinset = S from rfl,
        hS, Finset.sum_pair hne, hterm x₀, hterm (-x₀)]
      have hneg_tr : ((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((-x₀ : 𝓞 F) : F) * b'')).num : ℤ) =
          -((Algebra.trace ℚ F (((r * n : ℕ) : F) * (x₀ : F) * b'')).num : ℤ) := by
        rw [show ((-x₀ : 𝓞 F) : F) = -(x₀ : F) from rfl]
        simp only [mul_neg, neg_mul, map_neg]
        rfl
      rw [hneg_tr, Int.cast_neg, add_neg_cancel]

theorem rmLevelThetaZDerivQSeries_voronoi_support (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (c : ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (b'' : F) {R : Type*} [CommRing R] (ζ : Rˣ)
    {μ : PosSupport (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))}
    (s_c : RMLevelIndex P e (r * r * n))
    (hs_c : (r : F) * rmLevelU0 P e (r * r * n) s_c - ((r * n : ℕ) : ℚ)⁻¹ • (c : F) ∈
      ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hμ : (rmLevelThetaZDerivQSeries P he hn hr s_c b'' ζ).coeff μ ≠ 0) :
    ∃ x ∈ (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ),
      μ.1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F) + x) ^ 2 := by
  classical
  change ∑ x ∈ _, _ ≠ 0 at hμ
  obtain ⟨x, hx, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Set.Finite.mem_toFinset] at hx
  have hx_mem : (x : F) ∈ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩
  refine ⟨(x : F) + ((r : F) * rmLevelU0 P e (r * r * n) s_c - ((r * n : ℕ) : ℚ)⁻¹ • (c : F)),
    Submodule.add_mem _ hx_mem hs_c, ?_⟩
  rw [← hx, rmLevelQuadExp, Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  congr 1; ring

theorem rmLevelThetaZDerivQSeries_voronoi_coeff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (c : ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hc : (c : F) ∈ voronoiSet
      (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
      (((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
      (traceForm e) (r * n : ℕ))
    (b'' : ((dualInvMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    {R : Type*} [CommRing R] (ζ : Rˣ)
    (s_c : RMLevelIndex P e (r * r * n)) (hs2 : s_c.2 = 0)
    (hs_c : (r : F) * rmLevelU0 P e (r * r * n) s_c - ((r * n : ℕ) : ℚ)⁻¹ • (c : F) ∈
      ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (ν : PosSupport (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')))
    (hν : ν.1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F)) ^ 2) :
    (rmLevelThetaZDerivQSeries P he hn hr s_c b''.1 ζ).coeff ν =
      ((invMulP_pairing P he c b'' : ℤ) : R) := by
  classical
  obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (Submodule.neg_mem _ hs_c)
  have hx₀' : ((x₀ : 𝓞 F) : F) = ((r * n : ℕ) : ℚ)⁻¹ • (c : F) -
      (r : F) * rmLevelU0 P e (r * r * n) s_c := by
    have h := congrArg id hx₀
    change ((x₀ : 𝓞 F) : F) = -((r : F) * rmLevelU0 P e (r * r * n) s_c -
      ((r * n : ℕ) : ℚ)⁻¹ • (c : F)) at h
    rw [h]; ring
  have hfin : (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s_c ν.1).toFinset = {x₀} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      change rmLevelQuadExp P e n r s_c x₀ = ν.1
      have hν' : ν.1 = ((n : F) / 2) * e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F)) ^ 2 := by
        simpa [Rat.smul_def] using hν
      rw [rmLevelQuadExp, hx₀', hν', Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      congr 1; ring
    · rw [Set.Finite.mem_toFinset] at hx
      let y : F := (x : F) + ((r : F) * rmLevelU0 P e (r * r * n) s_c - ((r * n : ℕ) : ℚ)⁻¹ • (c : F))
      have hy_mem : y ∈ (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) :=
        Submodule.add_mem _ ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩) hs_c
      by_cases hy0 : y = 0
      · exact Subtype.ext (by change ((x : 𝓞 F) : F) = ((x₀ : 𝓞 F) : F); rw [hx₀']; linear_combination hy0)
      · exfalso
        have hlt := unique_min_of_mem_voronoiSet (traceForm_symm e) (traceForm_pos he.2.1) hc y
          hy_mem hy0
        have heq_q : ((n : F) / 2) * e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F) + y) ^ 2 =
            ((n : F) / 2) * e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F)) ^ 2 := by
          have hν' : ν.1 = ((n : F) / 2) * e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F)) ^ 2 := by
            simpa [Rat.smul_def] using hν
          rw [← hν', ← hx, rmLevelQuadExp]; congr 1; dsimp only [y]; ring
        have htr := congrArg (Algebra.trace ℚ F) heq_q
        have hf (z : F) : Algebra.trace ℚ F (((n : F) / 2) * e * z ^ 2) =
            ((n : ℚ) / 2) * traceForm e z z := by
          rw [show ((n : F) / 2) * e * z ^ 2 = ((n : ℚ) / 2) • (e * z * z) by
            rw [Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; ring,
            map_smul, smul_eq_mul, traceForm_apply]
        rw [hf, hf] at htr
        have hn_pos : (0 : ℚ) < (n : ℚ) / 2 := half_pos (Nat.cast_pos.mpr hn.pos)
        exact hlt.ne (mul_left_cancel₀ hn_pos.ne' htr).symm
  have hu1 : rmLevelU1 P e (r * r * n) s_c = 0 := by simp [rmLevelU1, hs2]
  have hph : rmLevelPhaseInt P e n r s_c x₀ = 0 := by simp [rmLevelPhaseInt, hu1]
  change ∑ x ∈ _, _ = _
  rw [hfin, Finset.sum_singleton, hph, zpow_zero, Units.val_one, mul_one]
  have hval : ((r * n : ℕ) : F) * ((x₀ : F) + (r : F) * rmLevelU0 P e (r * r * n) s_c) = (c : F) := by
    rw [hx₀', sub_add_cancel, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    have hrn : ((r * n : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hr.pos.ne' hn.pos.ne')
    field_simp [hrn]
  rw [hval]; rfl

end ThetaZDerivSeries

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
