module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FiniteIndexUnitIntegral
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinChart
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinCuspLift
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugCuspLocus
import Lib.RingTheory.Jacobson.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Norm-Division Radical, Prime Containment, and Join Cusp-Locus Lifting

1. `coeff_mul_vanish_of_posNormInt_lt` & `coeff_pow_vanish_of_mem_augIdeal`:
   vanishing of powers of `augIdeal` below `posNormInt < n`.
2. `augIdeal_le_radical_span_normDivisionSystem`:
   `FormalRingQ0Lat.augIdeal O ≤ (Ideal.span (Set.range S.y)).radical`.
3. `augIdeal_le_prime_of_unitLe_normDivisionSystem`:
   for `U_sub ≤ U_big` finite index, any prime `Q` of `T_sub` containing the image of `S.y`
   contains `FormalRingQ0Lat.augIdeal O`.
4. `augCuspCharClosed_vanish_of_specializes`:
   if `z ∈ rmAugCuspCharLocus ∩ opens (Sum.inl 0)` specializes to `c` and `c ∉ opens (Sum.inl s)`,
   then `z ∉ opens (Sum.inl s)`.
5. `mem_rmAugCuspLocus_of_join`:
   extends `mem_rmAugCuspLocus_of_join_closed` to arbitrary points `z : C0_j.scheme.left`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial New New.ProjSpace
  New.Variety.ThetaNull NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Pointwise Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section NormDivisionRadical

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Product coefficient vanishing below `a + b` in `posNormInt`. -/
theorem coeff_mul_vanish_of_posNormInt_lt
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O]
    {f g : FormalRingQ0Lat L M_hi hL_hi U hU hUL O} {a b : ℕ}
    (hf : ∀ lam, posNormInt M_hi lam < a → f.1.1.coeff lam = 0)
    (hg : ∀ lam, posNormInt M_hi lam < b → g.1.1.coeff lam = 0)
    (lam : PosSupport M_hi) (hlam : posNormInt M_hi lam < a + b) :
    (f * g).1.1.coeff lam = 0 := by
  change ∑ p ∈ posPairs M_hi lam, f.1.1.coeff p.1 * g.1.1.coeff p.2 = 0
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hadd : PosSupport.add p.1 p.2 = lam := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
  have hge : posNormInt M_hi p.1 + posNormInt M_hi p.2 ≤ posNormInt M_hi lam := by
    rw [← hadd]; exact posNormInt_add_ge M_hi p.1 p.2
  by_cases h1 : posNormInt M_hi p.1 < a
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

/-- If `f ∈ augIdeal`, then `(f ^ n).coeff lam = 0` for all `posNormInt lam < n`. -/
theorem coeff_pow_vanish_of_mem_augIdeal
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O]
    {f : FormalRingQ0Lat L M_hi hL_hi U hU hUL O}
    (hf : f ∈ FormalRingQ0Lat.augIdeal O) (n : ℕ) :
    ∀ lam : PosSupport M_hi, posNormInt M_hi lam < n → (f ^ n).1.1.coeff lam = 0 := by
  induction n with
  | zero => intro _ hlam; omega
  | succ n ih =>
    intro lam hlam
    rw [pow_succ]
    refine coeff_mul_vanish_of_posNormInt_lt ih (fun μ hμ ↦ ?_) lam hlam
    have hμ0 : μ = PosSupport.zero M_hi := (posNormInt_eq_zero_iff M_hi μ).mp (by omega)
    rw [hμ0]
    exact hf

/-- Every element of `augIdeal` has a power in `Ideal.span (Set.range S.y)`. -/
theorem augIdeal_le_radical_span_normDivisionSystem
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {O : Type*} [CommRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U hU hUL O K) :
    FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU)
      (hUL := hUL) O ≤ (Ideal.span (Set.range S.y)).radical := by
  obtain ⟨B₀, -, hinner⟩ := normDivision_inner S
  intro f hf
  obtain ⟨g, hg⟩ := hinner (f ^ B₀) (coeff_pow_vanish_of_mem_augIdeal hf B₀)
  refine ⟨B₀, ?_⟩
  rw [hg]
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

private def unitAut
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub U_big : Subgroup (𝓞 F)ˣ} (hU_le : U_sub ≤ U_big)
    {hU_big : U_big ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_big : ∀ u ∈ U_big, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] (u : U_big) :
    FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
        (fun v hv ↦ hUL_big v (hU_le hv)) R →+*
      FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
        (fun v hv ↦ hUL_big v (hU_le hv)) R where
  toFun f :=
    ⟨⟨FormalQSeries.smulUnit u.1 (hU_big u.2) f.1.1, fun v ↦ by
      ext ν
      have hcomm : PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2))
          (PosSupport.smulUnit v.1⁻¹ (inv_mem (hU_big (hU_le v.2))) ν) =
          PosSupport.smulUnit v.1⁻¹ (inv_mem (hU_big (hU_le v.2)))
          (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) ν) := by
        apply Subtype.ext
        change ((u.1⁻¹ : (𝓞 F)ˣ) : F) * (((v.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1) =
          ((v.1⁻¹ : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1)
        ring
      change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2))
        (PosSupport.smulUnit v.1⁻¹ (inv_mem (hU_big (hU_le v.2))) ν)) =
        f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) ν)
      rw [hcomm]
      exact congrArg (fun g : FormalQSeries F M_hi R ↦ g.coeff _) (f.1.2 v)⟩,
    fun ν hν ↦ by
      change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) ν) = 0
      refine f.2 _ fun hmem ↦ hν ?_
      have h := hUL_big u.1 u.2 _ hmem
      have h1 : ((u.1 : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1) = ν.1 := by
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
      rwa [show ((PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) ν).1) =
        (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1) from rfl, h1] at h⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_zero' := Subtype.ext (Subtype.ext (map_zero _))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

/-- For `U_sub ≤ U_big` finite index, any prime ideal `Q` of `T_sub` containing
`formalRingQ0LatOfUnitLe hU_le O '' Set.range S.y` contains `FormalRingQ0Lat.augIdeal O`. -/
theorem augIdeal_le_prime_of_unitLe_normDivisionSystem
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub U_big : Subgroup (𝓞 F)ˣ} (hU_le : U_sub ≤ U_big)
    {hU_big : U_big ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_big : ∀ u ∈ U_big, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    [U_big.FiniteIndex] [(U_sub.subgroupOf U_big).FiniteIndex]
    {O : Type*} [CommRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U_big hU_big hUL_big O K)
    {Q : Ideal (FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
      (fun u hu ↦ hUL_big u (hU_le hu)) O)} [Q.IsPrime]
    (hQ : formalRingQ0LatOfUnitLe (L := L) (M_hi := M_hi) (hL_hi := hL_hi) hU_le
      (hU_big := hU_big) (hUL_big := hUL_big) O '' Set.range S.y ⊆ Q) :
    FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U_sub) (hU := hU_le.trans hU_big) (hUL := fun u hu ↦ hUL_big u (hU_le hu)) O ≤ Q := by
  let incl := formalRingQ0LatOfUnitLe (L := L) (M_hi := M_hi) (hL_hi := hL_hi) hU_le
    (hU_big := hU_big) (hUL_big := hUL_big) O
  have hQ_big : FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U_big) (hU := hU_big) (hUL := hUL_big) O ≤ Q.comap incl := by
    have hspan : Ideal.span (Set.range S.y) ≤ Q.comap incl :=
      Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hQ ⟨S.y j, ⟨j, rfl⟩, rfl⟩
    exact (augIdeal_le_radical_span_normDivisionSystem S).trans
      ((Ideal.radical_mono hspan).trans (Ideal.IsPrime.radical (Ideal.comap_isPrime incl Q)).le)
  let H := U_sub.subgroupOf U_big
  let _ : Finite (U_big ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (U_big ⧸ H) := Fintype.ofFinite _
  let aut := unitAut (L := L) (M_hi := M_hi) (hL_hi := hL_hi) hU_le
    (hU_big := hU_big) (hUL_big := hUL_big) O
  have haut_mul (u v : U_big) (f) : aut (u * v) f = aut u (aut v f) := by
    apply Subtype.ext; apply Subtype.ext; ext ν
    change f.1.1.coeff (PosSupport.smulUnit (u.1 * v.1)⁻¹ _ ν) =
      f.1.1.coeff (PosSupport.smulUnit v.1⁻¹ _ (PosSupport.smulUnit u.1⁻¹ _ ν))
    congr 1; apply Subtype.ext
    change (((u.1 * v.1)⁻¹ : (𝓞 F)ˣ) : F) * ν.1 =
      ((v.1⁻¹ : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1)
    rw [mul_inv_rev, Units.val_mul, map_mul, mul_assoc]
  have haut_sub {u : U_big} (hu : u ∈ H) (f) : aut u f = f :=
    Subtype.ext (Subtype.ext (f.1.2 ⟨u.1, hu⟩))
  have haut_eq_of_mk {u v : U_big}
      (h : (QuotientGroup.mk u : U_big ⧸ H) = QuotientGroup.mk v) (f) :
      aut u f = aut v f := by
    have hmem : u⁻¹ * v ∈ H := QuotientGroup.eq.mp h
    have hv : v = u * (u⁻¹ * v) := by group
    rw [hv, haut_mul, haut_sub hmem]
  intro f hf
  let P : Polynomial _ := ∏ q : U_big ⧸ H, (Polynomial.X - Polynomial.C (aut (Quotient.out q) f))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_eval : Polynomial.eval f P = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : U_big ⧸ H)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : Quotient.out (1 : U_big ⧸ H) ∈ H :=
      (QuotientGroup.eq_one_iff _).mp (Quotient.out_eq (1 : U_big ⧸ H))
    rw [haut_sub h1, sub_self]
  have hP_inv (u : U_big) : P.map (aut u) = P := by
    dsimp only [P]; rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun q _ ↦ QuotientGroup.mk u * q) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun q _ ↦ ⟨(QuotientGroup.mk u)⁻¹ * q, Finset.mem_univ _, mul_inv_cancel_left _ _⟩)
      fun q _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← haut_mul]
    congr 2; refine haut_eq_of_mk ?_ f
    change QuotientGroup.mk (u * Quotient.out q) = QuotientGroup.mk (Quotient.out (QuotientGroup.mk u * q))
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have hcoeff_inv (k : ℕ) (u : U_big) :
      FormalQSeries.smulUnit u.1 (hU_big u.2) (P.coeff k).1.1 = (P.coeff k).1.1 := by
    have h := congrArg (fun Q' ↦ (Q'.coeff k).1.1) (hP_inv u)
    rwa [Polynomial.coeff_map] at h
  let liftC (k : ℕ) : FormalRingQ0Lat L M_hi hL_hi U_big hU_big hUL_big O :=
    ⟨⟨(P.coeff k).1.1, fun u ↦ hcoeff_inv k u⟩, (P.coeff k).2⟩
  have hconst_aut (u : U_big) : FormalRingQ0Lat.constCoeffHom O (aut u f) = 0 := by
    change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) (PosSupport.zero M_hi)) = 0
    rw [show PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) (PosSupport.zero M_hi) =
        PosSupport.zero M_hi from Subtype.ext (by simp [PosSupport.smulUnit, PosSupport.zero])]
    exact hf
  have hP_map_const : P.map (FormalRingQ0Lat.constCoeffHom O) =
      Polynomial.X ^ Fintype.card (U_big ⧸ H) := by
    dsimp only [P]
    rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hconst_aut, map_zero, sub_zero]
    simp [Finset.prod_const]
  have hcoeff_mem_Q (k : ℕ) (hk : k < Fintype.card (U_big ⧸ H)) : P.coeff k ∈ Q := by
    have hck : liftC k ∈ FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U_big) (hU := hU_big) (hUL := hUL_big) O := by
      change (P.coeff k).1.1.coeff (PosSupport.zero M_hi) = 0
      change FormalRingQ0Lat.constCoeffHom O (P.coeff k) = 0
      rw [← Polynomial.coeff_map, hP_map_const, Polynomial.coeff_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne
    exact hQ_big hck
  let _ : Nontrivial (FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
      (fun u hu ↦ hUL_big u (hU_le hu)) O) :=
    ⟨⟨1, 0, fun h ↦ ‹Q.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ Q.zero_mem))⟩⟩
  have hdeg : P.natDegree = Fintype.card (U_big ⧸ H) := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hpow_eq : f ^ Fintype.card (U_big ⧸ H) =
      - ∑ k ∈ Finset.range (Fintype.card (U_big ⧸ H)), P.coeff k * f ^ k := by
    have hev := hP_eval
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ,
      show P.coeff (Fintype.card (U_big ⧸ H)) = 1 from hdeg ▸ hP_monic.leadingCoeff, one_mul] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hpow_mem : f ^ Fintype.card (U_big ⧸ H) ∈ Q := by
    rw [hpow_eq]
    exact Q.neg_mem (Q.sum_mem fun k hk ↦
      Q.mul_mem_right _ (hcoeff_mem_Q k (Finset.mem_range.mp hk)))
  exact ‹Q.IsPrime›.mem_of_pow_mem _ hpow_mem

end NormDivisionRadical

section AugCuspLocusSpec

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If `z ∈ rmAugCuspCharLocus O T ∩ opens (Sum.inl 0)` specializes to `c`, then every coordinate
`Sum.inl s` vanishing at `c` also vanishes at `z`. -/
theorem augCuspCharClosed_vanish_of_specializes
    {O : Type} [CommRing O] {T : Type} [AddCommGroup T] [Fintype T]
    {z c : (ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O) : Scheme.{0})}
    (hz : z ∈ rmAugCuspCharLocus O T)
    (hz0 : (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) z ∈
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl 0))
    (hzc : z ⤳ c) {s : T}
    (hcs : (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) c ∉
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl s)) :
    (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) z ∉
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl s) := by
  rcases hz with hz_star | hz_even
  · exact absurd hz0 (mem_rmAugStarClosed_not_mem_chart_inl hz_star 0)
  · simp only [Set.mem_iUnion] at hz_even
    obtain ⟨H, _, a, hz_cl⟩ := hz_even
    let m : ℕ := 2 * Fintype.card T
    let m' : ℕ := 8 * Fintype.card T
    have hm : 0 < m := mul_pos two_pos Fintype.card_pos
    have hm' : 0 < m' := mul_pos (by norm_num) Fintype.card_pos
    have hc_cl : c ∈ augCuspCharClosed O H a m m' :=
      (isClosed_augCuspCharClosed O H a m m').closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hz_cl) (specializes_iff_mem_closure.mp hzc)
    refine augCuspCharClosed_not_mem_chart_inl_of_notMem hz_cl fun hs ↦ ?_
    obtain ⟨h, hh, rfl⟩ := hs
    let I := ((Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit))
      c).asHomogeneousIdeal.toIdeal
    have h_gen : (MvPolynomial.X (Sum.inl (a + h)) * MvPolynomial.X (Sum.inl (a + -h))) ^ m -
        (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inl (a + (h + -h)))) ^ m ∈
        (augCuspCharHomogIdeal H a m m' : Set (MvPolynomial (T ⊕ Unit) ℤ)) :=
      Ideal.subset_span (Or.inl (Or.inr ⟨⟨h, hh⟩, ⟨-h, H.neg_mem hh⟩, rfl⟩))
    have hs_mem : MvPolynomial.X (Sum.inl (a +ᵥ h)) ∈ I := by
      simpa [ProjSpace.hyperplaneBundle, ProjectiveSpectrum.mem_basicOpen, I] using hcs
    have hprod_mem : (MvPolynomial.X (Sum.inl (a + h)) *
        MvPolynomial.X (Sum.inl (a + -h))) ^ m ∈ I :=
      I.pow_mem_of_mem (I.mul_mem_right _ (by simpa [vadd_eq_add, add_comm] using hs_mem)) m hm
    have ha_pow : (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inl a)) ^ m ∈ I := by
      have hsub := I.sub_mem hprod_mem (hc_cl h_gen)
      simpa [add_neg_cancel, add_zero] using hsub
    have ha_mem : MvPolynomial.X (Sum.inl a) ∈ I :=
      (((Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit))
        c).isPrime.mem_or_mem
          (((Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit))
            c).isPrime.mem_of_pow_mem m ha_pow)).elim id id
    exact augCuspCharClosed_subset_chart_a O H a hm hm' hc_cl
      (by simpa [ProjSpace.hyperplaneBundle, ProjectiveSpectrum.mem_basicOpen, I] using ha_mem)

/-- Extension of `HigherLevelJoinCuspLift.mem_rmAugCuspLocus_of_join_closed` to ALL points
`z : C0_j.scheme.left`. -/
theorem mem_rmAugCuspLocus_of_join
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    {par : ThetaHigherLevelParams P he hn hr hr3 i p}
    {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
    {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) {z : C0_j.scheme.left}
    (hr_cusp : (joinNullProjR C0_j).left z ∈ rmAugCuspLocus MD.C0_r) :
    let _ := MD.instFin_big
    (joinNullProjBig C0_j).left z ∈ rmAugCuspLocus MD.C0_big := by
  intro _
  let _ := MD.instNeZero_Mbig
  by_contra hz_not
  let Bad : Set C0_j.scheme.left :=
    closure {z} ∩ ((joinNullProjBig C0_j).left ⁻¹' (rmAugCuspLocus MD.C0_big)ᶜ)
  have hBad_lc : IsLocallyClosed Bad :=
    isClosed_closure.isLocallyClosed.inter
      ((isClosed_rmAugCuspLocus MD.C0_big).isOpen_compl.preimage
        (joinNullProjBig C0_j).left.continuous).isLocallyClosed
  have _ : IsProper C0_j.scheme.hom := isProper_joinNull C0_j
  have hftZ : @Algebra.FiniteType ℤ (JoinOBig MD) _ _ (Ring.toIntAlgebra _) :=
    finiteType_int_cycAway_ringInt _ _
  obtain ⟨z₀, ⟨hz₀_cl_z, hz₀_not⟩, hz₀_closed⟩ :=
    @Lib.RingTheory.Jacobson.exists_isClosed_singleton_mem_of_locallyClosed _ _ _ hftZ
      C0_j.scheme.hom _ _ hBad_lc ⟨z, subset_closure rfl, hz_not⟩
  have hzz₀ : z ⤳ z₀ := specializes_iff_mem_closure.mpr hz₀_cl_z
  have hr_z₀ : (joinNullProjR C0_j).left z₀ ∈ rmAugCuspLocus MD.C0_r :=
    (isClosed_rmAugCuspLocus MD.C0_r).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hr_cusp)
      (specializes_iff_mem_closure.mp (hzz₀.map (joinNullProjR C0_j).left.continuous))
  exact hz₀_not (mem_rmAugCuspLocus_of_join_closed C0_j hz₀_closed hr_z₀)

end AugCuspLocusSpec

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
