module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSepRing
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.IntegralClosure.MvPolynomial

/-!
# Finiteness and Normality of `finiteChart` and `Y₀` (`g = 1`)

Proves `moduleFinite_finiteChart_poly`, `finiteChart_finite_frac_ic_aux`, `isNoetherianRing_yZero`,
and `isNormalScheme_yZero` for `Y₀ := projectiveLineNormalization B.RLoc (jUnit hmN)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CongruenceSubgroup IsLocalRing TauCeti TauCeti.AlgebraicGeometry
  TauCeti.Ring
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FiniteChartAndNormality

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem aeval_jUnit_injective_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    Function.Injective (Polynomial.aeval (((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN)) :
      Polynomial B.RLoc →ₐ[B.RLoc] LOneK N m hmN) := by
  intro a b hab
  suffices h0 : ∀ r : Polynomial B.RLoc,
      Polynomial.aeval (((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN)) r = 0 → r = 0 from
    sub_eq_zero.mp (h0 (a - b) (by rw [map_sub, hab, sub_self]))
  intro r hr
  have hev : polyCycToLOneK hmN (r.map B.toCyclotomicField) = 0 := by
    simp only [polyCycToLOneK, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
    have hcomp : (cycFieldToLOneK hmN).comp B.toCyclotomicField =
        algebraMap B.RLoc (LOneK N m hmN) := by rw [halg]; rfl
    rw [hcomp]
    exact hr
  have hmap0 : r.map B.toCyclotomicField = 0 :=
    polyCycToLOneK_injective hmN (hev.trans (map_zero _).symm)
  ext n
  have hc := congrArg (fun f : Polynomial (CyclotomicField m ℚ) ↦ f.coeff n) hmap0
  exact B.toCyclotomicField_injective (by simpa [Polynomial.coeff_map] using hc)

/-- `Polynomial B.RLoc ≃ₐ[B.RLoc] Algebra.adjoin B.RLoc {↑(jUnit hmN)}`. -/
def polyEquivAdjoinJ_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    Polynomial B.RLoc ≃ₐ[B.RLoc]
      Algebra.adjoin B.RLoc {(((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN))} :=
  AlgEquiv.ofBijective
    ((Polynomial.aeval (((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN))).codRestrict _
      fun p ↦ Algebra.adjoin_singleton_eq_range_aeval B.RLoc
        (((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN)) ▸ ⟨p, rfl⟩)
    ⟨fun a b h ↦ aeval_jUnit_injective_aux B hmN halg (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, hq⟩ := hy
      exact ⟨q, Subtype.ext hq⟩⟩

/-- Canonical `B.RLoc`-algebra hom `B.RLoc[X] →ₐ[B.RLoc] finiteChart B.RLoc (jUnit hmN)`
sending `X ↦ (jUnit hmN).1`. -/
def polyToFin_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)] :
    Polynomial B.RLoc →ₐ[B.RLoc] projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN) where
  toFun p := ⟨Polynomial.aeval (((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN)) p, by
    let J : LOneK N m hmN := (jUnit hmN : (LOneK N m hmN)ˣ)
    have hp : Polynomial.aeval J p ∈ Algebra.adjoin B.RLoc {J} :=
      (Algebra.adjoin_singleton_eq_range_aeval B.RLoc J).symm ▸ ⟨p, rfl⟩
    exact ⟨Polynomial.X - Polynomial.C (⟨_, hp⟩ : Algebra.adjoin B.RLoc {J}),
      Polynomial.monic_X_sub_C _, by simp [J]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' _ := Subtype.ext (AlgHom.commutes _ _)

theorem finiteChart_finite_frac_ic_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    (let _ : Algebra (Polynomial B.RLoc)
        (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
      (polyToFin_aux B hmN).toRingHom.toAlgebra
    Module.Finite (Polynomial B.RLoc)
      (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))) ∧
    IsFractionRing (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (LOneK N m hmN) ∧
    IsIntegrallyClosed (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) := by
  let _ : Algebra (Polynomial B.RLoc)
      (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
    (polyToFin_aux B hmN).toRingHom.toAlgebra
  have _ : CharZero B.RLoc := ⟨fun a b h ↦ Nat.cast_injective (R := CyclotomicField m ℚ)
    (by simpa only [map_natCast] using congrArg B.toCyclotomicField h)⟩
  have _ : IsUniversallyJapanese B.RLoc := isUniversallyJapanese_of_pid_charZero B.RLoc
  have _ : IsJapanese B.RLoc := IsUniversallyJapanese.isJapanese_self
  let ePoly := polyEquivAdjoinJ_aux B hmN halg
  let _ : Algebra (Polynomial B.RLoc) (LOneK N m hmN) :=
    (Polynomial.aeval (((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN)) :
      Polynomial B.RLoc →ₐ[B.RLoc] LOneK N m hmN).toRingHom.toAlgebra
  let _ : Algebra (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) :=
    (ratFuncCycToLOneK hmN).toAlgebra
  have _ : FiniteDimensional (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) :=
    finiteDimensional_lOneK hmN
  let evRat : Polynomial B.RLoc →+* RatFunc (CyclotomicField m ℚ) :=
    (algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ))).comp
      (Polynomial.mapRingHom B.toCyclotomicField)
  have hevRat_eq (p : Polynomial B.RLoc) :
      ratFuncCycToLOneK hmN (evRat p) =
        Polynomial.aeval (((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN)) p := by
    simp only [evRat, RingHom.comp_apply, Polynomial.coe_mapRingHom, ratFuncCycToLOneK,
      IsFractionRing.lift_algebraMap, polyCycToLOneK, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
    have hcomp : (cycFieldToLOneK hmN).comp B.toCyclotomicField =
        algebraMap B.RLoc (LOneK N m hmN) := by rw [halg]; rfl
    rw [hcomp]; rfl
  let _ : Algebra (Polynomial B.RLoc) (RatFunc (CyclotomicField m ℚ)) := evRat.toAlgebra
  have hr_inj : Function.Injective evRat := fun a b hab ↦
    aeval_jUnit_injective_aux B hmN halg (by rw [← hevRat_eq a, ← hevRat_eq b, hab])
  have _ : IsScalarTower (Polynomial B.RLoc) (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) :=
    .of_algebraMap_eq fun p ↦ (hevRat_eq p).symm
  have _ : IsScalarTower (Polynomial B.RLoc)
      (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (LOneK N m hmN) :=
    .of_algebraMap_eq fun p ↦ rfl
  let _ : Algebra B.RLoc (CyclotomicField m ℚ) := B.toCyclotomicField.toAlgebra
  have _ : IsFractionRing B.RLoc (CyclotomicField m ℚ) := B.isFractionRing_cyclotomicField
  have _ : IsFractionRing (Polynomial B.RLoc) (RatFunc (CyclotomicField m ℚ)) := by
    refine ⟨fun y ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero y.2
        (hr_inj (h0.trans (map_zero evRat).symm)), fun z ↦ ?_,
      fun hxy ↦ ⟨1, by simp [hr_inj hxy]⟩⟩
    obtain ⟨num, den, hden, hzd⟩ := IsFractionRing.div_surjective
      (A := Polynomial (CyclotomicField m ℚ)) z
    have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite B.RLoc⁰
      (Sum.elim (fun i : Fin (num.natDegree + 1) ↦ num.coeff i)
        (fun i : Fin (den.natDegree + 1) ↦ den.coeff i))
    let numB : Polynomial B.RLoc := ∑ i ∈ Finset.range (num.natDegree + 1),
      Polynomial.monomial i (if hi : i < num.natDegree + 1 then (hs (Sum.inl ⟨i, hi⟩)).choose else 0)
    let denB : Polynomial B.RLoc := ∑ i ∈ Finset.range (den.natDegree + 1),
      Polynomial.monomial i (if hi : i < den.natDegree + 1 then (hs (Sum.inr ⟨i, hi⟩)).choose else 0)
    have hnum_eq : numB.map B.toCyclotomicField = Polynomial.C (B.toCyclotomicField s.1) * num := by
      rw [Polynomial.map_sum]
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow num, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hspec := (hs (Sum.inl ⟨i, hi⟩)).choose_spec
      change B.toCyclotomicField (hs (Sum.inl ⟨i, hi⟩)).choose =
        B.toCyclotomicField s.1 * num.coeff i at hspec
      rw [Polynomial.map_monomial]; simp only [hi, ↓reduceDIte]
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_monomial, hspec]
    have hden_eq : denB.map B.toCyclotomicField = Polynomial.C (B.toCyclotomicField s.1) * den := by
      rw [Polynomial.map_sum]
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow den, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hspec := (hs (Sum.inr ⟨i, hi⟩)).choose_spec
      change B.toCyclotomicField (hs (Sum.inr ⟨i, hi⟩)).choose =
        B.toCyclotomicField s.1 * den.coeff i at hspec
      rw [Polynomial.map_monomial]; simp only [hi, ↓reduceDIte]
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_monomial, hspec]
    have hdenB_ne0 : denB ≠ 0 := fun h0 ↦ by
      have hm0 := congrArg (Polynomial.map B.toCyclotomicField) h0
      rw [Polynomial.map_zero, hden_eq, mul_eq_zero] at hm0
      rcases hm0 with hc | h0'
      · have hs0 : B.toCyclotomicField s.1 = 0 := by simpa using congrArg (·.coeff 0) hc
        exact (nonZeroDivisors.ne_zero s.2)
          (B.toCyclotomicField_injective (hs0.trans (map_zero _).symm))
      · exact hden0 h0'
    refine ⟨⟨numB, ⟨denB, mem_nonZeroDivisors_of_ne_zero hdenB_ne0⟩⟩, ?_⟩
    change z * evRat denB = evRat numB
    dsimp only [evRat]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, hnum_eq, hden_eq, map_mul, ← hzd]
    have hden_nz : algebraMap (Polynomial (CyclotomicField m ℚ))
        (RatFunc (CyclotomicField m ℚ)) den ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _
        (IsFractionRing.injective (Polynomial (CyclotomicField m ℚ)) _) hden
    calc (algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ)) num /
            algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ)) den) *
          (algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ))
              (Polynomial.C (B.toCyclotomicField s.1)) *
            algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ)) den)
        = algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ))
              (Polynomial.C (B.toCyclotomicField s.1)) *
            ((algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ)) num /
              algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ)) den) *
              algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ)) den) := by
          ring
      _ = _ := by rw [div_mul_cancel₀ _ hden_nz]
  have _ : IsIntegralClosure (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
      (Polynomial B.RLoc) (LOneK N m hmN) := by
    let J : LOneK N m hmN := (jUnit hmN : (LOneK N m hmN)ˣ)
    refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
    · refine ⟨⟨x, ?_⟩, rfl⟩
      obtain ⟨P, hP_mon, hP_eval⟩ := hx
      refine ⟨P.map ePoly.toRingHom, hP_mon.map ePoly.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomm : (algebraMap (Algebra.adjoin B.RLoc {J}) (LOneK N m hmN)).comp ePoly.toRingHom =
            (Polynomial.aeval J : Polynomial B.RLoc →ₐ[B.RLoc] LOneK N m hmN).toRingHom := by
        refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
        · change ((ePoly (Polynomial.C r) : _) : LOneK N m hmN) =
            (Polynomial.aeval J).toRingHom (Polynomial.C r)
          rfl
        · change ((ePoly Polynomial.X : _) : LOneK N m hmN) = Polynomial.aeval J Polynomial.X
          rfl
      rw [hcomm]; exact hP_eval
    · subst hy
      obtain ⟨P, hP_mon, hP_eval⟩ := y.2
      refine ⟨P.map ePoly.symm.toRingHom, hP_mon.map ePoly.symm.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomm : (algebraMap (Polynomial B.RLoc) (LOneK N m hmN)).comp ePoly.symm.toRingHom =
          algebraMap (Algebra.adjoin B.RLoc {J}) (LOneK N m hmN) := by
        refine RingHom.ext fun ⟨z, hz⟩ ↦ ?_
        obtain ⟨q, hq⟩ := ePoly.surjective ⟨z, hz⟩
        rw [← hq]
        simp only [RingHom.comp_apply]
        rw [show ePoly.symm.toRingEquiv.toRingHom (ePoly q) = q from ePoly.symm_apply_apply q]
        rfl
      rw [hcomm]; exact hP_eval
  have hfin := IsIntegralClosure.finite_polynomial B.RLoc (RatFunc (CyclotomicField m ℚ))
    (LOneK N m hmN) (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
  have hfrac : IsFractionRing (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
      (LOneK N m hmN) :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial B.RLoc)
      (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) _
  exact ⟨hfin, hfrac, (isIntegrallyClosed_iff_isIntegrallyClosedIn (LOneK N m hmN)).mpr inferInstance⟩

theorem moduleFinite_finiteChart_poly (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    let _ : Algebra (Polynomial B.RLoc)
        (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
      (polyToFin_aux B hmN).toRingHom.toAlgebra
    Module.Finite (Polynomial B.RLoc) (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
  (finiteChart_finite_frac_ic_aux B hmN halg).1

theorem isFractionRing_finiteChart_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    IsFractionRing (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (LOneK N m hmN) :=
  (finiteChart_finite_frac_ic_aux B hmN halg).2.1

theorem isNoetherianRing_finiteChart_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    IsNoetherianRing (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) := by
  let _ : Algebra (Polynomial B.RLoc)
      (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
    (polyToFin_aux B hmN).toRingHom.toAlgebra
  have _ : Module.Finite (Polynomial B.RLoc)
      (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
    moduleFinite_finiteChart_poly B hmN halg
  exact Algebra.FiniteType.isNoetherianRing (Polynomial B.RLoc) _

private lemma isNormalScheme_spec_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    [IsDomain B] [IsIntegrallyClosed B] (e : A ≃+* B) :
    IsNormalScheme (Spec (.of A)) := by
  have hB : IsNormalScheme (Spec (.of B)) := (isNormalScheme_Spec_iff (.of B)).mpr inferInstance
  exact IsNormalScheme.of_isOpenImmersion (Spec.map e.symm.toCommRingCatIso.hom)

theorem isNormalScheme_yZero (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    IsNormalScheme (projectiveLineNormalization B.RLoc (jUnit hmN)) := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  have hcov : x ∈ Set.range (projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN)) ∪
      Set.range (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN)) := by
    rw [projectiveLineNormalization.range_ιFinite_union_range_ιInfinity]; trivial
  rcases hcov with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have haff := projectiveLineNormalization.isAffineOpen_image_ιFinite_top B.RLoc (jUnit hmN)
    refine ⟨⟨_, haff⟩, ⟨y, trivial, rfl⟩, ?_⟩
    have _ : IsDomain (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
      Function.Injective.isDomain
        (algebraMap (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (LOneK N m hmN))
        Subtype.val_injective
    have _ : IsIntegrallyClosed (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
      (finiteChart_finite_frac_ic_aux B hmN rfl).2.2
    exact isNormalScheme_spec_of_ringEquiv
      (projectiveLineNormalization.finiteChartSectionsEquiv B.RLoc (jUnit hmN))
  · have haff := projectiveLineNormalization.isAffineOpen_image_ιInfinity_top B.RLoc (jUnit hmN)
    refine ⟨⟨_, haff⟩, ⟨y, trivial, rfl⟩, ?_⟩
    have _ : IsDomain (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      Function.Injective.isDomain
        (algebraMap (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) (LOneK N m hmN))
        Subtype.val_injective
    have _ : IsIntegrallyClosed (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    exact isNormalScheme_spec_of_ringEquiv
      (projectiveLineNormalization.infinityChartSectionsEquiv B.RLoc (jUnit hmN))

end FiniteChartAndNormality

end Lib.HilbertModularForms.Silliman.DegreeOne
