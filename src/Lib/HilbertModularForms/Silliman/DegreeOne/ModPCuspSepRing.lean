module

public import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyInt
public import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSepPSOne
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
public import TauCeti.RingTheory.IntegralClosure.MvPolynomial
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.RegularLocalRing.GRing
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
import Lib.Speed
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finiteness, `IsGRing`, and Krull Dimension of `infinityChart B.RLoc (jUnit hmN)` (`g = 1`)

Proves `moduleFinite_infinityChart_poly`, `isGRing_infinityChart_aux`, and
`ringKrullDim_infinityChart_eq_two_aux`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup IsLocalRing TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
  TauCeti.Ring
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfinityChartFiniteGRing

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem aeval_jUnit_inv_injective_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    Function.Injective (Polynomial.aeval (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN) :
      Polynomial B.RLoc →ₐ[B.RLoc] LOneK N m hmN) := by
  intro p q hpq
  suffices h0 : ∀ r : Polynomial B.RLoc,
      Polynomial.aeval (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN) r = 0 → r = 0 by
    exact sub_eq_zero.mp (h0 (p - q) (by rw [map_sub, hpq, sub_self]))
  intro r hr
  by_contra hr0
  have hmap_ne0 : r.map B.toCyclotomicField ≠ 0 := by
    intro hm0
    apply hr0
    ext n
    apply B.toCyclotomicField_injective
    have hc := congrArg (fun f : Polynomial (CyclotomicField m ℚ) ↦ f.coeff n) hm0
    simpa [Polynomial.coeff_map] using hc
  have hrev_ne0 : (r.map B.toCyclotomicField).reverse ≠ 0 :=
    Polynomial.reverse_eq_zero.not.mpr hmap_ne0
  have hmul_eq : Polynomial.eval₂ (cycFieldToLOneK hmN) (jLOneK hmN)
      ((r.map B.toCyclotomicField).reverse) = 0 := by
    have hj := jLOneK_ne_zero hmN
    have hcomp : (cycFieldToLOneK hmN).comp B.toCyclotomicField =
        algebraMap B.RLoc (LOneK N m hmN) := by rw [halg]; rfl
    have hmul : ((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN) *
        (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN) = 1 :=
      (Units.val_mul (jUnit hmN) (jUnit hmN)⁻¹).symm.trans
        ((congrArg Units.val (mul_inv_cancel (jUnit hmN))).trans Units.val_one)
    have hinv : (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN) = (jLOneK hmN)⁻¹ :=
      (inv_eq_of_mul_eq_one_right hmul).symm
    have hr_eval : Polynomial.eval₂ (cycFieldToLOneK hmN) (jLOneK hmN)⁻¹
        (r.map B.toCyclotomicField) = 0 := by
      rw [Polynomial.eval₂_map, hcomp, ← hinv]
      exact hr
    let _ : Invertible (jLOneK hmN)⁻¹ := invertibleOfNonzero (inv_ne_zero hj)
    rw [show jLOneK hmN = ⅟((jLOneK hmN)⁻¹) from by rw [invOf_eq_inv, inv_inv],
      Polynomial.eval₂_reverse_eq_zero_iff]
    exact hr_eval
  exact absurd (polyCycToLOneK_injective hmN (hmul_eq.trans (map_zero _).symm)) hrev_ne0

/-- `Polynomial B.RLoc ≃ₐ[B.RLoc] Algebra.adjoin B.RLoc {↑(jUnit hmN)⁻¹}`. -/
def polyEquivAdjoinJInv_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    Polynomial B.RLoc ≃ₐ[B.RLoc]
      Algebra.adjoin B.RLoc {(((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN)} :=
  AlgEquiv.ofBijective
    ((Polynomial.aeval (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN)).codRestrict _
      fun p ↦ Algebra.adjoin_singleton_eq_range_aeval B.RLoc
        (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN) ▸ ⟨p, rfl⟩)
    ⟨fun p q hpq ↦ aeval_jUnit_inv_injective_aux B hmN halg (congrArg Subtype.val hpq),
     fun ⟨y, hy⟩ ↦ by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨p, hp⟩ := hy
      exact ⟨p, Subtype.ext hp⟩⟩

/-- Canonical `B.RLoc`-algebra homomorphism `B.RLoc[X] →ₐ[B.RLoc] infinityChart B.RLoc (jUnit hmN)`
sending `X ↦ (jUnit hmN)⁻¹`. -/
def polyToInf_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)] :
    Polynomial B.RLoc →ₐ[B.RLoc] projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) where
  toFun p := ⟨Polynomial.aeval (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN) p, by
    let J : LOneK N m hmN := ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ)
    have hp : Polynomial.aeval J p ∈ Algebra.adjoin B.RLoc {J} :=
      (Algebra.adjoin_singleton_eq_range_aeval B.RLoc J).symm ▸ ⟨p, rfl⟩
    exact ⟨Polynomial.X - Polynomial.C (⟨_, hp⟩ : Algebra.adjoin B.RLoc {J}),
      Polynomial.monic_X_sub_C _, by simp [J]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' _ := Subtype.ext (AlgHom.commutes _ _)

theorem infinityChart_finite_frac_ic_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    (let _ : Algebra (Polynomial B.RLoc)
        (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      (polyToInf_aux B hmN).toRingHom.toAlgebra
    Module.Finite (Polynomial B.RLoc)
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))) ∧
    IsFractionRing (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
      (LOneK N m hmN) ∧
    IsIntegrallyClosed (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) := by
  let _ : Algebra (Polynomial B.RLoc)
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
    (polyToInf_aux B hmN).toRingHom.toAlgebra
  have hchar : CharZero B.RLoc := ⟨fun a b h ↦ Nat.cast_injective (R := CyclotomicField m ℚ)
    (by simpa only [map_natCast] using congrArg B.toCyclotomicField h)⟩
  have hjap : IsUniversallyJapanese B.RLoc := isUniversallyJapanese_of_pid_charZero B.RLoc
  have hjp : IsJapanese B.RLoc := IsUniversallyJapanese.isJapanese_self
  let J : LOneK N m hmN := ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ)
  let ePoly := polyEquivAdjoinJInv_aux B hmN halg
  let _ : Algebra (Polynomial B.RLoc) (LOneK N m hmN) :=
    (Polynomial.aeval J : Polynomial B.RLoc →ₐ[B.RLoc] LOneK N m hmN).toRingHom.toAlgebra
  let _ : Algebra (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) :=
    (ratFuncCycToLOneK hmN).toAlgebra
  have _ : FiniteDimensional (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) :=
    finiteDimensional_lOneK hmN
  let evRat : Polynomial B.RLoc →+* RatFunc (CyclotomicField m ℚ) :=
    Polynomial.eval₂RingHom ((algebraMap (CyclotomicField m ℚ) (RatFunc _)).comp
      B.toCyclotomicField) (RatFunc.X⁻¹)
  have hevRat_eq : ∀ p : Polynomial B.RLoc,
      ratFuncCycToLOneK hmN (evRat p) = Polynomial.aeval J p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n c =>
      simp only [evRat, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul,
        map_pow, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      have hX : ratFuncCycToLOneK hmN RatFunc.X = jLOneK hmN := by
        rw [← RatFunc.algebraMap_X, ratFuncCycToLOneK, IsFractionRing.lift_algebraMap]
        simp [polyCycToLOneK]
      have hC : ratFuncCycToLOneK hmN (RatFunc.C (B.toCyclotomicField c)) =
          rLocToLOneK B hmN c := by
        rw [← RatFunc.algebraMap_C, ratFuncCycToLOneK, IsFractionRing.lift_algebraMap]
        simp [polyCycToLOneK, rLocToLOneK]
      have hmul : ((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN) * J = 1 :=
        (Units.val_mul (jUnit hmN) (jUnit hmN)⁻¹).symm.trans
          ((congrArg Units.val (mul_inv_cancel (jUnit hmN))).trans Units.val_one)
      have hinv : J = (jLOneK hmN)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
      rw [map_inv₀, hX, RingHom.comp_apply,
        show (algebraMap (CyclotomicField m ℚ) (RatFunc _) (B.toCyclotomicField c)) =
          RatFunc.C (B.toCyclotomicField c) from rfl, hC, ← hinv, Algebra.smul_def, mul_one,
        halg]
  let _ : Algebra (Polynomial B.RLoc) (RatFunc (CyclotomicField m ℚ)) := evRat.toAlgebra
  have hr_inj : Function.Injective evRat := fun p q hpq ↦ by
    apply aeval_jUnit_inv_injective_aux B hmN halg
    rw [← hevRat_eq p, ← hevRat_eq q, hpq]
  have _ : IsScalarTower (Polynomial B.RLoc) (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) :=
    .of_algebraMap_eq fun p ↦ (hevRat_eq p).symm
  have _ : IsScalarTower (Polynomial B.RLoc)
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) (LOneK N m hmN) :=
    .of_algebraMap_eq fun p ↦ rfl
  let _ : Algebra B.RLoc (CyclotomicField m ℚ) := B.toCyclotomicField.toAlgebra
  have _ : IsFractionRing B.RLoc (CyclotomicField m ℚ) := B.isFractionRing_cyclotomicField
  have _ : IsFractionRing (Polynomial B.RLoc) (RatFunc (CyclotomicField m ℚ)) := by
    refine ⟨fun y ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero y.2
        (hr_inj (h0.trans (map_zero evRat).symm)), fun z ↦ ?_,
      fun hxy ↦ ⟨1, by simp [hr_inj hxy]⟩⟩
    obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective
      (A := Polynomial (CyclotomicField m ℚ)) z
    have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    let d := max num.natDegree den.natDegree
    let hex (q : Polynomial (CyclotomicField m ℚ)) :=
      IsLocalization.exist_integer_multiples_of_finite B.RLoc⁰
        (fun i : Fin (d + 1) ↦ q.coeff i)
    let clearPoly : Polynomial (CyclotomicField m ℚ) → B.RLoc⁰ × Polynomial B.RLoc := fun q ↦
      ⟨Classical.choose (hex q), ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i)
        (if hi : i < d + 1 then (Classical.choose_spec (hex q) ⟨i, hi⟩).choose else 0)⟩
    have hclear (q : Polynomial (CyclotomicField m ℚ)) (hq : q.natDegree ≤ d) :
        evRat (clearPoly q).2 =
          algebraMap (CyclotomicField m ℚ) (RatFunc _) (algebraMap B.RLoc _ (clearPoly q).1.1) *
            (RatFunc.X⁻¹) ^ d * algebraMap _ (RatFunc _) q := by
      have hspec := Classical.choose_spec (hex q)
      dsimp only [clearPoly, evRat]
      conv_rhs =>
        arg 2
        arg 2
        rw [Polynomial.as_sum_range_C_mul_X_pow q]
      have hsub : Finset.range (q.natDegree + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.succ_le_succ hq)
      rw [Finset.sum_subset hsub (fun k _ hk ↦ by
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hk)]),
        map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < d + 1 := Finset.mem_range.mp hi
      simp only [hi_lt, ↓reduceDIte, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul]
      have hmul_c := (hspec ⟨i, hi_lt⟩).choose_spec
      change B.toCyclotomicField (hspec ⟨i, hi_lt⟩).choose =
        B.toCyclotomicField (clearPoly q).1.1 * q.coeff i at hmul_c
      have hpow : (RatFunc.X⁻¹ : RatFunc (CyclotomicField m ℚ)) ^ (d - i) =
          (RatFunc.X⁻¹) ^ d * RatFunc.X ^ i := by
        have hle : i ≤ d := Nat.lt_succ_iff.mp hi_lt
        conv_rhs =>
          rw [show d = (d - i) + i from (Nat.sub_add_cancel hle).symm, pow_add, mul_assoc,
            ← mul_pow, inv_mul_cancel₀ RatFunc.X_ne_zero, one_pow, mul_one]
      rw [RingHom.comp_apply, hmul_c, map_mul, hpow, map_pow, RatFunc.algebraMap_X,
        show (algebraMap B.RLoc (CyclotomicField m ℚ) (Classical.choose (hex q)).1) =
          B.toCyclotomicField (clearPoly q).1.1 from rfl,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply (CyclotomicField m ℚ)
          (Polynomial (CyclotomicField m ℚ)) (RatFunc (CyclotomicField m ℚ)) (q.coeff i)]
      ring
    let cn := (clearPoly num).1
    let cd := (clearPoly den).1
    let pn := Polynomial.C cd.1 * (clearPoly num).2
    let pd := Polynomial.C cn.1 * (clearPoly den).2
    have hpd0 : pd ≠ 0 := by
      intro h0
      have hev0 : evRat pd = 0 := by rw [h0, map_zero]
      dsimp only [pd] at hev0
      rw [map_mul, show evRat (Polynomial.C cn.1) = algebraMap _ (RatFunc _)
          (B.toCyclotomicField cn.1) from by simp [evRat],
        hclear den (le_max_right _ _)] at hev0
      have hcn_nz : algebraMap (CyclotomicField m ℚ) (RatFunc (CyclotomicField m ℚ))
          (B.toCyclotomicField cn.1) ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
          ((map_ne_zero_iff _ B.toCyclotomicField_injective).mpr (nonZeroDivisors.ne_zero cn.2))
      have hcd_nz : algebraMap (CyclotomicField m ℚ) (RatFunc (CyclotomicField m ℚ))
          (B.toCyclotomicField cd.1) ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
          ((map_ne_zero_iff _ B.toCyclotomicField_injective).mpr (nonZeroDivisors.ne_zero cd.2))
      have hX_nz : (RatFunc.X⁻¹ : RatFunc (CyclotomicField m ℚ)) ^ d ≠ 0 :=
        pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
      have hq_nz : algebraMap (Polynomial (CyclotomicField m ℚ))
          (RatFunc (CyclotomicField m ℚ)) den ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (CyclotomicField m ℚ))
          (RatFunc (CyclotomicField m ℚ)))).mpr hden0
      exact absurd hev0 (mul_ne_zero hcn_nz (mul_ne_zero (mul_ne_zero hcd_nz hX_nz) hq_nz))
    refine ⟨⟨pn, ⟨pd, mem_nonZeroDivisors_of_ne_zero hpd0⟩⟩, ?_⟩
    change algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc _) num /
        algebraMap (Polynomial (CyclotomicField m ℚ)) (RatFunc _) den * evRat pd = evRat pn
    dsimp only [pn, pd]
    rw [map_mul, map_mul, hclear num (le_max_left _ _), hclear den (le_max_right _ _)]
    have hden_nz : algebraMap (Polynomial (CyclotomicField m ℚ))
        (RatFunc (CyclotomicField m ℚ)) den ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (CyclotomicField m ℚ))
        (RatFunc (CyclotomicField m ℚ)))).mpr hden0
    field_simp [hden_nz]
    simp only [evRat, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
      RingHom.algebraMap_toAlgebra]
    ring
  have _ : IsIntegralClosure (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
      (Polynomial B.RLoc) (LOneK N m hmN) := by
    refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
    · refine ⟨⟨x, ?_⟩, rfl⟩
      obtain ⟨P, hP_mon, hP_eval⟩ := hx
      refine ⟨P.map ePoly.toRingHom, hP_mon.map ePoly.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomm : (algebraMap (Algebra.adjoin B.RLoc {J}) (LOneK N m hmN)).comp
          ePoly.toRingHom =
            (Polynomial.aeval J : Polynomial B.RLoc →ₐ[B.RLoc] LOneK N m hmN).toRingHom := by
        refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
        · change ((ePoly (Polynomial.C r) : Algebra.adjoin B.RLoc {J}) : LOneK N m hmN) =
            (Polynomial.aeval J).toRingHom (Polynomial.C r)
          rfl
        · change ((ePoly Polynomial.X : Algebra.adjoin B.RLoc {J}) : LOneK N m hmN) =
            Polynomial.aeval J Polynomial.X
          rfl
      rw [hcomm]
      exact hP_eval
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
      rw [hcomm]
      exact hP_eval
  have hfin := IsIntegralClosure.finite_polynomial B.RLoc (RatFunc (CyclotomicField m ℚ))
    (LOneK N m hmN) (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
  have hfrac : IsFractionRing (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
      (LOneK N m hmN) :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial B.RLoc)
      (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) _
  exact ⟨hfin, hfrac, (isIntegrallyClosed_iff_isIntegrallyClosedIn (LOneK N m hmN)).mpr inferInstance⟩

theorem moduleFinite_infinityChart_poly (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    let _ : Algebra (Polynomial B.RLoc)
        (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      (polyToInf_aux B hmN).toRingHom.toAlgebra
    Module.Finite (Polynomial B.RLoc) (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
  (infinityChart_finite_frac_ic_aux B hmN halg).1

theorem isGRing_infinityChart_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    IsGRing (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) := by
  classical
  let _ : Algebra (Polynomial B.RLoc)
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
    (polyToInf_aux B hmN).toRingHom.toAlgebra
  have hfin : Module.Finite (Polynomial B.RLoc)
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
    moduleFinite_infinityChart_poly B hmN halg
  obtain ⟨k, f, hf⟩ := hfin.exists_fin'
  let Xinf : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) :=
    polyToInf_aux B hmN Polynomial.X
  let gen : Fin k → projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) :=
    fun i ↦ f (Pi.single i 1)
  let s : Finset (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
    insert Xinf (Finset.univ.image gen)
  have _ : Algebra.FiniteType B.RLoc
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) := ⟨⟨s, eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨u, rfl⟩ := hf y
    have hu : u = ∑ i : Fin k, u i • Pi.single i (1 : Polynomial B.RLoc) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hf_sum : ∀ (t : Finset (Fin k)) (g : Fin k → Fin k → Polynomial B.RLoc),
        f (∑ i ∈ t, g i) = ∑ i ∈ t, f (g i) := fun t g ↦ by
      induction t using Finset.induction_on with
      | empty => simp [f.map_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, f.map_add, ih, Finset.sum_insert ha]
    rw [hu, hf_sum]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    rw [f.map_smul, Algebra.smul_def]
    refine Subalgebra.mul_mem _ ?_ (Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gen (Finset.mem_univ i)))))
    change polyToInf_aux B hmN (u i) ∈ Algebra.adjoin B.RLoc (s : Set _)
    have hadd : ∀ a b : Polynomial B.RLoc,
        polyToInf_aux B hmN (a + b) = polyToInf_aux B hmN a + polyToInf_aux B hmN b :=
      fun a b ↦ Subtype.ext (map_add _ a b)
    have hmul : ∀ a b : Polynomial B.RLoc,
        polyToInf_aux B hmN (a * b) = polyToInf_aux B hmN a * polyToInf_aux B hmN b :=
      fun a b ↦ Subtype.ext (map_mul _ a b)
    have hone : polyToInf_aux B hmN 1 = 1 := Subtype.ext (map_one _)
    have hC : ∀ c : B.RLoc, polyToInf_aux B hmN (Polynomial.C c) = algebraMap B.RLoc _ c :=
      fun c ↦ Subtype.ext (Polynomial.aeval_C _ c)
    induction u i using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [hadd]
      exact Subalgebra.add_mem _ ha hb
    | monomial n c =>
      have hXpow : ∀ k : ℕ, polyToInf_aux B hmN (Polynomial.X ^ k) ∈
          Algebra.adjoin B.RLoc (s : Set _) := fun k ↦ by
        induction k with
        | zero =>
          rw [pow_zero, hone]
          exact Subalgebra.one_mem _
        | succ k ih =>
          rw [pow_succ, hmul]
          exact Subalgebra.mul_mem _ ih
            (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
      rw [← Polynomial.C_mul_X_pow_eq_monomial, hmul, hC]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (hXpow n)⟩⟩
  have _ : Algebra.FiniteType ℤ (CycAway m m) := finiteType_int_cycAway m m
  exact isGRing_of_finiteType_of_isLocalization_finiteType_int
    (R := B.RLoc) (S := projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
    B.𝔭.primeCompl

theorem ringKrullDim_infinityChart_eq_two_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    ringKrullDim (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) = 2 := by
  let _ : Algebra (Polynomial B.RLoc)
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
    (polyToInf_aux B hmN).toRingHom.toAlgebra
  have _ : Module.Finite (Polynomial B.RLoc)
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
    moduleFinite_infinityChart_poly B hmN halg
  have hfaith : FaithfulSMul (Polynomial B.RLoc)
      (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro p q hpq
    exact aeval_jUnit_inv_injective_aux B hmN halg (congrArg Subtype.val hpq)
  have hdim_poly : ringKrullDim (Polynomial B.RLoc) = 2 := by
    have _ : IsNoetherianRing B.RLoc := inferInstance
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, IsDiscreteValuationRing.ringKrullDim_eq_one,
      one_add_one_eq_two]
  rw [← hdim_poly]
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := Polynomial B.RLoc)
    (S := projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))

end InfinityChartFiniteGRing

end Lib.HilbertModularForms.Silliman.DegreeOne
