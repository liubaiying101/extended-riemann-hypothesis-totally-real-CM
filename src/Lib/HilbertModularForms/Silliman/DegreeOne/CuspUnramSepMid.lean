module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSepEval
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.Invariant.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.CoeffAction
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Descent and Automorphism Lifting for Unramified Cusp Separation (`g = 1`)

1. `evalCusp_eq_of_cuspEvalHom_eq`: if `cuspEvalHom C hcop_pe A₁ hA1 = cuspEvalHom C hcop_pe A₂ hA2`,
   then `evalCusp hmN A₁` and `evalCusp hmN A₂` agree on `FixedPoints.subring SMod (HOneKSubgroup)`.
2. `exists_h_sigma_of_evalCusp_eq`: extracts `h ∈ HOneKSubgroup N m hmN` and `σ : ℂ ≃ₐ[K] ℂ`
   such that `σ (evalCusp hmN A₁ (h⁻¹ • F)) = evalCusp hmN A₂ F` for all `F ∈ SMod hmN`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
  UpperHalfPlane Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups nonZeroDivisors Pointwise

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FixedPointComparison

variable {p : ℕ} [Fact p.Prime] {pe m : ℕ} [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
  {B : RLocCyclotomicBridge p hm hcop E}

private lemma eval₂_sum_C_mul_X_pow {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (x : A) (c : ℕ → R) (S : Finset ℕ) :
    Polynomial.eval₂ f x (∑ i ∈ S, Polynomial.C (c i) * Polynomial.X ^ i) =
      ∑ i ∈ S, f (c i) * x ^ i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Polynomial.eval₂_add, ih, Finset.sum_insert hi,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]

private lemma degree_sum_C_mul_X_pow_lt {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i).degree < (n : WithBot ℕ) :=
  (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
    fun _ hi ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))

private lemma laurentSeriesOfRN_coeff_zero {hmN : m ∣ pe * m}
    (C : CuspLocalLiftBridge B hmN) (Q : PowerSeries C.RLocN) :
    (laurentSeriesOfRN C Q).coeff 0 = C.rNToComplex Q.constantCoeff := by
  rw [laurentSeriesOfRN, RingHom.comp_apply,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma cuspEvalHom_eq_evalCusp_aux (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA : (pe : ℤ) ∣ A 1 0)
    (F : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)).toAlgebra
      projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe)))
    (FS : SModRing (dvd_mul_left m pe)) (hFS : FS.1 = F.1.1) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)).toAlgebra
    cyclotomicFieldToComplex m (B.toCyclotomicField (cuspEvalHom C hcop_pe A hA F)) =
      evalCusp (dvd_mul_left m pe) A FS := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  rw [← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField,
    ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply]
  change C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff
      (cuspPowerSeriesHom C hcop_pe A hA F))) = _
  rw [← PowerSeries.constantCoeff_map, ← laurentSeriesOfRN_coeff_zero C]
  have hps : laurentSeriesOfRN C ((cuspPowerSeriesHom C hcop_pe A hA F).map C.rLocToRN) =
      (cuspLOneKFracHom C A F.1).1 :=
    (exists_cuspPowerSeries_aux C hcop_pe A hA rfl F).choose_spec
  rw [hps]
  change (laurentQExpansion (cuspDatumInftyGamma N)
      ((unop (modularFunctionFieldActionZMod N _) F.1.1).1)).coeff 0 = _
  rw [← hFS]
  rfl

theorem evalCusp_eq_of_cuspEvalHom_eq (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A₁ A₂ : SL(2, ℤ))
    (hA1 : (pe : ℤ) ∣ A₁ 1 0) (hA2 : (pe : ℤ) ∣ A₂ 1 0)
    (h_eq : ∀ F, cuspEvalHom C hcop_pe A₁ hA1 F = cuspEvalHom C hcop_pe A₂ hA2 F) :
    letI := hOneKSMul (dvd_mul_left m pe)
    ∀ x : FixedPoints.subring (SModRing (dvd_mul_left m pe))
        (HOneKSubgroup (pe * m) m (dvd_mul_left m pe)),
      evalCusp (dvd_mul_left m pe) A₁ x.1 = evalCusp (dvd_mul_left m pe) A₂ x.1 := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  intro x
  have hx_inv : x.1.1 ∈ LOneK N m hmN := by
    intro γ hγ
    have hfix := congrArg (fun u : SModRing hmN ↦ u.1) (x.2 ⟨γ, hγ⟩⁻¹)
    change unop (modularFunctionFieldGLAction N ((⟨γ, hγ⟩⁻¹ : HOneKSubgroup N m hmN)⁻¹).1)
      x.1.1 = x.1.1 at hfix
    simpa only [inv_inv] using hfix
  let xL : LOneK N m hmN := ⟨x.1.1, hx_inv⟩
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  let _ : Algebra (CyclotomicField m ℚ) (LOneK N m hmN) := (cycFieldToLOneK hmN).toAlgebra
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ : Algebra B.RLoc (CyclotomicField m ℚ) := B.toCyclotomicField.toAlgebra
  have : IsFractionRing B.RLoc (CyclotomicField m ℚ) := B.isFractionRing_cyclotomicField
  let jInvL : LOneK N m hmN := ((jUnit (N := N) hmN)⁻¹ : (LOneK N m hmN)ˣ).1
  let A_loc := Algebra.adjoin B.RLoc {jInvL}
  let A_K := Algebra.adjoin (CyclotomicField m ℚ) {jInvL}
  have hxL_int : IsIntegral A_K xL := by
    obtain ⟨P, hP_mon, hP_eval⟩ := x.1.2
    have hradj_sub : ∀ y ∈ RAdj hmN, ∃ z ∈ A_K, z.1 = y := fun y hy ↦ by
      induction hy using Algebra.adjoin_induction with
      | mem z hz =>
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨jInvL, Algebra.self_mem_adjoin_singleton _ _, rfl⟩
      | algebraMap r =>
        exact ⟨algebraMap (CyclotomicField m ℚ) (LOneK N m hmN) r,
          Subalgebra.algebraMap_mem _ _, rfl⟩
      | add a b _ _ ha hb =>
        obtain ⟨za, hza, rfl⟩ := ha; obtain ⟨zb, hzb, rfl⟩ := hb
        exact ⟨za + zb, Subalgebra.add_mem _ hza hzb, rfl⟩
      | mul a b _ _ ha hb =>
        obtain ⟨za, hza, rfl⟩ := ha; obtain ⟨zb, hzb, rfl⟩ := hb
        exact ⟨za * zb, Subalgebra.mul_mem _ hza hzb, rfl⟩
    choose g hg_in hg_eq using fun i : Fin (P.natDegree + 1) ↦
      hradj_sub (P.coeff i.1).1 (P.coeff i.1).2
    let gA (i : ℕ) : A_K := if h : i < P.natDegree + 1 then ⟨g ⟨i, h⟩, hg_in ⟨i, h⟩⟩ else 0
    let Q : Polynomial A_K :=
      Polynomial.X ^ P.natDegree +
        ∑ i ∈ Finset.range P.natDegree, Polynomial.C (gA i) * Polynomial.X ^ i
    refine ⟨Q, Polynomial.monic_X_pow_add (degree_sum_C_mul_X_pow_lt gA P.natDegree), Subtype.ext ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, eval₂_sum_C_mul_X_pow]
    change (xL ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, (gA i).1 * xL ^ i).1 = 0
    rw [Subfield.coe_add, SubmonoidClass.coe_pow,
      show (∑ i ∈ Finset.range P.natDegree, (gA i).1 * xL ^ i).1 =
        (LOneK N m hmN).subtype (∑ i ∈ Finset.range P.natDegree, (gA i).1 * xL ^ i) from rfl,
      map_sum (LOneK N m hmN).subtype]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree,
      map_one, one_mul, add_comm] at hP_eval
    have hev : ∑ i ∈ Finset.range P.natDegree, (LOneK N m hmN).subtype ((gA i).1 * xL ^ i) =
        ∑ i ∈ Finset.range P.natDegree,
          algebraMap (RAdj hmN) (modularFunctionField N) (P.coeff i) * x.1.1 ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < P.natDegree + 1 := Nat.lt_succ_of_lt (Finset.mem_range.mp hi)
      change ((gA i).1 * xL ^ i).1 = _
      rw [Subfield.coe_mul, SubmonoidClass.coe_pow,
        show (gA i).1 = g ⟨i, hi_lt⟩ from by
          dsimp only [gA]; exact congrArg (fun u : A_K ↦ u.1) (dite_eq_left hi_lt),
        hg_eq ⟨i, hi_lt⟩]
      rfl
    rw [hev]
    exact hP_eval
  obtain ⟨P, hP_mon, hP_eval⟩ := hxL_int
  let d := P.natDegree
  choose q hq_eq using fun i : Fin d ↦ (Algebra.adjoin_singleton_eq_range_aeval
    (CyclotomicField m ℚ) jInvL).le (P.coeff i.1).2
  let pairs := Finset.univ.sigma fun i : Fin d ↦ Finset.range ((q i).natDegree + 1)
  have hden (pk : Σ i : Fin d, ℕ) :
      ∃ (r : B.RLoc) (t : B.RLoc⁰),
        B.toCyclotomicField r = B.toCyclotomicField t.1 * (q pk.1).coeff pk.2 := by
    obtain ⟨⟨a, t⟩, ha⟩ := IsLocalization.mk'_surjective B.RLoc⁰ ((q pk.1).coeff pk.2)
    refine ⟨a, t, ?_⟩
    dsimp only at ha
    have ha' := congrArg (· * algebraMap B.RLoc (CyclotomicField m ℚ) t.1) ha
    rw [IsLocalization.mk'_spec] at ha'
    simpa [mul_comm, RingHom.algebraMap_toAlgebra] using ha'
  choose num den hden_eq using hden
  let s : B.RLoc := ∏ pk ∈ pairs, (den pk).1
  have hs_ne0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun pk _ ↦ nonZeroDivisors.ne_zero (den pk).2
  have hcoeff_in_loc (i : Fin d) :
      (rLocToLOneK B hmN s) * (P.coeff i.1).1 ∈ A_loc := by
    rw [← hq_eq i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun k hk ↦ ?_
    have hk_pairs : ⟨i, k⟩ ∈ pairs := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hk⟩
    let s_other : B.RLoc := ∏ pk ∈ pairs.erase ⟨i, k⟩, (den pk).1
    have hs_fact : s = s_other * (den ⟨i, k⟩).1 :=
      (Finset.mul_prod_erase pairs (fun pk ↦ (den pk).1) hk_pairs).symm.trans (mul_comm _ _)
    have hcoeff_rloc : algebraMap (CyclotomicField m ℚ) (LOneK N m hmN)
        (B.toCyclotomicField s * (q i).coeff k) =
        rLocToLOneK B hmN (s_other * num ⟨i, k⟩) := by
      have hm_eq : B.toCyclotomicField s * (q i).coeff k =
          B.toCyclotomicField (s_other * num ⟨i, k⟩) := by
        rw [hs_fact, map_mul, mul_assoc, ← hden_eq ⟨i, k⟩, ← map_mul]
      rw [hm_eq]
      rfl
    have hprod_eq : rLocToLOneK B hmN s *
        (algebraMap (CyclotomicField m ℚ) (LOneK N m hmN) ((q i).coeff k) * jInvL ^ k) =
        algebraMap B.RLoc (LOneK N m hmN) (s_other * num ⟨i, k⟩) * jInvL ^ k := by
      have hs_alg : rLocToLOneK B hmN s =
          algebraMap (CyclotomicField m ℚ) (LOneK N m hmN) (B.toCyclotomicField s) := rfl
      rw [← mul_assoc, hs_alg, ← map_mul, hcoeff_rloc]
      rfl
    rw [hprod_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) k)
  have hsx_mem : rLocToLOneK B hmN s * xL ∈ integralClosure A_loc (LOneK N m hmN) := by
    let cA (i : ℕ) : A_loc := if h : i < d then
        ⟨rLocToLOneK B hmN s ^ (d - i - 1) * (rLocToLOneK B hmN s * (P.coeff i).1),
          Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ s) _)
            (hcoeff_in_loc ⟨i, h⟩)⟩
      else 0
    let Qloc : Polynomial A_loc :=
      Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (cA i) * Polynomial.X ^ i
    refine ⟨Qloc, Polynomial.monic_X_pow_add (degree_sum_C_mul_X_pow_lt cA d), ?_⟩
    have hsum := congrArg (· * (rLocToLOneK B hmN s) ^ d) hP_eval
    rw [zero_mul, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree,
      map_one, one_mul, add_comm, add_mul, Finset.sum_mul, ← mul_pow, mul_comm xL] at hsum
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, eval₂_sum_C_mul_X_pow,
      ← hsum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hcA : (cA i).1 =
        rLocToLOneK B hmN s ^ (d - i - 1) * (rLocToLOneK B hmN s * (P.coeff i).1) := by
      simp [cA, hi_lt]
    change (cA i).1 * (rLocToLOneK B hmN s * xL) ^ i =
      (P.coeff i).1 * xL ^ i * rLocToLOneK B hmN s ^ d
    rw [hcA, mul_pow]
    have hp : rLocToLOneK B hmN s ^ (d - i - 1) * rLocToLOneK B hmN s * rLocToLOneK B hmN s ^ i =
        rLocToLOneK B hmN s ^ d := by
      rw [← pow_succ, ← pow_add, show d - i - 1 + 1 + i = d by omega]
    linear_combination (P.coeff i).1 * xL ^ i * hp
  let F : projectiveLineNormalization.infinityChart B.RLoc (jUnit (N := N) hmN) :=
    ⟨rLocToLOneK B hmN s * xL, hsx_mem⟩
  have hFS_mem : (F.1.1 : modularFunctionField N) ∈ SModRing hmN :=
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem (SMod hmN)
      ⟨cycToMod hmN (B.toCyclotomicField s), Subalgebra.algebraMap_mem (RAdj hmN) _⟩) x.1.2
  let FS : SModRing hmN := ⟨F.1.1, hFS_mem⟩
  have h_eval_FS : evalCusp hmN A₁ FS = evalCusp hmN A₂ FS := by
    rw [← cuspEvalHom_eq_evalCusp_aux C hcop_pe A₁ hA1 F FS rfl,
      ← cuspEvalHom_eq_evalCusp_aux C hcop_pe A₂ hA2 F FS rfl, h_eq F]
  have hs_map : FS = ⟨cycToMod hmN (B.toCyclotomicField s), cycToMod_mem_sModRing hmN _⟩ * x.1 :=
    Subtype.ext rfl
  rw [hs_map, map_mul, map_mul, evalCusp_cycToMod, evalCusp_cycToMod] at h_eval_FS
  have hs_complex_ne0 : cyclotomicFieldToComplex m (B.toCyclotomicField s) ≠ 0 := fun h0 ↦ hs_ne0
    (B.toCyclotomicField_injective (((cyclotomicFieldToComplex m).injective
      (h0.trans (map_zero (cyclotomicFieldToComplex m)).symm)).trans
      (map_zero B.toCyclotomicField).symm))
  exact mul_left_cancel₀ hs_complex_ne0 h_eval_FS

end FixedPointComparison

section AutomorphismLift

variable {N m : ℕ} [NeZero N] [NeZero m]

theorem exists_h_sigma_of_evalCusp_eq (hmN : m ∣ N) (A₁ A₂ : SL(2, ℤ))
    (h_inv : letI := hOneKSMul hmN
      ∀ x : FixedPoints.subring (SModRing hmN) (HOneKSubgroup N m hmN),
        evalCusp hmN A₁ x.1 = evalCusp hmN A₂ x.1) :
    let _ : Algebra (CyclotomicField m ℚ) ℂ := (cyclotomicFieldToComplex m).toAlgebra
    ∃ (h : HOneKSubgroup N m hmN) (σ : ℂ ≃ₐ[CyclotomicField m ℚ] ℂ),
      ∀ F : SModRing hmN,
        σ (evalCusp hmN A₁ ⟨unop (modularFunctionFieldGLAction N h.1⁻¹) F.1,
            hOneK_mem_sMod hmN h⁻¹ F.2⟩) = evalCusp hmN A₂ F := by
  let _ : Algebra (CyclotomicField m ℚ) ℂ := (cyclotomicFieldToComplex m).toAlgebra
  let _ := hOneKSMul hmN
  let _ : Algebra.IsInvariant (FixedPoints.subring (SModRing hmN) (HOneKSubgroup N m hmN))
      (SModRing hmN) (HOneKSubgroup N m hmN) := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  let P₁ := RingHom.ker (evalCusp hmN A₁)
  let P₂ := RingHom.ker (evalCusp hmN A₂)
  have : P₁.IsPrime := RingHom.ker_isPrime _
  have : P₂.IsPrime := RingHom.ker_isPrime _
  have h_under : P₁.under (FixedPoints.subring (SModRing hmN) (HOneKSubgroup N m hmN)) =
      P₂.under (FixedPoints.subring (SModRing hmN) (HOneKSubgroup N m hmN)) := by
    ext x
    rw [Ideal.mem_under, Ideal.mem_under]
    change evalCusp hmN A₁ x.1 = 0 ↔ evalCusp hmN A₂ x.1 = 0
    rw [h_inv x]
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
    (FixedPoints.subring (SModRing hmN) (HOneKSubgroup N m hmN)) (SModRing hmN)
    (HOneKSubgroup N m hmN) P₁ P₂ h_under
  let E := Subfield.closure {z : ℂ | z ^ N = 1}
  let _ : Algebra (CyclotomicField m ℚ) E := (cycFieldToCycN hmN).toAlgebra
  have : IsScalarTower (CyclotomicField m ℚ) E ℂ := IsScalarTower.of_algebraMap_eq' (by
    ext x; rfl)
  have hcyc : IsCyclotomicExtension {N} ℚ E := isCyclotomicExtension_cycRoots N
  have : Polynomial.IsSplittingField ℚ E (Polynomial.X ^ N - 1 : Polynomial ℚ) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one N ℚ E
  have : Normal ℚ E := Normal.of_isSplittingField (Polynomial.X ^ N - 1 : Polynomial ℚ)
  have : Normal (CyclotomicField m ℚ) E := Normal.tower_top_of_normal ℚ (CyclotomicField m ℚ) E
  have : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {N} ℚ E
  have : Algebra.IsIntegral ℚ E := Algebra.IsIntegral.of_finite ℚ E
  let _ : Algebra (CyclotomicField m ℚ) (SModRing hmN) := RingHom.toAlgebra
    { toFun := fun r ↦ ⟨cycToMod hmN r, cycToMod_mem_sModRing hmN r⟩
      map_one' := Subtype.ext (map_one (cycToMod hmN))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (cycToMod hmN) a b)
      map_zero' := Subtype.ext (map_zero (cycToMod hmN))
      map_add' := fun a b ↦ Subtype.ext (map_add (cycToMod hmN) a b) }
  let ψ₁ : SModRing hmN →ₐ[CyclotomicField m ℚ] E :=
    { toFun := fun F ↦ ⟨evalCusp hmN A₁ ((h⁻¹ : HOneKSubgroup N m hmN) • F),
        evalCusp_mem_closure hmN A₁ _⟩
      map_one' := by rw [smul_one]; exact Subtype.ext (map_one (evalCusp hmN A₁))
      map_mul' := fun x y ↦ by rw [smul_mul']; exact Subtype.ext (map_mul (evalCusp hmN A₁) _ _)
      map_zero' := by rw [smul_zero]; exact Subtype.ext (map_zero (evalCusp hmN A₁))
      map_add' := fun x y ↦ by
        rw [smul_add]
        exact Subtype.ext ((evalCusp hmN A₁).map_add (h⁻¹ • x) (h⁻¹ • y))
      commutes' := fun r ↦ Subtype.ext <| by
        change evalCusp hmN A₁ ((h⁻¹ : HOneKSubgroup N m hmN) •
            (⟨cycToMod hmN r, cycToMod_mem_sModRing hmN r⟩ : SModRing hmN)) = _
        have hfix : (h⁻¹ : HOneKSubgroup N m hmN) •
            (⟨cycToMod hmN r, cycToMod_mem_sModRing hmN r⟩ : SModRing hmN) =
            ⟨cycToMod hmN r, cycToMod_mem_sModRing hmN r⟩ :=
          Subtype.ext ((cycFieldToLOneK hmN r).2 (h⁻¹ : HOneKSubgroup N m hmN).1⁻¹
            (Subgroup.inv_mem _ (Subgroup.inv_mem _ h.2)))
        rw [hfix, evalCusp_cycToMod]
        rfl }
  let ψ₂ : SModRing hmN →ₐ[CyclotomicField m ℚ] E :=
    { toFun := fun F ↦ ⟨evalCusp hmN A₂ F, evalCusp_mem_closure hmN A₂ F⟩
      map_one' := Subtype.ext (map_one (evalCusp hmN A₂))
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul (evalCusp hmN A₂) _ _)
      map_zero' := Subtype.ext (map_zero (evalCusp hmN A₂))
      map_add' := fun x y ↦ Subtype.ext ((evalCusp hmN A₂).map_add x y)
      commutes' := fun r ↦ Subtype.ext (evalCusp_cycToMod hmN A₂ r) }
  have hker : RingHom.ker ψ₁.toRingHom = RingHom.ker ψ₂.toRingHom := by
    ext F
    simp only [RingHom.mem_ker, ψ₁, ψ₂, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change evalCusp hmN A₁ (h⁻¹ • F) = 0 ↔ F ∈ P₂
    rw [hh]
    change h⁻¹ • F ∈ P₁ ↔ F ∈ h • P₁
    conv_rhs => rw [← inv_inv h, Ideal.mem_inv_pointwise_smul_iff]
  let L₁ : Subalgebra (CyclotomicField m ℚ) E := ψ₁.range
  have hL₁_int : Algebra.IsIntegral (CyclotomicField m ℚ) L₁ :=
    ⟨fun ⟨y, hy⟩ ↦ by
      have hy_int : IsIntegral (CyclotomicField m ℚ) y :=
        IsIntegral.tower_top (R := ℚ) (Algebra.IsIntegral.isIntegral (R := ℚ) y)
      exact (isIntegral_algHom_iff L₁.val Subtype.val_injective).mp hy_int⟩
  have hL₁_field : IsField L₁ :=
    isField_of_isIntegral_of_isField' (Field.toIsField (CyclotomicField m ℚ))
  let L₁_sf : Subfield E :=
    { L₁.toSubring with
      inv_mem' := fun x hx ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · obtain ⟨⟨y, hy⟩, hyx⟩ := hL₁_field.mul_inv_cancel (show (⟨x, hx⟩ : L₁) ≠ 0 from
            fun h ↦ hx0 (congrArg Subtype.val h))
          have hxy : x * y = 1 := congrArg Subtype.val hyx
          rwa [inv_eq_of_mul_eq_one_right hxy] }
  let L₁_int : IntermediateField (CyclotomicField m ℚ) E :=
    L₁_sf.toIntermediateField fun r ↦ Subalgebra.algebraMap_mem L₁ r
  have he_wd : ∀ {x y : SModRing hmN}, ψ₁ x = ψ₁ y → ψ₂ x = ψ₂ y := fun {x y} hxy ↦ by
    rw [← sub_eq_zero, ← map_sub] at hxy ⊢
    exact (SetLike.ext_iff.mp hker (x - y)).mp hxy
  have ha_ex (y : L₁_int) : ∃ x : SModRing hmN, ψ₁ x = y.1 := y.2
  let e : L₁_int →ₐ[CyclotomicField m ℚ] E :=
    { toFun := fun y ↦ ψ₂ (Classical.choose (ha_ex y))
      map_one' := by
        have h1 : ψ₁ (Classical.choose (ha_ex 1)) = 1 := Classical.choose_spec (ha_ex 1)
        exact he_wd (h1.trans (map_one ψ₁).symm) |>.trans (map_one ψ₂)
      map_mul' := fun a b ↦ by
        have ha : ψ₁ (Classical.choose (ha_ex a)) = a.1 := Classical.choose_spec (ha_ex a)
        have hb : ψ₁ (Classical.choose (ha_ex b)) = b.1 := Classical.choose_spec (ha_ex b)
        have hab : ψ₁ (Classical.choose (ha_ex (a * b))) = a.1 * b.1 :=
          Classical.choose_spec (ha_ex (a * b))
        rw [← map_mul ψ₂]
        exact he_wd (by rw [hab, map_mul, ha, hb])
      map_zero' := by
        have h0 : ψ₁ (Classical.choose (ha_ex 0)) = 0 := Classical.choose_spec (ha_ex 0)
        exact he_wd (h0.trans (map_zero ψ₁).symm) |>.trans (map_zero ψ₂)
      map_add' := fun a b ↦ by
        have ha : ψ₁ (Classical.choose (ha_ex a)) = a.1 := Classical.choose_spec (ha_ex a)
        have hb : ψ₁ (Classical.choose (ha_ex b)) = b.1 := Classical.choose_spec (ha_ex b)
        have hab : ψ₁ (Classical.choose (ha_ex (a + b))) = a.1 + b.1 :=
          Classical.choose_spec (ha_ex (a + b))
        rw [← map_add ψ₂]
        exact he_wd (by rw [hab, map_add, ha, hb])
      commutes' := fun r ↦ by
        have hr : ψ₁ (Classical.choose (ha_ex (algebraMap (CyclotomicField m ℚ) L₁_int r))) =
            algebraMap (CyclotomicField m ℚ) E r :=
          Classical.choose_spec (ha_ex (algebraMap (CyclotomicField m ℚ) L₁_int r))
        exact he_wd (hr.trans (AlgHom.commutes ψ₁ r).symm) |>.trans (AlgHom.commutes ψ₂ r) }
  let σ₀ : E ≃ₐ[CyclotomicField m ℚ] E :=
    AlgEquiv.ofBijective (e.liftNormal E) (AlgHom.normal_bijective (CyclotomicField m ℚ) E E _)
  obtain ⟨σ, hσ⟩ := σ₀.exists_algEquiv_apply_algebraMap (Ω := ℂ)
  refine ⟨h⁻¹, σ, fun F ↦ ?_⟩
  have heF : e ⟨ψ₁ F, F, rfl⟩ = ψ₂ F := he_wd (Classical.choose_spec (ha_ex ⟨ψ₁ F, F, rfl⟩))
  have hlift := e.liftNormal_commutes E ⟨ψ₁ F, F, rfl⟩
  rw [heF] at hlift
  have hσF := hσ (ψ₁ F)
  change σ (ψ₁ F).1 = (σ₀ (ψ₁ F)).1 at hσF
  have hact : (⟨unop (modularFunctionFieldGLAction N (h⁻¹ : HOneKSubgroup N m hmN).1⁻¹) F.1,
      hOneK_mem_sMod hmN (h⁻¹)⁻¹ F.2⟩ : SModRing hmN) = h⁻¹ • F :=
    Subtype.ext rfl
  rw [hact]
  change σ (ψ₁ F).1 = (ψ₂ F).1
  rw [hσF]
  exact congrArg Subtype.val hlift
end AutomorphismLift
end Lib.HilbertModularForms.Silliman.DegreeOne
