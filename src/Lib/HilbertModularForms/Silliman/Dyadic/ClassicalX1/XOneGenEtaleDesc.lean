module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenEtale
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenEtaleLoc
import Mathlib.Tactic.Lemma

/-!
# Étale Descent to `Y₁(M')_O[(j(j-1728))⁻¹]` over `cuspBaseJLoc O`

Constructs `yOneFiveJLoc O` and `yOneBaseJLoc O N`, proves `yOneFiveJLoc O` is `cuspBaseJLoc O`-
isomorphic to `AdjoinRoot (fiveJEtalePoly ...)`, lifts `yOneForgetLeft` and `yOneForgetFive`, and
descends `Algebra.Etale` to `yOneBaseJLoc O M'` over `cuspBaseJLoc O`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section CuspBaseJLocHoms

variable (O : Type) [CommRing O]

lemma isDomain_cuspBaseJ [IsDomain O] : IsDomain (cuspBaseJ O) := by
  have hne : (1 + 1728 * X : Polynomial O) ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval 0) h0
    simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X, mul_zero, add_zero, eval_zero] at h
    exact one_ne_zero h
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (cuspBaseJ O)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hne))

lemma isDomain_cuspBaseJLoc [IsDomain O] : IsDomain (cuspBaseJLoc O) := by
  let _ : IsDomain (cuspBaseJ O) := isDomain_cuspBaseJ O
  have hinj : Function.Injective (algebraMap (Polynomial O) (cuspBaseJ O)) := by
    have hne : (1 + 1728 * X : Polynomial O) ≠ 0 := fun h0 ↦ by
      have h := congrArg (Polynomial.eval 0) h0
      simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X, mul_zero, add_zero,
        eval_zero] at h
      exact one_ne_zero h
    exact IsLocalization.injective (cuspBaseJ O)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hne))
  have hne : cuspParamJ O ≠ 0 := fun h0 ↦ by
    apply Polynomial.X_ne_zero (R := O)
    exact hinj (h0.trans (map_zero _).symm)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (cuspBaseJLoc O)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hne))

/-- Parameter `t_j = (j - 1728)⁻¹` in `cuspBaseJLoc O`. -/
def cuspBaseJLoc_tj : cuspBaseJLoc O :=
  algebraMap (cuspBaseJ O) (cuspBaseJLoc O) (cuspParamJ O)

lemma isUnit_cuspBaseJLoc_tj : IsUnit (cuspBaseJLoc_tj O) :=
  IsLocalization.Away.algebraMap_isUnit (cuspParamJ O)

/-- Inverse parameter `t_j⁻¹ = j - 1728` in `cuspBaseJLoc O`. -/
def cuspBaseJLoc_tj_inv : cuspBaseJLoc O :=
  ((isUnit_cuspBaseJLoc_tj O).unit⁻¹ : (cuspBaseJLoc O)ˣ)

lemma isUnit_cuspBaseJLoc_tj_inv : IsUnit (cuspBaseJLoc_tj_inv O) :=
  Units.isUnit _

lemma isUnit_cuspBaseJLoc_one_add :
    IsUnit (1 + 1728 * (((isUnit_cuspBaseJLoc_tj_inv O).unit⁻¹ : (cuspBaseJLoc O)ˣ) :
      cuspBaseJLoc O)) := by
  have hu : (((isUnit_cuspBaseJLoc_tj_inv O).unit⁻¹ : (cuspBaseJLoc O)ˣ) : cuspBaseJLoc O) =
      cuspBaseJLoc_tj O := by
    have h : ((isUnit_cuspBaseJLoc_tj_inv O).unit : (cuspBaseJLoc O)ˣ) =
        (isUnit_cuspBaseJLoc_tj O).unit⁻¹ := by
      ext1; exact (isUnit_cuspBaseJLoc_tj_inv O).unit_spec
    rw [h, inv_inv]; rfl
  rw [hu]
  have h1 : 1 + 1728 * cuspBaseJLoc_tj O =
      algebraMap (cuspBaseJ O) (cuspBaseJLoc O)
        (algebraMap (Polynomial O) (cuspBaseJ O) (1 + 1728 * X)) := by
    simp only [map_add, map_one, map_mul, map_ofNat]
    rfl
  rw [h1]
  exact (IsLocalization.Away.algebraMap_isUnit (1 + 1728 * X : Polynomial O)).map _

def cuspBaseJToAway {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (jA : A) (hjA : IsUnit (jA * (jA - 1728))) : cuspBaseJ O →ₐ[O] A :=
  let hj_sub : IsUnit (jA - 1728) := (IsUnit.mul_iff.mp hjA).2
  let tjA : A := (hj_sub.unit⁻¹ : Aˣ)
  have h1 : IsUnit (aeval tjA (1 + 1728 * X : Polynomial O)) := by
    have hmul : 1 + 1728 * tjA = jA * tjA := by
      have hunit : (jA - 1728) * tjA = 1 := by
        have h := Units.mul_inv hj_sub.unit
        rwa [hj_sub.unit_spec] at h
      have : jA = (jA - 1728) + 1728 := by ring
      rw [this, add_mul, hunit, add_comm]
    simp only [map_add, map_one, map_mul, map_ofNat, aeval_X]
    rw [hmul]
    exact (IsUnit.mul_iff.mp hjA).1.mul (Units.isUnit _)
  IsLocalization.Away.liftAlgHom (1 + 1728 * X : Polynomial O) h1

/-- Canonical `O`-algebra homomorphism `cuspBaseJLoc O →ₐ[O] A` sending `t_j ↦ (jA - 1728)⁻¹`. -/
def cuspBaseJLocToAway {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (jA : A) (hjA : IsUnit (jA * (jA - 1728))) : cuspBaseJLoc O →ₐ[O] A :=
  have h2 : IsUnit (cuspBaseJToAway jA hjA (cuspParamJ O)) := by
    change IsUnit (cuspBaseJToAway jA hjA (algebraMap (Polynomial O) (cuspBaseJ O) X))
    dsimp only [cuspBaseJToAway]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change IsUnit (aeval _ X)
    rw [aeval_X]
    exact Units.isUnit _
  IsLocalization.Away.liftAlgHom (cuspParamJ O) h2

lemma cuspBaseJLocToAway_tj {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (jA : A) (hjA : IsUnit (jA * (jA - 1728))) :
    cuspBaseJLocToAway jA hjA (cuspBaseJLoc_tj O) = ((IsUnit.mul_iff.mp hjA).2.unit⁻¹ : Aˣ) := by
  dsimp only [cuspBaseJLocToAway, cuspBaseJLoc_tj]
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  change cuspBaseJToAway jA hjA (algebraMap (Polynomial O) (cuspBaseJ O) X) = _
  dsimp only [cuspBaseJToAway]
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  change aeval _ X = _
  rw [aeval_X]

lemma cuspBaseJLocToAway_tj_inv {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (jA : A) (hjA : IsUnit (jA * (jA - 1728))) :
    cuspBaseJLocToAway jA hjA (cuspBaseJLoc_tj_inv O) = jA - 1728 := by
  let f : cuspBaseJLoc O →ₐ[O] A := cuspBaseJLocToAway (O := O) jA hjA
  let hj_sub := (IsUnit.mul_iff.mp hjA).2
  have htj : f (cuspBaseJLoc_tj O) * (jA - 1728) = 1 := by
    rw [cuspBaseJLocToAway_tj]
    have h := Units.inv_mul hj_sub.unit
    rwa [hj_sub.unit_spec] at h
  have hprod : f (cuspBaseJLoc_tj O) * f (cuspBaseJLoc_tj_inv O) = 1 := by
    rw [← map_mul]
    have hm : cuspBaseJLoc_tj O * cuspBaseJLoc_tj_inv O = 1 := by
      have h := Units.mul_inv (isUnit_cuspBaseJLoc_tj O).unit
      rwa [(isUnit_cuspBaseJLoc_tj O).unit_spec] at h
    rw [hm, map_one]
  calc f (cuspBaseJLoc_tj_inv O)
      = ((jA - 1728) * f (cuspBaseJLoc_tj O)) * f (cuspBaseJLoc_tj_inv O) := by
        rw [mul_comm (jA - 1728), htj, one_mul]
    _ = (jA - 1728) * (f (cuspBaseJLoc_tj O) * f (cuspBaseJLoc_tj_inv O)) := by ring
    _ = jA - 1728 := by rw [hprod, mul_one]

lemma cuspBaseJLocToAway_comp {O A B : Type} [CommRing O] [CommRing A] [CommRing B]
    [Algebra O A] [Algebra O B] (g : A →ₐ[O] B)
    (jA : A) (hjA : IsUnit (jA * (jA - 1728)))
    (jB : B) (hjB : IsUnit (jB * (jB - 1728))) (hg : g jA = jB) :
    g.comp (cuspBaseJLocToAway jA hjA) = cuspBaseJLocToAway jB hjB := by
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (cuspParamJ O)) ?_
  refine IsLocalization.ringHom_ext (Submonoid.powers (1 + 1728 * X : Polynomial O)) ?_
  refine Polynomial.ringHom_ext' ?_ ?_
  · ext r
    change g (cuspBaseJLocToAway jA hjA (algebraMap O (cuspBaseJLoc O) r)) =
      cuspBaseJLocToAway jB hjB (algebraMap O (cuspBaseJLoc O) r)
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  · change g (cuspBaseJLocToAway jA hjA (cuspBaseJLoc_tj O)) =
      cuspBaseJLocToAway jB hjB (cuspBaseJLoc_tj O)
    rw [cuspBaseJLocToAway_tj, cuspBaseJLocToAway_tj]
    let hjA_sub := (IsUnit.mul_iff.mp hjA).2
    let hjB_sub := (IsUnit.mul_iff.mp hjB).2
    have hmulA : (hjA_sub.unit⁻¹ : Aˣ) * (jA - 1728) = 1 := by
      have h := Units.inv_mul hjA_sub.unit
      rwa [hjA_sub.unit_spec] at h
    have hmulB : (hjB_sub.unit⁻¹ : Bˣ) * (jB - 1728) = 1 := by
      have h := Units.inv_mul hjB_sub.unit
      rwa [hjB_sub.unit_spec] at h
    have hmul_eq : g (hjA_sub.unit⁻¹ : Aˣ) * (jB - 1728) = 1 := by
      have hsub : g (jA - 1728) = jB - 1728 := by rw [map_sub, map_ofNat, hg]
      rw [← hsub, ← map_mul, hmulA, map_one]
    exact hjB_sub.mul_right_cancel (hmul_eq.trans hmulB.symm)

end CuspBaseJLocHoms

section FiveJEtaleIso

/-- `j₅` on `yOneFiveRing O`. -/
def yOneFiveJ (O : Type) [CommRing O] : yOneFiveRing O :=
  (tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j

/-- `Y₁(5)_O[(j₅(j₅-1728))⁻¹]`. -/
abbrev yOneFiveJLoc (O : Type) [CommRing O] : Type :=
  Localization.Away (yOneFiveJ O * (yOneFiveJ O - 1728))

lemma yOneFiveJLoc_isUnit (O : Type) [CommRing O] :
    IsUnit (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O) *
      (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O) - 1728)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := yOneFiveJLoc O)
    (yOneFiveJ O * (yOneFiveJ O - 1728))
  simpa only [map_mul, map_sub, map_ofNat] using h

lemma etale_yOneFiveJLoc (O : Type) [CommRing O] [IsDomain O] (h5 : IsUnit (5 : O)) :
    letI : Algebra (cuspBaseJLoc O) (yOneFiveJLoc O) :=
      (cuspBaseJLocToAway (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O))
        (yOneFiveJLoc_isUnit O)).toRingHom.toAlgebra
    Algebra.Etale (cuspBaseJLoc O) (yOneFiveJLoc O) := by
  let _ : Algebra (cuspBaseJLoc O) (yOneFiveJLoc O) :=
    (cuspBaseJLocToAway (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O))
      (yOneFiveJLoc_isUnit O)).toRingHom.toAlgebra
  let R₀ := cuspBaseJLoc O
  let tj_inv := cuspBaseJLoc_tj_inv O
  let _ : Algebra R₀ (yOneFiveJLoc O) := inferInstance
  let P := fiveJEtalePoly R₀ tj_inv
  let Q := AdjoinRoot P
  have h5_R₀ : IsUnit (5 : R₀) := by
    simpa only [map_ofNat] using h5.map (algebraMap O R₀)
  have _ : IsDomain R₀ := isDomain_cuspBaseJLoc O
  have _ : Nontrivial R₀ := inferInstance
  have _ : Algebra.Etale R₀ Q :=
    etale_adjoinRoot_fiveJEtalePoly h5_R₀ tj_inv (isUnit_cuspBaseJLoc_tj_inv O)
      (isUnit_cuspBaseJLoc_one_add O)
  let s₅ : yOneFiveJLoc O := algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveParam O)
  have hs₅_rel : Polynomial.aeval s₅ P = 0 := by
    dsimp only [P, fiveJEtalePoly]
    rw [map_add, map_pow, map_mul, aeval_C]
    have hc6 : Polynomial.aeval s₅ (c6FivePoly R₀) =
        algebraMap (yOneFiveRing O) (yOneFiveJLoc O)
          (algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O)) := by
      simp only [c6FivePoly, s₅, yOneFiveParam, map_add, map_sub, map_neg, map_mul, map_pow,
        map_ofNat, map_one, aeval_X]
    have hy5 : Polynomial.aeval s₅ (yOneFivePoly R₀) =
        algebraMap (yOneFiveRing O) (yOneFiveJLoc O)
          (algebraMap (Polynomial O) (yOneFiveRing O) (yOneFivePoly O)) := by
      simp only [yOneFivePoly, s₅, yOneFiveParam, map_sub, map_add, map_mul, map_pow, map_ofNat,
        map_one, aeval_X]
    have htj_map : algebraMap R₀ (yOneFiveJLoc O) tj_inv =
        algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O - 1728) := by
      change cuspBaseJLocToAway _ _ tj_inv = _
      rw [cuspBaseJLocToAway_tj_inv]; simp only [map_sub, map_ofNat]
    rw [hc6, hy5, htj_map, ← map_mul, mul_comm (yOneFiveJ O - 1728),
      ← map_pow, ← map_add]
    have hid := tateFive_mul_j_sub_1728 O
    change algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) * (yOneFiveJ O - 1728) =
        algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O) ^ 2 at hid
    have hsum : algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O) ^ 2 +
        algebraMap (Polynomial O) (yOneFiveRing O) (yOneFivePoly O) * (yOneFiveJ O - 1728) = 0 := by
      calc algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O) ^ 2 +
            algebraMap (Polynomial O) (yOneFiveRing O) (yOneFivePoly O) * (yOneFiveJ O - 1728)
          = algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O) ^ 2 -
              (-(algebraMap (Polynomial O) (yOneFiveRing O) (yOneFivePoly O)) *
                (yOneFiveJ O - 1728)) := by ring
        _ = algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O) ^ 2 -
              algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) *
                (yOneFiveJ O - 1728) := by rw [map_neg]
        _ = 0 := by rw [hid, sub_self]
    rw [hsum, map_zero]
  let fwd : Q →ₐ[R₀] yOneFiveJLoc O := AdjoinRoot.liftAlgHom P (Algebra.ofId R₀ _) s₅ hs₅_rel
  have hfwd_root : fwd (AdjoinRoot.root P) = s₅ := by
    exact AdjoinRoot.liftAlgHom_root P (Algebra.ofId R₀ (yOneFiveJLoc O)) s₅ hs₅_rel
  let mkQ : Polynomial R₀ →+* Q := AdjoinRoot.mk P
  have hmkQ_X : mkQ X = AdjoinRoot.root P := AdjoinRoot.mk_X
  have hy_unit_Q : IsUnit (mkQ (yOneFivePoly R₀)) :=
    isUnit_yOneFivePoly_adjoinRoot h5_R₀ tj_inv
  have hy_eq_aeval : aeval (AdjoinRoot.root P) (yOneFivePoly O) = mkQ (yOneFivePoly R₀) := by
    simp only [yOneFivePoly, map_mul, map_pow, map_sub, map_add, map_ofNat, map_one, aeval_X,
      hmkQ_X]
  let φ₅ : yOneFiveRing O →ₐ[O] Q :=
    IsLocalization.Away.liftAlgHom _ (by rw [hy_eq_aeval]; exact hy_unit_Q)
  have hφ₅_sub : φ₅ (yOneFiveJ O - 1728) = algebraMap R₀ Q tj_inv := by
    have hmul := congrArg φ₅ (tateFive_mul_j_sub_1728 O)
    rw [map_mul, map_pow] at hmul
    have hc6_map : φ₅ (algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O)) =
        mkQ (c6FivePoly R₀) := by
      dsimp only [φ₅]
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      simp only [c6FivePoly, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hmkQ_X]
    have hy_map : φ₅ (algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O)) =
        -mkQ (yOneFivePoly R₀) := by
      rw [map_neg, map_neg]
      dsimp only [φ₅]
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hy_eq_aeval]
    have hP0 : mkQ (c6FivePoly R₀) ^ 2 + algebraMap R₀ Q tj_inv * mkQ (yOneFivePoly R₀) = 0 := by
      have h0 : mkQ P = 0 := AdjoinRoot.mk_self
      change mkQ (c6FivePoly R₀ ^ 2 + C tj_inv * yOneFivePoly R₀) = 0 at h0
      rw [map_add, map_pow, map_mul] at h0
      exact h0
    rw [hc6_map, hy_map] at hmul
    have hprod_eq : -mkQ (yOneFivePoly R₀) * φ₅ (yOneFiveJ O - 1728) =
        -mkQ (yOneFivePoly R₀) * algebraMap R₀ Q tj_inv := by
      dsimp only [yOneFiveJ]
      rw [hmul, eq_neg_of_add_eq_zero_left hP0]
      ring
    exact hy_unit_Q.neg.mul_left_cancel hprod_eq
  have hj_unit_Q : IsUnit (φ₅ (yOneFiveJ O * (yOneFiveJ O - 1728))) := by
    rw [map_mul]
    have hsub_u : IsUnit (φ₅ (yOneFiveJ O - 1728)) := by
      rw [hφ₅_sub]; exact (isUnit_cuspBaseJLoc_tj_inv O).map _
    have hj_eq : φ₅ (yOneFiveJ O) = algebraMap R₀ Q (tj_inv + 1728) := by
      calc φ₅ (yOneFiveJ O) = φ₅ ((yOneFiveJ O - 1728) + 1728) := by ring_nf
        _ = φ₅ (yOneFiveJ O - 1728) + 1728 := by rw [map_add, map_ofNat]
        _ = algebraMap R₀ Q (tj_inv + 1728) := by rw [hφ₅_sub, map_add, map_ofNat]
    have h1728_u : IsUnit (tj_inv + 1728) := by
      have hfact : tj_inv + 1728 =
          tj_inv * (1 + 1728 * (((isUnit_cuspBaseJLoc_tj_inv O).unit⁻¹ : R₀ˣ) : R₀)) := by
        have hinv : tj_inv * (((isUnit_cuspBaseJLoc_tj_inv O).unit⁻¹ : R₀ˣ) : R₀) = 1 := by
          have h := Units.mul_inv (isUnit_cuspBaseJLoc_tj_inv O).unit
          rwa [(isUnit_cuspBaseJLoc_tj_inv O).unit_spec] at h
        symm
        calc tj_inv * (1 + 1728 * (((isUnit_cuspBaseJLoc_tj_inv O).unit⁻¹ : R₀ˣ) : R₀))
            = tj_inv + 1728 * (tj_inv * (((isUnit_cuspBaseJLoc_tj_inv O).unit⁻¹ : R₀ˣ) : R₀)) := by
              ring
          _ = tj_inv + 1728 := by rw [hinv, mul_one]
      rw [hfact]
      exact (isUnit_cuspBaseJLoc_tj_inv O).mul (isUnit_cuspBaseJLoc_one_add O)
    rw [hj_eq]
    exact (h1728_u.map _).mul hsub_u
  let bwdO : yOneFiveJLoc O →ₐ[O] Q := IsLocalization.Away.liftAlgHom _ hj_unit_Q
  have hbwd_comm : bwdO.comp (cuspBaseJLocToAway
      (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O)) (yOneFiveJLoc_isUnit O)) =
      IsScalarTower.toAlgHom O R₀ Q := by
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (cuspParamJ O)) ?_
    refine IsLocalization.ringHom_ext (Submonoid.powers (1 + 1728 * X : Polynomial O)) ?_
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext r
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.comp_apply]
      have halg : algebraMap (cuspBaseJ O) (cuspBaseJLoc O)
          (algebraMap (Polynomial O) (cuspBaseJ O) (C r)) = algebraMap O R₀ r := by
        change algebraMap (cuspBaseJ O) (cuspBaseJLoc O)
          (algebraMap (Polynomial O) (cuspBaseJ O) (algebraMap O (Polynomial O) r)) = _
        rw [← IsScalarTower.algebraMap_apply O (Polynomial O) (cuspBaseJ O),
          ← IsScalarTower.algebraMap_apply O (cuspBaseJ O) (cuspBaseJLoc O)]
      rw [halg, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    · let φR : cuspBaseJLoc O →ₐ[O] yOneFiveJLoc O :=
        cuspBaseJLocToAway (O := O)
          (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O)) (yOneFiveJLoc_isUnit O)
      change bwdO (φR (cuspBaseJLoc_tj O)) = algebraMap R₀ Q (cuspBaseJLoc_tj O)
      have h1 : bwdO (φR tj_inv) = algebraMap R₀ Q tj_inv := by
        dsimp only [φR]
        rw [cuspBaseJLocToAway_tj_inv]
        dsimp only [bwdO]
        rw [← map_ofNat (algebraMap (yOneFiveRing O) (yOneFiveJLoc O)) 1728, ← map_sub,
          IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        exact hφ₅_sub
      have hmul1 : bwdO (φR (cuspBaseJLoc_tj O)) * algebraMap R₀ Q tj_inv = 1 := by
        rw [← h1, ← map_mul, ← map_mul]
        have hm : cuspBaseJLoc_tj O * tj_inv = 1 := by
          have h := Units.mul_inv (isUnit_cuspBaseJLoc_tj O).unit
          rwa [(isUnit_cuspBaseJLoc_tj O).unit_spec] at h
        rw [hm, map_one, map_one]
      have hmul2 : algebraMap R₀ Q (cuspBaseJLoc_tj O) * algebraMap R₀ Q tj_inv = 1 := by
        rw [← map_mul]
        have hm : cuspBaseJLoc_tj O * tj_inv = 1 := by
          have h := Units.mul_inv (isUnit_cuspBaseJLoc_tj O).unit
          rwa [(isUnit_cuspBaseJLoc_tj O).unit_spec] at h
        rw [hm, map_one]
      exact ((isUnit_cuspBaseJLoc_tj_inv O).map (algebraMap R₀ Q)).mul_right_cancel
        (hmul1.trans hmul2.symm)
  let bwd : yOneFiveJLoc O →ₐ[R₀] Q :=
    { toRingHom := bwdO.toRingHom
      commutes' := fun r ↦ AlgHom.congr_fun hbwd_comm r }
  have hb : bwd s₅ = AdjoinRoot.root P := by
    change bwdO (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveParam O)) = _
    dsimp only [bwdO, s₅, yOneFiveParam]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change (φ₅ : yOneFiveRing O →ₐ[O] Q) (algebraMap (Polynomial O) (yOneFiveRing O) X) = _
    dsimp only [φ₅]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact aeval_X _
  let e : Q ≃ₐ[R₀] yOneFiveJLoc O :=
    AlgEquiv.ofAlgHom fwd bwd
      (by
        apply AlgHom.toRingHom_injective
        refine IsLocalization.ringHom_ext
          (Submonoid.powers (yOneFiveJ O * (yOneFiveJ O - 1728))) ?_
        refine IsLocalization.ringHom_ext (Submonoid.powers (yOneFivePoly O)) ?_
        refine Polynomial.ringHom_ext' ?_ ?_
        · ext r
          change fwd (bwdO (algebraMap O (yOneFiveJLoc O) r)) = algebraMap O (yOneFiveJLoc O) r
          rw [bwdO.commutes, IsScalarTower.algebraMap_apply O R₀ Q]
          change fwd (algebraMap R₀ Q (algebraMap O R₀ r)) = algebraMap O (yOneFiveJLoc O) r
          rw [fwd.commutes]
          exact (cuspBaseJLocToAway (O := O)
            (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O))
            (yOneFiveJLoc_isUnit O)).commutes r
        · change fwd (bwd s₅) = s₅
          rw [hb, hfwd_root])
      (by
        apply AdjoinRoot.algHom_ext
        change bwd (fwd (AdjoinRoot.root P)) = AdjoinRoot.root P
        rw [hfwd_root]
        exact hb)
  exact Algebra.Etale.of_equiv e

end FiveJEtaleIso

end Lib.HilbertModularForms.Geometry.Classical.X1
