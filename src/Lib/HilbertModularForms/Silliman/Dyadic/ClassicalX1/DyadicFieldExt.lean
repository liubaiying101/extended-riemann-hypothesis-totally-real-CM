module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.BaseChangeYOne
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.OrdinaryAffineModel
import Mathlib.Tactic.Lemma

/-!
# Function Field `L := K(Y₁(2^b * M')_{K₀})` as Finite Extension of `FractionRing A₀`

Defines `LOf O b M'`, `a₀ToLOf`, `fracA₀ToLOf`, `isScalarTower_A₀_frac_LOf`, and
`finiteDimensional_LOf : FiniteDimensional (FractionRing (A₀Of O hM'4 hM')) (LOf O b M')`.
-/

@[expose] public section

noncomputable section

open Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section DyadicFieldExt

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [Algebra ℤ_[2] O] [CharZero O]
variable {b M' : ℕ} [NeZero M']

/-- Function field `L := K(Y₁(2^b * M')_{K₀})`. -/
def LOf {b M' : ℕ} [NeZero M'] (_hb : 1 ≤ b) (_hM'4 : 4 ≤ M') : Type :=
  letI := dyadicMul_neZero b M'
  xOneField (FractionRing O) (2 ^ b * M')

instance {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'4 : 4 ≤ M') : Field (LOf O hb hM'4) :=
  letI := dyadicMul_neZero b M'
  letI : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
    isIntegral_yOne_fracBase O (Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b)))
  inferInstanceAs (Field (xOneField (FractionRing O) (2 ^ b * M')))

/-- Identification `LOf O hb hM'4 ≃+* xOneField (FractionRing O) (2 ^ b * M')`. -/
def lOfEquiv (hb : 1 ≤ b) (hM'4 : 4 ≤ M') :
    letI := dyadicMul_neZero b M'
    letI : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O (Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b)))
    LOf O hb hM'4 ≃+* xOneField (FractionRing O) (2 ^ b * M') :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Ring hom `A₀Of →+* LOf`. -/
def a₀ToLOf (hb : 1 ≤ b) (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] : A₀Of O hM'4 hM' →+* LOf O hb hM'4 :=
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  (lOfEquiv O hb hM'4).symm.toRingHom.comp
    ((fracForgetDyadicRingHom O hb hM'4).comp
      ((baseChangeFracIso O hM'4 hM').toRingHom.comp
        (algebraMap (A₀Of O hM'4 hM') (xOneField O M'))))

/-- Ring hom `FractionRing A₀Of →+* LOf`. -/
def fracA₀ToLOf (hb : 1 ≤ b) (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] : FractionRing (A₀Of O hM'4 hM') →+* LOf O hb hM'4 :=
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have _ : IsFractionRing (A₀Of O hM'4 hM') (xOneField O M') := isFractionRing_A₀Of O hM'4 hM'
  let eFrac : FractionRing (A₀Of O hM'4 hM') ≃+* xOneField O M' :=
    (FractionRing.algEquiv (A₀Of O hM'4 hM') (xOneField O M')).toRingEquiv
  (lOfEquiv O hb hM'4).symm.toRingHom.comp
    ((fracForgetDyadicRingHom O hb hM'4).comp
      ((baseChangeFracIso O hM'4 hM').toRingHom.comp eFrac.toRingHom))

lemma isScalarTower_A₀_frac_LOf (hb : 1 ≤ b) (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] :
    let _ : Algebra (A₀Of O hM'4 hM') (LOf O hb hM'4) := (a₀ToLOf O hb hM'4 hM').toAlgebra
    let _ : Algebra (FractionRing (A₀Of O hM'4 hM')) (LOf O hb hM'4) :=
      (fracA₀ToLOf O hb hM'4 hM').toAlgebra
    IsScalarTower (A₀Of O hM'4 hM') (FractionRing (A₀Of O hM'4 hM')) (LOf O hb hM'4) := by
  let _ : Algebra (A₀Of O hM'4 hM') (LOf O hb hM'4) := (a₀ToLOf O hb hM'4 hM').toAlgebra
  let _ : Algebra (FractionRing (A₀Of O hM'4 hM')) (LOf O hb hM'4) :=
    (fracA₀ToLOf O hb hM'4 hM').toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
  have _ : IsFractionRing (A₀Of O hM'4 hM') (xOneField O M') := isFractionRing_A₀Of O hM'4 hM'
  change (a₀ToLOf O hb hM'4 hM') a =
    (fracA₀ToLOf O hb hM'4 hM') (algebraMap (A₀Of O hM'4 hM') (FractionRing (A₀Of O hM'4 hM')) a)
  simp [a₀ToLOf, fracA₀ToLOf]

theorem finiteDimensional_LOf (hb : 1 ≤ b) (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] :
    let _ : Algebra (FractionRing (A₀Of O hM'4 hM')) (LOf O hb hM'4) :=
      (fracA₀ToLOf O hb hM'4 hM').toAlgebra
    FiniteDimensional (FractionRing (A₀Of O hM'4 hM')) (LOf O hb hM'4) := by
  let _ : Algebra (FractionRing (A₀Of O hM'4 hM')) (LOf O hb hM'4) :=
    (fracA₀ToLOf O hb hM'4 hM').toAlgebra
  let K₀ := FractionRing O
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4 : 4 ≤ 2 ^ b * M' := Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing K₀ M') := isIntegral_yOne_fracBase O hM'4
  have _ : IsDomain (yOneBaseRing K₀ (2 ^ b * M')) := isIntegral_yOne_fracBase O hN4
  let P := Polynomial K₀
  let ψN : P →+* yOneBaseRing K₀ (2 ^ b * M') :=
    Polynomial.eval₂RingHom (baseToYOneRingHom K₀ (2 ^ b * M')) (jUniv K₀ (2 ^ b * M') - 1728)
  let ψM : P →+* yOneBaseRing K₀ M' :=
    Polynomial.eval₂RingHom (baseToYOneRingHom K₀ M') (jUniv K₀ M' - 1728)
  have hfinN : ψN.Finite := ringHomFinite_yOneBase_over_jSub_field K₀ O (algebraMap O K₀) hN4
  let F := FractionRing P
  let gN : P →+* LOf O hb hM'4 :=
    ((lOfEquiv O hb hM'4).symm.toRingHom.comp
      (algebraMap (yOneBaseRing K₀ (2 ^ b * M')) (xOneField K₀ (2 ^ b * M')))).comp ψN
  have hgN : Function.Injective gN :=
    (lOfEquiv O hb hM'4).symm.injective.comp
      ((IsFractionRing.injective (yOneBaseRing K₀ (2 ^ b * M')) (xOneField K₀ (2 ^ b * M'))).comp
        (injective_polyEval_jSub K₀ O (algebraMap O K₀) hN4))
  let fracN : F →+* LOf O hb hM'4 := IsFractionRing.lift (A := P) (K := F) (g := gN) hgN
  let gM : P →+* xOneField K₀ M' :=
    (algebraMap (yOneBaseRing K₀ M') (xOneField K₀ M')).comp ψM
  have hgM : Function.Injective gM :=
    (IsFractionRing.injective (yOneBaseRing K₀ M') (xOneField K₀ M')).comp
      (injective_polyEval_jSub K₀ O (algebraMap O K₀) hM'4)
  let fracM : F →+* xOneField K₀ M' := IsFractionRing.lift (A := P) (K := F) (g := gM) hgM
  have _ : IsFractionRing (A₀Of O hM'4 hM') (xOneField O M') := isFractionRing_A₀Of O hM'4 hM'
  let eFrac : FractionRing (A₀Of O hM'4 hM') ≃+* xOneField O M' :=
    (FractionRing.algEquiv (A₀Of O hM'4 hM') (xOneField O M')).toRingEquiv
  let fF_to_A : F →+* FractionRing (A₀Of O hM'4 hM') :=
    eFrac.symm.toRingHom.comp ((baseChangeFracIso O hM'4 hM').symm.toRingHom.comp fracM)
  have hcomp_F : (fracA₀ToLOf O hb hM'4 hM').comp fF_to_A = fracN := by
    apply IsFractionRing.ringHom_ext (A := P)
    intro p
    simp only [RingHom.comp_apply, fF_to_A, fracN, fracM, fracA₀ToLOf, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, IsFractionRing.lift_algebraMap]
    change (lOfEquiv O hb hM'4).symm (fracForgetDyadicRingHom O hb hM'4 ((baseChangeFracIso O hM'4 hM')
      (eFrac (eFrac.symm ((baseChangeFracIso O hM'4 hM').symm (gM p)))))) = gN p
    rw [eFrac.apply_symm_apply, (baseChangeFracIso O hM'4 hM').apply_symm_apply]
    change (lOfEquiv O hb hM'4).symm (fracForgetDyadicRingHom O hb hM'4
      (algebraMap (yOneBaseRing K₀ M') (xOneField K₀ M') (ψM p))) =
      (lOfEquiv O hb hM'4).symm (algebraMap (yOneBaseRing K₀ (2 ^ b * M'))
        (xOneField K₀ (2 ^ b * M')) (ψN p))
    rw [fracForgetDyadicRingHom_algebraMap]
    have hψeq : (yOneForgetDyadicRingHom K₀ hb hM'4).comp ψM = ψN := by
      apply Polynomial.ringHom_ext
      · intro r; simp [ψM, ψN, yOneForgetDyadicRingHom_comp_base]
      · simp [ψM, ψN, yOneForgetDyadicRingHom_jUniv, map_sub, map_ofNat]
    have hpy : yOneForgetDyadicRingHom (FractionRing O) hb hM'4 (ψM p) = ψN p :=
      congrArg (· p) hψeq
    rw [hpy]
  let _ : Algebra F (LOf O hb hM'4) := fracN.toAlgebra
  let _ : Algebra F (FractionRing (A₀Of O hM'4 hM')) := fF_to_A.toAlgebra
  have hsc : IsScalarTower F (FractionRing (A₀Of O hM'4 hM')) (LOf O hb hM'4) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (congrArg (· x) hcomp_F).symm
  have hFinFL : Module.Finite F (LOf O hb hM'4) := by
    let _ : Algebra P (yOneBaseRing K₀ (2 ^ b * M')) := ψN.toAlgebra
    have _ : Module.Finite P (yOneBaseRing K₀ (2 ^ b * M')) := hfinN
    obtain ⟨S, hS_fin, hS⟩ := Submodule.fg_def.mp
      (Module.Finite.fg_top : (⊤ : Submodule P (yOneBaseRing K₀ (2 ^ b * M'))).FG)
    let ιL : yOneBaseRing K₀ (2 ^ b * M') →+* LOf O hb hM'4 :=
      (lOfEquiv O hb hM'4).symm.toRingHom.comp
        (algebraMap (yOneBaseRing K₀ (2 ^ b * M')) (xOneField K₀ (2 ^ b * M')))
    let A := Algebra.adjoin F (ιL '' S)
    have hint_P : Algebra.IsIntegral P (yOneBaseRing K₀ (2 ^ b * M')) :=
      Algebra.IsIntegral.of_finite P _
    have hint_A : ∀ x ∈ ιL '' S, IsIntegral F x := by
      rintro _ ⟨s, _, rfl⟩
      obtain ⟨q, hqm, hqs⟩ := hint_P.isIntegral s
      refine ⟨q.map (algebraMap P F), hqm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomm : (algebraMap F (LOf O hb hM'4)).comp (algebraMap P F) = ιL.comp ψN :=
        RingHom.ext fun p ↦ IsFractionRing.lift_algebraMap (A := P) (K := F) (g := gN) (hg := hgN) p
      rw [hcomm, ← Polynomial.hom_eval₂]
      change ιL (Polynomial.eval₂ (algebraMap P (yOneBaseRing K₀ (2 ^ b * M'))) s q) = 0
      rw [hqs, map_zero]
    have hFinA : Module.Finite F A :=
      Algebra.finite_adjoin_of_finite_of_isIntegral (Set.Finite.image ιL hS_fin) hint_A
    have hA_field : IsField A := by
      have _ : Algebra.IsIntegral F A := Algebra.IsIntegral.adjoin fun x hx ↦ hint_A x hx
      exact isField_of_isIntegral_of_isField' (Field.toIsField F)
    have himg : ∀ r : yOneBaseRing K₀ (2 ^ b * M'), ιL r ∈ A := by
      intro r
      have hr : r ∈ Submodule.span P S := hS ▸ trivial
      refine Submodule.span_induction (mem := fun s hs ↦ Algebra.subset_adjoin ⟨s, hs, rfl⟩)
        (zero := by simp) (add := fun x y _ _ hx hy ↦ by rw [map_add]; exact A.add_mem hx hy)
        (smul := fun p x _ hx ↦ ?_) hr
      change ιL (ψN p * x) ∈ A
      rw [map_mul]
      have hψ : ιL (ψN p) = algebraMap F (LOf O hb hM'4) (algebraMap P F p) := by
        change gN p = fracN (algebraMap P F p)
        exact (IsFractionRing.lift_algebraMap (A := P) (K := F) (g := gN) (hg := hgN) p).symm
      rw [hψ]
      exact A.mul_mem (A.algebraMap_mem _) hx
    have hA_top : A = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, b, hb', hab⟩ := IsFractionRing.div_surjective
        (A := yOneBaseRing K₀ (2 ^ b * M')) (lOfEquiv O hb hM'4 x)
      have hb0 : ιL b ≠ 0 :=
        (map_ne_zero_iff ιL ((lOfEquiv O hb hM'4).symm.injective.comp
          (IsFractionRing.injective _ _))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb')
      obtain ⟨invb, hinvb⟩ := hA_field.mul_inv_cancel (show (⟨ιL b, himg b⟩ : A) ≠ 0 from
        fun h ↦ hb0 (congrArg Subtype.val h))
      have hinv_eq : (invb : LOf O hb hM'4) = (ιL b)⁻¹ := by
        have h1 : (ιL b) * (invb : LOf O hb hM'4) = 1 := congrArg Subtype.val hinvb
        exact eq_inv_of_mul_eq_one_right h1
      have hx_eq : x = ιL a * (invb : LOf O hb hM'4) := by
        calc x = (lOfEquiv O hb hM'4).symm (lOfEquiv O hb hM'4 x) :=
              ((lOfEquiv O hb hM'4).symm_apply_apply x).symm
          _ = (lOfEquiv O hb hM'4).symm (algebraMap _ _ a / algebraMap _ _ b) := by rw [← hab]
          _ = ιL a / ιL b := by rw [map_div₀]; rfl
          _ = ιL a * (ιL b)⁻¹ := div_eq_mul_inv _ _
          _ = ιL a * (invb : LOf O hb hM'4) := by rw [← hinv_eq]
      rw [hx_eq]
      exact A.mul_mem (himg a) invb.2
    exact Module.Finite.equiv (LinearEquiv.ofTop (Subalgebra.toSubmodule A)
      (by simpa using congrArg Subalgebra.toSubmodule hA_top))
  exact Module.Finite.of_restrictScalars_finite F (FractionRing (A₀Of O hM'4 hM')) (LOf O hb hM'4)

end DyadicFieldExt

end Lib.HilbertModularForms.Geometry.Classical.X1
