module

public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneFiveModel
public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneForgetFive
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.Tactic.Lemma

/-!
# Normal Integral Modular Curve `X₁(M')_O` over `O`

For `5 ∣ M'` and a DVR `O` of characteristic `0` with `M' ∈ Oˣ`, defines `xOne O h5M hM'` as
`projectiveLineNormalization O (xOneCoord O h5M hM')` and proves `Module.Finite` on both affine charts.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma injective_of_moduleFlat_of_isDomain {R S : Type} [CommRing R] [IsDomain R]
    [CommRing S] [Nontrivial S] [Algebra R S] [Module.Flat R S] :
    Function.Injective (algebraMap R S) := by
  refine (injective_iff_map_eq_zero _).mpr fun r hr ↦ by_contra fun hr0 ↦ ?_
  let f : R →ₗ[R] R := LinearMap.mul R R r
  have hfS : Function.Injective (f.lTensor S) :=
    Module.Flat.lTensor_preserves_injective_linearMap f fun _ _ h ↦ mul_left_cancel₀ hr0 h
  have h01 : (f.lTensor S) (1 ⊗ₜ[R] 1) = (f.lTensor S) (1 ⊗ₜ[R] 0) := by
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_zero, TensorProduct.tmul_zero]
    have htm : (1 : S) ⊗ₜ[R] (f 1) = (r • (1 : S)) ⊗ₜ[R] 1 := TensorProduct.tmul_smul r (1 : S) (1 : R)
    rw [htm, Algebra.smul_def, hr, zero_mul, TensorProduct.zero_tmul]
  have h10 := congrArg (TensorProduct.rid R S) (hfS h01)
  simp only [TensorProduct.rid_tmul, one_smul, zero_smul] at h10
  exact one_ne_zero h10

private lemma yOneFivePoly_ne_zero (R : Type) [CommRing R] [Nontrivial R] :
    yOneFivePoly R ≠ 0 := fun h0 ↦ by
  have hd := congrArg Polynomial.natDegree h0
  have hdeg7 : (yOneFivePoly R).natDegree = 7 := by rw [yOneFivePoly]; compute_degree!
  rw [hdeg7, Polynomial.natDegree_zero] at hd; omega

private lemma powers_yOneFivePoly_le_nzd (R : Type) [CommRing R] [IsDomain R] :
    Submonoid.powers (yOneFivePoly R) ≤ nonZeroDivisors (Polynomial R) :=
  le_nonZeroDivisors_of_noZeroDivisors fun ⟨k, hk⟩ ↦ pow_ne_zero k (yOneFivePoly_ne_zero R) hk

section ModelDefs

lemma h5_unit (O : Type) [CommRing O] {M' : ℕ} (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsUnit (5 : O) := by
  obtain ⟨k, hk⟩ := h5M
  have h : ((5 * k : ℕ) : O) = (M' : O) := congrArg Nat.cast hk.symm
  rw [Nat.cast_mul] at h
  exact isUnit_of_mul_isUnit_left (h ▸ hM')

/-- Global sections of `Y₁(M')_O`. -/
abbrev yOneBaseRing (O : Type) [CommRing O] (M' : ℕ) [NeZero M'] : Type :=
  Γ((EllObj.yOne (Spec (.of O)) M').base, ⊤)

lemma isDomain_yOneBaseRing (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsDomain (yOneBaseRing O M') := by
  have : AlgebraicGeometry.IsIntegral (EllObj.yOne (Spec (.of O)) M').base :=
    isIntegral_yOne_domain_charZero O (by have := Nat.le_of_dvd (NeZero.pos M') h5M; omega) hM'
  exact AlgebraicGeometry.IsIntegral.component_integral ⊤

instance isDomain_yOneFiveRing (O : Type) [CommRing O] [IsDomain O] :
    IsDomain (yOneFiveRing O) :=
  @IsLocalization.isDomain_of_le_nonZeroDivisors (Polynomial O) _ (Submonoid.powers (yOneFivePoly O))
    (yOneFiveRing O) _ _ _ _ (powers_yOneFivePoly_le_nzd O)

/-- Function field `K(Y₁(M')_O)`. -/
abbrev xOneField (O : Type) [CommRing O] (M' : ℕ) [NeZero M'] : Type :=
  FractionRing (yOneBaseRing O M')

/-- Base ring homomorphism `O →+* yOneBaseRing O M'`. -/
def baseToYOneRingHom (O : Type) [CommRing O] (M' : ℕ) [NeZero M'] : O →+* yOneBaseRing O M' :=
  ((Scheme.ΓSpecIso (.of O)).inv ≫ (EllObj.yOne (Spec (.of O)) M').structureMap.appTop).hom

/-- Base ring homomorphism `yOneFiveRing O →+* yOneBaseRing O M'`. -/
def yOneFiveToYOneRingHom (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    yOneFiveRing O →+* yOneBaseRing O M' :=
  let f : (EllObj.yOne (Spec (.of O)) M').base ⟶ Spec (.of (yOneFiveRing O)) :=
    yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom
  ((Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv ≫ f.appTop).hom

lemma yOneFiveToYOneRingHom_comp_algebraMap (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) (r : O) :
    yOneFiveToYOneRingHom O h5M hM' (algebraMap O (yOneFiveRing O) r) =
      baseToYOneRingHom O M' r := by
  have hstr : (yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap O (yOneFiveRing O))) =
        (EllObj.yOne (Spec (.of O)) M').structureMap := by
    rw [Category.assoc]
    change _ ≫ (yOneFiveIso O _).hom ≫ (yOneFiveEllObj O).structureMap = _
    rw [yOneFiveIso_hom_comp_structureMap]
    exact (yOneForgetFiveObj (Spec (.of O)) h5M).base_structureMap
  have h2 : (Scheme.ΓSpecIso (.of O)).inv ≫ (EllObj.yOne (Spec (.of O)) M').structureMap.appTop =
      CommRingCat.ofHom (algebraMap O (yOneFiveRing O)) ≫
        (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv ≫
        (yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom).appTop := by
    rw [← hstr, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  have hr := congrArg (fun φ ↦ φ.hom r) h2
  exact hr.symm

private lemma yOneForgetFive_isFinite_etale (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsFinite (yOneForgetFive (Spec (.of O)) h5M) ∧ Etale (yOneForgetFive (Spec (.of O)) h5M) :=
  isFinite_and_etale_yOneForgetFive (Spec (.of O)) h5M (spec_residueField_ne_zero_of_isUnit hM')

lemma yOneFiveToYOneRingHom_finite (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    letI := (yOneFiveToYOneRingHom O h5M hM').toAlgebra
    Module.Finite (yOneFiveRing O) (yOneBaseRing O M') := by
  have hfin := (yOneForgetFive_isFinite_etale O h5M hM').1
  let f : (EllObj.yOne (Spec (.of O)) M').base ⟶ Spec (.of (yOneFiveRing O)) :=
    yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom
  have : IsFinite f := inferInstance
  have hmod : (f.app ⊤).hom.Finite := f.finite_app ⊤ (isAffineOpen_top _)
  have hinv : (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv.hom.Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  exact hmod.comp hinv

lemma yOneFiveToYOneRingHom_injective (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (yOneFiveToYOneRingHom O h5M hM') := by
  have := EllObj.isAffine_yOne_base (Spec (.of O)) M' (spec_residueField_ne_zero_of_isUnit hM')
  have := isDomain_yOneBaseRing O h5M hM'
  have het := (yOneForgetFive_isFinite_etale O h5M hM').2
  let e := (EllObj.yOne (Spec (.of O)) M').base.isoSpec
  let f : (EllObj.yOne (Spec (.of O)) M').base ⟶ Spec (.of (yOneFiveRing O)) :=
    yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.inv ≫ f)
  have hflat : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  let _ := φ.hom.toAlgebra
  have hfl : Module.Flat (yOneFiveRing O) Γ((EllObj.yOne (Spec (.of O)) M').base, ⊤) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp hflat
  have hinjφ : Function.Injective φ.hom := injective_of_moduleFlat_of_isDomain
  have hrel : φ = ((Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv ≫ f.appTop) ≫
      (e.inv.appTop ≫ (Scheme.ΓSpecIso _).hom) := by
    have ha := congrArg Scheme.Hom.appTop hφ
    rw [Scheme.Hom.comp_appTop] at ha
    rw [Category.assoc, ← Category.assoc f.appTop, ← ha, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcomp : Function.Injective (((e.inv.appTop ≫ (Scheme.ΓSpecIso _).hom).hom).comp
      ((Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv ≫ f.appTop).hom) := by
    rw [← CommRingCat.hom_comp, ← hrel]; exact hinjφ
  rw [RingHom.coe_comp] at hcomp
  exact Function.Injective.of_comp hcomp

lemma injective_baseToYOneRingHom (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (baseToYOneRingHom O M') := by
  have := isDomain_yOneBaseRing O h5M hM'
  have hinj1 : Function.Injective (algebraMap O (yOneFiveRing O)) :=
    (IsLocalization.injective (yOneFiveRing O) (powers_yOneFivePoly_le_nzd O)).comp
      Polynomial.C_injective
  have hcomp : baseToYOneRingHom O M' =
      (yOneFiveToYOneRingHom O h5M hM').comp (algebraMap O (yOneFiveRing O)) :=
    RingHom.ext fun r ↦ (yOneFiveToYOneRingHom_comp_algebraMap O h5M hM' r).symm
  rw [hcomp]
  exact (yOneFiveToYOneRingHom_injective O h5M hM').comp hinj1

section Curve

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]

instance instYOneBaseAlgO : Algebra O (yOneBaseRing O M') :=
  (baseToYOneRingHom O M').toAlgebra
/-- Unit coordinate `u ∈ K(Y₁(M')_O)ˣ` coming from `t = yOneFiveParam O` on `Y₁(5)_O`. -/
def xOneCoord (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) : (xOneField O M')ˣ :=
  Units.map (algebraMap (yOneBaseRing O M') (xOneField O M')).toMonoidHom <|
    Units.map (yOneFiveToYOneRingHom O h5M hM').toMonoidHom (isUnit_yOneFiveParam O).unit
omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma xOneCoord_val (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    ((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M') =
      algebraMap (yOneBaseRing O M') (xOneField O M')
        (yOneFiveToYOneRingHom O h5M hM' (yOneFiveParam O)) := rfl

/-- Injective `O`-algebra map `O[X] →ₐ[O] K(Y₁(M')_O)` sending `X ↦ u`. -/
def polyToXOneField (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Polynomial O →ₐ[O] xOneField O M' :=
  Polynomial.aeval ((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M')

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma polyToXOneField_eq (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) (p : Polynomial O) :
    polyToXOneField O h5M hM' p =
      algebraMap (yOneBaseRing O M') (xOneField O M')
        (yOneFiveToYOneRingHom O h5M hM' (algebraMap (Polynomial O) (yOneFiveRing O) p)) := by
  let ψ : Polynomial O →ₐ[O] xOneField O M' :=
    { toRingHom := (algebraMap (yOneBaseRing O M') (xOneField O M')).comp
        ((yOneFiveToYOneRingHom O h5M hM').comp (algebraMap (Polynomial O) (yOneFiveRing O)))
      commutes' := fun r ↦ by
        change algebraMap (yOneBaseRing O M') (xOneField O M')
            (yOneFiveToYOneRingHom O h5M hM'
              (algebraMap (Polynomial O) (yOneFiveRing O) (algebraMap O (Polynomial O) r))) =
          algebraMap O (xOneField O M') r
        rw [(IsScalarTower.algebraMap_apply O (Polynomial O) (yOneFiveRing O) r).symm,
          yOneFiveToYOneRingHom_comp_algebraMap]; rfl }
  change polyToXOneField O h5M hM' p = ψ p
  congr 1; apply Polynomial.algHom_ext
  simp [polyToXOneField, ψ, xOneCoord_val, yOneFiveParam]

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma polyToXOneField_injective (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (polyToXOneField O h5M hM') := by
  have hinj1 := IsLocalization.injective (yOneFiveRing O) (powers_yOneFivePoly_le_nzd O)
  exact fun p q h ↦ hinj1 (yOneFiveToYOneRingHom_injective O h5M hM'
    (IsFractionRing.injective _ _ (by simpa only [polyToXOneField_eq] using h)))

/-- Injective `O`-algebra map `O[X] →ₐ[O] K(Y₁(M')_O)` sending `X ↦ u⁻¹`. -/
def polyInvToXOneField (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Polynomial O →ₐ[O] xOneField O M' :=
  Polynomial.aeval (((xOneCoord O h5M hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M')

omit [IsDiscreteValuationRing O] in
lemma polyInvToXOneField_injective (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (polyInvToXOneField O h5M hM') := by
  intro p q hpq
  suffices h0 : ∀ r : Polynomial O, polyInvToXOneField O h5M hM' r = 0 → r = 0 from
    sub_eq_zero.mp (h0 (p - q) (by rw [map_sub, hpq, sub_self]))
  intro r hr; by_contra hr0
  let u := (xOneCoord O h5M hM' : xOneField O M')
  have hu0 : u ≠ 0 := (xOneCoord O h5M hM').ne_zero
  have hrev := congrArg (· * u ^ r.natDegree) hr
  rw [zero_mul, polyInvToXOneField, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_mul] at hrev
  have hsum : (∑ i ∈ Finset.range (r.natDegree + 1),
      (algebraMap O (xOneField O M') (r.coeff i) *
        (((xOneCoord O h5M hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M') ^ i) * u ^ r.natDegree) =
      polyToXOneField O h5M hM' r.reverse := by
    have hterm : ∀ i ∈ Finset.range (r.natDegree + 1),
        (algebraMap O (xOneField O M') (r.coeff i) *
          (((xOneCoord O h5M hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M') ^ i) * u ^ r.natDegree =
          algebraMap O (xOneField O M') (r.coeff i) * u ^ (r.natDegree - i) := fun i hi ↦ by
      rw [mul_assoc]; congr 1
      rw [Units.val_inv_eq_inv_val, inv_pow, mul_comm, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hu0),
        ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect (fun j ↦ algebraMap O _ (r.coeff j) * u ^ (r.natDegree - j)) (r.natDegree + 1)]
    have hrevAt (m : ℕ) : Polynomial.revAt r.natDegree m = if m ≤ r.natDegree then r.natDegree - m else m := rfl
    have hcoeff : ∀ j ∈ Finset.range (r.natDegree + 1),
        algebraMap O (xOneField O M') (r.coeff (r.natDegree + 1 - 1 - j)) * u ^ (r.natDegree - (r.natDegree + 1 - 1 - j)) =
        algebraMap O (xOneField O M') (r.reverse.coeff j) * u ^ j := fun j hj ↦ by
      have hjle : j ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, Polynomial.coeff_reverse, hrevAt]; simp only [hjle, ↓reduceIte, Nat.sub_sub_self hjle]
    rw [Finset.sum_congr rfl hcoeff, polyToXOneField, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hrev_deg : r.reverse.natDegree ≤ r.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [Polynomial.coeff_reverse, hrevAt]; simp only [not_le_of_gt hk, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrev_deg)) fun k hk hkn ↦ ?_).symm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.le_of_not_lt fun hlt ↦ hkn (Finset.mem_range.mpr hlt)), map_zero, zero_mul]
  rw [hsum] at hrev
  exact hr0 (Polynomial.reverse_eq_zero.mp (polyToXOneField_injective O h5M hM' (hrev.trans (map_zero _).symm)))
/-- `O[u] ≃ₐ[O] Polynomial O`. -/
def adjoinCoordEquivPoly (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Algebra.adjoin O {((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M')} ≃ₐ[O] Polynomial O :=
  (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval O _)).trans
    (AlgEquiv.ofInjective (polyToXOneField O h5M hM') (polyToXOneField_injective O h5M hM')).symm
/-- `O[u⁻¹] ≃ₐ[O] Polynomial O`. -/
def adjoinCoordInvEquivPoly (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Algebra.adjoin O {(((xOneCoord O h5M hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M')} ≃ₐ[O] Polynomial O :=
  (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval O _)).trans
    (AlgEquiv.ofInjective (polyInvToXOneField O h5M hM') (polyInvToXOneField_injective O h5M hM')).symm

private lemma finite_and_frac_integralClosure_of_adjoin (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))
    (A : Subalgebra O (xOneField O M')) (e : A ≃ₐ[O] Polynomial O)
    (huA : ((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M') ∈ A ∨
      (((xOneCoord O h5M hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M') ∈ A) :
    Module.Finite A (integralClosure A (xOneField O M')) ∧
      IsIntegrallyClosed (integralClosure A (xOneField O M')) ∧
      IsFractionRing (integralClosure A (xOneField O M')) (xOneField O M') := by
  let K := FractionRing A; let L := xOneField O M'
  let hg : Function.Injective (algebraMap A L) := fun _ _ h ↦ Subtype.ext h
  let fK : K →+* L := IsFractionRing.lift hg; let _ : Algebra K L := fK.toAlgebra
  have hsc : IsScalarTower A K L := .of_algebraMap_eq fun a ↦ (IsFractionRing.lift_algebraMap hg a).symm
  have huK : ((xOneCoord O h5M hM' : Lˣ) : L) ∈ (algebraMap K L).range := by
    rcases huA with h | h
    · exact ⟨algebraMap A K ⟨_, h⟩, IsFractionRing.lift_algebraMap hg _⟩
    · refine ⟨(algebraMap A K ⟨_, h⟩)⁻¹, ?_⟩
      rw [map_inv₀, (IsScalarTower.algebraMap_apply A K L _).symm]
      change ((((xOneCoord O h5M hM')⁻¹ : Lˣ) : L))⁻¹ = _; rw [Units.val_inv_eq_inv_val, inv_inv]
  obtain ⟨uK, huK_eq⟩ := huK
  let φpoly : Polynomial O →+* K := Polynomial.eval₂RingHom ((algebraMap A K).comp (algebraMap O A)) uK
  have hφpoly_L (p : Polynomial O) : algebraMap K L (φpoly p) = polyToXOneField O h5M hM' p := by
    change fK (Polynomial.eval₂ ((algebraMap A K).comp (algebraMap O A)) uK p) = _
    rw [Polynomial.hom_eval₂, polyToXOneField, Polynomial.aeval_def]; congr 1
    ext r; rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap hg]; rfl
  have hpoly_unit : IsUnit (φpoly (yOneFivePoly O)) := IsUnit.mk0 _ fun h0 ↦
    yOneFivePoly_ne_zero O (polyToXOneField_injective O h5M hM' (by rw [← hφpoly_L, h0, map_zero, map_zero]))
  let φ5 : yOneFiveRing O →+* K := IsLocalization.Away.lift (yOneFivePoly O) hpoly_unit
  have hφ5_L (y : yOneFiveRing O) :
      algebraMap K L (φ5 y) = algebraMap (yOneBaseRing O M') L (yOneFiveToYOneRingHom O h5M hM' y) := by
    let ψ₁ : yOneFiveRing O →+* L := fK.comp φ5
    let ψ₂ : yOneFiveRing O →+* L := (algebraMap (yOneBaseRing O M') L).comp (yOneFiveToYOneRingHom O h5M hM')
    refine congrFun (congrArg DFunLike.coe (IsLocalization.ringHom_ext (Submonoid.powers (yOneFivePoly O))
      (j := ψ₁) (k := ψ₂) (RingHom.ext fun p ↦ ?_))) y
    change fK (φ5 (algebraMap (Polynomial O) (yOneFiveRing O) p)) =
      algebraMap (yOneBaseRing O M') L (yOneFiveToYOneRingHom O h5M hM' (algebraMap _ (yOneFiveRing O) p))
    rw [IsLocalization.Away.lift_eq, ← polyToXOneField_eq]; exact hφpoly_L p
  have := yOneFiveToYOneRingHom_finite O h5M hM'
  let _ := (yOneFiveToYOneRingHom O h5M hM').toAlgebra
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := yOneFiveRing O) (M := yOneBaseRing O M')
  let V : Submodule K L := Submodule.span K (Set.range fun i ↦ algebraMap (yOneBaseRing O M') L (s i))
  have hbase_mem (b : yOneBaseRing O M') : algebraMap (yOneBaseRing O M') L b ∈ V := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (yOneFiveRing O)).mp
      (hs ▸ Submodule.mem_top : b ∈ Submodule.span (yOneFiveRing O) (Set.range s))
    rw [← hc, map_sum]; refine sum_mem fun i _ ↦ ?_
    change algebraMap (yOneBaseRing O M') L (yOneFiveToYOneRingHom O h5M hM' (c i) * s i) ∈ V
    rw [map_mul, ← hφ5_L, ← Algebra.smul_def]
    exact V.smul_mem (φ5 (c i)) (Submodule.subset_span ⟨i, rfl⟩)
  let E : Subalgebra K L :=
    { carrier := V, one_mem' := map_one (algebraMap (yOneBaseRing O M') L) ▸ hbase_mem 1
      zero_mem' := V.zero_mem, add_mem' := fun ha hb ↦ V.add_mem ha hb
      mul_mem' := fun {x y} hx hy ↦ by
        refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ V) (mem := fun z hz ↦ ?_)
          (zero := by rw [zero_mul]; exact V.zero_mem)
          (add := fun a b _ _ ha hb ↦ by rw [add_mul]; exact V.add_mem ha hb)
          (smul := fun r a _ ha ↦ by rw [Algebra.smul_mul_assoc]; exact V.smul_mem r ha) hx
        obtain ⟨i, rfl⟩ := hz
        refine Submodule.span_induction (p := fun b _ ↦ _ * b ∈ V) (mem := fun w hw ↦ ?_)
          (zero := by rw [mul_zero]; exact V.zero_mem)
          (add := fun a b _ _ ha hb ↦ by rw [mul_add]; exact V.add_mem ha hb)
          (smul := fun r a _ ha ↦ by rw [Algebra.mul_smul_comm]; exact V.smul_mem r ha) hy
        obtain ⟨j, rfl⟩ := hw; rw [← map_mul]; exact hbase_mem (s i * s j)
      algebraMap_mem' := fun k ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem k (map_one (algebraMap (yOneBaseRing O M') L) ▸ hbase_mem 1) }
  let gE : (Fin n → K) →ₗ[K] E :=
    { toFun := fun c ↦ ⟨∑ i, c i • algebraMap (yOneBaseRing O M') L (s i),
        sum_mem fun i _ ↦ V.smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul] }
  have : FiniteDimensional K E := Module.Finite.of_surjective gE fun ⟨x, hx⟩ ↦
    let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hx : x ∈ V); ⟨c, Subtype.ext hc⟩
  have hEinv (x : E) (hx : x ≠ 0) : ∃ y : E, x * y = 1 :=
    (LinearMap.injective_iff_surjective.mp (show Function.Injective (LinearMap.mulLeft K x)
      from fun _ _ h ↦ mul_left_cancel₀ hx h)) 1
  have hE_top : E = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := yOneBaseRing O M') z
    have hbE : algebraMap (yOneBaseRing O M') L b ≠ 0 := by
      simpa using (IsFractionRing.injective (yOneBaseRing O M') L).ne (mem_nonZeroDivisors_iff_ne_zero.mp hb0)
    obtain ⟨w, hw⟩ := hEinv ⟨algebraMap (yOneBaseRing O M') L b, hbase_mem b⟩ (Subtype.coe_ne_coe.mp hbE)
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right (congrArg Subtype.val hw)]; exact E.mul_mem (hbase_mem a) w.property
  have hfinKL : FiniteDimensional K L := Module.Finite.equiv (LinearEquiv.ofBijective E.val.toLinearMap
    ⟨Subtype.coe_injective, fun z ↦ ⟨⟨z, hE_top.ge trivial⟩, rfl⟩⟩)
  have := isNoetherianRing_of_ringEquiv (Polynomial O) e.symm.toRingEquiv
  have := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have hinjOL : Function.Injective (algebraMap O L) :=
    (IsFractionRing.injective (yOneBaseRing O M') L).comp (injective_baseToYOneRingHom O h5M hM')
  have : CharZero A := ⟨fun a b h ↦ Nat.cast_injective (hinjOL (by simpa using congrArg A.val h))⟩
  have : CharZero K := IsFractionRing.charZero A
  have : Algebra.IsSeparable K L := inferInstance
  have hfrac : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  have hcl : IsIntegralClosure (integralClosure A L) A L := integralClosure.isIntegralClosure A L
  have hnorm : IsIntegrallyClosed (integralClosure A L) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := ↥(integralClosure A L)) L).mpr
      (@IsIntegrallyClosedIn.of_isIntegralClosure A (integralClosure A L) _ _ _ L _ _ _ _ hcl)
  exact ⟨IsIntegralClosure.finite A K L (integralClosure A L), hnorm, hfrac⟩
/-- The normal projective integral modular curve `X₁(M')_O` (`projectiveLineNormalization O u`). -/
abbrev xOne (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) : Scheme.{0} := projectiveLineNormalization O (xOneCoord O h5M hM')
lemma finite_xOneFiniteChart (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Module.Finite (Algebra.adjoin O {((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M')})
      (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) :=
  (finite_and_frac_integralClosure_of_adjoin O h5M hM' _ (adjoinCoordEquivPoly O h5M hM') (Or.inl (Algebra.subset_adjoin rfl))).1
lemma isIntegrallyClosed_xOneFiniteChart (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsIntegrallyClosed (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) :=
  (finite_and_frac_integralClosure_of_adjoin O h5M hM' _ (adjoinCoordEquivPoly O h5M hM') (Or.inl (Algebra.subset_adjoin rfl))).2.1
lemma isFractionRing_xOneFiniteChart (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsFractionRing (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) (xOneField O M') :=
  (finite_and_frac_integralClosure_of_adjoin O h5M hM' _ (adjoinCoordEquivPoly O h5M hM') (Or.inl (Algebra.subset_adjoin rfl))).2.2
lemma finite_xOneInfinityChart (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Module.Finite (Algebra.adjoin O {(((xOneCoord O h5M hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M')})
      (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')) :=
  (finite_and_frac_integralClosure_of_adjoin O h5M hM' _ (adjoinCoordInvEquivPoly O h5M hM') (Or.inr (Algebra.subset_adjoin rfl))).1
lemma isIntegrallyClosed_xOneInfinityChart (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsIntegrallyClosed (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')) :=
  (finite_and_frac_integralClosure_of_adjoin O h5M hM' _ (adjoinCoordInvEquivPoly O h5M hM') (Or.inr (Algebra.subset_adjoin rfl))).2.1
lemma isFractionRing_xOneInfinityChart (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsFractionRing (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')) (xOneField O M') :=
  (finite_and_frac_integralClosure_of_adjoin O h5M hM' _ (adjoinCoordInvEquivPoly O h5M hM') (Or.inr (Algebra.subset_adjoin rfl))).2.2

end Curve
end ModelDefs
end Lib.HilbertModularForms.Geometry.Classical.X1
