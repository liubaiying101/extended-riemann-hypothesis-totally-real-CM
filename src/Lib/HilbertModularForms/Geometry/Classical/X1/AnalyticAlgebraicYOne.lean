module

public import Lib.HilbertModularForms.Geometry.Classical.X1.AffineComplexBase
public import Lib.HilbertModularForms.Geometry.Classical.X1.FunctionFieldX1
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneBaseIso
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Analytic ↔ Algebraic Isomorphism for `Y₁(N)_ℂ`

Proves for `N ≥ 4`:
- `evY1ComplexIso`: `Γ(yOneComplexProd N, ⊤) ≃ₐ[ℂ] holoY1Subalgebra N`
- `isIntegral_ellObj_yOneComplex` and `geometricallyIntegral_ellObj_yOneComplex`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Limits
  TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
  UpperHalfPlane WeierstrassCurve
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

variable (N : ℕ) [NeZero N]

lemma complex_residueField_ne_zero (b : Spec (.of ℂ)) : (N : (Spec (.of ℂ)).residueField b) ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let φ : ℂ →+* (Spec (.of ℂ)).residueField b :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec (.of ℂ)).Γevaluation b).hom
  simpa [map_natCast] using (hN0.isUnit.map φ).ne_zero

/-- The product model `Spec ℂ × UniversalTate.yOne N` for `Y₁(N)_ℂ`. -/
abbrev yOneComplexProd : Scheme.{0} := Spec (.of ℂ) ⨯ UniversalTate.yOne.{0} N

lemma isAffine_yOneComplexProd (hN : 4 ≤ N) : IsAffine (yOneComplexProd N) := by
  have : IsAffine (EllObj.yOne (Spec (.of ℂ)) N).base :=
    EllObj.isAffine_yOne_base _ N (complex_residueField_ne_zero N)
  exact isAffine_of_isAffineHom (yOneBaseIsoProd (Spec (.of ℂ)) hN).hom

lemma smooth_yOneComplexProd (hN : 4 ≤ N) :
    Smooth (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)) := by
  have : Smooth (EllObj.yOne (Spec (.of ℂ)) N).structureMap :=
    EllObj.smooth_yOne_structureMap _ N (complex_residueField_ne_zero N) hN
  have hfac : (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)) =
      (yOneBaseIsoProd (Spec (.of ℂ)) hN).hom ≫ (EllObj.yOne (Spec (.of ℂ)) N).structureMap :=
    ((yOneObjIsoProd (Spec (.of ℂ)) hN).hom.base_structureMap).symm
  rw [hfac]; infer_instance

def tateULiftIso : Spec (.of (ULift.{0} UniversalTate.Ring)) ≅ Spec (.of TateRing) :=
  Scheme.Spec.mapIso tateRingEquivULift.symm.toCommRingCatIso.op

def yOneToTateComplex : yOneComplexProd N ⟶ Spec (.of (ℂ ⊗[ℤ] TateRing)) :=
  Limits.prod.map (𝟙 (Spec (.of ℂ))) (UniversalTate.yOneι.{0} N ≫ tateULiftIso.hom) ≫
    (prodSpecIso ℂ TateRing).hom

/-- Surjective `ℂ`-algebra homomorphism `ℂ ⊗[ℤ] TateRing →ₐ[ℂ] Γ(yOneComplexProd N, ⊤)`. -/
def tateToY1ComplexAlgHom :
    letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
    ℂ ⊗[ℤ] TateRing →ₐ[ℂ] Γ(yOneComplexProd N, ⊤) :=
  letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  { toRingHom := ((Scheme.ΓSpecIso (.of (ℂ ⊗[ℤ] TateRing))).inv ≫
      (yOneToTateComplex N).appTop).hom
    commutes' := fun c ↦ by
      have hstr : Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
          (prodSpecIso ℂ TateRing).inv ≫ Limits.prod.fst :=
        (prodSpecIso_inv_fst ℂ TateRing).symm
      have hcomm : (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)) =
          yOneToTateComplex N ≫
            Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
        dsimp only [yOneToTateComplex]
        rw [hstr, Category.assoc, Iso.hom_inv_id_assoc, Limits.prod.map_fst, Category.comp_id]
      have h1 : (Scheme.ΓSpecIso (.of ℂ)).inv ≫
            (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)).appTop =
          CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℤ] TateRing)) ≫
            (Scheme.ΓSpecIso _).inv ≫ (yOneToTateComplex N).appTop := by
        rw [hcomm, Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality_assoc]
        rfl
      exact (congrArg (fun (m : CommRingCat.of ℂ ⟶ Γ(yOneComplexProd N, ⊤)) ↦ m.hom c) h1).symm }

lemma tateToY1ComplexAlgHom_surjective (hN : 4 ≤ N) :
    Function.Surjective (tateToY1ComplexAlgHom N) := by
  have : IsAffine (yOneComplexProd N) := isAffine_yOneComplexProd N hN
  have h1 : IsClosedImmersion (Limits.prod.map (𝟙 (Spec (.of ℂ))) (UniversalTate.yOneι.{0} N)) :=
    isClosedImmersion_prod_map_yOneι (Spec (.of ℂ)) hN (complex_residueField_ne_zero N)
  have hfac : yOneToTateComplex N =
      Limits.prod.map (𝟙 (Spec (.of ℂ))) (UniversalTate.yOneι.{0} N) ≫
        Limits.prod.map (𝟙 (Spec (.of ℂ))) tateULiftIso.hom ≫
          (prodSpecIso ℂ TateRing).hom := by
    dsimp only [yOneToTateComplex]
    conv_rhs => rw [← Category.assoc, Limits.prod.map_map, Category.comp_id]
  have : IsIso (Limits.prod.map (𝟙 (Spec (.of ℂ))) tateULiftIso.hom ≫
      (prodSpecIso ℂ TateRing).hom) := inferInstance
  have : IsClosedImmersion (yOneToTateComplex N) := by
    rw [hfac]; exact IsClosedImmersion.comp _ _
  have hsurj := IsClosedImmersion.isAffine_surjective_of_isAffine (yOneToTateComplex N)
  change Function.Surjective ((Scheme.ΓSpecIso (.of (ℂ ⊗[ℤ] TateRing))).inv ≫
    (yOneToTateComplex N).appTop).hom
  rw [CommRingCat.hom_comp, RingHom.coe_comp]
  exact Function.Surjective.comp hsurj.2
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (ℂ ⊗[ℤ] TateRing))).inv).2

/-- `ℂ`-point of `yOneComplexProd N` attached to `z : ℍ`. -/
def y1ComplexSection (hN : 4 ≤ N) (z : ℍ) : Spec (.of ℂ) ⟶ yOneComplexProd N :=
  Limits.prod.lift (𝟙 (Spec (.of ℂ))) (gamma1QuotientEquivYOnePoints N hN ⟦z⟧)

omit [NeZero N] in
lemma y1ComplexSection_fst (hN : 4 ≤ N) (z : ℍ) :
    y1ComplexSection N hN z ≫ Limits.prod.fst = 𝟙 (Spec (.of ℂ)) :=
  Limits.prod.lift_fst _ _

/-- Evaluation of `holoY1Subalgebra N` at `z : ℍ`. -/
def holoY1Eval (z : ℍ) : holoY1Subalgebra N →ₐ[ℂ] ℂ :=
  (holoEval z).comp
    { toFun := fun f ↦ ⟨f.1.1, f.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

omit [NeZero N] in
lemma eq_of_holoY1Eval_eq {f g : holoY1Subalgebra N}
    (h : ∀ z : ℍ, holoY1Eval N z f = holoY1Eval N z g) : f = g := by
  have h' : (⟨f.1.1, f.2⟩ : holomorphicSubalgebra _) = ⟨g.1.1, g.2⟩ := eq_of_holoEval_eq h
  exact Subtype.ext (Subtype.ext (congrArg (fun x : holomorphicSubalgebra _ ↦ x.1) h'))

/-- First Tate coordinate `a` inside `holoY1Subalgebra N`. -/
def tateAH (hN : 4 ≤ N) : holoY1Subalgebra N :=
  ⟨⟨tateAMero hN, tateAMero_mem_functionFieldX1 hN⟩, tateAMero_mem_holo hN⟩

/-- Second Tate coordinate `b` inside `holoY1Subalgebra N`. -/
def tateBH (hN : 4 ≤ N) : holoY1Subalgebra N :=
  ⟨⟨tateBMero hN, tateBMero_mem_functionFieldX1 hN⟩, tateBMero_mem_holo hN⟩

/-- Inverse discriminant `Δ⁻¹` inside `holoY1Subalgebra N`. -/
def tateΔInvH (hN : 4 ≤ N) : holoY1Subalgebra N :=
  ⟨⟨tateΔInvMero hN, tateΔInvMero_mem_functionFieldX1 hN⟩, tateΔInvMero_mem_holo hN⟩

lemma isUnit_tateNormalForm_Δ_holo (hN : 4 ≤ N) :
    IsUnit (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ := by
  refine ⟨⟨(WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ, tateΔInvH N hN, ?_, ?_⟩, rfl⟩ <;>
  · apply eq_of_holoY1Eval_eq N; intro z
    have h1 : (holoY1Eval N z).toRingHom
          (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ =
        (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
          (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ := by
      rw [← WeierstrassCurve.map_Δ
        (W := WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN))
        (holoY1Eval N z).toRingHom, WeierstrassCurve.map_tateNormalForm]
      congr 2
      · exact holoEval_tateA hN z
      · exact holoEval_tateB hN z
    have h2 : (holoY1Eval N z) (tateΔInvH N hN) =
        (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
          (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ⁻¹ :=
      holoEval_tateΔInv hN z
    have hnz : (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ ≠ 0 :=
      (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
        (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)).ne_zero
    first
    | (rw [map_mul, map_one]; change (holoY1Eval N z).toRingHom _ * (holoY1Eval N z) (tateΔInvH N hN) = 1
       rw [h1, h2]; exact mul_inv_cancel₀ hnz)
    | (rw [map_mul, map_one]; change (holoY1Eval N z) (tateΔInvH N hN) * (holoY1Eval N z).toRingHom _ = 1
       rw [h1, h2]; exact inv_mul_cancel₀ hnz)

/-- Classifying `ℂ`-algebra homomorphism `ℂ ⊗[ℤ] TateRing →ₐ[ℂ] holoY1Subalgebra N`. -/
def tateToHoloAlgHom (hN : 4 ≤ N) :
    ℂ ⊗[ℤ] TateRing →ₐ[ℂ] holoY1Subalgebra N :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ (holoY1Subalgebra N))
    (((UniversalTate.lift (isUnit_tateNormalForm_Δ_holo N hN)).comp
      tateRingEquiv.symm.toRingHom).toIntAlgHom)
    (fun _ _ ↦ Commute.all _ _)

lemma algHomOfSection_y1ComplexSection_comp (hN : 4 ≤ N) (z : ℍ) :
    letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (CommRingCat.of ℂ))
    (algHomOfSection (Limits.prod.fst : yOneComplexProd N ⟶ Spec (CommRingCat.of ℂ))
        (y1ComplexSection N hN z) (y1ComplexSection_fst N hN z)).comp
      (tateToY1ComplexAlgHom N) = (holoY1Eval N z).comp (tateToHoloAlgHom N hN) := by
  let _ := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (CommRingCat.of ℂ))
  let hz_ord := tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z
  let hz_unit := PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder hz_ord
  let φz : TateRing →+* ℂ := (UniversalTate.lift hz_unit).comp tateRingEquiv.symm.toRingHom
  have hcomp_scheme :
      (y1ComplexSection N hN z ≫ yOneToTateComplex N) ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
      Spec.map (CommRingCat.ofHom φz) := by
    have hsnd : yOneToTateComplex N ≫
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
        Limits.prod.snd ≫ UniversalTate.yOneι.{0} N ≫ tateULiftIso.hom := by
      dsimp only [yOneToTateComplex]
      rw [← prodSpecIso_inv_snd, Category.assoc, Iso.hom_inv_id_assoc, Limits.prod.map_snd]
    rw [Category.assoc, hsnd, y1ComplexSection, Limits.prod.lift_snd_assoc]
    have hmk : gamma1QuotientEquivYOnePoints N hN ⟦z⟧ =
        (UniversalTate.yOnePointsEquiv ℂ N).symm
          ⟨(z.pointedWeierstrassCurve N).tateNormalFormCoeffs, hz_ord⟩ := by
      apply (UniversalTate.yOnePointsEquiv ℂ N).injective
      rw [Equiv.apply_symm_apply]
      exact yOnePointsEquiv_gamma1QuotientEquivYOnePoints_mk N hN z
    rw [hmk, reassoc_of% UniversalTate.yOnePointsEquiv_symm_comp_yOneι]
    change Spec.map (CommRingCat.ofHom (UniversalTate.liftULift.{0} hz_unit)) ≫
        Spec.map (CommRingCat.ofHom tateRingEquivULift.symm.toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    exact UniversalTate.liftULift_apply hz_unit (tateRingEquivULift.symm r)
  have htop_eq : (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫
        (Scheme.ΓSpecIso (.of (ℂ ⊗[ℤ] TateRing))).inv ≫
        (yOneToTateComplex N).appTop ≫ (y1ComplexSection N hN z).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom = φz := by
    have h1 := congrArg (fun (m : Spec (CommRingCat.of ℂ) ⟶ Spec (.of TateRing)) ↦
      (Scheme.ΓSpecIso (.of TateRing)).inv ≫ m.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) hcomp_scheme
    have hL : (Scheme.ΓSpecIso (.of TateRing)).inv ≫
        (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)).appTop =
        CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫
          (Scheme.ΓSpecIso (.of (ℂ ⊗[ℤ] TateRing))).inv := by
      simp [Scheme.ΓSpecIso_inv_naturality]
    have hR : (Scheme.ΓSpecIso (.of TateRing)).inv ≫
        (Spec.map (CommRingCat.ofHom φz)).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
        CommRingCat.ofHom φz := by
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [Scheme.Hom.comp_appTop, ← Category.assoc] at h1
    rw [hL] at h1
    simp only [Category.assoc] at h1
    rw [hR] at h1
    exact congrArg CommRingCat.Hom.hom h1
  have hRHS : (((holoY1Eval N z).comp (tateToHoloAlgHom N hN)).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom).comp tateRingEquiv.toRingHom =
      UniversalTate.lift hz_unit := by
    apply UniversalTate.Ring.ringHom_ext
    · rw [← UniversalTate.curve_a₁]
      have ha : (tateToHoloAlgHom N hN) (1 ⊗ₜ[ℤ] tateRingEquiv UniversalTate.curve.a₁) = tateAH N hN := by
        dsimp only [tateToHoloAlgHom]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change (UniversalTate.lift (isUnit_tateNormalForm_Δ_holo N hN)) UniversalTate.curve.a₁ = tateAH N hN
        have hm := congrArg WeierstrassCurve.a₁ (UniversalTate.map_lift (isUnit_tateNormalForm_Δ_holo N hN))
        simp
      change (holoY1Eval N z) ((tateToHoloAlgHom N hN) (1 ⊗ₜ[ℤ] tateRingEquiv UniversalTate.curve.a₁)) = _
      rw [ha]; change holoEval z ⟨tateAMero hN, _⟩ = _; rw [holoEval_tateA hN z]; simp
    · rw [← UniversalTate.curve_a₃]
      have hb : (tateToHoloAlgHom N hN) (1 ⊗ₜ[ℤ] tateRingEquiv UniversalTate.curve.a₃) = tateBH N hN := by
        dsimp only [tateToHoloAlgHom]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change (UniversalTate.lift (isUnit_tateNormalForm_Δ_holo N hN)) UniversalTate.curve.a₃ = tateBH N hN
        have hm := congrArg WeierstrassCurve.a₃ (UniversalTate.map_lift (isUnit_tateNormalForm_Δ_holo N hN))
        simp
      change (holoY1Eval N z) ((tateToHoloAlgHom N hN) (1 ⊗ₜ[ℤ] tateRingEquiv UniversalTate.curve.a₃)) = _
      rw [hb]; change holoEval z ⟨tateBMero hN, _⟩ = _; rw [holoEval_tateB hN z]; simp
  have hRHS' : ((holoY1Eval N z).comp (tateToHoloAlgHom N hN)).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom = φz := by
    ext r; exact congrArg (fun f ↦ f (tateRingEquiv.symm r)) hRHS
  apply AlgHom.ext; intro p
  induction p using TensorProduct.inductionOn with
  | tmul c x =>
    have hc : c ⊗ₜ[ℤ] x = algebraMap ℂ (ℂ ⊗[ℤ] TateRing) c * (1 ⊗ₜ[ℤ] x) := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [hc, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
    congr 1
    exact congrArg (fun (f : TateRing →+* ℂ) ↦ f x) (htop_eq.trans hRHS'.symm)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Well-defined `ℂ`-algebra evaluation map `Γ(yOneComplexProd N, ⊤) →ₐ[ℂ] holoY1Subalgebra N`. -/
def evY1Complex (hN : 4 ≤ N) :
    letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
    Γ(yOneComplexProd N, ⊤) →ₐ[ℂ] holoY1Subalgebra N :=
  letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  have hker : ∀ P : ℂ ⊗[ℤ] TateRing,
      tateToY1ComplexAlgHom N P = 0 → tateToHoloAlgHom N hN P = 0 := fun P hP ↦ by
    apply eq_of_holoY1Eval_eq N; intro z
    have h1 := congrArg (fun f ↦ f P) (algHomOfSection_y1ComplexSection_comp N hN z)
    dsimp at h1; rw [hP, map_zero] at h1; rw [← h1, map_zero]
  { toFun := fun x ↦ tateToHoloAlgHom N hN (tateToY1ComplexAlgHom_surjective N hN x).choose
    map_one' := by
      have h0 : tateToY1ComplexAlgHom N
          ((tateToY1ComplexAlgHom_surjective N hN 1).choose - 1) = 0 := by
        rw [map_sub, map_one, (tateToY1ComplexAlgHom_surjective N hN 1).choose_spec, sub_self]
      have h1 := hker _ h0; rw [map_sub, map_one, sub_eq_zero] at h1; exact h1
    map_mul' := fun x y ↦ by
      have h0 : tateToY1ComplexAlgHom N
          ((tateToY1ComplexAlgHom_surjective N hN (x * y)).choose -
            (tateToY1ComplexAlgHom_surjective N hN x).choose *
              (tateToY1ComplexAlgHom_surjective N hN y).choose) = 0 := by
        simp only [map_sub, map_mul, (tateToY1ComplexAlgHom_surjective N hN _).choose_spec, sub_self]
      have h1 := hker _ h0; simp only [map_sub, map_mul, sub_eq_zero] at h1; exact h1
    map_zero' := hker _ (tateToY1ComplexAlgHom_surjective N hN 0).choose_spec
    map_add' := fun x y ↦ by
      have h0 : tateToY1ComplexAlgHom N
          ((tateToY1ComplexAlgHom_surjective N hN (x + y)).choose -
            ((tateToY1ComplexAlgHom_surjective N hN x).choose +
              (tateToY1ComplexAlgHom_surjective N hN y).choose)) = 0 := by
        simp only [map_sub, map_add, (tateToY1ComplexAlgHom_surjective N hN _).choose_spec, sub_self]
      have h1 := hker _ h0; simp only [map_sub, map_add, sub_eq_zero] at h1; exact h1
    commutes' := fun c ↦ by
      have h0 : tateToY1ComplexAlgHom N
          ((tateToY1ComplexAlgHom_surjective N hN (algebraMap ℂ _ c)).choose -
            algebraMap ℂ _ c) = 0 := by
        rw [map_sub, AlgHom.commutes, (tateToY1ComplexAlgHom_surjective N hN _).choose_spec, sub_self]
      have h1 := hker _ h0; rw [map_sub, AlgHom.commutes, sub_eq_zero] at h1; exact h1 }

lemma evY1Complex_comp (hN : 4 ≤ N) (P : ℂ ⊗[ℤ] TateRing) :
    evY1Complex N hN (tateToY1ComplexAlgHom N P) = tateToHoloAlgHom N hN P := by
  have h1 := (tateToY1ComplexAlgHom_surjective N hN (tateToY1ComplexAlgHom N P)).choose_spec
  have hker : ∀ Q, tateToY1ComplexAlgHom N Q = 0 → tateToHoloAlgHom N hN Q = 0 := fun Q hQ ↦ by
    apply eq_of_holoY1Eval_eq N; intro z
    have hz := congrArg (fun f ↦ f Q) (algHomOfSection_y1ComplexSection_comp N hN z)
    dsimp at hz; rw [hQ, map_zero] at hz; rw [← hz, map_zero]
  have h0 : tateToY1ComplexAlgHom N
      ((tateToY1ComplexAlgHom_surjective N hN (tateToY1ComplexAlgHom N P)).choose - P) = 0 := by
    rw [map_sub, h1, sub_self]
  have hsub := hker _ h0
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub

lemma evY1Complex_injective (hN : 4 ≤ N) : Function.Injective (evY1Complex N hN) := by
  let _ := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  have : IsAffine (yOneComplexProd N) := isAffine_yOneComplexProd N hN
  have : Smooth (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)) := smooth_yOneComplexProd N hN
  have : IsReduced (yOneComplexProd N) :=
    AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth
      (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  have : IsReduced Γ(yOneComplexProd N, ⊤) := inferInstance
  have hft_hom : RingHom.FiniteType (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)).appTop.hom := by
    have hloc : LocallyOfFiniteType (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)) := inferInstance
    rw [locallyOfFiniteType_iff] at hloc
    have hle := hloc (isAffineOpen_top _) (isAffineOpen_top _) le_top
    convert hle; simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact (Category.comp_id _).symm
  have : Algebra.FiniteType ℂ Γ(yOneComplexProd N, ⊤) := by
    change RingHom.FiniteType ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)).appTop).hom
    exact RingHom.FiniteType.comp hft_hom (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  apply eq_of_forall_algHom_apply_eq (k := ℂ) (K := ℂ)
  intro φ
  obtain ⟨s, hs, rfl⟩ := exists_section_of_algHom (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)) φ
  obtain ⟨q, hq⟩ := (gamma1QuotientEquivYOnePoints N hN).surjective (s ≫ Limits.prod.snd)
  induction q using Quotient.inductionOn with
  | h z =>
    have hs_eq : s = y1ComplexSection N hN z := Limits.prod.hom_ext
      (by rw [hs, y1ComplexSection_fst]) (by rw [← hq, y1ComplexSection, Limits.prod.lift_snd])
    subst hs_eq
    obtain ⟨P, rfl⟩ := tateToY1ComplexAlgHom_surjective N hN x
    have h1 := congrArg (fun f ↦ f P) (algHomOfSection_y1ComplexSection_comp N hN z)
    dsimp at h1; rw [h1, ← evY1Complex_comp N hN P, hx, map_zero, map_zero]

lemma isDomain_yOneComplexProd (hN : 4 ≤ N) : IsDomain Γ(yOneComplexProd N, ⊤) :=
  (evY1Complex_injective N hN).isDomain _

theorem isIntegral_ellObj_yOneComplex (hN : 4 ≤ N) :
    IsIntegral (EllObj.yOne (Spec (.of ℂ)) N).base := by
  have : IsAffine (EllObj.yOne (Spec (.of ℂ)) N).base :=
    EllObj.isAffine_yOne_base _ N (complex_residueField_ne_zero N)
  have : IsDomain Γ(yOneComplexProd N, ⊤) := isDomain_yOneComplexProd N hN
  have : IsIso (yOneBaseIsoProd (Spec (.of ℂ)) hN).hom.appTop :=
    ⟨(yOneBaseIsoProd (Spec (.of ℂ)) hN).inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
  have : IsDomain Γ((EllObj.yOne (Spec (.of ℂ)) N).base, ⊤) :=
    ((ConcreteCategory.bijective_of_isIso
      (yOneBaseIsoProd (Spec (.of ℂ)) hN).hom.appTop).1).isDomain _
  have : Nonempty (EllObj.yOne (Spec (.of ℂ)) N).base :=
    ⟨(yOneBaseIsoProd (Spec (.of ℂ)) hN).hom ((y1ComplexSection N hN ⟨Complex.I, zero_lt_one⟩) default)⟩
  exact isIntegral_of_isAffine_of_isDomain _

theorem geometricallyIntegral_ellObj_yOneComplex (hN : 4 ≤ N) :
    GeometricallyIntegral (EllObj.yOne (Spec (.of ℂ)) N).structureMap := by
  have : IsIntegral (EllObj.yOne (Spec (.of ℂ)) N).base := isIntegral_ellObj_yOneComplex N hN
  have : Smooth (EllObj.yOne (Spec (.of ℂ)) N).structureMap :=
    EllObj.smooth_yOne_structureMap _ N (complex_residueField_ne_zero N) hN
  let sec : Spec (.of ℂ) ⟶ (EllObj.yOne (Spec (.of ℂ)) N).base :=
    y1ComplexSection N hN ⟨Complex.I, zero_lt_one⟩ ≫ (yOneBaseIsoProd (Spec (.of ℂ)) hN).hom
  have hsec : sec ≫ (EllObj.yOne (Spec (.of ℂ)) N).structureMap = 𝟙 (Spec (.of ℂ)) := by
    dsimp only [sec]
    rw [Category.assoc, show (yOneBaseIsoProd (Spec (.of ℂ)) hN).hom ≫
        (EllObj.yOne (Spec (.of ℂ)) N).structureMap = Limits.prod.fst from
      (yOneObjIsoProd (Spec (.of ℂ)) hN).hom.base_structureMap, y1ComplexSection_fst]
  exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section hsec

end Lib.HilbertModularForms.Geometry.Classical.X1
