module

public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneBaseIso
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Lib.HilbertModularForms.Geometry.Classical.X1.AnalyticAlgebraicYOne
import Mathlib.Tactic.Lemma

/-!
# Integral Modular Curves `Y₁(N)_O` over Domains of Characteristic `0`

Proves:
1. `yOne_isPullback_of_ringHom`: base change of `EllObj.yOne` along any ring homomorphism `R →+* S`.
2. `isIntegral_yOne_field_charZero` and `isIntegral_yOne_domain_charZero`: descends geometric
   integrality of `Y₁(N)_ℂ` to `IsIntegral` for `(EllObj.yOne (Spec (.of O)) N).base` over any
   domain `O` of characteristic `0` in which `N` is a unit (`4 ≤ N`).
3. `isRegular_yOne` and `isNormalScheme_yOne`: regularity and normality over regular characteristic-`0`
   domains `O` (`IsUnit (N : O)`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma spec_residueField_ne_zero_of_isUnit {R : Type} [CommRing R] {N : ℕ}
    (hu : IsUnit (N : R)) (b : Spec (.of R)) : (N : (Spec (.of R)).residueField b) ≠ 0 := by
  let φ : R →+* (Spec (.of R)).residueField b :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation b).hom
  simpa [map_natCast] using (hu.map φ).ne_zero

/-- Base-change pullback square for `(EllObj.yOne (Spec (.of R)) N).base` along `R →+* S`. -/
lemma yOne_isPullback_of_ringHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    let X_R := (EllObj.yOne (Spec (.of R)) N).base
    let X_S := (EllObj.yOne (Spec (.of S)) N).base
    let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
    let p : X_S ⟶ X_R :=
      (yOneBaseIsoProd (Spec (.of S)) hN).inv ≫
        Limits.prod.map f (𝟙 (UniversalTate.yOne.{0} N)) ≫
        (yOneBaseIsoProd (Spec (.of R)) hN).hom
    IsPullback p (EllObj.yOne (Spec (.of S)) N).structureMap
      (EllObj.yOne (Spec (.of R)) N).structureMap f := by
  intro X_R X_S f p
  have h1 : IsPullback (Limits.prod.map f (𝟙 (UniversalTate.yOne.{0} N)))
      (Limits.prod.fst : Spec (.of S) ⨯ UniversalTate.yOne.{0} N ⟶ Spec (.of S))
      (Limits.prod.fst : Spec (.of R) ⨯ UniversalTate.yOne.{0} N ⟶ Spec (.of R)) f := by
    refine IsPullback.of_isLimit' (by simp [Limits.prod.map_fst]) ?_
    refine Limits.PullbackCone.IsLimit.mk _ (fun s ↦ prod.lift s.snd (s.fst ≫ prod.snd)) ?_ ?_ ?_
    · intro s; refine prod.hom_ext ?_ ?_
      · simpa [Limits.prod.map_fst] using s.condition.symm
      · simp
    · intro s; simp
    · intro s m hm1 hm2
      refine prod.hom_ext (by simpa using hm2) ?_
      have h2 := congrArg (· ≫ prod.snd) hm1
      simpa [Category.assoc, Limits.prod.map_snd] using h2
  have hisoS : (yOneBaseIsoProd (Spec (.of S)) hN).hom ≫
      (EllObj.yOne (Spec (.of S)) N).structureMap =
      (Limits.prod.fst : Spec (.of S) ⨯ UniversalTate.yOne.{0} N ⟶ Spec (.of S)) :=
    (yOneObjIsoProd (Spec (.of S)) hN).hom.base_structureMap
  have hisoR : (yOneBaseIsoProd (Spec (.of R)) hN).hom ≫
      (EllObj.yOne (Spec (.of R)) N).structureMap =
      (Limits.prod.fst : Spec (.of R) ⨯ UniversalTate.yOne.{0} N ⟶ Spec (.of R)) :=
    (yOneObjIsoProd (Spec (.of R)) hN).hom.base_structureMap
  refine IsPullback.of_iso h1 (yOneBaseIsoProd (Spec (.of S)) hN)
    (yOneBaseIsoProd (Spec (.of R)) hN) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [p]
  · simp only [Iso.refl_hom, Category.comp_id]; exact hisoS.symm
  · simp only [Iso.refl_hom, Category.comp_id]; exact hisoR.symm
  · simp

private lemma exists_field_receiving_complex_and_field (K : Type) [Field K] [CharZero K] :
    ∃ (L : Type) (_ : Field L), Nonempty (ℂ →+* L) ∧ Nonempty (K →+* L) := by
  let T : Type := ℂ ⊗[ℚ] K
  have : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  have : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  have hT : Nontrivial T := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let L : Type := T ⧸ m
  refine ⟨L, @Ideal.Quotient.field T _ m hm,
    ⟨(Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom⟩,
    ⟨(Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom⟩⟩

private lemma injective_appTop_of_isPullback_spec {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) {X Y : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of S)) (p : Y ⟶ X)
    [IsAffine X] [IsAffine Y] [Flat f]
    (hp : IsPullback p g f (Spec.map (CommRingCat.ofHom φ))) :
    Function.Injective p.appTop := by
  let R₀ : Type := Γ(Spec (.of R), ⊤)
  let T : Type := Γ(X, ⊤)
  let _ : Algebra R₀ T := f.appTop.hom.toAlgebra
  let _ : Algebra R₀ S := (φ.comp (Scheme.ΓSpecIso (.of R)).hom.hom).toAlgebra
  have hflat : Module.Flat R₀ T := by
    have hf : RingHom.Flat f.appTop.hom :=
      (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp inferInstance
    rw [RingHom.Flat] at hf
    exact hf
  have hinj : Function.Injective (algebraMap R₀ S) :=
    hφ.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1
  have hinc : Function.Injective
      (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[R₀] S) :=
    Algebra.TensorProduct.includeLeft_injective (R := R₀) (S := R₀) (A := T) (B := S) hinj
  have hf_eq : f ≫ (Spec (.of R)).isoSpec.hom =
      X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ T)) := by
    rw [← Scheme.isoSpec_hom_naturality f]; rfl
  have hg_eq : Spec.map (CommRingCat.ofHom φ) ≫ (Spec (.of R)).isoSpec.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R₀ S)) := by
    rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp]; congr 1
  let hp' : IsPullback (p ≫ X.isoSpec.hom) g
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ S))) := by
    refine IsPullback.of_iso hp (Iso.refl Y) X.isoSpec (Iso.refl (Spec (.of S)))
      (Spec (.of R)).isoSpec ?_ ?_ ?_ ?_
    · simp
    · simp
    · exact hf_eq
    · exact hg_eq
  let e : Y ≅ Spec (.of (T ⊗[R₀] S)) :=
    hp'.isoPullback ≪≫ pullbackSpecIso R₀ T S
  have he_fst : e.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      p ≫ X.isoSpec.hom := by
    simp only [e, Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst,
      IsPullback.isoPullback_hom_fst]
  have hinj_spec : Function.Injective
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[R₀] S))).appTop := by
    have hnat := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[R₀] S))
    have hbij1 := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of T)).hom
    have hcomp_inj : Function.Injective ((Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[R₀] S))).appTop ≫
        (Scheme.ΓSpecIso (.of (T ⊗[R₀] S))).hom) := by
      rw [hnat, ConcreteCategory.coe_comp]
      exact hinc.comp hbij1.1
    exact Function.Injective.of_comp (f := (Scheme.ΓSpecIso (.of (T ⊗[R₀] S))).hom) hcomp_inj
  have he_appTop_iso : IsIso e.hom.appTop :=
    ⟨e.inv.appTop, by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
  have hinj_right : Function.Injective (p ≫ X.isoSpec.hom).appTop := by
    rw [← he_fst, Scheme.Hom.comp_appTop, ConcreteCategory.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso e.hom.appTop).1.comp hinj_spec
  have hX_appTop_iso : IsIso X.isoSpec.hom.appTop :=
    ⟨X.isoSpec.inv.appTop, by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.coe_comp] at hinj_right
  exact (Function.Injective.of_comp_iff' _
    (ConcreteCategory.bijective_of_isIso X.isoSpec.hom.appTop)).mp hinj_right

private lemma isIntegral_of_isAffine_of_injective_domain {X Y : Scheme.{0}}
    [IsAffine X] [IsIntegral Y] [Nonempty Y] (p : Y ⟶ X) (hp : Function.Injective p.appTop) :
    IsIntegral X := by
  have : IsDomain Γ(Y, ⊤) := inferInstance
  have : IsDomain Γ(X, ⊤) := hp.isDomain _
  have : Nonempty (Spec (.of Γ(X, ⊤))) := inferInstance
  have : Nonempty X := ⟨X.isoSpec.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isAffine_of_isDomain X

/-- Over any field `K` of characteristic `0`, `(EllObj.yOne (Spec (.of K)) N).base` is integral. -/
theorem isIntegral_yOne_field_charZero (K : Type) [Field K] [CharZero K]
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    IsIntegral (EllObj.yOne (Spec (.of K)) N).base := by
  obtain ⟨L, _, ⟨iℂ⟩, ⟨iK⟩⟩ := exists_field_receiving_complex_and_field K
  have hℂ : GeometricallyIntegral (EllObj.yOne (Spec (.of ℂ)) N).structureMap :=
    geometricallyIntegral_ellObj_yOneComplex N hN
  have hpℂ := yOne_isPullback_of_ringHom iℂ hN
  have hIntL : IsIntegral (EllObj.yOne (Spec (.of L)) N).base :=
    hℂ.geometrically_isIntegral _ _ _ hpℂ
  have hresK : ∀ b : Spec (.of K), (N : (Spec (.of K)).residueField b) ≠ 0 :=
    spec_residueField_ne_zero_of_isUnit (Nat.cast_ne_zero.mpr (NeZero.ne N)).isUnit
  have hresL : ∀ b : Spec (.of L), (N : (Spec (.of L)).residueField b) ≠ 0 :=
    spec_residueField_ne_zero_of_isUnit (by
      have : CharZero L := ⟨fun m n h ↦ Nat.cast_injective (R := ℂ) (iℂ.injective (by simpa using h))⟩
      exact (Nat.cast_ne_zero.mpr (NeZero.ne N)).isUnit)
  have : IsAffine (EllObj.yOne (Spec (.of K)) N).base :=
    EllObj.isAffine_yOne_base _ N hresK
  have : IsAffine (EllObj.yOne (Spec (.of L)) N).base :=
    EllObj.isAffine_yOne_base _ N hresL
  have : Smooth (EllObj.yOne (Spec (.of K)) N).structureMap :=
    EllObj.smooth_yOne_structureMap _ N hresK hN
  have : Flat (EllObj.yOne (Spec (.of K)) N).structureMap := inferInstance
  have hpK := yOne_isPullback_of_ringHom iK hN
  have hinj := injective_appTop_of_isPullback_spec iK iK.injective
    (EllObj.yOne (Spec (.of K)) N).structureMap
    (EllObj.yOne (Spec (.of L)) N).structureMap _ hpK
  exact isIntegral_of_isAffine_of_injective_domain _ hinj

/-- Over any characteristic-`0` integral domain `O` in which `N` is a unit (`4 ≤ N`),
`(EllObj.yOne (Spec (.of O)) N).base` is integral. -/
theorem isIntegral_yOne_domain_charZero (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hu : IsUnit (N : O)) :
    IsIntegral (EllObj.yOne (Spec (.of O)) N).base := by
  let K := FractionRing O
  have hIntK : IsIntegral (EllObj.yOne (Spec (.of K)) N).base :=
    isIntegral_yOne_field_charZero K hN
  have hresO : ∀ b : Spec (.of O), (N : (Spec (.of O)).residueField b) ≠ 0 :=
    spec_residueField_ne_zero_of_isUnit hu
  have hresK : ∀ b : Spec (.of K), (N : (Spec (.of K)).residueField b) ≠ 0 :=
    spec_residueField_ne_zero_of_isUnit (Nat.cast_ne_zero.mpr (NeZero.ne N)).isUnit
  have : IsAffine (EllObj.yOne (Spec (.of O)) N).base :=
    EllObj.isAffine_yOne_base _ N hresO
  have : IsAffine (EllObj.yOne (Spec (.of K)) N).base :=
    EllObj.isAffine_yOne_base _ N hresK
  have : Smooth (EllObj.yOne (Spec (.of O)) N).structureMap :=
    EllObj.smooth_yOne_structureMap _ N hresO hN
  have : Flat (EllObj.yOne (Spec (.of O)) N).structureMap := inferInstance
  have hp := yOne_isPullback_of_ringHom (algebraMap O K) hN
  have hinj := injective_appTop_of_isPullback_spec (algebraMap O K)
    (IsFractionRing.injective O K)
    (EllObj.yOne (Spec (.of O)) N).structureMap
    (EllObj.yOne (Spec (.of K)) N).structureMap _ hp
  exact isIntegral_of_isAffine_of_injective_domain _ hinj

/-- Over a regular ring `O` in which `N` is invertible (`4 ≤ N`), `(EllObj.yOne (Spec (.of O)) N).base`
is regular and normal. -/
theorem isRegular_yOne (O : Type) [CommRing O] [IsRegularRing O]
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hu : IsUnit (N : O)) :
    IsRegular (EllObj.yOne (Spec (.of O)) N).base := by
  have : Smooth (EllObj.yOne (Spec (.of O)) N).structureMap :=
    EllObj.smooth_yOne_structureMap _ N (spec_residueField_ne_zero_of_isUnit hu) hN
  have : IsRegular (Spec (.of O)) := isRegular_Spec (.of O)
  exact IsRegular.of_smooth (EllObj.yOne (Spec (.of O)) N).structureMap

theorem isNormalScheme_yOne (O : Type) [CommRing O] [IsRegularRing O]
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hu : IsUnit (N : O)) :
    IsNormalScheme (EllObj.yOne (Spec (.of O)) N).base := by
  have : IsRegular (EllObj.yOne (Spec (.of O)) N).base := isRegular_yOne O hN hu
  exact IsRegular.isNormal

end Lib.HilbertModularForms.Geometry.Classical.X1
