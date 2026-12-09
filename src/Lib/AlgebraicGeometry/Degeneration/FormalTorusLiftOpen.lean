module

public import Lib.AlgebraicGeometry.Degeneration.FormalTorusLiftBase
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import Mathlib.Tactic.Lemma

/-!
# Open Subgroup Scheme Lift of a Special-Fiber Split Torus

1. DVR truncation rings `R_n = V ⧸ (ϖ^{n+1})`, square-zero transition maps `R_{n+1} →+* R_n`,
   and `(n+1)`-nilpotent residue reductions `R_n →+* ResidueField V`.
2. For a smooth group scheme `𝒜` over `Spec V` and an open immersion of group schemes
   `j : T_k ⟶ 𝒜_k`, constructs the open subgroup scheme `torusOpenLift 𝒜 ϖ hϖ j n ⊆ 𝒜_n`,
   proves it is affine and flat over `Spec R_n`, and builds its base-change group-scheme
   isomorphisms `torusOpenLiftResidueIso` and `torusOpenLiftStepIso`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section TruncRing

variable {V : Type} [CommRing V]

/-- The `n`-th truncation ring `V ⧸ (ϖ^{n+1})` of a ring `V` at an element `ϖ`. -/
abbrev TruncRing (ϖ : V) (n : ℕ) : Type := V ⧸ Ideal.span ({ϖ ^ (n + 1)} : Set V)

/-- Transition quotient map `R_{n+1} →+* R_n`. -/
def truncFactor (ϖ : V) (n : ℕ) : TruncRing ϖ (n + 1) →+* TruncRing ϖ n :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow ϖ (Nat.le_succ _)))

lemma truncFactor_surjective (ϖ : V) (n : ℕ) : Function.Surjective (truncFactor ϖ n) :=
  Ideal.Quotient.factor_surjective _
lemma truncFactor_comp_mk (ϖ : V) (n : ℕ) :
    (truncFactor ϖ n).comp (Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 2)} : Set V))) =
      Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) := Ideal.Quotient.factor_comp_mk _
lemma truncFactor_ker_sq_eq_bot (ϖ : V) (n : ℕ) : (RingHom.ker (truncFactor ϖ n)) ^ 2 = ⊥ := by
  rw [truncFactor, Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker,
    Ideal.mk_ker, Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow ϖ (by omega)

/-- Closed immersion `Spec R_n ⟶ Spec R_{n+1}`. -/
noncomputable def specTruncFactor (ϖ : V) (n : ℕ) :
    Spec (CommRingCat.of (TruncRing ϖ n)) ⟶ Spec (CommRingCat.of (TruncRing ϖ (n + 1))) :=
  Spec.map (CommRingCat.ofHom (truncFactor ϖ n))
lemma specTruncFactor_comp_algebraMap (ϖ : V) (n : ℕ) :
    specTruncFactor ϖ n ≫ Spec.algebraMap V (TruncRing ϖ (n + 1)) =
      Spec.algebraMap V (TruncRing ϖ n) := by
  rw [specTruncFactor, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (truncFactor_comp_mk ϖ n)
instance isFirstOrderThickening_specTruncFactor (ϖ : V) (n : ℕ) :
    IsFirstOrderThickening (specTruncFactor ϖ n) :=
  (IsFirstOrderThickening.SpecMap_iff _ (truncFactor_surjective ϖ n)).mpr <| by
    rw [CommRingCat.hom_ofHom, ← pow_two]; exact truncFactor_ker_sq_eq_bot ϖ n

variable [IsDomain V] [IsDiscreteValuationRing V]

/-- Identification `R_0 = V ⧸ (ϖ) ≃+* ResidueField V` for a uniformizer `ϖ`. -/
noncomputable def truncZeroEquiv (ϖ : V) (hϖ : Irreducible ϖ) :
    TruncRing ϖ 0 ≃+* IsLocalRing.ResidueField V :=
  Ideal.quotEquivOfEq (by
    rw [pow_one, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ])

/-- Reduction map `R_n →+* ResidueField V` from `V ⧸ (ϖ^{n+1})` to the residue field. -/
def truncToResidue (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    TruncRing ϖ n →+* IsLocalRing.ResidueField V :=
  Ideal.Quotient.factor (by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self ϖ (Nat.succ_ne_zero n))
lemma truncToResidue_surjective (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    Function.Surjective (truncToResidue ϖ hϖ n) := Ideal.Quotient.factor_surjective _
lemma truncToResidue_comp_mk (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    (truncToResidue ϖ hϖ n).comp (Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V))) =
      algebraMap V (IsLocalRing.ResidueField V) := by
  rw [IsLocalRing.ResidueField.algebraMap_eq]; exact Ideal.Quotient.factor_comp_mk _
lemma truncToResidue_comp_truncFactor (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    (truncToResidue ϖ hϖ n).comp (truncFactor ϖ n) = truncToResidue ϖ hϖ (n + 1) := by
  apply Ideal.Quotient.ringHom_ext
  rw [RingHom.comp_assoc, truncFactor_comp_mk, truncToResidue_comp_mk, truncToResidue_comp_mk]
lemma truncToResidue_zero (ϖ : V) (hϖ : Irreducible ϖ) :
    truncToResidue ϖ hϖ 0 = (truncZeroEquiv ϖ hϖ).toRingHom := by
  apply Ideal.Quotient.ringHom_ext; rfl
lemma truncToResidue_ker_pow_eq_bot (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    (RingHom.ker (truncToResidue ϖ hϖ n)) ^ (n + 1) = ⊥ := by
  have hker : RingHom.ker (truncToResidue ϖ hϖ n) =
      (Ideal.span ({ϖ} : Set V)).map (Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V))) := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    exact Ideal.Quotient.factor_ker (by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
        Ideal.span_singleton_le_span_singleton]
      exact dvd_pow_self ϖ (Nat.succ_ne_zero n))
  rw [hker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, Ideal.span_singleton_pow]

/-- Closed immersion `Spec k ⟶ Spec R_n`. -/
noncomputable def specTruncToResidue (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    Spec (CommRingCat.of (IsLocalRing.ResidueField V)) ⟶ Spec (CommRingCat.of (TruncRing ϖ n)) :=
  Spec.map (CommRingCat.ofHom (truncToResidue ϖ hϖ n))
lemma specTruncToResidue_comp_algebraMap (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    specTruncToResidue ϖ hϖ n ≫ Spec.algebraMap V (TruncRing ϖ n) =
      Spec.algebraMap V (IsLocalRing.ResidueField V) := by
  rw [specTruncToResidue, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (truncToResidue_comp_mk ϖ hϖ n)
lemma specTruncToResidue_comp_specTruncFactor (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    specTruncToResidue ϖ hϖ n ≫ specTruncFactor ϖ n = specTruncToResidue ϖ hϖ (n + 1) := by
  rw [specTruncToResidue, specTruncFactor, specTruncToResidue, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (truncToResidue_comp_truncFactor ϖ hϖ n)
lemma ker_pow_specTruncToResidue (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    (specTruncToResidue ϖ hϖ n).ker ^ (n + 1) = ⊥ := by
  rw [specTruncToResidue, Scheme.Hom.ker_Spec_map, ← Scheme.IdealSheafData.ofIdealTop_pow,
    ← Ideal.map_pow, CommRingCat.hom_ofHom, truncToResidue_ker_pow_eq_bot ϖ hϖ n, Ideal.map_bot,
    Scheme.IdealSheafData.ofIdealTop_eq_bot_iff]
instance isClosedImmersion_specTruncToResidue (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    IsClosedImmersion (specTruncToResidue ϖ hϖ n) :=
  IsClosedImmersion.spec_of_surjective _ (truncToResidue_surjective ϖ hϖ n)
instance isThickening_specTruncToResidue (ϖ : V) (hϖ : Irreducible ϖ) (n : ℕ) :
    IsThickening (specTruncToResidue ϖ hϖ n) :=
  isThickening_of_isNilpotent_ker _ ⟨n + 1, ker_pow_specTruncToResidue ϖ hϖ n⟩
instance isIso_specTruncToResidue_zero (ϖ : V) (hϖ : Irreducible ϖ) :
    IsIso (specTruncToResidue ϖ hϖ 0) := by
  rw [specTruncToResidue, truncToResidue_zero]
  have : IsIso (CommRingCat.ofHom (truncZeroEquiv ϖ hϖ).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (truncZeroEquiv ϖ hϖ).bijective
  infer_instance

end TruncRing

section Helpers

lemma isMonHom_pullbackCompIsoOfEq_hom {X Y Z : Scheme.{0}}
    {a : X ⟶ Y} {b : Y ⟶ Z} {d : X ⟶ Z} (h : a ≫ b = d) (G : Over Z) [GrpObj G] :
    IsMonHom (M := (Over.pullback a).obj ((Over.pullback b).obj G))
      (N := (Over.pullback d).obj G) ((Over.pullbackCompIsoOfEq h).hom.app G) := by
  let e := (Functor.mapGrpCompIso.symm ≪≫
    Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq h)).app (Grp.mk G)
  have he : e.hom.hom.hom = (Over.pullbackCompIsoOfEq h).hom.app G := by
    simp only [e, Iso.app_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Grp.comp',
      Mon.comp_hom', Functor.mapGrpCompIso_inv_app_hom_hom, Functor.mapGrpNatIso_hom_app_hom_hom]
    exact Category.id_comp _
  rw [← he]; exact e.hom.hom.isMonHom_hom

lemma isMonHom_pullbackCompIsoOfEq_inv {X Y Z : Scheme.{0}}
    {a : X ⟶ Y} {b : Y ⟶ Z} {d : X ⟶ Z} (h : a ≫ b = d) (G : Over Z) [GrpObj G] :
    IsMonHom (M := (Over.pullback d).obj G)
      (N := (Over.pullback a).obj ((Over.pullback b).obj G))
      ((Over.pullbackCompIsoOfEq h).inv.app G) := by
  let e := (Functor.mapGrpCompIso.symm ≪≫
    Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq h)).app (Grp.mk G)
  have he : e.inv.hom.hom = (Over.pullbackCompIsoOfEq h).inv.app G := by
    simp only [e, Iso.app_inv, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Grp.comp',
      Mon.comp_hom', Functor.mapGrpCompIso_hom_app_hom_hom, Functor.mapGrpNatIso_inv_app_hom_hom]
    exact Category.comp_id _
  rw [← he]; exact e.inv.hom.isMonHom_hom

lemma isOpenImmersion_overPullback_map {S' S : Scheme.{0}} (f : S' ⟶ S)
    {U G : Over S} (i : U ⟶ G) [IsOpenImmersion i.left] :
    IsOpenImmersion ((Over.pullback f).map i).left := by
  have h : ((Over.pullback f).map i).left =
      pullback.map U.hom f G.hom f i.left (𝟙 S') (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp [Over.pullback_map_left]
  rw [h]; infer_instance

lemma mem_range_comp_iso_iff {X Y Z : Scheme.{0}} (f : X ⟶ Y) (e : Y ≅ Z) (z : Z) :
    z ∈ Set.range (f ≫ e.hom) ↔ e.inv z ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, by rw [← Scheme.Hom.comp_apply, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩

lemma mem_range_comp_iso_inv_iff {X Y Z : Scheme.{0}} (f : X ⟶ Y) (e : Z ≅ Y) (z : Z) :
    z ∈ Set.range (f ≫ e.inv) ↔ e.hom z ∈ Set.range f :=
  mem_range_comp_iso_iff f e.symm z

end Helpers

section TorusOpenLift

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜]
variable (ϖ : V) (hϖ : Irreducible ϖ) {g : ℕ}
variable (j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
  (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜)
variable [IsOpenImmersion j.left] [IsMonHom j]

/-- The `n`-th thickening fiber `𝒜_n = 𝒜 ×_{Spec V} Spec R_n`. -/
noncomputable abbrev truncFiber (n : ℕ) : Over (Spec (CommRingCat.of (TruncRing ϖ n))) :=
  (Over.pullback (Spec.algebraMap V (TruncRing ϖ n))).obj 𝒜

/-- Canonical isomorphism `𝒜_n ×_{Spec R_n} Spec k ≅ 𝒜_k`. -/
noncomputable def truncFiberToResidueIso (n : ℕ) :
    (Over.pullback (specTruncToResidue ϖ hϖ n)).obj (truncFiber 𝒜 ϖ n) ≅
      (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜 :=
  (Over.pullbackCompIsoOfEq (specTruncToResidue_comp_algebraMap ϖ hϖ n)).app 𝒜

/-- Canonical isomorphism `𝒜_{n+1} ×_{Spec R_{n+1}} Spec R_n ≅ 𝒜_n`. -/
noncomputable def truncFiberStepIso (n : ℕ) :
    (Over.pullback (specTruncFactor ϖ n)).obj (truncFiber 𝒜 ϖ (n + 1)) ≅ truncFiber 𝒜 ϖ n :=
  (Over.pullbackCompIsoOfEq (specTruncFactor_comp_algebraMap ϖ n)).app 𝒜

instance isMonHom_truncFiberToResidueIso_hom (n : ℕ) :
    IsMonHom (truncFiberToResidueIso 𝒜 ϖ hϖ n).hom := isMonHom_pullbackCompIsoOfEq_hom _ 𝒜
instance isMonHom_truncFiberToResidueIso_inv (n : ℕ) :
    IsMonHom (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv := isMonHom_pullbackCompIsoOfEq_inv _ 𝒜
instance isMonHom_truncFiberStepIso_hom (n : ℕ) :
    IsMonHom (truncFiberStepIso 𝒜 ϖ n).hom := isMonHom_pullbackCompIsoOfEq_hom _ 𝒜
instance isMonHom_truncFiberStepIso_inv (n : ℕ) :
    IsMonHom (truncFiberStepIso 𝒜 ϖ n).inv := isMonHom_pullbackCompIsoOfEq_inv _ 𝒜

/-- The open subset `U_n ⊆ 𝒜_n` corresponding to `j(T_k) ⊆ 𝒜_k`. -/
noncomputable def torusOpenSet (n : ℕ) : (truncFiber 𝒜 ϖ n).left.Opens :=
  haveI : IsOpenImmersion (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv).left := by
    rw [Over.comp_left]; infer_instance
  thickeningOpenSet (specTruncToResidue ϖ hϖ n) (truncFiber 𝒜 ϖ n)
    (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv)

/-- The open subgroup scheme `U_n ⊆ 𝒜_n` over `Spec R_n`. -/
noncomputable abbrev torusOpenLift (n : ℕ) : Over (Spec (CommRingCat.of (TruncRing ϖ n))) :=
  openOver (truncFiber 𝒜 ϖ n) (torusOpenSet 𝒜 ϖ hϖ j n)

/-- The canonical open immersion `U_n ⟶ 𝒜_n`. -/
noncomputable abbrev torusOpenLiftIncl (n : ℕ) : torusOpenLift 𝒜 ϖ hϖ j n ⟶ truncFiber 𝒜 ϖ n :=
  openOverIncl (truncFiber 𝒜 ϖ n) (torusOpenSet 𝒜 ϖ hϖ j n)

noncomputable instance grpObj_torusOpenLift (n : ℕ) : GrpObj (torusOpenLift 𝒜 ϖ hϖ j n) :=
  haveI : IsOpenImmersion (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv).left := by
    rw [Over.comp_left]; infer_instance
  thickeningOpenGrpObj (specTruncToResidue ϖ hϖ n) (truncFiber 𝒜 ϖ n)
    (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv)

instance isMonHom_torusOpenLiftIncl (n : ℕ) : IsMonHom (torusOpenLiftIncl 𝒜 ϖ hϖ j n) :=
  haveI : IsOpenImmersion (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv).left := by
    rw [Over.comp_left]; infer_instance
  let h := thickeningOpenSet_closed (specTruncToResidue ϖ hϖ n) (truncFiber 𝒜 ϖ n)
    (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv)
  isMonHom_openOverIncl (truncFiber 𝒜 ϖ n) (torusOpenSet 𝒜 ϖ hϖ j n) h.1 h.2.1 h.2.2

instance isAffine_torusOpenLift (n : ℕ) : IsAffine (torusOpenLift 𝒜 ϖ hϖ j n).left :=
  haveI : IsOpenImmersion (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv).left := by
    rw [Over.comp_left]; infer_instance
  isAffine_thickeningOpen (specTruncToResidue ϖ hϖ n) (ker_pow_specTruncToResidue ϖ hϖ n)
    (truncFiber 𝒜 ϖ n) (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv)

instance isOpenImmersion_torusOpenLiftIncl (n : ℕ) :
    IsOpenImmersion (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left :=
  inferInstanceAs (IsOpenImmersion (torusOpenSet 𝒜 ϖ hϖ j n).ι)

instance smooth_torusOpenLift [Smooth 𝒜.hom] (n : ℕ) : Smooth (torusOpenLift 𝒜 ϖ hϖ j n).hom := by
  have : Smooth (truncFiber 𝒜 ϖ n).hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback 𝒜.hom _) ‹Smooth 𝒜.hom›
  exact smooth_comp (torusOpenSet 𝒜 ϖ hϖ j n).ι (truncFiber 𝒜 ϖ n).hom

instance flat_torusOpenLift [Smooth 𝒜.hom] (n : ℕ) : Flat (torusOpenLift 𝒜 ϖ hϖ j n).hom :=
  inferInstance

omit [GrpObj 𝒜] [IsMonHom j] in
lemma mem_torusOpenSet_iff (n : ℕ)
    (z : ((Over.pullback (specTruncToResidue ϖ hϖ n)).obj (truncFiber 𝒜 ϖ n)).left) :
    pullback.fst (truncFiber 𝒜 ϖ n).hom (specTruncToResidue ϖ hϖ n) z ∈
        Set.range (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left ↔
      (truncFiberToResidueIso 𝒜 ϖ hϖ n).hom.left z ∈ Set.range j.left := by
  have : IsOpenImmersion (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv).left := by
    rw [Over.comp_left]; infer_instance
  rw [show (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left = (torusOpenSet 𝒜 ϖ hϖ j n).ι from rfl,
    Scheme.Opens.range_ι]
  have hpre := congrArg (z ∈ ·) (congrArg SetLike.coe
    (preimage_thickeningOpenSet (specTruncToResidue ϖ hϖ n) (truncFiber 𝒜 ϖ n)
      (j ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).inv)))
  have hmem : (pullback.fst (truncFiber 𝒜 ϖ n).hom (specTruncToResidue ϖ hϖ n) z ∈
      (torusOpenSet 𝒜 ϖ hϖ j n : Set _)) ↔
      z ∈ Set.range (j.left ≫ ((Over.forget _).mapIso (truncFiberToResidueIso 𝒜 ϖ hϖ n)).inv) :=
    iff_of_eq hpre
  rw [hmem, mem_range_comp_iso_inv_iff]; rfl

omit [GrpObj 𝒜] [IsMonHom j] in
lemma torusOpenLiftResidueIso_range (n : ℕ) :
    Set.range j.left = Set.range
      ((Over.pullback (specTruncToResidue ϖ hϖ n)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j n) ≫
        (truncFiberToResidueIso 𝒜 ϖ hϖ n).hom).left := by
  let eIso := (Over.forget _).mapIso (truncFiberToResidueIso 𝒜 ϖ hϖ n)
  ext x
  change x ∈ Set.range j.left ↔ x ∈ Set.range (((Over.pullback (specTruncToResidue ϖ hϖ n)).map
    (torusOpenLiftIncl 𝒜 ϖ hϖ j n)).left ≫ eIso.hom)
  rw [mem_range_comp_iso_iff _ eIso, range_overPullback_map_of_isOpenImmersion, mem_torusOpenSet_iff]
  change x ∈ Set.range j.left ↔ (eIso.inv ≫ eIso.hom) x ∈ Set.range j.left
  rw [eIso.inv_hom_id]; rfl

/-- Compatibility of the open subgroup lift `U_n` with the special-fiber split torus `j`. -/
noncomputable def torusOpenLiftResidueIso (n : ℕ) :
    TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g) ≅
      (Over.pullback (specTruncToResidue ϖ hϖ n)).mapGrp.obj
        (Grp.mk (torusOpenLift 𝒜 ϖ hϖ j n)) :=
  haveI : IsOpenImmersion ((Over.pullback (specTruncToResidue ϖ hϖ n)).map
      (torusOpenLiftIncl 𝒜 ϖ hϖ j n)).left := isOpenImmersion_overPullback_map _ _
  haveI : IsOpenImmersion (((Over.pullback (specTruncToResidue ϖ hϖ n)).map
      (torusOpenLiftIncl 𝒜 ϖ hϖ j n) ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).hom).left) := by
    rw [Over.comp_left]; infer_instance
  grpIsoOfOpenImmersionRangeEq j _ (torusOpenLiftResidueIso_range 𝒜 ϖ hϖ j n)

lemma torusOpenLiftResidueIso_hom_comp (n : ℕ) :
    (torusOpenLiftResidueIso 𝒜 ϖ hϖ j n).hom.hom.hom ≫
        (Over.pullback (specTruncToResidue ϖ hϖ n)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j n) ≫
        (truncFiberToResidueIso 𝒜 ϖ hϖ n).hom = j := by
  have : IsOpenImmersion ((Over.pullback (specTruncToResidue ϖ hϖ n)).map
      (torusOpenLiftIncl 𝒜 ϖ hϖ j n)).left := isOpenImmersion_overPullback_map _ _
  have : IsOpenImmersion (((Over.pullback (specTruncToResidue ϖ hϖ n)).map
      (torusOpenLiftIncl 𝒜 ϖ hϖ j n) ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ n).hom).left) := by
    rw [Over.comp_left]; infer_instance
  exact grpIsoOfOpenImmersionRangeEq_hom_comp j _ (torusOpenLiftResidueIso_range 𝒜 ϖ hϖ j n)

omit [GrpObj 𝒜] [IsMonHom j] in
lemma torusOpenLiftStepIso_range (n : ℕ) :
    Set.range ((Over.pullback (specTruncFactor ϖ n)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) ≫
        (truncFiberStepIso 𝒜 ϖ n).hom).left =
      Set.range (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left := by
  let e_n := (Over.forget _).mapIso (truncFiberToResidueIso 𝒜 ϖ hϖ n)
  let e_s := (Over.forget _).mapIso (truncFiberToResidueIso 𝒜 ϖ hϖ (n + 1))
  let eStep := (Over.forget _).mapIso (truncFiberStepIso 𝒜 ϖ n)
  let p_n := pullback.fst (truncFiber 𝒜 ϖ n).hom (specTruncToResidue ϖ hϖ n)
  let p_succ := pullback.fst (truncFiber 𝒜 ϖ (n + 1)).hom (specTruncToResidue ϖ hϖ (n + 1))
  let q_n := pullback.fst (truncFiber 𝒜 ϖ (n + 1)).hom (specTruncFactor ϖ n)
  have hcomp : p_n ≫ eStep.inv ≫ q_n = e_n.hom ≫ e_s.inv ≫ p_succ := by
    apply pullback.hom_ext
    · simp only [p_n, p_succ, q_n, eStep, e_n, e_s, Functor.mapIso_hom, Functor.mapIso_inv,
        Over.forget_map, truncFiberStepIso, truncFiberToResidueIso, truncFiber, Over.pullback_obj_hom,
        Iso.app_hom, Iso.app_inv, Category.assoc, Over.pullbackCompIsoOfEq_inv_app_left_fst_fst,
        Over.pullbackCompIsoOfEq_hom_app_left_fst]
    · simp only [p_n, p_succ, q_n, eStep, e_n, e_s, Functor.mapIso_hom, Functor.mapIso_inv,
        Over.forget_map, truncFiberStepIso, truncFiberToResidueIso, truncFiber, Over.pullback_obj_hom,
        Iso.app_hom, Iso.app_inv, Category.assoc, pullback.condition,
        Over.pullbackCompIsoOfEq_inv_app_left_snd_assoc,
        Over.pullbackCompIsoOfEq_hom_app_left_snd_assoc]
      rw [pullback.condition_assoc, specTruncToResidue_comp_specTruncFactor]
  ext x
  obtain ⟨z, rfl⟩ := (IsUniversalHomeomorphism.isHomeomorph p_n).surjective x
  change p_n z ∈ Set.range (((Over.pullback (specTruncFactor ϖ n)).map
    (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))).left ≫ eStep.hom) ↔ _
  rw [mem_range_comp_iso_iff _ eStep, range_overPullback_map_of_isOpenImmersion,
    ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    show p_n ≫ eStep.inv ≫ pullback.fst (truncFiber 𝒜 ϖ (n + 1)).hom (specTruncFactor ϖ n) =
      e_n.hom ≫ e_s.inv ≫ p_succ from hcomp,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, mem_torusOpenSet_iff, mem_torusOpenSet_iff]
  change (e_s.inv ≫ e_s.hom) (e_n.hom z) ∈ Set.range j.left ↔ e_n.hom z ∈ Set.range j.left
  rw [e_s.inv_hom_id]; rfl

/-- Base-change compatibility isomorphism `U_{n+1} ×_{Spec R_{n+1}} Spec R_n ≅ U_n`. -/
noncomputable def torusOpenLiftStepIso (n : ℕ) :
    (Over.pullback (specTruncFactor ϖ n)).mapGrp.obj
        (Grp.mk (torusOpenLift 𝒜 ϖ hϖ j (n + 1))) ≅
      Grp.mk (torusOpenLift 𝒜 ϖ hϖ j n) :=
  haveI : IsOpenImmersion ((Over.pullback (specTruncFactor ϖ n)).map
      (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))).left := isOpenImmersion_overPullback_map _ _
  haveI : IsOpenImmersion (((Over.pullback (specTruncFactor ϖ n)).map
      (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) ≫ (truncFiberStepIso 𝒜 ϖ n).hom).left) := by
    rw [Over.comp_left]; infer_instance
  grpIsoOfOpenImmersionRangeEq _ (torusOpenLiftIncl 𝒜 ϖ hϖ j n)
    (torusOpenLiftStepIso_range 𝒜 ϖ hϖ j n)

lemma torusOpenLiftStepIso_hom_comp_incl (n : ℕ) :
    (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j n =
      (Over.pullback (specTruncFactor ϖ n)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) ≫
        (truncFiberStepIso 𝒜 ϖ n).hom := by
  have : IsOpenImmersion ((Over.pullback (specTruncFactor ϖ n)).map
      (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))).left := isOpenImmersion_overPullback_map _ _
  have : IsOpenImmersion (((Over.pullback (specTruncFactor ϖ n)).map
      (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) ≫ (truncFiberStepIso 𝒜 ϖ n).hom).left) := by
    rw [Over.comp_left]; infer_instance
  exact grpIsoOfOpenImmersionRangeEq_hom_comp _ (torusOpenLiftIncl 𝒜 ϖ hϖ j n)
    (torusOpenLiftStepIso_range 𝒜 ϖ hϖ j n)

end TorusOpenLift

end Lib.AlgebraicGeometry.Degeneration
