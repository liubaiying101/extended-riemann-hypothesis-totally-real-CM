module

public import Lib.HilbertModularForms.Geometry.Engine.EquivariantPiSegre
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Lib.HilbertModularForms.Geometry.Engine.PiAffineProd
import Mathlib.RingTheory.MvPolynomial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Closed Immersion and Permutation Equivariance for `piSegre`

Proves surjectivity of the chart evaluation rings, computes preimages of standard basic opens
under `piSegre R I σ`, deduces `IsClosedImmersion (piSegre R I σ)`, and establishes
equivariance under permutations `e : I ≃ I`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization MvPolynomial
  TauCeti.MvPolynomial

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section PiSegreClosed

variable (R I σ : Type) [CommRing R] [Fintype I]

private noncomputable def piSegreLegAlgHom (i : I → σ) (g : I) :
    let _ : Algebra R Γ((piSegreChart R i).left, ⊤) := (piSegreChartCoeff R i).toAlgebra
    Away (homogeneousSubmodule σ R) (X (i g)) →ₐ[R] Γ((piSegreChart R i).left, ⊤) :=
  let _ : Algebra R Γ((piSegreChart R i).left, ⊤) := (piSegreChartCoeff R i).toAlgebra
  { toRingHom := ((Scheme.ΓSpecIso (.of (Away (homogeneousSubmodule σ R) (X (i g))))).inv ≫
      ((Pi.π _ g : piSegreChart R i ⟶ _).left).appTop).hom
    commutes' := fun r ↦ by
      have hc : CommRingCat.ofHom (algebraMap R (Away (homogeneousSubmodule σ R) (X (i g)))) ≫
          (Scheme.ΓSpecIso (.of (Away (homogeneousSubmodule σ R) (X (i g))))).inv ≫
            ((Pi.π _ g : piSegreChart R i ⟶ _).left).appTop =
          (Scheme.ΓSpecIso (.of R)).inv ≫ (piSegreChart R i).hom.appTop := by
        rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
        congr 2
        exact (Pi.π _ g : piSegreChart R i ⟶ _).w
      exact congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f.hom r) hc }

private lemma piSegreLegAlgHom_awayXRatio (i : I → σ) [DecidableEq I] (g : I) (s : σ) :
    piSegreLegAlgHom R I σ i g (awayXRatio (i g) s) =
      piSegreChartSection R i (Function.update i g s) := by
  dsimp only [piSegreChartSection, piSegreLegAlgHom, AlgHom.coe_mk, RingHom.coe_mk]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ g)]
  have hrest : ∏ h ∈ Finset.univ.erase g,
      ((Scheme.ΓSpecIso _).inv ≫ ((Pi.π _ h : piSegreChart R i ⟶ _).left).appTop).hom
        (awayXRatio (i h) (Function.update i g s h)) = 1 := by
    refine Finset.prod_eq_one fun h hh ↦ ?_
    have hne : h ≠ g := (Finset.mem_erase.mp hh).1
    rw [Function.update_of_ne hne, awayXRatio_self, map_one]
  rw [hrest, one_mul, Function.update_self]
  rfl

private lemma piSegreChartEval_surjective (i : I → σ) :
    Function.Surjective (piSegreChartEval R i) := by
  let : DecidableEq I := Classical.decEq I
  let : Algebra R Γ((piSegreChart R i).left, ⊤) := (piSegreChartCoeff R i).toAlgebra
  have hadj : Algebra.adjoin R (⋃ g : I, Set.range (fun a : Away (homogeneousSubmodule σ R)
      (X (i g)) ↦ ((Scheme.ΓSpecIso (.of (Away (homogeneousSubmodule σ R) (X (i g))))).inv ≫
        (Pi.π _ g : piSegreChart R i ⟶ _).left.appTop).hom a)) =
      (⊤ : Subalgebra R Γ((piSegreChart R i).left, ⊤)) :=
    (isAffine_and_adjoin_pi (R := R) (I := I)
      (fun g ↦ Away (homogeneousSubmodule σ R) (X (i g)))).2
  let evalAlg : MvPolynomial (I → σ) R →ₐ[R] Γ((piSegreChart R i).left, ⊤) :=
    { toRingHom := piSegreChartEval R i
      commutes' := fun r ↦ by simp [piSegreChartEval, RingHom.algebraMap_toAlgebra] }
  change Function.Surjective evalAlg
  rw [← AlgHom.range_eq_top, eq_top_iff, ← hadj]
  refine Algebra.adjoin_le ?_
  intro _ hx
  obtain ⟨g, a, rfl⟩ := Set.mem_iUnion.mp hx
  have ha : a ∈ Algebra.adjoin R (Set.range (awayXRatio (R := R) (i g))) := by
    rw [adjoin_range_awayXRatio]; trivial
  have himg : piSegreLegAlgHom R I σ i g a ∈
      Algebra.adjoin R (piSegreLegAlgHom R I σ i g '' Set.range (awayXRatio (R := R) (i g))) := by
    rw [← AlgHom.map_adjoin]; exact Set.mem_image_of_mem _ ha
  have hsub : Algebra.adjoin R
      (piSegreLegAlgHom R I σ i g '' Set.range (awayXRatio (R := R) (i g))) ≤
      evalAlg.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [piSegreLegAlgHom_awayXRatio]
    exact ⟨X (Function.update i g s), by simp [evalAlg, piSegreChartEval]⟩
  exact hsub himg

private noncomputable def piSegreChartMap (i : I → σ) :
    (piSegreChart R i).left ⟶
      Spec (.of (Away (homogeneousSubmodule (I → σ) R) (X i))) :=
  (piSegreChart R i).left.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule (I → σ) R)
      (piSegreChartEval R i) (by simp [piSegreChartEval])))

private instance isClosedImmersion_piSegreChartMap (i : I → σ) :
    IsClosedImmersion (piSegreChartMap R I σ i) := by
  have : IsAffine (piSegreChart R i).left :=
    (isAffine_and_adjoin_pi (R := R) (I := I) (fun g ↦ Away (homogeneousSubmodule σ R) (X (i g)))).1
  have hs : Function.Surjective (Away.lift (homogeneousSubmodule (I → σ) R)
      (piSegreChartEval R i) (f := X i) (by simp [piSegreChartEval])) :=
    (piSegreChartEval R i).lift_surjective_of_eval_surjective i
      (by simp [piSegreChartEval]) (piSegreChartEval_surjective R I σ i)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.lift
      (homogeneousSubmodule (I → σ) R) (piSegreChartEval R i)
      (f := X i) (by simp [piSegreChartEval])))) :=
    IsClosedImmersion.spec_of_surjective _ hs
  unfold piSegreChartMap
  infer_instance

@[reassoc]
private lemma piSegreChartMap_awayι (i : I → σ) :
    piSegreChartMap R I σ i ≫ Proj.awayι _ (X i) (mem_XI R i) one_pos =
      piSegreChartHom R i := by
  simpa only [piSegreChartMap, piSegreChartHom, Category.assoc] using
    (Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := homogeneousSubmodule (I → σ) R)
      (piSegreChartEval R i) (piSegreChartEval_irrelevant R i) one_pos
      (mem_XI R i) (by simp [piSegreChartEval])).symm

private lemma preimage_basicOpen_X (s t : σ) :
    Proj.awayι (homogeneousSubmodule σ R) (X s) (mem_X R s) one_pos ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule σ R) (X t) =
      PrimeSpectrum.basicOpen (awayXRatio (R := R) s t) := by
  rw [Proj.awayι_preimage_basicOpen _ (mem_X R s) one_pos (mem_X R t), isLocalizationElem_X]
  exact one_pos

private lemma preimage_primeBasicOpen {Z : Scheme.{0}} {A : Type} [CommRing A]
    (p : Z ⟶ Spec (.of A)) (r : A) :
    p ⁻¹ᵁ PrimeSpectrum.basicOpen r =
      Z.basicOpen (((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop).hom r) := by
  have hp : p = Z.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      ← Scheme.isoSpec_hom, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.comp_id]
  have hspec := SpecMap_preimage_basicOpen ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop) r
  conv_lhs => rw [hp]
  erw [Scheme.Hom.comp_preimage, hspec, Scheme.toSpecΓ_preimage_basicOpen]

private lemma preimage_finsetInf_opens {Z W : Scheme.{0}} (f : Z ⟶ W) {α : Type*} (s : Finset α)
    (U : α → W.Opens) :
    f ⁻¹ᵁ (s.inf U) = s.inf fun a ↦ f ⁻¹ᵁ U a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, Scheme.Hom.preimage_inf, ih]

private lemma scheme_basicOpen_finsetProd {Z : Scheme.{0}} {α : Type*} (s : Finset α)
    (f : α → Γ(Z, ⊤)) :
    Z.basicOpen (∏ a ∈ s, f a) = s.inf fun a ↦ Z.basicOpen (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.basicOpen_mul, Finset.inf_insert, ih]

private lemma piSegreCover_f_preimage_inf (i k : I → σ) :
    (piSegreCover R I σ).f i ⁻¹ᵁ piSegreChartOpen R k =
      ((piSegreCover R I σ).X i).basicOpen (piSegreChartSection R i k) := by
  classical
  dsimp only [piSegreChartOpen]
  rw [preimage_finsetInf_opens]
  have hterm (g : I) :
      (piSegreCover R I σ).f i ⁻¹ᵁ
          (((Pi.π _ g : piProj R I σ ⟶ _).left) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule σ R) (X (k g))) =
        ((piSegreCover R I σ).X i).basicOpen
          (((Scheme.ΓSpecIso (.of (Away (homogeneousSubmodule σ R) (X (i g))))).inv ≫
            ((Pi.π _ g : piSegreChart R i ⟶ _).left).appTop).hom (awayXRatio (i g) (k g))) := by
    rw [← Scheme.Hom.comp_preimage]
    have hcomp : (piSegreCover R I σ).f i ≫ (Pi.π _ g : piProj R I σ ⟶ _).left =
        (Pi.π _ g : piSegreChart R i ⟶ _).left ≫
          Proj.awayι (homogeneousSubmodule σ R) (X (i g)) (mem_X R (i g)) one_pos := by
      change ((piSegreCoverF R i) ≫ Pi.π _ g).left = _
      simp [piSegreCoverF]
    rw [hcomp, Scheme.Hom.comp_preimage, preimage_basicOpen_X]
    exact preimage_primeBasicOpen (Pi.π _ g : piSegreChart R i ⟶ _).left (awayXRatio (i g) (k g))
  rw [piSegreChartSection, scheme_basicOpen_finsetProd]
  congr 1; funext g; exact hterm g

private lemma piSegreCover_f_preimage_piSegre (i k : I → σ) :
    (piSegreCover R I σ).f i ⁻¹ᵁ
        (piSegre R I σ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (I → σ) R) (X k)) =
      ((piSegreCover R I σ).X i).basicOpen (piSegreChartSection R i k) := by
  rw [← Scheme.Hom.comp_preimage, piSegreCover_f_piSegre, piSegreChartHom,
    Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos (mem_XI R k)]
  simp only [piSegreChartEval, eval₂Hom_X']

/-- Preimage of a standard basic open under `piSegre` is the corresponding product chart open. -/
theorem piSegre_preimage_basicOpen (k : I → σ) :
    piSegre R I σ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (I → σ) R) (X k) =
      piSegreChartOpen R k := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro x
  obtain ⟨y, hy⟩ := (piSegreCover R I σ).covers x
  rw [← hy]
  have he := (piSegreCover_f_preimage_piSegre R I σ ((piSegreCover R I σ).idx x) k).trans
    (piSegreCover_f_preimage_inf R I σ ((piSegreCover R I σ).idx x) k).symm
  exact Iff.of_eq (congrArg (fun U ↦ y ∈ U) he)

/-- `piSegre` is a closed immersion over any commutative ring `R`. -/
instance isClosedImmersion_piSegre : IsClosedImmersion (piSegre R I σ) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun k : I → σ ↦ Proj.basicOpen (homogeneousSubmodule (I → σ) R) (X k))
    (Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_X (I → σ) R).le) fun k ↦ ?_
  let e := Scheme.Hom.morphismRestrictArrowIso (piSegre R I σ) (piSegreChartMap R I σ k)
    ((piSegreCover_f_piSegre R k).trans (piSegreChartMap_awayι R I σ k).symm)
    (by rw [Proj.opensRange_awayι, piSegre_preimage_basicOpen,
      show ((piSegreCover R I σ).f k).opensRange = piSegreChartOpen R k from
        opensRange_piSegreCoverF R k])
  have h : IsClosedImmersion (piSegre R I σ ∣_
      (Proj.awayι (homogeneousSubmodule (I → σ) R) (X k) (mem_XI R k) one_pos).opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion e).mpr inferInstance
  rwa [Proj.opensRange_awayι] at h

end PiSegreClosed

section PermutationEquivariance

variable (R I σ : Type) [CommRing R]

/-- Permutation automorphism on `piProj R I σ` induced by `e : I ≃ I`:
`piProjPerm R I σ e ≫ Pi.π _ g = Pi.π _ (e⁻¹ g)`. -/
noncomputable def piProjPerm [Fintype I] (e : I ≃ I) : piProj R I σ ⟶ piProj R I σ :=
  Pi.lift fun g ↦ Pi.π _ (e.symm g)

/-- Homogeneous `R`-algebra map on `MvPolynomial (I → σ) R` permuting indices via `e : I ≃ I`:
`Z_φ ↦ Z_{φ ∘ e}`. -/
noncomputable def segreMvRename (e : I ≃ I) :
    MvPolynomial (I → σ) R →ₐ[R] MvPolynomial (I → σ) R :=
  MvPolynomial.rename (fun φ g ↦ φ (e g))

/-- Graded ring homomorphism corresponding to `segreMvRename`. -/
noncomputable def segreGradedRename (e : I ≃ I) :
    homogeneousSubmodule (I → σ) R →+*ᵍ homogeneousSubmodule (I → σ) R where
  toRingHom := (segreMvRename R I σ e).toRingHom
  map_mem hp := by
    rw [mem_homogeneousSubmodule] at hp ⊢
    exact hp.rename_isHomogeneous

lemma segreGradedRename_irrelevant_le (e : I ≃ I) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule (I → σ) R) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (I → σ) R)).map
        (segreGradedRename R I σ e) := by
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule (I → σ) R)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (homogeneousSubmodule (I → σ) R)).toIdeal).map
      (segreMvRename R I σ e).toRingHom
  rw [irrelevant_eq_span_X, Ideal.span_le]
  rintro _ ⟨φ, rfl⟩
  have h : (X φ : MvPolynomial (I → σ) R) =
      (segreMvRename R I σ e).toRingHom (X (fun g ↦ φ (e.symm g))) := by
    simp [segreMvRename]
  rw [h]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨fun g ↦ φ (e.symm g), rfl⟩)

/-- `Proj` automorphism induced by `e : I ≃ I` on the Segre ambient projective space. -/
noncomputable def piSegreProjPerm (e : I ≃ I) :
    Proj (homogeneousSubmodule (I → σ) R) ⟶ Proj (homogeneousSubmodule (I → σ) R) :=
  Proj.map (segreGradedRename R I σ e) (segreGradedRename_irrelevant_le R I σ e)

private noncomputable def piSegreChartPerm [Fintype I] (e : I ≃ I) (i : I → σ) :
    piSegreChart R i ⟶ piSegreChart R (fun g ↦ i (e.symm g)) :=
  Pi.lift fun g ↦ Pi.π _ (e.symm g)

private lemma piSegreCoverF_comp_perm [Fintype I] (e : I ≃ I) (i : I → σ) :
    piSegreCoverF R i ≫ piProjPerm R I σ e =
      piSegreChartPerm R I σ e i ≫ piSegreCoverF R (fun g ↦ i (e.symm g)) := by
  apply Pi.hom_ext; intro g
  simp [piProjPerm, piSegreChartPerm, piSegreCoverF]

/-- `piSegre` is equivariant with respect to `piProjPerm` and `piSegreProjPerm`. -/
theorem piSegre_perm_equivariant [Fintype I] (e : I ≃ I) :
    (piProjPerm R I σ e).left ≫ piSegre R I σ = piSegre R I σ ≫ piSegreProjPerm R I σ e := by
  refine (piSegreCover R I σ).hom_ext _ _ fun i ↦ ?_
  have hcov : (piSegreCover R I σ).f i ≫ (piProjPerm R I σ e).left =
      (piSegreChartPerm R I σ e i).left ≫ (piSegreCover R I σ).f (fun g ↦ i (e.symm g)) :=
    congrArg Over.Hom.left (piSegreCoverF_comp_perm R I σ e i)
  rw [← Category.assoc, hcov, Category.assoc, piSegreCover_f_piSegre, ← Category.assoc,
    piSegreCover_f_piSegre]
  simp only [piSegreChartHom]
  rw [Proj.fromOfGlobalSections_naturality, piSegreProjPerm, Proj.fromOfGlobalSections_map]
  congr 1
  apply ringHom_ext
  · intro r
    simp [RingHom.comp_apply, piSegreChartEval, segreGradedRename, segreMvRename]
    have hc : (Scheme.ΓSpecIso (.of R)).inv ≫ (piSegreChart R i).hom.appTop =
        (Scheme.ΓSpecIso (.of R)).inv ≫
          (piSegreChart R (fun g ↦ i (e.symm g))).hom.appTop ≫
            (piSegreChartPerm R I σ e i).left.appTop := by
      rw [← Scheme.Hom.comp_appTop, (piSegreChartPerm R I σ e i).w]
    exact congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f.hom r) hc.symm
  · intro φ
    simp only [RingHom.comp_apply, piSegreChartEval, eval₂Hom_X', segreGradedRename,
      segreMvRename, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    simp only [piSegreChartSection, map_prod]
    refine Finset.prod_bij (fun g _ ↦ e.symm g) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun h _ ↦ ⟨e h, Finset.mem_univ _, by simp⟩)
      fun g _ ↦ ?_
    simp only [e.apply_symm_apply]
    have hπ : (piSegreChartPerm R I σ e i).left ≫
        (Pi.π _ g : piSegreChart R (fun g ↦ i (e.symm g)) ⟶ _).left =
        (Pi.π _ (e.symm g) : piSegreChart R i ⟶ _).left := by
      change (piSegreChartPerm R I σ e i ≫ Pi.π _ g).left = _
      simp [piSegreChartPerm]
    have hc : ((Scheme.ΓSpecIso (.of (Away (homogeneousSubmodule σ R) (X (i (e.symm g)))))).inv ≫
          ((Pi.π _ g : piSegreChart R (fun g ↦ i (e.symm g)) ⟶ _).left).appTop) ≫
        (piSegreChartPerm R I σ e i).left.appTop =
        (Scheme.ΓSpecIso (.of (Away (homogeneousSubmodule σ R) (X (i (e.symm g)))))).inv ≫
          ((Pi.π _ (e.symm g) : piSegreChart R i ⟶ _).left).appTop := by
      rw [Category.assoc, ← Scheme.Hom.comp_appTop, hπ]
    exact congrArg (fun f : CommRingCat.of (Away (homogeneousSubmodule σ R) (X (i (e.symm g)))) ⟶
      _ ↦ f.hom (awayXRatio (i (e.symm g)) (φ g))) hc

end PermutationEquivariance

end Lib.HilbertModularForms.Geometry.Engine
