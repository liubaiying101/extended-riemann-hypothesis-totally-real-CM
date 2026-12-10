module

public import Lib.HilbertModularForms.Geometry.Engine.EquivariantPiSegre
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactProjEmbed
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Hyperplane Line Bundle and `Proj(MvPolynomial T O)` Twisting-Sheaf Comparison

Establishes the base `New.LineBundle` / `Proj.twistingSheaf` comparison for `Proj(O[X_T])`:
1. `ofSection_awayToSection_comp_awayι`: evaluates `Proj.awayToSection` along `t ≫ Proj.awayι`.
2. `mvProjHyperplane` & `mvProjTwistingOne`: hyperplane bundle `𝒪(1)` on `Proj(O[X_T])`.
3. `lineBundleToClass_mvProjHyperplane`: `lineBundleToClass (mvProjHyperplane O T) = [𝒪(1)]`.
4. `mvProjTwistingOne_eq_projSpacePullback`: identifies `mvProjTwistingOne O T` with the
   pullback of `projSpaceTwistingSheafOne T` along `Proj(O[X_T]) ≅ ProjSpace T ⨯ Spec O ⟶ ProjSpace T`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Limits MonoidalCategory
  MvPolynomial New New.PointFn TauCeti TauCeti.AlgebraicGeometry TauCeti.MvPolynomial
  Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Evaluates `PointFn.ofSection (Proj.awayToSection 𝒜 f a)` at a point factoring through
`Proj.awayι 𝒜 f hf hd`. -/
lemma ofSection_awayToSection_comp_awayι {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {d : ℕ} (hf : f ∈ 𝒜 d)
    (hd : 0 < d) (a : Away 𝒜 f) {B : CommRingCat.{0}} (t : Spec B ⟶ Spec (.of (Away 𝒜 f))) :
    New.PointFn.ofSection (Proj.awayToSection 𝒜 f a) B (t ≫ Proj.awayι 𝒜 f hf hd) =
      ((Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv ≫ t.appTop ≫ (Scheme.ΓSpecIso B).hom).hom a := by
  have ht : New.LandsIn (t ≫ Proj.awayι 𝒜 f hf hd) (Proj.basicOpen 𝒜 f) := by
    rw [New.LandsIn, Scheme.Hom.comp_preimage, ← Proj.opensRange_awayι 𝒜 f hf hd,
      Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
  have hι_top : ⊤ ≤ Proj.awayι 𝒜 f hf hd ⁻¹ᵁ Proj.basicOpen 𝒜 f := by
    rw [← Proj.opensRange_awayι 𝒜 f hf hd, Scheme.Hom.preimage_opensRange]
  have hι : (Proj.awayι 𝒜 f hf hd).appLE (Proj.basicOpen 𝒜 f) ⊤ hι_top
      (Proj.awayToSection 𝒜 f a) = (Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv a := by
    have hcomp : Proj.awayι 𝒜 f hf hd =
        (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv ≫ (Proj.basicOpen 𝒜 f).ι :=
      (Proj.basicOpenIsoSpec_inv_ι 𝒜 f hf hd).symm
    have h2 : (Proj.awayι 𝒜 f hf hd).appLE (Proj.basicOpen 𝒜 f) ⊤ hι_top =
        (Proj.basicOpen 𝒜 f).ι.appLE (Proj.basicOpen 𝒜 f) ⊤ (by simp) ≫
          (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv.appTop := by
      have h3 := Scheme.Hom.appLE_comp_appLE (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv
        (Proj.basicOpen 𝒜 f).ι (Proj.basicOpen 𝒜 f) ⊤ ⊤ (by simp) (by simp)
      exact (Scheme.Hom.congr_appLE (f := Proj.awayι 𝒜 f hf hd)
        (g := (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv ≫ (Proj.basicOpen 𝒜 f).ι)
        hcomp (U := Proj.basicOpen 𝒜 f) (V := ⊤) hι_top (by simp)).trans h3.symm
    rw [h2, CommRingCat.comp_apply]
    have h4 : Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv =
        (Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv ≫ (Proj.basicOpenIsoSpec 𝒜 f hf hd).hom.appTop := by
      rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, Scheme.Hom.comp_appTop,
        ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
    have htop_eq : (Proj.basicOpen 𝒜 f).ι.appLE (Proj.basicOpen 𝒜 f) ⊤ (by simp) =
        (Proj.basicOpen 𝒜 f).topIso.inv := by
      simp only [Scheme.Opens.ι, Scheme.Opens.topIso_inv]
      rfl
    rw [htop_eq, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← Category.assoc, h4, Category.assoc, ← Scheme.Hom.comp_appTop,
      Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.comp_id]
  rw [New.PointFn.ofSection_eq ht]
  have hcomp2 : (t ≫ Proj.awayι 𝒜 f hf hd).appLE (Proj.basicOpen 𝒜 f) ⊤ ht =
      (Proj.awayι 𝒜 f hf hd).appLE (Proj.basicOpen 𝒜 f) ⊤ hι_top ≫ t.appTop :=
    (Scheme.Hom.appLE_comp_appLE t (Proj.awayι 𝒜 f hf hd)
      (Proj.basicOpen 𝒜 f) ⊤ ⊤ hι_top (by simp)).symm
  change ((t ≫ Proj.awayι 𝒜 f hf hd).appLE (Proj.basicOpen 𝒜 f) ⊤ ht ≫ (Scheme.ΓSpecIso B).hom)
    (Proj.awayToSection 𝒜 f a) = _
  rw [hcomp2, CommRingCat.comp_apply, CommRingCat.comp_apply, hι]
  rfl

/-- Hyperplane line bundle `𝒪(1)` on `Proj (homogeneousSubmodule T O)` as a `New.LineBundle`. -/
def mvProjHyperplane (O T : Type) [CommRing O] :
    New.LineBundle (Proj (homogeneousSubmodule T O)) T where
  opens i := Proj.basicOpen (homogeneousSubmodule T O) (X i)
  transition i j := New.PointFn.ofSection
    (Proj.awayToSection (homogeneousSubmodule T O) (X i)
      (Away.isLocalizationElem (mem_X O i) (mem_X O j)))
  cover := Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_X T O).le
  regular _ _ := (New.PointFn.isRegularOn_ofSection _).mono inf_le_left
  transition_self i := by
    intro A t ht
    rw [New.PointFn.ofSection_eq ht]
    have h1 : Away.isLocalizationElem (mem_X O i) (mem_X O i) = 1 :=
      HomogeneousLocalization.val_injective _ (by simp [Away.isLocalizationElem])
    rw [h1, map_one, map_one]
  transition_trans i j k A t hi hj _ := by
    have hsec : (Proj (homogeneousSubmodule T O)).presheaf.map
          (homOfLE (inf_le_left : Proj.basicOpen (homogeneousSubmodule T O) (X i) ⊓
            Proj.basicOpen (homogeneousSubmodule T O) (X j) ≤ _)).op
          (Proj.awayToSection (homogeneousSubmodule T O) (X i)
            (Away.isLocalizationElem (mem_X O i) (mem_X O j))) *
        (Proj (homogeneousSubmodule T O)).presheaf.map
          (homOfLE (inf_le_right : Proj.basicOpen (homogeneousSubmodule T O) (X i) ⊓
            Proj.basicOpen (homogeneousSubmodule T O) (X j) ≤ _)).op
          (Proj.awayToSection (homogeneousSubmodule T O) (X j)
            (Away.isLocalizationElem (mem_X O j) (mem_X O k))) =
        (Proj (homogeneousSubmodule T O)).presheaf.map
          (homOfLE (inf_le_left : Proj.basicOpen (homogeneousSubmodule T O) (X i) ⊓
            Proj.basicOpen (homogeneousSubmodule T O) (X j) ≤ _)).op
          (Proj.awayToSection (homogeneousSubmodule T O) (X i)
            (Away.isLocalizationElem (mem_X O i) (mem_X O k))) := by
      refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
      change Localization.mk (X j ^ 1 * X k ^ 1) ⟨X i ^ 1 * X j ^ 1, _⟩ =
        Localization.mk (X k ^ 1) ⟨X i ^ 1, _⟩
      exact Localization.mk_eq_mk_iff.2
        (Localization.r_of_eq (mul_assoc (X i ^ 1) (X j ^ 1) (X k ^ 1)).symm)
    have htij : New.LandsIn t (Proj.basicOpen (homogeneousSubmodule T O) (X i) ⊓
        Proj.basicOpen (homogeneousSubmodule T O) (X j)) := New.landsIn_inf.2 ⟨hi, hj⟩
    rw [← New.PointFn.ofSection_map _ (homOfLE inf_le_left).op htij,
      ← New.PointFn.ofSection_map _ (homOfLE inf_le_right).op htij,
      ← New.PointFn.ofSection_map _ (homOfLE inf_le_left).op htij, ← hsec]
    simp only [New.PointFn.ofSection_eq htij, map_mul]

/-- The invertible twisting sheaf `𝒪(1)` on `Proj (homogeneousSubmodule T O)`. -/
def mvProjTwistingOne (O T : Type) [CommRing O] :
    InvertibleSheaf (Proj (homogeneousSubmodule T O)) :=
  ⟨Proj.twistingSheaf (homogeneousSubmodule T O) 1,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (X : T → MvPolynomial T O)
      (mem_X O) (Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_X T O).le) 1⟩

/-- `lineBundleToClass (mvProjHyperplane O T) = LineBundleClass.mk (mvProjTwistingOne O T)`. -/
theorem lineBundleToClass_mvProjHyperplane (O T : Type) [CommRing O] :
    lineBundleToClass (mvProjHyperplane O T) = LineBundleClass.mk (mvProjTwistingOne O T) := by
  rw [lineBundleToClass, LineBundleClass.mk_eq_mk_iff]
  suffices h : Nonempty (Proj.twistingSheaf (homogeneousSubmodule T O) 1 ≅
      lineBundleToModule (mvProjHyperplane O T)) from ⟨h.some.symm⟩
  refine nonempty_iso_lineBundleToModule_of_trivializations (mvProjHyperplane O T)
    (Proj.twistingSheaf (homogeneousSubmodule T O) 1)
    (fun i ↦ Proj.twistingSheaf.chartIso 1 (X i) (mem_X O i)
      ((mvProjHyperplane O T).opens i) le_rfl)
    fun i j ↦ ?_
  have htrans : lineBundleTransSection (mvProjHyperplane O T) i j =
      (Proj (homogeneousSubmodule T O)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (homogeneousSubmodule T O) (X i)
          (Away.isLocalizationElem (mem_X O i) (mem_X O j))) := by
    refine ofSection_injective_on fun A t ht ↦ ?_
    rw [ofSection_lineBundleTransSection _ i j A t ht]
    erw [New.PointFn.ofSection_map _ _ ht]
    rfl
  have hgen (k : T) : (Proj.twistingSheaf.chartIso 1 (X k) (mem_X O k)
      ((mvProjHyperplane O T).opens k) le_rfl).hom.val.app
        (Opposite.op (Over.mk (𝟙 ((mvProjHyperplane O T).opens k))))
        (1 : Γ(Proj (homogeneousSubmodule T O), (mvProjHyperplane O T).opens k)) =
      Proj.twistingSheaf.chartGenerator 1 (X k) (mem_X O k)
        ((mvProjHyperplane O T).opens k) (le_rfl : (mvProjHyperplane O T).opens k ≤
          Proj.basicOpen (homogeneousSubmodule T O) (X k)) := by
    erw [Proj.twistingSheaf.chartIso_hom_app_apply]
    simp only [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]
    rfl
  rw [hgen j, hgen i, htrans]
  erw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  erw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply]
  have hcoord : (((Proj (homogeneousSubmodule T O)).presheaf.map (homOfLE (inf_le_left :
      (mvProjHyperplane O T).opens i ⊓ (mvProjHyperplane O T).opens j ≤
      (mvProjHyperplane O T).opens i)).op
      (Proj.awayToSection (homogeneousSubmodule T O) (X i)
        (Away.isLocalizationElem (mem_X O i) (mem_X O j)))).val x).val =
      Localization.mk (X (R := O) j ^ 1) ⟨X (R := O) i ^ 1,
        fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
  erw [hcoord, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp only [Submonoid.coe_mul, show (-1 : ℤ).toNat = 0 from rfl,
    show (1 : ℤ).toNat = 1 from rfl, pow_zero, pow_one, mul_one, one_mul]
  exact mul_comm _ _

/-- `mvProjTwistingOne O T` agrees with the pullback of `projSpaceTwistingSheafOne T` along
`(projSpaceProdSpecIsoProjMvPoly O T).inv ≫ Limits.prod.fst`. -/
theorem mvProjTwistingOne_eq_projSpacePullback (O T : Type) [CommRing O] :
    LineBundleClass.mk (mvProjTwistingOne O T) =
      LineBundleClass.mk ((InvertibleSheaf.pullback
        ((projSpaceProdSpecIsoProjMvPoly O T).inv ≫ Limits.prod.fst)).obj
        (projSpaceTwistingSheafOne T)) := by
  rw [LineBundleClass.mk_eq_mk_iff]
  have hsym : projSymImmersionExplicit O T (projSpaceProdSpecIsoProjMvPoly O T).inv =
      polySymProjMap O T := by
    simp [projSymImmersionExplicit]
  obtain ⟨h1⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso O T
    (projSpaceProdSpecIsoProjMvPoly O T).inv
  have h2 : (Scheme.Modules.pullback (polySymProjMap O T)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T →₀ O)) 1) ≅
      (mvProjTwistingOne O T).obj :=
    @asIso _ _ _ _
      (Proj.pullbackTwistingSheafMap (MvPolynomial.symmetricPresentation O T)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (MvPolynomial.symmetricPresentation_surjective O T)) 1)
      (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap
        (MvPolynomial.symmetricPresentation O T) _ 1)
  rw [hsym] at h1
  exact ⟨h2.symm ≪≫ h1⟩

end Lib.HilbertModularForms.Silliman.ConstTerm
