module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.UniversallyJapanese
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.LineBundle.FinitePullback
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Regular

/-!
# Abstract Minimal Compactification Data `MinCompactData`

Abstracts the minimal compactification construction `M^min` and its finiteness/properness package
from `RMMinCompactDef`, `RMThetaNullFiniteCriterion`, and `RMMinCompactCodimTwo` into a single
reusable structure `MinCompactData O ιO`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Over TauCeti.AlgebraicGeometry TauCeti.Ring
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Abstract data package for constructing a minimal compactification `M^min` over `Spec O`
by normalizing `X_lo` in the function field of `X_up`. -/
structure MinCompactData (O : Type) [CommRing O] (ιO : O →+* ℂ) : Type 1 where
  T' : Type
  [finT' : Finite T']
  X_up : Over (Spec (CommRingCat.of O))
  X_lo : Over (Spec (CommRingCat.of O))
  π : X_up ⟶ X_lo
  i_lo : X_lo ⟶ Over.mk (Limits.prod.snd : New.ProjSpace T' ⨯ Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O))
  [closed_i_lo : IsClosedImmersion i_lo.left]
  U : X_up.left.Opens
  C_fin : Set X_lo.left
  isClosed_C_fin : IsClosed C_fin
  [integral_up : AlgebraicGeometry.IsIntegral X_up.left]
  [integral_lo : AlgebraicGeometry.IsIntegral X_lo.left]
  [proper_up : IsProper X_up.hom]
  [proper_lo : IsProper X_lo.hom]
  [proper_π : IsProper π.left]
  dominant_π : IsDominant π.left
  ηU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme
  ηU_over : ηU ≫ U.ι ≫ X_up.hom = Spec.map (CommRingCat.ofHom ιO)
  isAmple_pullback :
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (U.ι ≫ π.left)
      (lineBundleToClass (((New.ProjSpace.hyperplaneBundle T').pull Limits.prod.fst).pull i_lo.left))).IsAmple
  U_le_preimage_compl : U ≤ π.left ⁻¹ᵁ ⟨C_finᶜ, isClosed_C_fin.isOpen_compl⟩
  finite_closed_cover : ∀ y ∈ C_fin,
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ New.ProjSpace T' ⨯ Spec (CommRingCat.of O)),
      IsClosedImmersion ι ∧ IsFinite (ι ≫ Limits.prod.snd) ∧ i_lo.left y ∈ Set.range ι

attribute [instance] MinCompactData.finT' MinCompactData.closed_i_lo MinCompactData.integral_up
  MinCompactData.integral_lo MinCompactData.proper_up MinCompactData.proper_lo
  MinCompactData.proper_π

variable {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-- Open complement `X_lo \ C_fin` in `D.X_lo.left`. -/
def MinCompactData.C_finCompl (D : MinCompactData O ιO) : D.X_lo.left.Opens :=
  ⟨D.C_finᶜ, D.isClosed_C_fin.isOpen_compl⟩

/-- Every point outside `D.U` maps under `D.π.left` into `D.C_fin`. -/
def MinCompactData.BadReductionCusp (D : MinCompactData O ιO) : Prop :=
  ∀ z : D.X_up.left, z ∉ D.U → D.π.left z ∈ D.C_fin

theorem MinCompactData.U_eq_preimage_compl (D : MinCompactData O ιO)
    (hA3 : D.BadReductionCusp) : D.U = D.π.left ⁻¹ᵁ D.C_finCompl :=
  le_antisymm D.U_le_preimage_compl fun z hz ↦ by_contra fun hnz ↦ hz (hA3 z hnz)

theorem MinCompactData.isProper_resLE (D : MinCompactData O ιO) (hA3 : D.BadReductionCusp) :
    IsProper (D.π.left.resLE D.C_finCompl D.U (D.U_eq_preimage_compl hA3).le) :=
  (D.π.left.resLE_congr (D.U_eq_preimage_compl hA3).le rfl (D.U_eq_preimage_compl hA3)
    (@IsProper)).mpr (by rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance)

theorem MinCompactData.isFinite_resLE (D : MinCompactData O ιO) (hA3 : D.BadReductionCusp) :
    IsFinite (D.π.left.resLE D.C_finCompl D.U (D.U_eq_preimage_compl hA3).le) := by
  have : IsProper (D.π.left.resLE D.C_finCompl D.U (D.U_eq_preimage_compl hA3).le) :=
    D.isProper_resLE hA3
  have h_ample :
      (LineBundleClass.pullback
        (D.π.left.resLE D.C_finCompl D.U (D.U_eq_preimage_compl hA3).le)
        (LineBundleClass.pullback D.C_finCompl.ι
          (lineBundleToClass (((New.ProjSpace.hyperplaneBundle D.T').pull Limits.prod.fst).pull
            D.i_lo.left)))).IsAmple := by
    rw [LineBundleClass.pullback_comp, Scheme.Hom.resLE_comp_ι]
    exact D.isAmple_pullback
  exact Scheme.Hom.isFinite_of_isAmple_pullback _ h_ample

/-- Generic-point morphism `Spec K(X_up) ⟶ X_lo` along `D.π.left`. -/
def MinCompactData.genMap (D : MinCompactData O ιO) :
    Spec D.X_up.left.functionField ⟶ D.X_lo.left :=
  D.X_up.left.fromSpecStalk (genericPoint D.X_up.left) ≫ D.π.left

/-- Minimal compactification `M^min`: normalization of `X_lo` in `K(X_up)`. -/
def MinCompactData.minCompact [IsNoetherianRing O] (D : MinCompactData O ιO) : Scheme.{0} :=
  letI : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  letI : QuasiCompact D.genMap := inferInstance
  letI : QuasiSeparated D.genMap := inferInstance
  D.genMap.normalization

/-- Canonical normalization morphism `toLo : M^min ⟶ X_lo`. -/
def MinCompactData.toLo [IsNoetherianRing O] (D : MinCompactData O ιO) :
    D.minCompact ⟶ D.X_lo.left :=
  letI : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  letI : QuasiCompact D.genMap := inferInstance
  letI : QuasiSeparated D.genMap := inferInstance
  D.genMap.fromNormalization

theorem MinCompactData.isNormalScheme_minCompact [IsNoetherianRing O]
    (D : MinCompactData O ιO) : IsNormalScheme D.minCompact := by
  let _ : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  let _ : QuasiCompact D.genMap := inferInstance
  let _ : QuasiSeparated D.genMap := inferInstance
  exact isNormalScheme_normalization_of_field (K := D.X_up.left.functionField) D.genMap

theorem MinCompactData.isIntegral_minCompact [IsNoetherianRing O]
    (D : MinCompactData O ιO) : AlgebraicGeometry.IsIntegral D.minCompact := by
  let _ : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  let _ : QuasiCompact D.genMap := inferInstance
  let _ : QuasiSeparated D.genMap := inferInstance
  change AlgebraicGeometry.IsIntegral D.genMap.normalization
  infer_instance

theorem MinCompactData.isDominant_toLo [IsNoetherianRing O]
    (D : MinCompactData O ιO) : IsDominant D.toLo := by
  let _ : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  have _ : IsDominant D.π.left := D.dominant_π
  have _ : IsDominant (D.X_up.left.fromSpecStalk (genericPoint D.X_up.left)) :=
    isDominant_fromSpecStalk_genericPoint
  have _ : IsDominant D.genMap := (IsDominant.comp_iff _ _).mpr inferInstance
  let _ : QuasiCompact D.genMap := inferInstance
  let _ : QuasiSeparated D.genMap := inferInstance
  exact Scheme.Hom.isDominant_fromNormalization D.genMap

private lemma finiteDimensional_of_fractionRing (R S K L : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] [Field K] [Field L] [Algebra R K] [Algebra S L]
    [IsFractionRing S L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [IsScalarTower R S L] : FiniteDimensional K L := by
  obtain ⟨t, ht⟩ := Module.finite_def.mp ‹Module.Finite R S›
  set A := Algebra.adjoin K (Set.range (algebraMap S L))
  have hfg : A.toSubmodule.FG := by
    suffices A.toSubmodule = Submodule.span K (algebraMap S L '' t) from
      this ▸ Submodule.fg_span (t.finite_toSet.image _)
    refine le_antisymm ((Algebra.adjoin_toSubmodule_le K).mpr ?_)
      (Submodule.span_le.mpr ((Set.image_subset_range _ _).trans Algebra.subset_adjoin))
    rw [← MonoidHom.coe_mrange, Submonoid.closure_eq]
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_subset_span R K _
      (Submodule.map_mem_span_algebraMap_image x _ (ht ▸ Submodule.mem_top))
  have htop : A = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have hb : algebraMap S L b ∈ A := Algebra.subset_adjoin ⟨b, rfl⟩
    rw [div_eq_mul_inv]
    exact A.mul_mem (Algebra.subset_adjoin ⟨a, rfl⟩) <| Algebra.adjoin_le
      (Set.singleton_subset_iff.mpr hb) (IsIntegral.of_mem_of_fg A hfg _ hb).inv_mem_adjoin
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact Module.finite_def.mpr hfg

theorem MinCompactData.isFinite_and_isProper_minCompact [IsNoetherianRing O]
    [IsUniversallyJapanese O] (D : MinCompactData O ιO) (hA3 : D.BadReductionCusp) :
    IsFinite D.toLo ∧ IsProper (D.toLo ≫ D.X_lo.hom) := by
  let _ : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  have _ : IsDominant D.π.left := D.dominant_π
  have h_gen : D.π.left (genericPoint D.X_up.left) = genericPoint D.X_lo.left :=
    D.π.left.genericPoint_eq_of_isDominant
  let φ : D.X_lo.left.functionField ⟶ D.X_up.left.functionField :=
    D.X_lo.left.presheaf.stalkSpecializes (specializes_of_eq h_gen) ≫
      D.π.left.stalkMap (genericPoint D.X_up.left)
  have h_gen_eq :
      Spec.map φ ≫ D.X_lo.left.fromSpecStalk (genericPoint D.X_lo.left) = D.genMap := by
    dsimp [MinCompactData.genMap, φ]
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have h_eq := D.U_eq_preimage_compl hA3
  have h_fin_res := D.isFinite_resLE hA3
  let g := D.π.left.resLE D.C_finCompl D.U h_eq.le
  let x₀ : D.U.toScheme := D.ηU (IsLocalRing.closedPoint ℂ)
  obtain ⟨W, hW, hv₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : D.C_finCompl.toScheme.Opens)) (Set.mem_univ (g x₀))
  let W₀ : D.X_lo.left.Opens := D.C_finCompl.ι ''ᵁ W
  let U₀ : D.X_up.left.Opens := D.U.ι ''ᵁ (g ⁻¹ᵁ W)
  have hW₀ : IsAffineOpen W₀ := hW.image_of_isOpenImmersion D.C_finCompl.ι
  have hU₀ : IsAffineOpen U₀ := (hW.preimage g).image_of_isOpenImmersion D.U.ι
  have _ : Nonempty W₀ := ⟨⟨D.C_finCompl.ι (g x₀), ⟨g x₀, hv₀, rfl⟩⟩⟩
  have _ : Nonempty U₀ := ⟨⟨D.U.ι x₀, ⟨x₀, hv₀, rfl⟩⟩⟩
  have h_res : g ≫ D.C_finCompl.ι = D.U.ι ≫ D.π.left :=
    Scheme.Hom.resLE_comp_ι D.π.left h_eq.le
  have h_sub : U₀ ≤ D.π.left ⁻¹ᵁ W₀ := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨g u, hu, ?_⟩
    have hpt := congrArg (fun m : D.U.toScheme ⟶ D.X_lo.left ↦ m u) h_res
    simpa [Scheme.Hom.comp_apply] using hpt
  have h_app : D.π.left.appLE W₀ U₀ h_sub =
      (D.C_finCompl.ι.appIso W).hom ≫ g.app W ≫ (D.U.ι.appIso (g ⁻¹ᵁ W)).inv := by
    rw [← cancel_mono (D.U.ι.appIso (g ⁻¹ᵁ W)).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom',
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE, Scheme.Hom.appLE, Scheme.Hom.congr_app h_res.symm W₀, Category.assoc,
      ← Functor.map_comp, ← op_comp]
    rfl
  let : Algebra Γ(D.X_lo.left, W₀) Γ(D.X_up.left, U₀) :=
    (D.π.left.appLE W₀ U₀ h_sub).hom.toAlgebra
  have h_fin_ring : (D.π.left.appLE W₀ U₀ h_sub).hom.Finite := by
    rw [h_app, CommRingCat.hom_comp, CommRingCat.hom_comp]
    refine RingHom.Finite.comp ?_
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (D.C_finCompl.ι.appIso W).hom).2)
    exact RingHom.Finite.comp
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (D.U.ι.appIso (g ⁻¹ᵁ W)).inv).2)
      (g.finite_app W hW)
  have _ : Module.Finite Γ(D.X_lo.left, W₀) Γ(D.X_up.left, U₀) :=
    RingHom.finite_algebraMap.mp h_fin_ring
  let : Algebra D.X_lo.left.functionField D.X_up.left.functionField := φ.hom.toAlgebra
  let : Algebra Γ(D.X_lo.left, W₀) D.X_up.left.functionField :=
    (D.π.left.appLE W₀ U₀ h_sub ≫ D.X_up.left.germToFunctionField U₀).hom.toAlgebra
  have _ : IsScalarTower Γ(D.X_lo.left, W₀) Γ(D.X_up.left, U₀) D.X_up.left.functionField :=
    .of_algebraMap_eq' rfl
  have _ : IsScalarTower Γ(D.X_lo.left, W₀) D.X_lo.left.functionField
      D.X_up.left.functionField := by
    refine .of_algebraMap_eq' ?_
    have h_germ : D.π.left.appLE W₀ U₀ h_sub ≫ D.X_up.left.germToFunctionField U₀ =
        D.X_lo.left.germToFunctionField W₀ ≫ φ := by
      simp only [Scheme.germToFunctionField, Scheme.Hom.appLE, φ, Category.assoc]
      rw [D.X_up.left.presheaf.germ_res, TopCat.Presheaf.germ_stalkSpecializes_assoc,
        Scheme.Hom.germ_stalkMap]
    simpa [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp] using
      congrArg CommRingCat.Hom.hom h_germ
  have _ := functionField_isFractionRing_of_isAffineOpen D.X_lo.left W₀ hW₀
  have _ := functionField_isFractionRing_of_isAffineOpen D.X_up.left U₀ hU₀
  have _ : FiniteDimensional D.X_lo.left.functionField D.X_up.left.functionField :=
    finiteDimensional_of_fractionRing Γ(D.X_lo.left, W₀) Γ(D.X_up.left, U₀)
      D.X_lo.left.functionField D.X_up.left.functionField
  have _ : LocallyOfFiniteType D.X_lo.hom := inferInstance
  have h_fin_gen : IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap D.X_lo.left.functionField D.X_up.left.functionField)) ≫
      D.X_lo.left.fromSpecStalk (genericPoint D.X_lo.left)).fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType D.X_lo.hom D.X_up.left.functionField
  have h_fin_lo : IsFinite D.toLo := by
    have h_congr : ∀ {X' Y' : Scheme.{0}} {f₁ f₂ : X' ⟶ Y'}
        [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂],
        f₁ = f₂ → IsFinite f₁.fromNormalization → IsFinite f₂.fromNormalization := by
      rintro X' Y' f₁ f₂ _ _ _ _ rfl h; exact h
    exact h_congr h_gen_eq h_fin_gen
  exact ⟨h_fin_lo, MorphismProperty.comp_mem @IsProper _ _ inferInstance D.proper_lo⟩

end Lib.HilbertModularForms.Geometry.Engine
