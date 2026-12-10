module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullFiniteCriterion
public import TauCeti.RingTheory.UniversallyJapanese
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Regular

/-!
# Minimal Compactification `M^min` as Normalization of `X_0` in `K(X^lev)`

Carrying `RMBadReductionCusp X π`, defines `rmMinCompact` (`M^min`) as the normalization of `X_0`
in `K(X^lev)`, and proves normality, integrality, finiteness over `X_0`, and properness over `O`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti.AlgebraicGeometry
  TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-- The single open input of `A3`: every point outside `X.U_ab` maps into `rmCuspLocus C0`. -/
def RMBadReductionCusp [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (π : C.scheme ⟶ C0.scheme) : Prop :=
  ∀ z : C.scheme.left, z ∉ X.U_ab → π.left z ∈ rmCuspLocus C0

theorem rmOpenAbelianLocus_eq_preimage_cuspLocusCompl [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hA3 : RMBadReductionCusp X π) :
    X.U_ab = π.left ⁻¹ᵁ rmCuspLocusCompl C0 :=
  le_antisymm (rmOpenAbelianLocus_le_preimage_cuspLocusCompl X hπ)
    fun z hz ↦ by_contra fun hnz ↦ hz (hA3 z hnz)

theorem isFinite_thetaNullProj_of_badReductionCusp [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] [IsNoetherianRing O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hA3 : RMBadReductionCusp X π) :
    IsFinite (π.left.resLE (rmCuspLocusCompl C0) X.U_ab
      (rmOpenAbelianLocus_eq_preimage_cuspLocusCompl X hπ hA3).le) :=
  isFinite_thetaNullProj_on_cuspCompl X hπ (rmOpenAbelianLocus_eq_preimage_cuspLocusCompl X hπ hA3)

/-- Generic-point morphism `Spec K(X^lev) ⟶ X_0` along `π.left`. -/
def rmMinCompactGenMap [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] [Countable O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (π : C.scheme ⟶ C0.scheme) :
    letI : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
    Spec C.scheme.left.functionField ⟶ C0.scheme.left :=
  letI : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  C.scheme.left.fromSpecStalk (genericPoint C.scheme.left) ≫ π.left

/-- Minimal compactification `M^min`: normalization of `X_0` in `K(X^lev)`. -/
def rmMinCompact [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [Countable O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (π : C.scheme ⟶ C0.scheme) : Scheme.{0} :=
  letI : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  letI : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmNullClosure C C0
  letI : IsProper π.left := isProper_thetaNullProjection π
  letI : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  letI : QuasiCompact (rmMinCompactGenMap π) := inferInstance
  letI : QuasiSeparated (rmMinCompactGenMap π) := inferInstance
  (rmMinCompactGenMap π).normalization

/-- Canonical finite normalization morphism `ν : M^min ⟶ X_0`. -/
def rmMinCompactToNull [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [Countable O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (π : C.scheme ⟶ C0.scheme) : rmMinCompact π ⟶ C0.scheme.left :=
  letI : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  letI : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmNullClosure C C0
  letI : IsProper π.left := isProper_thetaNullProjection π
  letI : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  letI : QuasiCompact (rmMinCompactGenMap π) := inferInstance
  letI : QuasiSeparated (rmMinCompactGenMap π) := inferInstance
  (rmMinCompactGenMap π).fromNormalization

theorem isNormalScheme_rmMinCompact [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [Countable O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (π : C.scheme ⟶ C0.scheme) : IsNormalScheme (rmMinCompact π) := by
  let _ : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  let _ : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmNullClosure C C0
  let _ : IsProper π.left := isProper_thetaNullProjection π
  let _ : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  let _ : QuasiCompact (rmMinCompactGenMap π) := inferInstance
  let _ : QuasiSeparated (rmMinCompactGenMap π) := inferInstance
  exact isNormalScheme_normalization_of_field (K := C.scheme.left.functionField)
    (rmMinCompactGenMap π)

theorem isIntegral_rmMinCompact [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [Countable O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (π : C.scheme ⟶ C0.scheme) : AlgebraicGeometry.IsIntegral (rmMinCompact π) := by
  let _ : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  let _ : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmNullClosure C C0
  let _ : IsProper π.left := isProper_thetaNullProjection π
  let _ : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  let _ : QuasiCompact (rmMinCompactGenMap π) := inferInstance
  let _ : QuasiSeparated (rmMinCompactGenMap π) := inferInstance
  change AlgebraicGeometry.IsIntegral (rmMinCompactGenMap π).normalization
  infer_instance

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

theorem isFinite_and_isProper_rmMinCompact [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [Countable O] [IsUniversallyJapanese O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hA3 : RMBadReductionCusp X π) :
    IsFinite (rmMinCompactToNull π) ∧ IsProper (rmMinCompactToNull π ≫ C0.scheme.hom) := by
  let _ : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  let _ : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmNullClosure C C0
  let _ : IsProper π.left := isProper_thetaNullProjection π
  let _ : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  let Z : Unit → Over (Spec (.of O)) := fun _ ↦
    Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O))
  have h_iso : IsIso (Pi.π Z ()).left := by
    have : IsIso (Pi.π Z ()) :=
      ⟨⟨Pi.lift fun _ ↦ 𝟙 (Z ()), Pi.hom_ext _ _ fun u ↦ by cases u; simp, by simp⟩⟩
    infer_instance
  have hC0 : IsProper C0.scheme.hom := by
    rw [← Over.w (C0.proj ())]
    have : IsProper (C0.proj ()).left := by
      change IsProper (C0.incl ≫ Pi.π Z ()).left
      rw [Over.comp_left]
      infer_instance
    exact MorphismProperty.comp_mem @IsProper _ _ this isProjEmbedding_projSpace.isProper
  have h_closure : closure (Set.range π.left) = Set.univ := by
    obtain ⟨π₀, hπ₀, hpt⟩ := exists_thetaNullProjection 0 C C0
    have hproj_cl : IsClosedImmersion (C0.proj ()).left := by
      change IsClosedImmersion (C0.incl.left ≫ (Pi.π Z ()).left)
      infer_instance
    have h_pi_eq : π.left = π₀.left := by
      rw [← cancel_mono (C0.proj ()).left, ← Over.comp_left, ← Over.comp_left, hπ, hπ₀]
    rw [h_pi_eq]
    refine Set.eq_univ_of_subset (closure_mono ?_) C0.isSeparatingFamily.2.closure_range
    rintro _ ⟨τ, rfl⟩
    let pt : (Over.mk (Spec.map (CommRingCat.ofHom ιO))).left := IsLocalRing.closedPoint ℂ
    refine ⟨(C.point τ).left pt, ?_⟩
    have h_comp := congrArg (fun m ↦ m.left pt) (hpt τ)
    rwa [Over.comp_left, Scheme.Hom.comp_apply] at h_comp
  have h_gen : π.left (genericPoint C.scheme.left) = genericPoint C0.scheme.left := by
    apply ((genericPoint_spec C0.scheme.left).eq _).symm
    rw [isGenericPoint_def, ← Set.univ_subset_iff, ← h_closure]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure {genericPoint C.scheme.left} := by
      rw [genericPoint_spec C.scheme.left]; exact Set.mem_univ _
    simpa [Set.image_singleton] using image_closure_subset_closure_image π.left.continuous ⟨x, hx, rfl⟩
  let φ : C0.scheme.left.functionField ⟶ C.scheme.left.functionField :=
    C0.scheme.left.presheaf.stalkSpecializes (specializes_of_eq h_gen) ≫
      π.left.stalkMap (genericPoint C.scheme.left)
  have h_gen_eq :
      Spec.map φ ≫ C0.scheme.left.fromSpecStalk (genericPoint C0.scheme.left) =
        rmMinCompactGenMap π := by
    dsimp [rmMinCompactGenMap, φ]
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have h_eq := rmOpenAbelianLocus_eq_preimage_cuspLocusCompl X hπ hA3
  have h_fin_res := isFinite_thetaNullProj_of_badReductionCusp X hπ hA3
  let g := π.left.resLE (rmCuspLocusCompl C0) X.U_ab h_eq.le
  let x₀ : X.U_ab.toScheme := X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)
  obtain ⟨W, hW, hv₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : (rmCuspLocusCompl C0).toScheme.Opens)) (Set.mem_univ (g x₀))
  let W₀ : C0.scheme.left.Opens := (rmCuspLocusCompl C0).ι ''ᵁ W
  let U₀ : C.scheme.left.Opens := X.U_ab.ι ''ᵁ (g ⁻¹ᵁ W)
  have hW₀ : IsAffineOpen W₀ := hW.image_of_isOpenImmersion (rmCuspLocusCompl C0).ι
  have hU₀ : IsAffineOpen U₀ := (hW.preimage g).image_of_isOpenImmersion X.U_ab.ι
  have _ : Nonempty W₀ := ⟨⟨(rmCuspLocusCompl C0).ι (g x₀), ⟨g x₀, hv₀, rfl⟩⟩⟩
  have _ : Nonempty U₀ := ⟨⟨X.U_ab.ι x₀, ⟨x₀, hv₀, rfl⟩⟩⟩
  have h_res : g ≫ (rmCuspLocusCompl C0).ι = X.U_ab.ι ≫ π.left :=
    Scheme.Hom.resLE_comp_ι π.left h_eq.le
  have h_sub : U₀ ≤ π.left ⁻¹ᵁ W₀ := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨g u, hu, ?_⟩
    have hpt := congrArg (fun m : X.U_ab.toScheme ⟶ C0.scheme.left ↦ m u) h_res
    simpa [Scheme.Hom.comp_apply] using hpt
  have h_app : π.left.appLE W₀ U₀ h_sub =
      ((rmCuspLocusCompl C0).ι.appIso W).hom ≫ g.app W ≫ (X.U_ab.ι.appIso (g ⁻¹ᵁ W)).inv := by
    rw [← cancel_mono (X.U_ab.ι.appIso (g ⁻¹ᵁ W)).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom',
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE, Scheme.Hom.appLE, Scheme.Hom.congr_app h_res.symm W₀, Category.assoc,
      ← Functor.map_comp, ← op_comp]
    rfl
  let : Algebra Γ(C0.scheme.left, W₀) Γ(C.scheme.left, U₀) :=
    (π.left.appLE W₀ U₀ h_sub).hom.toAlgebra
  have h_fin_ring : (π.left.appLE W₀ U₀ h_sub).hom.Finite := by
    rw [h_app, CommRingCat.hom_comp, CommRingCat.hom_comp]
    refine RingHom.Finite.comp ?_
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso ((rmCuspLocusCompl C0).ι.appIso W).hom).2)
    exact RingHom.Finite.comp
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (X.U_ab.ι.appIso (g ⁻¹ᵁ W)).inv).2)
      (g.finite_app W hW)
  have _ : Module.Finite Γ(C0.scheme.left, W₀) Γ(C.scheme.left, U₀) :=
    RingHom.finite_algebraMap.mp h_fin_ring
  let : Algebra C0.scheme.left.functionField C.scheme.left.functionField := φ.hom.toAlgebra
  let : Algebra Γ(C0.scheme.left, W₀) C.scheme.left.functionField :=
    (π.left.appLE W₀ U₀ h_sub ≫ C.scheme.left.germToFunctionField U₀).hom.toAlgebra
  have _ : IsScalarTower Γ(C0.scheme.left, W₀) Γ(C.scheme.left, U₀) C.scheme.left.functionField :=
    .of_algebraMap_eq' rfl
  have _ : IsScalarTower Γ(C0.scheme.left, W₀) C0.scheme.left.functionField
      C.scheme.left.functionField := by
    refine .of_algebraMap_eq' ?_
    have h_germ : π.left.appLE W₀ U₀ h_sub ≫ C.scheme.left.germToFunctionField U₀ =
        C0.scheme.left.germToFunctionField W₀ ≫ φ := by
      simp only [Scheme.germToFunctionField, Scheme.Hom.appLE, φ, Category.assoc]
      rw [C.scheme.left.presheaf.germ_res, TopCat.Presheaf.germ_stalkSpecializes_assoc,
        Scheme.Hom.germ_stalkMap]
    simpa [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp] using
      congrArg CommRingCat.Hom.hom h_germ
  have _ := functionField_isFractionRing_of_isAffineOpen C0.scheme.left W₀ hW₀
  have _ := functionField_isFractionRing_of_isAffineOpen C.scheme.left U₀ hU₀
  have _ : FiniteDimensional C0.scheme.left.functionField C.scheme.left.functionField :=
    finiteDimensional_of_fractionRing Γ(C0.scheme.left, W₀) Γ(C.scheme.left, U₀)
      C0.scheme.left.functionField C.scheme.left.functionField
  have _ : LocallyOfFiniteType C0.scheme.hom := inferInstance
  have h_fin_gen : IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap C0.scheme.left.functionField C.scheme.left.functionField)) ≫
      C0.scheme.left.fromSpecStalk (genericPoint C0.scheme.left)).fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType C0.scheme.hom C.scheme.left.functionField
  have h_fin_null : IsFinite (rmMinCompactToNull π) := by
    have h_congr : ∀ {X' Y' : Scheme.{0}} {f₁ f₂ : X' ⟶ Y'}
        [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂],
        f₁ = f₂ → IsFinite f₁.fromNormalization → IsFinite f₂.fromNormalization := by
      rintro X' Y' f₁ f₂ _ _ _ _ rfl h; exact h
    exact h_congr h_gen_eq h_fin_gen
  exact ⟨h_fin_null, MorphismProperty.comp_mem @IsProper _ _ inferInstance hC0⟩

end Lib.HilbertModularForms.Geometry.Engine
