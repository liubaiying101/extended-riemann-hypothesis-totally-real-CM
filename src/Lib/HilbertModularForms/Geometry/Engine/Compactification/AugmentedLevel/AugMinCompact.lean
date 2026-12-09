module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugClosures
public import Lib.HilbertModularForms.Geometry.Engine.MinCompactDataProps
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspFiberFiniteness
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullAmple
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullFiniteCriterion
import Lib.HilbertModularForms.Geometry.Engine.RMCuspCharFinite
import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactKrullAux
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Instantiations of `MinCompactData` at `(C, C0)` and `(C_aug, C0_aug)`

Instantiates `MinCompactData O ιO` at:
1. the original pair `(C, C0)` (`rmMinCompactData`);
2. the augmented graph pair `(C_aug, C0)` (`rmAugMinCompactData`), yielding `rmMinCompactAug`,
   `rmMinCompactAugToNull`, normality, integrality, finiteness/properness under
   `RMBadReductionCuspAug`, open immersion `X.U_ab ↪ rmMinCompactAug` for normal `X.U_ab`,
   generic-fibre Krull dimension `≥ 2`, and boundary codimension `≥ 2` (`2 ≤ Order.coheight x`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
open TauCeti.AlgebraicGeometry TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-! ### 1. Backward-compatibility `MinCompactData` at `(C, C0)` -/

/-- `MinCompactData O ιO` packaged for the original pair `(C, C0, π)`. -/
def rmMinCompactData [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [Countable O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0) :
    MinCompactData O ιO :=
  let Z : Unit → Over (Spec (CommRingCat.of O)) := fun _ ↦
    Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O))
  let u : ∏ᶜ Z ⟶ Z () := Pi.π Z ()
  have hu : IsIso u :=
    ⟨⟨Pi.lift fun _ ↦ 𝟙 (Z ()), Pi.hom_ext _ _ fun _ ↦ by simp [u], by simp [u]⟩⟩
  have hcl : IsClosedImmersion (C0.proj ()).left := by
    change IsClosedImmersion (C0.incl.left ≫ u.left); infer_instance
  have hC0 : IsProper C0.scheme.hom := by
    rw [← (C0.proj ()).w]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance isProjEmbedding_projSpace.isProper
  have hdom : IsDominant π.left := by
    have hpt (τ : HilbertHalfSpace F) : (C.point τ).left ≫ π.left = (C0.point τ).left := by
      rw [← cancel_mono (C0.proj ()).left, Category.assoc, ← Over.comp_left, hπ,
        ← Over.comp_left, C.point_comp_proj, ← Over.comp_left, C0.point_comp_proj]
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
      C0.isSeparatingFamily.2.closure_range)⟩
    rintro _ ⟨τ, rfl⟩
    let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
    exact ⟨(C.point τ).left pt, by simpa [Scheme.Hom.comp_apply] using congrArg (· pt) (hpt τ)⟩
  { T' := RMLevelIndex P e (r * r * n)
    X_up := C.scheme
    X_lo := C0.scheme
    π := π
    i_lo := C0.proj ()
    closed_i_lo := hcl
    U := X.U_ab
    C_fin := rmCuspLocus C0
    isClosed_C_fin := isClosed_rmCuspLocus C0
    integral_up := isIntegral_rmLevelClosure C
    integral_lo := isIntegral_rmNullClosure C C0
    proper_up := (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).1
    proper_lo := hC0
    proper_π := isProper_thetaNullProjection π
    dominant_π := hdom
    ηU := X.ηU X.τ₀
    ηU_over := by rw [← Category.assoc, X.ηU_eq, (C.point X.τ₀).w]; rfl
    isAmple_pullback := isAmple_pullback_thetaNullProj X hπ
    U_le_preimage_compl := rmOpenAbelianLocus_le_preimage_cuspLocusCompl X hπ
    finite_closed_cover := fun y hy ↦ by
      have hy' : (C0.proj ()).left y ∈ rmCuspCharLocus O (RMLevelIndex P e (r * r * n)) := hy
      simp only [rmCuspCharLocus, Set.mem_iUnion] at hy'
      obtain ⟨H, _, a, ha⟩ := hy'
      obtain ⟨ι, hι_cl, hι_fin, hι_rng⟩ := exists_finite_closedImmersion_cuspChar O H a
      exact ⟨_, ι, hι_cl, hι_fin, hι_rng.symm.subset ha⟩ }

/-! ### 2. Augmented `MinCompactData` at `(C_aug, C0_aug)` -/

/-- `MinCompactData O ιO` packaged for the augmented graph pair `(C_aug, C0)`. -/
def rmAugMinCompactData [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] [IsNoetherianRing O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    MinCompactData O ιO where
  T' := RMLevelIndex P e (r * r * n) ⊕ Unit
  X_up := C_aug.scheme
  X_lo := C0.scheme
  π := rmAugProjNull C_aug
  i_lo := C0.proj ()
  closed_i_lo := isClosedImmersion_rmAugNullClosure_proj C0
  U := rmAugOpenAbelianLocus X C_aug
  C_fin := rmAugCuspLocus C0
  isClosed_C_fin := isClosed_rmAugCuspLocus C0
  integral_up := isIntegral_rmAugLevelClosure X C_aug
  integral_lo := isIntegral_rmAugNullClosure X C_aug
  proper_up := isProper_rmAugLevelClosure C_aug
  proper_lo := isProper_rmAugNullClosure C0
  proper_π := isProper_rmAugProjNull C_aug
  dominant_π := isDominant_rmAugProjNull C_aug
  ηU := rmAugEtaU X C_aug X.τ₀
  ηU_over := by rw [← Category.assoc, rmAugEtaU_comp_ι, (C_aug.point X.τ₀).w]; rfl
  isAmple_pullback := isAmple_pullback_rmAugProjNull X C_aug
  U_le_preimage_compl := rmAugOpenAbelianLocus_le_preimage_cuspLocusCompl X C_aug
  finite_closed_cover := fun _ hy ↦
    exists_finite_closedImmersion_rmAugCuspCharLocus O (RMLevelIndex P e (r * r * n)) hy

/-- The augmented `A3` target: every point outside `U_aug` maps into `rmAugCuspLocus C0`. -/
def RMBadReductionCuspAug [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Prop :=
  ∀ z : C_aug.scheme.left, z ∉ rmAugOpenAbelianLocus X C_aug →
    (rmAugProjNull C_aug).left z ∈ rmAugCuspLocus C0

/-- Augmented minimal compactification `M^min_aug`: normalization of `C0` in `K(C_aug)`. -/
def rmMinCompactAug [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] [IsNoetherianRing O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Scheme.{0} :=
  (rmAugMinCompactData X C_aug).minCompact

/-- Canonical normalization morphism `ν_aug : M^min_aug ⟶ C0.scheme.left`. -/
def rmMinCompactAugToNull [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] [IsNoetherianRing O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    rmMinCompactAug X C_aug ⟶ C0.scheme.left :=
  (rmAugMinCompactData X C_aug).toLo

theorem isNormalScheme_rmMinCompactAug [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] [IsNoetherianRing O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    IsNormalScheme (rmMinCompactAug X C_aug) :=
  (rmAugMinCompactData X C_aug).isNormalScheme_minCompact

theorem isIntegral_rmMinCompactAug [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] [IsNoetherianRing O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    AlgebraicGeometry.IsIntegral (rmMinCompactAug X C_aug) :=
  (rmAugMinCompactData X C_aug).isIntegral_minCompact

theorem isFinite_and_isProper_rmMinCompactAug [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [IsUniversallyJapanese O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) :
    IsFinite (rmMinCompactAugToNull X C_aug) ∧
      IsProper (rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom) :=
  (rmAugMinCompactData X C_aug).isFinite_and_isProper_minCompact hA3

private lemma augOpenAbelianIso_inv_comp_projNull
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    (rmAugOpenAbelianIso X C_aug).inv ≫
        (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left =
      rmAugNullMapToC0 X C0 := by
  have h_fac : (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι =
      rmAugGraphSection X C_aug := IsOpenImmersion.lift_fac _ _ _
  rw [← Category.assoc, h_fac, rmAugGraphSection_comp_projNull]

section FiniteToAbelian
variable [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  [IsNoetherianRing O] [IsUniversallyJapanese O] {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
  (C_aug : RMAugLevelClosure C C0)

/-- Canonical finite morphism `ν_aug⁻¹(rmAugCuspLocusCompl C0) ⟶ X.U_ab` over `C0`. -/
def finiteToAbelianOfRmMinCompactAug (hA3 : RMBadReductionCuspAug X C_aug) :
    (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).toScheme ⟶ X.U_ab.toScheme :=
  let p₀ : (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).toScheme ⟶
      (rmAugOpenAbelianLocus X C_aug).toScheme := (rmAugMinCompactData X C_aug).finiteToU hA3
  p₀ ≫ (rmAugOpenAbelianIso X C_aug).hom

theorem isFinite_finiteToAbelianOfRmMinCompactAug (hA3 : RMBadReductionCuspAug X C_aug) :
    IsFinite (finiteToAbelianOfRmMinCompactAug X C_aug hA3) :=
  have he_fin : IsFinite (rmAugOpenAbelianIso X C_aug).hom := inferInstance
  MorphismProperty.comp_mem @IsFinite ((rmAugMinCompactData X C_aug).finiteToU hA3)
    (rmAugOpenAbelianIso X C_aug).hom ((rmAugMinCompactData X C_aug).finiteToU_spec hA3).1 he_fin

theorem finiteToAbelianOfRmMinCompactAug_comp (hA3 : RMBadReductionCuspAug X C_aug) :
    finiteToAbelianOfRmMinCompactAug X C_aug hA3 ≫ rmAugNullMapToC0 X C0 =
      (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).ι ≫ rmMinCompactAugToNull X C_aug := by
  let p₀ : (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).toScheme ⟶
      (rmAugOpenAbelianLocus X C_aug).toScheme := (rmAugMinCompactData X C_aug).finiteToU hA3
  have hp₀ : p₀ ≫ (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left =
      (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).ι ≫ rmMinCompactAugToNull X C_aug :=
    ((rmAugMinCompactData X C_aug).finiteToU_spec hA3).2.1
  have h_comm : (rmAugOpenAbelianIso X C_aug).hom ≫ rmAugNullMapToC0 X C0 =
      (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left := by
    rw [← augOpenAbelianIso_inv_comp_projNull X C_aug, Iso.hom_inv_id_assoc]
  change (p₀ ≫ (rmAugOpenAbelianIso X C_aug).hom) ≫ rmAugNullMapToC0 X C0 = _
  rw [Category.assoc, h_comm, hp₀]

theorem isIso_finiteToAbelianOfRmMinCompactAug (hA3 : RMBadReductionCuspAug X C_aug)
    (hN : IsNormalScheme X.U_ab.toScheme) :
    IsIso (finiteToAbelianOfRmMinCompactAug X C_aug hA3) := by
  have : IsOpenImmersion (rmAugOpenAbelianIso X C_aug).hom := IsOpenImmersion.of_isIso _
  have hN' : IsNormalScheme (rmAugOpenAbelianLocus X C_aug).toScheme :=
    IsNormalScheme.of_isOpenImmersion (rmAugOpenAbelianIso X C_aug).hom
  let p₀ : (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).toScheme ⟶
      (rmAugOpenAbelianLocus X C_aug).toScheme := (rmAugMinCompactData X C_aug).finiteToU hA3
  have : IsIso p₀ := ((rmAugMinCompactData X C_aug).finiteToU_spec hA3).2.2.1 hN'
  change IsIso (p₀ ≫ (rmAugOpenAbelianIso X C_aug).hom)
  exact IsIso.comp_isIso

theorem finiteToAbelianOfRmMinCompactAug_comp_graphSection (hA3 : RMBadReductionCuspAug X C_aug)
    (g : letI : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
      Spec C_aug.scheme.left.functionField ⟶
      (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).toScheme)
    (hg : haveI : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
      letI : IsLocallyNoetherian C_aug.scheme.left := LocallyOfFiniteType.isLocallyNoetherian C_aug.scheme.hom
      letI : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
      letI : QuasiCompact (rmAugMinCompactData X C_aug).genMap := inferInstance
      letI : QuasiSeparated (rmAugMinCompactData X C_aug).genMap := inferInstance
      g ≫ (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).ι =
        (rmAugMinCompactData X C_aug).genMap.toNormalization) :
    letI : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
    g ≫ finiteToAbelianOfRmMinCompactAug X C_aug hA3 ≫ rmAugGraphSection X C_aug =
      C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left) := by
  let _ : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  let p₀ : (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).toScheme ⟶
      (rmAugOpenAbelianLocus X C_aug).toScheme := (rmAugMinCompactData X C_aug).finiteToU hA3
  have h_fac : (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι =
      rmAugGraphSection X C_aug := IsOpenImmersion.lift_fac _ _ _
  have hgen : g ≫ p₀ = (rmAugMinCompactData X C_aug).genU :=
    ((rmAugMinCompactData X C_aug).finiteToU_spec hA3).2.2.2 g hg
  have hgenU : (rmAugMinCompactData X C_aug).genU ≫ (rmAugOpenAbelianLocus X C_aug).ι =
      C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left) :=
    (rmAugMinCompactData X C_aug).genU_comp_ι
  calc g ≫ finiteToAbelianOfRmMinCompactAug X C_aug hA3 ≫ rmAugGraphSection X C_aug
      = (g ≫ p₀) ≫ ((rmAugOpenAbelianIso X C_aug).hom ≫ (rmAugOpenAbelianIso X C_aug).inv) ≫
          (rmAugOpenAbelianLocus X C_aug).ι := by
          change g ≫ (p₀ ≫ (rmAugOpenAbelianIso X C_aug).hom) ≫ _ = _
          rw [← h_fac, Category.assoc, Category.assoc, Category.assoc]
    _ = C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left) := by
          rw [Iso.hom_inv_id, Category.id_comp, hgen]; exact hgenU

/-- Over `rmAugCuspLocusCompl C0`, `ν_aug⁻¹(V)` maps finitely onto `X.U_ab` compatibly with
`rmAugNullMapToC0`, and is isomorphic to `X.U_ab` whenever `X.U_ab.toScheme` is normal. -/
theorem exists_finite_to_abelian_of_rmMinCompactAug (hA3 : RMBadReductionCuspAug X C_aug) :
    ∃ p : (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).toScheme ⟶ X.U_ab.toScheme,
      IsFinite p ∧ p ≫ rmAugNullMapToC0 X C0 =
        (rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0).ι ≫
          rmMinCompactAugToNull X C_aug ∧ (IsNormalScheme X.U_ab.toScheme → IsIso p) :=
  ⟨finiteToAbelianOfRmMinCompactAug X C_aug hA3, isFinite_finiteToAbelianOfRmMinCompactAug X C_aug hA3,
    finiteToAbelianOfRmMinCompactAug_comp X C_aug hA3, isIso_finiteToAbelianOfRmMinCompactAug X C_aug hA3⟩

end FiniteToAbelian

/-- When `X.U_ab.toScheme` is normal, `X.U_ab` embeds as an open subscheme of `rmMinCompactAug`
over `C0` with range `rmMinCompactAugToNull⁻¹(rmAugCuspLocusCompl C0)`. -/
theorem exists_openImmersion_rmMinCompactAug_of_isNormalScheme
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [IsUniversallyJapanese O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    [IsNormalScheme X.U_ab.toScheme]
    (hA3 : RMBadReductionCuspAug X C_aug) :
    ∃ j : X.U_ab.toScheme ⟶ rmMinCompactAug X C_aug,
      IsOpenImmersion j ∧
      j ≫ rmMinCompactAugToNull X C_aug = rmAugNullMapToC0 X C0 ∧
      Set.range j = rmMinCompactAugToNull X C_aug ⁻¹' (rmAugCuspLocusCompl C0 : Set C0.scheme.left) := by
  have : IsOpenImmersion (rmAugOpenAbelianIso X C_aug).hom := IsOpenImmersion.of_isIso _
  have : IsOpenImmersion (rmAugOpenAbelianIso X C_aug).inv := IsOpenImmersion.of_isIso _
  have h_norm : IsNormalScheme (rmAugOpenAbelianLocus X C_aug).toScheme :=
    IsNormalScheme.of_isOpenImmersion (rmAugOpenAbelianIso X C_aug).hom
  have : IsNormalScheme (rmAugMinCompactData X C_aug).U.toScheme := h_norm
  have h_ex := (rmAugMinCompactData X C_aug).exists_openImmersion_of_isNormalScheme hA3
  change ∃ j₀ : (rmAugOpenAbelianLocus X C_aug).toScheme ⟶ rmMinCompactAug X C_aug,
      IsOpenImmersion j₀ ∧
      j₀ ≫ rmMinCompactAugToNull X C_aug =
        (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left ∧
      Set.range j₀ =
        rmMinCompactAugToNull X C_aug ⁻¹' (rmAugCuspLocusCompl C0 : Set C0.scheme.left) at h_ex
  obtain ⟨j₀, hj₀_op, hj₀_comm, hj₀_rng⟩ := h_ex
  refine ⟨(rmAugOpenAbelianIso X C_aug).inv ≫ j₀, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, hj₀_comm, augOpenAbelianIso_inv_comp_projNull]
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      (ConcreteCategory.bijective_of_isIso (rmAugOpenAbelianIso X C_aug).inv.base).2.range_eq,
      Set.image_univ]
    exact hj₀_rng

private lemma two_le_topologicalKrullDim_genericFiber_U_aug
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDedekindDomain O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (hg : 2 ≤ Module.finrank ℚ F)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    2 ≤ topologicalKrullDim (Limits.pullback
      ((rmAugOpenAbelianLocus X C_aug).ι ≫ C_aug.scheme.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap O (Localization (nonZeroDivisors O))))) :
      Scheme.{0}) := by
  let K := Localization (nonZeroDivisors O)
  let gK : Spec (.of K) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let s_U : X.U_ab.toScheme ⟶ Spec (.of O) := X.U_ab.ι ≫ C.scheme.hom
  let w₀ := rmFinOfHalfSpace X.τ₀
  let φ : (Fin (Module.finrank ℚ F) → ℂ) → (Spec (.of ℂ) ⟶ X.U_ab.toScheme) :=
    fun w ↦ X.ηU (rmHalfSpaceOfFin w)
  have h_w₀_eq : φ w₀ = X.ηU X.τ₀ := by
    have h_eq : rmHalfSpaceOfFin w₀ = X.τ₀ := by
      ext p; simp [w₀, rmHalfSpaceOfFin, rmFinOfHalfSpace,
        UpperHalfPlane.ofComplex_apply_of_im_pos (X.τ₀ p).im_pos]
    simp [φ, h_eq]
  have : IsReduced X.U_ab.toScheme :=
    have : IsReduced C.scheme.left := C.isSeparatingFamily.1
    isReduced_of_isOpenImmersion X.U_ab.ι
  have : IsProper C.scheme.hom :=
    (isProjEmbedding_pi_rmLevelCoordBundle P he hn hr hr1 i ιO C).isProper
  have : LocallyOfFiniteType s_U := inferInstance
  have hUab_dim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Limits.pullback s_U gK : Scheme.{0}) :=
    two_le_topologicalKrullDim_genericFiber_of_holomorphicImmersion hιO hg s_U φ w₀
      (rmHalfSpace_isHolomorphicImmersionAt P he hn hr hr1 i ιO X X.τ₀)
      ⟨inferInstance, h_w₀_eq ▸ X.τ₀_dense⟩
      fun w ↦ by dsimp [φ, s_U]; rw [← Category.assoc, X.ηU_eq, (C.point (rmHalfSpaceOfFin w)).w]; rfl
  let e := rmAugOpenAbelianIso X C_aug
  have h_eq : e.hom ≫ s_U = (rmAugOpenAbelianLocus X C_aug).ι ≫ C_aug.scheme.hom := by
    change rmAugProj1Res X C_aug ≫ X.U_ab.ι ≫ C.scheme.hom = _
    rw [← Category.assoc, rmAugProj1Res_comp_ι, Category.assoc, Over.w (rmAugProj1 C_aug)]
  rwa [← (pullbackIsoLeft s_U ((rmAugOpenAbelianLocus X C_aug).ι ≫ C_aug.scheme.hom)
    gK e h_eq).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq] at hUab_dim

theorem two_le_topologicalKrullDim_genericFiber_rmMinCompactAug
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDedekindDomain O] [IsUniversallyJapanese O] {ιO : O →+* ℂ}
    (hιO : Function.Injective ιO) (hg : 2 ≤ Module.finrank ℚ F)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) :
    2 ≤ topologicalKrullDim (Limits.pullback (rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom)
      ((Spec (.of O)).fromSpecStalk (genericPoint (Spec (.of O)))) : Scheme.{0}) :=
  (rmAugMinCompactData X C_aug).two_le_topologicalKrullDim_genericFiber hA3
    (two_le_topologicalKrullDim_genericFiber_U_aug hιO hg X C_aug)

theorem isClosed_in_fiber_rmMinCompactAug_boundary
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    [IsNoetherianRing O] [IsUniversallyJapanese O]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    {x y : rmMinCompactAug X C_aug} (hx : rmMinCompactAugToNull X C_aug x ∈ rmAugCuspLocus C0)
    (hxy : x ⤳ y)
    (hf : (rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom) y =
      (rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom) x) :
    y = x :=
  (rmAugMinCompactData X C_aug).isClosed_in_fiber_boundary hA3 hx hxy hf

/-- **Boundary codimension ≥ 2 on `M^min_aug` (for `[F : ℚ] ≥ 2`)**: every point
`x : rmMinCompactAug X C_aug` lying over `rmAugCuspLocus C0` has `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_rmMinCompactAug_boundary
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDedekindDomain O] [IsUniversallyJapanese O] {ιO : O →+* ℂ}
    (hιO : Function.Injective ιO) (hg : 2 ≤ Module.finrank ℚ F)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    {x : rmMinCompactAug X C_aug} (hx : rmMinCompactAugToNull X C_aug x ∈ rmAugCuspLocus C0) :
    2 ≤ Order.coheight x :=
  (rmAugMinCompactData X C_aug).two_le_coheight_boundary hιO hA3
    (two_le_topologicalKrullDim_genericFiber_U_aug hιO hg X C_aug) hx

end Lib.HilbertModularForms.Geometry.Engine
