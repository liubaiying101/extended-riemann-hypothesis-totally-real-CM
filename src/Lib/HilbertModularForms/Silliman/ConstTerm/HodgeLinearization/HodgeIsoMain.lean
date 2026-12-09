module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeIsoExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.StalkNeron
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Glue
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HartogsDef
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.WMapExt
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Hodge-Line Extension Theorem `exists_hodgeIso_extension`

See `HodgeIsoExt.lean` for the mathematical statement and construction overview.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

variable {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]

/-- The generic zero section of `B ×_W Spec K(W)`. -/
def genericZero (B : AbelianScheme W) : Spec W.functionField ⟶ pullback B.toOver.hom (genericPt W) :=
  pullback.lift (genericPt W ≫ B.zeroSection) (𝟙 _) (by
    rw [Category.assoc, AbelianScheme.zeroSection_comp_toOver_hom, Category.comp_id,
      Category.id_comp])

/-- **Hodge-line isomorphism extension (Stage 3).** -/
theorem exists_hodgeIso_extension (A B : AbelianScheme W) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (Φ : pullback B.toOver.hom (genericPt W) ⟶ A.toOver.left)
    (hΦ : IsOverMap B.toOver A.toOver (genericPt W) Φ)
    (Ψ : pullback A.toOver.hom (genericPt W) ⟶ B.toOver.left)
    (hΨ : IsOverMap A.toOver B.toOver (genericPt W) Ψ)
    (hΦΨ : ovComp (genericPt W) Φ hΦ Ψ = pullback.fst _ _)
    (hΨΦ : ovComp (genericPt W) Ψ hΨ Φ = pullback.fst _ _)
    (hz : genericZero B ≫ Φ = genericPt W ≫ A.zeroSection) :
    ∃ (U : W.Opens) (_ : ∀ y ∉ U, 2 ≤ Order.coheight y)
      (φU : (B.baseChange U.ι).toScheme ⟶ A.toScheme)
      (H : IsPullback φU (B.baseChange U.ι).toOver.hom A.toOver.hom U.ι)
      (hzU : (B.baseChange U.ι).zeroSection ≫ φU = U.ι ≫ A.zeroSection)
      (_ : ∀ (jU : Spec W.functionField ⟶ U.toScheme) (hjU : jU ≫ U.ι = genericPt W),
        pbMap B.toOver jU hjU ≫ φU = Φ)
      (e : globalHodgeLine W A g ≅ globalHodgeLine W B g),
      haveI := smooth_baseChange B g U.ι
      (InvertibleSheaf.pullback U.ι).map e.hom ≫ (globalHodgeLineBaseChangeIso U.ι B g).hom =
        (globalHodgeLineMapIso g U.ι φU H hzU).hom := by
  obtain ⟨U₁, hU₁, φ₁, hφ₁, hc₁⟩ := exists_wmap_ext_codim B A Φ hΦ
  obtain ⟨U₂, hU₂, ψ₂, hψ₂, hc₂⟩ := exists_wmap_ext_codim A B Ψ hΨ
  let U := U₁ ⊓ U₂
  obtain ⟨hφU, hcφ⟩ := restrict_wmap (inf_le_left : U ≤ U₁) hφ₁ hc₁
  obtain ⟨hψU, hcψ⟩ := restrict_wmap (inf_le_right : U ≤ U₂) hψ₂ hc₂
  set φU := pbMap B.toOver (W.homOfLE (inf_le_left : U ≤ U₁)) (W.homOfLE_ι _) ≫ φ₁ with hφUdef
  set ψU := pbMap A.toOver (W.homOfLE (inf_le_right : U ≤ U₂)) (W.homOfLE_ι _) ≫ ψ₂ with hψUdef
  -- Codimension.
  have hU : ∀ y ∉ U, 2 ≤ Order.coheight y := by
    intro y hy
    by_contra h
    have h1 : Order.coheight y ≤ 1 := Order.le_of_lt_add_one (not_le.mp h)
    exact hy ⟨hU₁ y h1, hU₂ y h1⟩
  -- The generic point factors through `U`.
  have hgen : genericPoint W ∈ U := ⟨hU₁ _ coheight_genericPoint_le_one,
    hU₂ _ coheight_genericPoint_le_one⟩
  have hrange : Set.range (genericPt W) ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι, genericPt_apply_eq]; exact hgen
  let jU : Spec W.functionField ⟶ U.toScheme := IsOpenImmersion.lift U.ι _ hrange
  have hjU : jU ≫ U.ι = genericPt W := IsOpenImmersion.lift_fac _ _ _
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : IsReduced (pullback B.toOver.hom U.ι) := (pullback.snd B.toOver.hom U.ι).isReduced_of_smooth
  have : IsReduced (pullback A.toOver.hom U.ι) := (pullback.snd A.toOver.hom U.ι).isReduced_of_smooth
  -- Mutual inverses over `U`.
  have hinv₁ : ovComp U.ι φU hφU ψU = pullback.fst _ _ := by
    refine wmap_ext_of_generic_mono B.toOver B.toOver U.ι jU hjU (hφU.ovComp hψU)
      (isOverMap_fst _) ?_
    rw [ovComp_pbMap, pbMap_fst]
    convert hΦΨ using 2 <;> simp only [hcφ, hcψ]
  have hinv₂ : ovComp U.ι ψU hψU φU = pullback.fst _ _ := by
    refine wmap_ext_of_generic_mono A.toOver A.toOver U.ι jU hjU (hψU.ovComp hφU)
      (isOverMap_fst _) ?_
    rw [ovComp_pbMap, pbMap_fst]
    convert hΨΦ using 2 <;> simp only [hcφ, hcψ]
  -- The cartesian square.
  let m : pullback B.toOver.hom U.ι ⟶ pullback A.toOver.hom U.ι :=
    pullback.lift φU (pullback.snd _ _) hφU
  let m' : pullback A.toOver.hom U.ι ⟶ pullback B.toOver.hom U.ι :=
    pullback.lift ψU (pullback.snd _ _) hψU
  have hmm' : m ≫ m' = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]; exact hinv₁
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  have hm'm : m' ≫ m = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]; exact hinv₂
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  let iso : pullback B.toOver.hom U.ι ≅ pullback A.toOver.hom U.ι := ⟨m, m', hmm', hm'm⟩
  have H : IsPullback φU (B.baseChange U.ι).toOver.hom A.toOver.hom U.ι :=
    IsPullback.of_iso_pullback ⟨hφU⟩ iso (pullback.lift_fst ..) (pullback.lift_snd ..)
  -- Zero sections.
  let z : U.toScheme ⟶ pullback B.toOver.hom U.ι :=
    pullback.lift (U.ι ≫ B.zeroSection) (𝟙 _) (by
      rw [Category.assoc, AbelianScheme.zeroSection_comp_toOver_hom, Category.comp_id,
        Category.id_comp])
  have hz' : z ≫ φU = U.ι ≫ A.zeroSection := by
    let Z : Over W := Over.mk U.ι
    have : IsReduced Z.left := inferInstanceAs (IsReduced U.toScheme)
    have : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact U.ι)
    have : UniversallyOpen Z.hom := inferInstanceAs (UniversallyOpen U.ι)
    refine wmap_ext_of_generic Z A.toOver ?_ ?_ ?_
    · change (z ≫ φU) ≫ A.toOver.hom = U.ι
      rw [Category.assoc, hφU, ← Category.assoc, pullback.lift_snd, Category.id_comp]
    · change (U.ι ≫ A.zeroSection) ≫ A.toOver.hom = U.ι
      rw [Category.assoc, AbelianScheme.zeroSection_comp_toOver_hom, Category.comp_id]
    · change pullback.fst U.ι (genericPt W) ≫ z ≫ φU =
        pullback.fst U.ι (genericPt W) ≫ U.ι ≫ A.zeroSection
      have hfst : pullback.fst U.ι (genericPt W) ≫ z =
          pullback.snd U.ι (genericPt W) ≫ genericZero B ≫ pbMap B.toOver jU hjU := by
        apply pullback.hom_ext
        · simp only [z, Category.assoc, pullback.lift_fst, pbMap_fst, genericZero]
          rw [← Category.assoc, pullback.condition, Category.assoc]
        · rw [← cancel_mono U.ι]
          simp only [z, Category.assoc, pullback.lift_snd_assoc, pbMap_snd_assoc, genericZero,
            Category.id_comp, hjU]
          exact pullback.condition
      rw [← Category.assoc, hfst, Category.assoc, Category.assoc, hcφ, hz, ← Category.assoc,
        ← pullback.condition, Category.assoc]
  have hzU : (B.baseChange U.ι).zeroSection ≫ φU = U.ι ≫ A.zeroSection := by
    rw [AbelianScheme.zeroSection_baseChange]; exact hz'
  -- Hodge line isomorphism on `U`, extended by Hartogs.
  have hcodim : ∀ x ∉ U.ι.opensRange, 2 ≤ Order.coheight x := by
    rw [Scheme.Opens.opensRange_ι]; exact hU
  have := smooth_baseChange B g U.ι
  let eU := globalHodgeLineMapIso g U.ι φU H hzU ≪≫ (globalHodgeLineBaseChangeIso U.ι B g).symm
  refine ⟨U, hU, φU, H, hzU, hcφ, hartogsExtendPullbackIso _ _ U.ι hcodim eU, ?_⟩
  rw [pullback_map_hartogsExtendPullbackIso_hom]
  simp [eU]

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
