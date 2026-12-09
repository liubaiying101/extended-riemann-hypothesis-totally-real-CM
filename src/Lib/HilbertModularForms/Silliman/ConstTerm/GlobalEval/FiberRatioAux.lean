module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.SpecHodgeBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericField
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeExtensionSpec
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
public import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AffineDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutomorphyCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Glue
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeIsoExt
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SchemeDescent
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI

/-!
# Open-Extension and Fiber Isomorphism Helpers

1. `fiberAbelianIsoOfPullback` & `fiberAbelianIsoOfPullback_he_left`: fiber `AbelianScheme`
   isomorphism over `Spec ℂ` from a cartesian zero-preserving open morphism `(φU, H, hzU)`.
2. `differentiableOn_det_rmMoebiusMap`: `DifferentiableOn ℂ` for `det(rmMoebiusMap 1 γ τ)`.
3. `exists_openExtension_of_autInvariant`: descended open extension retaining `(U, φU)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section FiberIsoAndExtension

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def abelianIsoToOver {S : Scheme.{0}} {A B : AbelianScheme S} (e : A ≅ B) :
    A.toOver ≅ B.toOver where
  hom := AbelianScheme.toOverHom e.hom
  inv := AbelianScheme.toOverHom e.inv
  hom_inv_id := by rw [← AbelianScheme.toOverHom_comp, e.hom_inv_id]; rfl
  inv_hom_id := by rw [← AbelianScheme.toOverHom_comp, e.inv_hom_id]; rfl

/-- Induced fiber `AbelianScheme` isomorphism over `Spec (.of ℂ)` from a cartesian zero-preserving
open morphism `(φU, H, hzU)`. -/
def fiberAbelianIsoOfPullback {W : Scheme.{0}} {A B : AbelianScheme W} {U : W.Opens}
    (φU : (B.baseChange U.ι).toScheme ⟶ A.toScheme)
    (H : IsPullback φU (B.baseChange U.ι).toOver.hom A.toOver.hom U.ι)
    (hzU : (B.baseChange U.ι).zeroSection ≫ φU = U.ι ≫ A.zeroSection)
    (p' : Spec (.of ℂ) ⟶ U.toScheme) :
    B.baseChange (p' ≫ U.ι) ≅ A.baseChange (p' ≫ U.ι) := by
  let eB := abelianBaseChangeCompIso B U.ι p'
  let eA := abelianBaseChangeCompIso A U.ι p'
  let φ_iso : (B.baseChange U.ι).toOver.left ≅ (A.baseChange U.ι).toOver.left := H.isoPullback
  let φ_ov : (B.baseChange U.ι).toOver ≅ (A.baseChange U.ι).toOver :=
    Over.isoMk φ_iso H.isoPullback_hom_snd
  let map_φ : ((B.baseChange U.ι).baseChange p').toOver ≅ ((A.baseChange U.ι).baseChange p').toOver :=
    (Over.pullback p').mapIso φ_ov
  let iso_ov : (B.baseChange (p' ≫ U.ι)).toOver ≅ (A.baseChange (p' ≫ U.ι)).toOver :=
    abelianIsoToOver eB.symm ≪≫ map_φ ≪≫ abelianIsoToOver eA
  have hzero_U : (B.baseChange U.ι).zeroSection ≫ φ_iso.hom = (A.baseChange U.ι).zeroSection := by
    refine bc_hom_ext ?_ ?_
    · rw [Category.assoc, show φ_iso.hom ≫ BoundaryFrame.bcFst A U.ι = φU from H.isoPullback_hom_fst,
        hzU, zeroSection_bcFst]
    · rw [Category.assoc, show φ_iso.hom ≫ BoundaryFrame.bcSnd A U.ι = (B.baseChange U.ι).toOver.hom from
        H.isoPullback_hom_snd, AbelianScheme.zeroSection_comp_toOver_hom]
      exact (AbelianScheme.zeroSection_comp_toOver_hom _).symm
  have hzero_p : (B.baseChange (p' ≫ U.ι)).zeroSection ≫ iso_ov.hom.left =
      (A.baseChange (p' ≫ U.ι)).zeroSection := by
    have hcompL : iso_ov.hom.left =
        (AbelianScheme.toOverHom eB.inv).left ≫ map_φ.hom.left ≫ (AbelianScheme.toOverHom eA.hom).left := by
      dsimp only [iso_ov, abelianIsoToOver, Iso.trans_hom, Iso.symm_hom]
      rw [Over.comp_left, Over.comp_left]
    rw [hcompL, ← Category.assoc, ← Category.assoc,
      show (B.baseChange (p' ≫ U.ι)).zeroSection ≫ (AbelianScheme.toOverHom eB.inv).left =
        ((B.baseChange U.ι).baseChange p').zeroSection from
        congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom eB.inv))]
    have hmid : ((B.baseChange U.ι).baseChange p').zeroSection ≫ map_φ.hom.left =
        ((A.baseChange U.ι).baseChange p').zeroSection := by
      refine bc_hom_ext ?_ ?_
      · rw [Category.assoc,
          show map_φ.hom.left ≫ BoundaryFrame.bcFst (A.baseChange U.ι) p' =
            BoundaryFrame.bcFst (B.baseChange U.ι) p' ≫ φ_iso.hom from pullback.lift_fst _ _ _,
          ← Category.assoc, zeroSection_bcFst, Category.assoc, hzero_U, zeroSection_bcFst]
      · rw [Category.assoc,
          show map_φ.hom.left ≫ BoundaryFrame.bcSnd (A.baseChange U.ι) p' =
            BoundaryFrame.bcSnd (B.baseChange U.ι) p' from Over.w map_φ.hom,
          zeroSection_bcSnd, zeroSection_bcSnd]
    rw [hmid]
    exact congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom eA.hom))
  haveI : IsMonHom iso_ov.hom :=
    isMonHom_of_one_hom iso_ov.hom (Over.OverMorphism.ext (by rw [Over.comp_left]; exact hzero_p))
  exact AbelianScheme.isoMk iso_ov

theorem fiberAbelianIsoOfPullback_he_left {W : Scheme.{0}} {A B : AbelianScheme W} {U : W.Opens}
    (φU : (B.baseChange U.ι).toScheme ⟶ A.toScheme)
    (H : IsPullback φU (B.baseChange U.ι).toOver.hom A.toOver.hom U.ι)
    (hzU : (B.baseChange U.ι).zeroSection ≫ φU = U.ι ≫ A.zeroSection)
    (p' : Spec (.of ℂ) ⟶ U.toScheme) :
    (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
        (AbelianScheme.toOverHom (fiberAbelianIsoOfPullback φU H hzU p').hom).left ≫
          BoundaryFrame.bcFst A (p' ≫ U.ι) =
      BoundaryFrame.bcFst (B.baseChange U.ι) p' ≫ φU := by
  let eB := abelianBaseChangeCompIso B U.ι p'
  let eA := abelianBaseChangeCompIso A U.ι p'
  let φ_iso : (B.baseChange U.ι).toOver.left ≅ (A.baseChange U.ι).toOver.left := H.isoPullback
  let φ_ov : (B.baseChange U.ι).toOver ≅ (A.baseChange U.ι).toOver :=
    Over.isoMk φ_iso H.isoPullback_hom_snd
  let map_φ : ((B.baseChange U.ι).baseChange p').toOver ≅ ((A.baseChange U.ι).baseChange p').toOver :=
    (Over.pullback p').mapIso φ_ov
  have hhom : (AbelianScheme.toOverHom (fiberAbelianIsoOfPullback φU H hzU p').hom).left =
      (AbelianScheme.toOverHom eB.inv).left ≫ map_φ.hom.left ≫ (AbelianScheme.toOverHom eA.hom).left := by
    dsimp only [fiberAbelianIsoOfPullback]
    erw [AbelianScheme.toOverHom_isoMk_hom]
    change ((abelianIsoToOver eB.symm ≪≫ map_φ ≪≫ abelianIsoToOver eA).hom).left = _
    dsimp only [abelianIsoToOver, Iso.trans_hom, Iso.symm_hom]
    rw [Over.comp_left, Over.comp_left]
  rw [hhom]
  have hcancel : (AbelianScheme.toOverHom eB.hom).left ≫ (AbelianScheme.toOverHom eB.inv).left = 𝟙 _ := by
    rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, Iso.hom_inv_id]; rfl
  rw [← Category.assoc, ← Category.assoc, hcancel, Category.id_comp, Category.assoc,
    abelianBaseChangeCompIso_hom_left_comp_bcFst, ← Category.assoc,
    show map_φ.hom.left ≫ BoundaryFrame.bcFst (A.baseChange U.ι) p' =
      BoundaryFrame.bcFst (B.baseChange U.ι) p' ≫ φ_iso.hom from pullback.lift_fst _ _ _,
    Category.assoc, show φ_iso.hom ≫ BoundaryFrame.bcFst A U.ι = φU from H.isoPullback_hom_fst]

/-- Holomorphicity (`DifferentiableOn ℂ`) of `z ↦ det(rmMoebiusMap 1 γ (ofComplex ∘ z))` on
`halfSpaceSet F`. -/
theorem differentiableOn_det_rmMoebiusMap (γ : GL (Fin 2) F) :
    DifferentiableOn ℂ
      (fun z : InfinitePlace F → ℂ ↦
        (rmMoebiusMap 1 γ (fun w ↦ UpperHalfPlane.ofComplex (z w))).toLinearMap.det)
      (halfSpaceSet F) := by
  let g_w (w : InfinitePlace F) (z : InfinitePlace F → ℂ) : ℂ :=
    (((toGLReal w γ).val 1 0 : ℝ) : ℂ) * z w + (((toGLReal w γ).val 1 1 : ℝ) : ℂ)
  have heq : Set.EqOn
      (fun z : InfinitePlace F → ℂ ↦
        (rmMoebiusMap 1 γ (fun w ↦ UpperHalfPlane.ofComplex (z w))).toLinearMap.det)
      (fun z : InfinitePlace F → ℂ ↦ ∏ w : InfinitePlace F, (g_w w z)⁻¹)
      (halfSpaceSet F) := fun z hz ↦ by
    dsimp only
    rw [det_rmMoebiusMap_one_eq]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    congr 1
    simp only [UpperHalfPlane.denom, g_w, UpperHalfPlane.ofComplex_apply_of_im_pos (hz w)]
  refine DifferentiableOn.congr ?_ heq
  have hfactor (w : InfinitePlace F) : DifferentiableOn ℂ (fun z ↦ (g_w w z)⁻¹) (halfSpaceSet F) := by
    intro z hz
    have hne : g_w w z ≠ 0 := by
      have h0 := UpperHalfPlane.denom_ne_zero (toGLReal w γ) ⟨z w, hz w⟩
      simpa only [UpperHalfPlane.denom, g_w] using h0
    have hlin : DifferentiableWithinAt ℂ (g_w w) (halfSpaceSet F) z :=
      ((((ContinuousLinearMap.proj (R := ℂ) w).differentiableAt (x := z)).const_mul
        (((toGLReal w γ).val 1 0 : ℝ) : ℂ)).add_const
        (((toGLReal w γ).val 1 1 : ℝ) : ℂ)).differentiableWithinAt
    exact hlin.inv hne
  have hprod : ∀ s : Finset (InfinitePlace F),
      DifferentiableOn ℂ (fun z ↦ ∏ w ∈ s, (g_w w z)⁻¹) (halfSpaceSet F) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℂ)
    · intro a t ha ih
      have hfun : (fun z ↦ ∏ w ∈ insert a t, (g_w w z)⁻¹) =
          fun z ↦ (g_w a z)⁻¹ * ∏ w ∈ t, (g_w w z)⁻¹ :=
        funext fun z ↦ Finset.prod_insert ha
      rw [hfun]
      exact (hfactor a).mul ih
  exact hprod Finset.univ

/-- Stage 2b + Stage 3 open extension retaining `(U, φU, H, hzU, e, heU)` and generic fiber match. -/
theorem exists_openExtension_of_autInvariant {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormalScheme W] {K : Type} [Field K] [Algebra K ℂ]
    (eSpec : Spec W.functionField ≅ Spec (.of K))
    (A B : AbelianScheme W) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (eℂ : B.baseChange (genericComplexPt eSpec) ≅ A.baseChange (genericComplexPt eSpec))
    (heℂ_aut : ∀ σ : ℂ ≃ₐ[K] ℂ,
      semilinearFiberAut B (autSpec_comp_genericComplexPt eSpec σ) ≫
          (AbelianScheme.toOverHom eℂ.hom).left =
        (AbelianScheme.toOverHom eℂ.hom).left ≫
          semilinearFiberAut A (autSpec_comp_genericComplexPt eSpec σ)) :
    ∃ (U : W.Opens) (_ : genericPoint W ∈ U)
      (φU : (B.baseChange U.ι).toScheme ⟶ A.toScheme)
      (H : IsPullback φU (B.baseChange U.ι).toOver.hom A.toOver.hom U.ι)
      (hzU : (B.baseChange U.ι).zeroSection ≫ φU = U.ι ≫ A.zeroSection)
      (e : globalHodgeLine W A g ≅ globalHodgeLine W B g),
      (haveI := smooth_baseChange B g U.ι;
        (InvertibleSheaf.pullback U.ι).map e.hom ≫ (globalHodgeLineBaseChangeIso U.ι B g).hom =
          (globalHodgeLineMapIso g U.ι φU H hzU).hom) ∧
      ∀ (p₁ : Spec (.of ℂ) ⟶ U.toScheme) (hp₁ : p₁ ≫ U.ι = genericComplexPt eSpec),
        (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p₁).hom).left ≫
            eqToHom (congrArg (fun k ↦ (B.baseChange k).toScheme) hp₁) ≫
            (AbelianScheme.toOverHom eℂ.hom).left ≫ BoundaryFrame.bcFst A (genericComplexPt eSpec) =
          BoundaryFrame.bcFst (B.baseChange U.ι) p₁ ≫ φU := by
  let eL : pullback (genericFiberOver eSpec B) (specAlgMap K ℂ) ≅
      pullback (genericFiberOver eSpec A) (specAlgMap K ℂ) :=
    genericBaseChangeIso eSpec B ≪≫
      { hom := (AbelianScheme.toOverHom eℂ.hom).left
        inv := (AbelianScheme.toOverHom eℂ.inv).left
        hom_inv_id := by rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, eℂ.hom_inv_id]; rfl
        inv_hom_id := by rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, eℂ.inv_hom_id]; rfl } ≪≫
      (genericBaseChangeIso eSpec A).symm
  have heL_snd : eL.hom ≫ pullback.snd (genericFiberOver eSpec A) (specAlgMap K ℂ) =
      pullback.snd (genericFiberOver eSpec B) (specAlgMap K ℂ) := by
    dsimp only [eL, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, genericBaseChangeIso_inv_snd,
      show (AbelianScheme.toOverHom eℂ.hom).left ≫ BoundaryFrame.bcSnd A (genericComplexPt eSpec) =
        BoundaryFrame.bcSnd B (genericComplexPt eSpec) from Over.w (AbelianScheme.toOverHom eℂ.hom),
      genericBaseChangeIso_hom_snd]
  have heL_aut (σ : ℂ ≃ₐ[K] ℂ) :
      (autAction (genericFiberOver eSpec B) σ).hom ≫ eL.hom =
        eL.hom ≫ (autAction (genericFiberOver eSpec A) σ).hom := by
    dsimp only [eL, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, genericBaseChangeIso_autAction eSpec B σ, Category.assoc,
      ← Category.assoc (semilinearFiberAut B _), heℂ_aut σ, Category.assoc, Category.assoc]
    apply congrArg ((genericBaseChangeIso eSpec B).hom ≫ ·); rw [Category.assoc]
    apply congrArg ((AbelianScheme.toOverHom eℂ.hom).left ≫ ·)
    rw [← cancel_epi (genericBaseChangeIso eSpec A).hom, ← Category.assoc,
      ← genericBaseChangeIso_autAction eSpec A σ, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  obtain ⟨eK, heK_over, heK_bc, -⟩ := complex_descend_schemeIso_of_autInvariant
    (K := K) (genericFiberOver eSpec B) (genericFiberOver eSpec A) eL heL_snd heL_aut
  have heK_snd : eK.hom ≫ pullback.snd A.toOver.hom (genericPt W) =
      pullback.snd B.toOver.hom (genericPt W) :=
    (cancel_mono eSpec.hom).mp (by simpa [genericFiberOver, Category.assoc] using heK_over)
  have heK_inv_snd : eK.inv ≫ pullback.snd B.toOver.hom (genericPt W) =
      pullback.snd A.toOver.hom (genericPt W) := by rw [Iso.inv_comp_eq, heK_snd]
  let Φ : pullback B.toOver.hom (genericPt W) ⟶ A.toOver.left :=
    eK.hom ≫ pullback.fst A.toOver.hom (genericPt W)
  let Ψ : pullback A.toOver.hom (genericPt W) ⟶ B.toOver.left :=
    eK.inv ≫ pullback.fst B.toOver.hom (genericPt W)
  have hΦ : IsOverMap B.toOver A.toOver (genericPt W) Φ := by
    dsimp only [IsOverMap, Φ]; rw [Category.assoc, pullback.condition, ← Category.assoc, heK_snd]
  have hΨ : IsOverMap A.toOver B.toOver (genericPt W) Ψ := by
    dsimp only [IsOverMap, Ψ]; rw [Category.assoc, pullback.condition, ← Category.assoc, heK_inv_snd]
  have hΦΨ : ovComp (genericPt W) Φ hΦ Ψ = pullback.fst _ _ := by
    have hl : pullback.lift Φ (pullback.snd _ _) hΦ = eK.hom := by
      apply pullback.hom_ext <;> simp [Φ, heK_snd]
    dsimp only [ovComp]; rw [hl, ← Category.assoc, eK.hom_inv_id, Category.id_comp]
  have hΨΦ : ovComp (genericPt W) Ψ hΨ Φ = pullback.fst _ _ := by
    have hl : pullback.lift Ψ (pullback.snd _ _) hΨ = eK.inv := by
      apply pullback.hom_ext <;> simp [Ψ, heK_inv_snd]
    dsimp only [ovComp]; rw [hl, ← Category.assoc, eK.inv_hom_id, Category.id_comp]
  have heL_zero :
      Descent.baseChangeMap (K := K) (L := ℂ) (fX := 𝟙 (Spec (.of K)))
          (fY := genericFiberOver eSpec B) (genericZeroOver eSpec B)
          (genericZeroOver_comp eSpec B) ≫ eL.hom =
        Descent.baseChangeMap (K := K) (L := ℂ) (fX := 𝟙 (Spec (.of K)))
          (fY := genericFiberOver eSpec A) (genericZeroOver eSpec A)
          (genericZeroOver_comp eSpec A) := by
    dsimp only [eL, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, ← Category.assoc, genericBaseChangeIso_zero eSpec B,
      Category.assoc (pullback.snd ..),
      show (B.baseChange (genericComplexPt eSpec)).zeroSection ≫ (AbelianScheme.toOverHom eℂ.hom).left =
        (A.baseChange (genericComplexPt eSpec)).zeroSection from
        congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom eℂ.hom)),
      Iso.comp_inv_eq, genericBaseChangeIso_zero eSpec A]
  have hzero_K : genericZeroOver eSpec B ≫ eK.hom = genericZeroOver eSpec A :=
    schemeHom_ext_of_baseChange (L := ℂ)
      (by rw [Category.assoc, heK_over, genericZeroOver_comp]) (genericZeroOver_comp eSpec A)
      (by rw [← Descent.baseChangeMap_comp (genericZeroOver eSpec B) (genericZeroOver_comp eSpec B)
          eK.hom heK_over, heK_bc, heL_zero])
  have hzero : genericZero B ≫ Φ = genericPt W ≫ A.zeroSection := by
    have hz0 : genericZero B ≫ eK.hom = genericZero A :=
      (cancel_epi eSpec.inv).mp (by simpa [genericZeroOver, Category.assoc] using hzero_K)
    dsimp only [Φ]; rw [← Category.assoc, hz0]; exact pullback.lift_fst ..
  obtain ⟨U, hU, φU, H, hzU, hcφ, e, heU⟩ :=
    exists_hodgeIso_extension A B g Φ hΦ Ψ hΨ hΦΨ hΨΦ hzero
  have hgen : genericPoint W ∈ U := by
    by_contra h
    exact absurd (hU _ h) (not_le.mpr (lt_of_le_of_lt coheight_genericPoint_le_one (by decide)))
  refine ⟨U, hgen, φU, H, hzU, e, heU, fun p₁ hp₁ ↦ ?_⟩
  have hrange : Set.range (genericPt W) ⊆ Set.range U.ι := by
    rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι, genericPt_apply_eq]; exact hgen
  let jU : Spec W.functionField ⟶ U.toScheme := IsOpenImmersion.lift U.ι (genericPt W) hrange
  have hjU : jU ≫ U.ι = genericPt W := IsOpenImmersion.lift_fac ..
  have hp₁_eq : p₁ = (specAlgMap K ℂ ≫ eSpec.inv) ≫ jU :=
    (cancel_mono U.ι).mp (by rw [hp₁, Category.assoc, hjU]; rfl)
  let q' : Spec (.of ℂ) ⟶ Spec W.functionField := specAlgMap K ℂ ≫ eSpec.inv
  have hq'_comp : q' ≫ genericPt W = genericComplexPt eSpec := rfl
  let liftB : (B.baseChange (genericComplexPt eSpec)).toScheme ⟶ pullback B.toOver.hom (genericPt W) :=
    pullback.lift (BoundaryFrame.bcFst B (genericComplexPt eSpec))
      (BoundaryFrame.bcSnd B (genericComplexPt eSpec) ≫ q')
      (by rw [Category.assoc, hq'_comp]; exact pullback.condition)
  have heℂ_fst : (AbelianScheme.toOverHom eℂ.hom).left ≫ BoundaryFrame.bcFst A (genericComplexPt eSpec) =
      liftB ≫ Φ := by
    have hbc_fst := congrArg (· ≫ pullback.fst (genericFiberOver eSpec A) (specAlgMap K ℂ) ≫
      pullback.fst A.toOver.hom (genericPt W)) heK_bc
    have hL : Descent.baseChangeMap (L := ℂ) eK.hom
          (by dsimp only [genericFiberOver]; rw [← Category.assoc, heK_snd]) ≫
        pullback.fst (genericFiberOver eSpec A) (specAlgMap K ℂ) ≫ pullback.fst A.toOver.hom (genericPt W) =
        pullback.fst (genericFiberOver eSpec B) (specAlgMap K ℂ) ≫ Φ := by
      dsimp only [Descent.baseChangeMap, Φ]; rw [pullback.lift_fst_assoc, Category.assoc]
    have hR : eL.hom ≫ pullback.fst (genericFiberOver eSpec A) (specAlgMap K ℂ) ≫
        pullback.fst A.toOver.hom (genericPt W) =
        (genericBaseChangeIso eSpec B).hom ≫ (AbelianScheme.toOverHom eℂ.hom).left ≫
          BoundaryFrame.bcFst A (genericComplexPt eSpec) := by
      dsimp only [eL, Iso.trans_hom, Iso.symm_hom]
      simp only [Category.assoc]
      rw [← genericBaseChangeIso_hom_fst eSpec A, Iso.inv_hom_id_assoc]
    rw [hL, hR] at hbc_fst
    have hgb : (genericBaseChangeIso eSpec B).inv ≫ pullback.fst (genericFiberOver eSpec B)
        (specAlgMap K ℂ) = liftB := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, ← genericBaseChangeIso_hom_fst eSpec B, Iso.inv_hom_id_assoc,
          pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, ← cancel_mono eSpec.hom]
        dsimp only [q']
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
        change (genericBaseChangeIso eSpec B).inv ≫
          pullback.fst (genericFiberOver eSpec B) (specAlgMap K ℂ) ≫ genericFiberOver eSpec B = _
        rw [pullback.condition, ← Category.assoc, genericBaseChangeIso_inv_snd]
    have := congrArg ((genericBaseChangeIso eSpec B).inv ≫ ·) hbc_fst
    rw [← Category.assoc, hgb, ← Category.assoc, Iso.inv_hom_id_assoc] at this
    exact this.symm
  let pbB : pullback B.toOver.hom (genericPt W) ⟶ (B.baseChange U.ι).toScheme :=
    pbMap B.toOver jU hjU
  have hpb_fst : pbB ≫ BoundaryFrame.bcFst B U.ι = pullback.fst B.toOver.hom (genericPt W) :=
    pbMap_fst jU hjU
  have hpb_snd : pbB ≫ BoundaryFrame.bcSnd B U.ι = pullback.snd B.toOver.hom (genericPt W) ≫ jU :=
    pbMap_snd jU hjU
  have hlift_fst : liftB ≫ pullback.fst B.toOver.hom (genericPt W) =
      BoundaryFrame.bcFst B (genericComplexPt eSpec) := pullback.lift_fst _ _ _
  have hlift_snd : liftB ≫ pullback.snd B.toOver.hom (genericPt W) =
      BoundaryFrame.bcSnd B (genericComplexPt eSpec) ≫ q' := pullback.lift_snd _ _ _
  have hfac : (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p₁).hom).left ≫
      eqToHom (congrArg (fun k ↦ (B.baseChange k).toScheme) hp₁) ≫ liftB ≫ pbB =
      BoundaryFrame.bcFst (B.baseChange U.ι) p₁ := by
    refine bc_hom_ext ?_ ?_
    · have h1 : ∀ {k₁ k₂ : Spec (.of ℂ) ⟶ W} (hk : k₁ = k₂),
          eqToHom (congrArg (fun k ↦ (B.baseChange k).toScheme) hk) ≫ BoundaryFrame.bcFst B k₂ =
            BoundaryFrame.bcFst B k₁ := by intro _ _ hk; subst hk; exact Category.id_comp _
      rw [Category.assoc, Category.assoc, Category.assoc, hpb_fst, hlift_fst, h1 hp₁,
        abelianBaseChangeCompIso_hom_left_comp_bcFst]
    · have h2 : ∀ {k₁ k₂ : Spec (.of ℂ) ⟶ W} (hk : k₁ = k₂),
          eqToHom (congrArg (fun k ↦ (B.baseChange k).toScheme) hk) ≫ BoundaryFrame.bcSnd B k₂ =
            BoundaryFrame.bcSnd B k₁ := by intro _ _ hk; subst hk; exact Category.id_comp _
      rw [Category.assoc, Category.assoc, Category.assoc, hpb_snd, ← Category.assoc liftB, hlift_snd,
        Category.assoc, ← Category.assoc (eqToHom _), h2 hp₁, ← Category.assoc,
        show (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p₁).hom).left ≫
          BoundaryFrame.bcSnd B (p₁ ≫ U.ι) = BoundaryFrame.bcSnd (B.baseChange U.ι) p₁ from
          Over.w (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p₁).hom),
        Category.assoc, show specAlgMap K ℂ ≫ eSpec.inv ≫ jU = p₁ by
          rw [← Category.assoc, ← hp₁_eq]]
      exact (pullback.condition (f := (B.baseChange U.ι).toOver.hom) (g := p₁)).symm
  have hcφ_j : pbB ≫ φU = Φ := hcφ jU hjU
  rw [heℂ_fst, ← hcφ_j]
  calc _ = ((AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p₁).hom).left ≫
          eqToHom (congrArg (fun k ↦ (B.baseChange k).toScheme) hp₁) ≫
          liftB ≫ pbB) ≫ φU := by simp only [Category.assoc]
    _ = BoundaryFrame.bcFst (B.baseChange U.ι) p₁ ≫ φU := congrArg (· ≫ φU) hfac

end FiberIsoAndExtension

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
