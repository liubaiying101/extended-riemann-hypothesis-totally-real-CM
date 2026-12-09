module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericField
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AffineDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Glue
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeIsoExt
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SchemeDescent
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.ByContra

/-!
# Global Hodge Extension with Pointwise Generic-Point Specification

Wraps `complex_descend_schemeIso_of_autInvariant` and `exists_hodgeIso_extension` while retaining
the descended generic isomorphism `eK` and proving its exact evaluation at every complex generic
point `η' = q' ≫ genericPt W`:
1. `hodgeIso_eval_of_openExtension`: diagram-chase lemma computing `(pullback (p' ≫ U.ι)).map e.hom`
   on an open `U ⊆ W` directly in terms of `hodgeIso_of_etaleIsog (Spec ℂ) g e_η'.hom`.
2. `exists_hodgeIso_extension_of_autInvariant_spec`: from an `Aut(ℂ/K)`-equivariant complex
   abelian-scheme isomorphism `eℂ : B|_{η_W} ≅ A|_{η_W}`, produces the descended generic iso `eK`,
   the global Hodge isomorphism `e : globalHodgeLine W A g ≅ globalHodgeLine W B g`, and its exact
   pullback formula at every generic complex point `η' = q' ≫ genericPt W`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section HodgeExtensionSpec

variable {W : Scheme.{0}}

/-- Given a Hodge-line isomorphism `e : globalHodgeLine W A g ≅ globalHodgeLine W B g` whose
restriction to an open `U ⊆ W` matches `globalHodgeLineMapIso g U.ι φU H hzU`, its pullback along
any point `p' ≫ U.ι` (`p' : Spec ℂ ⟶ U`) agrees via `globalHodgeLineBaseChangeIso` with
`hodgeIso_of_etaleIsog (Spec ℂ) g e_η'.hom` for the induced fiber isomorphism `e_η'`. -/
theorem hodgeIso_eval_of_openExtension {A B : AbelianScheme W} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    {U : W.Opens} (φU : (B.baseChange U.ι).toScheme ⟶ A.toScheme)
    (H : IsPullback φU (B.baseChange U.ι).toOver.hom A.toOver.hom U.ι)
    (hzU : (B.baseChange U.ι).zeroSection ≫ φU = U.ι ≫ A.zeroSection)
    (e : globalHodgeLine W A g ≅ globalHodgeLine W B g)
    (heU :
      have := smooth_baseChange B g U.ι
      (InvertibleSheaf.pullback U.ι).map e.hom ≫ (globalHodgeLineBaseChangeIso U.ι B g).hom =
        (globalHodgeLineMapIso g U.ι φU H hzU).hom)
    (p' : Spec (.of ℂ) ⟶ U.toScheme)
    (e_η' : B.baseChange (p' ≫ U.ι) ≅ A.baseChange (p' ≫ U.ι))
    (he_left :
      (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
          (AbelianScheme.toOverHom e_η'.hom).left ≫ BoundaryFrame.bcFst A (p' ≫ U.ι) =
        BoundaryFrame.bcFst (B.baseChange U.ι) p' ≫ φU) :
    have := smooth_baseChange A g (p' ≫ U.ι)
    have := smooth_baseChange B g (p' ≫ U.ι)
    have : Etale (AbelianScheme.toOverHom e_η'.hom).left := isIso_toOverHom_of_isIso e_η'.hom
    (globalHodgeLineBaseChangeIso (p' ≫ U.ι) A g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_η'.hom).hom =
      (InvertibleSheaf.pullback (p' ≫ U.ι)).map e.hom ≫
        (globalHodgeLineBaseChangeIso (p' ≫ U.ι) B g).hom := by
  have := smooth_baseChange B g U.ι
  have := smooth_baseChange (B.baseChange U.ι) g p'
  have := smooth_baseChange A g (p' ≫ U.ι)
  have := smooth_baseChange B g (p' ≫ U.ι)
  let eB : (B.baseChange U.ι).baseChange p' ≅ B.baseChange (p' ≫ U.ι) :=
    abelianBaseChangeCompIso B U.ι p'
  let eAll : (B.baseChange U.ι).baseChange p' ≅ A.baseChange (p' ≫ U.ι) := eB ≪≫ e_η'
  have : Etale (AbelianScheme.toOverHom eB.hom).left := isIso_toOverHom_of_isIso eB.hom
  have : Etale (AbelianScheme.toOverHom e_η'.hom).left := isIso_toOverHom_of_isIso e_η'.hom
  have : Etale (AbelianScheme.toOverHom eAll.hom).left := isIso_toOverHom_of_isIso eAll.hom
  have : IsIso (AbelianScheme.toOverHom eAll.hom).left := isIso_left_of_abelianIso eAll
  have H_all : IsPullback (AbelianScheme.toOverHom eAll.hom).left
      ((B.baseChange U.ι).baseChange p').toOver.hom (A.baseChange (p' ≫ U.ι)).toOver.hom
      (𝟙 (Spec (.of ℂ))) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id]; exact Over.w (AbelianScheme.toOverHom eAll.hom)⟩
  have hz_all : ((B.baseChange U.ι).baseChange p').zeroSection ≫
      (AbelianScheme.toOverHom eAll.hom).left =
      𝟙 (Spec (.of ℂ)) ≫ (A.baseChange (p' ≫ U.ι)).zeroSection := by
    rw [Category.id_comp]
    exact congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom eAll.hom))
  have hz1 : ((B.baseChange U.ι).baseChange p').zeroSection ≫
      ((AbelianScheme.toOverHom eAll.hom).left ≫ BoundaryFrame.bcFst A (p' ≫ U.ι)) =
      (𝟙 (Spec (.of ℂ)) ≫ (p' ≫ U.ι)) ≫ A.zeroSection := by
    rw [← Category.assoc, hz_all, Category.assoc, zeroSection_bcFst, Category.id_comp, Category.id_comp]
  have hz2 : ((B.baseChange U.ι).baseChange p').zeroSection ≫
      (BoundaryFrame.bcFst (B.baseChange U.ι) p' ≫ φU) = (p' ≫ U.ι) ≫ A.zeroSection := by
    rw [← Category.assoc, zeroSection_bcFst, Category.assoc, hzU, Category.assoc]
  have h1 := globalHodgeLineMapIso_comp g (p' ≫ U.ι) (𝟙 (Spec (.of ℂ)))
    (BoundaryFrame.bcFst A (p' ≫ U.ι)) (AbelianScheme.toOverHom eAll.hom).left
    (isPullback_bcFst A (p' ≫ U.ι)) H_all
    (H_all.paste_horiz (isPullback_bcFst A (p' ≫ U.ι)))
    (zeroSection_bcFst A (p' ≫ U.ι)) hz_all hz1
  have h2 := globalHodgeLineMapIso_comp g U.ι p' φU (BoundaryFrame.bcFst (B.baseChange U.ι) p')
    H (isPullback_bcFst (B.baseChange U.ι) p')
    ((isPullback_bcFst (B.baseChange U.ι) p').paste_horiz H)
    hzU (zeroSection_bcFst (B.baseChange U.ι) p') hz2
  have hleft_all : (AbelianScheme.toOverHom eAll.hom).left ≫ BoundaryFrame.bcFst A (p' ≫ U.ι) =
      BoundaryFrame.bcFst (B.baseChange U.ι) p' ≫ φU := by
    dsimp only [eAll, eB, Iso.trans_hom]
    rw [AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
    exact he_left
  have hcongr := globalHodgeLineMapIso_congr g (Category.id_comp (p' ≫ U.ι)) hleft_all
    (H_all.paste_horiz (isPullback_bcFst A (p' ≫ U.ι)))
    ((isPullback_bcFst (B.baseChange U.ι) p').paste_horiz H) hz1 hz2
  rw [h1, h2] at hcongr
  have hLHS : (globalHodgeLineBaseChangeIso (p' ≫ U.ι) A g).hom ≫
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eAll.hom).hom =
      (InvertibleSheaf.pullbackComp p' U.ι).inv.app (globalHodgeLine W A g) ≫
        (InvertibleSheaf.pullback p').map (globalHodgeLineMapIso g U.ι φU H hzU).hom ≫
        (globalHodgeLineBaseChangeIso p' (B.baseChange U.ι) g).hom := by
    rw [← globalHodgeLineMapIso_id_eq_hodgeIso_of_etaleIsog g eAll H_all hz_all]
    have hnat := (InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.naturality
      (globalHodgeLineBaseChangeIso (p' ≫ U.ι) A g).hom
    dsimp only [Functor.id_map] at hnat
    have hlu := invertiblePullback_left_unitality (p' ≫ U.ι) (globalHodgeLine W A g)
    have hcancel : (InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.app
          ((InvertibleSheaf.pullback (p' ≫ U.ι)).obj (globalHodgeLine W A g)) =
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine W A g))
          (Category.id_comp (p' ≫ U.ι)).symm) ≫
        (InvertibleSheaf.pullbackComp (𝟙 (Spec (.of ℂ))) (p' ≫ U.ι)).inv.app
          (globalHodgeLine W A g) := by
      rw [← cancel_mono ((InvertibleSheaf.pullbackId (Spec (.of ℂ))).hom.app _), Category.assoc,
        Iso.inv_hom_id_app, hlu, eqToHom_trans, eqToHom_refl]
    rw [← Category.assoc, hnat, Category.assoc, hcancel, Category.assoc]
    dsimp only [globalHodgeLineBaseChangeIso]
    rw [hcongr, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hRHS : (InvertibleSheaf.pullbackComp p' U.ι).inv.app (globalHodgeLine W A g) ≫
      (InvertibleSheaf.pullback p').map (globalHodgeLineMapIso g U.ι φU H hzU).hom ≫
      (globalHodgeLineBaseChangeIso p' (B.baseChange U.ι) g).hom =
      (InvertibleSheaf.pullback (p' ≫ U.ι)).map e.hom ≫
        (globalHodgeLineBaseChangeIso (p' ≫ U.ι) B g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eB.hom).hom := by
    rw [← heU, Functor.map_comp, Category.assoc, ← Category.assoc]
    have hnat := (InvertibleSheaf.pullbackComp p' U.ι).inv.naturality e.hom
    dsimp only [Functor.comp_map] at hnat
    rw [← hnat, Category.assoc, ← globalHodgeLineBaseChangeIso_comp U.ι p' B g]
  have : Etale (AbelianScheme.toOverHom (eB.hom ≫ e_η'.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have hcomp_iso : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eAll.hom).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_η'.hom).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eB.hom).hom :=
    congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g eB.hom e_η'.hom)
  rw [hcomp_iso, ← Category.assoc] at hLHS
  exact (cancel_mono (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eB.hom).hom).mp
    (hLHS.trans (hRHS.trans (Category.assoc ..).symm))

/-- **Stage 2b + Stage 3 global Hodge extension with full generic-point specification:**
given an `Aut(ℂ/K)`-equivariant complex abelian-scheme isomorphism `eℂ : B|_{η_W} ≅ A|_{η_W}` on an
integral normal locally Noetherian scheme `W`, produces the descended generic isomorphism `eK`, the
global Hodge isomorphism `e : globalHodgeLine W A g ≅ globalHodgeLine W B g`, and its exact
evaluation at EVERY generic complex point `η' = q' ≫ genericPt W`. -/
theorem exists_hodgeIso_extension_of_autInvariant_spec [IsIntegral W] [IsLocallyNoetherian W]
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
    ∃ (eK : pullback B.toOver.hom (genericPt W) ≅ pullback A.toOver.hom (genericPt W))
      (heK_snd : eK.hom ≫ pullback.snd A.toOver.hom (genericPt W) =
        pullback.snd B.toOver.hom (genericPt W))
      (e : globalHodgeLine W A g ≅ globalHodgeLine W B g),
      Descent.baseChangeMap (L := ℂ) eK.hom
          (show eK.hom ≫ genericFiberOver eSpec A = genericFiberOver eSpec B by
            dsimp only [genericFiberOver]; rw [← Category.assoc, heK_snd]) =
        (genericBaseChangeIso eSpec B).hom ≫ (AbelianScheme.toOverHom eℂ.hom).left ≫
          (genericBaseChangeIso eSpec A).inv ∧
      (∀ (q' : Spec (.of ℂ) ⟶ Spec W.functionField) {η' : Spec (.of ℂ) ⟶ W}
          (hη' : q' ≫ genericPt W = η')
          (e_η' : B.baseChange η' ≅ A.baseChange η'),
        (AbelianScheme.toOverHom e_η'.hom).left ≫ BoundaryFrame.bcFst A η' =
          pullback.lift (BoundaryFrame.bcFst B η') (BoundaryFrame.bcSnd B η' ≫ q')
            (by rw [Category.assoc, hη']; exact pullback.condition) ≫
            eK.hom ≫ pullback.fst A.toOver.hom (genericPt W) →
        have := smooth_baseChange A g η'
        have := smooth_baseChange B g η'
        have : Etale (AbelianScheme.toOverHom e_η'.hom).left := isIso_toOverHom_of_isIso e_η'.hom
        (globalHodgeLineBaseChangeIso η' A g).hom ≫
            (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_η'.hom).hom =
          (InvertibleSheaf.pullback η').map e.hom ≫
            (globalHodgeLineBaseChangeIso η' B g).hom) := by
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
    apply congrArg ((genericBaseChangeIso eSpec B).hom ≫ ·)
    rw [Category.assoc]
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
      pullback.snd A.toOver.hom (genericPt W) := by
    rw [Iso.inv_comp_eq, heK_snd]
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
      Descent.baseChangeMap (K := K) (L := ℂ)
          (fX := 𝟙 (Spec (.of K))) (fY := genericFiberOver eSpec B)
          (genericZeroOver eSpec B) (genericZeroOver_comp eSpec B) ≫ eL.hom =
        Descent.baseChangeMap (K := K) (L := ℂ)
          (fX := 𝟙 (Spec (.of K))) (fY := genericFiberOver eSpec A)
          (genericZeroOver eSpec A) (genericZeroOver_comp eSpec A) := by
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
      (by
        rw [← Descent.baseChangeMap_comp (genericZeroOver eSpec B) (genericZeroOver_comp eSpec B)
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
  have hrange : Set.range (genericPt W) ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι, genericPt_apply_eq]; exact hgen
  let jU : Spec W.functionField ⟶ U.toScheme := IsOpenImmersion.lift U.ι (genericPt W) hrange
  have hjU : jU ≫ U.ι = genericPt W := IsOpenImmersion.lift_fac ..
  refine ⟨eK, heK_snd, e, heK_bc, fun q' η' hη' e_η' he_η'_fst ↦ ?_⟩
  let p' : Spec (.of ℂ) ⟶ U.toScheme := q' ≫ jU
  have hp' : p' ≫ U.ι = η' := by dsimp only [p']; rw [Category.assoc, hjU, hη']
  subst hp'
  refine hodgeIso_eval_of_openExtension g φU H hzU e heU p' e_η' ?_
  have heB_fst : (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
      BoundaryFrame.bcFst B (p' ≫ U.ι) = BoundaryFrame.bcFst (B.baseChange U.ι) p' ≫ BoundaryFrame.bcFst B U.ι := by
    dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
    erw [AbelianScheme.toOverHom_isoMk_inv]; exact overPullbackComp_inv_left_comp_bcFst U.ι p' B
  let liftB : (B.baseChange (p' ≫ U.ι)).toScheme ⟶ pullback B.toOver.hom (genericPt W) :=
    pullback.lift (BoundaryFrame.bcFst B (p' ≫ U.ι)) (BoundaryFrame.bcSnd B (p' ≫ U.ι) ≫ q')
      (by rw [Category.assoc, ← hjU, ← Category.assoc]; exact pullback.condition)
  have hfac : (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
      liftB ≫ pbMap B.toOver jU hjU =
      BoundaryFrame.bcFst (B.baseChange U.ι) p' := by
    refine bc_hom_ext ?_ ?_
    · change _ ≫ pullback.fst _ _ = _
      simp only [liftB, Category.assoc, pbMap_fst, pullback.lift_fst, heB_fst]
    · change (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
        (liftB ≫ pbMap B.toOver jU hjU) ≫ pullback.snd B.toOver.hom U.ι = _
      rw [Category.assoc liftB, pbMap_snd, ← Category.assoc liftB, pullback.lift_snd,
        Category.assoc _ q' jU, ← Category.assoc _ (BoundaryFrame.bcSnd B (p' ≫ U.ι)),
        show (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
          BoundaryFrame.bcSnd B (p' ≫ U.ι) = BoundaryFrame.bcSnd (B.baseChange U.ι) p' from
          Over.w (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom)]
      exact (pullback.condition (f := (B.baseChange U.ι).toOver.hom) (g := p')).symm
  let pbB : pullback B.toOver.hom (genericPt W) ⟶ (B.baseChange U.ι).toScheme :=
    pbMap B.toOver jU hjU
  have hfac' : (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
      liftB ≫ pbB = BoundaryFrame.bcFst (B.baseChange U.ι) p' := hfac
  have hcφ_j : pbB ≫ φU = eK.hom ≫ pullback.fst A.toOver.hom (genericPt W) := hcφ jU hjU
  change (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
      ((AbelianScheme.toOverHom e_η'.hom).left ≫ BoundaryFrame.bcFst A (p' ≫ U.ι)) = _
  rw [he_η'_fst]
  change (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
      liftB ≫ eK.hom ≫ pullback.fst A.toOver.hom (genericPt W) = _
  rw [← hcφ_j]
  calc (AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
        liftB ≫ pbB ≫ φU
      = ((AbelianScheme.toOverHom (abelianBaseChangeCompIso B U.ι p').hom).left ≫
          liftB ≫ pbB) ≫ φU := by simp only [Category.assoc]
    _ = BoundaryFrame.bcFst (B.baseChange U.ι) p' ≫ φU := congrArg (· ≫ φU) hfac'

end HodgeExtensionSpec

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
