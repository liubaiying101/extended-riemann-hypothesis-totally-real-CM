module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherTensorBase
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Modular Pullback Isomorphisms for `UnramifiedKoecherTensor`

Breaks out `unrPAug`, `unrSAug`, `unrAW`, `unrQW`, `unrIsoAb`, `unrIsoAug`, `unrEW`, `halg_B_eq`,
and `unr_hq_spec` into small standalone declarations so `UnramifiedKoecherTensor` stays fast and
`≤ 400` LOC.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section TensorHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

def unrPAug (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme ⟶ (U.G.X c).U_ab.toScheme :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)

lemma isFinite_unrPAug (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    IsFinite (unrPAug U c) := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  exact isFinite_finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)

abbrev unrSAug (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme ⟶ Spec (.of U.G.OGlob) :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
    rmMinCompactAugBase (U.G.X c) (U.G.C_aug c)

lemma unrPAug_comp_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    unrPAug U c ≫ (U.G.X c).U_ab.ι ≫ (U.G.C c).scheme.hom = unrSAug U c := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have h_ab : rmAugNullMapToC0 (U.G.X c) (U.G.C0_aug c) ≫ (U.G.C0_aug c).scheme.hom =
      (U.G.X c).U_ab.ι ≫ (U.G.C c).scheme.hom := by
    rw [← Over.w ((U.G.C0_aug c).proj ()), ← Category.assoc, rmAugNullMapToC0_comp_proj]
    exact rmAugNullMap_snd (U.G.X c)
  dsimp only [unrPAug, unrSAug]
  rw [← h_ab, ← Category.assoc, finiteToAbelianOfRmMinCompactAug_comp, Category.assoc]

abbrev unrAW (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) : Scheme.{0} :=
  (unrPAug U c ⁻¹ᵁ W).toScheme

abbrev unrιAW (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    unrAW U c W ⟶ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme :=
  (unrPAug U c ⁻¹ᵁ W).ι

abbrev unrQW (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) : unrAW U c W ⟶ W.toScheme :=
  (unrPAug U c).resLE W (unrPAug U c ⁻¹ᵁ W) le_rfl

lemma unrQW_comp_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    unrQW U c W ≫ unrWBaseHom U c W = unrιAW U c W ≫ unrSAug U c := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  dsimp only [unrQW, unrWBaseHom, unrιAW]
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, unrPAug_comp_base]

def unrQWUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    pullback (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ⟶
      pullback (unrWBaseHom U c W) (unramifiedBaseMap U) :=
  pullback.map (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) (unrWBaseHom U c W)
    (unramifiedBaseMap U) (unrQW U c W) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, unrQW_comp_base]) (Category.comp_id _)

def unrIsoAb (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) (hW : IsAffineOpen W)
    [Algebra U.G.OGlob Γ(W.toScheme, ⊤)]
    (halg_W : algebraMap U.G.OGlob Γ(W.toScheme, ⊤) =
      (unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom) :
    pullback (unrWBaseHom U c W) (unramifiedBaseMap U) ≅
      Spec (.of (Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U)) := by
  let _ : IsAffine W.toScheme := hW
  let s_alg : Spec (.of (OUnrAlg U)) ⟶ Spec (.of U.G.OGlob) :=
    Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob (OUnrAlg U)))
  exact pullbackIsoRight' (unrWBaseHom U c W) (specOUnrIsoAlg U) (unramifiedBaseMap U) s_alg
      (specOUnrIsoAlg_hom_comp U) ≪≫
    pullbackIsoLeft' W.toScheme.isoSpec (unrWBaseHom U c W) _ s_alg
      (by rw [halg_W]; exact isoSpec_comp_base (unrWBaseHom U c W)) ≪≫
    pullbackSpecIso U.G.OGlob Γ(W.toScheme, ⊤) (OUnrAlg U)

def unrIsoAug (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) (hW : IsAffineOpen W)
    [Algebra U.G.OGlob Γ(unrAW U c W, ⊤)]
    (halg_B : algebraMap U.G.OGlob Γ(unrAW U c W, ⊤) =
      (unrιAW U c W ≫ unrSAug U c).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom) :
    pullback (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ≅
      Spec (.of (Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U)) := by
  let _ : IsFinite (unrPAug U c) := isFinite_unrPAug U c
  let _ : IsAffine (unrAW U c W) := hW.preimage (unrPAug U c)
  let s_alg : Spec (.of (OUnrAlg U)) ⟶ Spec (.of U.G.OGlob) :=
    Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob (OUnrAlg U)))
  exact pullbackIsoRight' (unrιAW U c W ≫ unrSAug U c) (specOUnrIsoAlg U) (unramifiedBaseMap U) s_alg
      (specOUnrIsoAlg_hom_comp U) ≪≫
    pullbackIsoLeft' (unrAW U c W).isoSpec (unrιAW U c W ≫ unrSAug U c) _ s_alg
      (by rw [halg_B]; exact isoSpec_comp_base (unrιAW U c W ≫ unrSAug U c)) ≪≫
    pullbackSpecIso U.G.OGlob Γ(unrAW U c W, ⊤) (OUnrAlg U)

def unrEWToAW (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    (unramifiedToUab U c ⁻¹ᵁ W).toScheme ⟶ unrAW U c W :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  IsOpenImmersion.lift (unrPAug U c ⁻¹ᵁ W).ι
    ((unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToOpen U c)
    (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨⟨_, x.2⟩, rfl⟩)

def unrEWHom (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    pullback (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ⟶
      (unramifiedToUab U c ⁻¹ᵁ W).toScheme :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let ι_AW := (unrPAug U c ⁻¹ᵁ W).ι
  let ι_aug_unr : pullback (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) ⟶ unramifiedCurve U c :=
    pullback.map (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) (unrSAug U c) (unramifiedBaseMap U)
      ι_AW (𝟙 _) (𝟙 _) (by rw [Category.comp_id]) (Category.comp_id _)
  IsOpenImmersion.lift (unramifiedToUab U c ⁻¹ᵁ W).ι ι_aug_unr <| by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (ι_aug_unr x) ∈ unramifiedToUab U c ⁻¹ᵁ W
    change unrPAug U c ((ι_aug_unr ≫ unramifiedToOpen U c) x) ∈ W
    have hfst : ι_aug_unr ≫ unramifiedToOpen U c =
        pullback.fst (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) ≫ ι_AW := by
      dsimp only [ι_aug_unr, unramifiedToOpen]; exact pullback.lift_fst _ _ _
    rw [hfst]
    exact (pullback.fst (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) x).2

def unrEWInv (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    (unramifiedToUab U c ⁻¹ᵁ W).toScheme ⟶
      pullback (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  pullback.lift (unrEWToAW U c W) ((unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToBase U c) <| by
    have hto : unrEWToAW U c W ≫ (unrPAug U c ⁻¹ᵁ W).ι =
        (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToOpen U c :=
      IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc (unrEWToAW U c W), hto, Category.assoc]
    exact congrArg ((unramifiedToUab U c ⁻¹ᵁ W).ι ≫ ·)
      (pullback.condition (f := unrSAug U c) (g := unramifiedBaseMap U))

def unrEW (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    pullback (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ≅
      (unramifiedToUab U c ⁻¹ᵁ W).toScheme where
  hom := unrEWHom U c W
  inv := unrEWInv U c W
  hom_inv_id := by
    let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let ι_AW := (unrPAug U c ⁻¹ᵁ W).ι
    have he_W_hom : unrEWHom U c W ≫ (unramifiedToUab U c ⁻¹ᵁ W).ι =
        pullback.map (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) (unrSAug U c) (unramifiedBaseMap U)
          ι_AW (𝟙 _) (𝟙 _) (by rw [Category.comp_id]) (Category.comp_id _) :=
      IsOpenImmersion.lift_fac _ _ _
    have hto_AW : unrEWToAW U c W ≫ ι_AW =
        (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToOpen U c :=
      IsOpenImmersion.lift_fac _ _ _
    have hinv_fst : unrEWInv U c W ≫ pullback.fst (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) =
        unrEWToAW U c W := pullback.lift_fst _ _ _
    have hinv_snd : unrEWInv U c W ≫ pullback.snd (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) =
        (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToBase U c := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc]
      rw [hinv_fst, ← cancel_mono ι_AW, Category.assoc, hto_AW,
        ← Category.assoc (unrEWHom U c W), he_W_hom]
      dsimp only [unramifiedToOpen]; exact pullback.lift_fst _ _ _
    · rw [Category.id_comp]
      calc (unrEWHom U c W ≫ unrEWInv U c W) ≫
            pullback.snd (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U)
          = unrEWHom U c W ≫ (unrEWInv U c W ≫
              pullback.snd (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U)) :=
            Category.assoc _ _ _
        _ = unrEWHom U c W ≫ (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToBase U c :=
            congrArg (unrEWHom U c W ≫ ·) hinv_snd
        _ = (unrEWHom U c W ≫ (unramifiedToUab U c ⁻¹ᵁ W).ι) ≫ unramifiedToBase U c :=
            (Category.assoc _ _ _).symm
        _ = pullback.map (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) (unrSAug U c)
              (unramifiedBaseMap U) ι_AW (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id]) (Category.comp_id _) ≫ unramifiedToBase U c :=
            congrArg (· ≫ unramifiedToBase U c) he_W_hom
        _ = pullback.snd (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ≫ 𝟙 _ :=
            pullback.lift_snd _ _ _
        _ = pullback.snd (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) :=
            Category.comp_id _
  inv_hom_id := (cancel_mono (unramifiedToUab U c ⁻¹ᵁ W).ι).mp <| by
    let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let ι_AW := (unrPAug U c ⁻¹ᵁ W).ι
    have he_W_hom : unrEWHom U c W ≫ (unramifiedToUab U c ⁻¹ᵁ W).ι =
        pullback.map (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) (unrSAug U c) (unramifiedBaseMap U)
          ι_AW (𝟙 _) (𝟙 _) (by rw [Category.comp_id]) (Category.comp_id _) :=
      IsOpenImmersion.lift_fac _ _ _
    have hto_AW : unrEWToAW U c W ≫ ι_AW =
        (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToOpen U c :=
      IsOpenImmersion.lift_fac _ _ _
    have hinv_fst : unrEWInv U c W ≫ pullback.fst (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) =
        unrEWToAW U c W := pullback.lift_fst _ _ _
    have hinv_snd : unrEWInv U c W ≫ pullback.snd (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) =
        (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToBase U c := pullback.lift_snd _ _ _
    have hmap_fst : pullback.map (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) (unrSAug U c)
          (unramifiedBaseMap U) ι_AW (𝟙 _) (𝟙 _) (by rw [Category.comp_id]) (Category.comp_id _) ≫
          pullback.fst (unrSAug U c) (unramifiedBaseMap U) =
        pullback.fst (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) ≫ ι_AW :=
      pullback.lift_fst _ _ _
    have hmap_snd : pullback.map (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) (unrSAug U c)
          (unramifiedBaseMap U) ι_AW (𝟙 _) (𝟙 _) (by rw [Category.comp_id]) (Category.comp_id _) ≫
          pullback.snd (unrSAug U c) (unramifiedBaseMap U) =
        pullback.snd (ι_AW ≫ unrSAug U c) (unramifiedBaseMap U) ≫ 𝟙 _ :=
      pullback.lift_snd _ _ _
    rw [Category.id_comp, Category.assoc, he_W_hom]
    apply pullback.hom_ext
    · change (unrEWInv U c W ≫ _) ≫ pullback.fst (unrSAug U c) (unramifiedBaseMap U) =
        (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToOpen U c
      rw [Category.assoc, hmap_fst, ← Category.assoc, hinv_fst, hto_AW]
    · change (unrEWInv U c W ≫ _) ≫ pullback.snd (unrSAug U c) (unramifiedBaseMap U) =
        (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToBase U c
      rw [Category.assoc, hmap_snd, Category.comp_id, hinv_snd]

lemma unrEW_hom_ι (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    (unrEW U c W).hom ≫ (unramifiedToUab U c ⁻¹ᵁ W).ι =
      pullback.map (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) (unrSAug U c)
        (unramifiedBaseMap U) (unrιAW U c W) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]) (Category.comp_id _) :=
  IsOpenImmersion.lift_fac _ _ _

lemma unrEW_inv_snd (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    (unrEW U c W).inv ≫ pullback.snd (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) =
      (unramifiedToUab U c ⁻¹ᵁ W).ι ≫ unramifiedToBase U c :=
  pullback.lift_snd _ _ _

lemma halg_B_eq (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) :
    (unrQW U c W).appTop.hom.comp
        ((unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom) =
      (unrιAW U c W ≫ unrSAug U c).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom := by
  ext r
  have h1 : (unrQW U c W).appTop.hom ((unrWBaseHom U c W).appTop.hom
      ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r)) =
      (unrQW U c W ≫ unrWBaseHom U c W).appTop.hom
        ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r) := rfl
  change (unrQW U c W).appTop.hom ((unrWBaseHom U c W).appTop.hom
      ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r)) = _
  rw [h1, unrQW_comp_base]; rfl

lemma unr_hq_spec (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) (hW : IsAffineOpen W)
    [Algebra U.G.OGlob Γ(W.toScheme, ⊤)]
    (halg_W : algebraMap U.G.OGlob Γ(W.toScheme, ⊤) =
      (unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom)
    [Algebra Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤)]
    (halg_AB : algebraMap Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤) = (unrQW U c W).appTop.hom)
    [Algebra U.G.OGlob Γ(unrAW U c W, ⊤)] [IsScalarTower U.G.OGlob Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤)] :
    let halg_B : algebraMap U.G.OGlob Γ(unrAW U c W, ⊤) =
        (unrιAW U c W ≫ unrSAug U c).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom := by
      rw [IsScalarTower.algebraMap_eq U.G.OGlob Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤),
        halg_AB, halg_W]; exact halg_B_eq U c W
    let incl_AB : Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U →ₐ[U.G.OGlob]
        Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom U.G.OGlob _ _) (AlgHom.id U.G.OGlob _)
    unrQWUnr U c W ≫ (unrIsoAb U c W hW halg_W).hom =
      (unrIsoAug U c W hW halg_B).hom ≫ Spec.map (CommRingCat.ofHom incl_AB.toRingHom) := by
  intro halg_B incl_AB
  let _ : IsFinite (unrPAug U c) := isFinite_unrPAug U c
  let _ : IsAffine W.toScheme := hW
  let _ : IsAffine (unrAW U c W) := hW.preimage (unrPAug U c)
  let R := U.G.OGlob; let S := OUnrAlg U
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  let incL_B : Γ(unrAW U c W, ⊤) →+* Γ(unrAW U c W, ⊤) ⊗[R] S :=
    (Algebra.TensorProduct.includeLeft : Γ(unrAW U c W, ⊤) →ₐ[R] Γ(unrAW U c W, ⊤) ⊗[R] S).toRingHom
  let incL_A : Γ(W.toScheme, ⊤) →+* Γ(W.toScheme, ⊤) ⊗[R] S :=
    (Algebra.TensorProduct.includeLeft : Γ(W.toScheme, ⊤) →ₐ[R] Γ(W.toScheme, ⊤) ⊗[R] S).toRingHom
  let incR_B : S →+* Γ(unrAW U c W, ⊤) ⊗[R] S :=
    (Algebra.TensorProduct.includeRight : S →ₐ[R] Γ(unrAW U c W, ⊤) ⊗[R] S).toRingHom
  let incR_A : S →+* Γ(W.toScheme, ⊤) ⊗[R] S :=
    (Algebra.TensorProduct.includeRight : S →ₐ[R] Γ(W.toScheme, ⊤) ⊗[R] S).toRingHom
  apply pullback.hom_ext
  · have hfst_aug : (unrIsoAug U c W hW halg_B).inv ≫
        pullback.fst (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) =
        Spec.map (CommRingCat.ofHom incL_B) ≫ (unrAW U c W).isoSpec.inv := by
      dsimp only [unrIsoAug, Iso.trans_inv, pullbackIsoLeft', pullbackIsoRight']
      rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id,
        pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]; rfl
    have hfst_ab : (unrIsoAb U c W hW halg_W).inv ≫
        pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U) =
        Spec.map (CommRingCat.ofHom incL_A) ≫ W.toScheme.isoSpec.inv := by
      dsimp only [unrIsoAb, Iso.trans_inv, pullbackIsoLeft', pullbackIsoRight']
      rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id,
        pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]; rfl
    have h_nat : (unrAW U c W).isoSpec.inv ≫ unrQW U c W =
        Spec.map (unrQW U c W).appTop ≫ W.toScheme.isoSpec.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc (unrAW U c W).isoSpec.hom, Iso.eq_comp_inv]
      simp only [Scheme.isoSpec_hom]
      exact Scheme.toSpecΓ_naturality (unrQW U c W)
    calc ((unrIsoAug U c W hW halg_B).inv ≫ unrQWUnr U c W) ≫
          pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U)
        = (unrIsoAug U c W hW halg_B).inv ≫
            pullback.fst (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ≫ unrQW U c W := by
            rw [Category.assoc]; congr 1; dsimp only [unrQWUnr]; exact pullback.lift_fst _ _ _
      _ = Spec.map (CommRingCat.ofHom incL_B) ≫ ((unrAW U c W).isoSpec.inv ≫ unrQW U c W) := by
            rw [← Category.assoc, hfst_aug, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom incL_B) ≫ Spec.map (unrQW U c W).appTop ≫ W.toScheme.isoSpec.inv := by
            rw [h_nat]
      _ = Spec.map (CommRingCat.ofHom incl_AB.toRingHom) ≫
            Spec.map (CommRingCat.ofHom incL_A) ≫ W.toScheme.isoSpec.inv := by
            rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
            congr 1; rw [← CommRingCat.ofHom_comp]; congr 1; ext a
            simp only [incL_A, incL_B, incl_AB, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
              RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Algebra.TensorProduct.includeLeft_apply]
            change ((unrQW U c W).appTop.hom a) ⊗ₜ[U.G.OGlob] (1 : OUnrAlg U) =
              incl_AB (a ⊗ₜ[U.G.OGlob] (1 : OUnrAlg U))
            rw [Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', halg_AB,
              AlgHom.id_apply]
      _ = (Spec.map (CommRingCat.ofHom incl_AB.toRingHom) ≫ (unrIsoAb U c W hW halg_W).inv) ≫
            pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U) := by
            rw [Category.assoc, ← hfst_ab]
  · have hsnd_aug : (unrIsoAug U c W hW halg_B).inv ≫
        pullback.snd (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) =
        Spec.map (CommRingCat.ofHom incR_B) ≫ (specOUnrIsoAlg U).inv := by
      dsimp only [unrIsoAug, Iso.trans_inv, pullbackIsoLeft', pullbackIsoRight']
      rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.comp_id, ← Category.assoc, pullbackSpecIso_inv_snd]; rfl
    have hsnd_ab : (unrIsoAb U c W hW halg_W).inv ≫
        pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U) =
        Spec.map (CommRingCat.ofHom incR_A) ≫ (specOUnrIsoAlg U).inv := by
      dsimp only [unrIsoAb, Iso.trans_inv, pullbackIsoLeft', pullbackIsoRight']
      rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.comp_id, ← Category.assoc, pullbackSpecIso_inv_snd]; rfl
    calc ((unrIsoAug U c W hW halg_B).inv ≫ unrQWUnr U c W) ≫
          pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U)
        = (unrIsoAug U c W hW halg_B).inv ≫
            pullback.snd (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) := by
            rw [Category.assoc]; congr 1
            dsimp only [unrQWUnr]; exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      _ = Spec.map (CommRingCat.ofHom incR_B) ≫ (specOUnrIsoAlg U).inv := hsnd_aug
      _ = Spec.map (CommRingCat.ofHom incl_AB.toRingHom) ≫
            Spec.map (CommRingCat.ofHom incR_A) ≫ (specOUnrIsoAlg U).inv := by
            rw [← Category.assoc, ← Spec.map_comp]
            congr 1; rw [← CommRingCat.ofHom_comp]; congr 1; ext s
            simp only [incR_A, incR_B, incl_AB, CommRingCat.hom_ofHom,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Algebra.TensorProduct.includeRight_apply]
            change (1 : Γ(unrAW U c W, ⊤)) ⊗ₜ[U.G.OGlob] s =
              incl_AB ((1 : Γ(W.toScheme, ⊤)) ⊗ₜ[U.G.OGlob] s)
            rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      _ = (Spec.map (CommRingCat.ofHom incl_AB.toRingHom) ≫ (unrIsoAb U c W hW halg_W).inv) ≫
            pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U) := by
            rw [Category.assoc, ← hsnd_ab]

end TensorHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
