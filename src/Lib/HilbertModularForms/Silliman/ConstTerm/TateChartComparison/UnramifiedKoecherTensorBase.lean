module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamond
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedBirationalData
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Pullback Open Immersions & Diamond-Free `OUnrAlg` Wrapper

1. `isFinite_resLE_of_open` and `isIso_resLE_of_le_bir`: restriction of a finite / birational
   morphism `p_aug` to an open `W ≤ U_ab`.
2. `OUnrAlg`: wrapper type around `U.S.OUnr` with unique `Algebra U.G.OGlob (OUnrAlg U)` instance
   (avoiding `AdicCompletion.instModuleOfIsScalarTower` tensor-product diamonds), plus `pullbackIsoRight'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open scoped Classical NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section OpenPullbacks

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma isFinite_resLE_of_open {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (W : Y.Opens) : IsFinite (f.resLE W (f ⁻¹ᵁ W) le_rfl) := by
  let q := f.resLE W (f ⁻¹ᵁ W) le_rfl
  have hpb : IsPullback (f ⁻¹ᵁ W).ι q f W.ι := by
    have hrange (s : PullbackCone f W.ι) :
        Set.range s.fst.base ⊆ Set.range (f ⁻¹ᵁ W).ι.base := by
      rintro _ ⟨x, rfl⟩
      rw [(f ⁻¹ᵁ W).range_ι]
      change f (s.fst x) ∈ W
      rw [← Scheme.Hom.comp_apply, s.condition, Scheme.Hom.comp_apply,
        ← SetLike.mem_coe, ← W.range_ι]
      exact ⟨s.snd x, rfl⟩
    refine ⟨⟨(Scheme.Hom.resLE_comp_ι f le_rfl).symm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ IsOpenImmersion.lift (f ⁻¹ᵁ W).ι s.fst (hrange s))
      (fun s ↦ IsOpenImmersion.lift_fac _ _ _)
      (fun s ↦ (cancel_mono W.ι).mp <| by
        rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
          IsOpenImmersion.lift_fac, s.condition])
      (fun s m hm1 _ ↦ (cancel_mono (f ⁻¹ᵁ W).ι).mp <| by
        rw [IsOpenImmersion.lift_fac]; exact hm1)⟩⟩
  exact MorphismProperty.of_isPullback hpb inferInstance

lemma isIso_resLE_of_le_bir (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (B : BirationalFiniteToAbelianData U c)
    {W : (U.G.X c).U_ab.toScheme.Opens} (hW_bir : W ≤ B.W_ab) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let p_aug := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
    IsIso (p_aug.resLE W (p_aug ⁻¹ᵁ W) le_rfl) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let p_aug := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
  let p_W := p_aug.resLE B.W_ab (p_aug ⁻¹ᵁ B.W_ab) le_rfl
  let : IsIso p_W := B.hW_ab_iso
  let q_W := p_aug.resLE W (p_aug ⁻¹ᵁ W) le_rfl
  let i_ab : W.toScheme ⟶ B.W_ab.toScheme := (U.G.X c).U_ab.toScheme.homOfLE hW_bir
  let i_aug : (p_aug ⁻¹ᵁ W).toScheme ⟶ (p_aug ⁻¹ᵁ B.W_ab).toScheme :=
    Scheme.homOfLE _ (p_aug.preimage_mono hW_bir)
  have hpb : IsPullback i_aug q_W p_W i_ab := by
    have hcomm : i_aug ≫ p_W = q_W ≫ i_ab := (cancel_mono B.W_ab.ι).mp <| by
      dsimp only [i_aug, p_W, q_W, i_ab]
      rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι,
        Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
    have h1 (s : PullbackCone p_W i_ab) :
        (s.fst ≫ (p_aug ⁻¹ᵁ B.W_ab).ι) ≫ p_aug = (s.snd ≫ i_ab) ≫ B.W_ab.ι := by
      rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι p_aug le_rfl, ← Category.assoc,
        s.condition, Category.assoc]
    have hrange (s : PullbackCone p_W i_ab) :
        Set.range (s.fst ≫ (p_aug ⁻¹ᵁ B.W_ab).ι).base ⊆ Set.range (p_aug ⁻¹ᵁ W).ι.base := by
      rintro _ ⟨x, rfl⟩
      rw [(p_aug ⁻¹ᵁ W).range_ι]
      change p_aug ((s.fst ≫ (p_aug ⁻¹ᵁ B.W_ab).ι) x) ∈ W
      rw [← Scheme.Hom.comp_apply, h1 s, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Hom.comp_apply, ← SetLike.mem_coe, ← W.range_ι]
      exact ⟨s.snd x, rfl⟩
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ IsOpenImmersion.lift (p_aug ⁻¹ᵁ W).ι (s.fst ≫ (p_aug ⁻¹ᵁ B.W_ab).ι) (hrange s))
      (fun s ↦ (cancel_mono (p_aug ⁻¹ᵁ B.W_ab).ι).mp <| by
        rw [Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac])
      (fun s ↦ (cancel_mono W.ι).mp <| by
        rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, IsOpenImmersion.lift_fac,
          h1 s, Category.assoc, Scheme.homOfLE_ι])
      (fun s m hm1 _ ↦ (cancel_mono (p_aug ⁻¹ᵁ W).ι).mp <| by
        rw [IsOpenImmersion.lift_fac, ← hm1, Category.assoc, Scheme.homOfLE_ι])⟩⟩
  exact MorphismProperty.of_isPullback hpb inferInstance

end OpenPullbacks

section UnrAlgWrapper

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Opaque type alias for `U.S.OUnr` carrying a unique `Algebra U.G.OGlob` instance via `U.S.toUnr`,
avoiding `Module U.G.OGlob U.S.OUnr` diamonds against `AdicCompletion.instModuleOfIsScalarTower`. -/
def OUnrAlg (U : S7CommonUnramifiedSetup P p m_aux hpm) : Type := U.S.OUnr

instance (U : S7CommonUnramifiedSetup P p m_aux hpm) : CommRing (OUnrAlg U) :=
  inferInstanceAs (CommRing U.S.OUnr)

instance (U : S7CommonUnramifiedSetup P p m_aux hpm) : Algebra U.G.OGlob (OUnrAlg U) :=
  U.S.toUnr.toAlgebra

/-- Canonical ring isomorphism `OUnrAlg U ≃+* U.S.OUnr`. -/
def oUnrAlgEquiv (U : S7CommonUnramifiedSetup P p m_aux hpm) : OUnrAlg U ≃+* U.S.OUnr :=
  RingEquiv.refl _

/-- Spec isomorphism `Spec (.of U.S.OUnr) ≅ Spec (.of (OUnrAlg U))` over `Spec (.of U.G.OGlob)`. -/
def specOUnrIsoAlg (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    Spec (.of U.S.OUnr) ≅ Spec (.of (OUnrAlg U)) :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (oUnrAlgEquiv U)).op

lemma specOUnrIsoAlg_hom_comp (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    (specOUnrIsoAlg U).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob (OUnrAlg U))) =
      unramifiedBaseMap U := by
  dsimp only [specOUnrIsoAlg, unramifiedBaseMap]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]; rfl

def pullbackIsoRight' {X Y₁ Y₂ Z : Scheme.{0}} (f : X ⟶ Z) (e : Y₁ ≅ Y₂)
    (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z) (h : e.hom ≫ g₂ = g₁) :
    pullback f g₁ ≅ pullback f g₂ where
  hom := pullback.map f g₁ f g₂ (𝟙 _) e.hom (𝟙 _) (Category.comp_id _) (by rw [Category.comp_id, h])
  inv := pullback.map f g₂ f g₁ (𝟙 _) e.inv (𝟙 _) (Category.comp_id _)
    (by rw [Category.comp_id, ← h, Iso.inv_hom_id_assoc])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

def unrWBaseHom (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) : W.toScheme ⟶ Spec (.of U.G.OGlob) :=
  W.ι ≫ (U.G.X c).U_ab.ι ≫ (U.G.C c).scheme.hom

def unrEvalPtW (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) {τ : HilbertHalfSpace F}
    (q_W : Spec (.of ℂ) ⟶ W.toScheme) (hqW : q_W ≫ W.ι = (U.G.X c).ηU τ) :
    letI : Algebra U.G.OGlob Γ(W.toScheme, ⊤) :=
      ((unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom).toAlgebra
    letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
    Γ(W.toScheme, ⊤) →ₐ[U.G.OGlob] ℂ :=
  letI : Algebra U.G.OGlob Γ(W.toScheme, ⊤) :=
    ((unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom).toAlgebra
  letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
  { toRingHom := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp q_W.appTop.hom
    commutes' := fun r ↦ by
      have hcomp : q_W ≫ unrWBaseHom U c W = Spec.map (CommRingCat.ofHom U.G.ιO) := by
        change (q_W ≫ W.ι) ≫ (U.G.X c).U_ab.ι ≫ (U.G.C c).scheme.hom = _
        rw [hqW, ← Category.assoc, (U.G.X c).ηU_eq, ((U.G.C c).point τ).w]; rfl
      have hcomp_app : q_W.appTop.hom ((unrWBaseHom U c W).appTop.hom
          ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r)) =
          (q_W ≫ unrWBaseHom U c W).appTop.hom ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r) := rfl
      change (Scheme.ΓSpecIso (.of ℂ)).hom.hom
        (q_W.appTop.hom ((unrWBaseHom U c W).appTop.hom
          ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r))) = U.G.ιO r
      rw [hcomp_app, hcomp]
      have hnat : (Spec.map (CommRingCat.ofHom U.G.ιO)).appTop.hom
          ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r) =
          (Scheme.ΓSpecIso (.of ℂ)).inv.hom (U.G.ιO r) :=
        ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom U.G.ιO)).symm r
      rw [hnat]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (U.G.ιO r) }

def unrEvalPtAlg (U : S7CommonUnramifiedSetup P p m_aux hpm) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
    OUnrAlg U →ₐ[U.G.OGlob] ℂ :=
  letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
  { toRingHom := φO.comp (oUnrAlgEquiv U).toRingHom
    commutes' := fun r ↦ RingHom.congr_fun hφO r }

lemma specPtEval_comp_map {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (q : Spec (.of ℂ) ⟶ Spec (.of R₂)) (f : R₁ →+* R₂) (x : R₁) :
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom (q.appTop.hom ((Scheme.ΓSpecIso (.of R₂)).inv.hom (f x))) =
      (Scheme.ΓSpecIso (.of ℂ)).hom.hom ((q ≫ Spec.map (CommRingCat.ofHom f)).appTop.hom
        ((Scheme.ΓSpecIso (.of R₁)).inv.hom x)) := by
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)) x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hnat
  rw [hnat]; rfl

lemma specPtEval_isoSpec_hom {X_s : Scheme.{0}} [IsAffine X_s]
    (q : Spec (.of ℂ) ⟶ X_s) (a : Γ(X_s, ⊤)) :
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom ((q ≫ X_s.isoSpec.hom).appTop.hom
      ((Scheme.ΓSpecIso (.of Γ(X_s, ⊤))).inv.hom a)) =
      (Scheme.ΓSpecIso (.of ℂ)).hom.hom (q.appTop.hom a) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.isoSpec_hom,
    Scheme.toSpecΓ_appTop]
  have hinv := ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(X_s, ⊤)).inv_hom_id a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply, RingHom.id_apply] at hinv
  erw [hinv]

lemma specPtEval_specMap {R₁ : Type} [CommRing R₁] (φ : R₁ →+* ℂ) (s : R₁) :
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom
      ((Spec.map (CommRingCat.ofHom φ)).appTop.hom ((Scheme.ΓSpecIso (.of R₁)).inv.hom s)) = φ s := by
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm s
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hnat
  rw [hnat]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id _

end UnrAlgWrapper

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
