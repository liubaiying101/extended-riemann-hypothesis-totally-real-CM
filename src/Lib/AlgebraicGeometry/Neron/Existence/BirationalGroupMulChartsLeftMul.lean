module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsPb
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Associativity on Opens and Fibrewise Left-Multiplication Charts (BLR §5.2)

Proves `assoc_open_mul_eq` and constructs the fibrewise left-multiplication open
isomorphism `leftMulIso`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

lemma assoc_open_mul_eq [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) {Z : Scheme.{u}} {t : Z ⟶ S} (b u z : Z ⟶ X.left)
    (hb : b ≫ X.hom = t) (hu : u ≫ X.hom = t) (hz : z ≫ X.hom = t)
    (m₁ mL m₂ mR : Z ⟶ L.mulDom.toScheme)
    (hm₁ : m₁ ≫ L.mulDom.ι = pullback.lift b u (hb.trans hu.symm))
    (hmL : mL ≫ L.mulDom.ι = pullback.lift (m₁ ≫ L.mulHom) z (by
      rw [Category.assoc, L.mulOver, reassoc_of% hm₁, ← Over.w (fst X X), ← Category.assoc,
        Over.fst_left, pullback.lift_fst]; exact hb.trans hz.symm))
    (hm₂ : m₂ ≫ L.mulDom.ι = pullback.lift u z (hu.trans hz.symm))
    (hmR : mR ≫ L.mulDom.ι = pullback.lift b (m₂ ≫ L.mulHom) (by
      rw [Category.assoc, L.mulOver, reassoc_of% hm₂, ← Over.w (fst X X), ← Category.assoc,
        Over.fst_left, pullback.lift_fst]; exact hb.trans hu.symm)) :
    mL ≫ L.mulHom = mR ≫ L.mulHom := by
  let T := (X ⊗ X) ⊗ X
  let p12 := (CartesianMonoidalCategory.fst (X ⊗ X) X).left
  let p3 := (CartesianMonoidalCategory.snd (X ⊗ X) X).left
  let p1 := (α_ X X X).hom.left ≫ (CartesianMonoidalCategory.fst X (X ⊗ X)).left
  let p23 := (α_ X X X).hom.left ≫ (CartesianMonoidalCategory.snd X (X ⊗ X)).left
  let V₁ := p12 ⁻¹ᵁ L.mulDom; let V₂ := p23 ⁻¹ᵁ L.mulDom
  let g₁ : V₁.toScheme ⟶ (X ⊗ X).left := pullback.lift ((p12 ∣_ L.mulDom) ≫ L.mulHom) (V₁.ι ≫ p3)
    (by rw [Category.assoc, L.mulOver, morphismRestrict_ι_assoc, Over.w, Category.assoc, Over.w])
  let g₂ : V₂.toScheme ⟶ (X ⊗ X).left := pullback.lift (V₂.ι ≫ p1) ((p23 ∣_ L.mulDom) ≫ L.mulHom)
    (by symm; rw [Category.assoc, L.mulOver, morphismRestrict_ι_assoc, Category.assoc, Over.w, Over.w]
        dsimp only [p1]; rw [Category.assoc, Category.assoc, Over.w, Over.w])
  let Ω₁ := V₁.ι ''ᵁ (g₁ ⁻¹ᵁ L.mulDom); let Ω₂ := V₂.ι ''ᵁ (g₂ ⁻¹ᵁ L.mulDom); let Ω := Ω₁ ⊓ Ω₂
  let lhs : Ω₁.toScheme ⟶ X.left := (V₁.ι.isoImage _).inv ≫ (g₁ ∣_ L.mulDom) ≫ L.mulHom
  let rhs : Ω₂.toScheme ⟶ X.left := (V₂.ι.isoImage _).inv ≫ (g₂ ∣_ L.mulDom) ≫ L.mulHom
  have hEval : ∀ {p : T.left ⟶ (X ⊗ X).left} {g : (p ⁻¹ᵁ L.mulDom).toScheme ⟶ (X ⊗ X).left}
      {W : Scheme.{u}} (φ : W ⟶ T.left) (m : W ⟶ L.mulDom.toScheme)
      (hV : Set.range φ ⊆ Set.range (p ⁻¹ᵁ L.mulDom).ι),
      IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV ≫ g = m ≫ L.mulDom.ι →
      ∃ hΩ : Set.range φ ⊆ Set.range ((p ⁻¹ᵁ L.mulDom).ι ''ᵁ (g ⁻¹ᵁ L.mulDom)).ι,
        IsOpenImmersion.lift _ φ hΩ ≫ ((p ⁻¹ᵁ L.mulDom).ι.isoImage _).inv ≫ (g ∣_ L.mulDom) ≫ L.mulHom =
          m ≫ L.mulHom := fun {p g W} φ m hV hfg ↦ by
    have hΩ : Set.range φ ⊆ Set.range ((p ⁻¹ᵁ L.mulDom).ι ''ᵁ (g ⁻¹ᵁ L.mulDom)).ι := by
      rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]
      exact ⟨IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV w,
        show (IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV ≫ g) w ∈ L.mulDom by
          rw [hfg, Scheme.Hom.comp_apply]; exact (m w).2,
        congrArg (fun ψ : W ⟶ T.left ↦ ψ w) (IsOpenImmersion.lift_fac (p ⁻¹ᵁ L.mulDom).ι φ hV)⟩
    refine ⟨hΩ, ?_⟩; rw [← Category.assoc, ← Category.assoc]; congr 1
    have hlift : IsOpenImmersion.lift _ φ hΩ ≫ ((p ⁻¹ᵁ L.mulDom).ι.isoImage _).inv ≫
        (g ⁻¹ᵁ L.mulDom).ι = IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV := by
      rw [← cancel_mono (p ⁻¹ᵁ L.mulDom).ι, Category.assoc, Category.assoc,
        Scheme.Hom.isoImage_inv_ι, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
    rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Category.assoc (IsOpenImmersion.lift _ _ _), hlift, hfg]
  have hV_of : ∀ {p : T.left ⟶ (X ⊗ X).left} {W : Scheme.{u}} {φ : W ⟶ T.left},
      Set.range (φ ≫ p) ⊆ Set.range L.mulDom.ι → Set.range φ ⊆ Set.range (p ⁻¹ᵁ L.mulDom).ι :=
    fun {p W φ} h _ ⟨w, hw⟩ ↦ by
      subst hw; rw [Scheme.Opens.range_ι]; change (φ ≫ p) w ∈ (L.mulDom : Set _)
      rw [← Scheme.Opens.range_ι]; exact h ⟨w, rfl⟩
  obtain ⟨hA₁, heA₁⟩ := hEval (p := p12) (g := g₁) L.assocDom.ι
    (IsOpenImmersion.lift L.mulDom.ι _ L.assocOuterLeftIn) (hV_of L.assocLeftIn)
    (pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, Category.assoc, IsOpenImmersion.lift_fac_assoc,
            pullback.lift_fst, ← Category.assoc]
          congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι,
            IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac])
      (by rw [Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac_assoc,
            Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_snd]))
  obtain ⟨hA₂, heA₂⟩ := hEval (p := p23) (g := g₂) L.assocDom.ι
    (IsOpenImmersion.lift L.mulDom.ι _ L.assocOuterRightIn) (hV_of L.assocRightIn)
    (pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, IsOpenImmersion.lift_fac_assoc,
            Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_fst])
      (by rw [Category.assoc, pullback.lift_snd, Category.assoc, IsOpenImmersion.lift_fac_assoc,
            pullback.lift_snd, ← Category.assoc]
          congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι,
            IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac]))
  have hA : L.assocDom ≤ Ω := le_inf
    (fun x hx ↦ by change x ∈ (Ω₁ : Set _); rw [← Scheme.Opens.range_ι]; exact hA₁ ⟨⟨x, hx⟩, rfl⟩)
    (fun x hx ↦ by change x ∈ (Ω₂ : Set _); rw [← Scheme.Opens.range_ι]; exact hA₂ ⟨⟨x, hx⟩, rfl⟩)
  have : IsReduced (X ⊗ X).left := (pullback.fst X.hom X.hom).isReduced_of_smooth
  have : IsReduced T.left := (pullback.fst (X ⊗ X).hom X.hom).isReduced_of_smooth
  have : IsSchemeTheoreticallyDominant (T.left.homOfLE hA) :=
    Opens.isSchemeTheoreticallyDominant_homOfLE (L.sDense_assocDom.dense.closure_eq.symm ▸ Set.subset_univ _) hA
  have hΩeq : T.left.homOfLE (inf_le_left : Ω ≤ Ω₁) ≫ lhs = T.left.homOfLE inf_le_right ≫ rhs := by
    refine TauCeti.ext_of_isSchemeTheoreticallyDominant (T.left.homOfLE hA) X.hom ?_ ?_
    · rw [Category.assoc, show lhs ≫ X.hom = Ω₁.ι ≫ T.hom by
        dsimp only [lhs]; rw [Category.assoc, Category.assoc, L.mulOver, morphismRestrict_ι_assoc,
          ← Over.w (snd X X), reassoc_of% (show g₁ ≫ prodSnd X = V₁.ι ≫ p3 from pullback.lift_snd _ _ _),
          Over.w, Scheme.Hom.isoImage_inv_ι_assoc], Scheme.homOfLE_ι_assoc, Category.assoc,
        show rhs ≫ X.hom = Ω₂.ι ≫ T.hom by
        dsimp only [rhs]; rw [Category.assoc, Category.assoc, L.mulOver, morphismRestrict_ι_assoc,
          ← Over.w (fst X X), reassoc_of% (show g₂ ≫ prodFst X = V₂.ι ≫ p1 from pullback.lift_fst _ _ _),
          Category.assoc, Over.w, Over.w, Scheme.Hom.isoImage_inv_ι_assoc], Scheme.homOfLE_ι_assoc]
    · rw [Scheme.homOfLE_homOfLE_assoc, Scheme.homOfLE_homOfLE_assoc,
        show T.left.homOfLE (hA.trans inf_le_left) = IsOpenImmersion.lift Ω₁.ι L.assocDom.ι hA₁ by
          rw [← cancel_mono Ω₁.ι, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac],
        show T.left.homOfLE (hA.trans inf_le_right) = IsOpenImmersion.lift Ω₂.ι L.assocDom.ι hA₂ by
          rw [← cancel_mono Ω₂.ι, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac], heA₁, heA₂]
      exact L.assoc_eq
  let σ : Z ⟶ T.left := pullback.lift (pullback.lift b u (hb.trans hu.symm)) z (by
    rw [← Over.w (fst X X), ← Category.assoc, Over.fst_left, pullback.lift_fst]; exact hb.trans hz.symm)
  have hσ12 : σ ≫ p12 = pullback.lift b u (hb.trans hu.symm) := pullback.lift_fst _ _ _
  have hσ3 : σ ≫ p3 = z := pullback.lift_snd _ _ _
  have hp1_eq : p1 = p12 ≫ prodFst X := by
    simpa only [p1, p12, prodFst, ← Over.comp_left] using congrArg Over.Hom.left (associator_hom_fst X X X)
  have hp23_fst : p23 ≫ prodFst X = p12 ≫ prodSnd X := by
    simpa only [p23, p12, prodFst, prodSnd, ← Over.comp_left, Category.assoc] using
      congrArg Over.Hom.left (associator_hom_snd_fst X X X)
  have hp23_snd : p23 ≫ prodSnd X = p3 := by
    simpa only [p23, p3, prodSnd, ← Over.comp_left, Category.assoc] using
      congrArg Over.Hom.left (associator_hom_snd_snd X X X)
  have hσ1 : σ ≫ p1 = b := by
    rw [hp1_eq, ← Category.assoc, hσ12]; dsimp only [prodFst]; rw [Over.fst_left, pullback.lift_fst]
  have hσ23 : σ ≫ p23 = pullback.lift u z (hu.trans hz.symm) := pullback.hom_ext
    (by rw [Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, hp23_fst,
          ← Category.assoc, hσ12]; dsimp only [prodSnd, prodFst]
        rw [Over.snd_left, Over.fst_left, pullback.lift_snd, pullback.lift_fst])
    (by rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, hp23_snd, hσ3]
        dsimp only [prodSnd]; rw [Over.snd_left, pullback.lift_snd])
  have hσV₁ : Set.range σ ⊆ Set.range V₁.ι := hV_of (by rw [hσ12, ← hm₁]; rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩)
  have hσV₂ : Set.range σ ⊆ Set.range V₂.ι := hV_of (by rw [hσ23, ← hm₂]; rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩)
  obtain ⟨hZ₁, heZ₁⟩ := hEval (p := p12) (g := g₁) σ mL hσV₁ (pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Category.assoc, reassoc_of% hmL, pullback.lift_fst, ← Category.assoc _ _ L.mulHom]
        congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
          hσ12, hm₁])
    (by rw [Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac_assoc, hσ3, hmL, pullback.lift_snd]))
  obtain ⟨hZ₂, heZ₂⟩ := hEval (p := p23) (g := g₂) σ mR hσV₂ (pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, IsOpenImmersion.lift_fac_assoc, hσ1, hmR, pullback.lift_fst])
    (by rw [Category.assoc, pullback.lift_snd, Category.assoc, reassoc_of% hmR, pullback.lift_snd, ← Category.assoc _ _ L.mulHom]
        congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
          hσ23, hm₂]))
  have hZΩ : Set.range σ ⊆ Set.range Ω.ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]
    exact ⟨by rw [← Scheme.Opens.range_ι]; exact hZ₁ ⟨w, rfl⟩,
           by rw [← Scheme.Opens.range_ι]; exact hZ₂ ⟨w, rfl⟩⟩
  rw [← heZ₁, ← heZ₂,
    ← show IsOpenImmersion.lift Ω.ι σ hZΩ ≫ T.left.homOfLE inf_le_left = IsOpenImmersion.lift Ω₁.ι σ hZ₁ by
      rw [← cancel_mono Ω₁.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac],
    ← show IsOpenImmersion.lift Ω.ι σ hZΩ ≫ T.left.homOfLE inf_le_right = IsOpenImmersion.lift Ω₂.ι σ hZ₂ by
      rw [← cancel_mono Ω₂.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac],
    Category.assoc, Category.assoc, hΩeq]


def prodSndOpenLift {K : Scheme.{u}} (X_K : Over K)
    {A B : X_K.left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ X_K.hom = A.ι ≫ X_K.hom) :
    (prodSnd X_K ⁻¹ᵁ A).toScheme ⟶ (X_K ⊗ X_K).left :=
  let sndA := IsOpenImmersion.lift A.ι ((prodSnd X_K ⁻¹ᵁ A).ι ≫ prodSnd X_K)
    (preimage_range_subset (prodSnd X_K) A)
  pullback.lift ((prodSnd X_K ⁻¹ᵁ A).ι ≫ prodFst X_K) (sndA ≫ φ ≫ B.ι) (by
    rw [Category.assoc, Category.assoc, Category.assoc φ, hφ, ← Category.assoc sndA,
      show sndA ≫ A.ι = (prodSnd X_K ⁻¹ᵁ A).ι ≫ prodSnd X_K from IsOpenImmersion.lift_fac _ _ _,
      Category.assoc, Over.w, Over.w])

lemma prodSndOpenLift_range {K : Scheme.{u}} (X_K : Over K)
    {A B : X_K.left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ X_K.hom = A.ι ≫ X_K.hom) :
    Set.range (prodSndOpenLift X_K φ hφ) ⊆ Set.range (prodSnd X_K ⁻¹ᵁ B).ι := by
  rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; change prodSnd X_K (prodSndOpenLift X_K φ hφ u) ∈ B
  rw [← Scheme.Hom.comp_apply]; dsimp only [prodSndOpenLift]
  rw [show pullback.lift _ _ _ ≫ prodSnd X_K = _ ≫ φ ≫ B.ι from pullback.lift_snd _ _ _,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact (φ _).2

def prodSndOpenMap {K : Scheme.{u}} (X_K : Over K)
    {A B : X_K.left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ X_K.hom = A.ι ≫ X_K.hom) :
    (prodSnd X_K ⁻¹ᵁ A).toScheme ⟶ (prodSnd X_K ⁻¹ᵁ B).toScheme :=
  IsOpenImmersion.lift (prodSnd X_K ⁻¹ᵁ B).ι (prodSndOpenLift X_K φ hφ)
    (prodSndOpenLift_range X_K φ hφ)

lemma prodSndOpenMap_fst {K : Scheme.{u}} (X_K : Over K)
    {A B : X_K.left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ X_K.hom = A.ι ≫ X_K.hom) :
    prodSndOpenMap X_K φ hφ ≫ (prodSnd X_K ⁻¹ᵁ B).ι ≫ prodFst X_K =
      (prodSnd X_K ⁻¹ᵁ A).ι ≫ prodFst X_K := by
  have h1 : prodSndOpenMap X_K φ hφ ≫ (prodSnd X_K ⁻¹ᵁ B).ι = prodSndOpenLift X_K φ hφ :=
    IsOpenImmersion.lift_fac _ _ _
  rw [← Category.assoc, h1]; dsimp only [prodSndOpenLift]; exact pullback.lift_fst _ _ _

lemma prodSndOpenMap_snd {K : Scheme.{u}} (X_K : Over K)
    {A B : X_K.left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ X_K.hom = A.ι ≫ X_K.hom) :
    prodSndOpenMap X_K φ hφ ≫ (prodSnd X_K ⁻¹ᵁ B).ι ≫ prodSnd X_K =
      IsOpenImmersion.lift A.ι ((prodSnd X_K ⁻¹ᵁ A).ι ≫ prodSnd X_K)
        (preimage_range_subset (prodSnd X_K) A) ≫ φ ≫ B.ι := by
  have h1 : prodSndOpenMap X_K φ hφ ≫ (prodSnd X_K ⁻¹ᵁ B).ι = prodSndOpenLift X_K φ hφ :=
    IsOpenImmersion.lift_fac _ _ _
  rw [← Category.assoc, h1]; dsimp only [prodSndOpenLift]; exact pullback.lift_snd _ _ _

abbrev leftMulSrc (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (pbScheme X s).left.Opens :=
  leftGraph (X := pbScheme X s) ⟨y, hy⟩ ⁻¹ᵁ (pbπXX X s ⁻¹ᵁ L.leftShear.source)

abbrev leftMulTgt (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (pbScheme X s).left.Opens :=
  leftGraph (X := pbScheme X s) ⟨y, hy⟩ ⁻¹ᵁ (pbπXX X s ⁻¹ᵁ L.leftShear.target)

lemma leftGraph_eq_of_pb {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _)
    {A B : ((pbScheme X s) ⊗ (pbScheme X s)).left.Opens} (ψ : A.toScheme ⟶ B.toScheme)
    (resA : (leftGraph (X := pbScheme X s) ⟨y, hy⟩ ⁻¹ᵁ A).toScheme ⟶ A.toScheme)
    (hresA : resA ≫ A.ι = (leftGraph (X := pbScheme X s) ⟨y, hy⟩ ⁻¹ᵁ A).ι ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩)
    (hψo : ψ ≫ B.ι ≫ (pbScheme X s ⊗ pbScheme X s).hom = A.ι ≫ (pbScheme X s ⊗ pbScheme X s).hom)
    (hψf : ψ ≫ B.ι ≫ prodFst (pbScheme X s) = A.ι ≫ prodFst (pbScheme X s)) :
    (resA ≫ ψ ≫ B.ι ≫ prodSnd (pbScheme X s)) ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩ =
      resA ≫ ψ ≫ B.ι := by
  let X_K := pbScheme X s; let γy := leftGraph (X := X_K) ⟨y, hy⟩
  have hγy_fst : γy ≫ prodFst X_K = X_K.hom ≫ y := pullback.lift_fst _ _ _
  have hγy_snd : γy ≫ prodSnd X_K = 𝟙 X_K.left := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · have hh : (resA ≫ ψ ≫ B.ι ≫ prodSnd X_K) ≫ X_K.hom = (γy ⁻¹ᵁ A).ι ≫ X_K.hom := by
      simp only [Category.assoc]
      rw [Over.w (snd X_K X_K), hψo, ← Category.assoc, hresA, Category.assoc, ← Over.w (snd X_K X_K),
        reassoc_of% hγy_snd]
    rw [Category.assoc, show pullback.fst X_K.hom X_K.hom = prodFst X_K from rfl, hγy_fst,
      ← Category.assoc, hh, Category.assoc, ← hγy_fst, ← Category.assoc, ← hresA,
      Category.assoc, ← hψf, Category.assoc, Category.assoc]
  · rw [Category.assoc, Category.assoc, Category.assoc,
      show pullback.snd (pbScheme X s).hom (pbScheme X s).hom = prodSnd (pbScheme X s) from rfl,
      hγy_snd, Category.comp_id]; simp only [Category.assoc]

def leftMulResSrc (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftMulSrc L s y hy).toScheme ⟶ (pbπXX X s ⁻¹ᵁ L.leftShear.source).toScheme :=
  IsOpenImmersion.lift (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι
    ((leftMulSrc L s y hy).ι ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩)
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)

lemma leftMulResSrc_ι (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    leftMulResSrc L s y hy ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι =
      (leftMulSrc L s y hy).ι ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩ :=
  IsOpenImmersion.lift_fac _ _ _

def leftMulResTgt (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftMulTgt L s y hy).toScheme ⟶ (pbπXX X s ⁻¹ᵁ L.leftShear.target).toScheme :=
  IsOpenImmersion.lift (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι
    ((leftMulTgt L s y hy).ι ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩)
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)

lemma leftMulResTgt_ι (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    leftMulResTgt L s y hy ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι =
      (leftMulTgt L s y hy).ι ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩ :=
  IsOpenImmersion.lift_fac _ _ _

def leftMulHom (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftMulSrc L s y hy).toScheme ⟶ (leftMulTgt L s y hy).toScheme :=
  let ls := pbOpensIso X s L.leftShear.iso L.leftShear.over
  have hls_over := pbOpensIso_hom_over X s L.leftShear.iso L.leftShear.over
  have hls_fst := pbOpensIso_hom_fst X s L.leftShear.iso L.leftShear.over L.leftShear_fst
  IsOpenImmersion.lift (leftMulTgt L s y hy).ι
    (leftMulResSrc L s y hy ≫ ls.hom ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ prodSnd (pbScheme X s)) (by
      rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]
      change leftGraph (X := pbScheme X s) ⟨y, hy⟩
        ((leftMulResSrc L s y hy ≫ ls.hom ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ prodSnd (pbScheme X s)) u) ∈
        pbπXX X s ⁻¹ᵁ L.leftShear.target
      rw [← Scheme.Hom.comp_apply,
        leftGraph_eq_of_pb s y hy ls.hom (leftMulResSrc L s y hy) (leftMulResSrc_ι L s y hy) hls_over hls_fst,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact (ls.hom (leftMulResSrc L s y hy u)).2)

def leftMulInv (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftMulTgt L s y hy).toScheme ⟶ (leftMulSrc L s y hy).toScheme :=
  let ls := pbOpensIso X s L.leftShear.iso L.leftShear.over
  have hls_over := pbOpensIso_hom_over X s L.leftShear.iso L.leftShear.over
  have hls_fst := pbOpensIso_hom_fst X s L.leftShear.iso L.leftShear.over L.leftShear_fst
  have hls_inv_over : ls.inv ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom =
      (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom := by rw [← hls_over, Iso.inv_hom_id_assoc]
  have hls_inv_fst : ls.inv ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ prodFst (pbScheme X s) =
      (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ prodFst (pbScheme X s) := by rw [← hls_fst, Iso.inv_hom_id_assoc]
  IsOpenImmersion.lift (leftMulSrc L s y hy).ι
    (leftMulResTgt L s y hy ≫ ls.inv ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ prodSnd (pbScheme X s)) (by
      rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]
      change leftGraph (X := pbScheme X s) ⟨y, hy⟩
        ((leftMulResTgt L s y hy ≫ ls.inv ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ prodSnd (pbScheme X s)) u) ∈
        pbπXX X s ⁻¹ᵁ L.leftShear.source
      rw [← Scheme.Hom.comp_apply,
        leftGraph_eq_of_pb s y hy ls.inv (leftMulResTgt L s y hy) (leftMulResTgt_ι L s y hy) hls_inv_over hls_inv_fst,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact (ls.inv (leftMulResTgt L s y hy u)).2)

def leftMulIso (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftMulSrc L s y hy).toScheme ≅ (leftMulTgt L s y hy).toScheme :=
  let ls := pbOpensIso X s L.leftShear.iso L.leftShear.over
  have hls_over := pbOpensIso_hom_over X s L.leftShear.iso L.leftShear.over
  have hls_fst := pbOpensIso_hom_fst X s L.leftShear.iso L.leftShear.over L.leftShear_fst
  have hls_inv_over : ls.inv ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom =
      (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom := by rw [← hls_over, Iso.inv_hom_id_assoc]
  have hls_inv_fst : ls.inv ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ prodFst (pbScheme X s) =
      (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ prodFst (pbScheme X s) := by rw [← hls_fst, Iso.inv_hom_id_assoc]
  have hHom_ι : leftMulHom L s y hy ≫ (leftMulTgt L s y hy).ι =
      leftMulResSrc L s y hy ≫ ls.hom ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ prodSnd (pbScheme X s) :=
    IsOpenImmersion.lift_fac _ _ _
  have hInv_ι : leftMulInv L s y hy ≫ (leftMulSrc L s y hy).ι =
      leftMulResTgt L s y hy ≫ ls.inv ≫ (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ prodSnd (pbScheme X s) :=
    IsOpenImmersion.lift_fac _ _ _
  have hHom_res : leftMulHom L s y hy ≫ leftMulResTgt L s y hy = leftMulResSrc L s y hy ≫ ls.hom := by
    rw [← cancel_mono (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι, Category.assoc, leftMulResTgt_ι,
      ← Category.assoc, hHom_ι, leftGraph_eq_of_pb s y hy ls.hom (leftMulResSrc L s y hy) (leftMulResSrc_ι L s y hy) hls_over hls_fst,
      Category.assoc]
  have hInv_res : leftMulInv L s y hy ≫ leftMulResSrc L s y hy = leftMulResTgt L s y hy ≫ ls.inv := by
    rw [← cancel_mono (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι, Category.assoc, leftMulResSrc_ι,
      ← Category.assoc, hInv_ι, leftGraph_eq_of_pb s y hy ls.inv (leftMulResTgt L s y hy) (leftMulResTgt_ι L s y hy) hls_inv_over hls_inv_fst,
      Category.assoc]
  have hγ_snd : leftGraph (X := pbScheme X s) ⟨y, hy⟩ ≫ prodSnd (pbScheme X s) = 𝟙 _ := pullback.lift_snd _ _ _
  ⟨leftMulHom L s y hy, leftMulInv L s y hy,
    by rw [← cancel_mono (leftMulSrc L s y hy).ι, Category.assoc, hInv_ι, ← Category.assoc, hHom_res,
         Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% (leftMulResSrc_ι L s y hy), hγ_snd, Category.comp_id, Category.id_comp],
    by rw [← cancel_mono (leftMulTgt L s y hy).ι, Category.assoc, hHom_ι, ← Category.assoc, hInv_res,
         Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% (leftMulResTgt_ι L s y hy), hγ_snd, Category.comp_id, Category.id_comp]⟩

lemma leftMulIso_hom_ι (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftMulIso L s y hy).hom ≫ (leftMulTgt L s y hy).ι =
      leftMulResSrc L s y hy ≫ (pbOpensIso X s L.leftShear.iso L.leftShear.over).hom ≫
        (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ prodSnd (pbScheme X s) :=
  IsOpenImmersion.lift_fac _ _ _

lemma leftMulIso_over (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftMulIso L s y hy).hom ≫ (leftMulTgt L s y hy).ι ≫ (pbScheme X s).hom =
      (leftMulSrc L s y hy).ι ≫ (pbScheme X s).hom := by
  rw [← Category.assoc, leftMulIso_hom_ι, Category.assoc, Category.assoc, Category.assoc,
    Over.w (snd (pbScheme X s) (pbScheme X s)), pbOpensIso_hom_over, ← Category.assoc,
    leftMulResSrc_ι, Category.assoc, ← Over.w (snd (pbScheme X s) (pbScheme X s)),
    reassoc_of% (show leftGraph (X := pbScheme X s) ⟨y, hy⟩ ≫ prodSnd (pbScheme X s) = 𝟙 _ from pullback.lift_snd _ _ _)]

lemma leftMulIso_mul (L : StrictBirationalGroupLaw X) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (y : Spec K ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _)
    {Z : Scheme.{u}} (q : Z ⟶ (leftMulSrc L s y hy).toScheme)
    (hr : Set.range ((q ≫ (leftMulSrc L s y hy).ι ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩) ≫ pbπXX X s) ⊆
      Set.range L.mulDom.ι) :
    q ≫ (leftMulIso L s y hy).hom ≫ (leftMulTgt L s y hy).ι ≫ pbπX X s =
      IsOpenImmersion.lift L.mulDom.ι
        ((q ≫ (leftMulSrc L s y hy).ι ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩) ≫ pbπXX X s) hr ≫
        L.mulHom := by
  let liftLS : (pbπXX X s ⁻¹ᵁ L.leftShear.source).toScheme ⟶ L.leftShear.source.toScheme :=
    IsOpenImmersion.lift L.leftShear.source.ι ((pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ pbπXX X s)
      (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)
  have hliftLS : liftLS ≫ L.leftShear.source.ι = (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ pbπXX X s :=
    IsOpenImmersion.lift_fac _ _ _
  have hlift_eq : IsOpenImmersion.lift L.mulDom.ι
      ((q ≫ (leftMulSrc L s y hy).ι ≫ leftGraph (X := pbScheme X s) ⟨y, hy⟩) ≫ pbπXX X s) hr =
      q ≫ leftMulResSrc L s y hy ≫ liftLS ≫ (X ⊗ X).left.homOfLE L.leftShear_le := by
    rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac]
    simp only [Category.assoc]
    rw [Scheme.homOfLE_ι, hliftLS, ← Category.assoc (leftMulResSrc L s y hy), leftMulResSrc_ι]
    simp only [Category.assoc]
  have h_ls : (pbOpensIso X s L.leftShear.iso L.leftShear.over).hom ≫
      (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι ≫ pbπXX X s =
      liftLS ≫ L.leftShear.iso.hom ≫ L.leftShear.target.ι :=
    pbOpensIso_hom_πXX X s L.leftShear.iso L.leftShear.over
  rw [hlift_eq]
  simp only [Category.assoc]
  rw [← L.leftShear_snd, ← Category.assoc (leftMulIso L s y hy).hom, leftMulIso_hom_ι]
  simp only [Category.assoc]
  rw [← pbπXX_snd, reassoc_of% h_ls]


end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
