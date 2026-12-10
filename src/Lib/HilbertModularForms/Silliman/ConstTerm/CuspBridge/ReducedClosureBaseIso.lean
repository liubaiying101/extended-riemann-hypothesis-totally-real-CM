module

public import Lib.General.Geometry.GaloisCovers

/-!
# Generic `ReducedClosure` Isomorphism Across an Isomorphism of Bases

Provides `exists_reducedClosureIso_of_baseIso`: given an isomorphism of base schemes `fO : S₂ ≅ S₁`,
factor isomorphisms `α i : (X₂ i).left ≅ (X₁ i).left` over `fO`, and two `ReducedClosure`s of
compatible point families, constructs the canonical isomorphism `R₂.scheme.left ≅ R₁.scheme.left`
commuting with projections, base morphisms, and distinguished points.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Over New New.Variety

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

/-- Given an isomorphism of base schemes `fO : S₂ ≅ S₁`, factor isomorphisms
`α i : (X₂ i).left ≅ (X₁ i).left` over `fO`, and two `ReducedClosure`s `R₁`, `R₂` of compatible
point families, constructs the canonical isomorphism `R₂.scheme.left ≅ R₁.scheme.left` commuting
with projections, base morphisms, and points. -/
theorem exists_reducedClosureIso_of_baseIso {S₁ S₂ : Scheme.{0}} (fO : S₂ ≅ S₁)
    {p₁ : Spec (.of ℂ) ⟶ S₁} {p₂ : Spec (.of ℂ) ⟶ S₂} (hp : p₂ ≫ fO.hom = p₁)
    {I Θ : Type} [Finite I]
    {X₁ : I → Over S₁} {X₂ : I → Over S₂}
    (α : ∀ i : I, (X₂ i).left ≅ (X₁ i).left)
    (hα : ∀ i : I, (α i).hom ≫ (X₁ i).hom = (X₂ i).hom ≫ fO.hom)
    {pts₁ : ∀ i : I, Θ → (Over.mk p₁ ⟶ X₁ i)}
    {pts₂ : ∀ i : I, Θ → (Over.mk p₂ ⟶ X₂ i)}
    (hpts : ∀ (i : I) (θ : Θ), (pts₂ i θ).left ≫ (α i).hom = (pts₁ i θ).left)
    (R₁ : ReducedClosure pts₁) (R₂ : ReducedClosure pts₂) :
    ∃ e : R₂.scheme.left ≅ R₁.scheme.left,
      (∀ i : I, e.hom ≫ (R₁.proj i).left = (R₂.proj i).left ≫ (α i).hom) ∧
      (e.hom ≫ R₁.scheme.hom = R₂.scheme.hom ≫ fO.hom) ∧
      (∀ θ : Θ, (R₂.point θ).left ≫ e.hom = (R₁.point θ).left) := by
  have hα_inv (i : I) : (α i).inv ≫ (X₂ i).hom = (X₁ i).hom ≫ fO.inv := by
    have h1 := congrArg (fun g ↦ (α i).inv ≫ g ≫ fO.inv) (hα i)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h1.symm
  let Φ₁₂_over : Over.mk ((∏ᶜ X₂).hom ≫ fO.hom) ⟶ ∏ᶜ X₁ :=
    Pi.lift fun i ↦ Over.homMk ((Pi.π X₂ i).left ≫ (α i).hom) (by
      rw [Category.assoc, hα i, ← Category.assoc, Over.w (Pi.π X₂ i)]; rfl)
  let Φ₂₁_over : Over.mk ((∏ᶜ X₁).hom ≫ fO.inv) ⟶ ∏ᶜ X₂ :=
    Pi.lift fun i ↦ Over.homMk ((Pi.π X₁ i).left ≫ (α i).inv) (by
      rw [Category.assoc, hα_inv i, ← Category.assoc, Over.w (Pi.π X₁ i)]; rfl)
  let Φ₁₂ : (∏ᶜ X₂).left ⟶ (∏ᶜ X₁).left := Φ₁₂_over.left
  let Φ₂₁ : (∏ᶜ X₁).left ⟶ (∏ᶜ X₂).left := Φ₂₁_over.left
  have hΦ₁₂_π (i : I) : Φ₁₂ ≫ (Pi.π X₁ i).left = (Pi.π X₂ i).left ≫ (α i).hom := by
    change (Φ₁₂_over ≫ Pi.π X₁ i).left = _; simp [Φ₁₂_over]
  have hΦ₂₁_π (i : I) : Φ₂₁ ≫ (Pi.π X₂ i).left = (Pi.π X₁ i).left ≫ (α i).inv := by
    change (Φ₂₁_over ≫ Pi.π X₂ i).left = _; simp [Φ₂₁_over]
  have hΦ₁₂_Φ₂₁ : Φ₁₂ ≫ Φ₂₁ = 𝟙 (∏ᶜ X₂).left := by
    have h_over : (Over.homMk (Φ₁₂ ≫ Φ₂₁) (by
        rw [Category.assoc, show Φ₂₁ ≫ (∏ᶜ X₂).hom = (∏ᶜ X₁).hom ≫ fO.inv from Φ₂₁_over.w,
          ← Category.assoc, show Φ₁₂ ≫ (∏ᶜ X₁).hom = (∏ᶜ X₂).hom ≫ fO.hom from Φ₁₂_over.w,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]) : ∏ᶜ X₂ ⟶ ∏ᶜ X₂) = 𝟙 (∏ᶜ X₂) := by
      apply Pi.hom_ext; intro i; apply Over.OverMorphism.ext
      change (Φ₁₂ ≫ Φ₂₁) ≫ (Pi.π X₂ i).left = (𝟙 (∏ᶜ X₂).left) ≫ (Pi.π X₂ i).left
      rw [Category.assoc, hΦ₂₁_π i, ← Category.assoc, hΦ₁₂_π i, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    exact congrArg Over.Hom.left h_over
  have hΦ₂₁_Φ₁₂ : Φ₂₁ ≫ Φ₁₂ = 𝟙 (∏ᶜ X₁).left := by
    have h_over : (Over.homMk (Φ₂₁ ≫ Φ₁₂) (by
        rw [Category.assoc, show Φ₁₂ ≫ (∏ᶜ X₁).hom = (∏ᶜ X₂).hom ≫ fO.hom from Φ₁₂_over.w,
          ← Category.assoc, show Φ₂₁ ≫ (∏ᶜ X₂).hom = (∏ᶜ X₁).hom ≫ fO.inv from Φ₂₁_over.w,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]) : ∏ᶜ X₁ ⟶ ∏ᶜ X₁) = 𝟙 (∏ᶜ X₁) := by
      apply Pi.hom_ext; intro i; apply Over.OverMorphism.ext
      change (Φ₂₁ ≫ Φ₁₂) ≫ (Pi.π X₁ i).left = (𝟙 (∏ᶜ X₁).left) ≫ (Pi.π X₁ i).left
      rw [Category.assoc, hΦ₁₂_π i, ← Category.assoc, hΦ₂₁_π i, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
    exact congrArg Over.Hom.left h_over
  have hpt₁₂ (θ : Θ) : (R₂.point θ).left ≫ R₂.incl.left ≫ Φ₁₂ = (R₁.point θ).left ≫ R₁.incl.left := by
    have h_over : (Over.homMk ((R₂.point θ).left ≫ R₂.incl.left ≫ Φ₁₂) (by
        rw [Category.assoc, Category.assoc,
          show Φ₁₂ ≫ (∏ᶜ X₁).hom = (∏ᶜ X₂).hom ≫ fO.hom from Φ₁₂_over.w,
          ← Category.assoc R₂.incl.left, Over.w R₂.incl, ← Category.assoc, Over.w (R₂.point θ)]
        exact hp) :
        Over.mk p₁ ⟶ ∏ᶜ X₁) = R₁.point θ ≫ R₁.incl := by
      apply Pi.hom_ext; intro i; apply Over.OverMorphism.ext
      change ((R₂.point θ).left ≫ R₂.incl.left ≫ Φ₁₂) ≫ (Pi.π X₁ i).left =
        (R₁.point θ ≫ R₁.proj i).left
      rw [Category.assoc, Category.assoc, hΦ₁₂_π i, ← Category.assoc R₂.incl.left,
        ← Over.comp_left, ← Category.assoc, ← Over.comp_left]
      change (R₂.point θ ≫ R₂.proj i).left ≫ (α i).hom = (R₁.point θ ≫ R₁.proj i).left
      rw [R₂.point_comp_proj θ i, R₁.point_comp_proj θ i]
      exact hpts i θ
    exact congrArg Over.Hom.left h_over
  have hpt₂₁ (θ : Θ) : (R₁.point θ).left ≫ R₁.incl.left ≫ Φ₂₁ = (R₂.point θ).left ≫ R₂.incl.left := by
    calc (R₁.point θ).left ≫ R₁.incl.left ≫ Φ₂₁
        = ((R₁.point θ).left ≫ R₁.incl.left) ≫ Φ₂₁ := (Category.assoc _ _ _).symm
      _ = ((R₂.point θ).left ≫ R₂.incl.left ≫ Φ₁₂) ≫ Φ₂₁ := by rw [← hpt₁₂ θ]
      _ = (R₂.point θ).left ≫ R₂.incl.left ≫ (Φ₁₂ ≫ Φ₂₁) := by simp only [Category.assoc]
      _ = (R₂.point θ).left ≫ R₂.incl.left := by rw [hΦ₁₂_Φ₂₁, Category.comp_id]
  have _ : IsReduced R₁.scheme.left := R₁.isSeparatingFamily.1
  have _ : IsReduced R₂.scheme.left := R₂.isSeparatingFamily.1
  have hdense₁₂ : Dense ((R₂.incl.left ≫ Φ₁₂) ⁻¹' Set.range R₁.incl.left) :=
    R₂.isSeparatingFamily.2.mono (by
      rintro _ ⟨θ, rfl⟩
      exact ⟨(R₁.point θ).left (IsLocalRing.closedPoint ℂ),
        (congrArg (fun g : Spec (.of ℂ) ⟶ (∏ᶜ X₁).left ↦ g (IsLocalRing.closedPoint ℂ))
          (hpt₁₂ θ)).symm⟩)
  have hdense₂₁ : Dense ((R₁.incl.left ≫ Φ₂₁) ⁻¹' Set.range R₂.incl.left) :=
    R₁.isSeparatingFamily.2.mono (by
      rintro _ ⟨θ, rfl⟩
      exact ⟨(R₂.point θ).left (IsLocalRing.closedPoint ℂ),
        (congrArg (fun g : Spec (.of ℂ) ⟶ (∏ᶜ X₂).left ↦ g (IsLocalRing.closedPoint ℂ))
          (hpt₂₁ θ)).symm⟩)
  obtain ⟨hom, hhom⟩ := exists_lift_of_dense_preimage R₁.incl.left (R₂.incl.left ≫ Φ₁₂) hdense₁₂
  obtain ⟨inv, hinv⟩ := exists_lift_of_dense_preimage R₂.incl.left (R₁.incl.left ≫ Φ₂₁) hdense₂₁
  have hhi : hom ≫ inv = 𝟙 R₂.scheme.left := (cancel_mono R₂.incl.left).mp <| by
    rw [Category.assoc, hinv, ← Category.assoc, hhom, Category.assoc, hΦ₁₂_Φ₂₁, Category.comp_id,
      Category.id_comp]
  have hih : inv ≫ hom = 𝟙 R₁.scheme.left := (cancel_mono R₁.incl.left).mp <| by
    rw [Category.assoc, hhom, ← Category.assoc, hinv, Category.assoc, hΦ₂₁_Φ₁₂, Category.comp_id,
      Category.id_comp]
  refine ⟨⟨hom, inv, hhi, hih⟩, fun i ↦ ?_, ?_, fun θ ↦ ?_⟩
  · change hom ≫ (R₁.incl ≫ Pi.π X₁ i).left = (R₂.incl ≫ Pi.π X₂ i).left ≫ (α i).hom
    rw [Over.comp_left, Over.comp_left, ← Category.assoc, hhom, Category.assoc, hΦ₁₂_π i,
      Category.assoc]
  · have h1 := congrArg (· ≫ (∏ᶜ X₁).hom) hhom
    rw [Category.assoc, Over.w R₁.incl, Category.assoc,
      show Φ₁₂ ≫ (∏ᶜ X₁).hom = (∏ᶜ X₂).hom ≫ fO.hom from Φ₁₂_over.w,
      ← Category.assoc, Over.w R₂.incl] at h1
    exact h1
  · exact (cancel_mono R₁.incl.left).mp (by rw [Category.assoc, hhom]; exact hpt₁₂ θ)

/-- Scheme isomorphism `Spec S ≅ Spec R` induced by a ring equivalence `e : R ≃+* S`. -/
def specIsoOfRingEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Spec (.of S) ≅ Spec (.of R) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := RingHom.ext e.apply_symm_apply
    rw [h]; exact Spec.map_id _
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := RingHom.ext e.symm_apply_apply
    rw [h]; exact Spec.map_id _

/-- Pullback isomorphism `pullback f₁ g₁ ≅ pullback f₂ g₂` induced by isomorphisms `eX`, `eY`, `eS`
making both squares commute. -/
def pullbackIsoOfIso {X₁ X₂ Y₁ Y₂ S₁ S₂ : Scheme.{0}}
    {f₁ : X₁ ⟶ S₁} {g₁ : Y₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {g₂ : Y₂ ⟶ S₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eS : S₁ ≅ S₂)
    (hf : eX.hom ≫ f₂ = f₁ ≫ eS.hom) (hg : eY.hom ≫ g₂ = g₁ ≫ eS.hom) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ := by
  have hf_inv : eX.inv ≫ f₁ = f₂ ≫ eS.inv := by
    calc eX.inv ≫ f₁ = eX.inv ≫ (f₁ ≫ eS.hom) ≫ eS.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = eX.inv ≫ (eX.hom ≫ f₂) ≫ eS.inv := by rw [hf]
      _ = f₂ ≫ eS.inv := by rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hg_inv : eY.inv ≫ g₁ = g₂ ≫ eS.inv := by
    calc eY.inv ≫ g₁ = eY.inv ≫ (g₁ ≫ eS.hom) ≫ eS.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = eY.inv ≫ (eY.hom ≫ g₂) ≫ eS.inv := by rw [hg]
      _ = g₂ ≫ eS.inv := by rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let hom : pullback f₁ g₁ ⟶ pullback f₂ g₂ :=
    pullback.lift (pullback.fst f₁ g₁ ≫ eX.hom) (pullback.snd f₁ g₁ ≫ eY.hom) (by
      rw [Category.assoc, hf, Category.assoc, hg, ← Category.assoc, pullback.condition,
        Category.assoc])
  let inv : pullback f₂ g₂ ⟶ pullback f₁ g₁ :=
    pullback.lift (pullback.fst f₂ g₂ ≫ eX.inv) (pullback.snd f₂ g₂ ≫ eY.inv) (by
      rw [Category.assoc, hf_inv, Category.assoc, hg_inv, ← Category.assoc, pullback.condition,
        Category.assoc])
  refine ⟨hom, inv, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]

theorem pullbackIsoOfIso_hom_snd {X₁ X₂ Y₁ Y₂ S₁ S₂ : Scheme.{0}}
    {f₁ : X₁ ⟶ S₁} {g₁ : Y₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {g₂ : Y₂ ⟶ S₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eS : S₁ ≅ S₂)
    (hf : eX.hom ≫ f₂ = f₁ ≫ eS.hom) (hg : eY.hom ≫ g₂ = g₁ ≫ eS.hom) :
    (pullbackIsoOfIso eX eY eS hf hg).hom ≫ pullback.snd f₂ g₂ = pullback.snd f₁ g₁ ≫ eY.hom :=
  pullback.lift_snd _ _ _

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
