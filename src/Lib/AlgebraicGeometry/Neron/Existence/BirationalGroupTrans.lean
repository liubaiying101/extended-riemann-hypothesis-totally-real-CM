module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupTransHelpers
import Mathlib.Tactic.Lemma

/-!
# Glued Transition Isomorphisms for a Strict Birational Group Law (BLR §5.2)

Proves closedness of graphs, the cocycle condition, and existence of `TransGlueSystem L`
(`exists_transGlueSystem`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

private lemma transGraph_eq [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) (y : OverSection X) :
    let Γ := pullback.lift (L.transDom α β).ι ((transIso L α β).hom ≫ (L.transDom β α).ι) (transIso_over L α β).symm
    let O := (L.transDom α β).ι ''ᵁ (Γ ⁻¹ᵁ prodOpens X (L.shiftTrans α y).source (L.shiftTrans β y).source)
    ∃ (hOα : O ≤ (L.shiftTrans α y).source)
      (hr : Set.range (X.left.homOfLE (fun _ ⟨u, _, h⟩ ↦ h ▸ u.2 : O ≤ L.transDom α β) ≫
        (transIso L α β).hom ≫ (L.transDom β α).ι) ⊆ Set.range (L.shiftTrans β y).source.ι),
      O = (transShift L α β y).source ∧
      X.left.homOfLE hOα ≫ (L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι =
        IsOpenImmersion.lift (L.shiftTrans β y).source.ι _ hr ≫
          (L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι := by
  intro Γ O
  have hO_dom : O ≤ L.transDom α β := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
  have hOα : O ≤ (L.shiftTrans α y).source := fun _ ⟨u, hu, h⟩ ↦ by
    have hu1 : prodFst X (Γ u) ∈ (L.shiftTrans α y).source := hu.1
    rw [← Scheme.Hom.comp_apply, show Γ ≫ prodFst X = (L.transDom α β).ι from pullback.lift_fst _ _ _] at hu1
    exact h ▸ hu1
  have hr : Set.range (X.left.homOfLE hO_dom ≫ (transIso L α β).hom ≫ (L.transDom β α).ι) ⊆
      Set.range (L.shiftTrans β y).source.ι := by
    rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨v, hv, hvu⟩ := u.2
    have hv' : X.left.homOfLE hO_dom u = v := (L.transDom α β).ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hvu.symm)
    have hv2 : prodSnd X (Γ v) ∈ (L.shiftTrans β y).source := hv.2
    rw [← Scheme.Hom.comp_apply, show Γ ≫ prodSnd X = (transIso L α β).hom ≫ (L.transDom β α).ι from
      pullback.lift_snd _ _ _] at hv2
    rw [Scheme.Hom.comp_apply, hv']; exact hv2
  obtain ⟨h₁, h₂, he₁⟩ := transShift_spec L α β y
  have hm (y') : X.left.homOfLE (transShift_le L α β y') ≫ (transIso L α β).hom ≫ (L.transDom β α).ι =
      (transShift L α β y').iso.hom ≫ (transShift L α β y').target.ι := by rw [transIso_hom_ι, transMap_shift]
  have heO : (transShift L α β y).source ≤ O := fun x hx ↦ by
    let x₀ : (transShift L α β y).source.toScheme := ⟨x, hx⟩
    let x₁ : (L.transDom α β).toScheme := ⟨x, transShift_le L α β y hx⟩
    refine ⟨x₁, ⟨by
      change prodFst X (Γ x₁) ∈ (L.shiftTrans α y).source
      rw [← Scheme.Hom.comp_apply, show Γ ≫ prodFst X = (L.transDom α β).ι from
        pullback.lift_fst _ _ _]; exact h₁ hx, ?_⟩, rfl⟩
    have hx' : x₁ = X.left.homOfLE (transShift_le L α β y) x₀ := Subtype.ext (by simp [x₁, x₀])
    change prodSnd X (Γ x₁) ∈ (L.shiftTrans β y).source
    rw [← Scheme.Hom.comp_apply, show Γ ≫ prodSnd X = (transIso L α β).hom ≫ (L.transDom β α).ι from
      pullback.lift_snd _ _ _, hx', ← Scheme.Hom.comp_apply, hm y, Scheme.Hom.comp_apply]
    exact h₂ ((transShift L α β y).iso.hom x₀).2
  have : IsDominant (X.left.homOfLE heO) := isDominant_homOfLE_of_isSDense heO (transShift L α β y).sDense_source
  have hlift_e : X.left.homOfLE heO ≫ IsOpenImmersion.lift (L.shiftTrans β y).source.ι _ hr =
      (transShift L α β y).iso.hom ≫ X.left.homOfLE h₂ := by
    rw [← cancel_mono (L.shiftTrans β y).source.ι, Category.assoc, IsOpenImmersion.lift_fac,
      Scheme.homOfLE_homOfLE_assoc, hm y, Category.assoc, Scheme.homOfLE_ι]
  have heq : X.left.homOfLE hOα ≫ (L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι =
      IsOpenImmersion.lift (L.shiftTrans β y).source.ι _ hr ≫ (L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι := by
    refine ext_of_isDominant_of_isSeparated X.hom (by simp only [Category.assoc, (L.shiftTrans α y).over,
      (L.shiftTrans β y).over, IsOpenImmersion.lift_fac_assoc, transIso_over, Scheme.homOfLE_ι_assoc])
      (X.left.homOfLE heO) ?_
    rw [Scheme.homOfLE_homOfLE_assoc, reassoc_of% hlift_e]; exact he₁.symm
  refine ⟨hOα, hr, le_antisymm (fun x hx ↦ ?_) heO, heq⟩
  let u₀ : O.toScheme := ⟨x, hx⟩; let u₁ : (L.shiftTrans α y).source.toScheme := ⟨x, hOα hx⟩
  rw [transShift_source]; refine ⟨u₁, ?_, rfl⟩
  change ((L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι) u₁ ∈ (L.shiftTrans β y).target
  have hpt := congrArg (fun φ ↦ φ u₀) heq
  rw [show u₁ = X.left.homOfLE hOα u₀ from Subtype.ext (by simp [u₁, u₀]), ← Scheme.Hom.comp_apply,
    hpt, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact ((L.shiftTrans β y).iso.hom _).2

private lemma transGraph_eval [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) (y : OverSection X)
    (a : (L.transDom α β).toScheme) (hs1 : (L.transDom α β).ι a ∈ (L.shiftTrans α y).source)
    (hs2 : ((transIso L α β).hom ≫ (L.transDom β α).ι) a ∈ (L.shiftTrans β y).source) :
    ((L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι) ⟨(L.transDom α β).ι a, hs1⟩ =
      ((L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι)
        ⟨((transIso L α β).hom ≫ (L.transDom β α).ι) a, hs2⟩ := by
  obtain ⟨hOα, hr, _, heq⟩ := transGraph_eq L α β y
  let Γ := pullback.lift (L.transDom α β).ι ((transIso L α β).hom ≫ (L.transDom β α).ι) (transIso_over L α β).symm
  have hx_O : (L.transDom α β).ι a ∈ (L.transDom α β).ι ''ᵁ (Γ ⁻¹ᵁ
      prodOpens X (L.shiftTrans α y).source (L.shiftTrans β y).source) :=
    ⟨a, ⟨by change prodFst X (Γ a) ∈ (L.shiftTrans α y).source; rw [← Scheme.Hom.comp_apply, show Γ ≫ prodFst X = (L.transDom α β).ι from pullback.lift_fst _ _ _]; exact hs1,
         by change prodSnd X (Γ a) ∈ (L.shiftTrans β y).source; rw [← Scheme.Hom.comp_apply, show Γ ≫ prodSnd X = (transIso L α β).hom ≫ (L.transDom β α).ι from pullback.lift_snd _ _ _]; exact hs2⟩, rfl⟩
  let hO_dom : ((L.transDom α β).ι ''ᵁ (Γ ⁻¹ᵁ prodOpens X (L.shiftTrans α y).source (L.shiftTrans β y).source)) ≤
      L.transDom α β := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
  have ha : X.left.homOfLE hO_dom ⟨_, hx_O⟩ = a := (L.transDom α β).ι.isOpenEmbedding.injective
    (by change (X.left.homOfLE hO_dom ≫ (L.transDom α β).ι) ⟨_, hx_O⟩ = (L.transDom α β).ι a; rw [Scheme.homOfLE_ι]; rfl)
  have h1 := congrArg (fun φ ↦ φ ⟨_, hx_O⟩) (IsOpenImmersion.lift_fac (L.shiftTrans β y).source.ι _ hr)
  have hlift : IsOpenImmersion.lift (L.shiftTrans β y).source.ι _ hr ⟨_, hx_O⟩ = ⟨_, hs2⟩ :=
    (L.shiftTrans β y).source.ι.isOpenEmbedding.injective
      (h1.trans (congrArg ((transIso L α β).hom ≫ (L.transDom β α).ι) ha))
  have hpt_L : X.left.homOfLE hOα ⟨_, hx_O⟩ = ⟨_, hs1⟩ :=
    (L.shiftTrans α y).source.ι.isOpenEmbedding.injective
      (by change (X.left.homOfLE hOα ≫ (L.shiftTrans α y).source.ι) ⟨_, hx_O⟩ = _; rw [Scheme.homOfLE_ι]; rfl)
  have hpt := congrArg (fun φ ↦ φ ⟨_, hx_O⟩) heq
  change ((L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι) (X.left.homOfLE hOα ⟨_, hx_O⟩) =
    ((L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι)
      (IsOpenImmersion.lift (L.shiftTrans β y).source.ι _ hr ⟨_, hx_O⟩) at hpt
  rw [hpt_L, hlift] at hpt; exact hpt

private lemma transMatches [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) (y : OverSection X) :
    X.left.homOfLE (transShift_le L α β y) ≫ (transIso L α β).hom ≫ (L.transDom β α).ι =
      (transShift L α β y).iso.hom ≫ (transShift L α β y).target.ι := by
  rw [transIso_hom_ι, transMap_shift]

private lemma transDom_self [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (hDense : HasFiberwiseDenseSections X) (α : Option (OverSection X)) :
    L.transDom α α = ⊤ := top_le_iff.mp fun x _ ↦ by
  obtain ⟨y, hy, _⟩ := exists_overSection_three hDense X.hom x (𝟙 X.left) (𝟙 X.left) (𝟙 X.left)
    (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (isLeftXDense_shiftDomOpen L α) (isLeftXDense_shiftDomOpen L α) (isLeftXDense_shiftDomOpen L α)
  refine transShift_le L α α y ?_; rw [transShift_source]
  let x₀ : (L.shiftTrans α y).source.toScheme := ⟨x, mem_shiftTrans_source_of_rightGraph L α y hy⟩
  exact ⟨x₀, ((L.shiftTrans α y).iso.hom x₀).2, rfl⟩

private lemma transIso_self [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α : Option (OverSection X)) :
    (transIso L α α).hom ≫ (L.transDom α α).ι = (L.transDom α α).ι := by
  rw [transIso_hom_ι]; apply transDom_hom_ext; intro y
  rw [transMap_shift, Scheme.homOfLE_ι]
  obtain ⟨h₁, h₂, he₁⟩ := transShift_spec L α α y
  have he_id : (transShift L α α y).iso.hom ≫ X.left.homOfLE h₂ = X.left.homOfLE h₁ := by
    rw [← cancel_mono ((L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι)]; exact he₁
  rw [← Scheme.homOfLE_ι (X := X.left) h₂, ← Category.assoc, he_id, Scheme.homOfLE_ι]

private lemma transClosedGraph [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X)
    (α β : Option (OverSection X)) :
    IsClosedImmersion (pullback.lift (L.transDom α β).ι
      ((transIso L α β).hom ≫ (L.transDom β α).ι) (transIso_over L α β).symm) := by
  let Γ := pullback.lift (L.transDom α β).ι ((transIso L α β).hom ≫ (L.transDom β α).ι) (transIso_over L α β).symm
  let W (y : OverSection X) := prodOpens X (L.shiftTrans α y).source (L.shiftTrans β y).source
  have hW_top : iSup W = ⊤ := top_le_iff.mp fun p _ ↦ by
    obtain ⟨y, hy₁, hy₂, _⟩ := exists_overSection_three hDense (X ⊗ X).hom p (prodFst X) (prodSnd X) (prodSnd X)
      (Over.w _) (Over.w _) (Over.w _) (isLeftXDense_shiftDomOpen L α) (isLeftXDense_shiftDomOpen L β)
      (isLeftXDense_shiftDomOpen L β)
    exact Opens.mem_iSup.mpr ⟨y, ⟨mem_shiftTrans_source_of_rightGraph L α y hy₁,
      mem_shiftTrans_source_of_rightGraph L β y hy₂⟩⟩
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) W hW_top]; intro y
  obtain ⟨hOα, hr, _, heq_m⟩ := transGraph_eq L α β y
  let O := (L.transDom α β).ι ''ᵁ (Γ ⁻¹ᵁ W y)
  have hrα : Set.range ((W y).ι ≫ prodFst X) ⊆ Set.range (L.shiftTrans α y).source.ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact w.2.1
  have hrβ : Set.range ((W y).ι ≫ prodSnd X) ⊆ Set.range (L.shiftTrans β y).source.ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact w.2.2
  let ψ₁ := IsOpenImmersion.lift (L.shiftTrans α y).source.ι ((W y).ι ≫ prodFst X) hrα ≫
    (L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι
  let ψ₂ := IsOpenImmersion.lift (L.shiftTrans β y).source.ι ((W y).ι ≫ prodSnd X) hrβ ≫
    (L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι
  let ψ : (W y).toScheme ⟶ (X ⊗ X).left := pullback.lift ψ₁ ψ₂ (by
    dsimp only [ψ₁, ψ₂]; simp only [Category.assoc, (L.shiftTrans α y).over, (L.shiftTrans β y).over,
      IsOpenImmersion.lift_fac_assoc, Over.w])
  let isoO : (Γ ⁻¹ᵁ W y).toScheme ≅ O.toScheme := (L.transDom α β).ι.isoImage _
  let top_y : (Γ ⁻¹ᵁ W y).toScheme ⟶ X.left :=
    isoO.hom ≫ X.left.homOfLE hOα ≫ (L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι
  have hΓfst : Γ ≫ prodFst X = (L.transDom α β).ι := pullback.lift_fst _ _ _
  have hΓsnd : Γ ≫ prodSnd X = (transIso L α β).hom ≫ (L.transDom β α).ι := pullback.lift_snd _ _ _
  have hpb : IsPullback top_y (Γ ∣_ W y) (pullback.diagonal X.hom) ψ := by
    refine ⟨⟨by
      have hL : isoO.hom ≫ X.left.homOfLE hOα = (Γ ∣_ W y) ≫
          IsOpenImmersion.lift (L.shiftTrans α y).source.ι ((W y).ι ≫ prodFst X) hrα := by
        rw [← cancel_mono (L.shiftTrans α y).source.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
          morphismRestrict_ι_assoc, hΓfst, Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι]
      have hO_ι : isoO.hom ≫ X.left.homOfLE (fun _ ⟨u, _, h⟩ ↦ h ▸ u.2 : O ≤ L.transDom α β) = (Γ ⁻¹ᵁ W y).ι := by
        rw [← cancel_mono (L.transDom α β).ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι]
      have hR : isoO.hom ≫ IsOpenImmersion.lift (L.shiftTrans β y).source.ι _ hr = (Γ ∣_ W y) ≫
          IsOpenImmersion.lift (L.shiftTrans β y).source.ι ((W y).ι ≫ prodSnd X) hrβ := by
        rw [← cancel_mono (L.shiftTrans β y).source.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
          IsOpenImmersion.lift_fac, morphismRestrict_ι_assoc, hΓsnd, reassoc_of% hO_ι]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst, ψ, ψ₁]
        dsimp only [top_y]; rw [reassoc_of% hL]
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd, ψ, ψ₂]
        have htop' : top_y = isoO.hom ≫ IsOpenImmersion.lift (L.shiftTrans β y).source.ι _ hr ≫
            (L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι := by dsimp only [top_y]; rw [heq_m]
        rw [htop', reassoc_of% hR]⟩, ?_⟩
    have hcone (c : PullbackCone (pullback.diagonal X.hom) ψ) :
        ∃ m : c.pt ⟶ (Γ ⁻¹ᵁ W y).toScheme, m ≫ top_y = c.fst ∧ m ≫ (Γ ∣_ W y) = c.snd := by
      let u₁ := IsOpenImmersion.lift (L.shiftTrans α y).source.ι (c.snd ≫ (W y).ι ≫ prodFst X)
        (by rintro _ ⟨z, rfl⟩; exact hrα ⟨c.snd z, rfl⟩)
      let u₂ := IsOpenImmersion.lift (L.shiftTrans β y).source.ι (c.snd ≫ (W y).ι ≫ prodSnd X)
        (by rintro _ ⟨z, rfl⟩; exact hrβ ⟨c.snd z, rfl⟩)
      have hu₁_ι : u₁ ≫ (L.shiftTrans α y).source.ι = c.snd ≫ (W y).ι ≫ prodFst X := IsOpenImmersion.lift_fac _ _ _
      have hu₂_ι : u₂ ≫ (L.shiftTrans β y).source.ι = c.snd ≫ (W y).ι ≫ prodSnd X := IsOpenImmersion.lift_fac _ _ _
      have h1 := congrArg (· ≫ prodFst X) c.condition
      have h2 := congrArg (· ≫ prodSnd X) c.condition
      rw [Category.assoc, show pullback.diagonal X.hom ≫ prodFst X = 𝟙 X.left from pullback.diagonal_fst _,
        Category.comp_id, Category.assoc, show ψ ≫ prodFst X = ψ₁ from pullback.lift_fst _ _ _] at h1
      rw [Category.assoc, show pullback.diagonal X.hom ≫ prodSnd X = 𝟙 X.left from pullback.diagonal_snd _,
        Category.comp_id, Category.assoc, show ψ ≫ prodSnd X = ψ₂ from pullback.lift_snd _ _ _] at h2
      have hu1 : u₁ = c.snd ≫ IsOpenImmersion.lift (L.shiftTrans α y).source.ι ((W y).ι ≫ prodFst X) hrα := by
        rw [← cancel_mono (L.shiftTrans α y).source.ι, hu₁_ι, Category.assoc, IsOpenImmersion.lift_fac]
      have hu2 : u₂ = c.snd ≫ IsOpenImmersion.lift (L.shiftTrans β y).source.ι ((W y).ι ≫ prodSnd X) hrβ := by
        rw [← cancel_mono (L.shiftTrans β y).source.ι, hu₂_ι, Category.assoc, IsOpenImmersion.lift_fac]
      have hu12 : u₁ ≫ (L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι =
          u₂ ≫ (L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι := by
        dsimp only [ψ₁, ψ₂] at h1 h2; rw [hu1, hu2, Category.assoc, Category.assoc, ← h1, ← h2]
      have he_mem : Set.range (c.snd ≫ (W y).ι ≫ prodFst X) ⊆ Set.range (transShift L α β y).source.ι := by
        rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι, transShift_source]
        refine ⟨u₁ z, ?_, congrArg (fun φ ↦ φ z) hu₁_ι⟩
        change (u₁ ≫ (L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι) z ∈ (L.shiftTrans β y).target
        rw [hu12, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact ((L.shiftTrans β y).iso.hom _).2
      let w₀ := IsOpenImmersion.lift (transShift L α β y).source.ι (c.snd ≫ (W y).ι ≫ prodFst X) he_mem
      have hw₀_ι : w₀ ≫ (transShift L α β y).source.ι = c.snd ≫ (W y).ι ≫ prodFst X := IsOpenImmersion.lift_fac _ _ _
      let w := w₀ ≫ X.left.homOfLE (transShift_le L α β y)
      have hwΓ : w ≫ Γ = c.snd ≫ (W y).ι := by
        apply pullback.hom_ext
        · dsimp only [w]; rw [Category.assoc, Category.assoc,
            show Γ ≫ pullback.fst X.hom X.hom = (L.transDom α β).ι from pullback.lift_fst _ _ _,
            Scheme.homOfLE_ι, hw₀_ι]; rfl
        · dsimp only [w]; rw [Category.assoc, Category.assoc,
            show Γ ≫ pullback.snd X.hom X.hom = (transIso L α β).hom ≫ (L.transDom β α).ι from
              pullback.lift_snd _ _ _, transMatches L α β y]
          obtain ⟨h₁, h₂, he₁⟩ := transShift_spec L α β y
          have hw2 : w₀ ≫ (transShift L α β y).iso.hom ≫ X.left.homOfLE h₂ = u₂ := by
            rw [← cancel_mono ((L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι), Category.assoc,
              Category.assoc, he₁, ← hu12, ← Category.assoc w₀]
            congr 1; rw [← cancel_mono (L.shiftTrans α y).source.ι, Category.assoc, Scheme.homOfLE_ι, hw₀_ι, hu₁_ι]
          rw [← Scheme.homOfLE_ι (X := X.left) h₂, reassoc_of% hw2, hu₂_ι]; rfl
      let m := IsOpenImmersion.lift (Γ ⁻¹ᵁ W y).ι w (by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; change Γ (w z) ∈ W y; rw [← Scheme.Hom.comp_apply, hwΓ, Scheme.Hom.comp_apply]; exact (c.snd z).2)
      have hm_ι : m ≫ (Γ ⁻¹ᵁ W y).ι = w := IsOpenImmersion.lift_fac _ _ _
      refine ⟨m, ?_, by rw [← cancel_mono (W y).ι, Category.assoc, morphismRestrict_ι, reassoc_of% hm_ι, hwΓ]⟩
      have h_top : m ≫ isoO.hom ≫ X.left.homOfLE hOα = u₁ := by
        rw [← cancel_mono (L.shiftTrans α y).source.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          Scheme.Hom.isoImage_hom_ι, reassoc_of% hm_ι]; dsimp only [w]; rw [Category.assoc, Scheme.homOfLE_ι, hw₀_ι, hu₁_ι]
      dsimp only [top_y]; rw [reassoc_of% h_top, hu1, Category.assoc, ← h1]
    refine ⟨PullbackCone.IsLimit.mk _ (fun c ↦ (hcone c).choose)
      (fun c ↦ (hcone c).choose_spec.1) (fun c ↦ (hcone c).choose_spec.2) (fun c m _ hm₂ ↦ ?_)⟩
    rw [← cancel_mono (Γ ⁻¹ᵁ W y).ι, ← cancel_mono (L.transDom α β).ι, Category.assoc, Category.assoc,
      show (Γ ⁻¹ᵁ W y).ι ≫ (L.transDom α β).ι = (Γ ∣_ W y) ≫ (W y).ι ≫ prodFst X by
        rw [morphismRestrict_ι_assoc, hΓfst],
      reassoc_of% hm₂, reassoc_of% (hcone c).choose_spec.2]
  exact MorphismProperty.of_isPullback hpb inferInstance

private lemma transCocycle_pre [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X)
    (α β γ : Option (OverSection X)) :
    ((transIso L α β).hom ≫ (L.transDom β α).ι) ⁻¹ᵁ L.transDom β γ ≤
      (L.transDom α β).ι ⁻¹ᵁ L.transDom α γ := fun x hx ↦ by
  let V : (L.transDom α β).toScheme.Opens := ((transIso L α β).hom ≫ (L.transDom β α).ι) ⁻¹ᵁ L.transDom β γ
  let m₀ : V.toScheme ⟶ X.left := V.ι ≫ (L.transDom α β).ι
  let m₁ : V.toScheme ⟶ X.left := V.ι ≫ (transIso L α β).hom ≫ (L.transDom β α).ι
  let m₁' : V.toScheme ⟶ (L.transDom β γ).toScheme :=
    IsOpenImmersion.lift (L.transDom β γ).ι m₁ (by rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; exact v.2)
  have hm₁'_ι : m₁' ≫ (L.transDom β γ).ι = m₁ := IsOpenImmersion.lift_fac _ _ _
  let m₂ : V.toScheme ⟶ X.left := m₁' ≫ (transIso L β γ).hom ≫ (L.transDom γ β).ι
  have hm₀ : m₀ ≫ X.hom = V.ι ≫ (L.transDom α β).ι ≫ X.hom := by simp [m₀]
  have hm₁ : m₁ ≫ X.hom = V.ι ≫ (L.transDom α β).ι ≫ X.hom := by simp [m₁, transIso_over]
  have hm₂ : m₂ ≫ X.hom = V.ι ≫ (L.transDom α β).ι ≫ X.hom := by
    dsimp only [m₂]; rw [Category.assoc, Category.assoc, transIso_over, ← Category.assoc, hm₁'_ι, hm₁]
  let v₀ : V.toScheme := ⟨x, hx⟩
  obtain ⟨y, hy₀, hy₁, hy₂⟩ := exists_overSection_three hDense (V.ι ≫ (L.transDom α β).ι ≫ X.hom) v₀ m₀ m₁ m₂ hm₀ hm₁ hm₂
    (isLeftXDense_shiftDomOpen L α) (isLeftXDense_shiftDomOpen L β) (isLeftXDense_shiftDomOpen L γ)
  have hs0 : (L.transDom α β).ι x ∈ (L.shiftTrans α y).source := mem_shiftTrans_source_of_rightGraph L α y hy₀
  have hs1 : m₁ v₀ ∈ (L.shiftTrans β y).source := mem_shiftTrans_source_of_rightGraph L β y hy₁
  have hs2 : m₂ v₀ ∈ (L.shiftTrans γ y).source := mem_shiftTrans_source_of_rightGraph L γ y hy₂
  have hs1' : (L.transDom β γ).ι (m₁' v₀) ∈ (L.shiftTrans β y).source := by
    change (m₁' ≫ (L.transDom β γ).ι) v₀ ∈ _; rw [hm₁'_ι]; exact hs1
  have hval₁ := transGraph_eval L α β y x hs0 hs1
  have hval₂ := transGraph_eval L β γ y (m₁' v₀) hs1' hs2
  refine transShift_le L α γ y ?_; rw [transShift_source]
  refine ⟨⟨(L.transDom α β).ι x, hs0⟩, ?_, rfl⟩
  change ((L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι) ⟨(L.transDom α β).ι x, hs0⟩ ∈ (L.shiftTrans γ y).target
  rw [hval₁, show (⟨((transIso L α β).hom ≫ (L.transDom β α).ι) x, hs1⟩ : (L.shiftTrans β y).source.toScheme) =
    ⟨(L.transDom β γ).ι (m₁' v₀), hs1'⟩ from (L.shiftTrans β y).source.ι.isOpenEmbedding.injective
      (by change m₁ v₀ = (m₁' ≫ (L.transDom β γ).ι) v₀; rw [hm₁'_ι]), hval₂]
  exact ((L.shiftTrans γ y).iso.hom ⟨m₂ v₀, hs2⟩).2

private lemma transCocycle [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X)
    (α β γ : Option (OverSection X)) :
    let V : (L.transDom α β).toScheme.Opens := ((transIso L α β).hom ≫ (L.transDom β α).ι) ⁻¹ᵁ L.transDom β γ
    let f₁ : V.toScheme ⟶ (L.transDom β γ).toScheme :=
      IsOpenImmersion.lift (L.transDom β γ).ι (V.ι ≫ (transIso L α β).hom ≫ (L.transDom β α).ι)
        (by rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; exact v.2)
    let f₂ : V.toScheme ⟶ (L.transDom α γ).toScheme :=
      IsOpenImmersion.lift (L.transDom α γ).ι (V.ι ≫ (L.transDom α β).ι)
        (by rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; exact transCocycle_pre L hDense α β γ v.2)
    f₁ ≫ (transIso L β γ).hom ≫ (L.transDom γ β).ι = f₂ ≫ (transIso L α γ).hom ≫ (L.transDom γ α).ι := by
  intro V f₁ f₂
  by_cases hV : IsEmpty V.toScheme
  · exact isInitialOfIsEmpty.hom_ext _ _
  rw [not_isEmpty_iff] at hV
  obtain ⟨y₀, _⟩ := hDense (X.hom ((L.transDom α β).ι hV.some.1)) ⊤ ⟨_, trivial, rfl⟩
  let W := (transShift L α β y₀).source ⊓ (transShift L α γ y₀).source ⊓
    ((transShift L α β y₀).source.ι ''ᵁ
      (((transShift L α β y₀).iso.hom ≫ (transShift L α β y₀).target.ι) ⁻¹ᵁ (transShift L β γ y₀).source))
  have hW_dense : IsSDense X.hom W :=
    ((transShift L α β y₀).sDense_source.inf (transShift L α γ y₀).sDense_source).inf
      ((transShift L α β y₀).sDense_source.image_of_isSDense
        ((transShift L α β y₀).isSDominant_toPartialMap _ (transShift L β γ y₀).sDense_source))
  let VW := (V.ι ≫ (L.transDom α β).ι) ⁻¹ᵁ W
  have : IsDominant VW.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hW_dense.dense.preimage (V.ι ≫ (L.transDom α β).ι).isOpenEmbedding.isOpenMap⟩
  have hf₁_ι : f₁ ≫ (L.transDom β γ).ι = V.ι ≫ (transIso L α β).hom ≫ (L.transDom β α).ι := IsOpenImmersion.lift_fac _ _ _
  have hf₂_ι : f₂ ≫ (L.transDom α γ).ι = V.ι ≫ (L.transDom α β).ι := IsOpenImmersion.lift_fac _ _ _
  refine ext_of_isDominant_of_isSeparated X.hom (by rw [Category.assoc, Category.assoc, transIso_over,
    Category.assoc, Category.assoc, transIso_over, reassoc_of% hf₁_ι, transIso_over, reassoc_of% hf₂_ι]) VW.ι ?_
  have hVW_αβ : Set.range (VW.ι ≫ V.ι ≫ (L.transDom α β).ι) ⊆ Set.range (transShift L α β y₀).source.ι := by
    rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.1.1
  have hVW_αγ : Set.range (VW.ι ≫ V.ι ≫ (L.transDom α β).ι) ⊆ Set.range (transShift L α γ y₀).source.ι := by
    rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.1.2
  let u₁ := IsOpenImmersion.lift (transShift L α β y₀).source.ι (VW.ι ≫ V.ι ≫ (L.transDom α β).ι) hVW_αβ
  let u₂ := IsOpenImmersion.lift (transShift L α γ y₀).source.ι (VW.ι ≫ V.ι ≫ (L.transDom α β).ι) hVW_αγ
  have hVW_βγ : Set.range (u₁ ≫ (transShift L α β y₀).iso.hom ≫ (transShift L α β y₀).target.ι) ⊆
      Set.range (transShift L β γ y₀).source.ι := by
    rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨w, hw, hwu⟩ := u.2.2
    have hwu' : u₁ u = w := (transShift L α β y₀).source.ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]; exact hwu.symm)
    rw [Scheme.Hom.comp_apply, hwu']; exact hw
  let u₃ := IsOpenImmersion.lift (transShift L β γ y₀).source.ι
    (u₁ ≫ (transShift L α β y₀).iso.hom ≫ (transShift L α β y₀).target.ι) hVW_βγ
  have hu₁_le : u₁ ≫ X.left.homOfLE (transShift_le L α β y₀) = VW.ι ≫ V.ι := by
    rw [← cancel_mono (L.transDom α β).ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, Category.assoc]
  have hf1 : VW.ι ≫ f₁ = u₃ ≫ X.left.homOfLE (transShift_le L β γ y₀) := by
    rw [← cancel_mono (L.transDom β γ).ι, Category.assoc, hf₁_ι, Category.assoc, Scheme.homOfLE_ι,
      IsOpenImmersion.lift_fac, ← Category.assoc, ← transMatches L α β y₀, ← Category.assoc u₁, hu₁_le]
  have hf2 : VW.ι ≫ f₂ = u₂ ≫ X.left.homOfLE (transShift_le L α γ y₀) := by
    rw [← cancel_mono (L.transDom α γ).ι, Category.assoc, hf₂_ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
  rw [← Category.assoc VW.ι f₁, hf1, Category.assoc u₃, transMatches L β γ y₀,
    ← Category.assoc VW.ι f₂, hf2, Category.assoc u₂, transMatches L α γ y₀]
  obtain ⟨ha₁, ha₂, hea⟩ := transShift_spec L α β y₀
  obtain ⟨hb₁, hb₂, heb⟩ := transShift_spec L β γ y₀
  obtain ⟨hc₁, hc₂, hec⟩ := transShift_spec L α γ y₀
  have hu₂_eq : u₂ ≫ X.left.homOfLE hc₁ = u₁ ≫ X.left.homOfLE ha₁ := by
    rw [← cancel_mono (L.shiftTrans α y₀).source.ι, Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
  have hu₃_eq : u₃ ≫ X.left.homOfLE hb₁ = u₁ ≫ (transShift L α β y₀).iso.hom ≫ X.left.homOfLE ha₂ := by
    rw [← cancel_mono (L.shiftTrans β y₀).source.ι, Category.assoc, Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, Scheme.homOfLE_ι]
  have hcomp : u₃ ≫ (transShift L β γ y₀).iso.hom ≫ X.left.homOfLE hb₂ =
      u₂ ≫ (transShift L α γ y₀).iso.hom ≫ X.left.homOfLE hc₂ := by
    rw [← cancel_mono ((L.shiftTrans γ y₀).iso.hom ≫ (L.shiftTrans γ y₀).target.ι)]
    simp only [Category.assoc]
    rw [heb, hec, ← Category.assoc u₃, hu₃_eq, Category.assoc u₁, Category.assoc ((transShift L α β y₀).iso.hom),
      hea, ← Category.assoc u₁, ← hu₂_eq, Category.assoc u₂]
  have hcomp' : u₃ ≫ (transShift L β γ y₀).iso.hom ≫ X.left.homOfLE hb₂ ≫ (L.shiftTrans γ y₀).source.ι =
      u₂ ≫ (transShift L α γ y₀).iso.hom ≫ X.left.homOfLE hc₂ ≫ (L.shiftTrans γ y₀).source.ι := by
    simpa only [Category.assoc] using congrArg (· ≫ (L.shiftTrans γ y₀).source.ι) hcomp
  simpa only [Scheme.homOfLE_ι] using hcomp'

/-- **Existence of the glued transition system (BLR §5.2):** any strict `S`-birational group law
on a smooth separated reduced `S`-scheme with fibrewise-dense `S`-sections admits a
`TransGlueSystem L`. -/
theorem exists_transGlueSystem [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X) :
    Nonempty (TransGlueSystem L) :=
  ⟨⟨transIso L, transIso_over L, fun _ _ ↦ rfl, transDom_self L hDense, transIso_self L,
    transMatches L, transClosedGraph L hDense, transCocycle_pre L hDense, transCocycle L hDense⟩⟩


end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
