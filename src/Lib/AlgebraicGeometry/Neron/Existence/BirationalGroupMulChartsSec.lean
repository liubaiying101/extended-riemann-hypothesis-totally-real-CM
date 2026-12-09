module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsLeftMul
public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupTransHelpers
import Mathlib.Tactic.Lemma

/-! # Section-Picking Chart Compatibility for Multiplication (BLR §5.2) -/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

private lemma prodSndOpenMap_comp_id {K : Scheme.{u}} (X_K : Over K)
    {A B : X_K.left.Opens} {φ : A.toScheme ⟶ B.toScheme} {ψ : B.toScheme ⟶ A.toScheme}
    (hφ : φ ≫ B.ι ≫ X_K.hom = A.ι ≫ X_K.hom) (hψ : ψ ≫ A.ι ≫ X_K.hom = B.ι ≫ X_K.hom)
    (h : φ ≫ ψ = 𝟙 _) : prodSndOpenMap X_K φ hφ ≫ prodSndOpenMap X_K ψ hψ = 𝟙 _ := by
  rw [← cancel_mono (prodSnd X_K ⁻¹ᵁ A).ι, Category.id_comp]; apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, show pullback.fst X_K.hom X_K.hom = prodFst X_K from rfl,
      prodSndOpenMap_fst, prodSndOpenMap_fst]
  · rw [Category.assoc, Category.assoc, show pullback.snd X_K.hom X_K.hom = prodSnd X_K from rfl,
      prodSndOpenMap_snd, ← Category.assoc _ _ (ψ ≫ A.ι),
      show prodSndOpenMap X_K φ hφ ≫ IsOpenImmersion.lift B.ι ((prodSnd X_K ⁻¹ᵁ B).ι ≫ prodSnd X_K) _ =
        IsOpenImmersion.lift A.ι ((prodSnd X_K ⁻¹ᵁ A).ι ≫ prodSnd X_K) _ ≫ φ by
        rw [← cancel_mono B.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, prodSndOpenMap_snd],
      Category.assoc, ← Category.assoc φ, h, Category.id_comp, IsOpenImmersion.lift_fac]

private def ptLift {Z : Scheme.{u}} {K : CommRingCat.{u}} [Inhabited (Spec K)] [Subsingleton (Spec K)]
    (U : Z.Opens) (p : Spec K ⟶ Z) (hp : p default ∈ U) : Spec K ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι p
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hp)

private lemma ptLift_ι {Z : Scheme.{u}} {K : CommRingCat.{u}} [Inhabited (Spec K)] [Subsingleton (Spec K)]
    (U : Z.Opens) (p : Spec K ⟶ Z) (hp : p default ∈ U) : ptLift U p hp ≫ U.ι = p :=
  IsOpenImmersion.lift_fac _ _ _

private lemma ptLift_pt {Z : Scheme.{u}} {K : CommRingCat.{u}} [Inhabited (Spec K)] [Subsingleton (Spec K)]
    (U : Z.Opens) (p : Spec K ⟶ Z) (hp : p default ∈ U) : ptLift U p hp default = ⟨p default, hp⟩ :=
  U.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, ptLift_ι]; rfl)

lemma exists_c_z_of_sections [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (hDense : HasFiberwiseDenseSections X) {T₀ : Scheme.{u}} (t₀ : T₀) (t : T₀ ⟶ S)
    (y₀ : Spec (T₀.residueField t₀) ⟶ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).left)
    (hy₀ : y₀ ≫ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).hom = 𝟙 _)
    (V_c : (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).left.Opens) (hVc : Nonempty V_c) :
    ∃ c z : OverSection X,
      pbSec X (T₀.fromSpecResidueField t₀ ≫ t ≫ c.1) (by rw [Category.assoc, Category.assoc, c.2, Category.comp_id]) default ∈ V_c ∧
      (y₀ ≫ pbπX X (T₀.fromSpecResidueField t₀ ≫ t)) default ∈
        (transShift L none (some c) z).source := by
  let s := T₀.fromSpecResidueField t₀ ≫ t
  let X_K := pbScheme X s; let πX := pbπX X s; let πXX := pbπXX X s
  have : Smooth X_K.hom := inferInstanceAs (Smooth (pullback.snd X.hom s))
  let s₀ := t t₀; let φ_s : S.residueField s₀ ⟶ T₀.residueField t₀ := t.residueFieldMap t₀
  have hs_fac : Spec.map φ_s ≫ S.fromSpecResidueField s₀ = s := t.SpecMap_residueFieldMap_fromSpecResidueField t₀
  -- Left translation isomorphism `l_y` by `y₀` on `X_K`:
  let γy := leftGraph (X := X_K) ⟨y₀, hy₀⟩
  let Uy0 := leftMulSrc L s y₀ hy₀; let Vy := leftMulTgt L s y₀ hy₀
  let Uy := γy ⁻¹ᵁ (πXX ⁻¹ᵁ (L.leftShear.source ⊓ L.rightShear.source))
  have hUy_le : Uy ≤ Uy0 := fun _ h ↦ h.1
  have hUy_dense : Dense Uy.carrier := dense_leftGraph_pb s y₀ hy₀ (L.leftXDense_leftShear_source.inf L.leftXDense_rightShear_source)
  have hUy0_dense : Dense Uy0.carrier := hUy_dense.mono hUy_le
  let ly := leftMulIso L s y₀ hy₀
  have hly_over : ly.hom ≫ Vy.ι ≫ X_K.hom = Uy0.ι ≫ X_K.hom := leftMulIso_over L s y₀ hy₀
  have hly_inv_over : ly.inv ≫ Uy0.ι ≫ X_K.hom = Vy.ι ≫ X_K.hom := by rw [← hly_over, Iso.inv_hom_id_assoc]
  -- Product isomorphism `id × ly : prodSnd⁻¹(Uy0) ≅ prodSnd⁻¹(Vy)`:
  let PU := prodSnd X_K ⁻¹ᵁ Uy0; let PV := prodSnd X_K ⁻¹ᵁ Vy
  let eIdLy : PU.toScheme ≅ PV.toScheme :=
    ⟨prodSndOpenMap X_K ly.hom hly_over, prodSndOpenMap X_K ly.inv hly_inv_over,
     prodSndOpenMap_comp_id X_K hly_over hly_inv_over ly.hom_inv_id,
     prodSndOpenMap_comp_id X_K hly_inv_over hly_over ly.inv_hom_id⟩
  -- `Ω_L ≅ Ω_R` isomorphism `(c, w) ↦ (w, c⁻¹ w)` over `S` pulled back to `X_K ×_K X_K`:
  let Ω := L.leftShear.source ⊓ L.rightShear.source
  let mkΩ (sh : SBirationalIso (X ⊗ X) (X ⊗ X)) := sh.target.ι ''ᵁ ((sh.iso.inv ≫ sh.source.ι) ⁻¹ᵁ Ω)
  let Ω_L := mkΩ L.leftShear; let Ω_R := mkΩ L.rightShear
  have hΩ_le (sh : SBirationalIso (X ⊗ X) (X ⊗ X)) : mkΩ sh ≤ sh.target := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
  have hΩ_val (s₁ : SBirationalIso (X ⊗ X) (X ⊗ X)) (v : (mkΩ s₁).toScheme) :
      (s₁.iso.inv ≫ s₁.source.ι) ((X ⊗ X).left.homOfLE (hΩ_le s₁) v) ∈ Ω := by
    obtain ⟨u, hu, huv⟩ := v.2
    have hu' : (X ⊗ X).left.homOfLE (hΩ_le s₁) v = u := s₁.target.ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact huv.symm)
    exact hu' ▸ hu
  have hΩ_mem (s₁ s₂ : SBirationalIso (X ⊗ X) (X ⊗ X)) (hΩs : Ω ≤ s₂.source) :
      Set.range ((X ⊗ X).left.homOfLE (hΩ_le s₁) ≫ s₁.iso.inv ≫ s₁.source.ι) ⊆ Set.range s₂.source.ι := by
    rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; exact hΩs (hΩ_val s₁ v)
  let mkτ (s₁ s₂ : SBirationalIso (X ⊗ X) (X ⊗ X)) (hΩs : Ω ≤ s₂.source) :
      (mkΩ s₁).toScheme ⟶ (mkΩ s₂).toScheme :=
    IsOpenImmersion.lift (mkΩ s₂).ι
      (IsOpenImmersion.lift s₂.source.ι _ (hΩ_mem s₁ s₂ hΩs) ≫ s₂.iso.hom ≫ s₂.target.ι) (by
      rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]
      refine ⟨s₂.iso.hom (IsOpenImmersion.lift s₂.source.ι _ (hΩ_mem s₁ s₂ hΩs) v), ?_, rfl⟩
      change (s₂.iso.hom ≫ s₂.iso.inv ≫ s₂.source.ι) _ ∈ Ω
      rw [Iso.hom_inv_id_assoc, ← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]; exact hΩ_val s₁ v)
  have hmkτ_ι (s₁ s₂ : SBirationalIso (X ⊗ X) (X ⊗ X)) (hΩs : Ω ≤ s₂.source) :
      mkτ s₁ s₂ hΩs ≫ (mkΩ s₂).ι = IsOpenImmersion.lift s₂.source.ι _ (hΩ_mem s₁ s₂ hΩs) ≫ s₂.iso.hom ≫ s₂.target.ι :=
    IsOpenImmersion.lift_fac _ _ _
  have hmkτ_comp (s₁ s₂ : SBirationalIso (X ⊗ X) (X ⊗ X)) (h₁ : Ω ≤ s₁.source) (h₂ : Ω ≤ s₂.source) :
      mkτ s₁ s₂ h₂ ≫ mkτ s₂ s₁ h₁ = 𝟙 _ := by
    rw [← cancel_mono (mkΩ s₁).ι, Category.id_comp, Category.assoc, hmkτ_ι s₂ s₁ h₁]
    have h0 : mkτ s₁ s₂ h₂ ≫ (X ⊗ X).left.homOfLE (hΩ_le s₂) = IsOpenImmersion.lift s₂.source.ι _ (hΩ_mem s₁ s₂ h₂) ≫ s₂.iso.hom := by
      rw [← cancel_mono s₂.target.ι, Category.assoc, Scheme.homOfLE_ι, hmkτ_ι s₁ s₂ h₂, Category.assoc]
    have h1 : mkτ s₁ s₂ h₂ ≫ IsOpenImmersion.lift s₁.source.ι _ (hΩ_mem s₂ s₁ h₁) = (X ⊗ X).left.homOfLE (hΩ_le s₁) ≫ s₁.iso.inv := by
      rw [← cancel_mono s₁.source.ι, Category.assoc, IsOpenImmersion.lift_fac, reassoc_of% h0, Iso.hom_inv_id_assoc,
        IsOpenImmersion.lift_fac, Category.assoc]
    rw [reassoc_of% h1, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]
  let τ : Ω_L.toScheme ≅ Ω_R.toScheme :=
    ⟨mkτ L.leftShear L.rightShear inf_le_right, mkτ L.rightShear L.leftShear inf_le_left,
     hmkτ_comp _ _ inf_le_left inf_le_right, hmkτ_comp _ _ inf_le_right inf_le_left⟩
  have hτ_hom_ι := hmkτ_ι L.leftShear L.rightShear inf_le_right
  have hτ_over : τ.hom ≫ Ω_R.ι ≫ (X ⊗ X).hom = Ω_L.ι ≫ (X ⊗ X).hom := by
    rw [← Category.assoc, hτ_hom_ι, Category.assoc, Category.assoc, L.rightShear.over,
      IsOpenImmersion.lift_fac_assoc]; simp only [Category.assoc]
    rw [← L.leftShear.over, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι_assoc]
  have hτ_snd_fst : τ.hom ≫ Ω_R.ι ≫ prodFst X = Ω_L.ι ≫ prodSnd X := by
    rw [← Category.assoc, hτ_hom_ι, Category.assoc, Category.assoc, L.rightShear_fst,
      ← Category.assoc _ ((X ⊗ X).left.homOfLE L.rightShear_le),
      show IsOpenImmersion.lift L.rightShear.source.ι _ (hΩ_mem _ _ inf_le_right) ≫
          (X ⊗ X).left.homOfLE L.rightShear_le =
        (X ⊗ X).left.homOfLE (hΩ_le L.leftShear) ≫ L.leftShear.iso.inv ≫ (X ⊗ X).left.homOfLE L.leftShear_le by
        rw [← cancel_mono L.mulDom.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac,
          Category.assoc, Category.assoc, Scheme.homOfLE_ι],
      Category.assoc, Category.assoc, L.leftShear_inv_mul, Scheme.homOfLE_ι_assoc]
  have hτ_K_over := pbOpensIso_hom_over X s τ hτ_over
  have hτ_K_snd_fst : (pbOpensIso X s τ hτ_over).hom ≫ (πXX ⁻¹ᵁ Ω_R).ι ≫ prodFst X_K = (πXX ⁻¹ᵁ Ω_L).ι ≫ prodSnd X_K := by
    apply pullback.hom_ext
    · change _ ≫ _ ≫ prodFst X_K ≫ πX = _ ≫ prodSnd X_K ≫ πX
      rw [← pbπXX_fst, ← pbπXX_snd, reassoc_of% (pbOpensIso_hom_πXX X s τ hτ_over), hτ_snd_fst, IsOpenImmersion.lift_fac_assoc, Category.assoc]
    · change _ ≫ _ ≫ prodFst X_K ≫ X_K.hom = _ ≫ prodSnd X_K ≫ X_K.hom
      rw [Over.w (fst X_K X_K), hτ_K_over, ← Over.w (snd X_K X_K)]
  have hΩL_K_dense : Dense (πXX ⁻¹ᵁ Ω_L : (X_K ⊗ X_K).left.Opens).carrier :=
    dense_pbXX_preimage s s₀ φ_s hs_fac (L.leftShear.sDense_target.image_of_isSDense
      (L.leftShear.symm.isSDominant_toPartialMap Ω (L.leftShear.sDense_source.inf L.rightShear.sDense_source)))
  -- Open `Q₁` inside `PU`: `(c, z) ∈ PU` with `(id × ly)(c, z) ∈ πXX⁻¹(Ω_L)`:
  have : IsIso eIdLy.hom := Iso.isIso_hom eIdLy; have : IsIso eIdLy.inv := Iso.isIso_inv eIdLy
  have : IsOpenImmersion eIdLy.hom := inferInstance; have : IsOpenImmersion eIdLy.inv := inferInstance
  let Q₁ : PU.toScheme.Opens := (eIdLy.hom ≫ PV.ι) ⁻¹ᵁ (πXX ⁻¹ᵁ Ω_L)
  have hQ₁_dense : Dense Q₁.carrier := hΩL_K_dense.preimage (eIdLy.hom ≫ PV.ι).isOpenEmbedding.isOpenMap
  let toΩL : Q₁.toScheme ⟶ (πXX ⁻¹ᵁ Ω_L).toScheme :=
    IsOpenImmersion.lift (πXX ⁻¹ᵁ Ω_L).ι (Q₁.ι ≫ eIdLy.hom ≫ PV.ι) (preimage_range_subset _ _)
  have htoΩL : toΩL ≫ (πXX ⁻¹ᵁ Ω_L).ι = Q₁.ι ≫ eIdLy.hom ≫ PV.ι := IsOpenImmersion.lift_fac _ _ _
  let sw : (X_K ⊗ X_K).left ⟶ (X_K ⊗ X_K).left := pullback.lift (prodSnd X_K) (prodFst X_K) (by rw [Over.w, Over.w])
  have hsw_fst : sw ≫ prodFst X_K = prodSnd X_K := pullback.lift_fst _ _ _
  have hsw_snd : sw ≫ prodSnd X_K = prodFst X_K := pullback.lift_snd _ _ _
  have hsw2 : sw ≫ sw = 𝟙 _ := pullback.hom_ext
    (by change (sw ≫ sw) ≫ prodFst X_K = 𝟙 _ ≫ prodFst X_K; rw [Category.assoc, hsw_fst, hsw_snd, Category.id_comp])
    (by change (sw ≫ sw) ≫ prodSnd X_K = 𝟙 _ ≫ prodSnd X_K; rw [Category.assoc, hsw_snd, hsw_fst, Category.id_comp])
  let sw' : (X_K ⊗ X_K).left ≅ (X_K ⊗ X_K).left := ⟨sw, sw, hsw2, hsw2⟩
  let toPV : Q₁.toScheme ⟶ PV.toScheme :=
    IsOpenImmersion.lift PV.ι (toΩL ≫ (pbOpensIso X s τ hτ_over).hom ≫ (πXX ⁻¹ᵁ Ω_R).ι ≫ sw'.hom) (by
      rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]
      change prodSnd X_K ((toΩL ≫ (pbOpensIso X s τ hτ_over).hom ≫ (πXX ⁻¹ᵁ Ω_R).ι ≫ sw'.hom) u) ∈ Vy
      rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, Category.assoc, hsw_snd,
        hτ_K_snd_fst, ← Category.assoc, htoΩL, Category.assoc, Category.assoc, prodSndOpenMap_snd]
      exact (ly.hom _).2)
  have htoPV : toPV ≫ PV.ι = toΩL ≫ (pbOpensIso X s τ hτ_over).hom ≫ (πXX ⁻¹ᵁ Ω_R).ι ≫ sw'.hom := IsOpenImmersion.lift_fac _ _ _
  let Ψ : Q₁.toScheme ⟶ (X_K ⊗ X_K).left := toPV ≫ eIdLy.inv ≫ PU.ι
  have : IsIso (pbOpensIso X s τ hτ_over).hom := Iso.isIso_hom _; have : IsIso sw'.hom := Iso.isIso_hom sw'
  have : IsOpenImmersion toΩL := have : IsOpenImmersion (toΩL ≫ (πXX ⁻¹ᵁ Ω_L).ι) := htoΩL ▸ inferInstance; IsOpenImmersion.of_comp toΩL (πXX ⁻¹ᵁ Ω_L).ι
  have : IsOpenImmersion toPV := have : IsOpenImmersion (toPV ≫ PV.ι) := htoPV ▸ inferInstance; IsOpenImmersion.of_comp toPV PV.ι
  let Q₂ : Q₁.toScheme.Opens := Ψ ⁻¹ᵁ (πXX ⁻¹ᵁ L.rightShear.target)
  have hQ₂_dense : Dense Q₂.carrier := (dense_pbXX_preimage s s₀ φ_s hs_fac L.rightShear.sDense_target).preimage Ψ.isOpenMap
  have : UniversallyOpen (prodSnd X_K) := inferInstanceAs (UniversallyOpen (pullback.snd X_K.hom X_K.hom))
  have : UniversallyOpen (prodFst X_K) := inferInstanceAs (UniversallyOpen (pullback.fst X_K.hom X_K.hom))
  let W₀ : (X_K ⊗ X_K).left.Opens := (PU.ι ''ᵁ (Q₁.ι ''ᵁ Q₂)) ⊓ (prodSnd X_K ⁻¹ᵁ Uy)
  have hPU_dense : Dense PU.carrier := by dsimp only [PU]; exact hUy0_dense.preimage (prodSnd X_K).isOpenMap
  have hPU_Uy_dense : Dense (prodSnd X_K ⁻¹ᵁ Uy : (X_K ⊗ X_K).left.Opens).carrier := hUy_dense.preimage (prodSnd X_K).isOpenMap
  have hW₀_dense : Dense W₀.carrier := (dense_image_opens hPU_dense (dense_image_opens hQ₁_dense hQ₂_dense)).inter_of_isOpen_left
    hPU_Uy_dense (PU.ι ''ᵁ (Q₁.ι ''ᵁ Q₂)).isOpen
  let W : (X_K ⊗ X_K).left.Opens := W₀ ⊓ (prodFst X_K ⁻¹ᵁ V_c)
  have hW_ne : (W : Set (X_K ⊗ X_K).left).Nonempty := by
    obtain ⟨x, hx1, hx2⟩ := hW₀_dense.inter_open_nonempty _ (prodFst X_K ⁻¹ᵁ V_c).isOpen
      ⟨rightGraph (X := X_K) ⟨y₀, hy₀⟩ hVc.some.1, by
        change prodFst X_K (rightGraph (X := X_K) ⟨y₀, hy₀⟩ hVc.some.1) ∈ V_c
        rw [← Scheme.Hom.comp_apply, show rightGraph (X := X_K) ⟨y₀, hy₀⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _]; exact hVc.some.2⟩
    exact ⟨x, hx2, hx1⟩
  obtain ⟨c, w, hwW, hwc⟩ := exists_section_of_nonempty_fiberBaseChange X hDense t t₀
    ⟨prodFst X_K '' W.carrier, (prodFst X_K).isOpenMap _ W.isOpen⟩
    (let ⟨w, hw⟩ := hW_ne; ⟨⟨prodFst X_K w, w, hw, rfl⟩⟩)
  let c_K := pbSec X (s ≫ c.1) (by rw [Category.assoc, c.2, Category.comp_id])
  have hc_K : c_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  have hrange_lg : Set.range (leftGraph (X := X_K) ⟨c_K, hc_K⟩) = (prodFst X_K) ⁻¹' {c_K default} := by
    let γc := leftGraph (X := X_K) ⟨c_K, hc_K⟩
    have hγc₁ : γc ≫ prodFst X_K = X_K.hom ≫ c_K := pullback.lift_fst _ _ _
    have hγc₂ : γc ≫ prodSnd X_K = 𝟙 X_K.left := pullback.lift_snd _ _ _
    have hsnd_hom : prodSnd X_K ≫ X_K.hom = prodFst X_K ≫ X_K.hom := (Over.w (snd X_K X_K)).trans (Over.w (fst X_K X_K)).symm
    have hpb : IsPullback γc X_K.hom (prodFst X_K) c_K := ⟨⟨hγc₁⟩, ⟨PullbackCone.IsLimit.mk _
      (·.fst ≫ prodSnd X_K)
      (fun q ↦ pullback.hom_ext
        (by change (q.fst ≫ prodSnd X_K) ≫ γc ≫ prodFst X_K = q.fst ≫ prodFst X_K
            rw [hγc₁, Category.assoc q.fst, ← Category.assoc (prodSnd X_K), hsnd_hom, Category.assoc,
              reassoc_of% q.condition, ← Category.assoc c_K, hc_K, Category.id_comp, q.condition])
        (by change (q.fst ≫ prodSnd X_K) ≫ γc ≫ prodSnd X_K = q.fst ≫ prodSnd X_K; rw [hγc₂, Category.comp_id]))
      (fun q ↦ by rw [Category.assoc, hsnd_hom, reassoc_of% q.condition, hc_K, Category.comp_id])
      (fun q m hm _ ↦ by rw [← hm, Category.assoc, hγc₂, Category.comp_id])⟩⟩
    ext q; refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hq ↦ ?_⟩
    · rw [Set.mem_preimage, Set.mem_singleton_iff, ← hz, ← Scheme.Hom.comp_apply, hγc₁,
        Scheme.Hom.comp_apply, Subsingleton.elim (X_K.hom z) default]
    · obtain ⟨u, hu⟩ := (Scheme.Pullback.range_fst (prodFst X_K) c_K).symm.subset
        ((Set.mem_preimage.mp hq ▸ ⟨default, rfl⟩ : prodFst X_K q ∈ Set.range c_K))
      let e := hpb.isoPullback
      exact ⟨e.inv u, by rw [← hu, ← Scheme.Hom.comp_apply,
        ← show e.hom ≫ pullback.fst (prodFst X_K) c_K = leftGraph (X := X_K) ⟨c_K, hc_K⟩ from
          IsPullback.isoPullback_hom_fst hpb,
        ← Category.assoc e.inv, show e.inv ≫ e.hom = 𝟙 _ from e.inv_hom_id, Category.id_comp]⟩
  obtain ⟨z₀, hz₀⟩ := hrange_lg ▸ (show w ∈ (prodFst X_K) ⁻¹' {c_K default} from hwc)
  obtain ⟨z, hz⟩ := exists_section_of_nonempty_fiberBaseChange X hDense t t₀
    (leftGraph (X := X_K) ⟨c_K, hc_K⟩ ⁻¹ᵁ W)
    ⟨⟨z₀, by change leftGraph (X := X_K) ⟨c_K, hc_K⟩ z₀ ∈ W; rw [hz₀]; exact hwW⟩⟩
  let z_K := pbSec X (s ≫ z.1) (by rw [Category.assoc, z.2, Category.comp_id])
  have hz_K : z_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  have hw_mem : leftGraph (X := X_K) ⟨c_K, hc_K⟩ (z_K default) ∈ W := hz
  refine ⟨c, z, ?_, ?_⟩
  · have h := hw_mem.2; change prodFst X_K (leftGraph (X := X_K) ⟨c_K, hc_K⟩ (z_K default)) ∈ V_c at h
    rwa [← Scheme.Hom.comp_apply, show leftGraph (X := X_K) ⟨c_K, hc_K⟩ ≫ prodFst X_K = X_K.hom ≫ c_K from pullback.lift_fst _ _ _,
      Scheme.Hom.comp_apply, Subsingleton.elim (X_K.hom (z_K default)) default] at h
  have hpt_Uy : z_K default ∈ Uy := by
    have h := hw_mem.1.2; change prodSnd X_K (leftGraph (X := X_K) ⟨c_K, hc_K⟩ (z_K default)) ∈ Uy at h
    rwa [← Scheme.Hom.comp_apply, show leftGraph (X := X_K) ⟨c_K, hc_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _] at h
  let y_pt_hom := y₀ ≫ πX
  have hy_pt_hom : y_pt_hom ≫ X.hom = s := by
    dsimp only [y_pt_hom]; rw [Category.assoc, pullback.condition,
      show pullback.snd X.hom s = X_K.hom from rfl, ← Category.assoc, hy₀, Category.id_comp]
  have hcomp_yz : z_K ≫ γy ≫ πXX = y_pt_hom ≫ rightGraph z := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst,
        reassoc_of% (show γy ≫ prodFst X_K = X_K.hom ≫ y₀ from pullback.lift_fst _ _ _),
        ← Category.assoc z_K, hz_K, Category.id_comp, Category.assoc y_pt_hom,
        show rightGraph z ≫ prodFst X = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id]
    · rw [Category.assoc, Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd,
        reassoc_of% (show γy ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _), pbSec_πX,
        Category.assoc y_pt_hom, show rightGraph z ≫ prodSnd X = X.hom ≫ z.1 from pullback.lift_snd _ _ _,
        reassoc_of% hy_pt_hom]
  have h_yz_rt : y_pt_hom default ∈ (L.rightTrans z).source := by
    rw [L.rightTrans_source]
    exact (show (y_pt_hom ≫ rightGraph z) default ∈ L.leftShear.source ⊓ L.rightShear.source by
      rw [← hcomp_yz, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact hpt_Uy).2
  have h_yz_none : y_pt_hom default ∈ (L.shiftTrans none z).source := by
    rw [shiftTrans, compSBirationalIso_source]; exact ⟨⟨_, h_yz_rt⟩, trivial, rfl⟩
  let z_Uy0 := ptLift Uy0 z_K (hUy_le hpt_Uy)
  have hz_Uy0 : z_Uy0 ≫ Uy0.ι = z_K := ptLift_ι _ _ _
  let w_K := z_Uy0 ≫ ly.hom ≫ Vy.ι
  have hw_K_over : w_K ≫ X_K.hom = 𝟙 _ := by simp only [w_K, Category.assoc, hly_over]; rw [← Category.assoc, hz_Uy0, hz_K]
  let w_pt_hom := w_K ≫ πX
  have hw_pt_over : w_pt_hom ≫ X.hom = s := by
    dsimp only [w_pt_hom]; rw [Category.assoc, pullback.condition,
      show pullback.snd X.hom s = X_K.hom from rfl, ← Category.assoc, hw_K_over, Category.id_comp]
  let y_rt := ptLift (L.rightTrans z).source y_pt_hom h_yz_rt
  have hw_rt : ((L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι) ⟨y_pt_hom default, h_yz_rt⟩ = w_pt_hom default := by
    obtain ⟨hrR, hmulR⟩ := L.rightTrans_eq_mul z
    rw [← ptLift_pt (L.rightTrans z).source y_pt_hom h_yz_rt, ← Scheme.Hom.comp_apply, hmulR]
    have hcomp_eq : (z_Uy0 ≫ Uy0.ι ≫ γy) ≫ πXX = y_rt ≫ (L.rightTrans z).source.ι ≫ rightGraph z := by
      rw [Category.assoc z_Uy0, Category.assoc Uy0.ι, ← Category.assoc z_Uy0, hz_Uy0, hcomp_yz, ← Category.assoc y_rt, ptLift_ι]
    have hr_z : Set.range ((z_Uy0 ≫ Uy0.ι ≫ γy) ≫ πXX) ⊆ Set.range L.mulDom.ι := by
      rw [hcomp_eq]; rintro _ ⟨u, rfl⟩; rw [Scheme.Hom.comp_apply]; exact hrR ⟨_, rfl⟩
    rw [show w_pt_hom = y_rt ≫ IsOpenImmersion.lift L.mulDom.ι ((L.rightTrans z).source.ι ≫ rightGraph z) hrR ≫ L.mulHom by
      dsimp only [w_pt_hom, w_K]; simp only [Category.assoc]
      dsimp only [ly, Vy, πX]; rw [leftMulIso_mul L s y₀ hy₀ z_Uy0 hr_z, ← Category.assoc y_rt]
      congr 1; rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac, Category.assoc y_rt, IsOpenImmersion.lift_fac]
      exact hcomp_eq]
  rw [transShift_source]; refine ⟨⟨y_pt_hom default, h_yz_none⟩, ?_, rfl⟩
  have hshift_none : ((L.shiftTrans none z).iso.hom ≫ (L.shiftTrans none z).target.ι) ⟨y_pt_hom default, h_yz_none⟩ =
      w_pt_hom default := by
    obtain ⟨h₁, h₂, heq⟩ := compSBirationalIso_spec (L.rightTrans z) (idSBirationalIso X)
    change _ ≫ X.left.homOfLE h₂ ≫ 𝟙 _ ≫ (idSBirationalIso X).target.ι = _ at heq
    rw [Category.id_comp, Scheme.homOfLE_ι] at heq
    have hpt : X.left.homOfLE h₁ ⟨y_pt_hom default, h_yz_none⟩ = ⟨y_pt_hom default, h_yz_rt⟩ :=
      (L.rightTrans z).source.ι.isOpenEmbedding.injective (by
        change (X.left.homOfLE h₁ ≫ (L.rightTrans z).source.ι) _ = _; rw [Scheme.homOfLE_ι]; rfl)
    calc ((L.shiftTrans none z).iso.hom ≫ (L.shiftTrans none z).target.ι) ⟨y_pt_hom default, h_yz_none⟩
        = (X.left.homOfLE h₁ ≫ (L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι) ⟨y_pt_hom default, h_yz_none⟩ :=
          congrArg (fun f ↦ f ⟨y_pt_hom default, h_yz_none⟩) heq
      _ = ((L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι) (X.left.homOfLE h₁ ⟨y_pt_hom default, h_yz_none⟩) :=
          Scheme.Hom.comp_apply (X.left.homOfLE h₁) ((L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι) _
      _ = w_pt_hom default := by rw [hpt, hw_rt]
  change ((L.shiftTrans none z).iso.hom ≫ (L.shiftTrans none z).target.ι) ⟨y_pt_hom default, h_yz_none⟩ ∈
    (L.shiftTrans (some c) z).target
  rw [hshift_none, shiftTrans, compSBirationalIso_target]
  obtain ⟨q₁, ⟨q₂, hq₂, hq₁₂⟩, hq₁⟩ := hw_mem.1.1
  have hq₂_mem : PU.ι (Q₁.ι q₂) = leftGraph (X := X_K) ⟨c_K, hc_K⟩ (z_K default) := (congrArg PU.ι hq₁₂).trans hq₁
  let q_Spec : Spec (T₀.residueField t₀) ⟶ Q₁.toScheme :=
    IsOpenImmersion.lift (Q₁.ι ≫ PU.ι) (z_K ≫ leftGraph (X := X_K) ⟨c_K, hc_K⟩)
      (by rintro _ ⟨u, rfl⟩; rw [Subsingleton.elim u default]; exact ⟨q₂, by rw [Scheme.Hom.comp_apply]; exact hq₂_mem⟩)
  have hq_Spec_ι : q_Spec ≫ Q₁.ι ≫ PU.ι = z_K ≫ leftGraph (X := X_K) ⟨c_K, hc_K⟩ := IsOpenImmersion.lift_fac _ _ _
  have hq_Spec_pt : q_Spec default = q₂ :=
    (Q₁.ι ≫ PU.ι).isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hq_Spec_ι]; exact hq₂_mem.symm)
  have hq_ΩL_eq : q_Spec ≫ toΩL ≫ (πXX ⁻¹ᵁ Ω_L).ι ≫ πXX = w_pt_hom ≫ leftGraph c := by
    rw [← Category.assoc toΩL, htoΩL]; apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst,
        reassoc_of% (prodSndOpenMap_fst X_K ly.hom hly_over), ← Category.assoc Q₁.ι PU.ι,
        ← Category.assoc q_Spec, hq_Spec_ι, Category.assoc z_K,
        reassoc_of% (show leftGraph (X := X_K) ⟨c_K, hc_K⟩ ≫ prodFst X_K = X_K.hom ≫ c_K from pullback.lift_fst _ _ _),
        Category.assoc, reassoc_of% hz_K, pbSec_πX, Category.assoc,
        show leftGraph c ≫ prodFst X = X.hom ≫ c.1 from pullback.lift_fst _ _ _, reassoc_of% hw_pt_over]; rfl
    · have hq_Uy0 : q_Spec ≫ Q₁.ι ≫ IsOpenImmersion.lift Uy0.ι (PU.ι ≫ prodSnd X_K)
          (preimage_range_subset (prodSnd X_K) Uy0) = z_Uy0 := by
        rw [← cancel_mono Uy0.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac, hz_Uy0,
          ← Category.assoc Q₁.ι PU.ι, ← Category.assoc q_Spec, hq_Spec_ι, Category.assoc,
          show leftGraph (X := X_K) ⟨c_K, hc_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]
      dsimp only [Uy0, PU] at hq_Uy0
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd,
        reassoc_of% (prodSndOpenMap_snd X_K ly.hom hly_over)]; simp only [Category.assoc]
      rw [reassoc_of% hq_Uy0, show leftGraph c ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]; rfl
  let liftΩL := IsOpenImmersion.lift Ω_L.ι ((πXX ⁻¹ᵁ Ω_L).ι ≫ πXX) (preimage_range_subset _ _)
  have hliftΩL : liftΩL ≫ Ω_L.ι = (πXX ⁻¹ᵁ Ω_L).ι ≫ πXX := IsOpenImmersion.lift_fac _ _ _
  have hw_lt : w_pt_hom default ∈ (L.leftTrans c).target := by
    rw [L.leftTrans_target]; apply hΩ_le L.leftShear
    change (w_pt_hom ≫ leftGraph c) default ∈ Ω_L
    rw [← hq_ΩL_eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (πXX ⁻¹ᵁ Ω_L).ι πXX, ← hliftΩL, Scheme.Hom.comp_apply]; exact (liftΩL _).2
  let u_ls_hom := q_Spec ≫ toΩL ≫ liftΩL ≫ (X ⊗ X).left.homOfLE (hΩ_le L.leftShear) ≫ L.leftShear.iso.inv
  let u_pt_hom := u_ls_hom ≫ L.leftShear.source.ι ≫ prodSnd X
  have hu_over : u_pt_hom ≫ X.hom = s := by
    dsimp only [u_pt_hom, u_ls_hom]; simp only [Category.assoc]
    rw [Over.w (snd X X), ← L.leftShear.over, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι_assoc,
      reassoc_of% hliftΩL, reassoc_of% hq_ΩL_eq,
      show leftGraph c ≫ (X ⊗ X).hom = X.hom by
        rw [← Over.w (snd X X), reassoc_of% (show leftGraph c ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _)],
      hw_pt_over]
  have hu_lg : u_pt_hom ≫ leftGraph c = u_ls_hom ≫ L.leftShear.source.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, show leftGraph c ≫ pullback.fst X.hom X.hom = X.hom ≫ c.1 from pullback.lift_fst _ _ _,
        reassoc_of% hu_over]; dsimp only [u_ls_hom]; simp only [Category.assoc]
      rw [show pullback.fst X.hom X.hom = prodFst X from rfl,
        show L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ prodFst X = L.leftShear.target.ι ≫ prodFst X by
          rw [← L.leftShear_fst, Iso.inv_hom_id_assoc],
        Scheme.homOfLE_ι_assoc, reassoc_of% hliftΩL, reassoc_of% hq_ΩL_eq,
        show leftGraph c ≫ prodFst X = X.hom ≫ c.1 from pullback.lift_fst _ _ _, reassoc_of% hw_pt_over]
    · rw [Category.assoc, show leftGraph c ≫ pullback.snd X.hom X.hom = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]; rfl
  have hu_lt : u_pt_hom default ∈ (L.leftTrans c).source := by
    rw [L.leftTrans_source]; change (u_pt_hom ≫ leftGraph c) default ∈ L.leftShear.source; rw [hu_lg]; exact (u_ls_hom default).2
  let u_lt_hom := ptLift (L.leftTrans c).source u_pt_hom hu_lt
  have hu_lt_pt : u_lt_hom default = ⟨u_pt_hom default, hu_lt⟩ := ptLift_pt _ _ _
  have hu_inv_lt : ((L.leftTrans c).iso.inv ≫ (L.leftTrans c).source.ι) ⟨w_pt_hom default, hw_lt⟩ = u_pt_hom default := by
    obtain ⟨hrL, hmulL⟩ := L.leftTrans_eq_mul c
    have hw_mul : u_lt_hom ≫ (L.leftTrans c).iso.hom ≫ (L.leftTrans c).target.ι = w_pt_hom := by
      rw [hmulL, ← Category.assoc u_lt_hom,
        show u_lt_hom ≫ IsOpenImmersion.lift L.mulDom.ι ((L.leftTrans c).source.ι ≫ leftGraph c) hrL =
          u_ls_hom ≫ (X ⊗ X).left.homOfLE L.leftShear_le by
        rw [← cancel_mono L.mulDom.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc u_lt_hom,
          ptLift_ι, hu_lg, Category.assoc u_ls_hom, Scheme.homOfLE_ι],
        Category.assoc, ← L.leftShear_snd]; dsimp only [u_ls_hom]; simp only [Category.assoc]
      rw [Iso.inv_hom_id_assoc, Scheme.homOfLE_ι_assoc, reassoc_of% hliftΩL, reassoc_of% hq_ΩL_eq,
        show leftGraph c ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]
    have hpt_w : (L.leftTrans c).iso.hom ⟨u_pt_hom default, hu_lt⟩ = ⟨w_pt_hom default, hw_lt⟩ :=
      (L.leftTrans c).target.ι.isOpenEmbedding.injective
        (by rw [← hu_lt_pt, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hw_mul]; rfl)
    calc ((L.leftTrans c).iso.inv ≫ (L.leftTrans c).source.ι) ⟨w_pt_hom default, hw_lt⟩
        = (L.leftTrans c).source.ι ((L.leftTrans c).iso.inv ((L.leftTrans c).iso.hom ⟨u_pt_hom default, hu_lt⟩)) := by rw [← hpt_w]; rfl
      _ = u_pt_hom default := by change (L.leftTrans c).source.ι (((L.leftTrans c).iso.hom ≫ (L.leftTrans c).iso.inv) _) = _; rw [(L.leftTrans c).iso.hom_inv_id]; rfl
  refine ⟨⟨w_pt_hom default, hw_lt⟩, ?_, rfl⟩
  change ((L.leftTrans c).iso.inv ≫ (L.leftTrans c).source.ι) ⟨w_pt_hom default, hw_lt⟩ ∈ (L.rightTrans z).target
  rw [hu_inv_lt, L.rightTrans_target]
  have hΨ_eq : q_Spec ≫ Ψ ≫ πXX = u_pt_hom ≫ rightGraph z := by
    apply pullback.hom_ext
    · dsimp only [πXX, Ψ]; simp only [Category.assoc]
      rw [show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst,
        reassoc_of% (prodSndOpenMap_fst X_K ly.inv hly_inv_over), ← Category.assoc toPV, htoPV,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc, reassoc_of% hsw_fst, ← pbπXX_snd,
        reassoc_of% (pbOpensIso_hom_πXX X s τ hτ_over), Category.assoc,
        show IsOpenImmersion.lift Ω_L.ι ((πXX ⁻¹ᵁ Ω_L).ι ≫ πXX) (preimage_range_subset πXX Ω_L) = liftΩL from rfl,
        show τ.hom ≫ Ω_R.ι ≫ prodSnd X =
            (X ⊗ X).left.homOfLE (hΩ_le L.leftShear) ≫ L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ prodSnd X by
          rw [← Category.assoc, hτ_hom_ι, Category.assoc, Category.assoc, L.rightShear_snd, IsOpenImmersion.lift_fac_assoc]; simp only [Category.assoc],
        ← Category.assoc liftΩL, ← Category.assoc toΩL, ← Category.assoc q_Spec,
        show rightGraph z ≫ prodFst X = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id]; simp only [Category.assoc]
    · dsimp only [πXX, Ψ]; simp only [Category.assoc]
      have h_snd_id : q_Spec ≫ toPV ≫ IsOpenImmersion.lift Vy.ι (PV.ι ≫ prodSnd X_K) (preimage_range_subset (prodSnd X_K) Vy) =
          q_Spec ≫ Q₁.ι ≫ IsOpenImmersion.lift Uy0.ι (PU.ι ≫ prodSnd X_K) (preimage_range_subset (prodSnd X_K) Uy0) ≫ ly.hom := by
        rw [← cancel_mono Vy.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc toPV, htoPV,
          Category.assoc, Category.assoc, Category.assoc, hsw_snd, hτ_K_snd_fst, ← Category.assoc toΩL, htoΩL,
          Category.assoc Q₁.ι, Category.assoc, prodSndOpenMap_snd]; simp only [Category.assoc]; rfl
      dsimp only [Uy0, PU, Vy] at h_snd_id
      have h_lift_src := IsOpenImmersion.lift_fac (L.leftMulSrc s y₀ hy₀).ι
        ((prodSnd X_K ⁻¹ᵁ L.leftMulSrc s y₀ hy₀).ι ≫ prodSnd X_K) (preimage_range_subset _ _)
      rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd,
        reassoc_of% (prodSndOpenMap_snd X_K ly.inv hly_inv_over), reassoc_of% h_snd_id, Iso.hom_inv_id_assoc,
        reassoc_of% h_lift_src, ← Category.assoc Q₁.ι, ← Category.assoc q_Spec,
        show (prodSnd X_K ⁻¹ᵁ L.leftMulSrc s y₀ hy₀).ι = PU.ι from rfl, hq_Spec_ι, Category.assoc,
        reassoc_of% (show leftGraph (X := X_K) ⟨c_K, hc_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _)]
      dsimp only [z_K]; rw [pbSec_πX, show rightGraph z ≫ prodSnd X = X.hom ≫ z.1 from pullback.lift_snd _ _ _,
        reassoc_of% hu_over]
  change (u_pt_hom ≫ rightGraph z) default ∈ L.rightShear.target
  rw [← hΨ_eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hq_Spec_pt]; exact hq₂
end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
