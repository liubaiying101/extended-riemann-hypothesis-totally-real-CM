module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMul
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Identity Section on the Glued Group Scheme (BLR §5.3)

Constructs `gluedOne : 𝟙_ (Over S) ⟶ T.gluedOver`, proves left and right unit laws
`one_gluedMul` / `gluedMul_one` (plus `one_gmul` / `gmul_one`), and establishes the cancellation
corollary `eq_gluedOne_of_sec_mul_eq` used for inverses.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw.TransGlueSystem

variable {S : Scheme.{u}} {X : Over S} {L : StrictBirationalGroupLaw X}

/-! ### 1. Pointwise multiplication `gmul` and cover helper -/

/-- Open cover of a scheme `Z` from a family of opens with supremum `⊤`. -/
abbrev openCoverOfISup {Z : Scheme.{u}} {ι : Type*} (U : ι → Z.Opens) (hU : iSup U = ⊤) : Z.OpenCover where
  I₀ := ι; X i := (U i).toScheme; f i := (U i).ι
  mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨fun z ↦ let ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top z); ⟨i, ⟨z, hi⟩, rfl⟩, inferInstance⟩

lemma iSup_preimage_eq_top {A B : Scheme.{u}} {ι : Type*} (f : A ⟶ B) (U : ι → B.Opens) (hU : iSup U = ⊤) :
    (⨆ i, f ⁻¹ᵁ U i) = ⊤ := eq_top_iff.2 fun a _ ↦
  let ⟨i, hi⟩ := Opens.mem_iSup.mp (show f a ∈ iSup U from hU.symm ▸ Opens.mem_top _); Opens.mem_iSup.2 ⟨i, hi⟩

/-- Pointwise multiplication of `Z`-valued points of `T.gluedOver`. -/
def gmul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} (f g : Z ⟶ T.gluedOver) : Z ⟶ T.gluedOver :=
  lift f g ≫ T.gluedMul hDense

/-- An `S`-section `a : OverSection X` viewed as a morphism `𝟙_ (Over S) ⟶ X`. -/
def secHom (a : OverSection X) : 𝟙_ (Over S) ⟶ X := Over.homMk a.1 (by simp [a.2])

lemma comp_gmul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {W Z : Over S} (k : W ⟶ Z) (f g : Z ⟶ T.gluedOver) :
    k ≫ T.gmul hDense f g = T.gmul hDense (k ≫ f) (k ≫ g) := by rw [gmul, ← Category.assoc, comp_lift, gmul]

lemma gmul_assoc [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} (f g h : Z ⟶ T.gluedOver) :
    T.gmul hDense (T.gmul hDense f g) h = T.gmul hDense f (T.gmul hDense g h) := by
  let m := T.gluedMul hDense
  have h1 : lift (lift f g ≫ m) h = lift (lift f g) h ≫ (m ⊗ₘ 𝟙 _) := by apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2 : lift (lift f g) h ≫ (α_ _ _ _).hom = lift f (lift g h) := by apply CartesianMonoidalCategory.hom_ext; simp; apply CartesianMonoidalCategory.hom_ext <;> simp
  have h3 : lift f (lift g h) ≫ (𝟙 _ ⊗ₘ m) = lift f (lift g h ≫ m) := by apply CartesianMonoidalCategory.hom_ext <;> simp
  change lift (lift f g ≫ m) h ≫ m = lift f (lift g h ≫ m) ≫ m
  rw [h1, Category.assoc, T.gluedMul_assoc hDense, ← Category.assoc, h2, ← Category.assoc, h3]

lemma gmul_mulDom [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} (a b : Z ⟶ X)
    (m : Z.left ⟶ L.mulDom.toScheme) (hm : m ≫ L.mulDom.ι = (lift a b).left) :
    (T.gmul hDense (a ≫ T.chartι none) (b ≫ T.chartι none)).left = m ≫ L.mulHom ≫ (T.chartι none).left := by
  have hlift : lift (a ≫ T.chartι none) (b ≫ T.chartι none) = lift a b ≫ (T.chartι none ⊗ₘ T.chartι none) := by apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [gmul, hlift, Category.assoc, Over.comp_left, ← hm, Category.assoc, Over.comp_left, T.mulDom_gluedMul hDense]

/-! ### 2. Open covers by `S`-sections via `bcPair` -/

/-- Open `Ω_R ⊆ X ×_S X` of pairs `(a, b) ∈ leftShear.source` with `(a · b, a) ∈ leftShear.target`. -/
def invPairDomR (L : StrictBirationalGroupLaw X) : (X ⊗ X).left.Opens :=
  L.leftShear.source.ι ''ᵁ ((L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ (β_ X X).hom.left) ⁻¹ᵁ L.leftShear.target)

/-- Open `Ω_L ⊆ X ×_S X` of pairs `(c, d) ∈ rightShear.source` with `(d, c · d) ∈ rightShear.target`. -/
def invPairDomL (L : StrictBirationalGroupLaw X) : (X ⊗ X).left.Opens :=
  L.rightShear.source.ι ''ᵁ ((L.rightShear.iso.hom ≫ L.rightShear.target.ι ≫ (β_ X X).hom.left) ⁻¹ᵁ L.rightShear.target)

lemma isSDense_invPairDomR (L : StrictBirationalGroupLaw X) : IsSDense (X ⊗ X).hom (invPairDomR L) := by
  have : IsIso (β_ X X).hom.left := by rw [Over.braiding_hom_left]; infer_instance
  exact L.leftShear.sDense_source.image_of_isSDense (L.leftShear.sDense_target.preimage_of_universallyOpen
    (by rw [Category.assoc, Category.assoc, Over.w (β_ X X).hom, L.leftShear.over]))

lemma isSDense_invPairDomL (L : StrictBirationalGroupLaw X) : IsSDense (X ⊗ X).hom (invPairDomL L) := by
  have : IsIso (β_ X X).hom.left := by rw [Over.braiding_hom_left]; infer_instance
  exact L.rightShear.sDense_source.image_of_isSDense (L.rightShear.sDense_target.preimage_of_universallyOpen
    (by rw [Category.assoc, Category.assoc, Over.w (β_ X X).hom, L.rightShear.over]))

lemma range_leftGraph_fiber {K : Type u} [Field K] {Y : Over (Spec (.of K))} (a : OverSection Y) :
    Set.range (leftGraph (X := Y) a) = (prodFst Y) ⁻¹' {a.1 default} := by
  have hγ₁ : leftGraph (X := Y) a ≫ prodFst Y = Y.hom ≫ a.1 := pullback.lift_fst _ _ _
  have hγ₂ : leftGraph (X := Y) a ≫ prodSnd Y = 𝟙 Y.left := pullback.lift_snd _ _ _
  have hsnd : prodSnd Y ≫ Y.hom = prodFst Y ≫ Y.hom := (Over.w (snd Y Y)).trans (Over.w (fst Y Y)).symm
  have hpb : IsPullback (leftGraph (X := Y) a) Y.hom (prodFst Y) a.1 := ⟨⟨hγ₁⟩, ⟨PullbackCone.IsLimit.mk _ (·.fst ≫ prodSnd Y)
    (fun q ↦ pullback.hom_ext
      (by change (q.fst ≫ prodSnd Y) ≫ leftGraph (X := Y) a ≫ prodFst Y = q.fst ≫ prodFst Y
          rw [hγ₁, Category.assoc q.fst, ← Category.assoc (prodSnd Y), hsnd, Category.assoc, reassoc_of% q.condition, ← Category.assoc a.1, a.2, Category.id_comp, q.condition])
      (by change (q.fst ≫ prodSnd Y) ≫ leftGraph (X := Y) a ≫ prodSnd Y = q.fst ≫ prodSnd Y; rw [hγ₂, Category.comp_id]))
    (fun q ↦ by rw [Category.assoc, hsnd, reassoc_of% q.condition, a.2, Category.comp_id])
    (fun q m hm _ ↦ by rw [← hm, Category.assoc, hγ₂, Category.comp_id])⟩⟩
  ext q; refine ⟨fun ⟨z, hz⟩ ↦ by rw [Set.mem_preimage, Set.mem_singleton_iff, ← hz, ← Scheme.Hom.comp_apply, hγ₁, Scheme.Hom.comp_apply, Subsingleton.elim (Y.hom z) default], fun hq ↦ ?_⟩
  obtain ⟨u, hu⟩ := (Scheme.Pullback.range_fst (prodFst Y) a.1).symm.subset ((Set.mem_preimage.mp hq ▸ ⟨default, rfl⟩ : prodFst Y q ∈ Set.range a.1))
  let e := hpb.isoPullback
  exact ⟨e.inv u, by rw [← hu, ← Scheme.Hom.comp_apply, ← show e.hom ≫ pullback.fst (prodFst Y) a.1 = leftGraph (X := Y) a from IsPullback.isoPullback_hom_fst hpb, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp]⟩

lemma range_rightGraph_fiber {K : Type u} [Field K] {Y : Over (Spec (.of K))} (b : OverSection Y) :
    Set.range (rightGraph (X := Y) b) = (prodSnd Y) ⁻¹' {b.1 default} := by
  have hγ₁ : rightGraph (X := Y) b ≫ prodFst Y = 𝟙 Y.left := pullback.lift_fst _ _ _
  have hγ₂ : rightGraph (X := Y) b ≫ prodSnd Y = Y.hom ≫ b.1 := pullback.lift_snd _ _ _
  have hfst : prodFst Y ≫ Y.hom = prodSnd Y ≫ Y.hom := (Over.w (fst Y Y)).trans (Over.w (snd Y Y)).symm
  have hpb : IsPullback (rightGraph (X := Y) b) Y.hom (prodSnd Y) b.1 := ⟨⟨hγ₂⟩, ⟨PullbackCone.IsLimit.mk _ (·.fst ≫ prodFst Y)
    (fun q ↦ pullback.hom_ext
      (by change (q.fst ≫ prodFst Y) ≫ rightGraph (X := Y) b ≫ prodFst Y = q.fst ≫ prodFst Y; rw [hγ₁, Category.comp_id])
      (by change (q.fst ≫ prodFst Y) ≫ rightGraph (X := Y) b ≫ prodSnd Y = q.fst ≫ prodSnd Y
          rw [hγ₂, Category.assoc q.fst, ← Category.assoc (prodFst Y), hfst, Category.assoc, reassoc_of% q.condition, ← Category.assoc b.1, b.2, Category.id_comp, q.condition]))
    (fun q ↦ by rw [Category.assoc, hfst, reassoc_of% q.condition, b.2, Category.comp_id])
    (fun q m hm _ ↦ by rw [← hm, Category.assoc, hγ₁, Category.comp_id])⟩⟩
  ext q; refine ⟨fun ⟨z, hz⟩ ↦ by rw [Set.mem_preimage, Set.mem_singleton_iff, ← hz, ← Scheme.Hom.comp_apply, hγ₂, Scheme.Hom.comp_apply, Subsingleton.elim (Y.hom z) default], fun hq ↦ ?_⟩
  obtain ⟨u, hu⟩ := (Scheme.Pullback.range_fst (prodSnd Y) b.1).symm.subset ((Set.mem_preimage.mp hq ▸ ⟨default, rfl⟩ : prodSnd Y q ∈ Set.range b.1))
  let e := hpb.isoPullback
  exact ⟨e.inv u, by rw [← hu, ← Scheme.Hom.comp_apply, ← show e.hom ≫ pullback.fst (prodSnd Y) b.1 = rightGraph (X := Y) b from IsPullback.isoPullback_hom_fst hpb, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp]⟩

lemma iSup_bcPair_preimage_eq_top [Smooth X.hom] [Surjective X.hom]
    (hDense : HasFiberwiseDenseSections X) {Ω : (X ⊗ X).left.Opens} (hΩ : IsSDense (X ⊗ X).hom Ω) :
    (⨆ p : OverSection X × OverSection X, bcPair p.1 p.2 ⁻¹ᵁ Ω) = ⊤ := by
  refine eq_top_iff.2 fun s₀ _ ↦ Opens.mem_iSup.2 ?_
  let s := S.fromSpecResidueField s₀ ≫ 𝟙 S; let X_K := pbScheme X s; let πXX := pbπXX X s
  have hX_ne : Nonempty X_K.left := by
    obtain ⟨x₀, hx₀⟩ := X.hom.surjective s₀
    obtain ⟨z, _⟩ := (Scheme.Pullback.range_fst X.hom s).symm.subset (by rw [show s = S.fromSpecResidueField s₀ from Category.comp_id _]; exact ⟨default, by rw [Scheme.fromSpecResidueField_apply, hx₀]⟩)
    exact ⟨z⟩
  let W : (X_K ⊗ X_K).left.Opens := πXX ⁻¹ᵁ Ω
  obtain ⟨w, _, hwW⟩ := (dense_pbXX_preimage s s₀ (𝟙 _) (by simp [s]) hΩ).inter_open_nonempty _ isOpen_univ ⟨pullback.lift (𝟙 X_K.left) (𝟙 X_K.left) rfl hX_ne.some, trivial⟩
  have : UniversallyOpen (prodFst X_K) := inferInstanceAs (UniversallyOpen (pullback.fst X_K.hom X_K.hom))
  obtain ⟨a, w', hw'W, hw'a⟩ := exists_section_of_nonempty_fiberBaseChange X hDense (𝟙 S) s₀ ⟨prodFst X_K '' W.carrier, (prodFst X_K).isOpenMap _ W.isOpen⟩ ⟨⟨prodFst X_K w, w, hwW, rfl⟩⟩
  let a_K := pbSec X (s ≫ a.1) (by rw [Category.assoc, a.2, Category.comp_id]); have ha_K : a_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  obtain ⟨b₀, hb₀⟩ : w' ∈ Set.range (leftGraph (X := X_K) ⟨a_K, ha_K⟩) := by rw [range_leftGraph_fiber]; exact hw'a
  obtain ⟨b, hbW⟩ := exists_section_of_nonempty_fiberBaseChange X hDense (𝟙 S) s₀ (leftGraph (X := X_K) ⟨a_K, ha_K⟩ ⁻¹ᵁ W) ⟨⟨b₀, by change leftGraph (X := X_K) ⟨a_K, ha_K⟩ b₀ ∈ W; rw [hb₀]; exact hw'W⟩⟩
  let b_K := pbSec X (s ≫ b.1) (by rw [Category.assoc, b.2, Category.comp_id]); have hb_K : b_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  have hcomp : b_K ≫ leftGraph (X := X_K) ⟨a_K, ha_K⟩ ≫ πXX = s ≫ bcPair a b := by
    apply pullback.hom_ext
    · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, pbπXX_fst, reassoc_of% (show leftGraph (X := X_K) ⟨a_K, ha_K⟩ ≫ prodFst X_K = X_K.hom ≫ a_K from pullback.lift_fst _ _ _), ← Category.assoc b_K, hb_K, Category.id_comp, pbSec_πX, Category.assoc s, show bcPair a b ≫ prodFst X = a.1 from pullback.lift_fst _ _ _]
    · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, pbπXX_snd, reassoc_of% (show leftGraph (X := X_K) ⟨a_K, ha_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _), pbSec_πX, Category.assoc s, show bcPair a b ≫ prodSnd X = b.1 from pullback.lift_snd _ _ _]
  refine ⟨(a, b), ?_⟩; change bcPair a b s₀ ∈ Ω
  have hs₀ : (s ≫ bcPair a b) default = bcPair a b s₀ := by dsimp only [s]; rw [Category.comp_id, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [← hs₀, ← hcomp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact hbW

/-! ### 3. Translation-based identity propagation -/

private lemma ext_on_snd_preimage [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} [UniversallyOpen Z.hom] [IsReduced (Z ⊗ T.gluedOver).left]
    (V : X.left.Opens) (hV : IsSDense X.hom V) {f g : Z ⊗ T.gluedOver ⟶ T.gluedOver}
    (h : Over.homMk (((snd Z X).left ⁻¹ᵁ V).ι ≫ (𝟙 Z ⊗ₘ T.chartι none).left) (by rw [Category.assoc, Over.w]; rfl) ≫ f =
        Over.homMk (U := Over.mk (((snd Z X).left ⁻¹ᵁ V).ι ≫ (Z ⊗ X).hom)) (((snd Z X).left ⁻¹ᵁ V).ι ≫ (𝟙 Z ⊗ₘ T.chartι none).left) (by rw [Category.assoc, Over.w]; rfl) ≫ g) : f = g := by
  let k : Z ⊗ X ⟶ Z ⊗ T.gluedOver := 𝟙 Z ⊗ₘ T.chartι none
  have : IsOpenImmersion k.left := by dsimp only [k]; rw [Over.tensorHom_left]; infer_instance
  have : UniversallyOpen (snd Z T.gluedOver).left := inferInstanceAs (UniversallyOpen (pullback.snd Z.hom T.gluedOver.hom))
  have : UniversallyOpen (snd Z X).left := inferInstanceAs (UniversallyOpen (pullback.snd Z.hom X.hom))
  have hk_range : k.left.opensRange = (snd Z T.gluedOver).left ⁻¹ᵁ (T.chartι none).left.opensRange := by
    ext p; change p ∈ Set.range (𝟙 Z ⊗ₘ T.chartι none).left ↔ _; rw [Over.tensorHom_left, Scheme.Pullback.range_map]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨_, rfl⟩, h⟩⟩
  have hk_dense : Dense k.left.opensRange.carrier := by rw [hk_range]; exact ((T.isSDense_chartι_opensRange hDense none).preimage_of_universallyOpen (Over.w (snd Z T.gluedOver))).dense
  let W : (Z ⊗ X).left.Opens := (snd Z X).left ⁻¹ᵁ V
  ext1; refine ext_of_dense_of_isSeparated (Z ⊗ T.gluedOver).hom (Over.w _) (Over.w _) (dense_image_of_openImmersion k.left hk_dense (hV.preimage_of_universallyOpen (Over.w (snd Z X))).dense) ?_
  rw [← cancel_epi (k.left.isoImage W).hom, Scheme.Hom.isoImage_hom_ι_assoc, Scheme.Hom.isoImage_hom_ι_assoc]
  simpa only [Over.comp_left, Over.homMk_left, Category.assoc] using congrArg Over.Hom.left h

lemma right_id_of_sec_mul_eq [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} [UniversallyOpen Z.hom] [IsReduced (Z ⊗ T.gluedOver).left]
    (a : OverSection X) (z : Z ⟶ T.gluedOver) (hz : T.gmul hDense (toUnit Z ≫ secHom a ≫ T.chartι none) z = toUnit Z ≫ secHom a ≫ T.chartι none) :
    T.gmul hDense (snd Z T.gluedOver) (fst Z T.gluedOver ≫ z) = snd Z T.gluedOver := by
  let G := T.gluedOver; let j := T.chartι none; let V := (L.rightTrans a).target; let W := (snd Z X).left ⁻¹ᵁ V
  refine T.ext_on_snd_preimage hDense V (L.rightTrans a).sDense_target ?_
  let W_over : Over S := Over.mk (W.ι ≫ (Z ⊗ X).hom); let ιW : W_over ⟶ Z ⊗ G := Over.homMk (W.ι ≫ (𝟙 Z ⊗ₘ j).left) (by rw [Category.assoc, Over.w]; rfl)
  change ιW ≫ T.gmul hDense (snd Z G) (fst Z G ≫ z) = ιW ≫ snd Z G
  let v_tgt := opensLift V (W.ι ≫ (snd Z X).left) (fun w ↦ show (W.ι ≫ (snd Z X).left) w ∈ V from w.2); let v_src := v_tgt ≫ (L.rightTrans a).iso.inv
  have hv_over : (v_src ≫ (L.rightTrans a).source.ι) ≫ X.hom = W_over.hom := by
    dsimp only [v_src, W_over]; rw [Category.assoc, Category.assoc, show (L.rightTrans a).iso.inv ≫ (L.rightTrans a).source.ι ≫ X.hom = (L.rightTrans a).target.ι ≫ X.hom from (L.rightTrans a).symm.over, opensLift_ι_assoc, Category.assoc, Over.w]; rfl
  let v_X : W_over ⟶ X := Over.homMk (v_src ≫ (L.rightTrans a).source.ι) hv_over
  obtain ⟨hr, hmul⟩ := L.rightTrans_eq_mul a; let m_va := v_src ≫ IsOpenImmersion.lift L.mulDom.ι ((L.rightTrans a).source.ι ≫ rightGraph a) hr
  have hm_va : m_va ≫ L.mulDom.ι = (lift v_X (toUnit W_over ≫ secHom a)).left := by
    dsimp only [m_va]; rw [Category.assoc, IsOpenImmersion.lift_fac]; apply pullback.hom_ext
    · rw [Category.assoc v_src, Category.assoc (L.rightTrans a).source.ι, show rightGraph a ≫ pullback.fst X.hom X.hom = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id, Over.lift_left, pullback.lift_fst]; rfl
    · rw [Category.assoc v_src, Category.assoc (L.rightTrans a).source.ι, show rightGraph a ≫ pullback.snd X.hom X.hom = X.hom ≫ a.1 from pullback.lift_snd _ _ _, ← Category.assoc (L.rightTrans a).source.ι, ← Category.assoc v_src, ← Category.assoc v_src ((L.rightTrans a).source.ι) X.hom, hv_over, Over.lift_left, pullback.lift_snd]; rfl
  have hfactor : ιW ≫ snd Z G = T.gmul hDense (v_X ≫ j) (toUnit W_over ≫ secHom a ≫ j) := by
    ext1; rw [Over.comp_left, ← Category.assoc (toUnit W_over), T.gmul_mulDom hDense v_X (toUnit W_over ≫ secHom a) m_va hm_va]
    rw [show ιW.left = W.ι ≫ (𝟙 Z ⊗ₘ j).left from rfl, Category.assoc, Over.snd_left, Over.tensorHom_left_snd]
    rw [show m_va ≫ L.mulHom ≫ j.left = v_src ≫ (L.rightTrans a).iso.hom ≫ V.ι ≫ j.left by dsimp only [m_va]; rw [Category.assoc, ← reassoc_of% hmul, Category.assoc]]
    dsimp only [v_src]; rw [Category.assoc, Iso.inv_hom_id_assoc, opensLift_ι_assoc]; rfl
  have hsec : toUnit W_over ≫ secHom a ≫ j = (ιW ≫ fst Z G) ≫ toUnit Z ≫ secHom a ≫ j := by simp only [← Category.assoc, comp_toUnit]
  rw [T.comp_gmul hDense, hfactor, T.gmul_assoc hDense, hsec, ← Category.assoc ιW, ← T.comp_gmul hDense, hz, ← hsec]

lemma left_id_of_sec_mul_eq [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} [UniversallyOpen Z.hom] [IsReduced (Z ⊗ T.gluedOver).left]
    (d : OverSection X) (z : Z ⟶ T.gluedOver) (hz : T.gmul hDense z (toUnit Z ≫ secHom d ≫ T.chartι none) = toUnit Z ≫ secHom d ≫ T.chartι none) :
    T.gmul hDense (fst Z T.gluedOver ≫ z) (snd Z T.gluedOver) = snd Z T.gluedOver := by
  let G := T.gluedOver; let j := T.chartι none; let V := (L.leftTrans d).target; let W := (snd Z X).left ⁻¹ᵁ V
  refine T.ext_on_snd_preimage hDense V (L.leftTrans d).sDense_target ?_
  let W_over : Over S := Over.mk (W.ι ≫ (Z ⊗ X).hom); let ιW : W_over ⟶ Z ⊗ G := Over.homMk (W.ι ≫ (𝟙 Z ⊗ₘ j).left) (by rw [Category.assoc, Over.w]; rfl)
  change ιW ≫ T.gmul hDense (fst Z G ≫ z) (snd Z G) = ιW ≫ snd Z G
  let v_tgt := opensLift V (W.ι ≫ (snd Z X).left) (fun w ↦ show (W.ι ≫ (snd Z X).left) w ∈ V from w.2); let v_src := v_tgt ≫ (L.leftTrans d).iso.inv
  have hv_over : (v_src ≫ (L.leftTrans d).source.ι) ≫ X.hom = W_over.hom := by
    dsimp only [v_src, W_over]; rw [Category.assoc, Category.assoc, show (L.leftTrans d).iso.inv ≫ (L.leftTrans d).source.ι ≫ X.hom = (L.leftTrans d).target.ι ≫ X.hom from (L.leftTrans d).symm.over, opensLift_ι_assoc, Category.assoc, Over.w]; rfl
  let v_X : W_over ⟶ X := Over.homMk (v_src ≫ (L.leftTrans d).source.ι) hv_over
  obtain ⟨hr, hmul⟩ := L.leftTrans_eq_mul d; let m_dv := v_src ≫ IsOpenImmersion.lift L.mulDom.ι ((L.leftTrans d).source.ι ≫ leftGraph d) hr
  have hm_dv : m_dv ≫ L.mulDom.ι = (lift (toUnit W_over ≫ secHom d) v_X).left := by
    dsimp only [m_dv]; rw [Category.assoc, IsOpenImmersion.lift_fac]; apply pullback.hom_ext
    · rw [Category.assoc v_src, Category.assoc (L.leftTrans d).source.ι, show leftGraph d ≫ pullback.fst X.hom X.hom = X.hom ≫ d.1 from pullback.lift_fst _ _ _, ← Category.assoc (L.leftTrans d).source.ι, ← Category.assoc v_src, ← Category.assoc v_src ((L.leftTrans d).source.ι) X.hom, hv_over, Over.lift_left, pullback.lift_fst]; rfl
    · rw [Category.assoc v_src, Category.assoc (L.leftTrans d).source.ι, show leftGraph d ≫ pullback.snd X.hom X.hom = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id, Over.lift_left, pullback.lift_snd]; rfl
  have hfactor : ιW ≫ snd Z G = T.gmul hDense (toUnit W_over ≫ secHom d ≫ j) (v_X ≫ j) := by
    ext1; rw [Over.comp_left, ← Category.assoc (toUnit W_over), T.gmul_mulDom hDense (toUnit W_over ≫ secHom d) v_X m_dv hm_dv]
    rw [show ιW.left = W.ι ≫ (𝟙 Z ⊗ₘ j).left from rfl, Category.assoc, Over.snd_left, Over.tensorHom_left_snd]
    rw [show m_dv ≫ L.mulHom ≫ j.left = v_src ≫ (L.leftTrans d).iso.hom ≫ V.ι ≫ j.left by dsimp only [m_dv]; rw [Category.assoc, ← reassoc_of% hmul, Category.assoc]]
    dsimp only [v_src]; rw [Category.assoc, Iso.inv_hom_id_assoc, opensLift_ι_assoc]; rfl
  have hsec : toUnit W_over ≫ secHom d ≫ j = (ιW ≫ fst Z G) ≫ toUnit Z ≫ secHom d ≫ j := by simp only [← Category.assoc, comp_toUnit]
  rw [T.comp_gmul hDense, hfactor, ← T.gmul_assoc hDense, hsec, ← Category.assoc ιW, ← T.comp_gmul hDense, hz, ← hsec]

/-! ### 4. Local right/left identities and glued global identity `gluedOne` -/

def localRightId [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (a b : OverSection X) :
    { e : Over.mk (bcPair a b ⁻¹ᵁ invPairDomR L).ι ⟶ T.gluedOver //
      ∀ {W : Over S} (hW : W ⟶ Over.mk (bcPair a b ⁻¹ᵁ invPairDomR L).ι) (g : W ⟶ T.gluedOver), T.gmul hDense g (hW ≫ e) = g } := by
  let U := bcPair a b ⁻¹ᵁ invPairDomR L; let Z := Over.mk U.ι; let j := T.chartι none; let ab := U.ι ≫ bcPair a b
  let ab_src := opensLift L.leftShear.source ab (fun u ↦ let ⟨v, _, hv⟩ := u.2; hv ▸ v.2)
  let ab_sh := ab_src ≫ L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ (β_ X X).hom.left
  have hab_sh : ∀ u : U.toScheme, ab_sh u ∈ L.leftShear.target := fun u ↦ by
    obtain ⟨v, hv, hvu⟩ := u.2; have hEq : ab_src u = v := L.leftShear.source.ι.isOpenEmbedding.injective (by change (ab_src ≫ L.leftShear.source.ι) u = _; rw [opensLift_ι]; exact hvu.symm)
    change (L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ (β_ X X).hom.left) (ab_src u) ∈ _; rw [hEq]; exact hv
  let ab_tgt := opensLift L.leftShear.target ab_sh hab_sh; let w_ls := ab_tgt ≫ L.leftShear.iso.inv
  have hw_over : (w_ls ≫ L.leftShear.source.ι ≫ prodSnd X) ≫ X.hom = Z.hom := by
    have hab_over : ab ≫ (X ⊗ X).hom = U.ι := by dsimp only [ab]; rw [Category.assoc, ← Over.w (fst X X), Over.fst_left, reassoc_of% (show bcPair a b ≫ pullback.fst X.hom X.hom = a.1 from pullback.lift_fst _ _ _), a.2, Category.comp_id]
    dsimp only [w_ls, Z]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (snd X X), show L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ (X ⊗ X).hom = L.leftShear.target.ι ≫ (X ⊗ X).hom from L.leftShear.symm.over, opensLift_ι_assoc]
    dsimp only [ab_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (β_ X X).hom, L.leftShear.over, opensLift_ι_assoc, hab_over]; rfl
  let w_X : Z ⟶ X := Over.homMk (w_ls ≫ L.leftShear.source.ι ≫ prodSnd X) hw_over; let m_ab := ab_src ≫ (X ⊗ X).left.homOfLE L.leftShear_le
  have hm_ab : m_ab ≫ L.mulDom.ι = (lift (toUnit Z ≫ secHom a) (toUnit Z ≫ secHom b)).left := by
    dsimp only [m_ab]; rw [Category.assoc, Scheme.homOfLE_ι, opensLift_ι]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst, Category.assoc, show bcPair a b ≫ pullback.fst X.hom X.hom = a.1 from pullback.lift_fst _ _ _]; rfl
    · rw [Over.lift_left, pullback.lift_snd, Category.assoc, show bcPair a b ≫ pullback.snd X.hom X.hom = b.1 from pullback.lift_snd _ _ _]; rfl
  let ab_X : Z ⟶ X := Over.homMk (m_ab ≫ L.mulHom) (by rw [Category.assoc, L.mulOver, reassoc_of% hm_ab, ← Over.w (fst X X), Over.fst_left, Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.toUnit_left, Category.assoc]; simp [secHom, a.2])
  let m_abw := w_ls ≫ (X ⊗ X).left.homOfLE L.leftShear_le
  have hinv_fst : L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ prodFst X = L.leftShear.target.ι ≫ prodFst X := by rw [← L.leftShear_fst, Iso.inv_hom_id_assoc]
  have hm_abw : m_abw ≫ L.mulDom.ι = (lift ab_X w_X).left := by
    dsimp only [m_abw]; rw [Category.assoc, Scheme.homOfLE_ι]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst, Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl,
        show w_ls ≫ L.leftShear.source.ι ≫ prodFst X = ab_tgt ≫ L.leftShear.target.ι ≫ prodFst X by dsimp only [w_ls]; rw [Category.assoc, hinv_fst], opensLift_ι_assoc]
      dsimp only [ab_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.braiding_hom_left, show (pullbackSymmetry X.hom X.hom).hom ≫ prodFst X = prodSnd X from pullbackSymmetry_hom_comp_fst _ _, L.leftShear_snd]; rfl
    · rw [Over.lift_left, pullback.lift_snd]; rfl
  have hm_abw_mul : m_abw ≫ L.mulHom = (toUnit Z ≫ secHom a).left := by
    dsimp only [m_abw, w_ls]; rw [Category.assoc, Category.assoc, L.leftShear_inv_mul, opensLift_ι_assoc]
    dsimp only [ab_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.braiding_hom_left, show (pullbackSymmetry X.hom X.hom).hom ≫ prodSnd X = prodFst X from pullbackSymmetry_hom_comp_snd _ _, L.leftShear_fst, opensLift_ι_assoc]
    dsimp only [ab]; rw [Category.assoc, show bcPair a b ≫ prodFst X = a.1 from pullback.lift_fst _ _ _]; rfl
  let e : Z ⟶ T.gluedOver := T.gmul hDense (toUnit Z ≫ secHom b ≫ j) (w_X ≫ j)
  have ha_e : T.gmul hDense (toUnit Z ≫ secHom a ≫ j) e = toUnit Z ≫ secHom a ≫ j := by
    dsimp only [e]; rw [← T.gmul_assoc hDense]
    have h1 : T.gmul hDense (toUnit Z ≫ secHom a ≫ j) (toUnit Z ≫ secHom b ≫ j) = ab_X ≫ j := by ext1; rw [← Category.assoc (toUnit Z), ← Category.assoc (toUnit Z), T.gmul_mulDom hDense _ _ m_ab hm_ab]; rfl
    rw [h1]; ext1; rw [T.gmul_mulDom hDense ab_X w_X m_abw hm_abw, ← Category.assoc, hm_abw_mul]; rfl
  have : IsOpenImmersion Z.hom := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsReduced (Z ⊗ T.gluedOver).left := isReduced_of_isOpenImmersion (pullback.snd Z.hom T.gluedOver.hom)
  have hrid := T.right_id_of_sec_mul_eq hDense a e ha_e
  refine ⟨e, fun {W} hW g ↦ ?_⟩; let hW' : W ⟶ Z := hW
  have hcomp := congrArg (lift hW' g ≫ ·) hrid
  simpa only [T.comp_gmul hDense, ← Category.assoc (lift hW' g), lift_fst, lift_snd] using hcomp

def localLeftId [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (c d : OverSection X) :
    { e : Over.mk (bcPair c d ⁻¹ᵁ invPairDomL L).ι ⟶ T.gluedOver //
      ∀ {W : Over S} (hW : W ⟶ Over.mk (bcPair c d ⁻¹ᵁ invPairDomL L).ι) (g : W ⟶ T.gluedOver), T.gmul hDense (hW ≫ e) g = g } := by
  let U := bcPair c d ⁻¹ᵁ invPairDomL L; let Z := Over.mk U.ι; let j := T.chartι none; let cd := U.ι ≫ bcPair c d
  let cd_src := opensLift L.rightShear.source cd (fun u ↦ let ⟨v, _, hv⟩ := u.2; hv ▸ v.2)
  let cd_sh := cd_src ≫ L.rightShear.iso.hom ≫ L.rightShear.target.ι ≫ (β_ X X).hom.left
  have hcd_sh : ∀ u : U.toScheme, cd_sh u ∈ L.rightShear.target := fun u ↦ by
    obtain ⟨v, hv, hvu⟩ := u.2; have hEq : cd_src u = v := L.rightShear.source.ι.isOpenEmbedding.injective (by change (cd_src ≫ L.rightShear.source.ι) u = _; rw [opensLift_ι]; exact hvu.symm)
    change (L.rightShear.iso.hom ≫ L.rightShear.target.ι ≫ (β_ X X).hom.left) (cd_src u) ∈ _; rw [hEq]; exact hv
  let cd_tgt := opensLift L.rightShear.target cd_sh hcd_sh; let v_rs := cd_tgt ≫ L.rightShear.iso.inv
  have hv_over : (v_rs ≫ L.rightShear.source.ι ≫ prodFst X) ≫ X.hom = Z.hom := by
    have hcd_over : cd ≫ (X ⊗ X).hom = U.ι := by dsimp only [cd]; rw [Category.assoc, ← Over.w (fst X X), Over.fst_left, reassoc_of% (show bcPair c d ≫ pullback.fst X.hom X.hom = c.1 from pullback.lift_fst _ _ _), c.2, Category.comp_id]
    dsimp only [v_rs, Z]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (fst X X), show L.rightShear.iso.inv ≫ L.rightShear.source.ι ≫ (X ⊗ X).hom = L.rightShear.target.ι ≫ (X ⊗ X).hom from L.rightShear.symm.over, opensLift_ι_assoc]
    dsimp only [cd_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (β_ X X).hom, L.rightShear.over, opensLift_ι_assoc, hcd_over]; rfl
  let v_X : Z ⟶ X := Over.homMk (v_rs ≫ L.rightShear.source.ι ≫ prodFst X) hv_over; let m_cd := cd_src ≫ (X ⊗ X).left.homOfLE L.rightShear_le
  have hm_cd : m_cd ≫ L.mulDom.ι = (lift (toUnit Z ≫ secHom c) (toUnit Z ≫ secHom d)).left := by
    dsimp only [m_cd]; rw [Category.assoc, Scheme.homOfLE_ι, opensLift_ι]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst, Category.assoc, show bcPair c d ≫ pullback.fst X.hom X.hom = c.1 from pullback.lift_fst _ _ _]; rfl
    · rw [Over.lift_left, pullback.lift_snd, Category.assoc, show bcPair c d ≫ pullback.snd X.hom X.hom = d.1 from pullback.lift_snd _ _ _]; rfl
  let cd_X : Z ⟶ X := Over.homMk (m_cd ≫ L.mulHom) (by rw [Category.assoc, L.mulOver, reassoc_of% hm_cd, ← Over.w (fst X X), Over.fst_left, Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.toUnit_left, Category.assoc]; simp [secHom, c.2])
  let m_vcd := v_rs ≫ (X ⊗ X).left.homOfLE L.rightShear_le
  have hinv_snd : L.rightShear.iso.inv ≫ L.rightShear.source.ι ≫ prodSnd X = L.rightShear.target.ι ≫ prodSnd X := by rw [← L.rightShear_snd, Iso.inv_hom_id_assoc]
  have hm_vcd : m_vcd ≫ L.mulDom.ι = (lift v_X cd_X).left := by
    dsimp only [m_vcd]; rw [Category.assoc, Scheme.homOfLE_ι]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst]; rfl
    · rw [Over.lift_left, pullback.lift_snd, Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl,
        show v_rs ≫ L.rightShear.source.ι ≫ prodSnd X = cd_tgt ≫ L.rightShear.target.ι ≫ prodSnd X by dsimp only [v_rs]; rw [Category.assoc, hinv_snd], opensLift_ι_assoc]
      dsimp only [cd_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.braiding_hom_left, show (pullbackSymmetry X.hom X.hom).hom ≫ prodSnd X = prodFst X from pullbackSymmetry_hom_comp_snd _ _, L.rightShear_fst]; rfl
  have hm_vcd_mul : m_vcd ≫ L.mulHom = (toUnit Z ≫ secHom d).left := by
    dsimp only [m_vcd, v_rs]; rw [Category.assoc, Category.assoc, L.rightShear_inv_mul, opensLift_ι_assoc]
    dsimp only [cd_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.braiding_hom_left, show (pullbackSymmetry X.hom X.hom).hom ≫ prodFst X = prodSnd X from pullbackSymmetry_hom_comp_fst _ _, L.rightShear_snd, opensLift_ι_assoc]
    dsimp only [cd]; rw [Category.assoc, show bcPair c d ≫ prodSnd X = d.1 from pullback.lift_snd _ _ _]; rfl
  let e : Z ⟶ T.gluedOver := T.gmul hDense (v_X ≫ j) (toUnit Z ≫ secHom c ≫ j)
  have he_d : T.gmul hDense e (toUnit Z ≫ secHom d ≫ j) = toUnit Z ≫ secHom d ≫ j := by
    dsimp only [e]; rw [T.gmul_assoc hDense]
    have h1 : T.gmul hDense (toUnit Z ≫ secHom c ≫ j) (toUnit Z ≫ secHom d ≫ j) = cd_X ≫ j := by ext1; rw [← Category.assoc (toUnit Z), ← Category.assoc (toUnit Z), T.gmul_mulDom hDense _ _ m_cd hm_cd]; rfl
    rw [h1]; ext1; rw [T.gmul_mulDom hDense v_X cd_X m_vcd hm_vcd, ← Category.assoc, hm_vcd_mul]; rfl
  have : IsOpenImmersion Z.hom := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsReduced (Z ⊗ T.gluedOver).left := isReduced_of_isOpenImmersion (pullback.snd Z.hom T.gluedOver.hom)
  have hlid := T.left_id_of_sec_mul_eq hDense d e he_d
  refine ⟨e, fun {W} hW g ↦ ?_⟩; let hW' : W ⟶ Z := hW
  have hcomp := congrArg (lift hW' g ≫ ·) hlid
  simpa only [T.comp_gmul hDense, ← Category.assoc (lift hW' g), lift_fst, lift_snd] using hcomp

def gluedOneData [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    { e : 𝟙_ (Over S) ⟶ T.gluedOver //
      (∀ (Z : Over S) (f : Z ⟶ T.gluedOver), T.gmul hDense f (toUnit Z ≫ e) = f) ∧
      (∀ (Z : Over S) (f : Z ⟶ T.gluedOver), T.gmul hDense (toUnit Z ≫ e) f = f) } := by
  let UR (p : OverSection X × OverSection X) : S.Opens := bcPair p.1 p.2 ⁻¹ᵁ invPairDomR L
  let UL (q : OverSection X × OverSection X) : S.Opens := bcPair q.1 q.2 ⁻¹ᵁ invPairDomL L
  have hUR_top : iSup UR = ⊤ := iSup_bcPair_preimage_eq_top hDense (isSDense_invPairDomR L)
  have hUL_top : iSup UL = ⊤ := iSup_bcPair_preimage_eq_top hDense (isSDense_invPairDomL L)
  let 𝒰R := openCoverOfISup UR hUR_top
  let eR (p : OverSection X × OverSection X) := localRightId T hDense p.1 p.2
  let eL (q : OverSection X × OverSection X) := localLeftId T hDense q.1 q.2
  have hglue_compat (p₁ p₂ : OverSection X × OverSection X) :
      pullback.fst (UR p₁).ι (UR p₂).ι ≫ (eR p₁).1.left = pullback.snd (UR p₁).ι (UR p₂).ι ≫ (eR p₂).1.left := by
    have hpb := isPullback_opens_inf (UR p₁) (UR p₂); rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc, hpb.isoPullback_hom_snd_assoc]
    let U₁₂ := UR p₁ ⊓ UR p₂; refine (openCoverOfISup (fun q ↦ U₁₂.ι ⁻¹ᵁ UL q) (iSup_preimage_eq_top U₁₂.ι UL hUL_top)).hom_ext _ _ fun q ↦ ?_
    let W := Over.mk ((U₁₂.ι ⁻¹ᵁ UL q).ι ≫ U₁₂.ι)
    let h₁ : W ⟶ Over.mk (UR p₁).ι := Over.homMk ((U₁₂.ι ⁻¹ᵁ UL q).ι ≫ S.homOfLE inf_le_left) (by dsimp only [W]; rw [Category.assoc, show S.homOfLE inf_le_left ≫ (Over.mk (UR p₁).ι).hom = U₁₂.ι from Scheme.homOfLE_ι _ _]; rfl)
    let h₂ : W ⟶ Over.mk (UR p₂).ι := Over.homMk ((U₁₂.ι ⁻¹ᵁ UL q).ι ≫ S.homOfLE inf_le_right) (by dsimp only [W]; rw [Category.assoc, show S.homOfLE inf_le_right ≫ (Over.mk (UR p₂).ι).hom = U₁₂.ι from Scheme.homOfLE_ι _ _]; rfl)
    let hL : W ⟶ Over.mk (UL q).ι := Over.homMk (opensLift (UL q) W.hom (fun w ↦ w.2)) (opensLift_ι _ _ _)
    have hEq : h₁ ≫ (eR p₁).1 = h₂ ≫ (eR p₂).1 := ((eL q).2 hL _).symm.trans (((eR p₁).2 h₁ _).trans (((eR p₂).2 h₂ _).symm.trans ((eL q).2 hL _)))
    simpa only [Over.comp_left, h₁, h₂, Over.homMk_left, Category.assoc] using congrArg Over.Hom.left hEq
  let e_hom : S ⟶ T.gluedOver.left := 𝒰R.glueMorphisms (fun p ↦ (eR p).1.left) hglue_compat
  have he_over : e_hom ≫ T.gluedOver.hom = 𝟙 S := 𝒰R.hom_ext _ _ fun p ↦ by dsimp only [e_hom]; rw [𝒰R.ι_glueMorphisms_assoc, Over.w, Category.comp_id]; rfl
  let e : 𝟙_ (Over S) ⟶ T.gluedOver := Over.homMk e_hom he_over
  have heR_eq (p : OverSection X × OverSection X) : toUnit (Over.mk (UR p).ι) ≫ e = (eR p).1 := by
    ext1; change (UR p).ι ≫ e_hom = (eR p).1.left; exact 𝒰R.ι_glueMorphisms (fun p ↦ (eR p).1.left) hglue_compat p
  have heL_eq (q : OverSection X × OverSection X) : toUnit (Over.mk (UL q).ι) ≫ e = (eL q).1 := by
    ext1; refine (openCoverOfISup (fun p ↦ (UL q).ι ⁻¹ᵁ UR p) (iSup_preimage_eq_top (UL q).ι UR hUR_top)).hom_ext _ _ fun p ↦ ?_
    let W := Over.mk (((UL q).ι ⁻¹ᵁ UR p).ι ≫ (UL q).ι); let hL : W ⟶ Over.mk (UL q).ι := Over.homMk ((UL q).ι ⁻¹ᵁ UR p).ι rfl
    let hR : W ⟶ Over.mk (UR p).ι := Over.homMk (opensLift (UR p) W.hom (fun w ↦ w.2)) (opensLift_ι _ _ _)
    have hEq : hL ≫ toUnit (Over.mk (UL q).ι) ≫ e = hL ≫ (eL q).1 := by
      rw [show hL ≫ toUnit (Over.mk (UL q).ι) ≫ e = hR ≫ (eR p).1 by rw [← heR_eq p, ← Category.assoc, ← Category.assoc, comp_toUnit, comp_toUnit]]
      exact ((eL q).2 hL _).symm.trans ((eR p).2 hR _)
    simpa only [Over.comp_left, hL, Over.homMk_left, Category.assoc] using congrArg Over.Hom.left hEq
  refine ⟨e, fun Z f ↦ ?_, fun Z f ↦ ?_⟩
  · ext1; refine (openCoverOfISup (fun p ↦ Z.hom ⁻¹ᵁ UR p) (iSup_preimage_eq_top Z.hom UR hUR_top)).hom_ext _ _ fun p ↦ ?_
    let W := Over.mk ((Z.hom ⁻¹ᵁ UR p).ι ≫ Z.hom); let ιW : W ⟶ Z := Over.homMk (Z.hom ⁻¹ᵁ UR p).ι rfl
    let hR : W ⟶ Over.mk (UR p).ι := Over.homMk (opensLift (UR p) W.hom (fun w ↦ w.2)) (opensLift_ι _ _ _)
    have hEq : ιW ≫ T.gmul hDense f (toUnit Z ≫ e) = ιW ≫ f := by
      rw [T.comp_gmul hDense, ← Category.assoc ιW, comp_toUnit, show toUnit W ≫ e = hR ≫ (eR p).1 by rw [← heR_eq p, ← Category.assoc, comp_toUnit]]; exact (eR p).2 hR _
    simpa only [Over.comp_left, ιW, Over.homMk_left] using congrArg Over.Hom.left hEq
  · ext1; refine (openCoverOfISup (fun q ↦ Z.hom ⁻¹ᵁ UL q) (iSup_preimage_eq_top Z.hom UL hUL_top)).hom_ext _ _ fun q ↦ ?_
    let W := Over.mk ((Z.hom ⁻¹ᵁ UL q).ι ≫ Z.hom); let ιW : W ⟶ Z := Over.homMk (Z.hom ⁻¹ᵁ UL q).ι rfl
    let hL : W ⟶ Over.mk (UL q).ι := Over.homMk (opensLift (UL q) W.hom (fun w ↦ w.2)) (opensLift_ι _ _ _)
    have hEq : ιW ≫ T.gmul hDense (toUnit Z ≫ e) f = ιW ≫ f := by
      rw [T.comp_gmul hDense, ← Category.assoc ιW, comp_toUnit, show toUnit W ≫ e = hL ≫ (eL q).1 by rw [← heL_eq q, ← Category.assoc, comp_toUnit]]; exact (eL q).2 hL _
    simpa only [Over.comp_left, ιW, Over.homMk_left] using congrArg Over.Hom.left hEq

/-- Global identity section `𝟙_ (Over S) ⟶ T.gluedOver`. -/
def gluedOne [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : 𝟙_ (Over S) ⟶ T.gluedOver := (T.gluedOneData hDense).1

lemma gmul_one [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} (f : Z ⟶ T.gluedOver) :
    T.gmul hDense f (toUnit Z ≫ T.gluedOne hDense) = f := (T.gluedOneData hDense).2.1 Z f

lemma one_gmul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} (f : Z ⟶ T.gluedOver) :
    T.gmul hDense (toUnit Z ≫ T.gluedOne hDense) f = f := (T.gluedOneData hDense).2.2 Z f

theorem one_gluedMul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    (T.gluedOne hDense ▷ T.gluedOver) ≫ T.gluedMul hDense = (λ_ T.gluedOver).hom := by
  have hl : T.gluedOne hDense ▷ T.gluedOver = lift (toUnit (𝟙_ (Over S) ⊗ T.gluedOver) ≫ T.gluedOne hDense) (snd (𝟙_ (Over S)) T.gluedOver) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [toUnit_unique (fst _ _) (toUnit _)]
  rw [hl]; exact (T.one_gmul hDense (snd _ _)).trans (by ext1; simp)

theorem gluedMul_one [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    (T.gluedOver ◁ T.gluedOne hDense) ≫ T.gluedMul hDense = (ρ_ T.gluedOver).hom := by
  have hr : T.gluedOver ◁ T.gluedOne hDense = lift (fst T.gluedOver (𝟙_ (Over S))) (toUnit (T.gluedOver ⊗ 𝟙_ (Over S)) ≫ T.gluedOne hDense) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [toUnit_unique (snd _ _) (toUnit _)]
  rw [hr]; exact (T.gmul_one hDense (fst _ _)).trans (by ext1; simp)

/-- Cancellation corollary: if `a · z = a` for a section `a`, then `z = gluedOne`. -/
lemma eq_gluedOne_of_sec_mul_eq [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X)
    {Z : Over S} [UniversallyOpen Z.hom] [IsReduced (Z ⊗ T.gluedOver).left] (a : OverSection X) (z : Z ⟶ T.gluedOver)
    (hz : T.gmul hDense (toUnit Z ≫ secHom a ≫ T.chartι none) z = toUnit Z ≫ secHom a ≫ T.chartι none) :
    z = toUnit Z ≫ T.gluedOne hDense := by
  have hrid := T.right_id_of_sec_mul_eq hDense a z hz
  have hcomp := congrArg (lift (𝟙 Z) (toUnit Z ≫ T.gluedOne hDense) ≫ ·) hrid
  simpa only [T.comp_gmul hDense, lift_snd, ← Category.assoc (lift _ _), lift_fst, Category.id_comp, T.one_gmul hDense] using hcomp

end TransGlueSystem
end Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw
