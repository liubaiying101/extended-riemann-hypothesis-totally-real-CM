module

public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
public import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.Shimura.Deformation.TangentBound
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma carayol_drinfeld_lift_agree {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {k : Type} [Field k]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))}
    {x x' : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
    (hq : New.Variety.sqZeroReduction k k ≫ x = x₀)
    (hq' : New.Variety.sqZeroReduction k k ≫ x' = x₀)
    (c : 𝓞 (cmCompositum F d))
    (hc : ∀ (T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))) (y' : T ⟶ x'.groupScheme),
      (∀ (B : CommRingCat) (b : Spec B ⟶ Spec (CommRingCat.of k))
        (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
        t ≫ y' = 0) →
      c • y' = 0) :
    ∃ G : x.groupScheme ⟶ x'.groupScheme,
      New.IsAdditive G ∧
      x.pullbackMap hq ≫ G =
        c • x'.pullbackMap hq' ∧
      ∀ (T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k))))
        (y' : T ⟶ x'.groupScheme) (y : T ⟶ x.groupScheme),
        (∀ (B : CommRingCat) (b : Spec B ⟶ Spec (CommRingCat.of k))
          (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
          (carayol_isGroupBaseChange_pullbackMap hq').pointEquiv.symm (t ≫ y') =
            (carayol_isGroupBaseChange_pullbackMap hq).pointEquiv.symm (t ≫ y)) →
        y ≫ G = c • y' := by
  let _ := ‹NumberField.IsTotallyReal F›
  let A₀ := x₀.groupScheme
  let A := x.groupScheme
  let A' := x'.groupScheme
  let q : (Over.map (New.Variety.sqZeroReduction k k)).obj A₀ ⟶ A :=
    x.pullbackMap hq
  let q' : (Over.map (New.Variety.sqZeroReduction k k)).obj A₀ ⟶ A' :=
    x'.pullbackMap hq'
  have hq_gbc : New.IsGroupBaseChange (New.Variety.sqZeroReduction k k) q :=
    carayol_isGroupBaseChange_pullbackMap hq
  have hq'_gbc : New.IsGroupBaseChange (New.Variety.sqZeroReduction k k) q' :=
    carayol_isGroupBaseChange_pullbackMap hq'
  let AgreeModEps {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
      (y' : T ⟶ A') (y : T ⟶ A) : Prop :=
    ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (CommRingCat.of k))
        (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
      hq'_gbc.pointEquiv.symm (t ≫ y') = hq_gbc.pointEquiv.symm (t ≫ y)
  have hred_closed : IsClosedImmersion (New.Variety.sqZeroReduction k k) := by
    let I := RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom
    let e := RingHom.quotientKerEquivOfSurjective
      (show Function.Surjective (TrivSqZeroExt.fstHom k k k).toRingHom from
        TrivSqZeroExt.fst_surjective)
    have h_fac : New.Variety.sqZeroReduction k k =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    rw [h_fac]
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
      (IsClosedImmersion.Spec_iff).mpr ⟨I, Iso.refl _, rfl⟩
    have : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
      rw [show CommRingCat.ofHom e.toRingHom = e.toCommRingCatIso.hom from rfl]
      infer_instance
    exact IsClosedImmersion.comp _ _
  have hq_closed : IsClosedImmersion q.left :=
    MorphismProperty.of_isPullback hq_gbc.isPullback.flip hred_closed
  have hq_surj : Surjective q.left :=
    MorphismProperty.of_isPullback hq_gbc.isPullback.flip New.isSqZeroExt_fstHom.surjective_specMap
  have hq_bij : Function.Bijective q.left :=
    ⟨hq_closed.isClosedEmbedding.injective, hq_surj.surj⟩
  have hq_open_img : ∀ W : A₀.left.Opens, IsOpen (q.left '' (W : Set A₀.left)) := fun W ↦ by
    rw [← isClosed_compl_iff, ← Set.image_compl_eq hq_bij]
    exact hq_closed.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl
  have hsmooth' : SmoothOfRelativeDimension (carayolAbelianDim F) A'.hom :=
    MorphismProperty.of_isPullback x'.isGroupBaseChange.isPullback X.relative_dim
  have h_cover_piece : ∀ a : A.left, ∃ (C : CommRingCat) (j : Spec C ⟶ A.left)
      (V : A'.left.Opens) (z : Fin (carayolAbelianDim F) → Γ(A'.left, V)),
      IsOpenImmersion j ∧ a ∈ Set.range j ∧ New.IsEtaleChart A'.hom V z ∧
        Set.range j ⊆ q.left '' (q'.left ⁻¹' (V : Set A'.left)) := by
    intro a
    obtain ⟨a₀, rfl⟩ := hq_bij.surjective a
    obtain ⟨V, z, ha₀, hV⟩ := New.exists_isEtaleChart (q'.left a₀) hsmooth'
    let U : A.left.Opens := ⟨q.left '' (q'.left ⁻¹' (V : Set A'.left)),
      hq_open_img (q'.left ⁻¹ᵁ V)⟩
    obtain ⟨C, j, hj_open, hj_mem, hj_sub⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (x := q.left a₀) (U := U) ⟨a₀, ha₀, rfl⟩
    exact ⟨C, j, V, z, hj_open, hj_mem, hV, hj_sub⟩
  choose C j V z hj_open hj_mem hV hj_sub using h_cover_piece
  have h_total : ∀ a : A.left, ∃ y' : Over.mk (j a ≫ A.hom) ⟶ A',
      AgreeModEps y' ((Over.mk (j a ≫ A.hom)).homMk (j a)) := by
    intro a
    obtain ⟨B, ψ, b, h_sq, hψ, -, h_fac⟩ := New.Variety.exists_isReductionModEps (j a ≫ A.hom)
    let j_red : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ A :=
      Over.homMk (Spec.map ψ ≫ j a) (by rw [Category.assoc, h_sq]; rfl)
    let j₀ : Over.mk b ⟶ A₀ := hq_gbc.pointEquiv.symm j_red
    have hj₀_q : j₀.left ≫ q.left = Spec.map ψ ≫ j a := by
      have h := congrArg CommaMorphism.left (hq_gbc.pointEquiv.apply_symm_apply j_red)
      rw [New.IsGroupBaseChange.pointEquiv_apply] at h
      exact h
    have hj₀_lands : New.LandsIn (j₀.left ≫ q'.left) (V a) := fun w _ ↦ by
      have hx : q.left (j₀.left w) ∈ Set.range (j a) := by
        have := congrArg (fun f : Spec B ⟶ A.left ↦ f w) hj₀_q
        exact ⟨Spec.map ψ w, this.symm⟩
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := hj_sub a hx
      change q'.left (j₀.left w) ∈ (V a : Set A'.left)
      rw [hq_bij.injective hy₀_eq.symm]
      exact hy₀
    have hj₀_base : (j₀.left ≫ q'.left) ≫ A'.hom = Spec.map ψ ≫ (j a ≫ A.hom) := by
      rw [Category.assoc, q'.w]
      dsimp only [Over.map_obj_hom]
      rw [← Category.assoc, j₀.w]
      change b ≫ New.Variety.sqZeroReduction k k = Spec.map ψ ≫ j a ≫ A.hom
      rw [← h_sq]
    obtain ⟨l, hl⟩ := hψ.coe_surjective.comp_left
      ((fun s ↦ New.PointFn.ofSection s B (j₀.left ≫ q'.left)) ∘ z a)
    obtain ⟨y, ⟨hy_red, -⟩, -⟩ := hV a (j₀.left ≫ q'.left) l hj₀_lands hj₀_base hl
    let y' : Over.mk (j a ≫ A.hom) ⟶ A' := Over.homMk y.left y.w
    refine ⟨y', fun B' b' t ↦ ?_⟩
    obtain ⟨k', hk'⟩ := h_fac t.w
    have hk'_b : k' ≫ b = b' := (cancel_mono (New.Variety.sqZeroReduction k k)).mp <| by
      rw [Category.assoc, ← h_sq, ← Category.assoc, hk']
      exact t.w
    let t₀ : Over.mk b' ⟶ A₀ := Over.homMk (k' ≫ j₀.left) (by
      rw [Category.assoc, j₀.w]
      exact hk'_b)
    have ht₀_y' : hq'_gbc.pointEquiv t₀ = t ≫ y' := Over.OverMorphism.ext <| by
      change (k' ≫ j₀.left) ≫ q'.left = t.left ≫ y'.left
      rw [Category.assoc, ← hy_red, ← Category.assoc, hk']
      rfl
    have ht₀_j : hq_gbc.pointEquiv t₀ = t ≫ (Over.mk (j a ≫ A.hom)).homMk (j a) :=
      Over.OverMorphism.ext <| by
        change (k' ≫ j₀.left) ≫ q.left = t.left ≫ j a
        rw [Category.assoc, hj₀_q, ← Category.assoc, hk']
    rw [← ht₀_y', ← ht₀_j, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have h_nat : ∀ {T' T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
      {y' : T ⟶ A'} {y : T ⟶ A} (g : T' ⟶ T),
      AgreeModEps y' y → AgreeModEps (g ≫ y') (g ≫ y) :=
    fun g h_agree B b t ↦ by simpa only [Category.assoc] using h_agree B b (t ≫ g)
  have h_sub : ∀ {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
      {y₁' y₂' : T ⟶ A'} {y₁ y₂ : T ⟶ A},
      AgreeModEps y₁' y₁ → AgreeModEps y₂' y₂ → AgreeModEps (y₁' - y₂') (y₁ - y₂) := by
    intro T y₁' y₂' y₁ y₂ h₁ h₂ B b t
    simp only [AddGrpObj.comp_sub, map_sub, h₁ B b t, h₂ B b t]
  have h_ker : ∀ {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y' : T ⟶ A'),
      AgreeModEps y' 0 → y' ≫ (c • 𝟙 A') = 0 := by
    intro T y' h_agree
    have hc_y' : c • y' = 0 := hc T y' fun B b t ↦ by
      have h0 := h_agree B b t
      rw [AddMonObj.comp_zero, map_zero, LinearEquiv.symm_apply_eq, map_zero] at h0
      exact h0
    simpa [New.ModuleObj.comp_smul] using hc_y'
  have h_cover : Presieve.ofArrows (fun a ↦ Spec (C a)) j ∈
      Scheme.fpqcPrecoverage A.left :=
    Scheme.zariskiPrecoverage_le_fpqcPrecoverage _
      ((Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun a ↦ ⟨a, hj_mem a⟩, hj_open⟩)
  obtain ⟨G, hG_add, hG⟩ := New.Variety.exists_hom_of_rel (c • 𝟙 A') AgreeModEps
    h_nat h_sub h_ker (.ofArrows _ j) h_cover fun _ _ ⟨a⟩ ↦ h_total a
  have h_incl : AgreeModEps (T := (Over.map (New.Variety.sqZeroReduction k k)).obj A₀) q' q := by
    intro B b t
    have ht_w : t.left ≫ A₀.hom = b := (cancel_mono (New.Variety.sqZeroReduction k k)).mp t.w
    let t₀ : Over.mk b ⟶ A₀ := Over.homMk t.left ht_w
    have ht₀_q' : hq'_gbc.pointEquiv t₀ = t ≫ q' := Over.OverMorphism.ext rfl
    have ht₀_q : hq_gbc.pointEquiv t₀ = t ≫ q := Over.OverMorphism.ext rfl
    rw [← ht₀_q', ← ht₀_q, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine ⟨G, hG_add, by simpa [New.ModuleObj.comp_smul] using hG _ q' q h_incl,
    fun T y' y h_agree ↦ by simpa [New.ModuleObj.comp_smul] using hG T y' y h_agree⟩

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma carayol_quat_ideal_relations {D : QuatAlg F} (𝒪 : D.QuatOrder)
    {u : New.FinPlace F} (U : CarayolLocalMatrixUnits 𝒪 u) :
    MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₁₂ * U.q₁₁) ∧
    MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₁₁ * U.q₂₁) ∧
    MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₁₁ * (U.q₁₂ * U.q₁₁)) ∧
    MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₁₁ * (U.q₁₂ * U.q₂₁) - U.q₁₁) := by
  have h_sum_coe (t : Finset (𝓞 F × 𝒪.carrier)) :
      (∑ p ∈ t, (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier)) =
        ⟨algebraMap F D.Carrier ((∑ p ∈ t, p.1 : 𝓞 F) : F), 𝒪.int_mem _⟩ := by
    classical
    induction t using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      apply Subtype.ext; simp
    | insert p t hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp, ih]
      apply Subtype.ext; simp [map_add]
  have h_add {x y : 𝒪.carrier} (hx : MemQuatOrderIdeal 𝒪 u.asIdeal x)
      (hy : MemQuatOrderIdeal 𝒪 u.asIdeal y) : MemQuatOrderIdeal 𝒪 u.asIdeal (x + y) := by
    classical
    obtain ⟨s₁, hs₁, rfl⟩ := hx
    obtain ⟨s₂, hs₂, rfl⟩ := hy
    let keys := s₁.image Prod.snd ∪ s₂.image Prod.snd
    refine ⟨keys.image fun z ↦
        (∑ p ∈ s₁.filter (·.2 = z), p.1 + ∑ p ∈ s₂.filter (·.2 = z), p.1, z),
      fun q hq ↦ ?_, ?_⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq
      exact u.asIdeal.add_mem
        (u.asIdeal.sum_mem fun p hp ↦ hs₁ p (Finset.mem_filter.mp hp).1)
        (u.asIdeal.sum_mem fun p hp ↦ hs₂ p (Finset.mem_filter.mp hp).1)
    · rw [Finset.sum_image (by
        intro z₁ _ z₂ _ h
        exact congrArg Prod.snd h)]
      have h_split (s : Finset (𝓞 F × 𝒪.carrier)) (hs_keys : ∀ p ∈ s, p.2 ∈ keys) :
          ∑ p ∈ s, (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * p.2 =
            ∑ z ∈ keys, (⟨algebraMap F D.Carrier ((∑ p ∈ s.filter (·.2 = z), p.1 : 𝓞 F) : F),
              𝒪.int_mem _⟩ : 𝒪.carrier) * z := by
        calc ∑ p ∈ s, (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * p.2
            = ∑ z ∈ keys, ∑ p ∈ s.filter (·.2 = z),
                (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * p.2 := by
              rw [← Finset.sum_fiberwise_of_maps_to hs_keys]
          _ = ∑ z ∈ keys, ∑ p ∈ s.filter (·.2 = z),
                (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * z :=
              Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun p hp ↦ by
                rw [(Finset.mem_filter.mp hp).2]
          _ = _ := Finset.sum_congr rfl fun z _ ↦ by
              rw [← Finset.sum_mul, h_sum_coe]
      rw [h_split s₁ (fun p hp ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
        h_split s₂ (fun p hp ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← add_mul]; congr 1; ext <;> simp [map_add]
  have h_neg {x : 𝒪.carrier} (hx : MemQuatOrderIdeal 𝒪 u.asIdeal x) :
      MemQuatOrderIdeal 𝒪 u.asIdeal (-x) := by
    classical
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨s.image fun p ↦ (-p.1, p.2), fun q hq ↦ ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact u.asIdeal.neg_mem (hs p hp)
    · rw [Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← neg_mul]; congr 1; apply Subtype.ext; simp [map_neg]
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq, neg_inj] at h
        simp [h]
  have h_sub {x y : 𝒪.carrier} (hx : MemQuatOrderIdeal 𝒪 u.asIdeal x)
      (hy : MemQuatOrderIdeal 𝒪 u.asIdeal y) : MemQuatOrderIdeal 𝒪 u.asIdeal (x - y) := by
    rw [sub_eq_add_neg]; exact h_add hx (h_neg hy)
  have h_mul_right {x : 𝒪.carrier} (r : 𝒪.carrier) (hx : MemQuatOrderIdeal 𝒪 u.asIdeal x) :
      MemQuatOrderIdeal 𝒪 u.asIdeal (x * r) := by
    classical
    obtain ⟨s, hs, rfl⟩ := hx
    let keys := s.image (fun p ↦ p.2 * r)
    refine ⟨keys.image fun z ↦ (∑ p ∈ s.filter (fun p ↦ p.2 * r = z), p.1, z),
      fun q hq ↦ ?_, ?_⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq
      exact u.asIdeal.sum_mem fun p hp ↦ hs p (Finset.mem_filter.mp hp).1
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h), Finset.sum_mul]
      calc ∑ p ∈ s, (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * p.2 * r
          = ∑ p ∈ s, (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * (p.2 * r) :=
            Finset.sum_congr rfl fun p _ ↦ mul_assoc _ _ _
        _ = ∑ z ∈ keys, ∑ p ∈ s.filter (fun p ↦ p.2 * r = z),
              (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * (p.2 * r) :=
            (Finset.sum_fiberwise_of_maps_to (fun _ h ↦ Finset.mem_image_of_mem _ h) _).symm
        _ = _ := Finset.sum_congr rfl fun z _ ↦ by
            have hcon : ∀ p ∈ s.filter (fun p ↦ p.2 * r = z),
                (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * (p.2 * r) =
                  (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * z :=
              fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
            rw [Finset.sum_congr rfl hcon, ← Finset.sum_mul, h_sum_coe]
  have h_mul_left (r : 𝒪.carrier) {x : 𝒪.carrier} (hx : MemQuatOrderIdeal 𝒪 u.asIdeal x) :
      MemQuatOrderIdeal 𝒪 u.asIdeal (r * x) := by
    classical
    obtain ⟨s, hs, rfl⟩ := hx
    let keys := s.image (fun p ↦ r * p.2)
    refine ⟨keys.image fun z ↦ (∑ p ∈ s.filter (fun p ↦ r * p.2 = z), p.1, z),
      fun q hq ↦ ?_, ?_⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq
      exact u.asIdeal.sum_mem fun p hp ↦ hs p (Finset.mem_filter.mp hp).1
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h), Finset.mul_sum]
      have h_comm (a : 𝓞 F) : r * (⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ : 𝒪.carrier) =
          (⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ : 𝒪.carrier) * r := by
        apply Subtype.ext
        change r.1 * algebraMap F D.Carrier (a : F) = algebraMap F D.Carrier (a : F) * r.1
        exact (Algebra.commutes (a : F) r.1).symm
      calc ∑ p ∈ s, r * ((⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * p.2)
          = ∑ p ∈ s, (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * (r * p.2) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← mul_assoc, h_comm p.1, mul_assoc]
        _ = ∑ z ∈ keys, ∑ p ∈ s.filter (fun p ↦ r * p.2 = z),
              (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * (r * p.2) :=
            (Finset.sum_fiberwise_of_maps_to (fun _ h ↦ Finset.mem_image_of_mem _ h) _).symm
        _ = _ := Finset.sum_congr rfl fun z _ ↦ by
            have hcon : ∀ p ∈ s.filter (fun p ↦ r * p.2 = z),
                (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * (r * p.2) =
                  (⟨algebraMap F D.Carrier (p.1 : F), 𝒪.int_mem p.1⟩ : 𝒪.carrier) * z :=
              fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
            rw [Finset.sum_congr rfl hcon, ← Finset.sum_mul, h_sum_coe]
  have hq12_22 : MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₁₂ * U.q₂₂ - U.q₁₂) := by
    have h1 := h_neg (h_mul_left U.q₁₂ U.mul₂₁₁₂)
    have h2 := h_mul_right U.q₁₂ U.mul₁₂₂₁
    have h3 := U.mul₁₁₁₂
    have heq : U.q₁₂ * U.q₂₂ - U.q₁₂ =
        -(U.q₁₂ * (U.q₂₁ * U.q₁₂ - U.q₂₂)) + (U.q₁₂ * U.q₂₁ - U.q₁₁) * U.q₁₂ +
          (U.q₁₁ * U.q₁₂ - U.q₁₂) := by
      noncomm_ring
    rw [heq]; exact h_add (h_add h1 h2) h3
  have h12_11 : MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₁₂ * U.q₁₁) := by
    have h1 := neg_mul _ U.q₁₁ ▸ h_neg (h_mul_right U.q₁₁ hq12_22)
    have h2 := h_mul_left U.q₁₂ U.orth₂₁
    have heq : U.q₁₂ * U.q₁₁ = -(U.q₁₂ * U.q₂₂ - U.q₁₂) * U.q₁₁ + U.q₁₂ * (U.q₂₂ * U.q₁₁) := by
      noncomm_ring
    rw [heq]; exact h_add h1 h2
  have h22_21 : MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₂₂ * U.q₂₁ - U.q₂₁) := by
    have h1 := neg_mul _ U.q₂₁ ▸ h_neg (h_mul_right U.q₂₁ U.mul₂₁₁₂)
    have h2 := h_mul_left U.q₂₁ U.mul₁₂₂₁
    have h3 := U.mul₂₁₁₁
    have heq : U.q₂₂ * U.q₂₁ - U.q₂₁ =
        -(U.q₂₁ * U.q₁₂ - U.q₂₂) * U.q₂₁ + U.q₂₁ * (U.q₁₂ * U.q₂₁ - U.q₁₁) +
          (U.q₂₁ * U.q₁₁ - U.q₂₁) := by
      noncomm_ring
    rw [heq]; exact h_add (h_add h1 h2) h3
  have h11_21 : MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₁₁ * U.q₂₁) := by
    have h1 := h_mul_right U.q₂₁ U.orth₁₂
    have h2 := h_neg (h_mul_left U.q₁₁ h22_21)
    have heq : U.q₁₁ * U.q₂₁ = U.q₁₁ * U.q₂₂ * U.q₂₁ + -(U.q₁₁ * (U.q₂₂ * U.q₂₁ - U.q₂₁)) := by
      noncomm_ring
    rw [heq]; exact h_add h1 h2
  have h11_12_21 : MemQuatOrderIdeal 𝒪 u.asIdeal (U.q₁₁ * (U.q₁₂ * U.q₂₁) - U.q₁₁) := by
    have heq : U.q₁₁ * (U.q₁₂ * U.q₂₁) - U.q₁₁ =
        U.q₁₁ * (U.q₁₂ * U.q₂₁ - U.q₁₁) + (U.q₁₁ * U.q₁₁ - U.q₁₁) := by
      noncomm_ring
    rw [heq]; exact h_add (h_mul_left U.q₁₁ U.mul₁₂₂₁) U.idem₁₁
  exact ⟨h12_11, h11_21, h_mul_left U.q₁₁ h12_11, h11_12_21⟩


end Lib.HilbertGalois.Carayol
