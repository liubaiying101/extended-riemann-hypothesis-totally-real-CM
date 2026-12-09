module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1UpperBound
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Grothendieck Vanishing and `H¹` Upper Bound for Abelian Schemes over Arbitrary Fields

Proves Grothendieck vanishing `H^q(A, 𝒪_A) = 0` for all `q > g` for any abelian scheme `A` of
relative dimension `g` over an arbitrary field `K` (without assuming `IsProjectiveOver K`), and
deduces the Q3 Part A upper bound `dim_K H¹(A, 𝒪_A) ≤ g`.

After faithfully flat base change to `L := AlgebraicClosure K`, `A_L` is a proper integral
Noetherian scheme of dimension `g` over an algebraically closed field `L`. Fixing one nonempty
affine open `U₀` containing `0`, inductive avoidance over the finitely many irreducible components
of a closed subset `W` picks a closed point in each component and uses the irreducibility of `A_L`
together with the Nullstellensatz to find an `L`-point `a` whose translation `(t_a)⁻¹(U₀)` hits all
of them, dropping the Krull dimension by `1` at each step until `g + 1` affine translates cover
`A_L`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Topology MonoidalCategory
  CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

private lemma topologicalKrullDim_eq_bot_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    topologicalKrullDim X = ⊥ := by
  rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
  exact ⟨fun (S : IrreducibleCloseds X) ↦ S.isIrreducible.nonempty.ne_empty (Set.eq_empty_of_isEmpty _)⟩

section TranslateAvoidance

variable {L : Type u} [Field L] [IsAlgClosed L] (B : AbelianVariety L)

omit [IsAlgClosed L] in
private lemma nonempty_finset_inf_opens [IrreducibleSpace B.toScheme] {κ : Type*}
    (V : κ → B.toScheme.Opens) (hV : ∀ i, (V i : Set B.toScheme).Nonempty)
    (s : Finset κ) : ((s.inf V : B.toScheme.Opens) : Set B.toScheme).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    simpa only [Finset.inf_insert, Opens.coe_inf] using
      nonempty_preirreducible_inter (V i).isOpen (s.inf V).isOpen (hV i) ih

private lemma exists_translate_cut_dim
    [NoetherianSpace B.toScheme]
    {U₀ : B.toScheme.Opens} (hU₀_mem : B.zeroPoint ∈ U₀)
    {d : ℕ} {W : Set B.toScheme} (hWc : IsClosed W) (hdim : topologicalKrullDim W ≤ d) :
    ∃ a : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver,
      topologicalKrullDim ↥(W ∩ (((leftTranslation a).hom.left ⁻¹ᵁ U₀ :
        B.toScheme.Opens) : Set B.toScheme)ᶜ) < (d : WithBot ℕ∞) := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | _
  · refine ⟨1, ?_⟩
    rw [Set.empty_inter, topologicalKrullDim_eq_bot_of_isEmpty]
    exact WithBot.bot_lt_coe (d : ℕ∞)
  have : NoetherianSpace W := inferInstance
  have : Finite (irreducibleComponents W) := NoetherianSpace.finite_irreducibleComponents
  have : Fintype (irreducibleComponents W) := Fintype.ofFinite _
  have : JacobsonSpace B.toScheme := LocallyOfFiniteType.jacobsonSpace B.toOver.hom
  have hpick (C : irreducibleComponents W) :
      ∃ w ∈ Subtype.val '' C.val, IsClosed ({w} : Set B.toScheme) := by
    have hCclosed : IsClosed (Subtype.val '' C.val) :=
      hWc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
        (isClosed_of_mem_irreducibleComponents _ C.property)
    obtain ⟨w, hw_mem, hwc⟩ := nonempty_inter_closedPoints
      (C.property.1.nonempty.image Subtype.val) hCclosed.isLocallyClosed
    exact ⟨w, hw_mem, mem_closedPoints_iff.mp hwc⟩
  choose w hw_mem hw_closed using hpick
  let p (C : irreducibleComponents W) : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver :=
    Over.homMk (pointOfClosedPoint B.toOver.hom (w C) (hw_closed C))
      (by simpa only [Over.tensorUnit_hom] using
        pointOfClosedPoint_comp B.toOver.hom (w C) (hw_closed C))
  let f (C : irreducibleComponents W) : B.toOver ⟶ B.toOver :=
    (𝟙 B.toOver) * (toUnit B.toOver ≫ p C)
  let V (C : irreducibleComponents W) : B.toScheme.Opens := (f C).left ⁻¹ᵁ U₀
  have hV_ne (C : irreducibleComponents W) : (V C : Set B.toScheme).Nonempty := by
    refine ⟨(p C)⁻¹.left (IsLocalRing.closedPoint L), ?_⟩
    change ((p C)⁻¹.left ≫ (f C).left) (IsLocalRing.closedPoint L) ∈ U₀
    rw [← Over.comp_left]
    have hmul : (p C)⁻¹ ≫ f C = η[B.toOver] := by
      dsimp [f]
      rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
        toUnit_unique ((p C)⁻¹ ≫ toUnit B.toOver) (𝟙 _), Category.id_comp, inv_mul_cancel]
      change toUnit (𝟙_ (Over (Spec (.of L)))) ≫ η[B.toOver] = η[B.toOver]
      rw [toUnit_unique (toUnit (𝟙_ (Over (Spec (.of L))))) (𝟙 _), Category.id_comp]
    rw [hmul, ← B.zeroPoint_def]
    exact hU₀_mem
  have hI_ne : ((Finset.univ.inf V : B.toScheme.Opens) : Set B.toScheme).Nonempty :=
    nonempty_finset_inf_opens B V hV_ne Finset.univ
  obtain ⟨a_pt, ha_pt, ha_mem⟩ := IsLocallyClosed.exists_rationalPoint_mem
    (Finset.univ.inf V).isOpen.isLocallyClosed B.toOver.hom hI_ne
  let a : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver :=
    Over.homMk a_pt (by simpa only [Over.tensorUnit_hom] using ha_pt)
  refine ⟨a, ?_⟩
  let U : Set B.toScheme :=
    (((leftTranslation a).hom.left ⁻¹ᵁ U₀ : B.toScheme.Opens) : Set B.toScheme)ᶜ
  have hUc : IsClosed U := ((leftTranslation a).hom.left ⁻¹ᵁ U₀).isOpen.isClosed_compl
  rcases (W ∩ U).eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty, topologicalKrullDim_eq_bot_of_isEmpty]
    exact WithBot.bot_lt_coe (d : ℕ∞)
  have : Nonempty (irreducibleComponents W) := by
    obtain ⟨y, hyW, _⟩ := hNe
    exact ⟨⟨irreducibleComponent ⟨y, hyW⟩, irreducibleComponent_mem_irreducibleComponents _⟩⟩
  have hcover : topologicalKrullDim ↥(W ∩ U) = ⨆ C : irreducibleComponents W,
      topologicalKrullDim ↥((Subtype.val : ↥(W ∩ U) → B.toScheme) ⁻¹'
        (Subtype.val '' C.1 ∩ U)) := by
    refine TauCeti.topologicalKrullDim_eq_iSup_of_isClosed
      (fun C : irreducibleComponents W ↦
        (Subtype.val : ↥(W ∩ U) → B.toScheme) ⁻¹' (Subtype.val '' C.1 ∩ U))
      (fun C ↦ ((hWc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
        (isClosed_of_mem_irreducibleComponents _ C.property)).inter hUc).preimage continuous_subtypeVal)
      (fun y ↦ ⟨⟨irreducibleComponent ⟨y.val, y.property.1⟩,
        irreducibleComponent_mem_irreducibleComponents _⟩, ⟨⟨⟨y.val, y.property.1⟩,
          mem_irreducibleComponent, rfl⟩, y.property.2⟩⟩)
  rw [hcover]
  obtain ⟨C, hC⟩ := exists_eq_ciSup_of_finite (f := fun C : irreducibleComponents W ↦
    topologicalKrullDim ↥((Subtype.val : ↥(W ∩ U) → B.toScheme) ⁻¹'
      (Subtype.val '' C.1 ∩ U)))
  rw [← hC]
  have hsub : Subtype.val '' C.val ∩ U ⊆ W ∩ U :=
    Set.inter_subset_inter_left U (Subtype.coe_image_subset W C.val)
  have hpre : topologicalKrullDim ↥((Subtype.val : ↥(W ∩ U) → B.toScheme) ⁻¹'
      (Subtype.val '' C.val ∩ U)) = topologicalKrullDim ↥(Subtype.val '' C.val ∩ U) := by
    have h1 := (IsEmbedding.subtypeVal (p := (· ∈ W ∩ U))).topologicalKrullDim_preimage
      (Subtype.val '' C.val ∩ U)
    rwa [Subtype.range_val, Set.inter_eq_left.mpr hsub] at h1
  rw [hpre]
  have hCirred : IsIrreducible (Subtype.val '' C.val) :=
    C.property.1.image Subtype.val continuous_subtypeVal.continuousOn
  have hCclosed : IsClosed (Subtype.val '' C.val) :=
    hWc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      (isClosed_of_mem_irreducibleComponents _ C.property)
  have ha_C : a_pt (IsLocalRing.closedPoint L) ∈ V C := by
    have hle : Finset.univ.inf V ≤ V C := Finset.inf_le (Finset.mem_univ C)
    exact hle ha_mem
  have hw_hit : (leftTranslation a).hom.left (w C) ∈ U₀ := by
    have hcomm : p C ≫ (leftTranslation a).hom = a ≫ f C := by
      rw [comp_leftTranslation_hom]
      dsimp [f]
      rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
        toUnit_unique (a ≫ toUnit B.toOver) (𝟙 _), Category.id_comp,
        toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp]
    have hw_eq : w C = (p C).left (IsLocalRing.closedPoint L) :=
      (pointOfClosedPoint_apply B.toOver.hom (w C) (hw_closed C) (IsLocalRing.closedPoint L)).symm
    have hpt_eq : (leftTranslation a).hom.left ((p C).left (IsLocalRing.closedPoint L)) =
        (f C).left (a.left (IsLocalRing.closedPoint L)) := by
      change ((p C).left ≫ (leftTranslation a).hom.left) (IsLocalRing.closedPoint L) =
        (a.left ≫ (f C).left) (IsLocalRing.closedPoint L)
      rw [← Over.comp_left, ← Over.comp_left, hcomm]
    rw [hw_eq, hpt_eq]
    exact ha_C
  have hssub : Subtype.val '' C.val ∩ U ⊂ Subtype.val '' C.val := by
    refine ⟨Set.inter_subset_left, fun hle ↦ ?_⟩
    exact (hle (hw_mem C)).2 hw_hit
  have hdim_sub : topologicalKrullDim ↥(Subtype.val '' C.val ∩ U) ≤ (d : WithBot ℕ∞) :=
    ((IsEmbedding.inclusion (hsub.trans Set.inter_subset_left)).isInducing.topologicalKrullDim_le).trans hdim
  have hne_top : topologicalKrullDim ↥(Subtype.val '' C.val ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithBot.coe_injective.ne (ENat.natCast_ne_top d)) hdim_sub
  have hC_le : topologicalKrullDim (Subtype.val '' C.val) ≤ (d : WithBot ℕ∞) :=
    ((IsEmbedding.inclusion (Subtype.coe_image_subset W C.val)).isInducing.topologicalKrullDim_le).trans hdim
  exact (hCirred.topologicalKrullDim_lt (hCclosed.inter hUc) hssub hne_top).trans_le hC_le

private lemma exists_translates_cover_closed
    [NoetherianSpace B.toScheme]
    {U₀ : B.toScheme.Opens} (hU₀_mem : B.zeroPoint ∈ U₀)
    (d : ℕ) {W : Set B.toScheme} (hWc : IsClosed W) (hdim : topologicalKrullDim W ≤ d) :
    ∃ a : Fin (d + 1) → (𝟙_ (Over (Spec (.of L))) ⟶ B.toOver),
      ∀ x ∈ W, ∃ k : Fin (d + 1), x ∈ (leftTranslation (a k)).hom.left ⁻¹ᵁ U₀ := by
  induction d generalizing W with
  | zero =>
    obtain ⟨a₀, ha₀⟩ := exists_translate_cut_dim B hU₀_mem hWc hdim
    have hbot : topologicalKrullDim ↥(W ∩ (((leftTranslation a₀).hom.left ⁻¹ᵁ U₀ :
        B.toScheme.Opens) : Set B.toScheme)ᶜ) = ⊥ := by
      rw [← WithBot.lt_coe_bot]; simpa using ha₀
    have hempty : IsEmpty (IrreducibleCloseds ↥(W ∩ (((leftTranslation a₀).hom.left ⁻¹ᵁ U₀ :
        B.toScheme.Opens) : Set B.toScheme)ᶜ)) := Order.krullDim_eq_bot_iff.mp hbot
    refine ⟨fun _ ↦ a₀, fun x hxW ↦ ⟨0, ?_⟩⟩
    by_contra hx
    let y : ↥(W ∩ (((leftTranslation a₀).hom.left ⁻¹ᵁ U₀ :
        B.toScheme.Opens) : Set B.toScheme)ᶜ) := ⟨x, hxW, hx⟩
    exact hempty.false ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  | succ d ih =>
    obtain ⟨a₀, ha₀⟩ := exists_translate_cut_dim B hU₀_mem hWc hdim
    let W' : Set B.toScheme :=
      W ∩ (((leftTranslation a₀).hom.left ⁻¹ᵁ U₀ : B.toScheme.Opens) : Set B.toScheme)ᶜ
    have hW'c : IsClosed W' :=
      hWc.inter ((leftTranslation a₀).hom.left ⁻¹ᵁ U₀).isOpen.isClosed_compl
    have hW'dim : topologicalKrullDim W' ≤ d :=
      ENat.WithBot.lt_add_one_iff.mp (by simpa [W', Nat.cast_add, Nat.cast_one] using ha₀)
    obtain ⟨a', ha'⟩ := ih hW'c hW'dim
    refine ⟨Fin.cons a₀ a', fun x hxW ↦ ?_⟩
    by_cases hx₀ : x ∈ (leftTranslation a₀).hom.left ⁻¹ᵁ U₀
    · exact ⟨0, by simpa using hx₀⟩
    · obtain ⟨k, hk⟩ := ha' x ⟨hxW, hx₀⟩
      exact ⟨k.succ, by simpa using hk⟩

end TranslateAvoidance

/-- **Grothendieck vanishing for any abelian scheme over an arbitrary field** (without assuming
`IsProjectiveOver K`): if `A` is an abelian scheme of relative dimension `g` over `Spec K`, then
`H^q(A, 𝒪_A) = 0` for all `q > g`. -/
theorem subsingleton_cohomology_unit_abelian_of_gt_dim_field (K : Type u) [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (q : ℕ) (hq : g < q) :
    Subsingleton (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) q) := by
  let L := AlgebraicClosure K
  let φ : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let A_L := A.baseChange φ
  let B := A_L.toAbelianVariety
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : (pullback A.toOver.hom φ).Over (Spec (.of L)) := ⟨pullback.snd A.toOver.hom φ⟩
  have hpb : IsPullback (pullback.fst A.toOver.hom φ)
      ((pullback A.toOver.hom φ) ↘ Spec (.of L)) (A.toScheme ↘ Spec (.of K)) φ :=
    IsPullback.of_hasPullback A.toOver.hom φ
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace (A.toScheme ↘ Spec (.of K))
  have : QuasiSeparatedSpace A.toScheme := quasiSeparatedSpace_of_quasiSeparated (A.toScheme ↘ Spec (.of K))
  rw [← TauCeti.AlgebraicGeometry.subsingleton_cohomology_unit_iff_of_isPullback hpb q]
  change Subsingleton (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) q)
  have hsm_L : SmoothOfRelativeDimension g B.toOver.hom := by
    change SmoothOfRelativeDimension g A_L.toOver.hom
    rw [AbelianScheme.smoothOfRelativeDimension_iff]
    intro t
    rw [AbelianScheme.relativeDimension_baseChange]
    exact ((A.smoothOfRelativeDimension_iff g).mp inferInstance) (φ t)
  have hdim_B : topologicalKrullDim B.toScheme = g :=
    @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      L _ B.toScheme B.toOver.hom inferInstance g hsm_L
  have : IsNoetherian B.toScheme := ⟨⟩
  have : NoetherianSpace B.toScheme := inferInstance
  have : IsProper B.toOver.hom := B.isProper
  have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.toOver.hom
  have : IsAffineHom (pullback.diagonal (terminal.from B.toScheme)) := inferInstance
  obtain ⟨U₀, hU₀_aff, hU₀_mem, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top B.zeroPoint)
  have hdim_univ : topologicalKrullDim (Set.univ : Set B.toScheme) ≤ g := by
    rw [(Homeomorph.Set.univ B.toScheme).isHomeomorph.topologicalKrullDim_eq, hdim_B]
  obtain ⟨a, ha⟩ := exists_translates_cover_closed B hU₀_mem g isClosed_univ hdim_univ
  let U : Fin (g + 1) → B.toScheme.Opens := fun k ↦ (leftTranslation (a k)).hom.left ⁻¹ᵁ U₀
  have hU_aff : ∀ k ∈ (Finset.univ : Finset (Fin (g + 1))), IsAffineOpen (U k) := fun k _ ↦ by
    have : IsIso (leftTranslation (a k)).hom.left :=
      ((Over.forget (Spec (.of L))).mapIso (leftTranslation (a k))).isIso_hom
    exact hU₀_aff.preimage_of_isIso (leftTranslation (a k)).hom.left
  have : (SheafOfModules.unit B.toScheme.ringCatSheaf).IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_structureSheaf B.toScheme
  refine subsingleton_cohomology_of_isAffineOpen_of_card_le
    (SheafOfModules.unit B.toScheme.ringCatSheaf) Finset.univ_nonempty U hU_aff
    ?_ q (by simpa using hq)
  rw [Finset.sup_univ_eq_iSup, eq_top_iff]
  intro x _
  obtain ⟨k, hk⟩ := ha x (Set.mem_univ x)
  exact Opens.mem_iSup.mpr ⟨k, hk⟩

/-- **Upper bound `dim_K H¹(A, 𝒪_A) ≤ g`** for any abelian scheme `A` of relative dimension `g`
over an arbitrary field `K` (without assuming `IsProjectiveOver K`). -/
theorem finrank_cohomology_one_abelian_field_le_aux (K : Type u) [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
    Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) ≤ g :=
  finrank_cohomology_one_abelian_field_le K A g (subsingleton_cohomology_unit_abelian_of_gt_dim_field K A g)

end Lib.HilbertModularForms.Geometry.Crystalline
