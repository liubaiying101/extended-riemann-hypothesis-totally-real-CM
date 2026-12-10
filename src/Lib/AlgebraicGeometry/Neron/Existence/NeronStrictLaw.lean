module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupShifts
public import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffForm
public import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawCodim1
import Lib.AlgebraicGeometry.Neron.Existence.FiberwiseSections
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBirat
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBiratAux
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.Comma.Over
/-! # Strict Birational Group Law on a Shrunk Model (BLR §5.1 Prop. 2) -/
@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj
universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
/-! ### 1. Output structure -/
/-- A smooth, separated, quasi-compact, reduced, surjective `R`-model `X = M.W` of an abelian variety
`A / K` with irreducible special fibre, a strict `Spec R`-birational group law `L` generically
compatible with `μ[A.toOver]`, fibrewise-dense `R`-sections (BLR §5.1 Prop. 2), and minimal order
`n₀` of the invariant form `ω` among the special-fibre generic points of the proper cover `C`. -/
structure StrictLawModelData (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) where
  C : SmoothProperCoverData R K A
  ω : InvariantKaehlerBasis K A
  n₀ : ℤ
  M : SmoothGenericModel R K A
  separated_X : IsSeparated (Over.mk (M.W ↘ Spec (.of R))).hom
  quasiCompact_X : QuasiCompact (Over.mk (M.W ↘ Spec (.of R))).hom
  reduced_X : IsReduced (Over.mk (M.W ↘ Spec (.of R))).left
  surjective_X : Surjective (Over.mk (M.W ↘ Spec (.of R))).hom
  irreducible_specialFiber : IrreducibleSpace (TauCeti.specialFiber R (M.W ↘ Spec (.of R))).left
  L : StrictBirationalGroupLaw (Over.mk (M.W ↘ Spec (.of R)))
  hDense : HasFiberwiseDenseSections (Over.mk (M.W ↘ Spec (.of R)))
  mul_compat :
    letI X := Over.mk (M.W ↘ Spec (.of R)); letI F := Over.pullback (Spec.algebraMap R K)
    letI j : F.obj X ⟶ A.toOver := M.genericIso.hom ≫ Over.homMk M.U.ι rfl
    F.map (Over.homMk L.mulHom L.mulOver : Over.mk (L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X) ≫ j =
      (F.map (Over.homMk (L.mulDom.ι ≫ prodFst X) (by rw [Category.assoc, Over.w]; rfl) :
          Over.mk (L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X) ≫ j) *
      (F.map (Over.homMk (L.mulDom.ι ≫ prodSnd X) (by rw [Category.assoc, Over.w]; rfl) :
          Over.mk (L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X) ≫ j)
  diffFormOrder_C_ge : ∀ (y : C.M.W) (hy : IsGenericPointOfSpecialFiber (C.M.W ↘ Spec (.of R)) y), n₀ ≤ diffFormOrder C.M ω y hy
  diffFormOrder_M_eq : ∀ (y : M.W) (hy : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) y), diffFormOrder M ω y hy = n₀
namespace StrictLawModelData
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (S : StrictLawModelData R K A)
attribute [instance] separated_X quasiCompact_X reduced_X surjective_X irreducible_specialFiber
/-- The model `S.M.W` as an object over `Spec R`. -/
abbrev X : Over (Spec (.of R)) := Over.mk (S.M.W ↘ Spec (.of R))
/-- The open of `A` identified with the generic fibre of `S.X`. -/
abbrev U : A.toScheme.Opens := S.M.U
/-- The identification of the generic fibre of `S.X` with `S.U`. -/
abbrev genericIso : (Over.pullback (Spec.algebraMap R K)).obj S.X ≅ Over.mk (S.U.ι ≫ A.toOver.hom) := S.M.genericIso
instance : Smooth S.X.hom := S.M.smooth
end StrictLawModelData
/-! ### 2. Helpers -/
section Helpers
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

private lemma geometricallyIrreducible_birat (B : BiratModelData R K A) :
    GeometricallyIrreducible (B.M.W ↘ Spec (.of R)) := by
  let f := B.M.W ↘ Spec (.of R)
  have : Surjective (B.M.U.ι ≫ A.toOver.hom) := ⟨fun _ ↦ let ⟨u⟩ := B.M.nonempty_U; ⟨u, Subsingleton.elim _ _⟩⟩
  have hGI_U : GeometricallyIrreducible (B.M.U.ι ≫ A.toOver.hom) := inferInstance
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible := GeometricallyIrreducible.eq_geometrically ▸ inferInstance
  have hGI_K : GeometricallyIrreducible (TauCeti.genericFiber R K f).hom := by rw [← Over.w B.M.genericIso.hom]; exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible B.M.genericIso.hom.left _).mpr hGI_U
  have hGI_s : GeometricallyIrreducible (TauCeti.specialFiber R f).hom := by
    have : Smooth (TauCeti.specialFiber R f).hom := by rw [TauCeti.specialFiber_hom]; infer_instance
    refine ⟨fun L _ _ Z _ snd H ↦ ?_⟩; have : Smooth snd := MorphismProperty.of_isPullback H inferInstance; have : ConnectedSpace Z := GeometricallyConnected.geometrically_connectedSpace _ _ _ H; have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian snd
    exact TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk Z fun z ↦ have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth snd z; inferInstance
  rw [GeometricallyIrreducible.iff_geometricallyIrreducible_fiber, TauCeti.forall_fiberToSpecResidueField_iff K f @GeometricallyIrreducible]; exact ⟨hGI_K, hGI_s⟩

private lemma nonempty_fiber {Z W : Scheme.{u}} (f : Z ⟶ W) [Surjective f] (w : W) : Nonempty (f.fiber w) :=
  (f.fiberHomeo w).nonempty_congr.mpr (Set.nonempty_coe_sort.mpr ((Set.singleton_nonempty w).preimage f.surjective))

private lemma fiberι_mem {Z W : Scheme.{u}} (f : Z ⟶ W) (w : W) (y : f.fiber w) : f (f.fiberι w y) = w :=
  Set.mem_singleton_iff.mp (Set.mem_preimage.mp (f.range_fiberι w ▸ Set.mem_range_self y))

private lemma isSDense_of_fiber_nonempty {Z W : Scheme.{u}} (f : Z ⟶ W) [∀ w, IrreducibleSpace (f.fiber w)]
    (U : Z.Opens) (hU : ∀ w, ∃ z ∈ U, f z = w) : IsSDense f U := fun w ↦ by
  obtain ⟨z, hzU, hfz⟩ := hU w; obtain ⟨y, hy⟩ : z ∈ Set.range (f.fiberι w) := by rw [f.range_fiberι]; exact hfz
  exact (U.isOpen.preimage (f.fiberι w).continuous).dense ⟨y, show f.fiberι w y ∈ U from hy ▸ hzU⟩

private lemma exists_mem_fiber_inter {Z W : Scheme.{u}} (p : Z ⟶ W) (w : W) [IrreducibleSpace (p.fiber w)]
    {U V : Z.Opens} (hU : ∃ a ∈ U, p a = w) (hV : ∃ b ∈ V, p b = w) : ∃ c ∈ U ⊓ V, p c = w := by
  obtain ⟨a, haU, hpa⟩ := hU; obtain ⟨b, hbV, hpb⟩ := hV
  obtain ⟨ya, hya⟩ : a ∈ Set.range (p.fiberι w) := by rw [p.range_fiberι]; exact hpa
  obtain ⟨yb, hyb⟩ : b ∈ Set.range (p.fiberι w) := by rw [p.range_fiberι]; exact hpb
  obtain ⟨y, -, hyU, hyV⟩ := PreirreducibleSpace.isPreirreducible_univ (p.fiberι w ⁻¹ᵁ U : Set (p.fiber w))
    (p.fiberι w ⁻¹ᵁ V : Set (p.fiber w)) (p.fiberι w ⁻¹ᵁ U).isOpen (p.fiberι w ⁻¹ᵁ V).isOpen
    ⟨ya, trivial, show p.fiberι w ya ∈ U from hya ▸ haU⟩ ⟨yb, trivial, show p.fiberι w yb ∈ V from hyb ▸ hbV⟩
  exact ⟨p.fiberι w y, ⟨hyU, hyV⟩, fiberι_mem p w y⟩

private lemma exists_mem_fiber_inter_target {S : Scheme.{u}} {Z : Over S} {W : Scheme.{u}}
    (p : Z.left ⟶ W) (w : W) [IrreducibleSpace (p.fiber w)] (e : SBirationalIso Z Z)
    (he : e.iso.hom ≫ e.target.ι ≫ p = e.source.ι ≫ p) (A B : Z.left.Opens)
    (hA : ∃ a ∈ e.source ⊓ A, p a = w) (hB : ∃ b ∈ B, p b = w) :
    ∃ (c : Z.left) (hc : c ∈ e.source ⊓ A), p c = w ∧ (e.iso.hom ≫ e.target.ι) ⟨c, hc.1⟩ ∈ B := by
  obtain ⟨a, ⟨ha_src, haA⟩, hpa⟩ := hA; let a₀ : e.source.toScheme := ⟨a, ha_src⟩
  have hW_tgt : ∃ z ∈ (e.target.ι ''ᵁ (e.iso.inv ⁻¹ᵁ (e.source.ι ⁻¹ᵁ A))), p z = w :=
    ⟨(e.iso.hom ≫ e.target.ι) a₀, ⟨e.iso.hom a₀, (by change (e.iso.inv ≫ e.source.ι) (e.iso.hom a₀) ∈ A; rw [← Scheme.Hom.comp_apply, ← Category.assoc e.iso.hom, e.iso.hom_inv_id, Category.id_comp]; exact haA), rfl⟩,
      by rw [← Scheme.Hom.comp_apply, Category.assoc, he, Scheme.Hom.comp_apply]; exact hpa⟩
  obtain ⟨z, ⟨⟨z₀, hz₀A, hz₀⟩, hzB⟩, hpz⟩ := exists_mem_fiber_inter p w hW_tgt hB
  let c₀ : e.source.toScheme := e.iso.inv z₀; have hz₀' : e.target.ι z₀ = z := hz₀
  have hcz : e.iso.hom c₀ = z₀ := by dsimp [c₀]; rw [← Scheme.Hom.comp_apply, e.iso.inv_hom_id]; rfl
  refine ⟨e.source.ι c₀, ⟨c₀.2, hz₀A⟩, by rw [← Scheme.Hom.comp_apply, ← he, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hcz, hz₀', hpz], ?_⟩
  rw [show (⟨e.source.ι c₀, c₀.2⟩ : e.source.toScheme) = c₀ from Subtype.ext rfl, Scheme.Hom.comp_apply, hcz, hz₀']; exact hzB

private def swapComp {S : Scheme.{u}} {X : Over S} (e : SBirationalIso (X ⊗ X) (X ⊗ X)) :
    SBirationalIso (X ⊗ X) (X ⊗ X) :=
  let sw := (β_ X X).hom.left; have hss : sw ≫ sw = 𝟙 (X ⊗ X).left := congrArg Over.Hom.left (SymmetricCategory.symmetry X X)
  let f := IsOpenImmersion.lift e.target.ι ((sw ⁻¹ᵁ e.target).ι ≫ sw) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)
  let g := IsOpenImmersion.lift (sw ⁻¹ᵁ e.target).ι (e.target.ι ≫ sw) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; change sw (sw (e.target.ι u)) ∈ e.target; rw [← Scheme.Hom.comp_apply, hss]; exact u.2)
  have hf : f ≫ e.target.ι = (sw ⁻¹ᵁ e.target).ι ≫ sw := IsOpenImmersion.lift_fac ..; have hg : g ≫ (sw ⁻¹ᵁ e.target).ι = e.target.ι ≫ sw := IsOpenImmersion.lift_fac ..
  { source := e.source, sDense_source := e.sDense_source, target := sw ⁻¹ᵁ e.target, sDense_target := e.sDense_target.preimage_of_universallyOpen (Over.w (β_ X X).hom)
    iso := e.iso ≪≫ ⟨g, f, by rw [← cancel_mono e.target.ι, Category.assoc, hf, ← Category.assoc g, hg, Category.assoc, hss, Category.comp_id, Category.id_comp], by rw [← cancel_mono (sw ⁻¹ᵁ e.target).ι, Category.assoc, hg, ← Category.assoc f, hf, Category.assoc, hss, Category.comp_id, Category.id_comp]⟩
    over := by dsimp only [Iso.trans_hom]; rw [Category.assoc, ← Category.assoc g, hg, Category.assoc, Over.w (β_ X X).hom, e.over] }

private lemma compSwap_spec {S : Scheme.{u}} {X₀ : Over S} (L : BirationalGroupLaw X₀)
    (e₁ e₂ : SBirationalIso (X₀ ⊗ X₀) (X₀ ⊗ X₀)) (hle₁ : e₁.source ≤ L.mulDom) (hle₂ : e₂.source ≤ L.mulDom) :
    let D := StrictBirationalGroupLaw.compSBirationalIso e₁.symm (swapComp e₂)
    ∃ (h₁ : D.source ≤ e₁.target) (φ : D.source.toScheme ⟶ e₂.source.toScheme),
      φ ≫ e₂.source.ι = (X₀ ⊗ X₀).left.homOfLE h₁ ≫ e₁.iso.inv ≫ e₁.source.ι ∧
      φ ≫ e₂.iso.hom ≫ e₂.target.ι ≫ (β_ X₀ X₀).hom.left = D.iso.hom ≫ D.target.ι ∧
      φ ≫ (X₀ ⊗ X₀).left.homOfLE hle₂ = (X₀ ⊗ X₀).left.homOfLE h₁ ≫ e₁.iso.inv ≫ (X₀ ⊗ X₀).left.homOfLE hle₁ := by
  intro D; obtain ⟨h₁, h₂, heq⟩ := StrictBirationalGroupLaw.compSBirationalIso_spec e₁.symm (swapComp e₂)
  let φ₀ : D.source.toScheme ⟶ (swapComp e₂).source.toScheme := D.iso.hom ≫ (X₀ ⊗ X₀).left.homOfLE h₂ ≫ (swapComp e₂).iso.inv
  let φ : D.source.toScheme ⟶ e₂.source.toScheme := φ₀; have hφ_ι : φ ≫ e₂.source.ι = (X₀ ⊗ X₀).left.homOfLE h₁ ≫ e₁.iso.inv ≫ e₁.source.ι := heq
  have hsw : (swapComp e₂).iso.hom ≫ (swapComp e₂).target.ι = e₂.iso.hom ≫ e₂.target.ι ≫ (β_ X₀ X₀).hom.left := by dsimp only [swapComp, Iso.trans_hom]; rw [Category.assoc]; congr 1; exact IsOpenImmersion.lift_fac ..
  have hφ_sw : φ₀ ≫ (swapComp e₂).iso.hom ≫ (swapComp e₂).target.ι = D.iso.hom ≫ D.target.ι := by dsimp only [φ₀]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]
  refine ⟨h₁, φ, hφ_ι, (congrArg (φ₀ ≫ ·) hsw).symm.trans hφ_sw, ?_⟩
  rw [← cancel_mono L.mulDom.ι, Category.assoc φ, Scheme.homOfLE_ι, hφ_ι, Category.assoc _ _ L.mulDom.ι, Category.assoc _ _ L.mulDom.ι, Scheme.homOfLE_ι]; rfl

private lemma range_tensorHom {S : Scheme.{u}} {X₁ X₂ Y₁ Y₂ : Over S}
    (j₁ : X₁ ⟶ Y₁) (j₂ : X₂ ⟶ Y₂) [IsOpenImmersion j₁.left] [IsOpenImmersion j₂.left]
    {U₁ : Y₁.left.Opens} {U₂ : Y₂.left.Opens} (h₁ : Set.range j₁.left = U₁) (h₂ : Set.range j₂.left = U₂) :
    Set.range (j₁ ⊗ₘ j₂).left = (((fst Y₁ Y₂).left ⁻¹ᵁ U₁ ⊓ (snd Y₁ Y₂).left ⁻¹ᵁ U₂ : (Y₁ ⊗ Y₂).left.Opens) : Set _) := by
  let P := (fst Y₁ Y₂).left ⁻¹ᵁ U₁ ⊓ (snd Y₁ Y₂).left ⁻¹ᵁ U₂
  let f₁ := IsOpenImmersion.lift j₁.left (P.ι ≫ (fst Y₁ Y₂).left) (by rw [h₁]; rintro _ ⟨p, rfl⟩; exact p.2.1)
  let f₂ := IsOpenImmersion.lift j₂.left (P.ι ≫ (snd Y₁ Y₂).left) (by rw [h₂]; rintro _ ⟨p, rfl⟩; exact p.2.2)
  have hf₁ : f₁ ≫ j₁.left = P.ι ≫ (fst Y₁ Y₂).left := IsOpenImmersion.lift_fac ..; have hf₂ : f₂ ≫ j₂.left = P.ι ≫ (snd Y₁ Y₂).left := IsOpenImmersion.lift_fac ..
  have h1 : (j₁ ⊗ₘ j₂).left ≫ (fst Y₁ Y₂).left = (fst X₁ X₂).left ≫ j₁.left := congrArg Over.Hom.left (tensorHom_fst j₁ j₂); have h2 : (j₁ ⊗ₘ j₂).left ≫ (snd Y₁ Y₂).left = (snd X₁ X₂).left ≫ j₂.left := congrArg Over.Hom.left (tensorHom_snd j₁ j₂)
  let ψ : P.toScheme ⟶ (X₁ ⊗ X₂).left := pullback.lift f₁ f₂ (by rw [← Over.w j₁, ← Over.w j₂, ← Category.assoc f₁, hf₁, ← Category.assoc f₂, hf₂, Category.assoc, Category.assoc, Over.w (fst Y₁ Y₂), Over.w (snd Y₁ Y₂)])
  have hψ : ψ ≫ (j₁ ⊗ₘ j₂).left = P.ι := pullback.hom_ext
    (by rw [Category.assoc, show (j₁ ⊗ₘ j₂).left ≫ pullback.fst Y₁.hom Y₂.hom = (fst X₁ X₂).left ≫ j₁.left from h1, ← Category.assoc ψ, show ψ ≫ (fst X₁ X₂).left = f₁ from pullback.lift_fst .., hf₁]; rfl)
    (by rw [Category.assoc, show (j₁ ⊗ₘ j₂).left ≫ pullback.snd Y₁.hom Y₂.hom = (snd X₁ X₂).left ≫ j₂.left from h2, ← Category.assoc ψ, show ψ ≫ (snd X₁ X₂).left = f₂ from pullback.lift_snd .., hf₂]; rfl)
  refine Set.Subset.antisymm (by rintro _ ⟨q, rfl⟩; exact ⟨by change (fst Y₁ Y₂).left ((j₁ ⊗ₘ j₂).left q) ∈ (U₁ : Set Y₁.left); rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply, ← h₁]; exact ⟨_, rfl⟩,
    by change (snd Y₁ Y₂).left ((j₁ ⊗ₘ j₂).left q) ∈ (U₂ : Set Y₂.left); rw [← Scheme.Hom.comp_apply, h2, Scheme.Hom.comp_apply, ← h₂]; exact ⟨_, rfl⟩⟩) (fun x hx ↦ let x' : P.toScheme := ⟨x, hx⟩; ⟨ψ x', by rw [← Scheme.Hom.comp_apply, hψ]; rfl⟩)

private lemma restrictShear_range {S : Scheme.{u}} {X' X₀ : Over S} (j : X' ⟶ X₀) [IsOpenImmersion (j ⊗ₘ j).left]
    {P : (X₀ ⊗ X₀).left.Opens} (hrange : Set.range (j ⊗ₘ j).left = P) (e : SBirationalIso (X₀ ⊗ X₀) (X₀ ⊗ X₀)) :
    let U' := (j ⊗ₘ j).left ⁻¹ᵁ (e.source.ι ''ᵁ ((e.iso.hom ≫ e.target.ι) ⁻¹ᵁ P))
    let V' := (j ⊗ₘ j).left ⁻¹ᵁ (e.target.ι ''ᵁ ((e.iso.inv ≫ e.source.ι) ⁻¹ᵁ P))
    let su := IsOpenImmersion.lift e.source.ι (U'.ι ≫ (j ⊗ₘ j).left) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨s, _, hs⟩ := u.2; exact hs ▸ s.2)
    Set.range (su ≫ e.iso.hom ≫ e.target.ι) ⊆ Set.range (V'.ι ≫ (j ⊗ₘ j).left) := by
  intro U' V' su; rintro _ ⟨u, rfl⟩; have hsu : su ≫ e.source.ι = U'.ι ≫ (j ⊗ₘ j).left := IsOpenImmersion.lift_fac ..
  have hmem : su u ∈ (e.iso.hom ≫ e.target.ι) ⁻¹ᵁ P := by obtain ⟨s, hs, hsu_eq⟩ := u.2; rwa [show su u = s from e.source.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hsu]; exact hsu_eq.symm)]
  obtain ⟨q, hq⟩ : (su ≫ e.iso.hom ≫ e.target.ι) u ∈ Set.range (j ⊗ₘ j).left := hrange.symm ▸ hmem
  refine ⟨⟨q, ⟨e.iso.hom (su u), (by change (e.iso.inv ≫ e.source.ι) (e.iso.hom (su u)) ∈ P; rw [← Scheme.Hom.comp_apply, ← Category.assoc e.iso.hom, e.iso.hom_inv_id, Category.id_comp, show e.source.ι (su u) = (su ≫ e.source.ι) u from rfl, hsu]; exact hrange.subset ⟨u.1, rfl⟩), hq.symm⟩⟩, hq⟩

private def restrictShear {S : Scheme.{u}} {X' X₀ : Over S} (j : X' ⟶ X₀) [IsOpenImmersion j.left]
    {U : X₀.left.Opens} (hU : Set.range j.left = U) (e : SBirationalIso (X₀ ⊗ X₀) (X₀ ⊗ X₀)) :
    let P := prodOpens X₀ U U; let U' := (j ⊗ₘ j).left ⁻¹ᵁ (e.source.ι ''ᵁ ((e.iso.hom ≫ e.target.ι) ⁻¹ᵁ P)); let V' := (j ⊗ₘ j).left ⁻¹ᵁ (e.target.ι ''ᵁ ((e.iso.inv ≫ e.source.ι) ⁻¹ᵁ P))
    { iso : U'.toScheme ≅ V'.toScheme // ∃ (su : U'.toScheme ⟶ e.source.toScheme) (tv : V'.toScheme ⟶ e.target.toScheme),
        su ≫ e.source.ι = U'.ι ≫ (j ⊗ₘ j).left ∧ tv ≫ e.target.ι = V'.ι ≫ (j ⊗ₘ j).left ∧ iso.hom ≫ V'.ι ≫ (j ⊗ₘ j).left = su ≫ e.iso.hom ≫ e.target.ι } := by
  intro P U' V'; have hrange : Set.range (j ⊗ₘ j).left = (P : Set (X₀ ⊗ X₀).left) := range_tensorHom j j hU hU
  have : IsOpenImmersion (j ⊗ₘ j).left := by change IsOpenImmersion (pullback.map _ _ _ _ j.left j.left (𝟙 _) (by rw [Category.comp_id, Over.w]) (by rw [Category.comp_id, Over.w])); infer_instance
  let su := IsOpenImmersion.lift e.source.ι (U'.ι ≫ (j ⊗ₘ j).left) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨s, _, hs⟩ := u.2; exact hs ▸ s.2)
  let tv := IsOpenImmersion.lift e.target.ι (V'.ι ≫ (j ⊗ₘ j).left) (by rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨t, _, ht⟩ := v.2; exact ht ▸ t.2)
  have hsu : su ≫ e.source.ι = U'.ι ≫ (j ⊗ₘ j).left := IsOpenImmersion.lift_fac ..; have htv : tv ≫ e.target.ι = V'.ι ≫ (j ⊗ₘ j).left := IsOpenImmersion.lift_fac ..
  let f := IsOpenImmersion.lift (V'.ι ≫ (j ⊗ₘ j).left) (su ≫ e.iso.hom ≫ e.target.ι) (restrictShear_range j hrange e)
  let g := IsOpenImmersion.lift (U'.ι ≫ (j ⊗ₘ j).left) (tv ≫ e.iso.inv ≫ e.source.ι) (restrictShear_range j hrange e.symm)
  have hf : f ≫ V'.ι ≫ (j ⊗ₘ j).left = su ≫ e.iso.hom ≫ e.target.ι := IsOpenImmersion.lift_fac ..; have hg : g ≫ U'.ι ≫ (j ⊗ₘ j).left = tv ≫ e.iso.inv ≫ e.source.ι := IsOpenImmersion.lift_fac ..
  exact ⟨⟨f, g,
    by rw [← cancel_mono (U'.ι ≫ (j ⊗ₘ j).left), Category.assoc, hg, ← Category.assoc f, show f ≫ tv = su ≫ e.iso.hom by rw [← cancel_mono e.target.ι, Category.assoc, htv, hf, Category.assoc], Category.assoc, Iso.hom_inv_id_assoc, hsu, Category.id_comp],
    by rw [← cancel_mono (V'.ι ≫ (j ⊗ₘ j).left), Category.assoc, hf, ← Category.assoc g, show g ≫ su = tv ≫ e.iso.inv by rw [← cancel_mono e.source.ι, Category.assoc, hsu, hg, Category.assoc], Category.assoc, Iso.inv_hom_id_assoc, htv, Category.id_comp]⟩, su, tv, hsu, htv, hf⟩

end Helpers
/-! ### 3. Main theorem: `exists_strictLawModelData` -/
section Main
variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
/-- Every abelian variety over the fraction field of a strictly Henselian DVR admits a smooth, separated, quasi-compact model with a strict `Spec R`-birational group law generically
compatible with `μ[A.toOver]` and fibrewise-dense `R`-sections (BLR §5.1 Prop. 2). -/
theorem exists_strictLawModelData (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Nonempty (StrictLawModelData R K A) := by
  obtain ⟨B⟩ := exists_biratModelData (R := R) (K := K) A; let X₀ := Over.mk (B.M.W ↘ Spec (.of R))
  have hGI₀ : GeometricallyIrreducible X₀.hom := geometricallyIrreducible_birat B
  have : Smooth X₀.hom := B.M.smooth; have : Surjective (X₀ ⊗ X₀).hom := by change Surjective (pullback.fst X₀.hom X₀.hom ≫ X₀.hom); infer_instance
  have : Smooth (prodFst X₀) := inferInstanceAs (Smooth (pullback.fst X₀.hom X₀.hom)); have : Smooth (prodSnd X₀) := inferInstanceAs (Smooth (pullback.snd X₀.hom X₀.hom))
  have : UniversallyOpen (prodFst X₀) := UniversallyOpen.of_flat _; have : UniversallyOpen (prodSnd X₀) := UniversallyOpen.of_flat _
  have : GeometricallyIrreducible (prodFst X₀) := inferInstanceAs (GeometricallyIrreducible (pullback.fst X₀.hom X₀.hom)); have : GeometricallyIrreducible (prodSnd X₀) := inferInstanceAs (GeometricallyIrreducible (pullback.snd X₀.hom X₀.hom))
  have : ∀ x, IrreducibleSpace ((prodFst X₀).fiber x) := fun _ ↦ inferInstance; have : ∀ x, IrreducibleSpace ((prodSnd X₀).fiber x) := fun _ ↦ inferInstance
  let ls := B.L.leftShear; let rs := B.L.rightShear
  let Dl := StrictBirationalGroupLaw.compSBirationalIso ls.symm (swapComp rs); let Dr := StrictBirationalGroupLaw.compSBirationalIso rs.symm (swapComp ls)
  obtain ⟨hDl_le, φDl, hDl_ι, hDl_sw, hDl_m⟩ := compSwap_spec B.L ls rs B.L.leftShear_le B.L.rightShear_le
  obtain ⟨hDr_le, φDr, hDr_ι, hDr_sw, hDr_m⟩ := compSwap_spec B.L rs ls B.L.rightShear_le B.L.leftShear_le
  have hsw_fst : (β_ X₀ X₀).hom.left ≫ prodFst X₀ = prodSnd X₀ := congrArg Over.Hom.left (braiding_hom_fst X₀ X₀)
  have hsw_snd : (β_ X₀ X₀).hom.left ≫ prodSnd X₀ = prodFst X₀ := congrArg Over.Hom.left (braiding_hom_snd X₀ X₀)
  have hDl_snd : Dl.iso.hom ≫ Dl.target.ι ≫ prodSnd X₀ = Dl.source.ι ≫ prodSnd X₀ := by rw [← Category.assoc, ← hDl_sw, Category.assoc, Category.assoc, Category.assoc, hsw_snd, B.L.rightShear_fst, reassoc_of% hDl_m, B.L.leftShear_inv_mul, Scheme.homOfLE_ι_assoc]
  have hDl_fst : Dl.iso.hom ≫ Dl.target.ι ≫ prodFst X₀ = (X₀ ⊗ X₀).left.homOfLE hDl_le ≫ ls.iso.inv ≫ ls.source.ι ≫ prodSnd X₀ := by rw [← Category.assoc, ← hDl_sw, Category.assoc, Category.assoc, Category.assoc, hsw_fst, B.L.rightShear_snd, ← Category.assoc, hDl_ι, Category.assoc, Category.assoc]
  have hDr_fst : Dr.iso.hom ≫ Dr.target.ι ≫ prodFst X₀ = Dr.source.ι ≫ prodFst X₀ := by rw [← Category.assoc, ← hDr_sw, Category.assoc, Category.assoc, Category.assoc, hsw_fst, B.L.leftShear_snd, reassoc_of% hDr_m, B.L.rightShear_inv_mul, Scheme.homOfLE_ι_assoc]
  have hDr_snd : Dr.iso.hom ≫ Dr.target.ι ≫ prodSnd X₀ = (X₀ ⊗ X₀).left.homOfLE hDr_le ≫ rs.iso.inv ≫ rs.source.ι ≫ prodFst X₀ := by rw [← Category.assoc, ← hDr_sw, Category.assoc, Category.assoc, Category.assoc, hsw_snd, B.L.leftShear_fst, ← Category.assoc, hDr_ι, Category.assoc, Category.assoc]
  let imPair (W : (X₀ ⊗ X₀).left.Opens) : X₀.left.Opens := ⟨prodFst X₀ '' (W : Set _), (prodFst X₀).isOpenMap _ W.isOpen⟩ ⊓ ⟨prodSnd X₀ '' (W : Set _), (prodSnd X₀).isOpenMap _ W.isOpen⟩
  have himPair_sd : ∀ W : (X₀ ⊗ X₀).left.Opens, IsSDense (X₀ ⊗ X₀).hom W → IsSDense X₀.hom (imPair W) := fun W hW ↦
    let step (p : (X₀ ⊗ X₀).left ⟶ X₀.left) (hp : p ≫ X₀.hom = (X₀ ⊗ X₀).hom) (hop : IsOpenMap p) : IsSDense X₀.hom ⟨p '' (W : Set _), hop _ W.isOpen⟩ :=
      isSDense_of_fiber_nonempty X₀.hom _ fun s ↦ by have := nonempty_fiber (X₀ ⊗ X₀).hom s; obtain ⟨y, hy⟩ := (hW s).nonempty; exact ⟨p ((X₀ ⊗ X₀).hom.fiberι s y), ⟨_, hy, rfl⟩, by rw [← Scheme.Hom.comp_apply, hp]; exact fiberι_mem _ s y⟩
    (step (prodFst X₀) (Over.w (fst X₀ X₀)) (prodFst X₀).isOpenMap).inf (step (prodSnd X₀) (Over.w (snd X₀ X₀)) (prodSnd X₀).isOpenMap)
  let X_open : B.M.W.Opens := imPair ls.source ⊓ imPair ls.target ⊓ imPair rs.source ⊓ imPair rs.target ⊓ imPair Dl.source ⊓ imPair Dr.source
  have hX_open_sd : IsSDense X₀.hom X_open := (((((himPair_sd _ ls.sDense_source).inf (himPair_sd _ ls.sDense_target)).inf (himPair_sd _ rs.sDense_source)).inf (himPair_sd _ rs.sDense_target)).inf (himPair_sd _ Dl.sDense_source)).inf (himPair_sd _ Dr.sDense_source)
  have hX_open_surj : Surjective (X_open.ι ≫ X₀.hom) := ⟨fun s ↦ by have := nonempty_fiber X₀.hom s; obtain ⟨y, hy⟩ := (hX_open_sd s).nonempty; exact ⟨⟨X₀.hom.fiberι s y, hy⟩, fiberι_mem X₀.hom s y⟩⟩
  have hX_open_ne : (X_open : Set B.M.W).Nonempty := let ⟨x, _⟩ := hX_open_surj.1 (closedPoint R); ⟨x.1, x.2⟩
  let M' := BiratAux.restrictOpenAny B.M X_open hX_open_ne; let X' : Over (Spec (.of R)) := Over.mk (X_open.ι ≫ X₀.hom)
  let j : X' ⟶ X₀ := Over.homMk X_open.ι rfl; let j₂ : X' ⊗ X' ⟶ X₀ ⊗ X₀ := j ⊗ₘ j; let j₃ : (X' ⊗ X') ⊗ X' ⟶ (X₀ ⊗ X₀) ⊗ X₀ := j₂ ⊗ₘ j
  have : Smooth X'.hom := M'.smooth; have : Surjective X'.hom := hX_open_surj; have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion X_open.ι); have : IsReduced X'.left := isReduced_of_isOpenImmersion X_open.ι
  have : GeometricallyIrreducible X'.hom := inferInstanceAs (GeometricallyIrreducible (X_open.ι ≫ X₀.hom)); have : IsSeparated X'.hom := MorphismProperty.comp_mem _ X_open.ι X₀.hom inferInstance B.separated_W
  have : QuasiCompact X'.hom := by have : IsNoetherian (Spec (.of R)) := inferInstance; have : CompactSpace B.M.W := QuasiCompact.compactSpace_of_compactSpace (B.M.W ↘ Spec (.of R)); have : NoetherianSpace B.M.W := @AlgebraicGeometry.IsNoetherian.noetherianSpace _ { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (B.M.W ↘ Spec (.of R)), toCompactSpace := inferInstance }; exact ⟨fun _ _ _ ↦ X_open.ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr (NoetherianSpace.isCompact _)⟩
  have : Smooth (prodFst X') := inferInstanceAs (Smooth (pullback.fst X'.hom X'.hom)); have : Smooth (prodSnd X') := inferInstanceAs (Smooth (pullback.snd X'.hom X'.hom))
  have : UniversallyOpen (prodFst X') := UniversallyOpen.of_flat _; have : UniversallyOpen (prodSnd X') := UniversallyOpen.of_flat _
  have : GeometricallyIrreducible (prodFst X') := inferInstanceAs (GeometricallyIrreducible (pullback.fst X'.hom X'.hom)); have : GeometricallyIrreducible (prodSnd X') := inferInstanceAs (GeometricallyIrreducible (pullback.snd X'.hom X'.hom))
  have : ∀ x : X'.left, IrreducibleSpace ((prodFst X').fiber x) := fun _ ↦ inferInstance; have : ∀ x : X'.left, IrreducibleSpace ((prodSnd X').fiber x) := fun _ ↦ inferInstance
  let P := prodOpens X₀ X_open X_open; have hj_range : Set.range j.left = (X_open : Set B.M.W) := Scheme.Opens.range_ι X_open
  have hj₂_range : Set.range j₂.left = (P : Set (X₀ ⊗ X₀).left) := range_tensorHom j j hj_range hj_range
  have hj₂_fst : j₂.left ≫ prodFst X₀ = prodFst X' ≫ j.left := congrArg Over.Hom.left (tensorHom_fst j j); have hj₂_snd : j₂.left ≫ prodSnd X₀ = prodSnd X' ≫ j.left := congrArg Over.Hom.left (tensorHom_snd j j)
  have : IsOpenImmersion j₂.left := by change IsOpenImmersion (pullback.map _ _ _ _ j.left j.left (𝟙 _) (by rw [Category.comp_id, Over.w]) (by rw [Category.comp_id, Over.w])); infer_instance
  let mulDom' : (X' ⊗ X').left.Opens := j₂.left ⁻¹ᵁ (B.L.mulDom.ι ''ᵁ (B.L.mulHom ⁻¹ᵁ X_open))
  let m₀ := IsOpenImmersion.lift B.L.mulDom.ι (mulDom'.ι ≫ j₂.left) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨m, _, hm⟩ := u.2; exact hm ▸ m.2)
  have hm₀_ι : m₀ ≫ B.L.mulDom.ι = mulDom'.ι ≫ j₂.left := IsOpenImmersion.lift_fac ..
  let mulHom' := IsOpenImmersion.lift X_open.ι (m₀ ≫ B.L.mulHom) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨m, hm, hm_eq⟩ := u.2; rw [Scheme.Hom.comp_apply, show m₀ u = m from B.L.mulDom.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hm₀_ι]; exact hm_eq.symm)]; exact hm)
  have hmul'_j : mulHom' ≫ j.left = m₀ ≫ B.L.mulHom := IsOpenImmersion.lift_fac ..
  have hmulOver' : mulHom' ≫ X'.hom = mulDom'.ι ≫ (X' ⊗ X').hom := by
    change mulHom' ≫ X_open.ι ≫ X₀.hom = _; rw [← Category.assoc, show mulHom' ≫ X_open.ι = m₀ ≫ B.L.mulHom from hmul'_j, Category.assoc, B.L.mulOver, ← Category.assoc, hm₀_ι, Category.assoc, Over.w j₂]
  obtain ⟨ls_iso', su_ls, tv_ls, hsu_ls, htv_ls, hf_ls⟩ := restrictShear j hj_range ls; obtain ⟨rs_iso', su_rs, tv_rs, hsu_rs, htv_rs, hf_rs⟩ := restrictShear j hj_range rs
  let lsU' := j₂.left ⁻¹ᵁ (ls.source.ι ''ᵁ ((ls.iso.hom ≫ ls.target.ι) ⁻¹ᵁ P)); let lsV' := j₂.left ⁻¹ᵁ (ls.target.ι ''ᵁ ((ls.iso.inv ≫ ls.source.ι) ⁻¹ᵁ P))
  let rsU' := j₂.left ⁻¹ᵁ (rs.source.ι ''ᵁ ((rs.iso.hom ≫ rs.target.ι) ⁻¹ᵁ P)); let rsV' := j₂.left ⁻¹ᵁ (rs.target.ι ''ᵁ ((rs.iso.inv ≫ rs.source.ι) ⁻¹ᵁ P))
  have hlsU'_le : lsU' ≤ mulDom' := fun q ⟨s, hs, hsq⟩ ↦ by let s₀ : ls.source.toScheme := s; exact ⟨((X₀ ⊗ X₀).left.homOfLE B.L.leftShear_le) s₀, (by change B.L.mulHom _ ∈ X_open; rw [← Scheme.Hom.comp_apply, ← congrArg (· s₀) B.L.leftShear_snd]; exact hs.2), by change B.L.mulDom.ι _ = j₂.left q; rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hsq⟩
  have hrsU'_le : rsU' ≤ mulDom' := fun q ⟨s, hs, hsq⟩ ↦ by let s₀ : rs.source.toScheme := s; exact ⟨((X₀ ⊗ X₀).left.homOfLE B.L.rightShear_le) s₀, (by change B.L.mulHom _ ∈ X_open; rw [← Scheme.Hom.comp_apply, ← congrArg (· s₀) B.L.rightShear_fst]; exact hs.1), by change B.L.mulDom.ι _ = j₂.left q; rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hsq⟩
  have hP_fib : ∀ x : X'.left, ∃ b ∈ P, prodFst X₀ b = X_open.ι x ∧ prodSnd X₀ b = X_open.ι x := fun x ↦
    let δ : X'.left ⟶ (X' ⊗ X').left := (lift (𝟙 X') (𝟙 X')).left
    ⟨j₂.left (δ x), hj₂_range.subset ⟨δ x, rfl⟩,
      show (δ ≫ j₂.left ≫ prodFst X₀) x = j.left x by rw [hj₂_fst, ← Category.assoc, show δ ≫ prodFst X' = 𝟙 X'.left from congrArg Over.Hom.left (lift_fst (𝟙 X') (𝟙 X')), Category.id_comp],
      show (δ ≫ j₂.left ≫ prodSnd X₀) x = j.left x by rw [hj₂_snd, ← Category.assoc, show δ ≫ prodSnd X' = 𝟙 X'.left from congrArg Over.Hom.left (lift_snd (𝟙 X') (𝟙 X')), Category.id_comp]⟩
  have hFb₁ : ∀ x : X'.left, ∃ b ∈ P, prodFst X₀ b = X_open.ι x := fun x ↦ let ⟨b, hb, h1, _⟩ := hP_fib x; ⟨b, hb, h1⟩; have hFb₂ : ∀ x : X'.left, ∃ b ∈ P, prodSnd X₀ b = X_open.ι x := fun x ↦ let ⟨b, hb, _, h2⟩ := hP_fib x; ⟨b, hb, h2⟩
  have hShearSD : ∀ {p₀ : (X₀ ⊗ X₀).left ⟶ X₀.left} {p' : (X' ⊗ X').left ⟶ X'.left} [∀ x, IrreducibleSpace (p₀.fiber x)] [∀ x, IrreducibleSpace (p'.fiber x)],
      j₂.left ≫ p₀ = p' ≫ j.left → ∀ (e₁ e₂ : SBirationalIso (X₀ ⊗ X₀) (X₀ ⊗ X₀)), e₂.iso.hom ≫ e₂.target.ι ≫ p₀ = e₂.source.ι ≫ p₀ →
      (∀ x : X'.left, ∃ a ∈ e₁.source, p₀ a = X_open.ι x) → (∀ x : X'.left, ∃ a ∈ e₂.source, p₀ a = X_open.ι x) → (∀ x : X'.left, ∃ b ∈ P, p₀ b = X_open.ι x) →
      (∀ (c : (X₀ ⊗ X₀).left) (hc₁ : c ∈ e₁.source) (hc₂ : c ∈ e₂.source), c ∈ P → (e₂.iso.hom ≫ e₂.target.ι) ⟨c, hc₂⟩ ∈ P → (e₁.iso.hom ≫ e₁.target.ι) ⟨c, hc₁⟩ ∈ P) →
      IsSDense p' (j₂.left ⁻¹ᵁ (e₁.source.ι ''ᵁ ((e₁.iso.hom ≫ e₁.target.ι) ⁻¹ᵁ P))) := fun {p₀ p'} _ _ hp e₁ e₂ he₂p hIm₁ hIm₂ hFb hmem ↦
    isSDense_of_fiber_nonempty p' _ fun x ↦ by
      obtain ⟨b, hbP, hbf⟩ := hFb x; obtain ⟨a₁, ha₁, haf₁⟩ := exists_mem_fiber_inter p₀ (X_open.ι x) (hIm₂ x) ⟨b, hbP, hbf⟩; obtain ⟨a, ha, haf⟩ := exists_mem_fiber_inter p₀ (X_open.ι x) ⟨a₁, ha₁, haf₁⟩ (hIm₁ x)
      obtain ⟨c, ⟨hc₂, hcP, hc₁⟩, hcf, hcim⟩ := exists_mem_fiber_inter_target p₀ (X_open.ι x) e₂ he₂p (P ⊓ e₁.source) P ⟨a, ⟨ha.1.1, ha.1.2, ha.2⟩, haf⟩ ⟨b, hbP, hbf⟩
      obtain ⟨c', hc'⟩ : c ∈ Set.range j₂.left := hj₂_range.symm ▸ hcP
      exact ⟨c', ⟨⟨c, hc₁⟩, hmem c hc₁ hc₂ hcP hcim, hc'.symm⟩, X_open.ι.isOpenEmbedding.injective (by change (p' ≫ j.left) c' = X_open.ι x; rw [← hp, Scheme.Hom.comp_apply, hc', hcf])⟩
  have hCrossMem : ∀ {p₀ q₀ : (X₀ ⊗ X₀).left ⟶ X₀.left} {e₁ e₂ : SBirationalIso (X₀ ⊗ X₀) (X₀ ⊗ X₀)}, e₁.iso.hom ≫ e₁.target.ι ≫ q₀ = e₁.source.ι ≫ q₀ →
      (∀ {c₁ : e₁.source.toScheme} {c₂ : e₂.source.toScheme}, e₁.source.ι c₁ = e₂.source.ι c₂ → p₀ ((e₁.iso.hom ≫ e₁.target.ι) c₁) = q₀ ((e₂.iso.hom ≫ e₂.target.ι) c₂)) →
      (∀ z, q₀ z ∈ X_open → p₀ z ∈ X_open → z ∈ P) → (∀ z ∈ P, q₀ z ∈ X_open) →
      ∀ c (hc₁ : c ∈ e₁.source) (hc₂ : c ∈ e₂.source), c ∈ P → (e₂.iso.hom ≫ e₂.target.ι) ⟨c, hc₂⟩ ∈ P → (e₁.iso.hom ≫ e₁.target.ι) ⟨c, hc₁⟩ ∈ P :=
    fun {p₀ q₀ e₁ e₂} he₁q hmul hmk hqP c hc₁ hc₂ hcP hcim ↦ hmk _
      (by let c₁ : e₁.source.toScheme := ⟨c, hc₁⟩; change q₀ ((e₁.iso.hom ≫ e₁.target.ι) c₁) ∈ X_open; rw [← Scheme.Hom.comp_apply, Category.assoc, he₁q]; exact hqP c hcP)
      (hmul (c₁ := ⟨c, hc₁⟩) (c₂ := ⟨c, hc₂⟩) rfl ▸ hqP _ hcim)
  have hls_rs_eq : ∀ {c₁ : ls.source.toScheme} {c₂ : rs.source.toScheme}, ls.source.ι c₁ = rs.source.ι c₂ → prodSnd X₀ ((ls.iso.hom ≫ ls.target.ι) c₁) = prodFst X₀ ((rs.iso.hom ≫ rs.target.ι) c₂) := fun {c₁ c₂} h ↦
    have hm : (X₀ ⊗ X₀).left.homOfLE B.L.leftShear_le c₁ = (X₀ ⊗ X₀).left.homOfLE B.L.rightShear_le c₂ := B.L.mulDom.ι.isOpenEmbedding.injective (by change ((X₀ ⊗ X₀).left.homOfLE _ ≫ B.L.mulDom.ι) c₁ = ((X₀ ⊗ X₀).left.homOfLE _ ≫ B.L.mulDom.ι) c₂; rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]; exact h)
    (congrArg (· c₁) B.L.leftShear_snd).trans ((congrArg B.L.mulHom hm).trans (congrArg (· c₂) B.L.rightShear_fst).symm)
  have hls_inv_fst : ls.symm.iso.hom ≫ ls.symm.target.ι ≫ prodFst X₀ = ls.symm.source.ι ≫ prodFst X₀ := by change ls.iso.inv ≫ ls.source.ι ≫ prodFst X₀ = ls.target.ι ≫ prodFst X₀; rw [← B.L.leftShear_fst, Iso.inv_hom_id_assoc]
  have hrs_inv_snd : rs.symm.iso.hom ≫ rs.symm.target.ι ≫ prodSnd X₀ = rs.symm.source.ι ≫ prodSnd X₀ := by change rs.iso.inv ≫ rs.source.ι ≫ prodSnd X₀ = rs.target.ι ≫ prodSnd X₀; rw [← B.L.rightShear_snd, Iso.inv_hom_id_assoc]
  have h_lsU_L : IsLeftXDense X' lsU' := hShearSD hj₂_fst ls ls B.L.leftShear_fst (fun x ↦ x.2.1.1.1.1.1.1) (fun x ↦ x.2.1.1.1.1.1.1) hFb₁ fun _ _ _ _ h ↦ h
  have h_lsV_L : IsLeftXDense X' lsV' := hShearSD hj₂_fst ls.symm ls.symm hls_inv_fst (fun x ↦ x.2.1.1.1.1.2.1) (fun x ↦ x.2.1.1.1.1.2.1) hFb₁ fun _ _ _ _ h ↦ h
  have h_rsU_R : IsRightXDense X' rsU' := hShearSD hj₂_snd rs rs B.L.rightShear_snd (fun x ↦ x.2.1.1.1.2.2) (fun x ↦ x.2.1.1.1.2.2) hFb₂ fun _ _ _ _ h ↦ h
  have h_rsV_R : IsRightXDense X' rsV' := hShearSD hj₂_snd rs.symm rs.symm hrs_inv_snd (fun x ↦ x.2.1.1.2.2) (fun x ↦ x.2.1.1.2.2) hFb₂ fun _ _ _ _ h ↦ h
  have h_lsU_R : IsRightXDense X' lsU' := hShearSD hj₂_snd ls rs B.L.rightShear_snd (fun x ↦ x.2.1.1.1.1.1.2) (fun x ↦ x.2.1.1.1.2.2) hFb₂ (hCrossMem B.L.leftShear_fst (fun h ↦ hls_rs_eq h) (fun _ h1 h2 ↦ ⟨h1, h2⟩) fun _ h ↦ h.1)
  have h_rsU_L : IsLeftXDense X' rsU' := hShearSD hj₂_fst rs ls B.L.leftShear_fst (fun x ↦ x.2.1.1.1.2.1) (fun x ↦ x.2.1.1.1.1.1.1) hFb₁ (hCrossMem B.L.rightShear_snd (fun h ↦ (hls_rs_eq h.symm).symm) (fun _ h1 h2 ↦ ⟨h2, h1⟩) fun _ h ↦ h.2)
  have h_lsV_R : IsRightXDense X' lsV' := hShearSD hj₂_snd ls.symm Dl hDl_snd (fun x ↦ x.2.1.1.1.1.2.2) (fun x ↦ x.2.1.2.2) hFb₂ (hCrossMem hls_inv_fst (fun {c₁ c₂} h ↦ by have hc : c₁ = (X₀ ⊗ X₀).left.homOfLE hDl_le c₂ := ls.target.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact h); rw [hc]; exact (congrArg (· c₂) hDl_fst).symm) (fun _ h1 h2 ↦ ⟨h1, h2⟩) fun _ h ↦ h.1)
  have h_rsV_L : IsLeftXDense X' rsV' := hShearSD hj₂_fst rs.symm Dr hDr_fst (fun x ↦ x.2.1.1.2.1) (fun x ↦ x.2.2.1) hFb₁ (hCrossMem hrs_inv_snd (fun {c₁ c₂} h ↦ by have hc : c₁ = (X₀ ⊗ X₀).left.homOfLE hDr_le c₂ := rs.target.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact h); rw [hc]; exact (congrArg (· c₂) hDr_snd).symm) (fun _ h1 h2 ↦ ⟨h2, h1⟩) fun _ h ↦ h.2)
  have hf_ls' : ls_iso'.hom ≫ lsV'.ι ≫ j₂.left = su_ls ≫ ls.iso.hom ≫ ls.target.ι := hf_ls; have hf_rs' : rs_iso'.hom ≫ rsV'.ι ≫ j₂.left = su_rs ≫ rs.iso.hom ≫ rs.target.ι := hf_rs
  have hsu_ls' : su_ls ≫ ls.source.ι = lsU'.ι ≫ j₂.left := hsu_ls; have hsu_rs' : su_rs ≫ rs.source.ι = rsU'.ι ≫ j₂.left := hsu_rs
  let ls' : SBirationalIso (X' ⊗ X') (X' ⊗ X') := { source := lsU', sDense_source := isSDense_of_isLeftXDense X' h_lsU_L, target := lsV', sDense_target := isSDense_of_isLeftXDense X' h_lsV_L, iso := ls_iso', over := by change ls_iso'.hom ≫ lsV'.ι ≫ (X' ⊗ X').hom = _; rw [← Over.w j₂, ← Category.assoc lsV'.ι, ← Category.assoc ls_iso'.hom, hf_ls', Category.assoc, Category.assoc, ls.over, ← Category.assoc, hsu_ls', Category.assoc] }
  let rs' : SBirationalIso (X' ⊗ X') (X' ⊗ X') := { source := rsU', sDense_source := isSDense_of_isLeftXDense X' h_rsU_L, target := rsV', sDense_target := isSDense_of_isLeftXDense X' h_rsV_L, iso := rs_iso', over := by change rs_iso'.hom ≫ rsV'.ι ≫ (X' ⊗ X').hom = _; rw [← Over.w j₂, ← Category.assoc rsV'.ι, ← Category.assoc rs_iso'.hom, hf_rs', Category.assoc, Category.assoc, rs.over, ← Category.assoc, hsu_rs', Category.assoc] }
  have hls'_fst : ls'.iso.hom ≫ ls'.target.ι ≫ prodFst X' = ls'.source.ι ≫ prodFst X' := by rw [← cancel_mono j.left, Category.assoc, Category.assoc, Category.assoc, ← hj₂_fst, ← Category.assoc ls'.target.ι, ← Category.assoc ls'.iso.hom, hf_ls', Category.assoc, Category.assoc, B.L.leftShear_fst, ← Category.assoc, hsu_ls', Category.assoc]
  have hls'_snd : ls'.iso.hom ≫ ls'.target.ι ≫ prodSnd X' = (X' ⊗ X').left.homOfLE hlsU'_le ≫ mulHom' := by rw [← cancel_mono j.left, Category.assoc, Category.assoc, Category.assoc, ← hj₂_snd, ← Category.assoc ls'.target.ι, ← Category.assoc ls'.iso.hom, hf_ls', Category.assoc, Category.assoc, B.L.leftShear_snd, ← Category.assoc, show su_ls ≫ (X₀ ⊗ X₀).left.homOfLE B.L.leftShear_le = (X' ⊗ X').left.homOfLE hlsU'_le ≫ m₀ by rw [← cancel_mono B.L.mulDom.ι, Category.assoc, Scheme.homOfLE_ι, hsu_ls', Category.assoc, hm₀_ι, Scheme.homOfLE_ι_assoc], Category.assoc, hmul'_j]
  have hrs'_fst : rs'.iso.hom ≫ rs'.target.ι ≫ prodFst X' = (X' ⊗ X').left.homOfLE hrsU'_le ≫ mulHom' := by rw [← cancel_mono j.left, Category.assoc, Category.assoc, Category.assoc, ← hj₂_fst, ← Category.assoc rs'.target.ι, ← Category.assoc rs'.iso.hom, hf_rs', Category.assoc, Category.assoc, B.L.rightShear_fst, ← Category.assoc, show su_rs ≫ (X₀ ⊗ X₀).left.homOfLE B.L.rightShear_le = (X' ⊗ X').left.homOfLE hrsU'_le ≫ m₀ by rw [← cancel_mono B.L.mulDom.ι, Category.assoc, Scheme.homOfLE_ι, hsu_rs', Category.assoc, hm₀_ι, Scheme.homOfLE_ι_assoc], Category.assoc, hmul'_j]
  have hrs'_snd : rs'.iso.hom ≫ rs'.target.ι ≫ prodSnd X' = rs'.source.ι ≫ prodSnd X' := by rw [← cancel_mono j.left, Category.assoc, Category.assoc, Category.assoc, ← hj₂_snd, ← Category.assoc rs'.target.ι, ← Category.assoc rs'.iso.hom, hf_rs', Category.assoc, Category.assoc, B.L.rightShear_snd, ← Category.assoc, hsu_rs', Category.assoc]
  let T₀ := (X₀ ⊗ X₀) ⊗ X₀; let T' := (X' ⊗ X') ⊗ X'
  let p12₀ := (fst (X₀ ⊗ X₀) X₀).left; let p3₀ := (snd (X₀ ⊗ X₀) X₀).left; let p1₀ := (α_ X₀ X₀ X₀).hom.left ≫ (fst X₀ (X₀ ⊗ X₀)).left; let p23₀ := (α_ X₀ X₀ X₀).hom.left ≫ (snd X₀ (X₀ ⊗ X₀)).left
  let p12' := (fst (X' ⊗ X') X').left; let p3' := (snd (X' ⊗ X') X').left; let p1' := (α_ X' X' X').hom.left ≫ (fst X' (X' ⊗ X')).left; let p23' := (α_ X' X' X').hom.left ≫ (snd X' (X' ⊗ X')).left
  let P₃ : T₀.left.Opens := p12₀ ⁻¹ᵁ P ⊓ p3₀ ⁻¹ᵁ X_open; have hj₃_range : Set.range j₃.left = (P₃ : Set T₀.left) := range_tensorHom j₂ j hj₂_range hj_range
  have hp12₀ : p12₀ ≫ (X₀ ⊗ X₀).hom = T₀.hom := Over.w (fst (X₀ ⊗ X₀) X₀); have hp3₀ : p3₀ ≫ X₀.hom = T₀.hom := Over.w (snd (X₀ ⊗ X₀) X₀); have hp23₀ : p23₀ ≫ (X₀ ⊗ X₀).hom = T₀.hom := Over.w ((α_ X₀ X₀ X₀).hom ≫ snd X₀ (X₀ ⊗ X₀))
  have : Smooth (X₀ ⊗ X₀).hom := by change Smooth (pullback.fst X₀.hom X₀.hom ≫ X₀.hom); infer_instance
  have : Smooth p12₀ := inferInstanceAs (Smooth (pullback.fst (X₀ ⊗ X₀).hom X₀.hom)); have : Smooth p3₀ := inferInstanceAs (Smooth (pullback.snd (X₀ ⊗ X₀).hom X₀.hom))
  have : Smooth p23₀ := by have : IsIso (α_ X₀ X₀ X₀).hom.left := ((Over.forget _).mapIso (α_ X₀ X₀ X₀)).isIso_hom; have : Smooth (snd X₀ (X₀ ⊗ X₀)).left := inferInstanceAs (Smooth (pullback.snd X₀.hom (X₀ ⊗ X₀).hom)); exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : UniversallyOpen p12₀ := UniversallyOpen.of_flat _; have : UniversallyOpen p3₀ := UniversallyOpen.of_flat _; have : UniversallyOpen p23₀ := UniversallyOpen.of_flat _
  let mulX' : (X₀ ⊗ X₀).left.Opens := ls.source.ι ''ᵁ ((ls.iso.hom ≫ ls.target.ι ≫ prodSnd X₀) ⁻¹ᵁ X_open)
  have hmulX'_sd : IsSDense (X₀ ⊗ X₀).hom mulX' := by have : UniversallyOpen (ls.iso.hom ≫ ls.target.ι ≫ prodSnd X₀) := MorphismProperty.comp_mem _ _ _ inferInstance (MorphismProperty.comp_mem _ _ _ inferInstance inferInstance); exact ls.sDense_source.image_of_isSDense (hX_open_sd.preimage_of_universallyOpen (by rw [Category.assoc, Category.assoc, Over.w (snd X₀ X₀), ls.over]))
  let W₁ := p12₀ ⁻¹ᵁ ls.source; let W₁' := p12₀ ⁻¹ᵁ ls.target; have hls_inv_over : ls.iso.inv ≫ ls.source.ι ≫ (X₀ ⊗ X₀).hom = ls.target.ι ≫ (X₀ ⊗ X₀).hom := ls.symm.over
  let φ₁_T : W₁.toScheme ⟶ T₀.left := pullback.lift ((p12₀ ∣_ ls.source) ≫ ls.iso.hom ≫ ls.target.ι) (W₁.ι ≫ p3₀) (by rw [Category.assoc, Category.assoc, ls.over, morphismRestrict_ι_assoc, hp12₀, Category.assoc, hp3₀])
  let φ₁i_T : W₁'.toScheme ⟶ T₀.left := pullback.lift ((p12₀ ∣_ ls.target) ≫ ls.iso.inv ≫ ls.source.ι) (W₁'.ι ≫ p3₀) (by rw [Category.assoc, Category.assoc, hls_inv_over, morphismRestrict_ι_assoc, hp12₀, Category.assoc, hp3₀])
  let φ₁ := IsOpenImmersion.lift W₁'.ι φ₁_T (by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; change p12₀ (φ₁_T w) ∈ ls.target; rw [← Scheme.Hom.comp_apply, show φ₁_T ≫ p12₀ = _ from pullback.lift_fst .., Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact (ls.iso.hom _).2)
  let φ₁i := IsOpenImmersion.lift W₁.ι φ₁i_T (by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; change p12₀ (φ₁i_T w) ∈ ls.source; rw [← Scheme.Hom.comp_apply, show φ₁i_T ≫ p12₀ = _ from pullback.lift_fst .., Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact (ls.iso.inv _).2)
  have hφ₁_ι : φ₁ ≫ W₁'.ι = φ₁_T := IsOpenImmersion.lift_fac ..; have hφ₁i_ι : φ₁i ≫ W₁.ι = φ₁i_T := IsOpenImmersion.lift_fac ..
  have : IsIso φ₁ := ⟨⟨φ₁i,
    by
      rw [← cancel_mono W₁.ι, Category.assoc, hφ₁i_ι, Category.id_comp]; apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, show φ₁ ≫ (p12₀ ∣_ ls.target) = (p12₀ ∣_ ls.source) ≫ ls.iso.hom by rw [← cancel_mono ls.target.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hφ₁_ι, show φ₁_T ≫ p12₀ = _ from pullback.lift_fst .., Category.assoc], Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]; rfl
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hφ₁_ι]; exact pullback.lift_snd ..,
    by
      rw [← cancel_mono W₁'.ι, Category.assoc, hφ₁_ι, Category.id_comp]; apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, show φ₁i ≫ (p12₀ ∣_ ls.source) = (p12₀ ∣_ ls.target) ≫ ls.iso.inv by rw [← cancel_mono ls.source.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hφ₁i_ι, show φ₁i_T ≫ p12₀ = _ from pullback.lift_fst .., Category.assoc], Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι]; rfl
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hφ₁i_ι]; exact pullback.lift_snd ..⟩⟩
  let g₁ : W₁.toScheme ⟶ (X₀ ⊗ X₀).left := φ₁ ≫ W₁'.ι ≫ p23₀; have hp23_fst : p23₀ ≫ prodFst X₀ = p12₀ ≫ prodSnd X₀ := congrArg Over.Hom.left (associator_hom_snd_fst X₀ X₀ X₀); have hp23_snd : p23₀ ≫ prodSnd X₀ = p3₀ := congrArg Over.Hom.left (associator_hom_snd_snd X₀ X₀ X₀)
  have hg₁_over : g₁ ≫ (X₀ ⊗ X₀).hom = W₁.ι ≫ T₀.hom := by change φ₁ ≫ W₁'.ι ≫ p23₀ ≫ (X₀ ⊗ X₀).hom = _; rw [hp23₀, ← Category.assoc φ₁, hφ₁_ι, ← hp3₀, ← Category.assoc φ₁_T, show φ₁_T ≫ p3₀ = W₁.ι ≫ p3₀ from pullback.lift_snd .., Category.assoc, hp3₀]
  have hg₁_fst : g₁ ≫ prodFst X₀ = (p12₀ ∣_ ls.source) ≫ (X₀ ⊗ X₀).left.homOfLE B.L.leftShear_le ≫ B.L.mulHom := by change φ₁ ≫ W₁'.ι ≫ p23₀ ≫ prodFst X₀ = _; rw [hp23_fst, ← Category.assoc φ₁, hφ₁_ι, ← Category.assoc φ₁_T, show φ₁_T ≫ p12₀ = _ from pullback.lift_fst .., Category.assoc, Category.assoc, B.L.leftShear_snd]
  have hg₁_snd : g₁ ≫ prodSnd X₀ = W₁.ι ≫ p3₀ := by change φ₁ ≫ W₁'.ι ≫ p23₀ ≫ prodSnd X₀ = _; rw [hp23_snd, ← Category.assoc φ₁, hφ₁_ι]; exact pullback.lift_snd ..
  have : UniversallyOpen g₁ := MorphismProperty.comp_mem _ _ _ inferInstance (MorphismProperty.comp_mem _ _ _ inferInstance inferInstance)
  let Ω₃ : T₀.left.Opens := B.L.assocDom ⊓ P₃ ⊓ (p12₀ ⁻¹ᵁ mulX') ⊓ (p23₀ ⁻¹ᵁ mulX') ⊓ (W₁.ι ''ᵁ (g₁ ⁻¹ᵁ mulX'))
  have hΩ₃_sd : IsSDense T₀.hom Ω₃ := (((B.L.sDense_assocDom.inf (((isSDense_prodOpens X₀ hX_open_sd hX_open_sd).preimage_of_universallyOpen hp12₀).inf (hX_open_sd.preimage_of_universallyOpen hp3₀))).inf (hmulX'_sd.preimage_of_universallyOpen hp12₀)).inf (hmulX'_sd.preimage_of_universallyOpen hp23₀)).inf ((ls.sDense_source.preimage_of_universallyOpen hp12₀).image_of_isSDense (hmulX'_sd.preimage_of_universallyOpen hg₁_over))
  let assocDom' : T'.left.Opens := j₃.left ⁻¹ᵁ Ω₃
  have hGI₂₀ : GeometricallyIrreducible (X₀ ⊗ X₀).hom := by change GeometricallyIrreducible (prodFst X₀ ≫ X₀.hom); exact GeometricallyIrreducible.comp _ _
  have : GeometricallyIrreducible p12₀ := inferInstanceAs (GeometricallyIrreducible (pullback.fst (X₀ ⊗ X₀).hom X₀.hom)); have : GeometricallyIrreducible T₀.hom := by change GeometricallyIrreducible (p12₀ ≫ (X₀ ⊗ X₀).hom); exact GeometricallyIrreducible.comp _ _
  have : Surjective T₀.hom := inferInstance
  have : Smooth (X' ⊗ X').hom := by change Smooth (prodFst X' ≫ X'.hom); infer_instance
  have : UniversallyOpen (X' ⊗ X').hom := UniversallyOpen.of_flat _
  have hGI₂' : GeometricallyIrreducible (X' ⊗ X').hom := by change GeometricallyIrreducible (prodFst X' ≫ X'.hom); exact GeometricallyIrreducible.comp _ _
  have : Smooth p12' := inferInstanceAs (Smooth (pullback.fst (X' ⊗ X').hom X'.hom)); have : UniversallyOpen p12' := UniversallyOpen.of_flat _
  have : GeometricallyIrreducible p12' := inferInstanceAs (GeometricallyIrreducible (pullback.fst (X' ⊗ X').hom X'.hom)); have : GeometricallyIrreducible T'.hom := by change GeometricallyIrreducible (p12' ≫ (X' ⊗ X').hom); exact GeometricallyIrreducible.comp _ _
  have : ∀ s : Spec (.of R), IrreducibleSpace (T'.hom.fiber s) := fun _ ↦ inferInstance
  have h_assoc_sd : IsSDense T'.hom assocDom' := isSDense_of_fiber_nonempty T'.hom _ fun s ↦ by
    have := nonempty_fiber T₀.hom s; obtain ⟨y, hy⟩ := (hΩ₃_sd s).nonempty; obtain ⟨q', hq'⟩ : T₀.hom.fiberι s y ∈ Set.range j₃.left := hj₃_range.symm ▸ hy.1.1.1.2
    exact ⟨q', (by change j₃.left q' ∈ Ω₃; rw [hq']; exact hy), by rw [← Over.w j₃, Scheme.Hom.comp_apply, hq']; exact fiberι_mem T₀.hom s y⟩
  have hmulX'_in : ∀ z ∈ mulX', ∃ m : B.L.mulDom.toScheme, B.L.mulHom m ∈ X_open ∧ B.L.mulDom.ι m = z := fun z ⟨s, hs, hsz⟩ ↦
    let s₀ : ls.source.toScheme := s; ⟨((X₀ ⊗ X₀).left.homOfLE B.L.leftShear_le) s₀, (by rw [← Scheme.Hom.comp_apply, ← congrArg (· s₀) B.L.leftShear_snd]; exact hs), by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hsz⟩
  have hj₃_p12 : j₃.left ≫ p12₀ = p12' ≫ j₂.left := congrArg Over.Hom.left (tensorHom_fst j₂ j); have hj₃_p3 : j₃.left ≫ p3₀ = p3' ≫ j.left := congrArg Over.Hom.left (tensorHom_snd j₂ j)
  have hα_nat : j₃.left ≫ (α_ X₀ X₀ X₀).hom.left = (α_ X' X' X').hom.left ≫ (j ⊗ₘ j₂).left := congrArg Over.Hom.left (associator_naturality j j j)
  have hj₃_p1 : j₃.left ≫ p1₀ = p1' ≫ j.left := by rw [show p1₀ = (α_ X₀ X₀ X₀).hom.left ≫ (fst X₀ (X₀ ⊗ X₀)).left from rfl, reassoc_of% hα_nat, show (j ⊗ₘ j₂).left ≫ (fst X₀ (X₀ ⊗ X₀)).left = (fst X' (X' ⊗ X')).left ≫ j.left from congrArg Over.Hom.left (tensorHom_fst j j₂), Category.assoc]
  have hj₃_p23 : j₃.left ≫ p23₀ = p23' ≫ j₂.left := by rw [show p23₀ = (α_ X₀ X₀ X₀).hom.left ≫ (snd X₀ (X₀ ⊗ X₀)).left from rfl, reassoc_of% hα_nat, show (j ⊗ₘ j₂).left ≫ (snd X₀ (X₀ ⊗ X₀)).left = (snd X' (X' ⊗ X')).left ≫ j₂.left from congrArg Over.Hom.left (tensorHom_snd j j₂), Category.assoc]
  have hA_L' : Set.range (assocDom'.ι ≫ p12') ⊆ Set.range mulDom'.ι := by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨m, hm, hmq⟩ := hmulX'_in _ w.2.1.1.2; exact ⟨m, hm, hmq.trans (by rw [← Scheme.Hom.comp_apply, hj₃_p12]; rfl)⟩
  have hA_R' : Set.range (assocDom'.ι ≫ p23') ⊆ Set.range mulDom'.ι := by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨m, hm, hmq⟩ := hmulX'_in _ w.2.1.2; exact ⟨m, hm, hmq.trans (by rw [← Scheme.Hom.comp_apply, hj₃_p23]; rfl)⟩
  let a₀ := IsOpenImmersion.lift B.L.assocDom.ι (assocDom'.ι ≫ j₃.left) (by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact w.2.1.1.1.1); have ha₀_ι : a₀ ≫ B.L.assocDom.ι = assocDom'.ι ≫ j₃.left := IsOpenImmersion.lift_fac ..
  let lL' := IsOpenImmersion.lift mulDom'.ι (assocDom'.ι ≫ p12') hA_L'; let lR' := IsOpenImmersion.lift mulDom'.ι (assocDom'.ι ≫ p23') hA_R'; let lL₀ := IsOpenImmersion.lift B.L.mulDom.ι (B.L.assocDom.ι ≫ p12₀) B.L.assocLeftIn; let lR₀ := IsOpenImmersion.lift B.L.mulDom.ι (B.L.assocDom.ι ≫ p23₀) B.L.assocRightIn
  let pbL' := pullback.lift (lL' ≫ mulHom') (assocDom'.ι ≫ p3') (by rw [Category.assoc, hmulOver', IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w, Category.assoc, Over.w])
  let pbR' := pullback.lift (assocDom'.ι ≫ p1') (lR' ≫ mulHom') (by symm; rw [Category.assoc, hmulOver', IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc, Over.w, Category.assoc, Over.w, Category.assoc, Over.w, Over.w])
  let pbL₀ := pullback.lift (lL₀ ≫ B.L.mulHom) (B.L.assocDom.ι ≫ p3₀) (by rw [Category.assoc, B.L.mulOver, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w, Category.assoc, Over.w])
  let pbR₀ := pullback.lift (B.L.assocDom.ι ≫ p1₀) (lR₀ ≫ B.L.mulHom) (by symm; rw [Category.assoc, B.L.mulOver, IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc, Over.w, Category.assoc, Over.w, Category.assoc, Over.w, Over.w])
  have hj₂_fst' : j₂.left ≫ pullback.fst X₀.hom X₀.hom = prodFst X' ≫ j.left := hj₂_fst; have hj₂_snd' : j₂.left ≫ pullback.snd X₀.hom X₀.hom = prodSnd X' ≫ j.left := hj₂_snd
  have hlL_eq : lL' ≫ m₀ = a₀ ≫ lL₀ := by rw [← cancel_mono B.L.mulDom.ι, Category.assoc, hm₀_ι, ← Category.assoc lL', IsOpenImmersion.lift_fac, Category.assoc a₀, IsOpenImmersion.lift_fac, ← Category.assoc a₀, ha₀_ι, Category.assoc, ← hj₃_p12, Category.assoc]
  have hlR_eq : lR' ≫ m₀ = a₀ ≫ lR₀ := by rw [← cancel_mono B.L.mulDom.ι, Category.assoc, hm₀_ι, ← Category.assoc lR', IsOpenImmersion.lift_fac, Category.assoc a₀, IsOpenImmersion.lift_fac, ← Category.assoc a₀, ha₀_ι, Category.assoc, ← hj₃_p23, Category.assoc]
  have hpbL_eq : pbL' ≫ j₂.left = a₀ ≫ pbL₀ := pullback.hom_ext
    (by rw [Category.assoc, hj₂_fst', ← Category.assoc pbL', show pbL' ≫ prodFst X' = lL' ≫ mulHom' from pullback.lift_fst .., Category.assoc, hmul'_j, ← Category.assoc lL', hlL_eq, Category.assoc, Category.assoc, show pbL₀ ≫ pullback.fst X₀.hom X₀.hom = lL₀ ≫ B.L.mulHom from pullback.lift_fst ..])
    (by rw [Category.assoc, hj₂_snd', ← Category.assoc pbL', show pbL' ≫ prodSnd X' = assocDom'.ι ≫ p3' from pullback.lift_snd .., Category.assoc, ← hj₃_p3, ← Category.assoc, ← ha₀_ι, Category.assoc, Category.assoc, show pbL₀ ≫ pullback.snd X₀.hom X₀.hom = B.L.assocDom.ι ≫ p3₀ from pullback.lift_snd ..])
  have hpbR_eq : pbR' ≫ j₂.left = a₀ ≫ pbR₀ := pullback.hom_ext
    (by rw [Category.assoc, hj₂_fst', ← Category.assoc pbR', show pbR' ≫ prodFst X' = assocDom'.ι ≫ p1' from pullback.lift_fst .., Category.assoc, ← hj₃_p1, ← Category.assoc, ← ha₀_ι, Category.assoc, Category.assoc, show pbR₀ ≫ pullback.fst X₀.hom X₀.hom = B.L.assocDom.ι ≫ p1₀ from pullback.lift_fst ..])
    (by rw [Category.assoc, hj₂_snd', ← Category.assoc pbR', show pbR' ≫ prodSnd X' = lR' ≫ mulHom' from pullback.lift_snd .., Category.assoc, hmul'_j, ← Category.assoc lR', hlR_eq, Category.assoc, Category.assoc, show pbR₀ ≫ pullback.snd X₀.hom X₀.hom = lR₀ ≫ B.L.mulHom from pullback.lift_snd ..])
  let rW : assocDom'.toScheme ⟶ W₁.toScheme := IsOpenImmersion.lift W₁.ι (assocDom'.ι ≫ j₃.left) (by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u₁, _, hwu₁⟩ := w.2.2; exact hwu₁ ▸ u₁.2); have hrW_ι : rW ≫ W₁.ι = assocDom'.ι ≫ j₃.left := IsOpenImmersion.lift_fac ..
  have hpb_g₁ : pbL' ≫ j₂.left = rW ≫ g₁ := by
    rw [hpbL_eq]; apply pullback.hom_ext
    · have ha_l : a₀ ≫ lL₀ = rW ≫ (p12₀ ∣_ ls.source) ≫ (X₀ ⊗ X₀).left.homOfLE B.L.leftShear_le := by rw [← cancel_mono B.L.mulDom.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc a₀, ha₀_ι, Category.assoc rW, Category.assoc (p12₀ ∣_ ls.source), Scheme.homOfLE_ι, morphismRestrict_ι, ← Category.assoc rW, hrW_ι]
      rw [Category.assoc, show pbL₀ ≫ pullback.fst X₀.hom X₀.hom = lL₀ ≫ B.L.mulHom from pullback.lift_fst .., Category.assoc, show g₁ ≫ pullback.fst X₀.hom X₀.hom = (p12₀ ∣_ ls.source) ≫ (X₀ ⊗ X₀).left.homOfLE B.L.leftShear_le ≫ B.L.mulHom from hg₁_fst, ← Category.assoc, ha_l, Category.assoc, Category.assoc]
    · rw [Category.assoc, show pbL₀ ≫ pullback.snd X₀.hom X₀.hom = B.L.assocDom.ι ≫ p3₀ from pullback.lift_snd .., Category.assoc, show g₁ ≫ pullback.snd X₀.hom X₀.hom = W₁.ι ≫ p3₀ from hg₁_snd, ← Category.assoc a₀, ha₀_ι, ← Category.assoc rW, hrW_ι]
  have hA_OL' : Set.range pbL' ⊆ Set.range mulDom'.ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u₁, hu₁, hwu₁⟩ := w.2.2
    have hrw : rW w = u₁ := W₁.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hrW_ι]; exact hwu₁.symm)
    obtain ⟨m, hm, hmq⟩ := hmulX'_in (g₁ u₁) hu₁; refine ⟨m, hm, ?_⟩; change B.L.mulDom.ι m = (pbL' ≫ j₂.left) w; rw [hmq, hpb_g₁, Scheme.Hom.comp_apply rW g₁ w, hrw]
  have hAssoc₀ : IsOpenImmersion.lift B.L.mulDom.ι pbL₀ B.L.assocOuterLeftIn ≫ B.L.mulHom = IsOpenImmersion.lift B.L.mulDom.ι pbR₀ B.L.assocOuterRightIn ≫ B.L.mulHom := B.L.assoc_eq
  have hA_OR' : Set.range pbR' ⊆ Set.range mulDom'.ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; have hm_in : pbR₀ (a₀ w) ∈ B.L.mulDom := by have := B.L.assocOuterRightIn ⟨a₀ w, rfl⟩; rwa [Scheme.Opens.range_ι] at this
    refine ⟨⟨_, hm_in⟩, ?_, (congrArg (· w) hpbR_eq).symm⟩
    have hOL_eq : IsOpenImmersion.lift B.L.mulDom.ι pbL₀ B.L.assocOuterLeftIn (a₀ w) = m₀ (IsOpenImmersion.lift mulDom'.ι pbL' hA_OL' w) :=
      B.L.mulDom.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, ← Scheme.Hom.comp_apply a₀ pbL₀, ← hpbL_eq, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply m₀ B.L.mulDom.ι, hm₀_ι, Scheme.Hom.comp_apply]; exact congrArg j₂.left (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]))
    have hOR_eq : IsOpenImmersion.lift B.L.mulDom.ι pbR₀ B.L.assocOuterRightIn (a₀ w) = ⟨pbR₀ (a₀ w), hm_in⟩ := B.L.mulDom.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]; rfl)
    have hLR : B.L.mulHom (IsOpenImmersion.lift B.L.mulDom.ι pbR₀ B.L.assocOuterRightIn (a₀ w)) = B.L.mulHom (IsOpenImmersion.lift B.L.mulDom.ι pbL₀ B.L.assocOuterLeftIn (a₀ w)) := (congrArg (· (a₀ w)) hAssoc₀).symm
    change B.L.mulHom ⟨pbR₀ (a₀ w), hm_in⟩ ∈ X_open; rw [← hOR_eq, hLR, hOL_eq, ← Scheme.Hom.comp_apply, ← hmul'_j, Scheme.Hom.comp_apply]; exact (mulHom' _).2
  have hAssoc' : IsOpenImmersion.lift mulDom'.ι pbL' hA_OL' ≫ mulHom' = IsOpenImmersion.lift mulDom'.ι pbR' hA_OR' ≫ mulHom' := by
    rw [← cancel_mono X_open.ι, Category.assoc, show mulHom' ≫ X_open.ι = m₀ ≫ B.L.mulHom from hmul'_j, Category.assoc, show mulHom' ≫ X_open.ι = m₀ ≫ B.L.mulHom from hmul'_j,
      ← Category.assoc _ m₀, show IsOpenImmersion.lift mulDom'.ι pbL' hA_OL' ≫ m₀ = a₀ ≫ IsOpenImmersion.lift B.L.mulDom.ι pbL₀ B.L.assocOuterLeftIn by rw [← cancel_mono B.L.mulDom.ι, Category.assoc, hm₀_ι, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, IsOpenImmersion.lift_fac, hpbL_eq],
      ← Category.assoc _ m₀, show IsOpenImmersion.lift mulDom'.ι pbR' hA_OR' ≫ m₀ = a₀ ≫ IsOpenImmersion.lift B.L.mulDom.ι pbR₀ B.L.assocOuterRightIn by rw [← cancel_mono B.L.mulDom.ι, Category.assoc, hm₀_ι, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, IsOpenImmersion.lift_fac, hpbR_eq],
      Category.assoc, Category.assoc, hAssoc₀]
  let L' : StrictBirationalGroupLaw X' := { mulDom := mulDom', sDense_mulDom := isSDense_of_isLeftXDense X' (h_lsU_L.mono hlsU'_le), mulHom := mulHom', mulOver := hmulOver', leftShear := ls', leftShear_le := hlsU'_le, leftShear_fst := hls'_fst, leftShear_snd := hls'_snd, rightShear := rs', rightShear_le := hrsU'_le, rightShear_fst := hrs'_fst, rightShear_snd := hrs'_snd, assocDom := assocDom', sDense_assocDom := h_assoc_sd, assocLeftIn := hA_L', assocRightIn := hA_R', assocOuterLeftIn := hA_OL', assocOuterRightIn := hA_OR', assoc_eq := hAssoc', leftXDense_mulDom := h_lsU_L.mono hlsU'_le, rightXDense_mulDom := h_lsU_R.mono hlsU'_le, leftXDense_leftShear_source := h_lsU_L, rightXDense_leftShear_source := h_lsU_R, leftXDense_leftShear_target := h_lsV_L, rightXDense_leftShear_target := h_lsV_R, leftXDense_rightShear_source := h_rsU_L, rightXDense_rightShear_source := h_rsU_R, leftXDense_rightShear_target := h_rsV_L, rightXDense_rightShear_target := h_rsV_R }
  have hDense' : HasFiberwiseDenseSections X' := fun s U hU ↦ by have : IrreducibleSpace (TauCeti.genericFiber R K X'.hom).left := GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ (.of_hasPullback X'.hom (Spec.algebraMap R K)); obtain ⟨a, ha1, ha2⟩ := exists_section_mem_open_of_smooth_of_isStrictlyHenselianDVR (K := K) X'.hom (hX_open_surj.1 (closedPoint R)) s U hU; exact ⟨⟨a, ha1⟩, ha2⟩
  let gIso' : (Over.pullback (Spec.algebraMap R K)).obj X' ≅ Over.mk (M'.U.ι ≫ A.toOver.hom) := M'.genericIso
  have hIrr' : IrreducibleSpace (TauCeti.specialFiber R X'.hom).left := GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ (TauCeti.isPullback_specialFiber R X'.hom)
  refine ⟨{ C := B.C, ω := B.ω, n₀ := B.n₀, M := M', separated_X := (inferInstance : IsSeparated X'.hom), quasiCompact_X := (inferInstance : QuasiCompact X'.hom), reduced_X := (inferInstance : IsReduced X'.left), surjective_X := hX_open_surj, irreducible_specialFiber := hIrr', L := L', hDense := hDense', mul_compat := ?_, diffFormOrder_C_ge := B.diffFormOrder_C_ge, diffFormOrder_M_eq := fun y hy ↦ ?_ }⟩; swap
  · have hy' : IsGenericPointOfSpecialFiber (B.M.W ↘ Spec (.of R)) (X_open.ι y) := ⟨hy.1, fun z hz hfz ↦ by
      obtain ⟨z', rfl⟩ : z ∈ Set.range X_open.ι := by rw [Scheme.Opens.range_ι]; exact hz.mem_open X_open.isOpen y.2
      rw [hy.2 z' (X_open.ι.isOpenEmbedding.isInducing.specializes_iff.mp hz) hfz]⟩
    exact (BiratAux.diffFormOrder_restrictOpenAny B.M B.ω X_open hX_open_ne hy hy').trans (B.diffFormOrder_M_eq _ hy')
  let F := Over.pullback (Spec.algebraMap R K)
  change F.map (Over.homMk mulHom' hmulOver' : Over.mk (mulDom'.ι ≫ (X' ⊗ X').hom) ⟶ X') ≫ gIso'.hom ≫ Over.homMk M'.U.ι rfl = (F.map (Over.homMk (mulDom'.ι ≫ prodFst X') (by rw [Category.assoc, Over.w]; rfl) : Over.mk (mulDom'.ι ≫ (X' ⊗ X').hom) ⟶ X') ≫ gIso'.hom ≫ Over.homMk M'.U.ι rfl) * (F.map (Over.homMk (mulDom'.ι ≫ prodSnd X') (by rw [Category.assoc, Over.w]; rfl) : Over.mk (mulDom'.ι ≫ (X' ⊗ X').hom) ⟶ X') ≫ gIso'.hom ≫ Over.homMk M'.U.ι rfl)
  have hj_eq : gIso'.hom ≫ Over.homMk M'.U.ι rfl = F.map j ≫ B.M.genericIso.hom ≫ Over.homMk B.M.U.ι rfl := by ext1; exact BiratAux.restrictOpenAny_mark B.M X_open hX_open_ne
  let i' : Over.mk (mulDom'.ι ≫ (X' ⊗ X').hom) ⟶ Over.mk (B.L.mulDom.ι ≫ (X₀ ⊗ X₀).hom) := Over.homMk m₀ (by change m₀ ≫ B.L.mulDom.ι ≫ (X₀ ⊗ X₀).hom = mulDom'.ι ≫ (X' ⊗ X').hom; rw [← Category.assoc, hm₀_ι, Category.assoc, Over.w j₂])
  have hi_mul : (Over.homMk mulHom' hmulOver' : Over.mk (mulDom'.ι ≫ (X' ⊗ X').hom) ⟶ X') ≫ j = i' ≫ Over.homMk B.L.mulHom B.L.mulOver := by ext1; exact hmul'_j
  have hi_fst : (Over.homMk (mulDom'.ι ≫ prodFst X') (by rw [Category.assoc, Over.w]; rfl) : Over.mk (mulDom'.ι ≫ (X' ⊗ X').hom) ⟶ X') ≫ j = i' ≫ Over.homMk (B.L.mulDom.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) := by ext1; change (mulDom'.ι ≫ prodFst X') ≫ j.left = m₀ ≫ (B.L.mulDom.ι ≫ prodFst X₀); rw [← Category.assoc m₀, hm₀_ι, Category.assoc mulDom'.ι j₂.left, hj₂_fst, ← Category.assoc]
  have hi_snd : (Over.homMk (mulDom'.ι ≫ prodSnd X') (by rw [Category.assoc, Over.w]; rfl) : Over.mk (mulDom'.ι ≫ (X' ⊗ X').hom) ⟶ X') ≫ j = i' ≫ Over.homMk (B.L.mulDom.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) := by ext1; change (mulDom'.ι ≫ prodSnd X') ≫ j.left = m₀ ≫ (B.L.mulDom.ι ≫ prodSnd X₀); rw [← Category.assoc m₀, hm₀_ι, Category.assoc mulDom'.ι j₂.left, hj₂_snd, ← Category.assoc]
  rw [hj_eq, ← Category.assoc (F.map _), ← F.map_comp, hi_mul, F.map_comp, Category.assoc, B.mul_generic_compat, MonObj.comp_mul]
  congr 1 <;> [rw [← Category.assoc (F.map i'), ← F.map_comp, ← hi_fst, F.map_comp]; rw [← Category.assoc (F.map i'), ← F.map_comp, ← hi_snd, F.map_comp]] <;> simp only [Category.assoc, F, X₀]

end Main
end Lib.AlgebraicGeometry.Neron.Existence
