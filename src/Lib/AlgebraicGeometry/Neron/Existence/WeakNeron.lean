module

public import Lib.AlgebraicGeometry.Neron.Existence.BoundedCover
public import Lib.AlgebraicGeometry.Neron.Existence.SmoothGenericModel
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Lib.AlgebraicGeometry.Neron.Existence.Smoothening
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Limits.Coproduct
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Weak Néron Models via Bounded Flat Covers and Smoothening (BLR §3.5)

Combines `BoundedCover.exists_boundedCoverData` with `Smoothening.exists_smoothening` on `D.X`:
1. `WeakNeronTranslateData R K A`: smooth, separated, quasi-compact `SmoothGenericModel` `M`
   plus translates `a : Fin r → A(K)` covering `A` lifting every `K`-point to an `R`-section of `M.W`.
2. `WeakNeronTranslateData.disjointUnion`: `∐ i, M.W` over `Spec R`, with étale surjective
   generic-fibre cover `(∐ i, M.W)_K ⟶ A` lifting every `K`-point of `A`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. `WeakNeronTranslateData` from `BoundedCoverData` and `Smoothening` -/

/-- A smooth, separated, quasi-compact `SmoothGenericModel` `M` together with finitely many
`K`-point translates `a : Fin r → A(K)` covering `A` such that every `K`-point of `A` translates
via some `a i` to a point lifting to an `R`-section of `M.W`. -/
structure WeakNeronTranslateData (R K : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) where
  M : SmoothGenericModel R K A
  separated_W : IsSeparated (M.W ↘ Spec (.of R))
  quasiCompact_W : QuasiCompact (M.W ↘ Spec (.of R))
  r : ℕ
  a : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
  cover : (⨆ i : Fin r, (TauCeti.leftTranslation (a i)).inv.left ⁻¹ᵁ M.U) = ⊤
  section_lift : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
    ∃ (i : Fin r) (s : Spec (.of R) ⟶ M.W), s ≫ (M.W ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) ∧
      ∃ sK : Spec (.of K) ⟶ (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left,
        sK ≫ TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)) = Spec.algebraMap R K ≫ s ∧
        sK ≫ M.genericIso.hom.left ≫ M.U.ι = x.left ≫ (TauCeti.leftTranslation (a i)).inv.left

attribute [instance] WeakNeronTranslateData.separated_W WeakNeronTranslateData.quasiCompact_W

/-- The covering index count `r` is positive since `A` is nonempty. -/
theorem WeakNeronTranslateData.r_pos {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (W : WeakNeronTranslateData R K A) : 0 < W.r :=
  Nat.pos_of_ne_zero fun hr0 ↦ by
    have hmem : A.zeroPoint ∈ (⊤ : A.toScheme.Opens) := trivial
    rw [← W.cover] at hmem; exact Fin.elim0 (hr0 ▸ (Opens.mem_iSup.mp hmem).choose)

private lemma smoothOfRelativeDimension_of_overIso {S : Scheme.{u}} {A B : Over S} (e : A ≅ B)
    (d : ℕ) [SmoothOfRelativeDimension d B.hom] : SmoothOfRelativeDimension d A.hom := by
  rw [← Over.w e.hom]; have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
  have : SmoothOfRelativeDimension (0 + d) (e.hom.left ≫ B.hom) := inferInstance; rwa [Nat.zero_add] at this

private def genericFiberIsoOpenOfContains {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (W : X.Opens)
    (hKW : Set.range (TauCeti.genericFiberι R K (X ↘ Spec (.of R))) ⊆ (W : Set X)) :
    { e : TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K (X ↘ Spec (.of R)) //
      e.hom.left ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) =
        TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι } := by
  let gKW := IsOpenImmersion.lift W.ι (TauCeti.genericFiberι R K (X ↘ Spec (.of R))) (by rwa [Scheme.Opens.range_ι])
  have hgKW : gKW ≫ W.ι = TauCeti.genericFiberι R K (X ↘ Spec (.of R)) := IsOpenImmersion.lift_fac ..
  let homL : (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).left ⟶
      (TauCeti.genericFiber R K (X ↘ Spec (.of R))).left :=
    pullback.lift (TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι)
      (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom
      (by dsimp; rw [Category.assoc]; exact TauCeti.genericFiberι_toBase R K _)
  let invL : (TauCeti.genericFiber R K (X ↘ Spec (.of R))).left ⟶
      (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).left :=
    pullback.lift gKW (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom (by
      dsimp; change gKW ≫ W.ι ≫ (X ↘ Spec (.of R)) = _; rw [← Category.assoc, hgKW]; exact TauCeti.genericFiberι_toBase R K _)
  have h1 : invL ≫ TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) = gKW := pullback.lift_fst ..
  have h2 : homL ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) =
      TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι := pullback.lift_fst ..
  have hs1 : homL ≫ (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom =
      (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom := pullback.lift_snd ..
  have hs2 : invL ≫ (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom =
      (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom := pullback.lift_snd ..
  refine ⟨{ hom := Over.homMk homL hs1, inv := Over.homMk invL hs2, hom_inv_id := ?_, inv_hom_id := ?_ }, h2⟩
  · ext1; apply pullback.hom_ext <;> simp only [Over.comp_left, Over.id_left, Over.homMk_left, Category.id_comp]
    · rw [← cancel_mono W.ι, Category.assoc]
      change (homL ≫ invL) ≫ TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι =
        TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι
      rw [Category.assoc, ← Category.assoc invL, h1, hgKW, h2]
    · change (homL ≫ invL) ≫ (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom =
        (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom
      rw [Category.assoc, hs2, hs1]
  · ext1; apply pullback.hom_ext <;> simp only [Over.comp_left, Over.id_left, Over.homMk_left, Category.id_comp]
    · change (invL ≫ homL) ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) = TauCeti.genericFiberι R K (X ↘ Spec (.of R))
      rw [Category.assoc, h2, ← Category.assoc, h1, hgKW]
    · change (invL ≫ homL) ≫ (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom = (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom
      rw [Category.assoc, hs1, hs2]

/-- Applying global smoothening (`Smoothening.exists_smoothening`) once to `D.X` with all
`R`-sections `Set.univ` produces `WeakNeronTranslateData R K A`. -/
theorem weakNeronTranslateData_of_boundedCoverData {R K : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (D : BoundedCoverData R K A) :
    Nonempty (WeakNeronTranslateData R K A) := by
  let d := Module.finrank K A.TangentSpace
  let : D.X.Over (Spec (.of R)) := ⟨D.fX⟩
  have : Flat (D.X ↘ Spec (.of R)) := D.flat_fX; have : IsSeparated (D.X ↘ Spec (.of R)) := D.separated_fX
  have : LocallyOfFiniteType (D.X ↘ Spec (.of R)) := D.locallyOfFiniteType_fX; have : QuasiCompact (D.X ↘ Spec (.of R)) := D.quasiCompact_fX
  have : SmoothOfRelativeDimension d (Over.mk (D.U.ι ≫ A.toOver.hom)).hom := by
    change SmoothOfRelativeDimension d (D.U.ι ≫ A.toOver.hom)
    have hsm : SmoothOfRelativeDimension (0 + d) (D.U.ι ≫ A.toOver.hom) := inferInstance; rwa [Nat.zero_add] at hsm
  have : SmoothOfRelativeDimension d (TauCeti.genericFiber R K (D.X ↘ Spec (.of R))).hom :=
    smoothOfRelativeDimension_of_overIso D.openIso d
  obtain ⟨X', instOver', instFlat', instLFT', hQC', b, hb, hProp, -, ⟨bK, hbK⟩, hLift⟩ :=
    exists_smoothening (R := R) (K := K) (X := D.X) d Set.univ
  have : IsProper b := hProp
  have hSm' : SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).hom :=
    smoothOfRelativeDimension_of_overIso bK d
  let W_op := TauCeti.AlgebraicGeometry.smoothLocusOfDim R X' d
  have hKW : Set.range (TauCeti.genericFiberι R K (X' ↘ Spec (.of R))) ⊆ (W_op : Set X') := by
    rintro _ ⟨z, rfl⟩; let gK' := TauCeti.genericFiberι R K (X' ↘ Spec (.of R))
    let : (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left.Over (Spec (.of R)) := ⟨gK' ≫ (X' ↘ Spec (.of R))⟩
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := TauCeti.isOpenImmersion_Spec_map_fractionRing R K
    have : SmoothOfRelativeDimension d ((TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left ↘ Spec (.of R)) := by
      change SmoothOfRelativeDimension d (gK' ≫ (X' ↘ Spec (.of R)))
      rw [TauCeti.genericFiberι_toBase]; exact inferInstanceAs (SmoothOfRelativeDimension (d + 0) _)
    have : Smooth ((TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth d _
    have : gK'.IsOver (Spec (.of R)) := ⟨rfl⟩; have : IsOpenImmersion gK' := TauCeti.isOpenImmersion_genericFiberι R K _
    have hz : z ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left d := by
      rw [TauCeti.AlgebraicGeometry.smoothLocusOfDim_eq_top]; trivial
    rwa [← TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_eq R X' gK' d] at hz
  obtain ⟨ιK, hιK_fst⟩ := genericFiberIsoOpenOfContains (K := K) W_op hKW
  have hSep : IsSeparated (W_op.toScheme ↘ Spec (.of R)) := by
    have : IsSeparated (b ≫ (D.X ↘ Spec (.of R))) := MorphismProperty.comp_mem _ b (D.X ↘ Spec (.of R)) inferInstance D.separated_fX
    rw [hb] at this; exact MorphismProperty.comp_mem _ W_op.ι (X' ↘ Spec (.of R)) inferInstance this
  have hQC : QuasiCompact (W_op.toScheme ↘ Spec (.of R)) := by
    have : IsNoetherian (Spec (.of R)) := inferInstance
    have : IsNoetherian X' := { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of R)), toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (X' ↘ Spec (.of R)) }
    have : NoetherianSpace X' := AlgebraicGeometry.IsNoetherian.noetherianSpace
    exact ⟨fun _ _ _ ↦ W_op.ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr (NoetherianSpace.isCompact _)⟩
  let bK' : TauCeti.genericFiber R K (X' ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K D.fX := bK
  let M : SmoothGenericModel R K A :=
    { W := W_op.toScheme, over := inferInstance, smoothDim := inferInstance
      U := D.U, nonempty_U := D.nonempty_U, genericIso := ιK ≪≫ bK' ≪≫ D.openIso }
  refine ⟨⟨M, hSep, hQC, D.r, D.a, D.cover, fun x ↦ ?_⟩⟩
  obtain ⟨i, s, hs_base, sK, hsK_X, hsK_U⟩ := D.section_lift x
  obtain ⟨a', ha'b, ha'_base, -, ha'_sub⟩ := hLift ⟨s, hs_base⟩ trivial
  let sW : Spec (.of R) ⟶ M.W := IsOpenImmersion.lift W_op.ι a' (by rwa [Scheme.Opens.range_ι])
  have hsW_ι : sW ≫ W_op.ι = a' := IsOpenImmersion.lift_fac ..
  let a'K : Spec (.of K) ⟶ (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left :=
    pullback.lift (Spec.algebraMap R K ≫ a') (𝟙 (Spec (.of K))) (by simp [Category.assoc, ha'_base])
  have ha'K_b : a'K ≫ bK'.hom.left = sK := by
    rw [← cancel_mono (TauCeti.genericFiberι R K D.fX), Category.assoc]
    change a'K ≫ bK.hom.left ≫ TauCeti.genericFiberι R K (D.X ↘ Spec (.of R)) = _
    rw [hbK, ← Category.assoc, show a'K ≫ TauCeti.genericFiberι R K (X' ↘ Spec (.of R)) =
      Spec.algebraMap R K ≫ a' from pullback.lift_fst .., Category.assoc, ha'b, hsK_X]
  refine ⟨i, sW, by change sW ≫ W_op.ι ≫ (X' ↘ Spec (.of R)) = _; rw [← Category.assoc, hsW_ι, ha'_base],
    sK ≫ bK'.inv.left ≫ ιK.inv.left, ?_, ?_⟩
  · rw [← cancel_mono W_op.ι, Category.assoc, Category.assoc, ← hιK_fst]
    change sK ≫ bK'.inv.left ≫ ιK.inv.left ≫ ιK.hom.left ≫ TauCeti.genericFiberι R K (X' ↘ Spec (.of R)) = _
    rw [← Category.assoc ιK.inv.left, ← Over.comp_left, ιK.inv_hom_id, Over.id_left, Category.id_comp,
      ← ha'K_b, Category.assoc a'K, ← Category.assoc bK'.hom.left, ← Over.comp_left, bK'.hom_inv_id,
      Over.id_left, Category.id_comp]
    exact (pullback.lift_fst ..).trans (by rw [← hsW_ι, Category.assoc])
  · simp only [M, Iso.trans_hom, Over.comp_left, Category.assoc]
    rw [← Category.assoc ιK.inv.left, ← Over.comp_left, ιK.inv_hom_id, Over.id_left, Category.id_comp,
      ← Category.assoc bK'.inv.left, ← Over.comp_left, bK'.inv_hom_id, Over.id_left, Category.id_comp, hsK_U]

/-- Every abelian variety over the fraction field `K` of a henselian DVR `R` admits
`WeakNeronTranslateData R K A`. -/
theorem exists_weakNeronTranslateData (R K : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Nonempty (WeakNeronTranslateData R K A) :=
  let ⟨D⟩ := exists_boundedCoverData R K A; weakNeronTranslateData_of_boundedCoverData D

/-! ### 2. Finite Disjoint Union Weak Néron Cover -/

namespace WeakNeronTranslateData

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
  (W : WeakNeronTranslateData R K A)

/-- The finite disjoint union `∐ i : Fin W.r, W.M.W` over `Spec R`. -/
def disjointUnion : Over (Spec (.of R)) := Over.mk (Sigma.desc fun _ : Fin W.r ↦ (W.M.W ↘ Spec (.of R)))

/-- The `i`-th summand inclusion `W.M.W ⟶ W.disjointUnion.left`. -/
abbrev disjointUnionι (i : Fin W.r) : W.M.W ⟶ W.disjointUnion.left := Sigma.ι (fun _ : Fin W.r ↦ W.M.W) i

@[reassoc (attr := simp)]
theorem disjointUnionι_hom (i : Fin W.r) : W.disjointUnionι i ≫ W.disjointUnion.hom = W.M.W ↘ Spec (.of R) :=
  Sigma.ι_comp_desc _ i

instance smoothOfRelativeDimension_disjointUnion :
    SmoothOfRelativeDimension (Module.finrank K A.TangentSpace) W.disjointUnion.hom := by
  refine IsZariskiLocalAtSource.of_openCover (sigmaOpenCover (fun _ : Fin W.r ↦ W.M.W)) fun i ↦ ?_
  let j : Fin W.r := i; change SmoothOfRelativeDimension _ (W.disjointUnionι j ≫ W.disjointUnion.hom)
  rw [W.disjointUnionι_hom j]; exact W.M.smoothDim

instance smooth_disjointUnion : Smooth W.disjointUnion.hom :=
  SmoothOfRelativeDimension.smooth (Module.finrank K A.TangentSpace) _

instance isSeparated_disjointUnion : IsSeparated W.disjointUnion.hom := by
  refine @IsSeparated.of_openCover _ _ W.disjointUnion.hom (sigmaOpenCover fun _ : Fin W.r ↦ W.M.W)
    (fun i ↦ ?_) fun i j hij ↦ ?_
  · let k : Fin W.r := i; change IsSeparated (W.disjointUnionι k ≫ W.disjointUnion.hom)
    rw [W.disjointUnionι_hom k]; exact W.separated_W
  · let f := (sigmaOpenCover fun _ : Fin W.r ↦ W.M.W).f
    have hempty : IsEmpty (pullback (f i) (f j) : Scheme.{u}) := ⟨fun z ↦ by
      have h := congrArg (· z) (pullback.condition (f := f i) (g := f j))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
      exact hij ((TauCeti.AlgebraicGeometry.sigmaι_apply_mem_range_sigmaι_iff (X := fun _ : Fin W.r ↦ W.M.W)
        ((pullback.fst (f i) (f j)) z)).mp ⟨_, h.symm⟩)⟩
    exact IsClosedImmersion.of_isPreimmersion _
      (by convert isClosed_empty; exact Set.eq_empty_of_forall_notMem fun _ ⟨z, _⟩ ↦ hempty.false z)

instance quasiCompact_disjointUnion : QuasiCompact W.disjointUnion.hom := by
  rw [quasiCompact_iff_forall_isAffineOpen]; intro U hU
  change IsCompact (W.disjointUnion.hom ⁻¹' (U : Set (Spec (.of R))))
  have hpre : W.disjointUnion.hom ⁻¹' (U : Set (Spec (.of R))) =
      ⋃ i : Fin W.r, W.disjointUnionι i '' ((W.M.W ↘ Spec (.of R)) ⁻¹' (U : Set (Spec (.of R)))) := by
    ext x; constructor
    · intro hx; obtain ⟨i, y, rfl⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _ x
      refine Set.mem_iUnion.mpr ⟨i, y, ?_, rfl⟩
      change (W.M.W ↘ Spec (.of R)) y ∈ U; rw [← W.disjointUnionι_hom i, Scheme.Hom.comp_apply]; exact hx
    · rintro ⟨_, ⟨i, rfl⟩, y, hy, rfl⟩
      change W.disjointUnion.hom (W.disjointUnionι i y) ∈ U; rw [← Scheme.Hom.comp_apply, W.disjointUnionι_hom]; exact hy
  rw [hpre]
  exact isCompact_iUnion fun i ↦ ((W.M.W ↘ Spec (.of R)).isCompact_preimage hU.isCompact).image
    (W.disjointUnionι i).continuous

/-- The `i`-th generic-fibre summand inclusion into `(W.disjointUnion)_K`. -/
def genericDisjointUnionι (i : Fin W.r) :
    (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).left ⟶ (TauCeti.genericFiber R K W.disjointUnion.hom).left :=
  pullback.lift (TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R)) ≫ W.disjointUnionι i)
    (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).hom
    (by dsimp; rw [Category.assoc, W.disjointUnionι_hom]; exact TauCeti.genericFiberι_toBase R K _)

@[reassoc (attr := simp)]
theorem genericDisjointUnionι_comp_genericFiberι (i : Fin W.r) :
    W.genericDisjointUnionι i ≫ TauCeti.genericFiberι R K W.disjointUnion.hom =
      TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R)) ≫ W.disjointUnionι i := pullback.lift_fst ..

theorem isPullback_genericDisjointUnionι (i : Fin W.r) :
    IsPullback (W.genericDisjointUnionι i) (TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R)))
      (TauCeti.genericFiberι R K W.disjointUnion.hom) (W.disjointUnionι i) := by
  let liftS (s : PullbackCone (TauCeti.genericFiberι R K W.disjointUnion.hom) (W.disjointUnionι i)) :
      s.pt ⟶ (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).left :=
    pullback.lift s.snd (s.fst ≫ (TauCeti.genericFiber R K W.disjointUnion.hom).hom) (by
      dsimp; rw [← W.disjointUnionι_hom i, ← Category.assoc, ← s.condition, Category.assoc,
        TauCeti.genericFiberι_toBase, ← Category.assoc]; rfl)
  refine ⟨⟨W.genericDisjointUnionι_comp_genericFiberι i⟩, ⟨PullbackCone.IsLimit.mk _ liftS (fun s ↦ ?_)
    (fun s ↦ pullback.lift_fst ..) (fun s m hm1 hm2 ↦ ?_)⟩⟩
  · have : IsOpenImmersion (TauCeti.genericFiberι R K W.disjointUnion.hom) := TauCeti.isOpenImmersion_genericFiberι R K _
    apply pullback.hom_ext
    · change (liftS s ≫ W.genericDisjointUnionι i) ≫ TauCeti.genericFiberι R K W.disjointUnion.hom =
        s.fst ≫ TauCeti.genericFiberι R K W.disjointUnion.hom
      rw [Category.assoc, W.genericDisjointUnionι_comp_genericFiberι, ← Category.assoc (liftS s),
        show liftS s ≫ TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R)) = s.snd from pullback.lift_fst .., s.condition]
    · simp [genericDisjointUnionι, liftS]
  · have hLift : liftS s ≫ (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).hom =
      s.fst ≫ (TauCeti.genericFiber R K W.disjointUnion.hom).hom := pullback.lift_snd ..
    have hg : W.genericDisjointUnionι i ≫ (TauCeti.genericFiber R K W.disjointUnion.hom).hom =
      (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).hom := pullback.lift_snd ..
    apply pullback.hom_ext
    · change m ≫ TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R)) = liftS s ≫ TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R))
      rw [hm2]; exact (pullback.lift_fst ..).symm
    · change m ≫ (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).hom =
        liftS s ≫ (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).hom
      rw [hLift, ← hm1, Category.assoc, hg]

/-- The open cover of `(W.disjointUnion)_K` by the `W.r` copies of `(W.M.W)_K`. -/
def genericDisjointUnionOpenCover : (TauCeti.genericFiber R K W.disjointUnion.hom).left.OpenCover where
  I₀ := Fin W.r; X _ := (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).left; f := W.genericDisjointUnionι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z ↦ ?_, fun i ↦ by
      have : IsOpenImmersion (W.disjointUnionι i) := inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : Fin W.r ↦ W.M.W) i))
      exact MorphismProperty.of_isPullback (W.isPullback_genericDisjointUnionι i).flip inferInstance⟩
    obtain ⟨i, y, hy⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _ (TauCeti.genericFiberι R K W.disjointUnion.hom z)
    have hyK : (W.M.W ↘ Spec (.of R)) y ∈ Set.range (Spec.algebraMap R K) := by
      refine ⟨(TauCeti.genericFiber R K W.disjointUnion.hom).hom z, ?_⟩
      rw [← Scheme.Hom.comp_apply ((TauCeti.genericFiber R K W.disjointUnion.hom).hom),
        ← TauCeti.genericFiberι_toBase R K W.disjointUnion.hom, Scheme.Hom.comp_apply,
        ← W.disjointUnionι_hom i, Scheme.Hom.comp_apply]; exact congrArg W.disjointUnion.hom hy.symm
    obtain ⟨w, hw⟩ : y ∈ Set.range (TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R))) := by
      rw [TauCeti.genericFiberι, Scheme.Pullback.range_fst]; exact hyK
    have : IsOpenImmersion (TauCeti.genericFiberι R K W.disjointUnion.hom) := TauCeti.isOpenImmersion_genericFiberι R K _
    refine ⟨i, w, (TauCeti.genericFiberι R K W.disjointUnion.hom).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, W.genericDisjointUnionι_comp_genericFiberι, Scheme.Hom.comp_apply, hw]; exact hy

/-- The `i`-th translated chart `(W.M.W)_K ⟶ A`. -/
def disjointUnionChart (i : Fin W.r) :
    (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).left ⟶ A.toScheme :=
  W.M.genericIso.hom.left ≫ W.M.U.ι ≫ (TauCeti.leftTranslation (W.a i)).hom.left

lemma disjointUnionChart_over (i : Fin W.r) :
    W.disjointUnionChart i ≫ A.toOver.hom = (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).hom := by
  dsimp only [disjointUnionChart]
  rw [Category.assoc, Category.assoc, Over.w (TauCeti.leftTranslation (W.a i)).hom]; exact Over.w W.M.genericIso.hom

lemma disjointUnionChart_glue_compat (i j : W.genericDisjointUnionOpenCover.I₀) :
    pullback.fst (W.genericDisjointUnionOpenCover.f i) (W.genericDisjointUnionOpenCover.f j) ≫ W.disjointUnionChart i =
      pullback.snd (W.genericDisjointUnionOpenCover.f i) (W.genericDisjointUnionOpenCover.f j) ≫ W.disjointUnionChart j := by
  let i' : Fin W.r := i; let j' : Fin W.r := j
  by_cases hij : i' = j'
  · subst hij
    have : IsOpenImmersion (W.disjointUnionι i') := inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : Fin W.r ↦ W.M.W) i'))
    have : IsOpenImmersion (W.genericDisjointUnionι i') :=
      MorphismProperty.of_isPullback (W.isPullback_genericDisjointUnionι i').flip inferInstance
    change pullback.fst (W.genericDisjointUnionι i') (W.genericDisjointUnionι i') ≫ W.disjointUnionChart i' =
      pullback.snd (W.genericDisjointUnionι i') (W.genericDisjointUnionι i') ≫ W.disjointUnionChart i'
    rw [(cancel_mono (W.genericDisjointUnionι i')).mp pullback.condition]
  · let f₁ := W.genericDisjointUnionOpenCover.f i; let f₂ := W.genericDisjointUnionOpenCover.f j
    have : IsEmpty (pullback f₁ f₂ : Scheme.{u}) := ⟨fun z ↦ by
      have h := congrArg (· z) (pullback.condition (f := f₁) (g := f₂))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
      let x₁ : (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).left := (pullback.fst f₁ f₂) z
      let x₂ : (TauCeti.genericFiber R K (W.M.W ↘ Spec (.of R))).left := (pullback.snd f₁ f₂) z
      have h2 := congrArg (TauCeti.genericFiberι R K W.disjointUnion.hom) h
      change (W.genericDisjointUnionι i' ≫ TauCeti.genericFiberι R K W.disjointUnion.hom) x₁ =
        (W.genericDisjointUnionι j' ≫ TauCeti.genericFiberι R K W.disjointUnion.hom) x₂ at h2
      rw [W.genericDisjointUnionι_comp_genericFiberι, W.genericDisjointUnionι_comp_genericFiberι] at h2
      change W.disjointUnionι i' (TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R)) x₁) =
        W.disjointUnionι j' (TauCeti.genericFiberι R K (W.M.W ↘ Spec (.of R)) x₂) at h2
      exact hij ((TauCeti.AlgebraicGeometry.sigmaι_apply_mem_range_sigmaι_iff (X := fun _ : Fin W.r ↦ W.M.W) _).mp ⟨_, h2.symm⟩)⟩
    exact (isInitialOfIsEmpty (X := pullback f₁ f₂)).hom_ext _ _

/-- Canonical generic-fibre cover `(W.disjointUnion)_K ⟶ A` glued from the `r` translated markings. -/
def disjointUnionGenericMap : TauCeti.genericFiber R K W.disjointUnion.hom ⟶ A.toOver :=
  let hom := W.genericDisjointUnionOpenCover.glueMorphisms W.disjointUnionChart W.disjointUnionChart_glue_compat
  Over.homMk hom (W.genericDisjointUnionOpenCover.hom_ext _ _ fun i ↦ by
    have hgi : W.genericDisjointUnionOpenCover.f i ≫ hom = W.disjointUnionChart i :=
      W.genericDisjointUnionOpenCover.ι_glueMorphisms _ W.disjointUnionChart_glue_compat i
    rw [← Category.assoc, hgi]; exact (W.disjointUnionChart_over i).trans (pullback.lift_snd ..).symm)

@[reassoc (attr := simp)]
theorem genericDisjointUnionι_comp_disjointUnionGenericMap (i : Fin W.r) :
    W.genericDisjointUnionι i ≫ W.disjointUnionGenericMap.left = W.disjointUnionChart i := by
  change W.genericDisjointUnionOpenCover.f i ≫ _ = W.disjointUnionChart i
  exact W.genericDisjointUnionOpenCover.ι_glueMorphisms _ W.disjointUnionChart_glue_compat i

instance etale_disjointUnionGenericMap : Etale W.disjointUnionGenericMap.left := by
  rw [Etale.iff_smoothOfRelativeDimension_zero]
  refine IsZariskiLocalAtSource.of_openCover W.genericDisjointUnionOpenCover fun i ↦ ?_
  let i' : Fin W.r := i; change SmoothOfRelativeDimension 0 (W.genericDisjointUnionι i' ≫ W.disjointUnionGenericMap.left)
  rw [W.genericDisjointUnionι_comp_disjointUnionGenericMap]; dsimp only [disjointUnionChart]
  have : IsIso W.M.genericIso.hom.left := ((Over.forget (Spec (.of K))).mapIso W.M.genericIso).isIso_hom
  have : IsIso (TauCeti.leftTranslation (W.a i')).hom.left :=
    ((Over.forget (Spec (.of K))).mapIso (TauCeti.leftTranslation (W.a i'))).isIso_hom
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 0)) _)

theorem surjective_disjointUnionGenericMap : Surjective W.disjointUnionGenericMap.left := ⟨fun y ↦ by
  have hy : y ∈ (⊤ : A.toScheme.Opens) := trivial; rw [← W.cover] at hy
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  let yU : W.M.U.toScheme := ⟨(TauCeti.leftTranslation (W.a i)).inv.left y, hi⟩
  refine ⟨W.genericDisjointUnionι i (W.M.genericIso.inv.left yU), ?_⟩
  rw [← Scheme.Hom.comp_apply, W.genericDisjointUnionι_comp_disjointUnionGenericMap]
  dsimp only [disjointUnionChart]; rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  change (TauCeti.leftTranslation (W.a i)).hom.left (W.M.U.ι ((W.M.genericIso.inv.left ≫ W.M.genericIso.hom.left) yU)) = y
  rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  change ((TauCeti.leftTranslation (W.a i)).inv.left ≫ (TauCeti.leftTranslation (W.a i)).hom.left) y = y
  rw [← Over.comp_left, Iso.inv_hom_id]; rfl⟩

/-- Every `K`-point of `A` lifts to an `R`-section of `W.disjointUnion`. -/
theorem section_lift_disjointUnion (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    ∃ s : Spec (.of R) ⟶ W.disjointUnion.left, s ≫ W.disjointUnion.hom = 𝟙 (Spec (.of R)) ∧
      ∃ sK : Spec (.of K) ⟶ (TauCeti.genericFiber R K W.disjointUnion.hom).left,
        sK ≫ TauCeti.genericFiberι R K W.disjointUnion.hom = Spec.algebraMap R K ≫ s ∧
        sK ≫ W.disjointUnionGenericMap.left = x.left := by
  obtain ⟨i, s, hs_base, sK, hsK_W, hsK_U⟩ := W.section_lift x
  refine ⟨s ≫ W.disjointUnionι i, by rw [Category.assoc, W.disjointUnionι_hom, hs_base],
    sK ≫ W.genericDisjointUnionι i,
    by rw [Category.assoc, W.genericDisjointUnionι_comp_genericFiberι, ← Category.assoc, hsK_W, Category.assoc], by
    rw [Category.assoc, W.genericDisjointUnionι_comp_disjointUnionGenericMap]; dsimp only [disjointUnionChart]
    rw [← Category.assoc W.M.genericIso.hom.left, ← Category.assoc sK, hsK_U, Category.assoc,
      ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]⟩

end WeakNeronTranslateData
end Lib.AlgebraicGeometry.Neron.Existence
