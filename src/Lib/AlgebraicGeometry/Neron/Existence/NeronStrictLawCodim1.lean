module

public import Lib.AlgebraicGeometry.Neron.Existence.BoundedCover
public import Lib.AlgebraicGeometry.Neron.Existence.SmoothGenericModel
public import Lib.AlgebraicGeometry.Neron.Existence.WeilExtensionCodim1
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Lib.AlgebraicGeometry.Neron.Existence.Smoothening
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.Comma.Over

/-! # Codimension-1 Translate Extension (BLR §4.3) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace Order
open scoped CategoryTheory.MonObj

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. Smooth proper cover data -/

/-- Combined bounded cover and global smoothening data retaining `D.B`, `D.X`, `X'`, `b`, and `M.W`. -/
structure SmoothProperCoverData (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) where
  D : BoundedCoverData R K A
  X' : Scheme.{u}
  overX' : X'.Over (Spec (.of R))
  flatX' : Flat (X' ↘ Spec (.of R))
  lftX' : LocallyOfFiniteType (X' ↘ Spec (.of R))
  qcX' : QuasiCompact (X' ↘ Spec (.of R))
  sepX' : IsSeparated (X' ↘ Spec (.of R))
  b : X' ⟶ D.X
  hb : b ≫ D.fX = (X' ↘ Spec (.of R))
  proper_b : IsProper b
  M : SmoothGenericModel R K A
  MU_eq : M.U = D.U
  separated_W : IsSeparated (M.W ↘ Spec (.of R))
  quasiCompact_W : QuasiCompact (M.W ↘ Spec (.of R))
  jMX' : M.W ⟶ X'
  openImmersion_jMX' : IsOpenImmersion jMX'
  jMX'_comp : jMX' ≫ (X' ↘ Spec (.of R)) = M.W ↘ Spec (.of R)
  ιK : TauCeti.genericFiber R K (M.W ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K (X' ↘ Spec (.of R))
  ιK_comp : ιK.hom.left ≫ TauCeti.genericFiberι R K (X' ↘ Spec (.of R)) = TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)) ≫ jMX'
  bK : TauCeti.genericFiber R K (X' ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K D.fX
  bK_comp : bK.hom.left ≫ TauCeti.genericFiberι R K D.fX = TauCeti.genericFiberι R K (X' ↘ Spec (.of R)) ≫ b
  generic_compat : M.genericIso.hom.left ≫ M.U.ι = ιK.hom.left ≫ bK.hom.left ≫ D.openIso.hom.left ≫ D.U.ι
  section_lift : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
    ∃ (i : Fin D.r) (s : Spec (.of R) ⟶ M.W), s ≫ (M.W ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) ∧
      ∃ sK : Spec (.of K) ⟶ (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left,
        sK ≫ TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)) = Spec.algebraMap R K ≫ s ∧ sK ≫ M.genericIso.hom.left ≫ M.U.ι = x.left ≫ (TauCeti.leftTranslation (D.a i)).inv.left

attribute [instance] SmoothProperCoverData.overX' SmoothProperCoverData.flatX' SmoothProperCoverData.lftX' SmoothProperCoverData.qcX' SmoothProperCoverData.sepX'
  SmoothProperCoverData.proper_b SmoothProperCoverData.separated_W SmoothProperCoverData.quasiCompact_W SmoothProperCoverData.openImmersion_jMX'

private lemma smoothOfRelativeDimension_of_overIso {S : Scheme.{u}} {A B : Over S} (e : A ≅ B) (d : ℕ) [SmoothOfRelativeDimension d B.hom] : SmoothOfRelativeDimension d A.hom := by
  rw [← Over.w e.hom]; have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
  have : SmoothOfRelativeDimension (0 + d) (e.hom.left ≫ B.hom) := inferInstance; rwa [Nat.zero_add] at this

private def genericFiberIsoOpen {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] {X : Scheme.{u}} [X.Over (Spec (.of R))] (W : X.Opens) (hKW : Set.range (TauCeti.genericFiberι R K (X ↘ Spec (.of R))) ⊆ (W : Set X)) :
    { e : TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K (X ↘ Spec (.of R)) // e.hom.left ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) = TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι } := by
  let gKW := IsOpenImmersion.lift W.ι (TauCeti.genericFiberι R K (X ↘ Spec (.of R))) (by rwa [Scheme.Opens.range_ι]); have hgKW : gKW ≫ W.ι = TauCeti.genericFiberι R K (X ↘ Spec (.of R)) := IsOpenImmersion.lift_fac ..
  let homL : (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).left ⟶ (TauCeti.genericFiber R K (X ↘ Spec (.of R))).left := pullback.lift (TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι) (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom (by dsimp; rw [Category.assoc]; exact TauCeti.genericFiberι_toBase R K _)
  let invL : (TauCeti.genericFiber R K (X ↘ Spec (.of R))).left ⟶ (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).left := pullback.lift gKW (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom (by dsimp; change gKW ≫ W.ι ≫ (X ↘ Spec (.of R)) = _; rw [← Category.assoc, hgKW]; exact TauCeti.genericFiberι_toBase R K _)
  have h1 : invL ≫ TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) = gKW := pullback.lift_fst ..; have h2 : homL ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) = TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι := pullback.lift_fst ..
  have hs1 : homL ≫ (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom = (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom := pullback.lift_snd ..; have hs2 : invL ≫ (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom = (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom := pullback.lift_snd ..
  refine ⟨{ hom := Over.homMk homL hs1, inv := Over.homMk invL hs2, hom_inv_id := ?_, inv_hom_id := ?_ }, h2⟩
  · ext1; apply pullback.hom_ext <;> [ (rw [← cancel_mono W.ι, Category.assoc]; change (homL ≫ invL) ≫ TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι = 𝟙 _ ≫ TauCeti.genericFiberι R K (W.toScheme ↘ Spec (.of R)) ≫ W.ι; rw [Category.assoc, ← Category.assoc invL, h1, hgKW, h2, Category.id_comp]) ; (change (homL ≫ invL) ≫ (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom = 𝟙 _ ≫ (TauCeti.genericFiber R K (W.toScheme ↘ Spec (.of R))).hom; rw [Category.assoc, hs2, hs1, Category.id_comp]) ]
  · ext1; apply pullback.hom_ext <;> [ (change (invL ≫ homL) ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) = 𝟙 _ ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)); rw [Category.assoc, h2, ← Category.assoc, h1, hgKW, Category.id_comp]) ; (change (invL ≫ homL) ≫ (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom = 𝟙 _ ≫ (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom; rw [Category.assoc, hs1, hs2, Category.id_comp]) ]

/-- Constructs `SmoothProperCoverData R K A` from `BoundedCover.exists_boundedCoverData` and `Smoothening.exists_smoothening`. -/
theorem exists_smoothProperCoverData (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) : Nonempty (SmoothProperCoverData R K A) := by
  obtain ⟨D⟩ := exists_boundedCoverData R K A; let d := Module.finrank K A.TangentSpace
  let : D.X.Over (Spec (.of R)) := ⟨D.fX⟩; have : Flat (D.X ↘ Spec (.of R)) := D.flat_fX; have : LocallyOfFiniteType (D.X ↘ Spec (.of R)) := D.locallyOfFiniteType_fX; have : QuasiCompact (D.X ↘ Spec (.of R)) := D.quasiCompact_fX
  have : SmoothOfRelativeDimension d (Over.mk (D.U.ι ≫ A.toOver.hom)).hom := by change SmoothOfRelativeDimension d (D.U.ι ≫ A.toOver.hom); have hsm : SmoothOfRelativeDimension (0 + d) (D.U.ι ≫ A.toOver.hom) := inferInstance; rwa [Nat.zero_add] at hsm
  have : SmoothOfRelativeDimension d (TauCeti.genericFiber R K (D.X ↘ Spec (.of R))).hom := smoothOfRelativeDimension_of_overIso D.openIso d
  obtain ⟨X', instOver', instFlat', instLFT', hQC', b, hb, hProp, -, ⟨bK, hbK⟩, hLift⟩ := exists_smoothening (R := R) (K := K) (X := D.X) d Set.univ
  have : IsProper b := hProp; have hSepX' : IsSeparated (X' ↘ Spec (.of R)) := by have : IsSeparated (b ≫ D.fX) := MorphismProperty.comp_mem _ b D.fX inferInstance D.separated_fX; rwa [show b ≫ D.fX = (X' ↘ Spec (.of R)) from hb] at this
  have hSm' : SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).hom := smoothOfRelativeDimension_of_overIso bK d; let W_op := TauCeti.AlgebraicGeometry.smoothLocusOfDim R X' d
  have hKW : Set.range (TauCeti.genericFiberι R K (X' ↘ Spec (.of R))) ⊆ (W_op : Set X') := by
    rintro _ ⟨z, rfl⟩; let gK' := TauCeti.genericFiberι R K (X' ↘ Spec (.of R)); let : (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left.Over (Spec (.of R)) := ⟨gK' ≫ (X' ↘ Spec (.of R))⟩
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := TauCeti.isOpenImmersion_Spec_map_fractionRing R K
    have : SmoothOfRelativeDimension d ((TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left ↘ Spec (.of R)) := by change SmoothOfRelativeDimension d (gK' ≫ (X' ↘ Spec (.of R))); rw [TauCeti.genericFiberι_toBase]; exact inferInstanceAs (SmoothOfRelativeDimension (d + 0) _)
    have : Smooth ((TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth d _; have : gK'.IsOver (Spec (.of R)) := ⟨rfl⟩; have : IsOpenImmersion gK' := TauCeti.isOpenImmersion_genericFiberι R K _
    have hz : z ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left d := by rw [TauCeti.AlgebraicGeometry.smoothLocusOfDim_eq_top]; trivial
    rwa [← TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_eq R X' gK' d] at hz
  obtain ⟨ιK, hιK_fst⟩ := genericFiberIsoOpen (K := K) W_op hKW; have hSepW : IsSeparated (W_op.toScheme ↘ Spec (.of R)) := MorphismProperty.comp_mem _ W_op.ι (X' ↘ Spec (.of R)) inferInstance hSepX'
  have hQCW : QuasiCompact (W_op.toScheme ↘ Spec (.of R)) := by
    have : IsNoetherian (Spec (.of R)) := inferInstance; have : IsNoetherian X' := { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of R)), toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (X' ↘ Spec (.of R)) }
    have : NoetherianSpace X' := AlgebraicGeometry.IsNoetherian.noetherianSpace; exact ⟨fun _ _ _ ↦ W_op.ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr (NoetherianSpace.isCompact _)⟩
  let bK' : TauCeti.genericFiber R K (X' ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K D.fX := bK
  let M : SmoothGenericModel R K A := { W := W_op.toScheme, over := inferInstance, smoothDim := inferInstance, U := D.U, nonempty_U := D.nonempty_U, genericIso := ιK ≪≫ bK' ≪≫ D.openIso }
  refine ⟨⟨D, X', instOver', instFlat', instLFT', hQC', hSepX', b, hb, hProp, M, rfl, hSepW, hQCW, W_op.ι, inferInstance, rfl, ιK, hιK_fst, bK', hbK, by simp only [M, Iso.trans_hom, Over.comp_left, Category.assoc], fun x ↦ ?_⟩⟩
  obtain ⟨i, s, hs_base, sK, hsK_X, hsK_U⟩ := D.section_lift x; obtain ⟨a', ha'b, ha'_base, -, ha'_sub⟩ := hLift ⟨s, hs_base⟩ trivial
  let sW := IsOpenImmersion.lift W_op.ι a' (by rwa [Scheme.Opens.range_ι]); have hsW_ι : sW ≫ W_op.ι = a' := IsOpenImmersion.lift_fac ..
  let a'K : Spec (.of K) ⟶ (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left := pullback.lift (Spec.algebraMap R K ≫ a') (𝟙 (Spec (.of K))) (by simp [Category.assoc, ha'_base])
  have ha'K_b : a'K ≫ bK'.hom.left = sK := by rw [← cancel_mono (TauCeti.genericFiberι R K D.fX), Category.assoc]; change a'K ≫ bK.hom.left ≫ TauCeti.genericFiberι R K (D.X ↘ Spec (.of R)) = _; rw [hbK, ← Category.assoc, show a'K ≫ TauCeti.genericFiberι R K (X' ↘ Spec (.of R)) = Spec.algebraMap R K ≫ a' from pullback.lift_fst .., Category.assoc, ha'b, hsK_X]
  refine ⟨i, sW, by change sW ≫ W_op.ι ≫ (X' ↘ Spec (.of R)) = _; rw [← Category.assoc, hsW_ι, ha'_base], sK ≫ bK'.inv.left ≫ ιK.inv.left, ?_, ?_⟩
  · rw [← cancel_mono W_op.ι, Category.assoc, Category.assoc, ← hιK_fst]; change sK ≫ bK'.inv.left ≫ ιK.inv.left ≫ ιK.hom.left ≫ TauCeti.genericFiberι R K (X' ↘ Spec (.of R)) = _
    rw [← Category.assoc ιK.inv.left, ← Over.comp_left, ιK.inv_hom_id, Over.id_left, Category.id_comp, ← ha'K_b, Category.assoc a'K, ← Category.assoc bK'.hom.left, ← Over.comp_left, bK'.hom_inv_id, Over.id_left, Category.id_comp]; exact (pullback.lift_fst ..).trans (by rw [← hsW_ι, Category.assoc])
  · simp only [M, Iso.trans_hom, Over.comp_left, Category.assoc]; rw [← Category.assoc ιK.inv.left, ← Over.comp_left, ιK.inv_hom_id, Over.id_left, Category.id_comp, ← Category.assoc bK'.inv.left, ← Over.comp_left, bK'.inv_hom_id, Over.id_left, Category.id_comp, hsK_U]

/-! ### 2. Codimension-1 translate extension into `C.M.W` -/
section TranslateExtension

private lemma exists_affine_isIntegral_mem {Z : Scheme.{u}} [IsLocallyNoetherian Z] [∀ z : Z, IsDomain (Z.presheaf.stalk z)] (z : Z) : ∃ V : Z.Opens, z ∈ V ∧ IsAffineOpen V ∧ IsIntegral V.toScheme := by
  obtain ⟨V, hzV, hV, hinj⟩ := Z.exists_germ_injective z; have : IsDomain Γ(Z, V) := hinj.isDomain (Z.presheaf.germ V z hzV).hom; have : IsAffine V.toScheme := hV; have : Nonempty V.toScheme := ⟨⟨z, hzV⟩⟩
  have : IsDomain Γ(V.toScheme, ⊤) := (Scheme.restrictFunctorΓ.app (Opposite.op V)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain Γ(Z, V); exact ⟨V, hzV, hV, isIntegral_of_isAffine_of_isDomain V.toScheme⟩

private abbrev gFMap {R K : Type u} [CommRing R] [Field K] [Algebra R K] {A B : Scheme.{u}} {fA : A ⟶ Spec (.of R)} {fB : B ⟶ Spec (.of R)} (u : A ⟶ B) (hu : u ≫ fB = fA) : (TauCeti.genericFiber R K fA).left ⟶ (TauCeti.genericFiber R K fB).left :=
  ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk u hu : Over.mk fA ⟶ Over.mk fB)).left

private lemma gFMap_ι {R K : Type u} [CommRing R] [Field K] [Algebra R K] {A B : Scheme.{u}} {fA : A ⟶ Spec (.of R)} {fB : B ⟶ Spec (.of R)} (u : A ⟶ B) (hu : u ≫ fB = fA) :
    gFMap (K := K) u hu ≫ TauCeti.genericFiberι R K fB = TauCeti.genericFiberι R K fA ≫ u := pullback.lift_fst ..

private lemma ne_closedPoint_of_specGen {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {V : Scheme.{u}} (fV : V ⟶ Spec (.of R)) [IsIntegral V] {y₀ : V} (hy₀ : IsGenericPointOfSpecialFiber fV y₀) [IsDiscreteValuationRing (V.presheaf.stalk y₀)] : fV (genericPoint V) ≠ closedPoint R := fun heq ↦ by
  have hnd : ¬ IsField (V.presheaf.stalk y₀) := fun hf ↦ IsDiscreteValuationRing.not_a_field _ (isField_iff_maximalIdeal_eq.mp hf); rw [← hy₀.2 _ (genericPoint_specializes y₀) heq] at hnd; exact hnd (Field.toIsField _)

private def liftGeneric {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {V : Scheme.{u}} (fV : V ⟶ Spec (.of R)) [IsIntegral V] {y₀ : V} (hy₀ : IsGenericPointOfSpecialFiber fV y₀) [IsDiscreteValuationRing (V.presheaf.stalk y₀)] :
    Spec V.functionField ⟶ (TauCeti.genericFiber R K fV).left :=
  have : IsOpenImmersion (TauCeti.genericFiberι R K fV) := TauCeti.isOpenImmersion_genericFiberι R K fV
  IsOpenImmersion.lift (TauCeti.genericFiberι R K fV) (V.fromSpecStalk (genericPoint V)) fun _ ⟨p, hp⟩ ↦ by rw [← hp, TauCeti.range_genericFiberι_of_isDiscreteValuationRing, Subsingleton.elim p (closedPoint _), Scheme.fromSpecStalk_closedPoint]; exact ne_closedPoint_of_specGen fV hy₀

private lemma exists_lift_of_isOpenImmersion {X Y Z : Scheme.{u}} (i : Z ⟶ Y) [IsOpenImmersion i] (f : X ⟶ Y) (hf : Set.range f ⊆ Set.range i) : ∃ g : X ⟶ Z, g ≫ i = f :=
  ⟨IsOpenImmersion.lift i f hf, IsOpenImmersion.lift_fac i f hf⟩

private lemma liftGeneric_fac {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {V : Scheme.{u}} (fV : V ⟶ Spec (.of R)) [IsIntegral V] {y₀ : V} (hy₀ : IsGenericPointOfSpecialFiber fV y₀) [IsDiscreteValuationRing (V.presheaf.stalk y₀)] :
    liftGeneric (K := K) fV hy₀ ≫ TauCeti.genericFiberι R K fV = V.fromSpecStalk (genericPoint V) :=
  have : IsOpenImmersion (TauCeti.genericFiberι R K fV) := TauCeti.isOpenImmersion_genericFiberι R K fV
  IsOpenImmersion.lift_fac ..

private lemma exists_liftGeneric {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {V : Scheme.{u}} (fV : V ⟶ Spec (.of R)) [IsIntegral V] {y₀ : V} (hy₀ : IsGenericPointOfSpecialFiber fV y₀) [IsDiscreteValuationRing (V.presheaf.stalk y₀)] :
    ∃ l : Spec V.functionField ⟶ (TauCeti.genericFiber R K fV).left, l ≫ TauCeti.genericFiberι R K fV = V.fromSpecStalk (genericPoint V) :=
  ⟨liftGeneric fV hy₀, liftGeneric_fac fV hy₀⟩

private lemma valuativeLift_stalk {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsIntegral Z] (z : Z)
    [IsDiscreteValuationRing (Z.presheaf.stalk z)] (φ : Spec Z.functionField ⟶ X) (hZ : Z ⟶ Y)
    (hφ : φ ≫ f = Z.fromSpecStalk (genericPoint Z) ≫ hZ) :
    ∃ l : Spec (Z.presheaf.stalk z) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap (Z.presheaf.stalk z) Z.functionField)) ≫ l = φ ∧ l ≫ f = Z.fromSpecStalk z ≫ hZ := by
  let sq : ValuativeCommSq f :=
    { R := Z.presheaf.stalk z, K := Z.functionField, domain := inferInstance, valuationRing := inferInstance
      i₁ := φ, i₂ := Z.fromSpecStalk z ≫ hZ
      commSq := ⟨by rw [hφ, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc (genericPoint_specializes z)]; rfl⟩ }
  obtain ⟨l, hl₁, hl₂⟩ := ((UniversallyClosed.eq_valuativeCriterion.le _ _ f inferInstance).1 sq).exists_lift
  exact ⟨l, hl₁, hl₂⟩

private lemma notMem_closure_compl_of_specGen {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {V : Scheme.{u}} (fV : V ⟶ Spec (.of R)) [IsIntegral V] [NoetherianSpace V] [QuasiSober V]
    {y₀ : V} (hy₀ : IsGenericPointOfSpecialFiber fV y₀) [IsDiscreteValuationRing (V.presheaf.stalk y₀)] (W_K : (TauCeti.genericFiber R K fV).left.Opens) (hξ : ∃ w, TauCeti.genericFiberι R K fV w = genericPoint V ∧ w ∈ W_K) :
    y₀ ∉ closure (TauCeti.genericFiberι R K fV '' (W_K : Set _)ᶜ) := by
  let gK := TauCeti.genericFiberι R K fV; have : IsOpenImmersion gK := TauCeti.isOpenImmersion_genericFiberι R K fV; intro hη_mem
  let C₀ := closure (gK '' (W_K : Set _)ᶜ); have hC₀ : IsClosed C₀ := isClosed_closure; have : NoetherianSpace ↥C₀ := inferInstance; have : QuasiSober ↥C₀ := hC₀.isClosedEmbedding_subtypeVal.quasiSober
  let C := irreducibleComponent (⟨y₀, hη_mem⟩ : ↥C₀); have hC : C ∈ irreducibleComponents ↥C₀ := irreducibleComponent_mem_irreducibleComponents _; let z_sub : ↥C₀ := hC.1.genericPoint; have hz_sub : IsGenericPoint z_sub C := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  have hz_range : z_sub.1 ∈ Set.range gK := by
    by_contra hnr; have hC_disj : ∀ x ∈ C, x.1 ∉ Set.range gK := fun x hx ↦ ((hz_sub.specializes hx).map continuous_subtypeVal).mem_closed gK.isOpenEmbedding.isOpen_range.isClosed_compl hnr
    let S := irreducibleComponents ↥C₀ \ {C}; let D₀ : Set ↥C₀ := ⋃₀ S; have hD₀ : IsClosed D₀ := by dsimp only [D₀]; rw [Set.sUnion_eq_biUnion]; exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion fun C' hC' ↦ isClosed_of_mem_irreducibleComponents C' hC'.1
    have hF_sub : gK '' (W_K : Set _)ᶜ ⊆ Subtype.val '' D₀ := fun x hx ↦ by
      have hxC₀ : x ∈ C₀ := subset_closure hx; obtain ⟨C', hC', hxC'⟩ := Set.mem_sUnion.mp ((sUnion_irreducibleComponents (X := ↥C₀)).ge (Set.mem_univ ⟨x, hxC₀⟩))
      exact ⟨⟨x, hxC₀⟩, Set.mem_sUnion.mpr ⟨C', ⟨hC', fun heq ↦ hC_disj ⟨x, hxC₀⟩ (heq ▸ hxC') (by obtain ⟨w, -, rfl⟩ := hx; exact ⟨w, rfl⟩)⟩, hxC'⟩, rfl⟩
    have hCD : C ⊆ D₀ := fun x hx ↦ by obtain ⟨y, hy, hyx⟩ := (hC₀.isClosedEmbedding_subtypeVal.isClosedMap D₀ hD₀).closure_subset_iff.mpr hF_sub (Subtype.coe_prop x); exact Subtype.ext hyx ▸ hy
    exact (Set.notMem_sdiff_of_mem (Set.mem_singleton C)) (mem_of_subset_sUnion_irreducibleComponents C hC S NoetherianSpace.finite_irreducibleComponents.sdiff Set.sdiff_subset hCD)
  obtain ⟨w, hw⟩ := hz_range
  have hw_not : w ∉ W_K := by
    have hcl : w ∈ closure (W_K : Set _)ᶜ := mem_closure_iff.mpr (fun U hU hwU ↦ by obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, huv⟩ := mem_closure_iff.mp z_sub.2 (gK '' U) (gK.isOpenEmbedding.isOpenMap U hU) ⟨w, hwU, hw⟩; exact ⟨v, gK.isOpenEmbedding.injective huv ▸ hu, hv⟩)
    rwa [W_K.isOpen.isClosed_compl.closure_eq] at hcl
  obtain ⟨w₀, hw₀_gen, hw₀_mem⟩ := hξ; have hne1 : genericPoint V ≠ z_sub.1 := fun heq ↦ hw_not (gK.isOpenEmbedding.injective (hw₀_gen.trans (heq.trans hw.symm)) ▸ hw₀_mem)
  have hne2 : z_sub.1 ≠ y₀ := fun heq ↦ (mem_opensRange_specAlgebraMap_iff R K _).mp (by change (gK ≫ fV) w ∈ _; rw [TauCeti.genericFiberι_toBase]; exact ⟨_, rfl⟩) ((congrArg fV (hw.trans heq)).trans hy₀.1)
  have hco : Order.coheight y₀ = 1 := WithBot.coe_injective <| by rw [← ringKrullDim_stalk_eq_coheight y₀, IsDiscreteValuationRing.ringKrullDim_eq_one]; rfl
  have lt {u v : V} (h : u ⤳ v) (hn : u ≠ v) : v < u := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h) fun h' ↦ hn ((Scheme.le_iff_specializes.mp h').antisymm h).eq.symm
  have h1 := Order.coheight_add_one_le (lt (genericPoint_specializes z_sub.1) hne1); have h2 := Order.coheight_add_one_le (lt ((hz_sub.specializes mem_irreducibleComponent).map continuous_subtypeVal) hne2)
  have h01 : (2 : ℕ∞) ≤ Order.coheight (genericPoint V) + 1 + 1 := le_trans (le_of_eq (by norm_num : (2 : ℕ∞) = 0 + 1 + 1)) (by gcongr; exact bot_le); exact absurd (((h01.trans (by gcongr)).trans h2).trans hco.le) (by decide)

private lemma lift_immersion_of_generic {X Z Y : Scheme.{u}} [IsIntegral X] (ξ : Spec X.functionField ⟶ Z) (i : Z ⟶ Y) [IsImmersion i] (h : X ⟶ Y) (hξ : ξ ≫ i = X.fromSpecStalk (genericPoint X) ≫ h) :
    ∃ (U : X.Opens) (l : U.toScheme ⟶ Z), (∀ x : X, h x ∈ Set.range i.coborderRange.ι → x ∈ U) ∧ l ≫ i = U.ι ≫ h := by
  let U : X.Opens := h ⁻¹ᵁ i.coborderRange; have h_cob : (h ∣_ i.coborderRange) ≫ i.coborderRange.ι = U.ι ≫ h := morphismRestrict_ι h i.coborderRange
  have hgenU : genericPoint X ∈ U := by
    have hpt : X.fromSpecStalk (genericPoint X) (closedPoint X.functionField) = genericPoint X := by convert X.fromSpecStalk_closedPoint (x := genericPoint X)
    have hm : h (genericPoint X) = i (ξ (closedPoint X.functionField)) := (congrArg h hpt.symm).trans (congrArg (fun (φ : Spec X.functionField ⟶ Y) ↦ φ (closedPoint X.functionField)) hξ.symm)
    change h (genericPoint X) ∈ i.coborderRange; rw [hm]; exact subset_coborder ⟨_, rfl⟩
  have : Nonempty U.toScheme := ⟨⟨genericPoint X, hgenU⟩⟩; have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let p := U.toScheme.fromSpecStalk (genericPoint U.toScheme)
  have hp_dom : IsDominant p := ⟨by rw [DenseRange, dense_iff_inter_open]; rintro O hO ⟨u, huO⟩; exact ⟨genericPoint U.toScheme, (genericPoint_specializes u).mem_open hO huO, closedPoint _, Scheme.fromSpecStalk_closedPoint⟩⟩
  have : IsSchemeTheoreticallyDominant p := IsSchemeTheoreticallyDominant.of_isDominant p
  have hp_eq : p ≫ (h ∣_ i.coborderRange) = (Spec.map U.ι.functionFieldMap ≫ ξ) ≫ i.liftCoborder := by rw [← cancel_mono i.coborderRange.ι, Category.assoc, Category.assoc, i.liftCoborder_ι, h_cob, ← Category.assoc p, ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk U.ι, Category.assoc, ← hξ, Category.assoc]
  have hker : i.liftCoborder.ker ≤ (h ∣_ i.coborderRange).ker := (Scheme.Hom.le_ker_comp _ i.liftCoborder).trans (by rw [← hp_eq]; exact (p.ker_comp_of_isSchemeTheoreticallyDominant _).le)
  refine ⟨U, IsClosedImmersion.lift i.liftCoborder (h ∣_ i.coborderRange) hker, fun x hx ↦ by rwa [Scheme.Opens.range_ι] at hx, ?_⟩
  exact (congrArg (IsClosedImmersion.lift i.liftCoborder (h ∣_ i.coborderRange) hker ≫ ·) i.liftCoborder_ι.symm).trans (by rw [← Category.assoc, IsClosedImmersion.lift_fac, h_cob])

private structure LocalBranch {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (C : SmoothProperCoverData R K A) {V₀ : Scheme.{u}} (fV₀ : V₀ ⟶ Spec (.of R)) (y₀ : V₀) (gK₀ : (TauCeti.genericFiber R K fV₀).left ⟶ A.toScheme) (i : Fin C.D.r) where
  W : V₀.Opens
  hyW : y₀ ∈ W
  hW : W.toScheme ⟶ C.D.B
  hhW : hW ≫ C.D.fB = W.ι ≫ fV₀
  gU : (TauCeti.genericFiber R K (W.ι ≫ fV₀)).left ⟶ C.D.U.toScheme
  hgU : gU ≫ C.D.U.ι = gFMap W.ι rfl ≫ gK₀ ≫ (TauCeti.leftTranslation (C.D.a i)).inv.left
  hcompat : TauCeti.genericFiberι R K (W.ι ≫ fV₀) ≫ hW = gU ≫ C.D.openIso.inv.left ≫ TauCeti.genericFiberι R K C.D.fX ≫ C.D.jXB
  lift : hW ⟨y₀, hyW⟩ ∈ Set.range C.D.jXB → ∃ (W' : V₀.Opens) (hle : W' ≤ W) (_ : y₀ ∈ W') (h' : W'.toScheme ⟶ C.X'), h' ≫ C.b ≫ C.D.jXB = V₀.homOfLE hle ≫ hW

private lemma exists_local_branch {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (C : SmoothProperCoverData R K A) {V₀ : Scheme.{u}} (fV₀ : V₀ ⟶ Spec (.of R))
    [Smooth fV₀] [IsIntegral V₀] [NoetherianSpace V₀] [QuasiSober V₀] [IsLocallyNoetherian V₀] {y₀ : V₀} (hy₀ : IsGenericPointOfSpecialFiber fV₀ y₀) [IsDiscreteValuationRing (V₀.presheaf.stalk y₀)] (gK₀ : (TauCeti.genericFiber R K fV₀).left ⟶ A.toScheme) (hgK₀ : gK₀ ≫ A.toOver.hom = (TauCeti.genericFiber R K fV₀).hom) (i : Fin C.D.r)
    (hvalid : (TauCeti.leftTranslation (C.D.a i)).inv.left (gK₀ (liftGeneric fV₀ hy₀ (closedPoint _))) ∈ C.D.U) : Nonempty (LocalBranch C fV₀ y₀ gK₀ i) := by
  let ξ₀ := genericPoint V₀; let K₀ := V₀.functionField; let cp : Spec K₀ := closedPoint K₀; have : IsOpenImmersion (TauCeti.genericFiberι R K fV₀) := TauCeti.isOpenImmersion_genericFiberι R K fV₀
  have hξ₀_ne := ne_closedPoint_of_specGen fV₀ hy₀; let liftξ := liftGeneric (K := K) fV₀ hy₀; have hliftξ : liftξ ≫ TauCeti.genericFiberι R K fV₀ = V₀.fromSpecStalk ξ₀ := IsOpenImmersion.lift_fac ..
  let τ := (TauCeti.leftTranslation (C.D.a i)).inv.left; let W_K := (gK₀ ≫ τ) ⁻¹ᵁ C.D.U; let V_i : V₀.Opens := ⟨(closure (TauCeti.genericFiberι R K fV₀ '' (W_K : Set _)ᶜ))ᶜ, isClosed_closure.isOpen_compl⟩
  have hyV_i : y₀ ∈ V_i := notMem_closure_compl_of_specGen fV₀ hy₀ W_K ⟨liftξ cp, (Scheme.Hom.comp_apply liftξ _ cp ▸ hliftξ ▸ V₀.fromSpecStalk_closedPoint), hvalid⟩
  obtain ⟨u₀, hu₀⟩ := exists_lift_of_isOpenImmersion C.D.U.ι (liftξ ≫ gK₀ ≫ τ) fun _ ⟨p, hp⟩ ↦ by rw [← hp, Scheme.Opens.range_ι, Subsingleton.elim p cp]; exact hvalid
  let φ : Spec K₀ ⟶ C.D.B := u₀ ≫ C.D.openIso.inv.left ≫ TauCeti.genericFiberι R K C.D.fX ≫ C.D.jXB
  have hφ : φ ≫ C.D.fB = V₀.fromSpecStalk ξ₀ ≫ fV₀ := by
    simp only [φ, Category.assoc, C.D.jXB_fB, TauCeti.genericFiberι_toBase]; rw [← Category.assoc C.D.openIso.inv.left, Over.w C.D.openIso.inv]; dsimp only [Over.mk_hom]
    rw [Category.assoc, reassoc_of% hu₀, ← Category.assoc τ, Over.w (TauCeti.leftTranslation (C.D.a i)).inv, ← Category.assoc gK₀, hgK₀, ← TauCeti.genericFiberι_toBase, reassoc_of% hliftξ]
  have : IsProper C.D.fB := C.D.proper_fB; obtain ⟨l, hl₁, hl₂⟩ := valuativeLift_stalk C.D.fB y₀ φ fV₀ hφ
  obtain ⟨U_i, hy₀U_i, h_i, hl_spread, hhU_i⟩ := spread_out_of_isGermInjective' fV₀ C.D.fB l hl₂
  let W := U_i ⊓ V_i; have hyW : y₀ ∈ W := ⟨hy₀U_i, hyV_i⟩; let hW : W.toScheme ⟶ C.D.B := V₀.homOfLE inf_le_left ≫ h_i; have hhW : hW ≫ C.D.fB = W.ι ≫ fV₀ := by rw [Category.assoc, hhU_i, Scheme.homOfLE_ι_assoc]
  have hgU_range : Set.range (gFMap W.ι rfl ≫ gK₀ ≫ τ) ⊆ Set.range C.D.U.ι := by
    rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; have hyV : (TauCeti.genericFiberι R K (W.ι ≫ fV₀) ≫ W.ι) z ∈ V_i := (TauCeti.genericFiberι R K (W.ι ≫ fV₀) z).2.2
    have hm : fV₀ ((TauCeti.genericFiberι R K (W.ι ≫ fV₀) ≫ W.ι) z) ∈ (Spec.algebraMap R K).opensRange := by rw [← Scheme.Hom.comp_apply, Category.assoc, TauCeti.genericFiberι_toBase]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := (TauCeti.range_genericFiberι_of_isDiscreteValuationRing R K fV₀).ge ((mem_opensRange_specAlgebraMap_iff R K _).mp hm); have hw_mem : w ∈ W_K := by by_contra hnw; exact hyV (subset_closure ⟨w, hnw, hw⟩)
    have hz_eq : gFMap (K := K) W.ι rfl z = w := (TauCeti.genericFiberι R K fV₀).isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, gFMap_ι, hw.symm])
    change (gK₀ ≫ τ) (gFMap W.ι rfl z) ∈ C.D.U; rw [hz_eq]; exact hw_mem
  obtain ⟨gU, hgU⟩ := exists_lift_of_isOpenImmersion C.D.U.ι (gFMap W.ι rfl ≫ gK₀ ≫ τ) hgU_range
  have : Nonempty W.toScheme := ⟨⟨y₀, hyW⟩⟩; have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι; have : IsOpenImmersion (TauCeti.genericFiberι R K (W.ι ≫ fV₀)) := TauCeti.isOpenImmersion_genericFiberι R K _; have : IsReduced (TauCeti.genericFiber R K (W.ι ≫ fV₀)).left := isReduced_of_isOpenImmersion (TauCeti.genericFiberι R K (W.ι ≫ fV₀))
  obtain ⟨j, hj_fac, _⟩ : ∃ j : Spec K₀ ⟶ (TauCeti.genericFiber R K (W.ι ≫ fV₀)).left, j ≫ TauCeti.genericFiberι R K (W.ι ≫ fV₀) = W.fromSpecStalkOfMem ξ₀ ((genericPoint_specializes y₀).mem_open W.isOpen hyW) ∧ IsDominant j := by
    obtain ⟨j, hj⟩ := exists_lift_of_isOpenImmersion (TauCeti.genericFiberι R K (W.ι ≫ fV₀)) (W.fromSpecStalkOfMem ξ₀ ((genericPoint_specializes y₀).mem_open W.isOpen hyW)) (by rintro _ ⟨p, rfl⟩; rw [TauCeti.range_genericFiberι_of_isDiscreteValuationRing]; change (W.ι ≫ fV₀) _ ≠ _; rw [Scheme.Hom.comp_apply, show W.ι (W.fromSpecStalkOfMem ξ₀ _ p) = ξ₀ from (congrArg (fun (q : Spec (V₀.presheaf.stalk ξ₀) ⟶ V₀) ↦ q p) (Scheme.Opens.fromSpecStalkOfMem_ι W ξ₀ _)).trans (by rw [Subsingleton.elim p (closedPoint _), V₀.fromSpecStalk_closedPoint])]; exact hξ₀_ne)
    exact ⟨j, hj, ⟨by rw [DenseRange, dense_iff_inter_open]; rintro O hO ⟨x, hxO⟩; let m := TauCeti.genericFiberι R K (W.ι ≫ fV₀) ≫ W.ι; obtain ⟨y, hyO, hyξ⟩ := (genericPoint_specializes (m x)).mem_open (m.isOpenEmbedding.isOpenMap _ hO) ⟨x, hxO, rfl⟩; refine ⟨y, hyO, ⟨cp, m.isOpenEmbedding.injective ?_⟩⟩; rw [← Scheme.Hom.comp_apply, ← Category.assoc, hj, Scheme.Opens.fromSpecStalkOfMem_ι, V₀.fromSpecStalk_closedPoint]; exact hyξ.symm⟩⟩
  have hcompat : TauCeti.genericFiberι R K (W.ι ≫ fV₀) ≫ hW = gU ≫ C.D.openIso.inv.left ≫ TauCeti.genericFiberι R K C.D.fX ≫ C.D.jXB := by
    have : IsSeparated C.D.fB := inferInstance; refine ext_of_isDominant_of_isSeparated C.D.fB ?_ j ?_
    · rw [Category.assoc, hhW, TauCeti.genericFiberι_toBase]; simp only [Category.assoc, C.D.jXB_fB, TauCeti.genericFiberι_toBase]
      rw [← Category.assoc C.D.openIso.inv.left, Over.w C.D.openIso.inv]; dsimp only [Over.mk_hom]; simp only [Category.assoc]
      rw [reassoc_of% hgU, reassoc_of% (Over.w (TauCeti.leftTranslation (C.D.a i)).inv), reassoc_of% hgK₀, ← Category.assoc (gFMap W.ι rfl), Over.w]
    · have hlhs : j ≫ TauCeti.genericFiberι R K (W.ι ≫ fV₀) ≫ hW = φ := by
        have hUi_fac : U_i.fromSpecStalkOfMem ξ₀ ((genericPoint_specializes y₀).mem_open U_i.isOpen hy₀U_i) = Spec.map (CommRingCat.ofHom (algebraMap (V₀.presheaf.stalk y₀) K₀)) ≫ U_i.fromSpecStalkOfMem y₀ hy₀U_i := by rw [← cancel_mono U_i.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y₀)]; congr 2
        rw [reassoc_of% hj_fac]; dsimp only [hW]; rw [← Category.assoc (W.fromSpecStalkOfMem ξ₀ _), show W.fromSpecStalkOfMem ξ₀ _ ≫ V₀.homOfLE inf_le_left = U_i.fromSpecStalkOfMem ξ₀ ((genericPoint_specializes y₀).mem_open U_i.isOpen hy₀U_i) by rw [← cancel_mono U_i.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι], hUi_fac, Category.assoc, ← hl_spread, hl₁]
      have hj_eq : j ≫ gFMap W.ι rfl = liftξ := by rw [← cancel_mono (TauCeti.genericFiberι R K fV₀), Category.assoc, gFMap_ι, ← Category.assoc, hj_fac, Scheme.Opens.fromSpecStalkOfMem_ι, hliftξ]
      have hrhs : j ≫ gU = u₀ := by rw [← cancel_mono C.D.U.ι, Category.assoc, hgU, ← Category.assoc, hj_eq, hu₀]
      rw [hlhs, reassoc_of% hrhs]
  refine ⟨⟨W, hyW, hW, hhW, gU, hgU, hcompat, fun hy_range ↦ ?_⟩⟩
  have hηW_sp : IsGenericPointOfSpecialFiber (W.ι ≫ fV₀) ⟨y₀, hyW⟩ := ⟨hy₀.1, fun z hz hfz ↦ W.ι.isOpenEmbedding.injective (hy₀.2 _ (hz.map W.ι.continuous) hfz)⟩
  have : IsDomain (W.toScheme.presheaf.stalk ⟨y₀, hyW⟩) := isDomain_stalk_of_smooth_dvr (W.ι ≫ fV₀) ⟨y₀, hyW⟩; have : IsDiscreteValuationRing (W.toScheme.presheaf.stalk ⟨y₀, hyW⟩) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber (W.ι ≫ fV₀) hηW_sp
  obtain ⟨liftW, hliftW⟩ := exists_liftGeneric (K := K) (W.ι ≫ fV₀) hηW_sp; have : IsImmersion C.D.jXB := C.D.immersion_jXB
  have hξW : (liftW ≫ gU ≫ C.D.openIso.inv.left ≫ TauCeti.genericFiberι R K C.D.fX) ≫ C.D.jXB = W.toScheme.fromSpecStalk (genericPoint W.toScheme) ≫ hW := by simp only [Category.assoc]; rw [← hcompat, reassoc_of% hliftW]
  obtain ⟨U', hX', hU'_cob, hhX'⟩ := lift_immersion_of_generic _ C.D.jXB hW hξW; have hyU' : (⟨y₀, hyW⟩ : W.toScheme) ∈ U' := hU'_cob _ (by rw [Scheme.Opens.range_ι]; exact subset_coborder hy_range)
  have : Nonempty U'.toScheme := ⟨⟨⟨y₀, hyW⟩, hyU'⟩⟩; have : IsIntegral U'.toScheme := isIntegral_of_isOpenImmersion U'.ι; have : IsOpenImmersion (TauCeti.genericFiberι R K (U'.ι ≫ W.ι ≫ fV₀)) := TauCeti.isOpenImmersion_genericFiberι R K _
  have hηU'_sp : IsGenericPointOfSpecialFiber (U'.ι ≫ W.ι ≫ fV₀) ⟨⟨y₀, hyW⟩, hyU'⟩ := ⟨hy₀.1, fun z hz hfz ↦ (U'.ι ≫ W.ι).isOpenEmbedding.injective (hy₀.2 _ (hz.map (U'.ι ≫ W.ι).continuous) hfz)⟩
  have : IsDomain (U'.toScheme.presheaf.stalk ⟨⟨y₀, hyW⟩, hyU'⟩) := isDomain_stalk_of_smooth_dvr (U'.ι ≫ W.ι ≫ fV₀) ⟨⟨y₀, hyW⟩, hyU'⟩; have : IsDiscreteValuationRing (U'.toScheme.presheaf.stalk ⟨⟨y₀, hyW⟩, hyU'⟩) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hηU'_sp
  obtain ⟨liftU', hliftU'⟩ := exists_liftGeneric (K := K) (U'.ι ≫ W.ι ≫ fV₀) hηU'_sp
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Spec U'.toScheme.functionField ⟶ C.X', φ' ≫ C.b = U'.toScheme.fromSpecStalk (genericPoint U'.toScheme) ≫ hX' := ⟨liftU' ≫ gFMap U'.ι rfl ≫ gU ≫ C.D.openIso.inv.left ≫ C.bK.inv.left ≫ TauCeti.genericFiberι R K (C.X' ↘ Spec (.of R)), by
    rw [← cancel_mono C.D.jXB]; simp only [Category.assoc, hhX']
    rw [reassoc_of% C.bK_comp.symm, ← Category.assoc C.bK.inv.left, ← Over.comp_left, C.bK.inv_hom_id, Over.id_left, Category.id_comp, ← hcompat, reassoc_of% gFMap_ι, ← Category.assoc liftU', hliftU']⟩
  have hV₀_inj : V₀.IsGermInjectiveAt y₀ := inferInstance
  have : U'.toScheme.IsGermInjectiveAt ⟨⟨y₀, hyW⟩, hyU'⟩ := (isGermInjectiveAt_iff_of_isOpenImmersion (f := U'.ι ≫ W.ι) (x := (⟨⟨y₀, hyW⟩, hyU'⟩ : U'.toScheme))).mp hV₀_inj
  obtain ⟨l', hl'₁, hl'₂⟩ := valuativeLift_stalk C.b (⟨⟨y₀, hyW⟩, hyU'⟩ : U'.toScheme) φ' hX' hφ'
  obtain ⟨U'', hyU'', h'', -, hh''⟩ := spread_out_of_isGermInjective' hX' C.b l' hl'₂; let fop : U'.toScheme ⟶ V₀ := U'.ι ≫ W.ι
  have hsub : fop ''ᵁ U'' ≤ W := fun _ hz ↦ by rcases hz with ⟨y, _, rfl⟩; exact y.1.2
  have hle_eq : (fop.isoImage U'').inv ≫ U''.ι ≫ U'.ι = V₀.homOfLE hsub := by
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι]; exact Scheme.Hom.isoImage_inv_ι fop U''
  refine ⟨fop ''ᵁ U'', hsub, ⟨⟨⟨y₀, hyW⟩, hyU'⟩, hyU'', rfl⟩, (fop.isoImage U'').inv ≫ h'', ?_⟩
  simp only [Category.assoc]; rw [reassoc_of% hh'', hhX', ← Category.assoc U''.ι, ← Category.assoc (fop.isoImage U'').inv, hle_eq]

/-- **Theorem 1 (BLR §4.3 codimension-1 translate extension):** over a strictly henselian DVR `R`, for any smooth `R`-scheme `Y`, generic morphism `gK : Y_K ⟶ A`, and generic point `y₀` of `Y_s`,
there exist a translate index `i₀`, an open `U ∋ y₀`, and an `R`-morphism `f : U ⟶ C.M.W` whose generic fibre matches `gK ≫ (leftTranslation (C.D.a i₀)).inv`. -/
theorem exists_translate_extension_at_specialFiber_generic {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (C : SmoothProperCoverData R K A) {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) [Smooth fY] (gK : (Over.pullback (Spec.algebraMap R K)).obj (Over.mk fY) ⟶ A.toOver) {y₀ : Y} (hy₀ : IsGenericPointOfSpecialFiber fY y₀) :
    ∃ (i₀ : Fin C.D.r) (U : Y.Opens) (_ : y₀ ∈ U) (f : U.toScheme ⟶ C.M.W) (hf : f ≫ (C.M.W ↘ Spec (.of R)) = U.ι ≫ fY),
      ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf : Over.mk (U.ι ≫ fY) ⟶ Over.mk (C.M.W ↘ Spec (.of R)))).left ≫ C.M.genericIso.hom.left ≫ C.M.U.ι =
      ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk U.ι rfl : Over.mk (U.ι ≫ fY) ⟶ Over.mk fY)).left ≫ gK.left ≫ (TauCeti.leftTranslation (C.D.a i₀)).inv.left := by
  classical
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian fY; have : ∀ y : Y, IsDomain (Y.presheaf.stalk y) := isDomain_stalk_of_smooth_dvr fY
  obtain ⟨V₀, hyV₀, hV₀, hV₀_int⟩ := exists_affine_isIntegral_mem y₀; let fV₀ : V₀.toScheme ⟶ Spec (.of R) := V₀.ι ≫ fY; let η₀ : V₀.toScheme := ⟨y₀, hyV₀⟩
  have hη₀ : IsGenericPointOfSpecialFiber fV₀ η₀ := ⟨hy₀.1, fun z hz hfz ↦ V₀.ι.isOpenEmbedding.injective (hy₀.2 _ (hz.map V₀.ι.continuous) hfz)⟩
  have : IsDomain (V₀.toScheme.presheaf.stalk η₀) := isDomain_stalk_of_smooth_dvr fV₀ η₀; have : IsDiscreteValuationRing (V₀.toScheme.presheaf.stalk η₀) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber fV₀ hη₀
  have : IsLocallyNoetherian V₀.toScheme := LocallyOfFiniteType.isLocallyNoetherian fV₀; have : IsNoetherianRing Γ(Y, V₀) := IsLocallyNoetherian.component_noetherian ⟨V₀, hV₀⟩; have : NoetherianSpace V₀.toScheme := noetherianSpace_of_isAffineOpen V₀ hV₀
  let gK₀ : (TauCeti.genericFiber R K fV₀).left ⟶ A.toScheme := gFMap (K := K) V₀.ι rfl ≫ gK.left; have hgK₀ : gK₀ ≫ A.toOver.hom = (TauCeti.genericFiber R K fV₀).hom := by change gFMap (K := K) V₀.ι rfl ≫ gK.left ≫ A.toOver.hom = _; rw [Over.w gK]; exact Over.w _
  let liftξ := liftGeneric (K := K) fV₀ hη₀; let Valid (i : Fin C.D.r) : Prop := (TauCeti.leftTranslation (C.D.a i)).inv.left (gK₀ (liftξ (closedPoint _))) ∈ C.D.U; have hbr := fun i hi ↦ exists_local_branch C fV₀ hη₀ gK₀ hgK₀ i hi
  let W_op (i : Fin C.D.r) : V₀.toScheme.Opens := if h : Valid i then (hbr i h).some.W else ⊤
  let W'_op (i : Fin C.D.r) : V₀.toScheme.Opens := if h : Valid i then let b := (hbr i h).some; if hyr : b.hW ⟨η₀, b.hyW⟩ ∈ Set.range C.D.jXB then (b.lift hyr).choose else ⊤ else ⊤
  let V₁ : V₀.toScheme.Opens := ⟨(⋂ i, (W_op i : Set _)) ∩ (⋂ i, (W'_op i : Set _)), (isOpen_iInter_of_finite fun i ↦ (W_op i).isOpen).inter (isOpen_iInter_of_finite fun i ↦ (W'_op i).isOpen)⟩
  have hηV₁ : η₀ ∈ V₁ := ⟨Set.mem_iInter.mpr fun i ↦ by dsimp [W_op]; split_ifs with h <;> first | exact (hbr i h).some.hyW | trivial, Set.mem_iInter.mpr fun i ↦ by dsimp [W'_op]; split_ifs with h hyr <;> first | exact ((hbr i h).some.lift hyr).choose_spec.choose_spec.choose | trivial⟩
  let fV₁ : V₁.toScheme ⟶ Spec (.of R) := V₁.ι ≫ fV₀; have : IsLocallyNoetherian (TauCeti.specialFiber R fV₁).left := LocallyOfFiniteType.isLocallyNoetherian (TauCeti.specialFiber R fV₁).hom; have : Smooth (TauCeti.specialFiber R fV₁).hom := by rw [TauCeti.specialFiber_hom]; infer_instance
  have : ∀ x : (TauCeti.specialFiber R fV₁).left, IsDomain ((TauCeti.specialFiber R fV₁).left.presheaf.stalk x) := fun x ↦ by have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (TauCeti.specialFiber R fV₁).hom x; infer_instance
  obtain ⟨ηs, hηs⟩ : (⟨η₀, hηV₁⟩ : V₁.toScheme) ∈ Set.range (TauCeti.specialFiberι R fV₁) := by rw [TauCeti.range_specialFiberι]; exact hy₀.1
  obtain ⟨Os, hηsOs, -, hOs_int⟩ := exists_affine_isIntegral_mem ηs
  have hgen_eq : genericPoint Os.toScheme = ⟨ηs, hηsOs⟩ := by
    let g := Os.ι ≫ TauCeti.specialFiberι R fV₁ ≫ V₁.ι ≫ V₀.ι; have hgn : g ⟨ηs, hηsOs⟩ = y₀ := by change V₀.ι (V₁.ι (TauCeti.specialFiberι R fV₁ ηs)) = y₀; rw [hηs]; rfl
    have hge : g (genericPoint Os.toScheme) = y₀ := hy₀.2 _ (hgn ▸ (genericPoint_specializes (α := Os.toScheme) ⟨ηs, hηsOs⟩).map g.continuous) (by have hm : TauCeti.specialFiberι R fV₁ (Os.ι (genericPoint Os.toScheme)) ∈ Set.range (TauCeti.specialFiberι R fV₁) := ⟨_, rfl⟩; rwa [TauCeti.range_specialFiberι] at hm)
    have h1 := hge.trans hgn.symm; simp only [g, Scheme.Hom.comp_apply] at h1; exact Os.ι.isOpenEmbedding.injective ((TauCeti.isClosedImmersion_specialFiberι R fV₁).isClosedEmbedding.injective (V₁.ι.isOpenEmbedding.injective (V₀.ι.isOpenEmbedding.injective h1)))
  obtain ⟨x, hxOs, s, hs1, hs2⟩ := (dense_specialFiber_sections_of_smooth fV₁).inter_open_nonempty Os Os.isOpen ⟨ηs, hηsOs⟩
  have hηs_sp : (⟨η₀, hηV₁⟩ : V₁.toScheme) ⤳ s (closedPoint R) := by have hsp := (genericPoint_specializes (α := Os.toScheme) ⟨x, hxOs⟩).map Os.ι.continuous; rw [hgen_eq] at hsp; exact hηs ▸ hs2 ▸ hsp.map (TauCeti.specialFiberι R fV₁).continuous
  let sK : Spec (.of K) ⟶ (TauCeti.genericFiber R K fV₁).left := pullback.lift (Spec.algebraMap R K ≫ s) (𝟙 _) (by simp [Category.assoc, hs1])
  let x_s : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Over.homMk (sK ≫ gFMap (K := K) V₁.ι rfl ≫ gK₀) (by dsimp; rw [Category.assoc, Category.assoc, hgK₀]; change sK ≫ gFMap V₁.ι rfl ≫ ((Over.pullback (Spec.algebraMap R K)).obj (Over.mk fV₀)).hom = _; rw [Over.w ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk V₁.ι rfl : Over.mk fV₁ ⟶ Over.mk fV₀))]; exact pullback.lift_snd ..)
  obtain ⟨i₀, t, ht, tK, htK, htK_U⟩ := C.section_lift x_s
  have hi₀_valid : Valid i₀ := by
    let cK : Spec (.of K) := closedPoint K
    have hm : (x_s.left ≫ (TauCeti.leftTranslation (C.D.a i₀)).inv.left) cK ∈ C.M.U := by rw [← congrArg (· cK) htK_U]; exact (C.M.genericIso.hom.left (tK cK)).2
    have hs_mem : gFMap V₁.ι rfl (sK cK) ∈ (gK₀ ≫ (TauCeti.leftTranslation (C.D.a i₀)).inv.left) ⁻¹ᵁ C.D.U := C.MU_eq ▸ hm
    have : IsOpenImmersion (TauCeti.genericFiberι R K fV₀) := TauCeti.isOpenImmersion_genericFiberι R K fV₀; have h_emb := (TauCeti.genericFiberι R K fV₀).isOpenEmbedding
    have hsp0 : (TauCeti.genericFiberι R K fV₀) (liftξ (closedPoint _)) ⤳ (TauCeti.genericFiberι R K fV₀) (gFMap V₁.ι rfl (sK cK)) := by
      have h1 : (TauCeti.genericFiberι R K fV₀) (liftξ (closedPoint _)) = genericPoint V₀.toScheme := by
        rw [← Scheme.Hom.comp_apply (liftGeneric (K := K) fV₀ hη₀) _ (closedPoint _), liftGeneric_fac]; convert V₀.toScheme.fromSpecStalk_closedPoint (x := genericPoint V₀.toScheme)
      rw [h1, ← Scheme.Hom.comp_apply (gFMap V₁.ι rfl), gFMap_ι]; exact genericPoint_specializes _
    have hsp1 : liftξ (closedPoint _) ⤳ gFMap V₁.ι rfl (sK cK) := h_emb.isInducing.specializes_iff.mp hsp0
    exact hsp1.mem_open ((gK₀ ≫ (TauCeti.leftTranslation (C.D.a i₀)).inv.left) ⁻¹ᵁ C.D.U).isOpen hs_mem
  let br := (hbr i₀ hi₀_valid).some; have hleW : V₁ ≤ br.W := fun z hz ↦ by simpa [W_op, hi₀_valid, br] using Set.mem_iInter.mp hz.1 i₀
  let inclW : V₁.toScheme ⟶ br.W.toScheme := V₀.toScheme.homOfLE hleW; have hinclW : inclW ≫ br.W.ι ≫ fV₀ = fV₁ := by rw [← Category.assoc, Scheme.homOfLE_ι]
  have : IsOpenImmersion (Spec.algebraMap R K) := TauCeti.isOpenImmersion_Spec_map_fractionRing R K; have : IsDominant (Spec.algebraMap R K) := AlgebraicGeometry.isDominant_of_isOpenImmersion (Spec.algebraMap R K)
  have : IsProper C.D.fB := C.D.proper_fB; have : IsSeparated C.D.fB := inferInstance; have : IsImmersion C.D.jXB := C.D.immersion_jXB; have hsK_fst : sK ≫ TauCeti.genericFiberι R K fV₁ = Spec.algebraMap R K ≫ s := pullback.lift_fst ..
  have hs_eq : s ≫ inclW ≫ br.hW = t ≫ C.jMX' ≫ C.b ≫ C.D.jXB := by
    refine ext_of_isDominant_of_isSeparated C.D.fB ?_ (Spec.algebraMap R K) ?_
    · rw [Category.assoc, Category.assoc, br.hhW, Scheme.homOfLE_ι_assoc, hs1, Category.assoc, Category.assoc, Category.assoc C.b, C.D.jXB_fB, C.hb, C.jMX'_comp, ht]
    · have hU_eq : tK ≫ C.ιK.hom.left ≫ C.bK.hom.left ≫ C.D.openIso.hom.left = sK ≫ gFMap inclW hinclW ≫ br.gU := by
        rw [← cancel_mono C.D.U.ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← C.generic_compat, htK_U, Category.assoc, br.hgU]
        change (sK ≫ gFMap V₁.ι rfl ≫ gK₀) ≫ _ = _; rw [Category.assoc sK]; congr 1; rw [Category.assoc (gFMap V₁.ι rfl), ← Category.assoc (gFMap inclW hinclW)]; congr 1; rw [← Over.comp_left, ← Functor.map_comp]
        exact congrArg (fun x ↦ ((Over.pullback (Spec.algebraMap R K)).map x).left) (Over.OverMorphism.ext (Scheme.homOfLE_ι V₀.toScheme hleW).symm)
      calc Spec.algebraMap R K ≫ s ≫ inclW ≫ br.hW = (sK ≫ TauCeti.genericFiberι R K fV₁) ≫ inclW ≫ br.hW := by rw [hsK_fst, Category.assoc]
        _ = sK ≫ gFMap inclW hinclW ≫ TauCeti.genericFiberι R K (br.W.ι ≫ fV₀) ≫ br.hW := by rw [Category.assoc sK, ← Category.assoc (TauCeti.genericFiberι R K fV₁), ← gFMap_ι (K := K) inclW hinclW, Category.assoc]
        _ = (sK ≫ gFMap inclW hinclW ≫ br.gU) ≫ C.D.openIso.inv.left ≫ TauCeti.genericFiberι R K C.D.fX ≫ C.D.jXB := by rw [br.hcompat]; simp only [Category.assoc]
        _ = (tK ≫ C.ιK.hom.left ≫ C.bK.hom.left ≫ C.D.openIso.hom.left) ≫ C.D.openIso.inv.left ≫ TauCeti.genericFiberι R K C.D.fX ≫ C.D.jXB := by rw [← hU_eq]
        _ = tK ≫ C.ιK.hom.left ≫ C.bK.hom.left ≫ TauCeti.genericFiberι R K C.D.fX ≫ C.D.jXB := by simp only [Category.assoc]; rw [← Category.assoc C.D.openIso.hom.left, ← Over.comp_left, C.D.openIso.hom_inv_id, Over.id_left, Category.id_comp]
        _ = Spec.algebraMap R K ≫ t ≫ C.jMX' ≫ C.b ≫ C.D.jXB := by rw [reassoc_of% C.bK_comp, reassoc_of% C.ιK_comp, reassoc_of% htK]
  have hη_in_cob : br.hW ⟨η₀, br.hyW⟩ ∈ C.D.jXB.coborderRange := (congrArg br.hW (br.W.ι.isOpenEmbedding.injective (by change (inclW ≫ br.W.ι) ⟨η₀, hηV₁⟩ = br.W.ι ⟨η₀, br.hyW⟩; rw [Scheme.homOfLE_ι]; rfl))) ▸ (((hηs_sp.map inclW.continuous).map br.hW.continuous).trans (Specializes.of_eq (congrArg (fun (φ : Spec (.of R) ⟶ C.D.B) ↦ φ (closedPoint R)) hs_eq))).mem_open C.D.jXB.coborderRange.isOpen (subset_coborder ⟨_, rfl⟩)
  have hη_in_cl : br.hW ⟨η₀, br.hyW⟩ ∈ closure (Set.range C.D.jXB) := by
    have hsp := genericPoint_specializes η₀
    obtain ⟨z, hz⟩ := (TauCeti.range_genericFiberι_of_isDiscreteValuationRing R K (br.W.ι ≫ fV₀)).ge (fun heq ↦ ne_closedPoint_of_specGen fV₀ hη₀ heq : (br.W.ι ≫ fV₀) ⟨genericPoint V₀, hsp.mem_open br.W.isOpen br.hyW⟩ ≠ closedPoint R)
    have hpt : br.hW ⟨genericPoint V₀, hsp.mem_open br.W.isOpen br.hyW⟩ = (TauCeti.genericFiberι R K (br.W.ι ≫ fV₀) ≫ br.hW) z := by rw [← hz]; rfl
    exact ((br.W.ι.isOpenEmbedding.isInducing.specializes_iff (x := ⟨genericPoint V₀, hsp.mem_open br.W.isOpen br.hyW⟩) (y := ⟨η₀, br.hyW⟩)).mp hsp |>.map br.hW.continuous).mem_closed isClosed_closure (subset_closure (s := Set.range C.D.jXB) (by rw [hpt, br.hcompat]; exact ⟨_, rfl⟩))
  have hη_range : br.hW ⟨η₀, br.hyW⟩ ∈ Set.range C.D.jXB := by
    by_contra hnr; have hO : IsOpen (C.D.jXB.coborderRange.ι '' (Set.range C.D.jXB.liftCoborder)ᶜ) := C.D.jXB.coborderRange.ι.isOpenEmbedding.isOpenMap _ (IsClosedImmersion.isClosedEmbedding _ |>.isClosed_range.isOpen_compl)
    have hnot : (⟨br.hW ⟨η₀, br.hyW⟩, hη_in_cob⟩ : C.D.jXB.coborderRange.toScheme) ∉ Set.range C.D.jXB.liftCoborder := by
      rintro ⟨z', hz'⟩; refine hnr ⟨z', ?_⟩
      rw [← C.D.jXB.liftCoborder_ι, Scheme.Hom.comp_apply]; exact congrArg C.D.jXB.coborderRange.ι hz'
    have hz0 : ∃ z, z ∈ (Set.range C.D.jXB.liftCoborder)ᶜ ∧ C.D.jXB.coborderRange.ι z = br.hW ⟨η₀, br.hyW⟩ := ⟨⟨br.hW ⟨η₀, br.hyW⟩, hη_in_cob⟩, hnot, rfl⟩
    obtain ⟨y, hyO, w, hw⟩ := mem_closure_iff.mp hη_in_cl _ hO hz0; obtain ⟨z, hz, hzy⟩ := hyO
    exact hz ⟨w, C.D.jXB.coborderRange.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, C.D.jXB.liftCoborder_ι, hw, hzy])⟩
  let S₁ := br.lift hη_range
  have hleV₁ : V₁ ≤ S₁.choose := fun z hz ↦ by have hz' := Set.mem_iInter.mp hz.2 i₀; dsimp only [W'_op] at hz'; split_ifs at hz'; exact hz'
  let h' := S₁.choose_spec.choose_spec.choose_spec.choose; let hh' := S₁.choose_spec.choose_spec.choose_spec.choose_spec; let h'_V₁ : V₁.toScheme ⟶ C.X' := V₀.toScheme.homOfLE hleV₁ ≫ h'
  have hle_eq : V₀.toScheme.homOfLE hleV₁ ≫ V₀.toScheme.homOfLE S₁.choose_spec.choose = inclW := by rw [← cancel_mono br.W.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have hh'_V₁ : h'_V₁ ≫ C.b ≫ C.D.jXB = inclW ≫ br.hW := by dsimp only [h'_V₁]; rw [Category.assoc, hh', ← Category.assoc (V₀.toScheme.homOfLE hleV₁), hle_eq]
  have hs_X'_base : s ≫ h'_V₁ ≫ (C.X' ↘ Spec (.of R)) = t ≫ C.jMX' ≫ (C.X' ↘ Spec (.of R)) := by
    rw [← C.hb, ← C.D.jXB_fB, ← Category.assoc C.b C.D.jXB C.D.fB, ← Category.assoc h'_V₁ (C.b ≫ C.D.jXB) C.D.fB, hh'_V₁, Category.assoc, Category.assoc, br.hhW, Scheme.homOfLE_ι_assoc, hs1, C.D.jXB_fB, C.hb, C.jMX'_comp, ht]
  have hs_X' : s ≫ h'_V₁ = t ≫ C.jMX' := by
    have : IsSeparated (C.X' ↘ Spec (.of R)) := inferInstance; refine ext_of_isDominant_of_isSeparated (C.X' ↘ Spec (.of R)) (by simpa [Category.assoc] using hs_X'_base) (Spec.algebraMap R K) ?_
    have hK₁ : (Spec.algebraMap R K ≫ s ≫ h'_V₁) ≫ (C.X' ↘ Spec (.of R)) = 𝟙 (Spec (.of K)) ≫ Spec.algebraMap R K := by rw [Category.assoc, Category.assoc, hs_X'_base, C.jMX'_comp, ht, Category.comp_id, Category.id_comp]
    have hK₂ : (Spec.algebraMap R K ≫ t ≫ C.jMX') ≫ (C.X' ↘ Spec (.of R)) = 𝟙 (Spec (.of K)) ≫ Spec.algebraMap R K := by rw [Category.assoc, Category.assoc, C.jMX'_comp, ht, Category.comp_id, Category.id_comp]
    have hK_eq : pullback.lift (Spec.algebraMap R K ≫ s ≫ h'_V₁) (𝟙 _) hK₁ = pullback.lift (Spec.algebraMap R K ≫ t ≫ C.jMX') (𝟙 _) hK₂ := by
      rw [← cancel_mono C.bK.hom.left, ← cancel_mono (TauCeti.genericFiberι R K C.D.fX), ← cancel_mono C.D.jXB, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      rw [reassoc_of% C.bK_comp, ← Category.assoc _ (TauCeti.genericFiberι R K (C.X' ↘ Spec (.of R))), ← Category.assoc _ (TauCeti.genericFiberι R K (C.X' ↘ Spec (.of R))), pullback.lift_fst, pullback.lift_fst, Category.assoc, Category.assoc s, hh'_V₁, Category.assoc, Category.assoc, hs_eq]
    have hfst := congrArg (· ≫ TauCeti.genericFiberι R K (C.X' ↘ Spec (.of R))) hK_eq; rwa [pullback.lift_fst, pullback.lift_fst] at hfst
  have hη_in_M : h'_V₁ ⟨η₀, hηV₁⟩ ∈ C.jMX'.opensRange := (hηs_sp.map h'_V₁.continuous).mem_open C.jMX'.opensRange.isOpen (by rw [← Scheme.Hom.comp_apply s h'_V₁ (closedPoint R), hs_X']; exact ⟨_, rfl⟩)
  let fop : V₁.toScheme ⟶ Y := V₁.ι ≫ V₀.ι; let U : Y.Opens := fop ''ᵁ (h'_V₁ ⁻¹ᵁ C.jMX'.opensRange); let uM : U.toScheme ⟶ V₁.toScheme := (fop.isoImage _).inv ≫ (h'_V₁ ⁻¹ᵁ C.jMX'.opensRange).ι; have huM : uM ≫ fop = U.ι := by rw [Category.assoc, Scheme.Hom.isoImage_inv_ι]
  obtain ⟨f, hf_jMX'⟩ := exists_lift_of_isOpenImmersion C.jMX' (uM ≫ h'_V₁) fun _ ⟨x, hx⟩ ↦ by rw [← hx]; exact ((fop.isoImage _).inv x).2
  have hf : f ≫ (C.M.W ↘ Spec (.of R)) = U.ι ≫ fY := by
    rw [← C.jMX'_comp, ← Category.assoc, hf_jMX', Category.assoc, ← C.hb, ← C.D.jXB_fB, ← Category.assoc C.b C.D.jXB C.D.fB, ← Category.assoc h'_V₁ (C.b ≫ C.D.jXB) C.D.fB, hh'_V₁, Category.assoc inclW, br.hhW, ← Category.assoc inclW, Scheme.homOfLE_ι, ← Category.assoc uM]
    change ((uM ≫ V₁.ι) ≫ V₀.ι) ≫ fY = U.ι ≫ fY; rw [Category.assoc uM V₁.ι V₀.ι]; exact congrArg (· ≫ fY) huM
  refine ⟨i₀, U, ⟨⟨η₀, hηV₁⟩, hη_in_M, rfl⟩, f, hf, ?_⟩; rw [C.generic_compat]
  have hcomp_eq : uM ≫ h'_V₁ ≫ C.b ≫ C.D.jXB = (uM ≫ inclW) ≫ br.hW := by rw [hh'_V₁, Category.assoc uM]
  have hinclM : (uM ≫ inclW) ≫ br.W.ι ≫ fV₀ = U.ι ≫ fY := by dsimp only [inclW, fV₀]; rw [Category.assoc uM, Scheme.homOfLE_ι_assoc, ← Category.assoc uM, ← Category.assoc (uM ≫ V₁.ι)]; exact congrArg (· ≫ fY) (by rw [Category.assoc uM]; exact huM)
  have hgu_mid : gFMap (K := K) f hf ≫ C.ιK.hom.left ≫ C.bK.hom.left = gFMap (K := K) (uM ≫ inclW) hinclM ≫ br.gU ≫ C.D.openIso.inv.left := by
    have : IsOpenImmersion (TauCeti.genericFiberι R K C.D.fX) := TauCeti.isOpenImmersion_genericFiberι R K C.D.fX; refine (cancel_mono (TauCeti.genericFiberι R K C.D.fX)).mp ((cancel_mono C.D.jXB).mp ?_)
    simp only [Category.assoc]; rw [← br.hcompat, ← Category.assoc (gFMap (uM ≫ inclW) hinclM), gFMap_ι, Category.assoc _ (uM ≫ inclW), ← hcomp_eq, ← Category.assoc uM, ← hf_jMX', reassoc_of% C.bK_comp, ← Category.assoc C.ιK.hom.left, C.ιK_comp, Category.assoc (TauCeti.genericFiberι R K (C.M.W ↘ Spec (.of R))), ← Category.assoc (gFMap f hf), gFMap_ι, Category.assoc (TauCeti.genericFiberι R K (U.ι ≫ fY)), ← Category.assoc f]
  calc gFMap (K := K) f hf ≫ C.ιK.hom.left ≫ C.bK.hom.left ≫ C.D.openIso.hom.left ≫ C.D.U.ι
      = (gFMap (K := K) f hf ≫ C.ιK.hom.left ≫ C.bK.hom.left) ≫ C.D.openIso.hom.left ≫ C.D.U.ι := by simp only [Category.assoc]
    _ = gFMap (K := K) (uM ≫ inclW) hinclM ≫ br.gU ≫ (C.D.openIso.inv.left ≫ C.D.openIso.hom.left) ≫ C.D.U.ι := by rw [hgu_mid]; simp only [Category.assoc]
    _ = gFMap (K := K) (uM ≫ inclW) hinclM ≫ gFMap br.W.ι rfl ≫ gK₀ ≫ (TauCeti.leftTranslation (C.D.a i₀)).inv.left := by rw [← Over.comp_left, C.D.openIso.inv_hom_id, Over.id_left]; change gFMap (K := K) (uM ≫ inclW) hinclM ≫ br.gU ≫ C.D.U.ι = _; rw [br.hgU]
    _ = _ := by simp only [gK₀, ← Category.assoc]; congr 2; rw [← Over.comp_left, ← Functor.map_comp, ← Over.comp_left, ← Functor.map_comp]; congr 2; ext1; change ((uM ≫ inclW) ≫ br.W.ι) ≫ V₀.ι = U.ι; rw [Category.assoc uM, show inclW ≫ br.W.ι = V₁.ι from Scheme.homOfLE_ι _ _, Category.assoc uM]; exact huM

end TranslateExtension
end Lib.AlgebraicGeometry.Neron.Existence
