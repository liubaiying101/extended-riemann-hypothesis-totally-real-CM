module

public import Lib.AlgebraicGeometry.Neron.Existence.SpreadOut
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.NumberTheory.SemistableReduction.RMDichotomy
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Over
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.RingTheory.Henselian.Basic

/-!
# Adapter Discharging `NeronSpreadOutProp` from `SpreadOut`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
  IsLocalRing TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Neron
open Lib.HilbertModularForms.Geometry.Engine
open Lib.AlgebraicGeometry.Neron.Existence
open Lib.NumberTheory.SemistableReduction
open scoped MonObj Obj NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

attribute [local instance] CategoryTheory.Functor.grpObjObj

private lemma rank_relativeDifferentials_pullback_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {X X' : Scheme.{0}} [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))]
    {g : X' ⟶ X} (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.algebraMap R S))
    [Smooth (X ↘ Spec (.of R))] [Smooth (X' ↘ Spec (.of S))] (x' : X') :
    (FiniteLocallyFreeSheaf.relativeDifferentials S X').rank x' =
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).rank (g x') := by
  have H' : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := H
  have hIso : ((FiniteLocallyFreeSheaf.pullback g).obj
        (FiniteLocallyFreeSheaf.relativeDifferentials R X)).obj ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials S X').obj :=
    eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
      (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X))) ≪≫
      relativeDifferentialsBaseChangeIso H' ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj S X').symm
  rw [← FiniteLocallyFreeSheaf.rank_pullback_apply g (FiniteLocallyFreeSheaf.relativeDifferentials R X) x',
    FiniteLocallyFreeSheaf.rank_eq_of_iso hIso]

private lemma rank_relativeDifferentials_eq_of_overIso {R : Type} [CommRing R]
    {X Y : Over (Spec (.of R))} (e : X ≅ Y) [X.left.Over (Spec (.of R))]
    [Y.left.Over (Spec (.of R))] (hX : X.left ↘ Spec (.of R) = X.hom)
    (hY : Y.left ↘ Spec (.of R) = Y.hom) [Smooth (X.left ↘ Spec (.of R))]
    [Smooth (Y.left ↘ Spec (.of R))] (x : X.left) :
    (FiniteLocallyFreeSheaf.relativeDifferentials R X.left).rank x =
      (FiniteLocallyFreeSheaf.relativeDifferentials R Y.left).rank (e.hom.left x) := by
  have hPb : IsPullback e.hom.left (X.left ↘ Spec (.of R)) (Y.left ↘ Spec (.of R))
      (Spec.algebraMap R R) := by
    have h1 : Spec.algebraMap R R = 𝟙 (Spec (.of R)) := by simp [Spec.algebraMap]
    rw [h1]
    exact IsPullback.of_iso (IsPullback.of_id_fst (f := Y.left ↘ Spec (.of R)))
      ((Over.forget _).mapIso e).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp [hX, hY, Over.w e.inv])
      (by simp) (by simp)
  exact rank_relativeDifferentials_pullback_eq hPb x

private lemma pullback_one_left_fst' {X Y : Scheme} (s : Y ⟶ X) (A : Over X) [GrpObj A] :
    (η[(Over.pullback s).obj A]).left ≫ pullback.fst A.hom s = s ≫ η[A].left := by
  have h1 := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst s (Grp.mk A) (𝟙_ (Over Y))
  simp only [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp,
    Over.tensorUnit_hom] at h1
  exact h1

private lemma smoothOfRelativeDimension_of_genericFiber_grpObj
    {R E : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜] [Smooth 𝒜.hom] (g : ℕ)
    [SmoothOfRelativeDimension g ((Over.pullback (Spec.algebraMap R E)).obj 𝒜).hom] :
    SmoothOfRelativeDimension g 𝒜.hom := by
  let : 𝒜.left.Over (Spec (.of R)) := ⟨𝒜.hom⟩
  have : Smooth (𝒜.left ↘ Spec (.of R)) := ‹Smooth 𝒜.hom›
  refine smoothOfRelativeDimension_of_forall_rank_relativeDifferentials_eq R (X := 𝒜.left) fun x ↦ ?_
  let jE := Spec.algebraMap R E
  let 𝒜E := (Over.pullback jE).obj 𝒜
  let : 𝒜E.left.Over (Spec (.of E)) := ⟨𝒜E.hom⟩
  have hSmDimE : SmoothOfRelativeDimension g (𝒜E.left ↘ Spec (.of E)) :=
    ‹SmoothOfRelativeDimension g ((Over.pullback (Spec.algebraMap R E)).obj 𝒜).hom›
  have : Smooth (𝒜E.left ↘ Spec (.of E)) := hSmDimE.smooth
  have hPE : IsPullback (pullback.fst 𝒜.hom jE : 𝒜E.left ⟶ 𝒜.left) (𝒜E.left ↘ Spec (.of E))
      (𝒜.left ↘ Spec (.of R)) jE := IsPullback.of_hasPullback 𝒜.hom jE
  have hRankE (y : 𝒜E.left) :
      (FiniteLocallyFreeSheaf.relativeDifferentials R 𝒜.left).rank (pullback.fst 𝒜.hom jE y) = g := by
    rw [← rank_relativeDifferentials_pullback_eq (X' := 𝒜E.left) hPE y]
    exact FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply E g y
  have hηE : (FiniteLocallyFreeSheaf.relativeDifferentials R 𝒜.left).rank
      (η[𝒜].left (jE (closedPoint E))) = g := by
    let cpE : (𝟙_ (Over (Spec (.of E)))).left := closedPoint E
    have hfst : pullback.fst 𝒜.hom jE (η[𝒜E].left cpE) = η[𝒜].left (jE (closedPoint E)) := by
      rw [← Scheme.Hom.comp_apply, pullback_one_left_fst' jE 𝒜]; rfl
    rw [← hfst]
    exact hRankE _
  have hη_closed :
      (FiniteLocallyFreeSheaf.relativeDifferentials R 𝒜.left).rank (η[𝒜].left (closedPoint R)) = g := by
    let U (d : ℕ) : (Spec (.of R)).Opens := ⟨η[𝒜].left ⁻¹' (smoothLocusOfDim R 𝒜.left d : Set 𝒜.left),
      (smoothLocusOfDim R 𝒜.left d).isOpen.preimage η[𝒜].left.continuous⟩
    have hcov : ∀ s : Spec (.of R), ∃ d, s ∈ U d := fun s ↦ ⟨_,
      (mem_smoothLocusOfDim_iff_of_smooth (R := R) (X := 𝒜.left)).mpr rfl⟩
    have hdisj (d : ℕ) (hd : d ≠ g) : Disjoint (U g : Set (Spec (.of R))) (U d) :=
      Set.disjoint_iff.mpr fun s ⟨hs1, hs2⟩ ↦
        (disjoint_smoothLocusOfDim R 𝒜.left hd.symm).le_bot ⟨hs1, hs2⟩
    have hclopen : IsClopen (U g : Set (Spec (.of R))) := by
      refine ⟨?_, (U g).isOpen⟩
      have hcompl : (U g : Set (Spec (.of R)))ᶜ = ⋃ (d : ℕ) (_ : d ≠ g), (U d : Set (Spec (.of R))) := by
        ext s; simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, exists_prop]
        constructor
        · intro hs; obtain ⟨d, hd⟩ := hcov s
          exact ⟨d, fun hdg ↦ hs (hdg ▸ hd), hd⟩
        · rintro ⟨d, hne, hd⟩ hsg
          exact Set.disjoint_iff.mp (hdisj d hne) ⟨hsg, hd⟩
      change IsClosed (U g : Set (Spec (.of R)))
      rw [← isOpen_compl_iff, hcompl]
      exact isOpen_iUnion fun d ↦ isOpen_iUnion fun _ ↦ (U d).isOpen
    have hne : (U g : Set (Spec (.of R))).Nonempty :=
      ⟨jE (closedPoint E), (mem_smoothLocusOfDim_iff_of_smooth (R := R) (X := 𝒜.left)).mpr hηE⟩
    have huniv : (U g : Set (Spec (.of R))) = Set.univ := hclopen.eq_univ hne
    have hmem : closedPoint R ∈ (U g : Set (Spec (.of R))) := by rw [huniv]; trivial
    exact (mem_smoothLocusOfDim_iff_of_smooth (R := R) (X := 𝒜.left)).mp hmem
  by_cases hx : 𝒜.hom x = closedPoint R
  · let k := ResidueField R
    let Kbar := AlgebraicClosure k
    let jk := Spec.algebraMap R k
    let jK := Spec.algebraMap k Kbar
    let 𝒜k := (Over.pullback jk).obj 𝒜
    let : GrpObj 𝒜k := Functor.grpObjObj (F := Over.pullback jk) (G := 𝒜)
    let 𝒜K := (Over.pullback jK).obj 𝒜k
    let : GrpObj 𝒜K := Functor.grpObjObj (F := Over.pullback jK) (G := 𝒜k)
    let : 𝒜k.left.Over (Spec (.of k)) := ⟨𝒜k.hom⟩
    let : 𝒜K.left.Over (Spec (.of Kbar)) := ⟨𝒜K.hom⟩
    have : Smooth (𝒜k.left ↘ Spec (.of k)) := by
      change Smooth 𝒜k.hom; dsimp [𝒜k]; infer_instance
    have : Smooth (𝒜K.left ↘ Spec (.of Kbar)) := by
      change Smooth 𝒜K.hom; dsimp [𝒜K, 𝒜k]; infer_instance
    have : LocallyOfFiniteType 𝒜K.hom := by dsimp [𝒜K, 𝒜k]; infer_instance
    have hPk : IsPullback (pullback.fst 𝒜.hom jk : 𝒜k.left ⟶ 𝒜.left) (𝒜k.left ↘ Spec (.of k))
        (𝒜.left ↘ Spec (.of R)) jk := IsPullback.of_hasPullback 𝒜.hom jk
    have hPK : IsPullback (pullback.fst 𝒜k.hom jK : 𝒜K.left ⟶ 𝒜k.left) (𝒜K.left ↘ Spec (.of Kbar))
        (𝒜k.left ↘ Spec (.of k)) jK := IsPullback.of_hasPullback 𝒜k.hom jK
    have hηK : (FiniteLocallyFreeSheaf.relativeDifferentials Kbar 𝒜K.left).rank
        (η[𝒜K].left (closedPoint Kbar)) = g := by
      rw [rank_relativeDifferentials_pullback_eq (X' := 𝒜K.left) hPK,
        rank_relativeDifferentials_pullback_eq (X' := 𝒜k.left) hPk]
      let cpK : (𝟙_ (Over (Spec (.of Kbar)))).left := closedPoint Kbar
      have h1 : pullback.fst 𝒜.hom jk (pullback.fst 𝒜k.hom jK (η[𝒜K].left cpK)) =
          η[𝒜].left (jk (jK (closedPoint Kbar))) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc,
          pullback_one_left_fst' jK 𝒜k, Category.assoc, pullback_one_left_fst' jk 𝒜]; rfl
      have hcp : jk (jK (closedPoint Kbar)) = closedPoint R := by
        apply PrimeSpectrum.ext; ext r
        change algebraMap R k r ∈ (jK (closedPoint Kbar)).asIdeal ↔ r ∈ maximalIdeal R
        have hp : (jK (closedPoint Kbar)).asIdeal = ⊥ := eq_bot_iff.mpr fun z hz ↦ by_contra fun hz0 ↦
          (jK (closedPoint Kbar)).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz (Ne.isUnit hz0))
        rw [hp, Ideal.mem_bot]; exact (Ideal.Quotient.eq_zero_iff_mem : Ideal.Quotient.mk (maximalIdeal R) r = 0 ↔ _)
      rw [h1, hcp]; exact hη_closed
    have hK_all (z : 𝒜K.left) :
        (FiniteLocallyFreeSheaf.relativeDifferentials Kbar 𝒜K.left).rank z = g := by
      let d := (FiniteLocallyFreeSheaf.relativeDifferentials Kbar 𝒜K.left).rank z
      change d = g
      have hne_d : (smoothLocusOfDim Kbar 𝒜K.left d : Set 𝒜K.left).Nonempty :=
        ⟨z, (mem_smoothLocusOfDim_iff_of_smooth (R := Kbar) (X := 𝒜K.left)).mpr rfl⟩
      have : JacobsonSpace 𝒜K.left := LocallyOfFiniteType.jacobsonSpace 𝒜K.hom
      obtain ⟨y, hy_mem, hy_cl⟩ := nonempty_inter_closedPoints hne_d
        (smoothLocusOfDim Kbar 𝒜K.left d).isOpen.isLocallyClosed
      let sy : 𝟙_ (Over (Spec (.of Kbar))) ⟶ 𝒜K :=
        Over.homMk (pointOfClosedPoint 𝒜K.hom y hy_cl)
          (by simpa [Over.tensorUnit_hom] using pointOfClosedPoint_comp 𝒜K.hom y hy_cl)
      have htrans := rank_relativeDifferentials_eq_of_overIso (leftTranslation sy) rfl rfl
        (η[𝒜K].left (closedPoint Kbar))
      have hpt : (leftTranslation sy).hom.left (η[𝒜K].left (closedPoint Kbar)) = y := by
        let cpK : (𝟙_ (Over (Spec (.of Kbar)))).left := closedPoint Kbar
        have hcomp : η[𝒜K] ≫ (leftTranslation sy).hom = sy := by
          rw [← Category.id_comp η[𝒜K], toUnit_unique (𝟙 _) (toUnit _), ← Hom.one_def,
            comp_leftTranslation_hom, mul_one, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
        change (η[𝒜K] ≫ (leftTranslation sy).hom).left cpK = y
        rw [hcomp]
        exact pointOfClosedPoint_apply 𝒜K.hom y hy_cl cpK
      rw [hpt, hηK] at htrans
      exact ((mem_smoothLocusOfDim_iff_of_smooth (R := Kbar) (X := 𝒜K.left)).mp hy_mem).symm.trans htrans.symm
    obtain ⟨xk, hxk⟩ : x ∈ Set.range (TauCeti.specialFiberι R 𝒜.hom) := by
      rw [TauCeti.range_specialFiberι]; exact hx
    have : Surjective jK := inferInstance
    have hsurjK : Surjective (pullback.fst 𝒜k.hom jK) :=
      MorphismProperty.of_isPullback hPK.flip this
    obtain ⟨xK, hxK⟩ := hsurjK.surj xk
    have hxx : pullback.fst 𝒜.hom jk (pullback.fst 𝒜k.hom jK xK) = x := by
      rw [hxK]; exact hxk
    rw [← hxx, ← rank_relativeDifferentials_pullback_eq (X' := 𝒜k.left) hPk,
      ← rank_relativeDifferentials_pullback_eq (X' := 𝒜K.left) hPK]
    exact hK_all xK
  · obtain ⟨xE, hxE⟩ : x ∈ Set.range (TauCeti.genericFiberι R E 𝒜.hom) := by
      rw [TauCeti.range_genericFiberι_of_isDiscreteValuationRing]; exact hx
    rw [← hxE]
    exact hRankE xE

private lemma isCommMonObj_of_genericIso {V₁ E₁ : Type} [CommRing V₁] [IsDomain V₁]
    [IsDiscreteValuationRing V₁] [Field E₁] [Algebra V₁ E₁] [IsFractionRing V₁ E₁]
    {A : AbelianVariety E₁} (𝒜 : Over (Spec (.of V₁))) [GrpObj 𝒜] [Smooth 𝒜.hom]
    [IsSeparated 𝒜.hom] (e : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ A.toOver)
    [IsMonHom e.hom] : IsCommMonObj 𝒜 := by
  refine ⟨overPullback_map_injective_of_flat_of_isSeparated (R := V₁) (E := E₁) ?_⟩
  rw [CategoryTheory.Functor.map_comp,
    ← cancel_epi (CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜),
    ← cancel_mono e.hom, Category.assoc, Category.assoc]
  have hmul_eq : CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜 ≫
      (Over.pullback (Spec.algebraMap V₁ E₁)).map μ[𝒜] ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ μ[A.toOver] := by
    rw [← Category.assoc, show CategoryTheory.Functor.LaxMonoidal.μ _ 𝒜 𝒜 ≫
      (Over.pullback (Spec.algebraMap V₁ E₁)).map μ[𝒜] =
      μ[(Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜] from rfl, IsMonHom.mul_hom e.hom]
  have hbc_br : CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜 ≫
      (Over.pullback (Spec.algebraMap V₁ E₁)).map (β_ 𝒜 𝒜).hom =
      (β_ ((Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜)
        ((Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜)).hom ≫
        CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜 := by ext1; simp
  have h1 : (β_ ((Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜)
        ((Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜)).hom ≫ (e.hom ⊗ₘ e.hom) =
      (e.hom ⊗ₘ e.hom) ≫ (β_ A.toOver A.toOver).hom := by ext1 <;> simp
  calc CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜 ≫
        (Over.pullback (Spec.algebraMap V₁ E₁)).map (β_ 𝒜 𝒜).hom ≫
          (Over.pullback (Spec.algebraMap V₁ E₁)).map μ[𝒜] ≫ e.hom
      = (β_ _ _).hom ≫ CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜 ≫
          (Over.pullback (Spec.algebraMap V₁ E₁)).map μ[𝒜] ≫ e.hom := by rw [← Category.assoc, hbc_br, Category.assoc]
    _ = (β_ _ _).hom ≫ (e.hom ⊗ₘ e.hom) ≫ μ[A.toOver] := by rw [hmul_eq]
    _ = (e.hom ⊗ₘ e.hom) ≫ (β_ A.toOver A.toOver).hom ≫ μ[A.toOver] := by rw [← Category.assoc, h1, Category.assoc]
    _ = (e.hom ⊗ₘ e.hom) ≫ μ[A.toOver] := by rw [IsCommMonObj.mul_comm]
    _ = CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜 ≫
          (Over.pullback (Spec.algebraMap V₁ E₁)).map μ[𝒜] ≫ e.hom := hmul_eq.symm

private lemma neronSpreadOut_act_of_basis {F V₁ E E₁ : Type} [Field F] [NumberField F]
    [CommRing V₁] [IsDomain V₁] [IsDiscreteValuationRing V₁]
    [Field E] [Field E₁] [Algebra V₁ E₁] [IsFractionRing V₁ E₁] [Algebra E E₁]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety E) (𝒜 : Over (Spec (.of V₁)))
    [GrpObj 𝒜] [IsCommMonObj 𝒜] [Flat 𝒜.hom] [IsSeparated 𝒜.hom]
    (eGen : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅
      (Over.pullback (Spec.algebraMap E E₁)).obj A.toOver)
    [IsMonHom eGen.hom] (rm : 𝓞 F → (A.toOver ⟶ A.toOver))
    (hrm_mon : ∀ c, IsMonHom (rm c)) (hrm_one : rm 1 = 𝟙 A.toOver)
    (hrm_mul : ∀ a b, rm (a * b) = rm a ≫ rm b)
    (hrm_add : ∀ a b, rm (a + b) = lift (rm a) (rm b) ≫ MonObj.mul)
    {d : ℕ} (bFin : Module.Basis (Fin d) ℤ (𝓞 F))
    (map : Fin d → (𝒜 ⟶ 𝒜)) (hmap_mon : ∀ i, IsMonHom (map i))
    (hgen_map : ∀ i, (Over.pullback (Spec.algebraMap V₁ E₁)).map (map i) ≫ eGen.hom =
      eGen.hom ≫ (Over.pullback (Spec.algebraMap E E₁)).map (rm (bFin i))) :
    ∃ act : 𝓞 F → (𝒜 ⟶ 𝒜), (∀ c, IsMonHom (act c)) ∧ act 1 = 𝟙 𝒜 ∧
      (∀ a b, act (a * b) = act a ≫ act b) ∧
      (∀ a b, act (a + b) = lift (act a) (act b) ≫ MonObj.mul) ∧
      (∀ c, (Over.pullback (Spec.algebraMap V₁ E₁)).map (act c) ≫ eGen.hom =
        eGen.hom ≫ (Over.pullback (Spec.algebraMap E E₁)).map (rm c)) := by
  let actEnd : 𝓞 F → End (CommGrp.mk 𝒜) := fun c ↦ ∑ i : Fin d, bFin.repr c i •
    End.of (have : IsMonHom (map i) := hmap_mon i
      CommGrp.homMk (A := CommGrp.mk 𝒜) (B := CommGrp.mk 𝒜) (map i))
  let act : 𝓞 F → (𝒜 ⟶ 𝒜) := fun c ↦ (actEnd c).asHom.hom.hom.hom
  have hact_mon : ∀ c, IsMonHom (act c) := fun c ↦ inferInstance
  have hact_compat (c : 𝓞 F) :
      (Over.pullback (Spec.algebraMap V₁ E₁)).map (act c) ≫ eGen.hom =
      eGen.hom ≫ (Over.pullback (Spec.algebraMap E E₁)).map (rm c) := by
    let 𝒜E_grp := (Over.pullback (Spec.algebraMap V₁ E₁)).mapCommGrp.obj (CommGrp.mk 𝒜)
    let AE_grp := (Over.pullback (Spec.algebraMap E E₁)).mapCommGrp.obj (CommGrp.mk A.toOver)
    let eIso : 𝒜E_grp ≅ AE_grp := CommGrp.mkIso eGen ‹IsMonHom eGen.hom›.one_hom ‹IsMonHom eGen.hom›.mul_hom
    let Φ : End (CommGrp.mk 𝒜) →+* End 𝒜E_grp :=
      { toFun := fun φ ↦ End.of ((Over.pullback (Spec.algebraMap V₁ E₁)).mapCommGrp.map φ.asHom),
        map_one' := by dsimp [𝒜E_grp]; ext1; simp, map_mul' := fun _ _ ↦ by dsimp [𝒜E_grp]; ext1; simp,
        map_zero' := by dsimp [𝒜E_grp]; ext1; simp, map_add' := fun _ _ ↦ by dsimp [𝒜E_grp]; ext1; simp }
    let Ψ : End 𝒜E_grp ≃+* End AE_grp :=
      { toFun := fun φ ↦ End.of (eIso.inv ≫ φ.asHom ≫ eIso.hom),
        invFun := fun ψ ↦ End.of (eIso.hom ≫ ψ.asHom ≫ eIso.inv),
        left_inv := fun _ ↦ by ext1; simp, right_inv := fun _ ↦ by ext1; simp,
        map_mul' := fun _ _ ↦ by ext1; simp [End.mul_asHom], map_add' := fun _ _ ↦ by ext1; simp [End.add_asHom] }
    let rmEnd : 𝓞 F →+* End (CommGrp.mk A.toOver) :=
      { toFun := fun x ↦ End.of (have : IsMonHom (rm x) := hrm_mon x
          CommGrp.homMk (A := CommGrp.mk A.toOver) (B := CommGrp.mk A.toOver) (rm x)),
        map_one' := End.ext (CommGrp.hom_ext _ _ (Over.OverMorphism.ext (by simpa using congrArg Over.Hom.left hrm_one))),
        map_mul' := fun x y ↦ End.ext (CommGrp.hom_ext _ _ (Over.OverMorphism.ext (by
          simpa [End.mul_asHom, mul_comm x y] using congrArg Over.Hom.left (hrm_mul y x)))),
        map_zero' := by
          have hz : rm 0 = lift (rm 0) (rm 0) ≫ MonObj.mul := by simpa using hrm_add 0 0
          have hz' : rm 0 = (rm 0) * (rm 0) := hz.trans (Hom.mul_def _ _).symm
          have h0 : (rm 0 : A.toOver ⟶ A.toOver) = 1 := by simpa [mul_assoc] using (congrArg (· * (rm 0)⁻¹) hz').symm
          exact End.ext (CommGrp.hom_ext _ _ (Over.OverMorphism.ext (by simpa [Hom.one_def] using congrArg Over.Hom.left h0))),
        map_add' := fun x y ↦ End.ext (CommGrp.hom_ext _ _ (Over.OverMorphism.ext (by
          simpa [End.add_asHom, Hom.mul_def] using congrArg Over.Hom.left (hrm_add x y)))) }
    let ΦA : End (CommGrp.mk A.toOver) →+* End AE_grp :=
      { toFun := fun φ ↦ End.of ((Over.pullback (Spec.algebraMap E E₁)).mapCommGrp.map φ.asHom),
        map_one' := by dsimp [AE_grp]; ext1; simp, map_mul' := fun _ _ ↦ by dsimp [AE_grp]; ext1; simp,
        map_zero' := by dsimp [AE_grp]; ext1; simp, map_add' := fun _ _ ↦ by dsimp [AE_grp]; ext1; simp }
    have h_hom {A B D : CommGrp (Over (Spec (.of E₁)))} (f : A ⟶ B) (g : B ⟶ D) :
        (f ≫ g).hom.hom.hom = f.hom.hom.hom ≫ g.hom.hom.hom := rfl
    have h_eInv : eIso.inv.hom.hom.hom = eGen.inv := CommGrp.mkIso_inv_hom_hom_hom _ _ _
    have h_eHom : eIso.hom.hom.hom.hom = eGen.hom := CommGrp.mkIso_hom_hom_hom_hom _ _ _
    have hLeft : Ψ (Φ (actEnd c)) = ΦA (rmEnd c) := by
      calc Ψ (Φ (actEnd c))
          = ∑ i : Fin d, bFin.repr c i • Ψ (Φ (End.of (have : IsMonHom (map i) := hmap_mon i
              CommGrp.homMk (A := CommGrp.mk 𝒜) (B := CommGrp.mk 𝒜) (map i)))) := by
            simp only [actEnd, map_sum, map_zsmul]
        _ = ∑ i : Fin d, bFin.repr c i • ΦA (rmEnd (bFin i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext1; apply CommGrp.hom_ext
            change (eIso.inv ≫ ((Over.pullback (Spec.algebraMap V₁ E₁)).mapCommGrp.map (have := hmap_mon i; CommGrp.homMk (A := CommGrp.mk 𝒜) (B := CommGrp.mk 𝒜) (map i))) ≫ eIso.hom).hom.hom.hom =
              ((Over.pullback (Spec.algebraMap E E₁)).mapCommGrp.map (have := hrm_mon (bFin i); CommGrp.homMk (A := CommGrp.mk A.toOver) (B := CommGrp.mk A.toOver) (rm (bFin i)))).hom.hom.hom
            rw [h_hom, h_hom, h_eInv, h_eHom, Functor.mapCommGrp_map_hom_hom_hom,
              Functor.mapCommGrp_map_hom_hom_hom, CommGrp.homMk_hom_hom_hom, CommGrp.homMk_hom_hom_hom]
            change eGen.inv ≫ (Over.pullback (Spec.algebraMap V₁ E₁)).map (map i) ≫ eGen.hom = (Over.pullback (Spec.algebraMap E E₁)).map (rm (bFin i))
            rw [hgen_map i, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = ΦA (rmEnd c) := by conv_rhs => rw [(bFin.sum_repr c).symm]; simp only [map_sum, map_zsmul]
    have hEq := congrArg (fun u : End AE_grp ↦ eGen.hom ≫ u.asHom.hom.hom.hom) hLeft
    change eGen.hom ≫ (eIso.inv ≫ (Over.pullback (Spec.algebraMap V₁ E₁)).mapCommGrp.map (actEnd c).asHom ≫ eIso.hom).hom.hom.hom =
      eGen.hom ≫ ((Over.pullback (Spec.algebraMap E E₁)).mapCommGrp.map (have := hrm_mon c; CommGrp.homMk (A := CommGrp.mk A.toOver) (B := CommGrp.mk A.toOver) (rm c))).hom.hom.hom at hEq
    rw [h_hom, h_hom, h_eInv, h_eHom, Functor.mapCommGrp_map_hom_hom_hom,
      Functor.mapCommGrp_map_hom_hom_hom, CommGrp.homMk_hom_hom_hom] at hEq
    change eGen.hom ≫ eGen.inv ≫ (Over.pullback (Spec.algebraMap V₁ E₁)).map (act c) ≫ eGen.hom = eGen.hom ≫ (Over.pullback (Spec.algebraMap E E₁)).map (rm c) at hEq
    rw [Iso.hom_inv_id_assoc] at hEq; exact hEq
  refine ⟨act, hact_mon, ?_, ?_, ?_, hact_compat⟩
  · apply overPullback_map_injective_of_flat_of_isSeparated (R := V₁) (E := E₁)
    rw [CategoryTheory.Functor.map_id, ← cancel_mono eGen.hom, hact_compat 1, hrm_one,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · intro a b; apply overPullback_map_injective_of_flat_of_isSeparated (R := V₁) (E := E₁)
    rw [CategoryTheory.Functor.map_comp, ← cancel_mono eGen.hom, hact_compat (a * b), hrm_mul,
      CategoryTheory.Functor.map_comp, ← Category.assoc, ← hact_compat a, Category.assoc, ← hact_compat b, Category.assoc]
  · intro a b; apply overPullback_map_injective_of_flat_of_isSeparated (R := V₁) (E := E₁)
    have hmul_pull : (Over.pullback (Spec.algebraMap V₁ E₁)).map (lift (act a) (act b) ≫ MonObj.mul) =
        ((Over.pullback (Spec.algebraMap V₁ E₁)).map (act a)) * ((Over.pullback (Spec.algebraMap V₁ E₁)).map (act b)) := by
      rw [← Hom.mul_def, CategoryTheory.Functor.map_mul]
    have hmul_rm : (Over.pullback (Spec.algebraMap E E₁)).map (lift (rm a) (rm b) ≫ MonObj.mul) =
        ((Over.pullback (Spec.algebraMap E E₁)).map (rm a)) * ((Over.pullback (Spec.algebraMap E E₁)).map (rm b)) := by
      rw [← Hom.mul_def, CategoryTheory.Functor.map_mul]
    rw [hmul_pull, ← cancel_mono eGen.hom, hact_compat (a + b), hrm_add, hmul_rm, MonObj.mul_comp, hact_compat a, hact_compat b]
    simp only [MonObj.comp_mul]

/-- Discharges `NeronSpreadOutProp (𝓞 F)` from `SpreadOut.exists_spreadOut_finiteEtale_local_dvr`. -/
theorem neronSpreadOutProp_rm (F : Type) [Field F] [NumberField F] : NeronSpreadOutProp (𝓞 F) := by
  intro V _ _ _ _ _ E _ _ _ _ _ _ A g _ rm hrm_mon hrm_one hrm_mul hrm_add hNeronSh
  let Ω := AlgebraicClosure (ResidueField V); let : Algebra V Ω := Algebra.compHom Ω (algebraMap V (ResidueField V))
  have : IsLocalHom (algebraMap V Ω) := isLocalHom_algebraMap_algebraicClosure_residueField V
  let Esh := FractionRing (strictHenselizationDVR V)
  let : Algebra (TauCeti.StrictHenselization.algebra V Ω) Esh := (inferInstance : Algebra (strictHenselizationDVR V) Esh)
  have : IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) Esh := (inferInstance : IsScalarTower V (strictHenselizationDVR V) Esh)
  have : IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) Esh := (inferInstance : IsFractionRing (strictHenselizationDVR V) Esh)
  have : HenselianLocalRing V := TauCeti.IsAdicComplete.henselianLocalRing V
  obtain ⟨Msh0⟩ := hNeronSh
  let Msh : NeronModel (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) Esh) ((Over.pullback (Spec.algebraMap E Esh)).obj A.toOver) :=
    { model := Msh0.model, genericIso := Msh0.genericIso ≪≫ eqToIso (A.baseChange_toOver Esh),
      smooth := Msh0.smooth, isSeparated := Msh0.isSeparated, quasiCompact := Msh0.quasiCompact, mappingProperty := Msh0.mappingProperty }
  let b := Module.Free.chooseBasis ℤ (𝓞 F); let d := Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F))
  let bFin : Module.Basis (Fin d) ℤ (𝓞 F) := b.reindex (Fintype.equivFin _)
  obtain ⟨data⟩ := exists_spreadOut_finiteEtale_local_dvr V E Ω Esh A.toOver Msh
    (fun i ↦ rm (bFin i)) (fun i ↦ hrm_mon (bFin i))
  let V₁ := data.V'; let : CommRing V₁ := data.commRing
  have : IsDomain V₁ := data.isDomain; have : IsDiscreteValuationRing V₁ := data.dvr
  let : Algebra V V₁ := data.algebraVV'; have : Module.Finite V V₁ := data.finiteVV'
  have : Algebra.Etale V V₁ := data.etaleVV'; have : IsLocalHom (algebraMap V V₁) := data.localHomVV'
  have : Finite (ResidueField V₁) := data.finiteResidue inferInstance
  let E₁ := FractionRing V₁; let : Algebra E E₁ := data.algebraKE'
  have : IsScalarTower V E E₁ := data.scalarTowerVKE'; have : IsScalarTower V V₁ E₁ := inferInstance
  let 𝒜 := data.model; let : GrpObj 𝒜 := data.grp
  have : Smooth 𝒜.hom := data.smooth; have : IsSeparated 𝒜.hom := data.isSeparated
  have : QuasiCompact 𝒜.hom := data.quasiCompact; have : IsMonHom data.genericIso.hom := data.isMonHom_genericIso
  let isoEq : (A.baseChange E₁).toOver ≅ (Over.pullback (Spec.algebraMap E E₁)).obj A.toOver := eqToIso (A.baseChange_toOver E₁)
  have : IsMonHom isoEq.hom := ⟨A.baseChange_one E₁, A.baseChange_mul E₁⟩
  have : IsMonHom isoEq.inv := inferInstance
  let e : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ (A.baseChange E₁).toOver := data.genericIso ≪≫ isoEq.symm
  have he_mon : IsMonHom e.hom := inferInstanceAs (IsMonHom (data.genericIso.hom ≫ isoEq.inv))
  have : IsCommMonObj 𝒜 := isCommMonObj_of_genericIso 𝒜 e
  have : SmoothOfRelativeDimension g ((Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜).hom := by
    have h1 : SmoothOfRelativeDimension g (A.baseChange E₁).toOver.hom := by
      rw [A.baseChange_toOver E₁]; exact inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom _))
    have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
    rw [← Over.w e.hom]
    have : SmoothOfRelativeDimension (0 + g) (e.hom.left ≫ (A.baseChange E₁).toOver.hom) := inferInstance
    rwa [Nat.zero_add] at this
  have : SmoothOfRelativeDimension g 𝒜.hom := smoothOfRelativeDimension_of_genericFiber_grpObj (E := E₁) 𝒜 g
  have : Flat 𝒜.hom := inferInstance
  obtain ⟨act, hact_mon, hact_one, hact_mul, hact_add, hact_compat⟩ := neronSpreadOut_act_of_basis A 𝒜 data.genericIso
    rm hrm_mon hrm_one hrm_mul hrm_add bFin data.map data.isMonHom_map data.generic_map
  refine ⟨V₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    𝒜, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e, he_mon, act, ?_, hact_mon,
    hact_one, hact_mul, hact_add, fun c ↦ by simpa [e, isoEq] using hact_compat c⟩
  let Ω₁ := AlgebraicClosure (ResidueField V₁); let : Algebra V₁ Ω₁ := Algebra.compHom Ω₁ (algebraMap V₁ (ResidueField V₁))
  have : IsLocalHom (algebraMap V₁ Ω₁) := isLocalHom_algebraMap_algebraicClosure_residueField V₁
  let E₁sh := FractionRing (strictHenselizationDVR V₁); let : Algebra (TauCeti.StrictHenselization.algebra V₁ Ω₁) E₁sh := (inferInstance : Algebra (strictHenselizationDVR V₁) E₁sh)
  have : IsScalarTower V₁ (TauCeti.StrictHenselization.algebra V₁ Ω₁) E₁sh := (inferInstance : IsScalarTower V₁ (strictHenselizationDVR V₁) E₁sh)
  have : IsFractionRing (TauCeti.StrictHenselization.algebra V₁ Ω₁) E₁sh := (inferInstance : IsFractionRing (strictHenselizationDVR V₁) E₁sh)
  exact data.neronMappingProperty Ω₁ E₁sh

end Lib.HilbertModularForms.Geometry.Engine.Compactification
