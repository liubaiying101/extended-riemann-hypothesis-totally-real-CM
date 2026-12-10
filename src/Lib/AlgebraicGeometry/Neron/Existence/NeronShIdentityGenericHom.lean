module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupSolution
public import Lib.AlgebraicGeometry.Neron.Existence.NeronShIdentityChart
public import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBiratAux
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-! # The generic-fibre morphism `G_K ⟶ A` of the glued group of a strict-law model (BLR §5.1–§5.3)

The chart maps `S.chartMapK α : X_K ⟶ A` of a strict-law model `S` agree on the overlaps of the charts
of the glued group `G = T.gluedOver`, and glue to a `K`-morphism `S.genericHom T : G_K ⟶ A`. -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
open BiratAux StrictBirationalGroupLaw

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-! ### 1. Generic fibres of opens -/

/-- Points of the generic fibre lie outside the special fibre. -/
lemma genericFiberι_ne_closedPoint {Z : Scheme.{u}} (f : Z ⟶ Spec (.of R)) (z : (TauCeti.genericFiber R K f).left) :
    f (TauCeti.genericFiberι R K f z) ≠ closedPoint R :=
  (TauCeti.range_genericFiberι_of_isDiscreteValuationRing R K f).le ⟨z, rfl⟩

/-- An open meeting the complement of the special fibre meets the generic fibre. -/
lemma exists_genericFiberι_mem {Z : Scheme.{u}} (f : Z ⟶ Spec (.of R)) (O : Z.Opens) (hO : ∃ w ∈ O, f w ≠ closedPoint R) :
    ∃ z : (TauCeti.genericFiber R K f).left, TauCeti.genericFiberι R K f z ∈ O := by
  obtain ⟨w, hwO, hw⟩ := hO
  obtain ⟨z, rfl⟩ : w ∈ Set.range (TauCeti.genericFiberι R K f) := by
    rw [TauCeti.range_genericFiberι_of_isDiscreteValuationRing]; exact hw
  exact ⟨z, hwO⟩

/-- The generic fibre of an open meeting the complement of the special fibre is dense in a preirreducible generic fibre. -/
lemma isDominant_gFMap_opens_ι {Z : Scheme.{u}} (f : Z ⟶ Spec (.of R)) [PreirreducibleSpace (TauCeti.genericFiber R K f).left]
    (W : Z.Opens) (hW : ∃ w ∈ W, f w ≠ closedPoint R) : IsDominant (gFMap (K := K) (fX := W.ι ≫ f) W.ι rfl) := by
  have : IsOpenImmersion (gFMap (K := K) (fX := W.ι ≫ f) W.ι rfl) := isOpenImmersion_gFMap W.ι rfl
  obtain ⟨w, hwW, hw⟩ := hW
  obtain ⟨z⟩ := Scheme.Hom.nonempty_genericFiber_of_base_ne_closedPoint (W.ι ≫ f) K (x := ⟨w, hwW⟩) hw
  exact ⟨(gFMap (K := K) (fX := W.ι ≫ f) W.ι rfl).isOpenEmbedding.isOpen_range.dense ⟨_, z, rfl⟩⟩

namespace StrictLawModelData

variable {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (S : StrictLawModelData R K A) (T : S.L.TransGlueSystem)

/-! ### 2. Agreement of the chart maps on chart overlaps -/

lemma chartInter_snd_over (α β : Option (OverSection S.X)) :
    pullback.snd (T.chartι α).left (T.chartι β).left ≫ S.X.hom = pullback.fst (T.chartι α).left (T.chartι β).left ≫ S.X.hom := by
  have hα := T.chartι_left_hom α; have hβ := T.chartι_left_hom β
  calc _ = pullback.snd (T.chartι α).left (T.chartι β).left ≫ (T.chartι β).left ≫ T.gluedOver.hom := by rw [hβ]
    _ = pullback.fst (T.chartι α).left (T.chartι β).left ≫ (T.chartι α).left ≫ T.gluedOver.hom := by rw [pullback.condition_assoc]
    _ = _ := by rw [hα]

/-- The intersection of two charts of the glued group, as a scheme over `Spec R`. -/
abbrev chartInter (α β : Option (OverSection S.X)) : Over (Spec (.of R)) :=
  Over.mk (pullback.fst (T.chartι α).left (T.chartι β).left ≫ S.X.hom)

/-- The inclusion of a chart intersection into the first chart. -/
abbrev chartInterFst (α β : Option (OverSection S.X)) : S.chartInter T α β ⟶ S.X := Over.homMk (pullback.fst _ _) rfl

/-- The inclusion of a chart intersection into the second chart. -/
abbrev chartInterSnd (α β : Option (OverSection S.X)) : S.chartInter T α β ⟶ S.X :=
  Over.homMk (pullback.snd _ _) (S.chartInter_snd_over T α β)

/-- The chart maps `S.chartMapK α` and `S.chartMapK β` agree on the generic fibre of the overlap of the charts. -/
theorem map_chartInter_chartMapK (α β : Option (OverSection S.X)) :
    (Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β) ≫ S.chartMapK α = (Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β) ≫ S.chartMapK β := by
  obtain ⟨Dα, hDα, mα, hα1, hα2⟩ := S.exists_chart_mul (K := K) T α
  obtain ⟨Dβ, hDβ, mβ, hβ1, hβ2⟩ := S.exists_chart_mul (K := K) T β
  have : IsOpenImmersion (S.chartInterFst T α β).left := inferInstanceAs (IsOpenImmersion (pullback.fst (T.chartι α).left (T.chartι β).left))
  have : IsOpenImmersion (S.chartInterSnd T α β).left := inferInstanceAs (IsOpenImmersion (pullback.snd (T.chartι α).left (T.chartι β).left))
  let W : (S.chartInter T α β).left.Opens := (S.chartInterFst T α β).left ⁻¹ᵁ Dα ⊓ (S.chartInterSnd T α β).left ⁻¹ᵁ Dβ
  let ιW : Over.mk (W.ι ≫ (S.chartInter T α β).hom) ⟶ (S.chartInter T α β) := Over.homMk W.ι rfl
  let u₁ : Over.mk (W.ι ≫ (S.chartInter T α β).hom) ⟶ Over.mk (Dα.ι ≫ S.X.hom) :=
    Over.homMk (IsOpenImmersion.lift Dα.ι (W.ι ≫ (S.chartInterFst T α β).left) (by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact w.2.1))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.X.hom) (IsOpenImmersion.lift_fac ..)).trans (Category.assoc _ _ _)))
  let u₂ : Over.mk (W.ι ≫ (S.chartInter T α β).hom) ⟶ Over.mk (Dβ.ι ≫ S.X.hom) :=
    Over.homMk (IsOpenImmersion.lift Dβ.ι (W.ι ≫ (S.chartInterSnd T α β).left) (by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact w.2.2))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.X.hom) (IsOpenImmersion.lift_fac ..)).trans ((Category.assoc _ _ _).trans (congrArg (W.ι ≫ ·) (S.chartInter_snd_over T α β)))))
  have hu₁ : u₁ ≫ (Over.homMk Dα.ι rfl : Over.mk (Dα.ι ≫ S.X.hom) ⟶ S.X) = ιW ≫ (S.chartInterFst T α β) := Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)
  have hu₂ : u₂ ≫ (Over.homMk Dβ.ι rfl : Over.mk (Dβ.ι ≫ S.X.hom) ⟶ S.X) = ιW ≫ (S.chartInterSnd T α β) := Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)
  have hp : (S.chartInterFst T α β) ≫ T.chartι α = (S.chartInterSnd T α β) ≫ T.chartι β := Over.OverMorphism.ext pullback.condition
  have : Mono (T.chartι none) := Over.mono_of_mono_left _
  have hm : u₁ ≫ mα = u₂ ≫ mβ := by
    rw [← cancel_mono (T.chartι none), Category.assoc, hα1, ← Category.assoc, hu₁, Category.assoc, hp, ← Category.assoc, ← hu₂, Category.assoc, ← hβ1, Category.assoc]
  have hW : (Over.pullback (Spec.algebraMap R K)).map ιW ≫ (Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β) ≫ S.chartMapK α = (Over.pullback (Spec.algebraMap R K)).map ιW ≫ (Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β) ≫ S.chartMapK β := by
    rw [← Category.assoc, ← Functor.map_comp, ← hu₁, Functor.map_comp, Category.assoc, ← hα2, ← Category.assoc, ← Functor.map_comp, hm,
      Functor.map_comp, Category.assoc, hβ2, ← Category.assoc, ← Functor.map_comp, hu₂, Functor.map_comp, Category.assoc]
  have : IsIntegral ((Over.pullback (Spec.algebraMap R K)).obj S.X).left := S.M.isIntegral_genericFiber
  have ho₁ : IsOpenImmersion ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left := isOpenImmersion_gFMap (K := K) (fX := (S.chartInter T α β).hom) (fY := S.X.hom) (S.chartInterFst T α β).left (Over.w (S.chartInterFst T α β))
  have ho₂ : IsOpenImmersion ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β)).left := isOpenImmersion_gFMap (K := K) (fX := (S.chartInter T α β).hom) (fY := S.X.hom) (S.chartInterSnd T α β).left (Over.w (S.chartInterSnd T α β))
  have : IsReduced ((Over.pullback (Spec.algebraMap R K)).obj (S.chartInter T α β)).left := isReduced_of_isOpenImmersion ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left
  have : PreirreducibleSpace (TauCeti.genericFiber R K (S.chartInter T α β).hom).left :=
    ⟨(PreirreducibleSpace.isPreirreducible_univ (X := ((Over.pullback (Spec.algebraMap R K)).obj S.X).left)).preimage ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left.isOpenEmbedding⟩
  have hPI : PreirreducibleSpace ((Over.pullback (Spec.algebraMap R K)).obj (S.chartInter T α β)).left := this
  have hdom : IsDominant ((Over.pullback (Spec.algebraMap R K)).map ιW).left := by
    by_cases hne : Nonempty ((Over.pullback (Spec.algebraMap R K)).obj (S.chartInter T α β)).left
    · refine isDominant_gFMap_opens_ι (K := K) (S.chartInter T α β).hom W ?_
      obtain ⟨z₀⟩ := hne
      have e₁ : TauCeti.genericFiberι R K (S.chartInter T α β).hom ≫ (S.chartInterFst T α β).left = ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left ≫ TauCeti.genericFiberι R K S.X.hom :=
        (gFMap_ι (K := K) (fX := (S.chartInter T α β).hom) (fY := S.X.hom) (S.chartInterFst T α β).left (Over.w (S.chartInterFst T α β))).symm
      have e₂ : TauCeti.genericFiberι R K (S.chartInter T α β).hom ≫ (S.chartInterSnd T α β).left = ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β)).left ≫ TauCeti.genericFiberι R K S.X.hom :=
        (gFMap_ι (K := K) (fX := (S.chartInter T α β).hom) (fY := S.X.hom) (S.chartInterSnd T α β).left (Over.w (S.chartInterSnd T α β))).symm
      obtain ⟨y₁, hy₁⟩ := exists_genericFiberι_mem (K := K) S.X.hom Dα hDα
      obtain ⟨y₂, hy₂⟩ := exists_genericFiberι_mem (K := K) S.X.hom Dβ hDβ
      obtain ⟨_, ⟨z₁, rfl⟩, hz₁⟩ := nonempty_preirreducible_inter ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left.isOpenEmbedding.isOpen_range
        (TauCeti.genericFiberι R K S.X.hom ⁻¹ᵁ Dα).isOpen ⟨_, z₀, rfl⟩ ⟨y₁, hy₁⟩
      obtain ⟨_, ⟨z₂, rfl⟩, hz₂⟩ := nonempty_preirreducible_inter ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β)).left.isOpenEmbedding.isOpen_range
        (TauCeti.genericFiberι R K S.X.hom ⁻¹ᵁ Dβ).isOpen ⟨_, z₀, rfl⟩ ⟨y₂, hy₂⟩
      obtain ⟨z, hz1, hz2⟩ := nonempty_preirreducible_inter
        ((((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left ≫ TauCeti.genericFiberι R K S.X.hom) ⁻¹ᵁ Dα).isOpen ((((Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β)).left ≫ TauCeti.genericFiberι R K S.X.hom) ⁻¹ᵁ Dβ).isOpen ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      refine ⟨TauCeti.genericFiberι R K (S.chartInter T α β).hom z, ⟨?_, ?_⟩, genericFiberι_ne_closedPoint (S.chartInter T α β).hom z⟩
      · change (TauCeti.genericFiberι R K (S.chartInter T α β).hom ≫ (S.chartInterFst T α β).left) z ∈ Dα; rw [e₁]; exact hz1
      · change (TauCeti.genericFiberι R K (S.chartInter T α β).hom ≫ (S.chartInterSnd T α β).left) z ∈ Dβ; rw [e₂]; exact hz2
    · have := not_nonempty_iff.mp hne; exact ⟨fun x ↦ isEmptyElim x⟩
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated A.toOver.hom ((Over.w _).trans (Over.w _).symm) ((Over.pullback (Spec.algebraMap R K)).map ιW).left (congrArg Over.Hom.left hW))

/-! ### 3. The cover of `G_K` by generic fibres of charts, and the glued morphism -/

/-- The open cover of the generic fibre of the glued group by the generic fibres of its charts. -/
def chartCoverK : ((Over.pullback (Spec.algebraMap R K)).obj T.gluedOver).left.OpenCover where
  I₀ := Option (OverSection S.X)
  X _ := ((Over.pullback (Spec.algebraMap R K)).obj S.X).left
  f α := ((Over.pullback (Spec.algebraMap R K)).map (T.chartι α)).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun p ↦ ?_, fun α ↦ isOpenImmersion_gFMap (K := K) (fX := S.X.hom) (fY := T.gluedOver.hom) (T.chartι α).left (Over.w _)⟩
    obtain ⟨α, x, hx⟩ := T.glueData.ι_jointly_surjective (TauCeti.genericFiberι R K T.gluedOver.hom p)
    obtain ⟨w, rfl⟩ : x ∈ Set.range (TauCeti.genericFiberι R K S.X.hom) := by
      rw [TauCeti.range_genericFiberι_of_isDiscreteValuationRing]
      change (S.X.hom) x ≠ closedPoint R
      rw [← T.chartι_left_hom α]; change T.gluedOver.hom (T.glueData.ι α x) ≠ _; rw [hx]; exact genericFiberι_ne_closedPoint _ p
    have := TauCeti.isOpenImmersion_genericFiberι R K T.gluedOver.hom
    refine ⟨α, w, (TauCeti.genericFiberι R K T.gluedOver.hom).isOpenEmbedding.injective ?_⟩
    change (gFMap (K := K) (fX := S.X.hom) (fY := T.gluedOver.hom) (T.chartι α).left (Over.w _) ≫ TauCeti.genericFiberι R K T.gluedOver.hom) w = _
    rw [gFMap_ι]; exact hx

/-- The comparison from the overlap of two generic-fibre charts to the generic fibre of the chart intersection. -/
lemma exists_chartInter_lift (α β : Option (OverSection S.X)) :
    ∃ q : pullback ((Over.pullback (Spec.algebraMap R K)).map (T.chartι α)).left ((Over.pullback (Spec.algebraMap R K)).map (T.chartι β)).left ⟶ ((Over.pullback (Spec.algebraMap R K)).obj (S.chartInter T α β)).left,
      q ≫ ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left = pullback.fst _ _ ∧ q ≫ ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β)).left = pullback.snd _ _ := by
  let cα := ((Over.pullback (Spec.algebraMap R K)).map (T.chartι α)).left; let cβ := ((Over.pullback (Spec.algebraMap R K)).map (T.chartι β)).left
  let πX := TauCeti.genericFiberι R K S.X.hom; let πG := TauCeti.genericFiberι R K T.gluedOver.hom
  let σX : ((Over.pullback (Spec.algebraMap R K)).obj S.X).left ⟶ Spec (.of K) := ((Over.pullback (Spec.algebraMap R K)).obj S.X).hom
  have hα : cα ≫ πG = πX ≫ (T.chartι α).left := gFMap_ι (K := K) (fX := S.X.hom) (fY := T.gluedOver.hom) (T.chartι α).left (Over.w _)
  have hβ : cβ ≫ πG = πX ≫ (T.chartι β).left := gFMap_ι (K := K) (fX := S.X.hom) (fY := T.gluedOver.hom) (T.chartι β).left (Over.w _)
  have hσ : pullback.fst cα cβ ≫ σX = pullback.snd cα cβ ≫ σX :=
    (congrArg (pullback.fst cα cβ ≫ ·) (Over.w ((Over.pullback (Spec.algebraMap R K)).map (T.chartι α))).symm).trans
      ((pullback.condition_assoc _).trans (congrArg (pullback.snd cα cβ ≫ ·) (Over.w ((Over.pullback (Spec.algebraMap R K)).map (T.chartι β)))))
  have hX : πX ≫ S.X.hom = σX ≫ Spec.algebraMap R K := pullback.condition
  let q₀ : pullback cα cβ ⟶ (S.chartInter T α β).left := pullback.lift (pullback.fst cα cβ ≫ πX) (pullback.snd cα cβ ≫ πX)
    (by rw [Category.assoc, Category.assoc, ← hα, ← hβ, pullback.condition_assoc])
  let q : pullback cα cβ ⟶ ((Over.pullback (Spec.algebraMap R K)).obj (S.chartInter T α β)).left := pullback.lift q₀ (pullback.fst cα cβ ≫ σX)
    (by change q₀ ≫ pullback.fst _ _ ≫ S.X.hom = _; rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, hX])
  have hq₁ : q ≫ TauCeti.genericFiberι R K (S.chartInter T α β).hom = q₀ := pullback.lift_fst ..
  have hq₂ : q ≫ ((Over.pullback (Spec.algebraMap R K)).obj (S.chartInter T α β)).hom = pullback.fst cα cβ ≫ σX := pullback.lift_snd ..
  have g₁ : ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left ≫ πX = TauCeti.genericFiberι R K (S.chartInter T α β).hom ≫ pullback.fst _ _ :=
    gFMap_ι (K := K) (fX := (S.chartInter T α β).hom) (fY := S.X.hom) (S.chartInterFst T α β).left (Over.w _)
  have g₂ : ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β)).left ≫ πX = TauCeti.genericFiberι R K (S.chartInter T α β).hom ≫ pullback.snd _ _ :=
    gFMap_ι (K := K) (fX := (S.chartInter T α β).hom) (fY := S.X.hom) (S.chartInterSnd T α β).left (Over.w _)
  refine ⟨q, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
  · change (q ≫ _) ≫ πX = _ ≫ πX; rw [Category.assoc, g₁, reassoc_of% hq₁]; exact pullback.lift_fst ..
  · change (q ≫ _) ≫ σX = _ ≫ σX; rw [Category.assoc, Over.w ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)), hq₂]
  · change (q ≫ _) ≫ πX = _ ≫ πX; rw [Category.assoc, g₂, reassoc_of% hq₁]; exact pullback.lift_snd ..
  · change (q ≫ _) ≫ σX = _ ≫ σX; rw [Category.assoc, Over.w ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β)), hq₂, hσ]

/-- **The generic-fibre morphism** `G_K ⟶ A` of the glued group, glued from the chart maps `S.chartMapK α`. -/
def genericHom : (Over.pullback (Spec.algebraMap R K)).obj T.gluedOver ⟶ A.toOver :=
  have hglue : ∀ α β : Option (OverSection S.X), pullback.fst ((S.chartCoverK T).f α) ((S.chartCoverK T).f β) ≫ (S.chartMapK α).left =
      pullback.snd ((S.chartCoverK T).f α) ((S.chartCoverK T).f β) ≫ (S.chartMapK β).left := fun α β ↦ by
    obtain ⟨q, hq₁, hq₂⟩ := S.exists_chartInter_lift T α β
    have h := congrArg Over.Hom.left (S.map_chartInter_chartMapK T α β); rw [Over.comp_left, Over.comp_left] at h
    calc _ = q ≫ ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterFst T α β)).left ≫ (S.chartMapK α).left := by rw [← Category.assoc, hq₁]; rfl
      _ = q ≫ ((Over.pullback (Spec.algebraMap R K)).map (S.chartInterSnd T α β)).left ≫ (S.chartMapK β).left := by rw [h]
      _ = _ := by rw [← Category.assoc, hq₂]; rfl
  Over.homMk ((S.chartCoverK T).glueMorphisms (fun α ↦ (S.chartMapK α).left) hglue) ((S.chartCoverK T).hom_ext _ _ fun (α : Option (OverSection S.X)) ↦
    (Scheme.Cover.ι_glueMorphisms_assoc (S.chartCoverK T) _ hglue α _).trans
      ((Over.w (S.chartMapK α)).trans (Over.w ((Over.pullback (Spec.algebraMap R K)).map (T.chartι α))).symm))

/-- On the generic fibre of each chart, `S.genericHom T` is the chart map `S.chartMapK α`. -/
theorem map_chartι_genericHom (α : Option (OverSection S.X)) : (Over.pullback (Spec.algebraMap R K)).map (T.chartι α) ≫ S.genericHom T = S.chartMapK α :=
  Over.OverMorphism.ext ((S.chartCoverK T).ι_glueMorphisms _ _ α)

/-- On the generic fibre of the base chart, `S.genericHom T` is the mark. -/
theorem map_chartι_none_genericHom : (Over.pullback (Spec.algebraMap R K)).map (T.chartι none) ≫ S.genericHom T = S.mark := S.map_chartι_genericHom T none

end StrictLawModelData

/-! ### 4. Group homomorphism property of `S.genericHom T` -/

lemma isDominant_gFMap_of_isSDense {Y Z : Over (Spec (.of R))} (j : Y ⟶ Z)
    [IsOpenImmersion j.left] (hj : IsSDense Z.hom j.left.opensRange) :
    IsDominant ((Over.pullback (Spec.algebraMap R K)).map j).left := by
  have : IsOpenImmersion ((Over.pullback (Spec.algebraMap R K)).map j).left :=
    isOpenImmersion_gFMap j.left (Over.w j)
  have : IsOpenImmersion (TauCeti.genericFiberι R K Z.hom) := TauCeti.isOpenImmersion_genericFiberι R K Z.hom
  let e := TauCeti.genericFiberIsoFiberGenericPoint (K := K) Z.hom
  let s := genericPoint (Spec (.of R))
  have hpre : Set.range ((Over.pullback (Spec.algebraMap R K)).map j).left =
      e.hom ⁻¹' (Z.hom.fiberι s ⁻¹' (j.left.opensRange : Set Z.left)) := by
    ext z
    change z ∈ Set.range ((Over.pullback (Spec.algebraMap R K)).map j).left ↔
      Z.hom.fiberι s (e.hom z) ∈ Set.range j.left
    rw [← Scheme.Hom.comp_apply, TauCeti.genericFiberIsoFiberGenericPoint_hom_fiberι]
    constructor
    · rintro ⟨y, rfl⟩
      change (gFMap (K := K) j.left (Over.w j) ≫ TauCeti.genericFiberι R K Z.hom) y ∈ Set.range j.left
      rw [gFMap_ι, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    · rintro ⟨y, hy⟩
      have hyz : Y.hom y = Spec.algebraMap R K (((Over.pullback (Spec.algebraMap R K)).obj Z).hom z) := by
        rw [← Over.w j, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply,
          show TauCeti.genericFiberι R K Z.hom = pullback.fst Z.hom (Spec.algebraMap R K) from rfl,
          pullback.condition, Scheme.Hom.comp_apply]; rfl
      obtain ⟨w, hw1, _⟩ := Scheme.Pullback.exists_preimage_pullback y _ hyz
      refine ⟨w, (TauCeti.genericFiberι R K Z.hom).isOpenEmbedding.injective ?_⟩
      change (gFMap (K := K) j.left (Over.w j) ≫ TauCeti.genericFiberι R K Z.hom) w = _
      rw [gFMap_ι, Scheme.Hom.comp_apply, hw1, hy]
  refine ⟨?_⟩
  change Dense (Set.range ((Over.pullback (Spec.algebraMap R K)).map j).left)
  rw [hpre]
  exact (hj s).preimage e.hom.homeomorph.isOpenMap

namespace StrictLawModelData

variable {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (S : StrictLawModelData R K A) (T : S.L.TransGlueSystem)

/-- The glued generic-fibre morphism `S.genericHom T : G_K ⟶ A` is a morphism of group schemes. -/
theorem isMonHom_genericHom :
    let : GrpObj T.gluedOver := T.grpObj S.hDense
    IsMonHom (S.genericHom T) := by
  let : GrpObj T.gluedOver := T.grpObj S.hDense
  let F := Over.pullback (Spec.algebraMap R K)
  let G := T.gluedOver
  let φK := S.genericHom T
  let j := T.chartι none
  let D := Over.mk (S.L.mulDom.ι ≫ (S.X ⊗ S.X).hom)
  let ιD : D ⟶ S.X ⊗ S.X := Over.homMk S.L.mulDom.ι rfl
  let mD : D ⟶ S.X := Over.homMk S.L.mulHom S.L.mulOver
  have hm_eq : ιD ≫ (j ⊗ₘ j) ≫ μ[G] = mD ≫ j := Over.OverMorphism.ext <| by
    change S.L.mulDom.ι ≫ (T.chartι none ⊗ₘ T.chartι none).left ≫ (T.gluedMul S.hDense).left =
      S.L.mulHom ≫ (T.chartι none).left
    exact T.mulDom_gluedMul S.hDense
  have hμX : IsIso (Functor.LaxMonoidal.μ F S.X S.X) := inferInstance
  have hμG : IsIso (Functor.LaxMonoidal.μ F G G) := inferInstance
  have hμ_inv : inv (Functor.LaxMonoidal.μ F S.X S.X) =
      lift (F.map (fst S.X S.X)) (F.map (snd S.X S.X)) := by
    refine IsIso.inv_eq_of_hom_inv_id (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, Category.id_comp]; exact Functor.Monoidal.μ_fst F S.X S.X
    · rw [Category.assoc, lift_snd, Category.id_comp]; exact Functor.Monoidal.μ_snd F S.X S.X
  have h_nat : (F.map j ⊗ₘ F.map j) ≫ Functor.LaxMonoidal.μ F G G =
      Functor.LaxMonoidal.μ F S.X S.X ≫ F.map (j ⊗ₘ j) :=
    Functor.LaxMonoidal.μ_natural F j j
  have h_nat_inv : inv (Functor.LaxMonoidal.μ F S.X S.X) ≫ (F.map j ⊗ₘ F.map j) =
      F.map (j ⊗ₘ j) ≫ inv (Functor.LaxMonoidal.μ F G G) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h_nat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let h : F.obj D ⟶ F.obj G ⊗ F.obj G :=
    F.map (ιD ≫ (j ⊗ₘ j)) ≫ inv (Functor.LaxMonoidal.μ F G G)
  have hlhs : h ≫ μ[F.obj G] ≫ φK = F.map mD ≫ S.mark := by
    change (F.map (ιD ≫ (j ⊗ₘ j)) ≫ inv (Functor.LaxMonoidal.μ F G G)) ≫
      (Functor.LaxMonoidal.μ F G G ≫ F.map μ[G]) ≫ φK = _
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← Category.assoc, ← F.map_comp, Category.assoc ιD, hm_eq, F.map_comp, Category.assoc,
      S.map_chartι_none_genericHom T]
  have hrhs : h ≫ (φK ⊗ₘ φK) ≫ μ[A.toOver] = F.map mD ≫ S.mark := by
    have hmc : F.map mD ≫ S.mark =
        (F.map (ιD ≫ fst S.X S.X) ≫ S.mark) * (F.map (ιD ≫ snd S.X S.X) ≫ S.mark) := by
      have h1 : ιD ≫ fst S.X S.X = Over.homMk (S.L.mulDom.ι ≫ prodFst S.X) (by rw [Category.assoc, Over.w]; rfl) :=
        Over.OverMorphism.ext rfl
      have h2 : ιD ≫ snd S.X S.X = Over.homMk (S.L.mulDom.ι ≫ prodSnd S.X) (by rw [Category.assoc, Over.w]; rfl) :=
        Over.OverMorphism.ext rfl
      rw [h1, h2]; exact S.mul_compat
    rw [hmc, Hom.mul_def, F.map_comp, F.map_comp]
    simp only [Category.assoc, ← comp_lift]
    rw [← lift_map, ← hμ_inv,
      show S.mark ⊗ₘ S.mark = (F.map j ⊗ₘ F.map j) ≫ (φK ⊗ₘ φK) by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, S.map_chartι_none_genericHom T],
      Category.assoc, ← Category.assoc (inv (Functor.LaxMonoidal.μ F S.X S.X)), h_nat_inv]
    simp only [F.map_comp, Category.assoc]
  have hdom_ιD : IsDominant (F.map ιD).left :=
    have : IsOpenImmersion ιD.left := inferInstanceAs (IsOpenImmersion S.L.mulDom.ι)
    isDominant_gFMap_of_isSDense (K := K) ιD (by
      simpa only [ιD, Over.homMk_left, Scheme.Opens.opensRange_ι] using S.L.sDense_mulDom)
  have hdom_jj : IsDominant (F.map (j ⊗ₘ j)).left := by
    have : Smooth G.hom := inferInstance
    have : IsOpenImmersion (j ⊗ₘ j).left := by rw [Over.tensorHom_left]; infer_instance
    exact isDominant_gFMap_of_isSDense (K := K) (j ⊗ₘ j)
      (TransGlueSystem.isSDense_opensRange_tensor j j (T.isSDense_chartι_opensRange S.hDense none)
        (T.isSDense_chartι_opensRange S.hDense none))
  have hdom_μ : IsDominant (inv (Functor.LaxMonoidal.μ F G G)).left :=
    have : IsIso (inv (Functor.LaxMonoidal.μ F G G)).left :=
      ((Over.forget _).mapIso (asIso (inv (Functor.LaxMonoidal.μ F G G)))).isIso_hom
    inferInstance
  have hdom_h : IsDominant h.left := by
    have h_eq : h.left = (F.map ιD).left ≫ (F.map (j ⊗ₘ j)).left ≫ (inv (Functor.LaxMonoidal.μ F G G)).left := by
      simp only [h, F.map_comp, Over.comp_left, Category.assoc]
    rw [h_eq]
    exact ⟨(hdom_μ.denseRange.comp hdom_jj.denseRange
      (inv (Functor.LaxMonoidal.μ F G G)).left.continuous).comp hdom_ιD.denseRange
      ((F.map (j ⊗ₘ j)).left ≫ (inv (Functor.LaxMonoidal.μ F G G)).left).continuous⟩
  have hred : IsReduced (F.obj G ⊗ F.obj G).left := by
    have : Smooth (F.obj G).hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom (Spec.algebraMap R K)) inferInstance
    have : Smooth (F.obj G ⊗ F.obj G).hom := by
      change Smooth (pullback.fst (F.obj G).hom (F.obj G).hom ≫ (F.obj G).hom)
      infer_instance
    exact (F.obj G ⊗ F.obj G).hom.isReduced_of_smooth
  have hmul : μ[F.obj G] ≫ φK = (φK ⊗ₘ φK) ≫ μ[A.toOver] :=
    Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated A.toOver.hom
      ((Over.w _).trans (Over.w _).symm) h.left
      (by simpa only [Over.comp_left] using congrArg Over.Hom.left (hlhs.trans hrhs.symm)))
  refine ⟨?_, hmul⟩
  let e : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := η[F.obj G] ≫ φK
  have hee : e * e = e := by
    change lift e e ≫ μ[A.toOver] = _
    dsimp only [e]
    rw [← lift_map_assoc, ← hmul, ← Category.assoc, ← Hom.mul_def]
    change ((1 : 𝟙_ _ ⟶ F.obj G) * 1) ≫ φK = _
    rw [mul_one]; rfl
  have he1 : e = 1 := by simpa using congrArg (· * e⁻¹) hee
  exact he1

end StrictLawModelData
end Lib.AlgebraicGeometry.Neron.Existence
