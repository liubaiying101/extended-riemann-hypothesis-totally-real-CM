module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupGlue
public import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLaw
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMul0
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBiratAux
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBiratMul
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-! # Generic-fibre chart maps of the glued group of a strict-law model (BLR §5.1–§5.3)

For a strict-law model `S` of an abelian variety `A / K` and a transition glue system `T` with glued
group `G = T.gluedOver`, the chart `T.chartι (some a)` is left multiplication by the `R`-section `a`.
This file defines the `K`-morphisms `S.chartMapK α : X_K ⟶ A` (the mark, translated by the generic
point of `a`) and shows that, on the open where `a · x` is given by the birational law, the charts
of `G` and the maps `S.chartMapK α` are intertwined by the same `R`-morphism `S.mulSec a`. -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
open BiratAux StrictBirationalGroupLaw

lemma leftGraph_over {S : Scheme.{u}} {X : Over S} (a : OverSection X) : leftGraph a ≫ (X ⊗ X).hom = X.hom := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ X.hom = _
  rw [pullback.lift_fst_assoc, Category.assoc, a.2, Category.comp_id]

namespace StrictLawModelData

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (S : StrictLawModelData R K A)

/-- The mark `X_K ⟶ A`: the open immersion of the generic fibre of `S.X` onto `S.U ⊆ A`. -/
def mark : (Over.pullback (Spec.algebraMap R K)).obj S.X ⟶ A.toOver := S.genericIso.hom ≫ Over.homMk S.U.ι rfl

/-- The generic point of an `R`-section of `S.X`, as a `K`-point of the generic fibre. -/
def sectionK (a : OverSection S.X) : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback (Spec.algebraMap R K)).obj S.X :=
  Over.homMk (pullback.lift (Spec.algebraMap R K ≫ a.1) (𝟙 _) (by rw [Category.assoc, Category.id_comp]; exact (congrArg (Spec.algebraMap R K ≫ ·) a.2).trans (Category.comp_id _))) (by simp)

/-- The `K`-point of `A` cut out by an `R`-section of `S.X`. -/
def pointK (a : OverSection S.X) : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := S.sectionK a ≫ S.mark

/-- The chart maps `X_K ⟶ A`: the mark on the base chart, and its translate by `S.pointK a` on the chart of `a`. -/
def chartMapK : Option (OverSection S.X) → ((Over.pullback (Spec.algebraMap R K)).obj S.X ⟶ A.toOver)
  | none => S.mark
  | some a => S.mark ≫ (TauCeti.leftTranslation (S.pointK a)).hom

/-- The open of `S.X` on which left multiplication by the section `a` is given by the birational law. -/
def mulSecDom (a : OverSection S.X) : S.X.left.Opens := leftGraph a ⁻¹ᵁ S.L.mulDom

/-- The graph `x ↦ (a, x)` from `S.mulSecDom a` into the domain of the birational law. -/
def mulSecGraph (a : OverSection S.X) : Over.mk ((S.mulSecDom a).ι ≫ S.X.hom) ⟶ Over.mk (S.L.mulDom.ι ≫ (S.X ⊗ S.X).hom) :=
  Over.homMk (IsOpenImmersion.lift S.L.mulDom.ι ((S.mulSecDom a).ι ≫ leftGraph a) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2))
    (by change _ ≫ S.L.mulDom.ι ≫ (S.X ⊗ S.X).hom = (S.mulSecDom a).ι ≫ S.X.hom; rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, leftGraph_over])

/-- Left multiplication `x ↦ a · x` by the section `a`, on `S.mulSecDom a`. -/
def mulSec (a : OverSection S.X) : Over.mk ((S.mulSecDom a).ι ≫ S.X.hom) ⟶ S.X :=
  S.mulSecGraph a ≫ (Over.homMk S.L.mulHom S.L.mulOver : Over.mk (S.L.mulDom.ι ≫ (S.X ⊗ S.X).hom) ⟶ S.X)

/-- On `S.mulSecDom a`, the chart of `a` in the glued group is the base chart after `S.mulSec a`. -/
lemma mulSec_chartι (T : S.L.TransGlueSystem) (a : OverSection S.X) :
    S.mulSec a ≫ T.chartι none = (Over.homMk (S.mulSecDom a).ι rfl : Over.mk ((S.mulSecDom a).ι ≫ S.X.hom) ⟶ S.X) ≫ T.chartι (some a) := by
  ext1
  change IsOpenImmersion.lift S.L.mulDom.ι _ _ ≫ S.L.mulHom ≫ (T.chartι none).left = (S.mulSecDom a).ι ≫ (T.chartι (some a)).left
  rw [← T.mulDom_m₀ S.hDense, IsOpenImmersion.lift_fac_assoc, Category.assoc, T.leftGraph_m₀ S.hDense a]

/-- On the generic fibre of `S.mulSecDom a`, the mark turns `S.mulSec a` into translation by `S.pointK a`. -/
lemma map_mulSec_mark (a : OverSection S.X) :
    (Over.pullback (Spec.algebraMap R K)).map (S.mulSec a) ≫ S.mark =
      (Over.pullback (Spec.algebraMap R K)).map (Over.homMk (S.mulSecDom a).ι rfl : Over.mk ((S.mulSecDom a).ι ≫ S.X.hom) ⟶ S.X) ≫
        S.mark ≫ (TauCeti.leftTranslation (S.pointK a)).hom := by
  let F := Over.pullback (Spec.algebraMap R K); let X := S.X; let D := S.mulSecDom a
  let ιD : Over.mk (D.ι ≫ X.hom) ⟶ X := Over.homMk D.ι rfl
  let γ : X ⟶ X ⊗ X := Over.homMk (leftGraph a) (leftGraph_over a)
  let q₁ : Over.mk (S.L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X := Over.homMk (S.L.mulDom.ι ≫ prodFst X) (by rw [Category.assoc, Over.w]; rfl)
  let q₂ : Over.mk (S.L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X := Over.homMk (S.L.mulDom.ι ≫ prodSnd X) (by rw [Category.assoc, Over.w]; rfl)
  have hc : F.map (Over.homMk S.L.mulHom S.L.mulOver : Over.mk (S.L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X) ≫ S.mark = (F.map q₁ ≫ S.mark) * (F.map q₂ ≫ S.mark) := S.mul_compat
  have h1 : S.mulSecGraph a ≫ q₁ = ιD ≫ γ ≫ fst X X := Over.OverMorphism.ext (by
    change IsOpenImmersion.lift _ _ _ ≫ S.L.mulDom.ι ≫ prodFst X = D.ι ≫ leftGraph a ≫ prodFst X; rw [IsOpenImmersion.lift_fac_assoc, Category.assoc])
  have h2 : S.mulSecGraph a ≫ q₂ = ιD ≫ γ ≫ snd X X := Over.OverMorphism.ext (by
    change IsOpenImmersion.lift _ _ _ ≫ S.L.mulDom.ι ≫ prodSnd X = D.ι ≫ leftGraph a ≫ prodSnd X; rw [IsOpenImmersion.lift_fac_assoc, Category.assoc])
  have hg : F.map γ ≫ ((F.map (fst X X) ≫ S.mark) * (F.map (snd X X) ≫ S.mark)) = S.mark ≫ (TauCeti.leftTranslation (S.pointK a)).hom := by
    rw [Hom.mul_def]; exact generic_leftGraph_mul (K := K) (M := S.M) a.1 a.2
  change F.map (S.mulSecGraph a ≫ Over.homMk S.L.mulHom S.L.mulOver) ≫ S.mark = F.map ιD ≫ S.mark ≫ (TauCeti.leftTranslation (S.pointK a)).hom
  rw [F.map_comp, Category.assoc, hc, MonObj.comp_mul, ← Category.assoc (F.map (S.mulSecGraph a)), ← F.map_comp, h1,
    ← Category.assoc (F.map (S.mulSecGraph a)), ← F.map_comp, h2, ← hg, MonObj.comp_mul, MonObj.comp_mul]
  simp only [Functor.map_comp, Category.assoc]

/-- `S.X` has a point outside its special fibre. -/
lemma exists_ne_closedPoint : ∃ x : S.X.left, S.X.hom x ≠ closedPoint R := by
  obtain ⟨u⟩ := S.M.nonempty_U
  exact ⟨_, (TauCeti.range_genericFiberι_of_isDiscreteValuationRing R K S.X.hom).le ⟨S.genericIso.inv.left u, rfl⟩⟩

/-- `S.mulSecDom a` meets the generic fibre of `S.X`. -/
lemma exists_mem_mulSecDom_ne_closedPoint (a : OverSection S.X) : ∃ d ∈ S.mulSecDom a, S.X.hom d ≠ closedPoint R := by
  obtain ⟨x₁, hw⟩ := S.exists_ne_closedPoint (K := K); let s : Spec (.of R) := S.X.hom x₁
  have : Surjective (prodFst S.X) := inferInstanceAs (Surjective (pullback.fst S.X.hom S.X.hom))
  obtain ⟨z₀, hz₀⟩ := (prodFst S.X).surjective (a.1 s)
  obtain ⟨y₀, hy₀⟩ : z₀ ∈ Set.range ((prodFst S.X).fiberι (a.1 s)) := by rw [(prodFst S.X).range_fiberι]; exact hz₀
  have : Nonempty ((prodFst S.X).fiber (a.1 s)) := ⟨y₀⟩
  obtain ⟨y, hy⟩ := (S.L.leftXDense_mulDom (a.1 s)).nonempty
  have hpy : prodFst S.X ((prodFst S.X).fiberι (a.1 s) y) = a.1 s :=
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp ((prodFst S.X).range_fiberι (a.1 s) ▸ Set.mem_range_self y))
  obtain ⟨d, hd⟩ : (prodFst S.X).fiberι (a.1 s) y ∈ Set.range (leftGraph a) := by
    rw [show Set.range (leftGraph a) = prodFst S.X ⁻¹' Set.range a.1 from range_leftGraph S.X a.1 a.2]; exact ⟨s, hpy.symm⟩
  refine ⟨d, show leftGraph a d ∈ S.L.mulDom from hd ▸ hy, ?_⟩
  have h3 : a.1 (S.X.hom d) = a.1 s := by
    rw [← hpy, ← hd, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, show leftGraph a ≫ prodFst S.X = S.X.hom ≫ a.1 from pullback.lift_fst ..]
  have key : ∀ t, S.X.hom (a.1 t) = t := fun t ↦ by rw [← Scheme.Hom.comp_apply, a.2]; rfl
  rw [← key (S.X.hom d), h3, key]; exact hw

/-- **Chart data.** For every chart index `α` there is an open `D ⊆ S.X` meeting the generic fibre and an
`R`-morphism `m : D ⟶ S.X` which turns the base chart of the glued group into the chart `α`, and the
mark into `S.chartMapK α`. -/
theorem exists_chart_mul (T : S.L.TransGlueSystem) (α : Option (OverSection S.X)) :
    ∃ (D : S.X.left.Opens) (_ : ∃ d ∈ D, S.X.hom d ≠ closedPoint R) (m : Over.mk (D.ι ≫ S.X.hom) ⟶ S.X),
      m ≫ T.chartι none = (Over.homMk D.ι rfl : Over.mk (D.ι ≫ S.X.hom) ⟶ S.X) ≫ T.chartι α ∧
      (Over.pullback (Spec.algebraMap R K)).map m ≫ S.mark =
        (Over.pullback (Spec.algebraMap R K)).map (Over.homMk D.ι rfl : Over.mk (D.ι ≫ S.X.hom) ⟶ S.X) ≫ S.chartMapK α := by
  cases α with
  | none =>
    obtain ⟨d, hd⟩ := S.exists_ne_closedPoint (K := K)
    exact ⟨⊤, ⟨d, trivial, hd⟩, Over.homMk (⊤ : S.X.left.Opens).ι rfl, rfl, rfl⟩
  | some a => exact ⟨S.mulSecDom a, S.exists_mem_mulSecDom_ne_closedPoint a, S.mulSec a, S.mulSec_chartι T a, S.map_mulSec_mark a⟩

end StrictLawModelData
end Lib.AlgebraicGeometry.Neron.Existence
