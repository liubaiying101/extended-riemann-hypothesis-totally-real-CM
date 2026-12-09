module

public import Lib.General.Geometry.GaloisCovers
public import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets
public import Lib.HilbertGalois.Carayol.CarayolModuliPoint
import Mathlib.CategoryTheory.Limits.MorphismProperty

/-!
# Hecke graph-closure covers `CarayolGraphClosure` over Kuga–Sato varieties `A^ν`

Instantiates `New.Variety.ReducedClosure` (`Lib.General.Geometry.GaloisCovers`) for finite families
of right adelic translations `γ : J → D.QuatAdelic` acting on complex Kuga–Sato points
`datumPt : CarayolModuliPoint F D ν → (New.specOver R ℂ ⟶ Y)`:
* proves properness and projectivity (`HasProjEmbedding`) of every `CarayolGraphClosure`,
* constructs the degree-2 Hecke correspondence cover `W → Y` at a split place `v` with legs
  `(π₁, uT, uS)` indexed by `CarayolLegIdx (CarayolDim1Subspace v) Unit`,
* proves valuative-arc existence (`Spec V ⟶ W.left`) centred at every point of `W` over countable
  Noetherian `R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section GraphClosure

variable {F : Type} [Field F] [NumberField F]

/-- Reduced closure in `∏_{j : J} Y` over `Spec R` of the tuples `(datumPt (a.act (γ j)))_{j : J}`
of right-translated complex Kuga–Sato moduli points. -/
abbrev CarayolGraphClosure {D : QuatAlg F} {R : Type} [CommRing R] [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} {ν : ℕ}
    (datumPt : CarayolModuliPoint F D ν → (New.specOver R ℂ ⟶ Y))
    {J : Type} [Finite J] (γ : J → D.QuatAdelic) : Type 1 :=
  New.Variety.ReducedClosure (Z := fun _ : J ↦ Y)
    (fun (j : J) (a : CarayolModuliPoint F D ν) ↦ datumPt (a.act (γ j)))

/-- Every `CarayolGraphClosure` inside a finite product of projective proper `Spec R`-schemes is
proper and projective (`HasProjEmbedding`) over `Spec R`. -/
theorem carayolGraphClosure_isProper_and_projective {D : QuatAlg F} {R : Type} [CommRing R]
    [Algebra R ℂ] {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.HasProjEmbedding Y.hom] {ν : ℕ}
    {datumPt : CarayolModuliPoint F D ν → (New.specOver R ℂ ⟶ Y)}
    {J : Type} [Finite J] {γ : J → D.QuatAdelic}
    (C : CarayolGraphClosure datumPt γ) :
    IsProper C.scheme.hom ∧ New.Variety.HasProjEmbedding C.scheme.hom := by
  obtain ⟨κ, N, _, hN⟩ := (New.Variety.hasProjEmbedding_iff Y.hom).1 ‹_›
  let := Fintype.ofFinite J
  have h_proper_prod : IsProper (∏ᶜ fun _ : J ↦ Y).hom := by
    let P : MorphismProperty Scheme := @IsProper
    have : (P.overObj (X := Spec (CommRingCat.of R))).IsClosedUnderBinaryProducts := by
      refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
      rintro _ ⟨F, hF⟩
      have : Limits.HasLimit (Limits.pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)) :=
        Limits.hasLimit_of_iso (Limits.diagramIsoPair F)
      refine (P.overObj (X := Spec (CommRingCat.of R))).prop_of_iso
        (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair F)).symm ?_
      have hc := Limits.limit.isLimit (Limits.pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩))
      have h_pb := Over.isPullback_of_binaryFan_isLimit _ hc
      have h_mem := P.comp_mem _ _ (P.of_isPullback h_pb (hF ⟨.left⟩)) (hF ⟨.right⟩)
      rwa [Over.w] at h_mem
    have : (P.overObj (X := Spec (CommRingCat.of R))).IsClosedUnderFiniteProducts :=
      ObjectProperty.IsClosedUnderFiniteProducts.mk'
    exact (P.overObj (X := Spec (CommRingCat.of R))).prop_product (fun _ : J ↦ ‹IsProper Y.hom›)
  have h_prod : (New.LineBundle.pi fun j : J ↦
      N.pull (Limits.Pi.π (fun _ : J ↦ Y) j).left).IsProjEmbedding (∏ᶜ fun _ : J ↦ Y).hom :=
    New.LineBundle.isProjEmbedding_pi (Limits.Pi.π _) (fun _ ↦ hN) (Limits.Pi.hom_ext _ _)
  have h_emb : New.Variety.HasProjEmbedding C.scheme.hom := by
    rw [← C.incl.w]
    exact ⟨h_prod.comp C.incl.left⟩
  exact ⟨inferInstance, h_emb⟩

/-- Constructs the Hecke graph-closure cover `W → Y` at a split place `v` with legs `(π₁, uT, uS)`
indexed by `CarayolLegIdx (CarayolDim1Subspace v) Unit` realizing `(1, T_v, S_v)` on complex
Kuga–Sato points `datumPt`. -/
theorem carayolGraphClosure_exists_hecke_legs {D : QuatAlg F} {R : Type} [CommRing R]
    [Algebra R ℂ] {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.HasProjEmbedding Y.hom] {ν : ℕ}
    (datumPt : CarayolModuliPoint F D ν → (New.specOver R ℂ ⟶ Y))
    (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    [Fintype (CarayolDim1Subspace v)] :
    ∃ (W : Over (Spec (CommRingCat.of R))) (_ : IsProper W.hom)
      (_ : AlgebraicGeometry.IsReduced W.left) (_ : New.Variety.HasProjEmbedding W.hom)
      (pt : CarayolModuliPoint F D ν → (New.specOver R ℂ ⟶ W))
      (π₁ : W ⟶ Y) (uT : CarayolDim1Subspace v → (W ⟶ Y)) (uS : Unit → (W ⟶ Y)),
      New.IsSeparatingFamily (fun a : CarayolModuliPoint F D ν ↦ (pt a).left) ∧
      (∀ a : CarayolModuliPoint F D ν, pt a ≫ π₁ = datumPt a) ∧
      (∀ (a : CarayolModuliPoint F D ν) (L : CarayolDim1Subspace v),
        pt a ≫ uT L = datumPt (a.act (carayolCosetElem D v φ_v L.1))) ∧
      (∀ a : CarayolModuliPoint F D ν,
        pt a ≫ uS () = datumPt (a.act (D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)))) := by
  let C : CarayolGraphClosure datumPt (carayolLegToCosetElem D v φ_v) :=
    Nonempty.some inferInstance
  obtain ⟨h_prop, h_emb⟩ := carayolGraphClosure_isProper_and_projective C
  refine ⟨C.scheme, h_prop, inferInstance, h_emb, C.point, C.proj (.inl ()),
    fun L ↦ C.proj (.inr (.inl L)), fun u ↦ C.proj (.inr (.inr u)),
    C.isSeparatingFamily, ?_, ?_, ?_⟩
  · intro a
    simpa [carayolLegToCosetElem] using C.point_comp_proj a (.inl ())
  · intro a L
    simpa [carayolLegToCosetElem] using C.point_comp_proj a (.inr (.inl L))
  · intro a
    simpa [carayolLegToCosetElem] using C.point_comp_proj a (.inr (.inr ()))

/-- Valuative arc existence on a `CarayolGraphClosure` over a Noetherian ring `R`: given a finite
dense subset `pts : ι → CarayolModuliPoint F D ν`, every point `z : C.scheme.left` is the closed
point of an arc `α : Spec V ⟶ C.scheme.left` extending some `C.point (pts i)`. -/
theorem carayolGraphClosure_exists_arc {D : QuatAlg F} {R : Type} [CommRing R]
    [IsNoetherianRing R] [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.HasProjEmbedding Y.hom] {ν : ℕ}
    {datumPt : CarayolModuliPoint F D ν → (New.specOver R ℂ ⟶ Y)}
    {J ι : Type} [Finite J] [Finite ι] {γ : J → D.QuatAdelic}
    (C : CarayolGraphClosure datumPt γ)
    (pts : ι → CarayolModuliPoint F D ν)
    (hdense : New.IsDenseFamily fun i : ι ↦ (C.point (pts i)).left)
    (z : C.scheme.left) :
    ∃ (i : ι) (v : Valuation ℂ NNReal)
      (α : Spec (CommRingCat.of v.valuationSubring) ⟶ C.scheme.left),
      New.specMap v.valuationSubring.subtype ≫ α = (C.point (pts i)).left ∧
      α (closedPoint (CommRingCat.of v.valuationSubring)) = z := by
  have : IsProper C.scheme.hom := (carayolGraphClosure_isProper_and_projective C).1
  have : IsLocallyNoetherian C.scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  exact New.exists_valuative_arc_of_isDenseFamily _ hdense z

end GraphClosure

end Lib.HilbertGalois.Carayol
