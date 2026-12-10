module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.Shimura.ThetaModuli.FlatClosure
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.CategoryTheory.Limits.MorphismProperty

/-!
# Flat projective closure `M_{D, E_d} → Spec R` & total theta closure `A → M_{D, E_d}`

Uses `New.exists_reduced_projective_closure`, `New.exists_valuative_arc_of_isDenseFamily`,
`carayol_hasGoodReduction`, `carayol_theta_isCutOut_reduction`, and
`New.Variety.ThetaNull.exists_isFlatClosure` (all 100% PEL-free!) to construct:
* the reduced projective base scheme `M_{D, E_d} → Spec R` from dense Carayol theta-null points,
* good-reduction valuative arcs covering every point of `M_{D, E_d}` over maximal ideals of `R`,
* the flat projective total family `A → M_{D, E_d}` with `New.Variety.ThetaNull.IsFlatClosure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule NNReal IsLocalRing
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ThetaClosure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Bundled complex Carayol theta-point family over a finite index set `J` of theta coordinates and
a finite set `I` of level-torsion indices, parametrized by `κ` (points of `ℍ × Dˣ(𝔸^f)`) over a
good-reduction ring `R ⊆ E_d`. -/
structure CarayolComplexPointData (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)) where
  J : Type
  [fintypeJ : Fintype J]
  I : Type
  [fintypeI : Fintype I]
  κ : Type
  emb : CommRingCat.of R ⟶ CommRingCat.of ℂ
  levelCoords : κ → I → J → ℂ
  levelCoords_ne : ∀ (n : κ) (a : I), levelCoords n a ≠ 0
  fiberCoords : κ → carayolTangentSpace F → J → ℂ
  fiberCoords_ne : ∀ (n : κ) (z : carayolTangentSpace F), fiberCoords n z ≠ 0

attribute [instance] CarayolComplexPointData.fintypeJ CarayolComplexPointData.fintypeI

/-- Reduced projective closure of the Carayol level-point theta-null coordinates inside
`(∏_{a : I} ℙ^J) × Spec R`, giving a reduced proper projective `Spec R`-scheme `M` equipped with
dense separating complex points `η : κ → (Spec ℂ ⟶ M)` and linear systems `P : I → LineBundle M J`
whose homogeneous coordinates at `η n` are `C.levelCoords n a`. -/
theorem exists_carayol_base_closure {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R) :
    ∃ (M : Over (Spec (CommRingCat.of R)))
      (_ : IsProper M.hom) (_ : AlgebraicGeometry.IsReduced M.left)
      (_ : New.Variety.HasProjEmbedding M.hom)
      (η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left))
      (P : C.I → New.LineBundle M.left C.J),
      New.IsSeparatingFamily η ∧
      (∀ n : C.κ, η n ≫ M.hom = Spec.map C.emb) ∧
      (∀ a : C.I, (P a).IsLinearSystem) ∧
      (∀ (n : C.κ) (a : C.I), (P a).IsHomogeneousCoords (η n) (C.levelCoords n a)) := by
  let S : Scheme := Spec (CommRingCat.of R)
  let Z : C.I → Over S := fun _ ↦ Over.mk (Limits.prod.snd : New.ProjSpace C.J ⨯ S ⟶ S)
  have h_coords (n : C.κ) (a : C.I) :
      ∃ p : Spec (CommRingCat.of ℂ) ⟶ New.ProjSpace C.J ⨯ S,
        p ≫ Limits.prod.snd = Spec.map C.emb ∧
        ((New.ProjSpace.hyperplaneBundle C.J).pull Limits.prod.fst).IsHomogeneousCoords p
          (C.levelCoords n a) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (C.levelCoords_ne n a)
    exact New.ProjSpace.exists_isHomogeneousCoords (Spec.map C.emb) hj.isUnit
  choose p hp_over hp_coords using h_coords
  let pt (n : C.κ) : Over.mk (Spec.map C.emb) ⟶ ∏ᶜ Z :=
    Limits.Pi.lift fun a : C.I ↦ Over.homMk (p n a) (hp_over n a)
  obtain ⟨Y, i, η, hi, h_fac, h_sep⟩ := New.exists_reduced_closure fun n : C.κ ↦ (pt n).left
  let M : Over S := Over.mk (i ≫ (∏ᶜ Z).hom)
  have h_proper_Z (a : C.I) : IsProper (Z a).hom :=
    New.isProjEmbedding_projSpace.isProper
  have h_proper_prod : IsProper (∏ᶜ Z).hom := by
    let P : MorphismProperty Scheme := @IsProper
    have : (P.overObj (X := S)).IsClosedUnderBinaryProducts := by
      refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
      rintro _ ⟨F, hF⟩
      have : Limits.HasLimit (Limits.pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)) :=
        Limits.hasLimit_of_iso (Limits.diagramIsoPair F)
      refine (P.overObj (X := S)).prop_of_iso
        (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair F)).symm ?_
      have hc := Limits.limit.isLimit (Limits.pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩))
      have h_pb := Over.isPullback_of_binaryFan_isLimit _ hc
      have h_mem := P.comp_mem _ _ (P.of_isPullback h_pb (hF ⟨.left⟩)) (hF ⟨.right⟩)
      rwa [Over.w] at h_mem
    have : (P.overObj (X := S)).IsClosedUnderFiniteProducts :=
      ObjectProperty.IsClosedUnderFiniteProducts.mk'
    exact (P.overObj (X := S)).prop_product h_proper_Z
  have hM_proper : IsProper M.hom :=
    MorphismProperty.comp_mem @IsProper i (∏ᶜ Z).hom inferInstance h_proper_prod
  have hM_red : AlgebraicGeometry.IsReduced M.left := h_sep.1
  let π : ∀ a : C.I, M ⟶ Z a := fun a ↦ Over.homMk i rfl ≫ Limits.Pi.π Z a
  have h_proj : (New.LineBundle.pi fun a : C.I ↦
      ((New.ProjSpace.hyperplaneBundle C.J).pull Limits.prod.fst).pull (π a).left).IsProjEmbedding
      M.hom := by
    refine New.LineBundle.isProjEmbedding_pi π (fun _ ↦ New.isProjEmbedding_projSpace) ?_
    intro T x y hxy
    have hxy_prod : x ≫ Over.homMk (U := M) (V := ∏ᶜ Z) i rfl =
        y ≫ Over.homMk (U := M) (V := ∏ᶜ Z) i rfl :=
      Limits.Pi.hom_ext _ _ fun a ↦ by simpa [π, Category.assoc] using hxy a
    exact Over.OverMorphism.ext ((cancel_mono i).1 (congrArg CommaMorphism.left hxy_prod))
  refine ⟨M, hM_proper, hM_red, ⟨h_proj⟩, η,
    fun a ↦ ((New.ProjSpace.hyperplaneBundle C.J).pull Limits.prod.fst).pull (π a).left,
    h_sep, fun n ↦ ?_, fun a ↦ (New.ProjSpace.isLinearSystem_hyperplaneBundle.pull _).pull _,
    fun n a ↦ ?_⟩
  · have h_comp : η n ≫ (i ≫ (∏ᶜ Z).hom) = (pt n).left ≫ (∏ᶜ Z).hom := by
      rw [← Category.assoc, h_fac n]
    simpa [M] using h_comp.trans (pt n).w
  · rw [New.LineBundle.IsHomogeneousCoords.pull_iff]
    have h_eq : η n ≫ (π a).left = p n a := by
      have h1 : η n ≫ i = (pt n).left := h_fac n
      have h2 : (pt n ≫ Limits.Pi.π Z a).left = p n a :=
        congrArg CommaMorphism.left (Limits.Pi.lift_comp_π
          (fun b : C.I ↦ (Over.homMk (p n b) (hp_over n b) : Over.mk (Spec.map C.emb) ⟶ Z b)) a)
      change (η n ≫ i) ≫ (Limits.Pi.π Z a).left = p n a
      rw [h1]
      exact h2
    rw [h_eq]
    exact hp_coords n a

/-- Good-reduction valuative arcs on proper `M → Spec R` (`R` Noetherian): given finitely many
dense complex points `η ∘ j`, every `z : M.left` specializes to the closed point of an arc
`α : Spec V ⟶ M.left` extending some `η (j i)` whose base point lies over a maximal ideal of `R`. -/
theorem exists_carayol_good_arc {R : Type} [CommRing R] [IsNoetherianRing R]
    {M : Over (Spec (CommRingCat.of R))} [IsProper M.hom]
    {κ ι : Type} [Finite ι] (j : ι → κ)
    {η : κ → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (h_dense : New.IsDenseFamily fun i : ι ↦ η (j i)) (z : M.left) :
    ∃ (i : ι) (v : Valuation ℂ NNReal) (α : Spec (CommRingCat.of v.valuationSubring) ⟶ M.left),
      New.specMap v.valuationSubring.subtype ≫ α = η (j i) ∧
      z ⤳ α (closedPoint v.valuationSubring) ∧
      (M.hom (α (closedPoint v.valuationSubring))).asIdeal.IsMaximal := by
  have h_noeth : IsLocallyNoetherian M.left :=
    LocallyOfFiniteType.isLocallyNoetherian M.hom
  obtain ⟨m, hm, hzm⟩ := (M.hom z).asIdeal.exists_le_maximal (M.hom z).isPrime.ne_top
  obtain ⟨w, hzw, hw⟩ : ∃ w : M.left, z ⤳ w ∧ M.hom w = ⟨m, hm.isPrime⟩ :=
    M.hom.isClosedMap.specializingMap
      ((PrimeSpectrum.le_iff_specializes _ ⟨m, hm.isPrime⟩).mp hzm)
  obtain ⟨i, v, α, hα, rfl⟩ := New.exists_valuative_arc_of_isDenseFamily _ h_dense w
  refine ⟨i, v, α, hα, hzw, ?_⟩
  rw [hw]
  exact hm

/-- Flat projective closure of the Carayol complex fibres `C.fiberCoords n z` over `M`: given a
finite dense subfamily `j : ι → C.κ`, cut degree `i` for `(r, σ)`, complex fibre cut-outness, and
good-reduction specialization at every point of `M`, produces `A : Over M.left`, `N : LineBundle A.left C.J`,
and `e : ∀ n, V → (Over.mk (η n) ⟶ A)` satisfying `New.Variety.ThetaNull.IsFlatClosure`. -/
theorem exists_carayol_total_flatClosure {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R)
    {M : Over (Spec (CommRingCat.of R))} [AlgebraicGeometry.IsReduced M.left]
    {ι : Type} [Finite ι] (j : ι → C.κ)
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_dense : New.IsDenseFamily fun a : ι ↦ η (j a))
    {P : C.I → New.LineBundle M.left C.J} (hP : ∀ a : C.I, (P a).IsLinearSystem)
    {r i : ℕ} {σ : ℕ → ℕ} (hr : 1 < r)
    (hdeg : New.Variety.ThetaNull.IsCutDegree C.J i r σ)
    (hfib : ∀ n : C.κ, New.Variety.ThetaNull.IsCutOutAt r i σ P (η n) (Set.range (C.fiberCoords n)))
    (hspec : New.Variety.AllSpecializeTo M.left fun {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ M.left) ↦
      ∃ Z : Set (C.J → k), New.Variety.ThetaNull.IsCutOutAt r i σ P t Z) :
    ∃ (A : Over M.left) (N : New.LineBundle A.left C.J)
      (e : ∀ n : C.κ, carayolTangentSpace F → (Over.mk (η n) ⟶ A)),
      New.Variety.ThetaNull.IsFlatClosure C.fiberCoords N e := by
  exact New.Variety.ThetaNull.exists_isFlatClosure j hη_dense hP hr hdeg C.fiberCoords_ne hfib hspec

end ThetaClosure

end Lib.HilbertGalois.Carayol
