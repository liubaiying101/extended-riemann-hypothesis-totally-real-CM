module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneNormModel
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Classical.X1.ProjLinePoint
import Mathlib.Tactic.Lemma

/-!
# Morphisms, Normality, Properness, and Dominance of `X₁(M')_O`

Proves `IsNormalScheme (xOne O h5M hM')`, constructs the finite morphism
`xOneToProjLine : xOne O h5M hM' ⟶ projectiveLine O`, and deduces `IsProper`, `IsIntegral`, and
`IsDominant` over `Spec O`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section Normality

/-- `xOne O h5M hM'` is a normal scheme. -/
theorem isNormalScheme_xOne (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]
    (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsNormalScheme (xOne O h5M hM') := by
  let u := xOneCoord O h5M hM'
  have h0 : IsNormalScheme (Spec (.of (projectiveLineNormalization.finiteChart O u))) := by
    have := isIntegrallyClosed_xOneFiniteChart O h5M hM'
    exact (isNormalScheme_Spec_iff _).mpr inferInstance
  have h1 : IsNormalScheme (Spec (.of (projectiveLineNormalization.infinityChart O u))) := by
    have := isIntegrallyClosed_xOneInfinityChart O h5M hM'
    exact (isNormalScheme_Spec_iff _).mpr inferInstance
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun x ↦ ?_
  have hx : x ∈ Set.range (projectiveLineNormalization.ιFinite O u) ∪
      Set.range (projectiveLineNormalization.ιInfinity O u) :=
    (projectiveLineNormalization.range_ιFinite_union_range_ιInfinity O u).ge trivial
  rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨_, projectiveLineNormalization.ιFinite O u, inferInstance, h0, y, rfl⟩
  · exact ⟨_, projectiveLineNormalization.ιInfinity O u, inferInstance, h1, y, rfl⟩

end Normality

section ProjLineMap

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]

@[instance_reducible] def finiteChartCommRing (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    CommRing (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) := inferInstance

@[instance_reducible] def infinityChartCommRing (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    CommRing (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')) := inferInstance

@[instance_reducible] def overlapChartCommRing (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    CommRing (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM')) := inferInstance

def finiteAlgHom (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    O →+* projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM') :=
  algebraMap O _

def infinityAlgHom (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    O →+* projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM') :=
  algebraMap O _

def overlapAlgHom (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    O →+* projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM') :=
  algebraMap O _

def finiteProjPt (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Spec (.of (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))) ⟶
      projectiveLine O :=
  @projectiveLine.polynomialPoint O _
    (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) _
    (finiteAlgHom O h5M hM') 0 ((xOneCoord O h5M hM').integralClosureAdjoinGen O)

def infinityProjPt (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Spec (.of (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM'))) ⟶
      projectiveLine O :=
  @projectiveLine.polynomialPoint O _
    (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')) _
    (infinityAlgHom O h5M hM') 1 (((xOneCoord O h5M hM')⁻¹).integralClosureAdjoinGen O)

def finiteResHom (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM') →+*
      projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM') :=
  (projectiveLineNormalization.finiteChartRestriction O (xOneCoord O h5M hM')).toRingHom

def infinityResHom (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM') →+*
      projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM') :=
  (projectiveLineNormalization.infinityChartRestriction O (xOneCoord O h5M hM')).toRingHom

def specFiniteRes (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Spec (.of (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM'))) ⟶
      Spec (.of (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))) :=
  Spec.map (@CommRingCat.ofHom
    (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))
    (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM'))
    _ _ (finiteResHom O h5M hM'))

def specInfinityRes (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Spec (.of (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM'))) ⟶
      Spec (.of (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM'))) :=
  Spec.map (@CommRingCat.ofHom
    (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM'))
    (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM'))
    _ _ (infinityResHom O h5M hM'))

omit [IsDiscreteValuationRing O] in
lemma xOneToProjLine_compat (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    specFiniteRes O h5M hM' ≫ finiteProjPt O h5M hM' =
      specInfinityRes O h5M hM' ≫ infinityProjPt O h5M hM' := by
  let u := xOneCoord O h5M hM'
  dsimp only [specFiniteRes, specInfinityRes, finiteProjPt, infinityProjPt]
  rw [projectiveLine.SpecMap_polynomialPoint, projectiveLine.SpecMap_polynomialPoint]
  let u₀₁ : (projectiveLineNormalization.overlapChart O u)ˣ :=
    ⟨projectiveLineNormalization.finiteChartRestriction O u (u.integralClosureAdjoinGen O),
      projectiveLineNormalization.infinityChartRestriction O u ((u⁻¹).integralClosureAdjoinGen O),
      Subtype.ext (by
        change ((projectiveLineNormalization.finiteChartRestriction O u (u.integralClosureAdjoinGen O) :
          xOneField O M') * (projectiveLineNormalization.infinityChartRestriction O u
            ((u⁻¹).integralClosureAdjoinGen O) : xOneField O M')) = 1
        rw [projectiveLineNormalization.coe_finiteChartRestriction,
          projectiveLineNormalization.coe_infinityChartRestriction]; simp),
      Subtype.ext (by
        change ((projectiveLineNormalization.infinityChartRestriction O u
          ((u⁻¹).integralClosureAdjoinGen O) : xOneField O M') *
          (projectiveLineNormalization.finiteChartRestriction O u (u.integralClosureAdjoinGen O) :
            xOneField O M')) = 1
        rw [projectiveLineNormalization.coe_finiteChartRestriction,
          projectiveLineNormalization.coe_infinityChartRestriction]; simp)⟩
  let _ := overlapChartCommRing O h5M hM'
  have hf₀ : (finiteResHom O h5M hM').comp (finiteAlgHom O h5M hM') = overlapAlgHom O h5M hM' :=
    RingHom.ext fun r ↦ (projectiveLineNormalization.finiteChartRestriction O u).commutes r
  have hf₁ : (infinityResHom O h5M hM').comp (infinityAlgHom O h5M hM') =
      overlapAlgHom O h5M hM' :=
    RingHom.ext fun r ↦ (projectiveLineNormalization.infinityChartRestriction O u).commutes r
  rw [hf₀, hf₁]
  exact @polynomialPoint_zero_eq_one_inv O
    (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM')) _ _
    (overlapAlgHom O h5M hM') u₀₁

/-- The finite morphism `X₁(M')_O ⟶ ℙ¹_O` extending `t : Y₁(5)_O ⟶ ℙ¹_O`. -/
def xOneToProjLine (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    xOne O h5M hM' ⟶ projectiveLine O :=
  (projectiveLineNormalization.isPushout O (xOneCoord O h5M hM')).desc
    (finiteProjPt O h5M hM') (infinityProjPt O h5M hM') (xOneToProjLine_compat O h5M hM')

omit [IsDiscreteValuationRing O] in
@[reassoc (attr := simp)] lemma ιFinite_comp_xOneToProjLine (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM') ≫ xOneToProjLine O h5M hM' =
      finiteProjPt O h5M hM' := (projectiveLineNormalization.isPushout O _).inl_desc _ _ _

omit [IsDiscreteValuationRing O] in
@[reassoc (attr := simp)] lemma ιInfinity_comp_xOneToProjLine (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM') ≫ xOneToProjLine O h5M hM' =
      infinityProjPt O h5M hM' := (projectiveLineNormalization.isPushout O _).inr_desc _ _ _

instance instIsOver_xOneToProjLine (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    (xOneToProjLine O h5M hM').IsOver (Spec (.of O)) := by
  constructor
  refine (projectiveLineNormalization.isPushout O (xOneCoord O h5M hM')).hom_ext ?_ ?_
  · rw [← Category.assoc, ιFinite_comp_xOneToProjLine]; dsimp only [finiteProjPt]
    rw [projectiveLine.polynomialPoint_over, projectiveLineNormalization.ιFinite_over]; rfl
  · rw [← Category.assoc, ιInfinity_comp_xOneToProjLine]; dsimp only [infinityProjPt]
    rw [projectiveLine.polynomialPoint_over, projectiveLineNormalization.ιInfinity_over]; rfl

omit [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] in
private lemma preimage_chart_subset_other {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (f₀ : O →+* R₁) {a : R₁} (res₁ : R₁ →+* R₂)
    (hloc : letI := res₁.toAlgebra; IsLocalization.Away a R₂)
    (i : Fin 2) {j : Fin 2} (hj : j = i.rev)
    {ι₁ : Spec (.of R₁) ⟶ projectiveLine O}
    (hι₁ : ι₁ = projectiveLine.polynomialPoint O f₀ i a)
    (y : Spec (.of R₁))
    (hy : y ∈ ι₁ ⁻¹ᵁ Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
      (projectiveLine.coord O j)) :
    ∃ q : Spec (.of R₂), Spec.map (@CommRingCat.ofHom R₁ R₂ _ _ res₁) q = y := by
  let _ := res₁.toAlgebra
  have hpre : projectiveLine.polynomialChartι O i ⁻¹ᵁ
      (projectiveLine.polynomialChartι O j ''ᵁ ⊤) = PrimeSpectrum.basicOpen Polynomial.X := by
    subst hj
    rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
    exact projectiveLine.polynomialChartι_preimage_basicOpen_rev O i
  have hUeq : Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
      (projectiveLine.coord O j) = projectiveLine.polynomialChartι O j ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
  rw [hι₁, projectiveLine.polynomialPoint_def, hUeq] at hy
  change (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f₀ a))) y ∈
    projectiveLine.polynomialChartι O i ⁻¹ᵁ (projectiveLine.polynomialChartι O j ''ᵁ ⊤) at hy
  rw [hpre] at hy
  have ha : a ∉ y.asIdeal := fun hm ↦ hy (by
    change Polynomial.eval₂RingHom f₀ a Polynomial.X ∈ y.asIdeal
    simpa using hm)
  have hdisj : Disjoint (Submonoid.powers a : Set R₁) (y.asIdeal : Set R₁) :=
    Set.disjoint_left.mpr fun z hz hzy ↦ by
      obtain ⟨k, rfl⟩ := hz
      exact ha (y.isPrime.mem_of_pow_mem k hzy)
  obtain ⟨⟨q, hq⟩, hqeq⟩ := (IsLocalization.orderIsoOfPrime (Submonoid.powers a) R₂).surjective
    ⟨y.asIdeal, y.isPrime, hdisj⟩
  exact ⟨⟨q, hq⟩, PrimeSpectrum.ext (congrArg Subtype.val hqeq)⟩

omit [IsDiscreteValuationRing O] in
private lemma preimage_xOneToProjLine_zero (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    xOneToProjLine O h5M hM' ⁻¹ᵁ
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
        (projectiveLine.coord O 0) =
      projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM') ''ᵁ ⊤ := by
  let _ := finiteChartCommRing O h5M hM'
  let _ := infinityChartCommRing O h5M hM'
  let _ := overlapChartCommRing O h5M hM'
  let u := xOneCoord O h5M hM'
  let U := Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
    (projectiveLine.coord O 0)
  have hUeq : U = projectiveLine.polynomialChartι O 0 ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
  apply le_antisymm
  · intro x hx
    have hcov : x ∈ Set.range (projectiveLineNormalization.ιFinite O u) ∪
        Set.range (projectiveLineNormalization.ιInfinity O u) :=
      (projectiveLineNormalization.range_ιFinite_union_range_ιInfinity O u).ge trivial
    rcases hcov with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨y, trivial, rfl⟩
    · have hloc := projectiveLineNormalization.isLocalization_away_infinityChartRestriction
        O (xOneCoord O h5M hM')
      obtain ⟨q, hq⟩ := preimage_chart_subset_other O (infinityAlgHom O h5M hM')
        (infinityResHom O h5M hM') hloc 1 rfl (ιInfinity_comp_xOneToProjLine O h5M hM') y hx
      refine ⟨specFiniteRes O h5M hM' q, trivial, ?_⟩
      change (specFiniteRes O h5M hM' ≫ projectiveLineNormalization.ιFinite O u) q = _
      dsimp only [specFiniteRes, finiteResHom]
      rw [projectiveLineNormalization.condition]; exact congrArg _ hq
  · rintro _ ⟨y, _, rfl⟩
    change (projectiveLineNormalization.ιFinite O u ≫ xOneToProjLine O h5M hM') y ∈ U
    rw [ιFinite_comp_xOneToProjLine, hUeq]
    dsimp only [finiteProjPt]
    rw [projectiveLine.polynomialPoint_def]
    exact ⟨_, trivial, rfl⟩

omit [IsDiscreteValuationRing O] in
private lemma preimage_xOneToProjLine_one (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    xOneToProjLine O h5M hM' ⁻¹ᵁ
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
        (projectiveLine.coord O 1) =
      projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM') ''ᵁ ⊤ := by
  let _ := finiteChartCommRing O h5M hM'
  let _ := infinityChartCommRing O h5M hM'
  let _ := overlapChartCommRing O h5M hM'
  let u := xOneCoord O h5M hM'
  let U := Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
    (projectiveLine.coord O 1)
  have hUeq : U = projectiveLine.polynomialChartι O 1 ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
  apply le_antisymm
  · intro x hx
    have hcov : x ∈ Set.range (projectiveLineNormalization.ιFinite O u) ∪
        Set.range (projectiveLineNormalization.ιInfinity O u) :=
      (projectiveLineNormalization.range_ιFinite_union_range_ιInfinity O u).ge trivial
    rcases hcov with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hloc := projectiveLineNormalization.isLocalization_away_finiteChartRestriction
        O (xOneCoord O h5M hM')
      obtain ⟨q, hq⟩ := preimage_chart_subset_other O (finiteAlgHom O h5M hM')
        (finiteResHom O h5M hM') hloc 0 rfl (ιFinite_comp_xOneToProjLine O h5M hM') y hx
      refine ⟨specInfinityRes O h5M hM' q, trivial, ?_⟩
      change (specInfinityRes O h5M hM' ≫ projectiveLineNormalization.ιInfinity O u) q = _
      dsimp only [specInfinityRes, infinityResHom]
      rw [← projectiveLineNormalization.condition]; exact congrArg _ hq
    · exact ⟨y, trivial, rfl⟩
  · rintro _ ⟨y, _, rfl⟩
    change (projectiveLineNormalization.ιInfinity O u ≫ xOneToProjLine O h5M hM') y ∈ U
    rw [ιInfinity_comp_xOneToProjLine, hUeq]
    dsimp only [infinityProjPt]
    rw [projectiveLine.polynomialPoint_def]
    exact ⟨_, trivial, rfl⟩

omit [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] in
private lemma isFinite_restrict_of_chart {X : Scheme.{0}} (f : X ⟶ projectiveLine O)
    (i : Fin 2) {R : Type} [CommRing R] (f₀ : O →+* R) (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]
    (hpre : f ⁻¹ᵁ Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
      (projectiveLine.coord O i) = ι ''ᵁ ⊤)
    (a : R) (hf : ι ≫ f = projectiveLine.polynomialPoint O f₀ i a)
    (hfin : (Polynomial.eval₂RingHom f₀ a).Finite) :
    IsFinite (f ∣_ Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
      (projectiveLine.coord O i)) := by
  let U := Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
    (projectiveLine.coord O i)
  have hU_eq : Set.range (projectiveLine.polynomialChartι O i).base = Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact congrArg SetLike.coe (projectiveLine.opensRange_polynomialChartι O i)
  have hV_eq : Set.range ι.base = Set.range (f ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι, hpre, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.coe_opensRange]
  let eU := IsOpenImmersion.isoOfRangeEq (projectiveLine.polynomialChartι O i) U.ι hU_eq
  let eV := IsOpenImmersion.isoOfRangeEq ι (f ⁻¹ᵁ U).ι hV_eq
  have heU : eU.hom ≫ U.ι = projectiveLine.polynomialChartι O i :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have heV : eV.hom ≫ (f ⁻¹ᵁ U).ι = ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let φ := Polynomial.eval₂RingHom f₀ a
  have hcomm : eV.hom ≫ (f ∣_ U) ≫ eU.inv = Spec.map (CommRingCat.ofHom φ) := by
    rw [← cancel_mono (projectiveLine.polynomialChartι O i), Category.assoc, Category.assoc,
      ← heU, Iso.inv_hom_id_assoc, morphismRestrict_ι, ← Category.assoc, heV, hf,
      projectiveLine.polynomialPoint_def, heU]
  have : IsFinite (Spec.map (CommRingCat.ofHom φ)) := (IsFinite.SpecMap_iff _).mpr hfin
  have h_eq : f ∣_ U = eV.inv ≫ Spec.map (CommRingCat.ofHom φ) ≫ eU.hom := by
    rw [← hcomm]; simp [Category.assoc]
  rw [h_eq]; infer_instance

/-- `xOneToProjLine` is a finite morphism. -/
instance isFinite_xOneToProjLine (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsFinite (xOneToProjLine O h5M hM') := by
  let _ := finiteChartCommRing O h5M hM'
  let _ := infinityChartCommRing O h5M hM'
  let u := xOneCoord O h5M hM'
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun i : Fin 2 ↦ Proj.basicOpen 𝒜 (projectiveLine.coord O i))
    (projectiveLine.iSup_basicOpen_coord_eq_top O) fun i ↦ ?_
  fin_cases i
  · refine isFinite_restrict_of_chart O (xOneToProjLine O h5M hM') 0 (finiteAlgHom O h5M hM')
      (projectiveLineNormalization.ιFinite O u) (preimage_xOneToProjLine_zero O h5M hM')
      (u.integralClosureAdjoinGen O) (ιFinite_comp_xOneToProjLine O h5M hM') ?_
    have heq : Polynomial.eval₂RingHom (finiteAlgHom O h5M hM') (u.integralClosureAdjoinGen O) =
        (algebraMap (Algebra.adjoin O {(u : xOneField O M')}) _).comp
          (adjoinCoordEquivPoly O h5M hM').symm.toRingHom := by
      refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
      · change Polynomial.eval₂ (finiteAlgHom O h5M hM') _ (Polynomial.C r) =
          algebraMap (Algebra.adjoin O {(u : xOneField O M')}) _
            ((adjoinCoordEquivPoly O h5M hM').symm (algebraMap O O[X] r))
        rw [Polynomial.eval₂_C, (adjoinCoordEquivPoly O h5M hM').symm.commutes r]; rfl
      · change Polynomial.eval₂ (finiteAlgHom O h5M hM') _ Polynomial.X =
          algebraMap (Algebra.adjoin O {(u : xOneField O M')}) _
            ((adjoinCoordEquivPoly O h5M hM').symm Polynomial.X)
        rw [Polynomial.eval₂_X]; apply Subtype.ext; rw [Units.coe_integralClosureAdjoinGen]
        unfold adjoinCoordEquivPoly polyToXOneField
        rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm]
        change (u : xOneField O M') = (Polynomial.aeval _ Polynomial.X)
        rw [Polynomial.aeval_X, xOneCoord_val]
    rw [heq]
    exact RingHom.Finite.comp (finite_xOneFiniteChart O h5M hM')
      (RingHom.Finite.of_surjective _ (AlgEquiv.surjective _))
  · refine isFinite_restrict_of_chart O (xOneToProjLine O h5M hM') 1 (infinityAlgHom O h5M hM')
      (projectiveLineNormalization.ιInfinity O u) (preimage_xOneToProjLine_one O h5M hM')
      ((u⁻¹).integralClosureAdjoinGen O) (ιInfinity_comp_xOneToProjLine O h5M hM') ?_
    have heq : Polynomial.eval₂RingHom (infinityAlgHom O h5M hM')
        ((u⁻¹).integralClosureAdjoinGen O) =
        (algebraMap (Algebra.adjoin O {((u⁻¹ : (xOneField O M')ˣ) : xOneField O M')}) _).comp
          (adjoinCoordInvEquivPoly O h5M hM').symm.toRingHom := by
      refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
      · change Polynomial.eval₂ (infinityAlgHom O h5M hM') _ (Polynomial.C r) =
          algebraMap (Algebra.adjoin O {((u⁻¹ : (xOneField O M')ˣ) : xOneField O M')}) _
            ((adjoinCoordInvEquivPoly O h5M hM').symm (algebraMap O O[X] r))
        rw [Polynomial.eval₂_C, (adjoinCoordInvEquivPoly O h5M hM').symm.commutes r]; rfl
      · change Polynomial.eval₂ (infinityAlgHom O h5M hM') _ Polynomial.X =
          algebraMap (Algebra.adjoin O {((u⁻¹ : (xOneField O M')ˣ) : xOneField O M')}) _
            ((adjoinCoordInvEquivPoly O h5M hM').symm Polynomial.X)
        rw [Polynomial.eval₂_X]; apply Subtype.ext; rw [Units.coe_integralClosureAdjoinGen]
        unfold adjoinCoordInvEquivPoly polyInvToXOneField
        rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm]
        change ((u⁻¹ : (xOneField O M')ˣ) : xOneField O M') = (Polynomial.aeval _ Polynomial.X)
        rw [Polynomial.aeval_X]
    rw [heq]
    exact RingHom.Finite.comp (finite_xOneInfinityChart O h5M hM')
      (RingHom.Finite.of_surjective _ (AlgEquiv.surjective _))

instance isProper_xOne (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsProper (xOne O h5M hM' ↘ Spec (.of O)) := by
  have : xOne O h5M hM' ↘ Spec (.of O) =
      xOneToProjLine O h5M hM' ≫ (projectiveLine O ↘ Spec (.of O)) :=
    ((instIsOver_xOneToProjLine O h5M hM').comp_over).symm
  rw [this]; infer_instance

end ProjLineMap

section Connectedness

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]

omit [IsDiscreteValuationRing O] in
/-- `xOne O h5M hM'` is an integral scheme. -/
theorem isIntegral_xOne (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsIntegral (xOne O h5M hM') := by
  have : IsDomain (xOneField O M') := inferInstance
  exact inferInstance

end Connectedness

end Lib.HilbertModularForms.Geometry.Classical.X1
