module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenScheme
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import Lib.HilbertModularForms.Geometry.Classical.X1.ProjLinePoint
import Mathlib.Tactic.Lemma

/-!
# Morphisms, Finiteness, Properness, and Dominance of `xOneGen O hM'4 hM'` (`M' ≥ 4`, odd)

Constructs `xOneGenToProjLine : xOneGen O hM'4 hM' ⟶ projectiveLine O`, proves
`isFinite_xOneGenToProjLine`, and deduces `isProper_xOneGen` and `isDominant_xOneGen`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry
open projectiveLineNormalization

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section MapsGen

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]
variable (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))

/-- `O[X] →+* finiteChart O u` sending `X ↦ u`. -/
def finiteAlgHomGen :
    Polynomial O →+* finiteChart O (xOneGenCoord O hM'4 hM') :=
  Polynomial.eval₂RingHom (algebraMap O _) ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O)

/-- `O[X] →+* infinityChart O u` sending `X ↦ u⁻¹`. -/
def infinityAlgHomGen :
    Polynomial O →+* infinityChart O (xOneGenCoord O hM'4 hM') :=
  Polynomial.eval₂RingHom (algebraMap O _) ((xOneGenCoord O hM'4 hM')⁻¹.integralClosureAdjoinGen O)

lemma finite_finiteAlgHomGen : (finiteAlgHomGen O hM'4 hM').Finite := by
  let u := xOneGenCoord O hM'4 hM'
  let A₀ := Algebra.adjoin O {(u : xOneField O M')}
  let e₀ := adjoinCoordGenEquivPoly O hM'4 hM'
  have hfinA₀ : Module.Finite A₀ (finiteChart O u) := finite_xOneGenFiniteChart O hM'4 hM'
  have hcomp : finiteAlgHomGen O hM'4 hM' =
      (algebraMap A₀ (finiteChart O u)).comp e₀.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      dsimp only [finiteAlgHomGen]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
      change algebraMap O (finiteChart O u) r =
        algebraMap A₀ (finiteChart O u) (e₀.symm (algebraMap O (Polynomial O) r))
      rw [AlgEquiv.commutes]
      exact IsScalarTower.algebraMap_apply O A₀ (finiteChart O u) r
    · dsimp only [finiteAlgHomGen]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.comp_apply]
      ext1
      change ((u.integralClosureAdjoinGen O : finiteChart O u) : xOneField O M') =
        ((e₀.symm Polynomial.X : A₀) : xOneField O M')
      rw [Units.coe_integralClosureAdjoinGen]
      have hu_mem : (u : xOneField O M') ∈ A₀ := Algebra.subset_adjoin rfl
      have hX : e₀ ⟨(u : xOneField O M'), hu_mem⟩ = Polynomial.X := by
        change (AlgEquiv.ofInjective (polyToXOneFieldGen O hM'4 hM')
          (polyToXOneFieldGen_injective O hM'4 hM')).symm
          ⟨(u : xOneField O M'), ⟨Polynomial.X, by simp [polyToXOneFieldGen, u]⟩⟩ = Polynomial.X
        have hpt : (⟨(u : xOneField O M'), ⟨Polynomial.X, by simp [polyToXOneFieldGen, u]⟩⟩ :
              (polyToXOneFieldGen O hM'4 hM').range) =
            (AlgEquiv.ofInjective (polyToXOneFieldGen O hM'4 hM')
              (polyToXOneFieldGen_injective O hM'4 hM')) Polynomial.X := by
          ext1
          exact (by simp [polyToXOneFieldGen, u] :
            (u : xOneField O M') = polyToXOneFieldGen O hM'4 hM' Polynomial.X).trans
            (AlgEquiv.ofInjective_apply _ _ _).symm
        rw [hpt, AlgEquiv.symm_apply_apply]
      exact (congrArg Subtype.val (e₀.symm_apply_eq.mpr hX.symm)).symm
  rw [hcomp]
  exact RingHom.Finite.comp (RingHom.finite_algebraMap.mpr hfinA₀)
    (RingHom.Finite.of_surjective _ e₀.symm.surjective)

lemma finite_infinityAlgHomGen : (infinityAlgHomGen O hM'4 hM').Finite := by
  let u := xOneGenCoord O hM'4 hM'
  let Ainf := Algebra.adjoin O {((u⁻¹ : (xOneField O M')ˣ) : xOneField O M')}
  let einf := adjoinCoordInvGenEquivPoly O hM'4 hM'
  have hfinAinf : Module.Finite Ainf (infinityChart O u) := finite_xOneGenInfinityChart O hM'4 hM'
  have hcomp : infinityAlgHomGen O hM'4 hM' =
      (algebraMap Ainf (infinityChart O u)).comp einf.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      dsimp only [infinityAlgHomGen]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
      change algebraMap O (infinityChart O u) r =
        algebraMap Ainf (infinityChart O u) (einf.symm (algebraMap O (Polynomial O) r))
      rw [AlgEquiv.commutes]
      exact IsScalarTower.algebraMap_apply O Ainf (infinityChart O u) r
    · dsimp only [infinityAlgHomGen]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.comp_apply]
      ext1
      change ((u⁻¹.integralClosureAdjoinGen O : infinityChart O u) : xOneField O M') =
        ((einf.symm Polynomial.X : Ainf) : xOneField O M')
      rw [Units.coe_integralClosureAdjoinGen]
      have hu_mem : ((u⁻¹ : (xOneField O M')ˣ) : xOneField O M') ∈ Ainf :=
        Algebra.subset_adjoin rfl
      have hX : einf ⟨((u⁻¹ : (xOneField O M')ˣ) : xOneField O M'), hu_mem⟩ = Polynomial.X := by
        change (AlgEquiv.ofInjective (polyInvToXOneFieldGen O hM'4 hM')
          (polyInvToXOneFieldGen_injective O hM'4 hM')).symm
          ⟨((u⁻¹ : (xOneField O M')ˣ) : xOneField O M'),
            ⟨Polynomial.X, by simp [polyInvToXOneFieldGen, u]⟩⟩ = Polynomial.X
        have hpt : (⟨((u⁻¹ : (xOneField O M')ˣ) : xOneField O M'),
              ⟨Polynomial.X, by simp [polyInvToXOneFieldGen, u]⟩⟩ :
              (polyInvToXOneFieldGen O hM'4 hM').range) =
            (AlgEquiv.ofInjective (polyInvToXOneFieldGen O hM'4 hM')
              (polyInvToXOneFieldGen_injective O hM'4 hM')) Polynomial.X := by
          ext1
          exact (by simp [polyInvToXOneFieldGen, u] :
            ((u⁻¹ : (xOneField O M')ˣ) : xOneField O M') =
              polyInvToXOneFieldGen O hM'4 hM' Polynomial.X).trans
            (AlgEquiv.ofInjective_apply _ _ _).symm
        rw [hpt, AlgEquiv.symm_apply_apply]
      exact (congrArg Subtype.val (einf.symm_apply_eq.mpr hX.symm)).symm
  rw [hcomp]
  exact RingHom.Finite.comp (RingHom.finite_algebraMap.mpr hfinAinf)
    (RingHom.Finite.of_surjective _ einf.symm.surjective)

/-- `[1 : u] : Spec A₀ ⟶ ℙ¹_O`. -/
def finiteProjPtGen :
    Spec (.of (finiteChart O (xOneGenCoord O hM'4 hM'))) ⟶ projectiveLine O :=
  projectiveLine.polynomialPoint O (algebraMap O _) 0
    ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O)

/-- `[u⁻¹ : 1] : Spec A∞ ⟶ ℙ¹_O`. -/
def infinityProjPtGen :
    Spec (.of (infinityChart O (xOneGenCoord O hM'4 hM'))) ⟶ projectiveLine O :=
  projectiveLine.polynomialPoint O (algebraMap O _) 1
    ((xOneGenCoord O hM'4 hM')⁻¹.integralClosureAdjoinGen O)

omit [IsDiscreteValuationRing O] in
lemma xOneGenToProjLine_compat :
    Spec.map (CommRingCat.ofHom (finiteChartRestriction O (xOneGenCoord O hM'4 hM')).toRingHom) ≫
        finiteProjPtGen O hM'4 hM' =
      Spec.map (CommRingCat.ofHom (infinityChartRestriction O (xOneGenCoord O hM'4 hM')).toRingHom) ≫
        infinityProjPtGen O hM'4 hM' := by
  let u := xOneGenCoord O hM'4 hM'
  let uOvl : (overlapChart O u)ˣ :=
    Units.mk (finiteChartRestriction O u (u.integralClosureAdjoinGen O))
      (infinityChartRestriction O u (u⁻¹.integralClosureAdjoinGen O))
      (Subtype.ext (by
        rw [Subalgebra.coe_mul, coe_finiteChartRestriction, coe_infinityChartRestriction,
          Units.coe_integralClosureAdjoinGen, Units.coe_integralClosureAdjoinGen]
        exact u.mul_inv))
      (Subtype.ext (by
        rw [Subalgebra.coe_mul, coe_infinityChartRestriction, coe_finiteChartRestriction,
          Units.coe_integralClosureAdjoinGen, Units.coe_integralClosureAdjoinGen]
        exact u.inv_mul))
  rw [finiteProjPtGen, infinityProjPtGen,
    projectiveLine.SpecMap_polynomialPoint, projectiveLine.SpecMap_polynomialPoint]
  have hf₁ : (finiteChartRestriction O u).toRingHom.comp
      (algebraMap O (finiteChart O u)) = algebraMap O (overlapChart O u) :=
    RingHom.ext fun r ↦ (finiteChartRestriction O u).commutes r
  have hf₂ : (infinityChartRestriction O u).toRingHom.comp
      (algebraMap O (infinityChart O u)) = algebraMap O (overlapChart O u) :=
    RingHom.ext fun r ↦ (infinityChartRestriction O u).commutes r
  rw [hf₁, hf₂]
  exact polynomialPoint_zero_eq_one_inv (algebraMap O (overlapChart O u)) uOvl

/-- Finite `O`-morphism `xOneGen O hM'4 hM' ⟶ ℙ¹_O`. -/
def xOneGenToProjLine : xOneGen O hM'4 hM' ⟶ projectiveLine O :=
  (projectiveLineNormalization.isPushout O (xOneGenCoord O hM'4 hM')).desc
    (finiteProjPtGen O hM'4 hM') (infinityProjPtGen O hM'4 hM') (xOneGenToProjLine_compat O hM'4 hM')

omit [IsDiscreteValuationRing O] in
@[reassoc (attr := simp)]
lemma ιFinite_xOneGenToProjLine :
    ιFinite O (xOneGenCoord O hM'4 hM') ≫ xOneGenToProjLine O hM'4 hM' =
      finiteProjPtGen O hM'4 hM' :=
  (projectiveLineNormalization.isPushout O _).inl_desc _ _ _

omit [IsDiscreteValuationRing O] in
@[reassoc (attr := simp)]
lemma ιInfinity_xOneGenToProjLine :
    ιInfinity O (xOneGenCoord O hM'4 hM') ≫ xOneGenToProjLine O hM'4 hM' =
      infinityProjPtGen O hM'4 hM' :=
  (projectiveLineNormalization.isPushout O _).inr_desc _ _ _

omit [IsDiscreteValuationRing O] in
@[reassoc (attr := simp)]
lemma xOneGenToProjLine_over :
    xOneGenToProjLine O hM'4 hM' ≫ (projectiveLine O ↘ Spec (.of O)) =
      (xOneGen O hM'4 hM' ↘ Spec (.of O)) := by
  refine (projectiveLineNormalization.isPushout O (xOneGenCoord O hM'4 hM')).hom_ext ?_ ?_
  · rw [ιFinite_xOneGenToProjLine_assoc, finiteProjPtGen, projectiveLine.polynomialPoint_over,
      ιFinite_over]
  · rw [ιInfinity_xOneGenToProjLine_assoc, infinityProjPtGen, projectiveLine.polynomialPoint_over,
      ιInfinity_over]

omit [IsDiscreteValuationRing O] in
private lemma preimage_xOneGenToProjLine_zero :
    xOneGenToProjLine O hM'4 hM' ⁻¹ᵁ
        Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
          (projectiveLine.coord O 0) =
      ιFinite O (xOneGenCoord O hM'4 hM') ''ᵁ ⊤ := by
  let u := xOneGenCoord O hM'4 hM'
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O)
  let U₀ := Proj.basicOpen 𝒜 (projectiveLine.coord O 0)
  have hU₀_eq : U₀ = projectiveLine.polynomialChartι O 0 ''ᵁ ⊤ := by
    dsimp only [U₀]; rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
  apply le_antisymm
  · intro x hx
    have hcov : x ∈ Set.range (ιFinite O u) ∪ Set.range (ιInfinity O u) := by
      rw [range_ιFinite_union_range_ιInfinity]; trivial
    rcases hcov with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨y, trivial, rfl⟩
    · have hyU₀ : (infinityProjPtGen O hM'4 hM').base y ∈ U₀ := by
        change (ιInfinity O u ≫ xOneGenToProjLine O hM'4 hM').base y ∈ U₀ at hx
        rwa [ιInfinity_xOneGenToProjLine] at hx
      rw [infinityProjPtGen, projectiveLine.polynomialPoint_def] at hyU₀
      have hy_pre : y ∈ Spec.map (CommRingCat.ofHom (infinityAlgHomGen O hM'4 hM')) ⁻¹ᵁ
          (projectiveLine.polynomialChartι O 1 ⁻¹ᵁ U₀) := hyU₀
      have hrev : (1 : Fin 2).rev = 0 := rfl
      dsimp only [U₀] at hy_pre
      rw [← hrev, projectiveLine.polynomialChartι_preimage_basicOpen_rev O 1,
        SpecMap_preimage_basicOpen] at hy_pre
      have hp : (infinityAlgHomGen O hM'4 hM') Polynomial.X = u⁻¹.integralClosureAdjoinGen O := by
        simp [infinityAlgHomGen, u]
      change y ∈ PrimeSpectrum.basicOpen ((infinityAlgHomGen O hM'4 hM') Polynomial.X) at hy_pre
      rw [hp] at hy_pre
      have hloc := isLocalization_away_infinityChartRestriction O u
      let _ := (infinityChartRestriction O u).toRingHom.toAlgebra
      have hdisj : Disjoint (Submonoid.powers (u⁻¹.integralClosureAdjoinGen O) : Set (infinityChart O u))
          y.asIdeal := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hn
        exact (PrimeSpectrum.mem_basicOpen _ _).mp hy_pre (y.isPrime.mem_of_pow_mem n hn)
      have hy_ran : y ∈ Set.range (Spec.map (CommRingCat.ofHom
          (infinityChartRestriction O u).toRingHom)).base := by
        change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (infinityChart O u) (overlapChart O u)))
        rw [PrimeSpectrum.localization_comap_range (overlapChart O u)
          (Submonoid.powers (u⁻¹.integralClosureAdjoinGen O))]
        exact hdisj
      obtain ⟨z, rfl⟩ := hy_ran
      have hz_eq := congrArg (fun g : Spec (.of (overlapChart O u)) ⟶ xOneGen O hM'4 hM' ↦ g.base z)
        (projectiveLineNormalization.condition O u)
      simp only [Scheme.Hom.comp_apply] at hz_eq
      exact ⟨(Spec.map (CommRingCat.ofHom (finiteChartRestriction O u).toRingHom)).base z,
        trivial, by simpa [u] using hz_eq⟩
  · rintro _ ⟨y, _, rfl⟩
    change (ιFinite O u ≫ xOneGenToProjLine O hM'4 hM').base y ∈ U₀
    rw [ιFinite_xOneGenToProjLine, finiteProjPtGen, projectiveLine.polynomialPoint_def, hU₀_eq]
    exact ⟨(Spec.map (CommRingCat.ofHom (finiteAlgHomGen O hM'4 hM'))).base y, trivial, rfl⟩

omit [IsDiscreteValuationRing O] in
private lemma preimage_xOneGenToProjLine_one :
    xOneGenToProjLine O hM'4 hM' ⁻¹ᵁ
        Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
          (projectiveLine.coord O 1) =
      ιInfinity O (xOneGenCoord O hM'4 hM') ''ᵁ ⊤ := by
  let u := xOneGenCoord O hM'4 hM'
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O)
  let U₁ := Proj.basicOpen 𝒜 (projectiveLine.coord O 1)
  have hU₁_eq : U₁ = projectiveLine.polynomialChartι O 1 ''ᵁ ⊤ := by
    dsimp only [U₁]; rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
  apply le_antisymm
  · intro x hx
    have hcov : x ∈ Set.range (ιFinite O u) ∪ Set.range (ιInfinity O u) := by
      rw [range_ιFinite_union_range_ιInfinity]; trivial
    rcases hcov with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hyU₁ : (finiteProjPtGen O hM'4 hM').base y ∈ U₁ := by
        change (ιFinite O u ≫ xOneGenToProjLine O hM'4 hM').base y ∈ U₁ at hx
        rwa [ιFinite_xOneGenToProjLine] at hx
      rw [finiteProjPtGen, projectiveLine.polynomialPoint_def] at hyU₁
      have hy_pre : y ∈ Spec.map (CommRingCat.ofHom (finiteAlgHomGen O hM'4 hM')) ⁻¹ᵁ
          (projectiveLine.polynomialChartι O 0 ⁻¹ᵁ U₁) := hyU₁
      have hrev : (0 : Fin 2).rev = 1 := rfl
      dsimp only [U₁] at hy_pre
      rw [← hrev, projectiveLine.polynomialChartι_preimage_basicOpen_rev O 0,
        SpecMap_preimage_basicOpen] at hy_pre
      have hp : (finiteAlgHomGen O hM'4 hM') Polynomial.X = u.integralClosureAdjoinGen O := by
        simp [finiteAlgHomGen, u]
      change y ∈ PrimeSpectrum.basicOpen ((finiteAlgHomGen O hM'4 hM') Polynomial.X) at hy_pre
      rw [hp] at hy_pre
      have hloc := isLocalization_away_finiteChartRestriction O u
      let _ := (finiteChartRestriction O u).toRingHom.toAlgebra
      have hdisj : Disjoint (Submonoid.powers (u.integralClosureAdjoinGen O) : Set (finiteChart O u))
          y.asIdeal := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hn
        exact (PrimeSpectrum.mem_basicOpen _ _).mp hy_pre (y.isPrime.mem_of_pow_mem n hn)
      have hy_ran : y ∈ Set.range (Spec.map (CommRingCat.ofHom
          (finiteChartRestriction O u).toRingHom)).base := by
        change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (finiteChart O u) (overlapChart O u)))
        rw [PrimeSpectrum.localization_comap_range (overlapChart O u)
          (Submonoid.powers (u.integralClosureAdjoinGen O))]
        exact hdisj
      obtain ⟨z, rfl⟩ := hy_ran
      have hz_eq := congrArg (fun g : Spec (.of (overlapChart O u)) ⟶ xOneGen O hM'4 hM' ↦ g.base z)
        (projectiveLineNormalization.condition O u)
      simp only [Scheme.Hom.comp_apply] at hz_eq
      exact ⟨(Spec.map (CommRingCat.ofHom (infinityChartRestriction O u).toRingHom)).base z,
        trivial, by simpa [u] using hz_eq.symm⟩
    · exact ⟨y, trivial, rfl⟩
  · rintro _ ⟨y, _, rfl⟩
    change (ιInfinity O u ≫ xOneGenToProjLine O hM'4 hM').base y ∈ U₁
    rw [ιInfinity_xOneGenToProjLine, infinityProjPtGen, projectiveLine.polynomialPoint_def, hU₁_eq]
    exact ⟨(Spec.map (CommRingCat.ofHom (infinityAlgHomGen O hM'4 hM'))).base y, trivial, rfl⟩

omit [IsDiscreteValuationRing O] in
private lemma isFinite_restrict_of_chart_gen {R : Type} [CommRing R]
    (i : Fin 2) (ι : Spec (.of R) ⟶ xOneGen O hM'4 hM') [IsOpenImmersion ι]
    (φ : Polynomial O →+* R) (hfin : φ.Finite)
    (hpre : xOneGenToProjLine O hM'4 hM' ⁻¹ᵁ
        Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
          (projectiveLine.coord O i) = ι ''ᵁ ⊤)
    (hcomp : ι ≫ xOneGenToProjLine O hM'4 hM' =
      Spec.map (CommRingCat.ofHom φ) ≫ projectiveLine.polynomialChartι O i) :
    IsFinite (xOneGenToProjLine O hM'4 hM' ∣_
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
        (projectiveLine.coord O i)) := by
  let f := xOneGenToProjLine O hM'4 hM'
  let U := Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
    (projectiveLine.coord O i)
  let eP : Spec (.of (Polynomial O)) ≅ ↑U :=
    IsOpenImmersion.isoOfRangeEq (projectiveLine.polynomialChartι O i) U.ι (by
      rw [← Scheme.Hom.coe_opensRange, projectiveLine.opensRange_polynomialChartι]
      exact (Scheme.Opens.range_ι U).symm)
  let eX : Spec (.of R) ≅ ↑(f ⁻¹ᵁ U) :=
    IsOpenImmersion.isoOfRangeEq ι (f ⁻¹ᵁ U).ι (by
      simpa using (congrArg SetLike.coe hpre).symm)
  have hfac : f ∣_ U = eX.inv ≫ Spec.map (CommRingCat.ofHom φ) ≫ eP.hom := by
    rw [Iso.eq_inv_comp, ← cancel_mono U.ι]
    rw [Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, hcomp,
      Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
  rw [hfac]
  have : IsFinite (Spec.map (CommRingCat.ofHom φ)) := (IsFinite.SpecMap_iff _).mpr hfin
  exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance
    (MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance)

/-- `xOneGenToProjLine O hM'4 hM'` is finite. -/
theorem isFinite_xOneGenToProjLine : IsFinite (xOneGenToProjLine O hM'4 hM') := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun i : Fin 2 ↦ Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O))
      (projectiveLine.coord O i))
    (projectiveLine.iSup_basicOpen_coord_eq_top O) fun i ↦ ?_
  fin_cases i
  · exact isFinite_restrict_of_chart_gen O hM'4 hM' 0 (ιFinite O _) (finiteAlgHomGen O hM'4 hM')
      (finite_finiteAlgHomGen O hM'4 hM') (preimage_xOneGenToProjLine_zero O hM'4 hM')
      (by rw [ιFinite_xOneGenToProjLine, finiteProjPtGen, projectiveLine.polynomialPoint_def]; rfl)
  · exact isFinite_restrict_of_chart_gen O hM'4 hM' 1 (ιInfinity O _) (infinityAlgHomGen O hM'4 hM')
      (finite_infinityAlgHomGen O hM'4 hM') (preimage_xOneGenToProjLine_one O hM'4 hM')
      (by rw [ιInfinity_xOneGenToProjLine, infinityProjPtGen, projectiveLine.polynomialPoint_def]; rfl)

/-- `xOneGen O hM'4 hM' ⟶ Spec O` is proper. -/
theorem isProper_xOneGen : IsProper (xOneGen O hM'4 hM' ↘ Spec (.of O)) := by
  rw [← xOneGenToProjLine_over O hM'4 hM']
  have _ : IsFinite (xOneGenToProjLine O hM'4 hM') := isFinite_xOneGenToProjLine O hM'4 hM'
  have _ : IsProper (projectiveLine O ↘ Spec (.of O)) := inferInstance
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

omit [IsDiscreteValuationRing O] in
/-- `xOneGen O hM'4 hM' ⟶ Spec O` is dominant. -/
theorem isDominant_xOneGen : IsDominant (xOneGen O hM'4 hM' ↘ Spec (.of O)) := by
  let u := xOneGenCoord O hM'4 hM'
  let f : O →+* finiteChart O u := algebraMap O (finiteChart O u)
  have hinj : Function.Injective f := by
    let e₀ := adjoinCoordGenEquivPoly O hM'4 hM'
    intro r₁ r₂ hr
    have hr' : (algebraMap O (xOneField O M')) r₁ = (algebraMap O (xOneField O M')) r₂ :=
      congrArg Subtype.val hr
    have h1 : (algebraMap O (Algebra.adjoin O {(u : xOneField O M')})) r₁ =
        (algebraMap O (Algebra.adjoin O {(u : xOneField O M')})) r₂ :=
      Subtype.ext hr'
    have h2 := congrArg e₀ h1
    rw [e₀.commutes, e₀.commutes] at h2
    exact Polynomial.C_injective h2
  have hdom_spec : IsDominant (Spec.map (CommRingCat.ofHom f)) := by
    rw [isDominant_iff, DenseRange, dense_iff_inter_open]
    intro U hU ⟨y, hyU⟩
    obtain ⟨_, ⟨x, rfl⟩, hyx, hxU⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := O)).isOpen_iff.mp hU y hyU
    have hx0 : x ≠ 0 := fun hx0 ↦ hyx (by simp [hx0])
    have hbotU : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum O) ∈ U :=
      hxU (by simpa [PrimeSpectrum.mem_basicOpen] using hx0)
    have hbot : (Spec.map (CommRingCat.ofHom f)).base
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (finiteChart O u)) = ⟨⊥, Ideal.isPrime_bot⟩ := by
      apply PrimeSpectrum.ext; ext r
      exact RingHom.mem_ker.trans (hinj.eq_iff' (map_zero _))
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩, hbotU, ⟨⟨⊥, Ideal.isPrime_bot⟩, hbot⟩⟩
  have hcomp : IsDominant (ιFinite O u ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O))) := by
    rw [ιFinite_over]; exact hdom_spec
  exact IsDominant.of_comp (ιFinite O u) _

end MapsGen

end Lib.HilbertModularForms.Geometry.Classical.X1
