module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChangeDef
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChangeSquare
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertConstantDim
import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFinite
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Grauert Bijectivity for Čech Pullback Base Change

Proves `cechPullbackBaseChange_bijective`: for an abelian scheme `A → Spec R` over a reduced
Noetherian ring `R` and any degree `n` with constant fiber cohomology dimension
`dim_{κ(p)} H^n(A_p, 𝒪) = r`, the canonical Čech pullback base-change map
`cechPullbackBaseChange R R' g H n : R' ⊗[R] H^n(A, 𝒪) →ₗ[R'] H^n(Y, 𝒪)` is bijective for
every `R`-algebra `R'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **Grauert bijectivity for Čech base change:** for an abelian scheme `A → Spec R` over a
reduced Noetherian ring `R`, if `dim_{κ(p)} H^n(A_p, 𝒪) = r` is constant over all `p ∈ Spec R`,
then for EVERY `R`-algebra `R'` and base change `Y = A ×_R R'`, the canonical Čech pullback map
`cechPullbackBaseChange R R' g H n : R' ⊗[R] H^n(A, 𝒪) →ₗ[R'] H^n(Y, 𝒪)` is bijective. -/
theorem cechPullbackBaseChange_bijective (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    [IsNoetherianRing R] [IsReduced R]
    (A : AbelianScheme (Spec (.of R))) {Y : Scheme.{0}} [Y.Over (Spec (.of R'))]
    [CompactSpace Y] [IsSeparated (Y ↘ Spec (.of R'))]
    (g : Y ⟶ A.toScheme)
    (H : IsPullback g (Y ↘ Spec (.of R')) A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (n r : ℕ)
    (hfib : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      ∀ p : PrimeSpectrum R,
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
              (SheafOfModules.unit A.toScheme.ringCatSheaf)) n) = r) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    haveI : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
    haveI : IsSeparated (A.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated A.toOver.hom)
    Function.Bijective (cechPullbackBaseChange R R' g H n) := by
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : IsSeparated (A.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated A.toOver.hom)
  have : IsProper (A.toScheme ↘ Spec (.of R)) := A.isProper
  let MX : A.toScheme.Modules := SheafOfModules.unit A.toScheme.ringCatSheaf
  let T : FiniteLocallyFreeSheaf A.toScheme :=
    (InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj (InvertibleSheaf.trivial A.toScheme)
  let eTM : T.obj ≅ MX :=
    eqToIso (InvertibleSheaf.trivial_obj A.toScheme) ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit A.toScheme.ringCatSheaf
  have : MX.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf A.toScheme
  have hflat : ∀ x : A.toScheme, Module.Flat R (MX.presheaf.stalk x) :=
    abelian_finiteLocallyFree_flat_stalk A
      ⟨MX, (Scheme.Modules.isFiniteLocallyFree A.toScheme).prop_of_iso eTM T.property⟩
  let U := canonCover A.toScheme
  let hU := canonCover_affine R A.toScheme
  let hUcov := canonCover_iSup A.toScheme
  let : LinearOrder (canonCoverIdx A.toScheme) :=
    LinearOrder.lift' _ (Finite.equivFin (canonCoverIdx A.toScheme)).injective
  have : A.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  have hfin : ∀ q : ℕ, Module.Finite R (Cohomology MX q) := fun q ↦ by
    have : T.obj.IsQuasicoherent :=
      ((FiniteLocallyFreeSheaf.toQuasicoherent A.toScheme).obj T).property
    have : T.obj.IsFinitePresentation := T.property.2
    have : T.obj.IsFiniteType := inferInstance
    have : Module.Finite R (Cohomology T.obj q) := finite_cohomology_of_isProper R T.obj q
    exact Module.Finite.equiv (cohomologyBaseLinearEquivOfIso R eTM q)
  obtain ⟨P, ψ, -, -, hP, hψ₀, hψ, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback U MX hU hUcov hflat hfin
  have : Module.Finite R (P.X n) := (hP n).1
  have : Module.Finite R (P.X (n + 1)) := (hP (n + 1)).1
  have : Module.Projective R (P.X (n + 1)) := (hP (n + 1)).2
  have hlc : IsLocallyConstant fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars.{0, 0, 0}
        (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex _).obj P).homology (n : ℤ)) := by
    have heq : (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
        ((((ModuleCat.extendScalars.{0, 0, 0}
          (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex _).obj P).homology (n : ℤ))) =
        fun _ ↦ r := by
      ext p
      obtain ⟨e⟩ := hPY p.asIdeal.ResidueField (Limits.pullback (A.toScheme ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) _
        (IsPullback.of_hasPullback _ _) n
      exact e.finrank_eq.trans (hfib p)
    rw [heq]; exact IsLocallyConstant.const r
  have hP_bij : Function.Bijective (complexHomologyBaseChange R' P (n : ℤ)) :=
    bijective_complexHomologyBaseChange_of_isLocallyConstant R' P
      (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n) hlc
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R R')
  let K := orderedCechComplex R U MX
  let O := (strictMonoCechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj MX)
  let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj MX)
  have hψ_R' : QuasiIso ((F.mapHomologicalComplex _).map ψ) := hψ R' (algebraMap R R')
  have hK_bij : Function.Bijective (complexHomologyBaseChange R' K (n : ℤ)) := by
    have hnat := complexHomologyBaseChange_naturality R' ψ (n : ℤ)
    have hL : Function.Bijective
        ((HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ) (n : ℤ)).hom.comp
          (complexHomologyBaseChange R' P (n : ℤ))) :=
      (asIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ)
        (n : ℤ))).toLinearEquiv.bijective.comp hP_bij
    rw [hnat] at hL
    have hR : Function.Bijective ((HomologicalComplex.homologyMap ψ (n : ℤ)).hom.baseChange R') :=
      ((asIso (HomologicalComplex.homologyMap ψ (n : ℤ))).toLinearEquiv.baseChange R R' _ _).bijective
    exact (Function.Bijective.of_comp_iff (complexHomologyBaseChange R' K (n : ℤ)) hR).mp hL
  have hO_bij : Function.Bijective (complexHomologyBaseChange R' O n) := by
    have hext := complexHomologyBaseChange_extend R' O ComplexShape.embeddingUpNat
      (ComplexShape.embeddingUpNat_f n)
    have h1 : Function.Bijective
        ((HomologicalComplex.homologyMap
            (HomologicalComplex.mapExtendIso F O ComplexShape.embeddingUpNat).hom (n : ℤ) ≫
          (((F.mapHomologicalComplex _).obj O).extendHomologyIso ComplexShape.embeddingUpNat
            (ComplexShape.embeddingUpNat_f n)).hom).hom.comp (complexHomologyBaseChange R' K (n : ℤ))) :=
      ((HomologicalComplex.homologyMapIso
          (HomologicalComplex.mapExtendIso F O ComplexShape.embeddingUpNat) (n : ℤ) ≪≫
        ((F.mapHomologicalComplex _).obj O).extendHomologyIso ComplexShape.embeddingUpNat
          (ComplexShape.embeddingUpNat_f n)).toLinearEquiv).bijective.comp hK_bij
    rw [hext] at h1
    have h2 : Function.Bijective ((O.extendHomologyIso ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f n)).hom.hom.baseChange R') :=
      ((O.extendHomologyIso ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f n)).toLinearEquiv.baseChange R R' _ _).bijective
    exact (Function.Bijective.of_comp_iff (complexHomologyBaseChange R' O n) h2).mp h1
  have hC_bij : Function.Bijective (complexHomologyBaseChange R' C n) := by
    let τ := (toStrictMonoCechComplex U).app ((sectionsBasePresheafFunctor R).obj MX)
    have hnat := complexHomologyBaseChange_naturality R' τ n
    have hiso1 : IsIso (HomologicalComplex.homologyMap τ n) := by
      dsimp only [τ]
      rw [← strictMonoCechComplexHomotopyEquiv_hom]
      exact ((strictMonoCechComplexHomotopyEquiv U _).toHomologyIso n).isIso_hom
    have hiso2 : IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map τ) n) := by
      dsimp only [τ]
      rw [← strictMonoCechComplexHomotopyEquiv_hom]
      exact ((F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U _)).toHomologyIso n).isIso_hom
    have hR : Function.Bijective ((complexHomologyBaseChange R' O n).comp
        ((HomologicalComplex.homologyMap τ n).hom.baseChange R')) :=
      hO_bij.comp (((asIso (HomologicalComplex.homologyMap τ n)).toLinearEquiv).baseChange R R' _ _).bijective
    rw [← hnat] at hR
    exact ((asIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map τ) n)).toLinearEquiv.bijective.of_comp_iff'
      (complexHomologyBaseChange R' C n)).mp hR
  have hsq := cechPullbackBaseChange_eq_complexHomologyBaseChange R R' g H n
  have hAff : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  let eX := exposedHomologyCechLinearEquiv (S := R) U hU hUcov MX n
  let eBC := cechComplexBaseChangeIso (R := R) (R' := R') H U MX hU ≪≫
    (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).mapIso
      ((sectionsBasePresheafFunctor R').mapIso (Scheme.Modules.pullbackObjUnitIso g))
  let eY := (HomologicalComplex.homologyMapIso eBC n).toLinearEquiv ≪≫ₗ
    exposedHomologyCechLinearEquiv (S := R') (fun i ↦ g ⁻¹ᵁ U i)
      (g.isAffineOpen_finset_inf_preimage hU)
      (by rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top])
      (SheafOfModules.unit Y.ringCatSheaf) n
  let : Module R (Cohomology MX n) := cohomologyBaseModule R A.toScheme MX n
  let : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
    cohomologyBaseModule R' Y _ n
  have hR : Function.Bijective (eY.toLinearMap.comp (complexHomologyBaseChange R' C n)) :=
    eY.bijective.comp hC_bij
  rw [← hsq] at hR
  exact (Function.Bijective.of_comp_iff (cechPullbackBaseChange R R' g H n)
    (eX.baseChange R R' _ _).bijective).mp hR

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
