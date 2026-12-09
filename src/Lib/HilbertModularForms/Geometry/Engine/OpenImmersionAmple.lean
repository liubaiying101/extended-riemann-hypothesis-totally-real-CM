module

public import Lib.General.Geometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Open-Immersion Pullback of Ampleness and `ProjSpace` Ampleness

Proves Stacks Tag 01PR for open immersions (`isAmple_pullback_of_isOpenImmersion`) via TauCeti's
`TwistedSections.exists_map_eq_tmulRight_tensorPowSection`, compactness and ampleness of `𝒪(1)` on
`New.ProjSpace T` for finite `T`, and affineness of `prod.fst : ProjSpace T ⨯ Spec O ⟶ ProjSpace T`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open New New.ProjSpace TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `𝒪(1)` on `New.ProjSpace T` as an `InvertibleSheaf`. -/
def projSpaceTwistingSheafOne (T : Type) : InvertibleSheaf (ProjSpace T) :=
  ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) 1,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun i : T ↦ MvPolynomial.X i)
      (fun i ↦ ProjSpace.X_mem_homogeneousSubmodule i)
      (ProjSpace.hyperplaneBundle T).cover 1⟩

/-- Pullback of an ample line-bundle class along a quasi-compact open immersion is ample
(Stacks Tag 01PR). -/
theorem isAmple_pullback_of_isOpenImmersion {U X : Scheme.{0}} (j : U ⟶ X)
    [IsOpenImmersion j] [CompactSpace U] {a : LineBundleClass X} (ha : a.IsAmple) :
    (LineBundleClass.pullback j a).IsAmple := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨m, hm, L, hL, s, hjxs, hVs⟩ := ha.exists_isAffineOpen_nonvanishingLocus (j x)
  obtain ⟨f, hf_le, hjxf⟩ := hVs.exists_basicOpen_le (V := j.opensRange) ⟨j x, x, rfl⟩ hjxs
  have : CompactSpace X := ha.compactSpace
  have : QuasiSeparatedSpace X := ha.quasiSeparatedSpace
  have hunit : (𝟙_ X.Modules).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isInvertible
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Scheme.Modules.eventually_exists_map_eq_tmulRight_tensorPowSection (𝟙_ X.Modules)
      (U := ⊤) (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) s
      (show Γ(𝟙_ X.Modules, L.obj.nonvanishingLocus s) from f))
  let n : ℕ := max N 1
  have hn : 0 < n := by omega
  obtain ⟨t', ht'⟩ := hN n (le_max_left N 1)
  let eN : 𝟙_ X.Modules ⊗ TauCeti.tensorPow L.obj n ≅ (TauCeti.tensorPow L n).obj :=
    λ_ (TauCeti.tensorPow L.obj n) ≪≫ eqToIso (InvertibleSheaf.tensorPow_obj L n).symm
  let t'' : Γ((TauCeti.tensorPow L n).obj, ⊤) := eN.hom.app ⊤ t'
  let M : InvertibleSheaf X := L ⊗ TauCeti.tensorPow L n
  let u : Γ(M.obj, ⊤) := Scheme.Modules.tmulRight L.obj t'' s
  have hu : M.obj.nonvanishingLocus u = X.basicOpen f := by
    have hunit_f : (𝟙_ X.Modules).nonvanishingLocus
        (show Γ(𝟙_ X.Modules, L.obj.nonvanishingLocus s) from f) = X.basicOpen f :=
      Scheme.Modules.nonvanishingLocus_unit f
    have hres : (𝟙_ X.Modules ⊗ TauCeti.tensorPow L.obj n).nonvanishingLocus
        ((𝟙_ X.Modules ⊗ TauCeti.tensorPow L.obj n).presheaf.map
          (homOfLE (L.obj.nonvanishingLocus_le s)).op t') = X.basicOpen f := by
      rw [ht', Scheme.Modules.nonvanishingLocus_tmulRight,
        Scheme.Modules.nonvanishingLocus_tensorPowSection _ hn,
        Scheme.Modules.nonvanishingLocus_map (M := L.obj), hunit_f,
        inf_idem, inf_eq_left.mpr (X.basicOpen_le f)]
    change (L.obj ⊗ (TauCeti.tensorPow L n).obj).nonvanishingLocus
      (Scheme.Modules.tmulRight L.obj t'' s) = X.basicOpen f
    rw [Scheme.Modules.nonvanishingLocus_tmulRight,
      Scheme.Modules.nonvanishingLocus_hom_app eN t', ← hres,
      Scheme.Modules.nonvanishingLocus_map (M := 𝟙_ X.Modules ⊗ TauCeti.tensorPow L.obj n)]
  have hM : LineBundleClass.mk M = a ^ (m * (n + 1)) := by
    rw [LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorPow, hL, ← pow_succ', ← pow_mul]
  let u' : Γ(((InvertibleSheaf.pullback j).obj M).obj, ⊤) := j.pullbackSections M.obj ⊤ u
  have hu' : ((InvertibleSheaf.pullback j).obj M).obj.nonvanishingLocus u' =
      j ⁻¹ᵁ M.obj.nonvanishingLocus u :=
    j.nonvanishingLocus_pullbackSections u
  refine ⟨m * (n + 1), Nat.mul_pos hm (Nat.succ_pos n), (InvertibleSheaf.pullback j).obj M, ?_,
    u', hu' ▸ hu ▸ hjxf, ?_⟩
  · rw [← LineBundleClass.pullback_mk, hM, LineBundleClass.pullback_pow]
  · rw [hu', hu]
    exact (hVs.basicOpen f).preimage_of_isOpenImmersion j hf_le

/-- `New.ProjSpace T` is quasi-compact whenever `T` is finite. -/
theorem compactSpace_projSpace (T : Type) [Finite T] : CompactSpace (ProjSpace T) := by
  have := ProjSpace.isProper_specZIsTerminal_from (κ := T)
  exact QuasiCompact.compactSpace_of_compactSpace (specZIsTerminal.from (ProjSpace T))

/-- `𝒪(1)` on `New.ProjSpace T` is ample whenever `T` is finite. -/
theorem isAmple_projSpaceTwistingSheafOne (T : Type) [Finite T] :
    (LineBundleClass.mk (projSpaceTwistingSheafOne T)).IsAmple := by
  have : CompactSpace (ProjSpace T) := compactSpace_projSpace T
  exact Proj.isAmple_twistingSheaf (fun i : T ↦ MvPolynomial.X i)
    (fun i ↦ ProjSpace.X_mem_homogeneousSubmodule i) (ProjSpace.hyperplaneBundle T).cover
    Nat.one_pos

/-- The first projection `ProjSpace T ⨯ Spec O ⟶ ProjSpace T` is an affine morphism. -/
theorem isAffineHom_projSpace_fst (T O : Type) [CommRing O] :
    IsAffineHom (prod.fst : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ ProjSpace T) := by
  have hpb : IsPullback (prod.fst : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ ProjSpace T)
      (prod.snd : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O))
      (specZIsTerminal.from (ProjSpace T))
      (specZIsTerminal.from (Spec (CommRingCat.of O))) :=
    IsPullback.of_is_product' (prodIsProd (ProjSpace T) (Spec (CommRingCat.of O))) specZIsTerminal
  have : IsAffine (Spec (CommRingCat.of ℤ)) := inferInstance
  have : IsAffineHom (specZIsTerminal.from (Spec (CommRingCat.of O))) :=
    isAffineHom_of_isAffine _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip inferInstance

end Lib.HilbertModularForms.Geometry.Engine
