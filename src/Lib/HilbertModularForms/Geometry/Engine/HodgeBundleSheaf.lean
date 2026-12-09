module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import Lib.HilbertModularForms.Geometry.Engine.ProjSectionGlue
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Hodge Determinant Line Bundle `ω_A = e^* (⋀^g Ω¹_{A/R})` and Arbitrary Base Change

Constructs the Hodge determinant invertible sheaf `hodgeLine R A g : InvertibleSheaf (Spec R)`
for an abelian scheme `A → Spec R` of relative dimension `g` (using TauCeti's
`FixedRank.relativeDifferentials`, `FiniteLocallyFreeSheaf.determinant`, and `InvertibleSheaf.pullback`),
proves compatibility with arbitrary (possibly non-flat!) base change `R → S`, and constructs
weight-`k` Hodge powers `hodgeLinePow` with bilinear section multiplication.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

/-- Top exterior power `⋀^g Ω¹_{A/R}` of the relative differentials of an abelian scheme `A → Spec R`
of relative dimension `g`. -/
def abelianTopDiff (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : InvertibleSheaf A.toScheme :=
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  (FiniteLocallyFreeSheaf.determinant A.toScheme g).obj
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R A.toScheme g)

/-- The Hodge determinant line bundle `ω_A = e^* (⋀^g Ω¹_{A/R})` on `Spec R` pulled back along the
zero section `e = A.zeroSection`. Commutes with arbitrary (non-flat) base change. -/
def hodgeLine (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : InvertibleSheaf (Spec (.of R)) :=
  (InvertibleSheaf.pullback A.zeroSection).obj (abelianTopDiff R A g)

/-- Parallel weight-`k` Hodge line bundle `ω_A^{⊗k}` on `Spec R`. -/
abbrev hodgeLinePow (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g k : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : InvertibleSheaf (Spec (.of R)) :=
  TauCeti.tensorPow (hodgeLine R A g) k

theorem abelianTopDiff_baseChange_iso {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    haveI : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom f))
    Nonempty (((InvertibleSheaf.pullback (pullback.fst A.toOver.hom f)).obj
        (abelianTopDiff R A g)).obj ≅
      (abelianTopDiff S (A.baseChange f) g).obj) := by
  intro f
  have : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom f))
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let : (Limits.pullback A.toOver.hom f).Over (Spec (.of S)) := ⟨pullback.snd A.toOver.hom f⟩
  let : (A.baseChange f).toScheme.Over (Spec (.of S)) := ⟨(A.baseChange f).toOver.hom⟩
  have : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have : SmoothOfRelativeDimension g ((A.baseChange f).toScheme ↘ Spec (.of S)) :=
    ‹SmoothOfRelativeDimension g (A.baseChange f).toOver.hom›
  have H : IsPullback (pullback.fst A.toOver.hom f)
      ((Limits.pullback A.toOver.hom f) ↘ Spec (.of S)) (A.toScheme ↘ Spec (.of R)) f :=
    IsPullback.of_hasPullback A.toOver.hom f
  let e1 := (FiniteLocallyFreeSheaf.pullbackDeterminantIso (pullback.fst A.toOver.hom f) g).app
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R A.toScheme g)
  let e2 : (FiniteLocallyFreeSheaf.FixedRank.pullback (pullback.fst A.toOver.hom f)).obj
        (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R A.toScheme g) ≅
      FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials S (A.baseChange f).toScheme g :=
    ObjectProperty.isoMk _ (ObjectProperty.isoMk _
      (eqToIso (by simp) ≪≫
        relativeDifferentialsBaseChangeIso H ≪≫
        eqToIso (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj
          S (A.baseChange f).toScheme g).symm))
  let e3 := (FiniteLocallyFreeSheaf.determinant (A.baseChange f).toScheme g).mapIso e2
  exact ⟨(SheafOfModules.isInvertible _).ι.mapIso (e1 ≪≫ e3)⟩

theorem hodgeLine_baseChange_iso {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    haveI : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom f))
    Nonempty (((InvertibleSheaf.pullback f).obj (hodgeLine R A g)).obj ≅
      (hodgeLine S (A.baseChange f) g).obj) := by
  intro f
  have : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom f))
  obtain ⟨eTop⟩ := abelianTopDiff_baseChange_iso (S := S) A g
  let eTop' : (InvertibleSheaf.pullback (pullback.fst A.toOver.hom f)).obj (abelianTopDiff R A g) ≅
      abelianTopDiff S (A.baseChange f) g :=
    ObjectProperty.isoMk _ eTop
  have hw : (A.baseChange f).zeroSection ≫ pullback.fst A.toOver.hom f = f ≫ A.zeroSection := by
    rw [A.zeroSection_baseChange f]
    exact pullback.lift_fst _ _ _
  have eComp1 := (InvertibleSheaf.pullbackComp f A.zeroSection).app (abelianTopDiff R A g)
  have eCongr : (InvertibleSheaf.pullback (f ≫ A.zeroSection)).obj (abelianTopDiff R A g) ≅
      (InvertibleSheaf.pullback ((A.baseChange f).zeroSection ≫ pullback.fst A.toOver.hom f)).obj
        (abelianTopDiff R A g) :=
    eqToIso (by rw [hw])
  have eComp2 := ((InvertibleSheaf.pullbackComp (A.baseChange f).zeroSection
    (pullback.fst A.toOver.hom f)).app (abelianTopDiff R A g)).symm
  have ePull := (InvertibleSheaf.pullback (A.baseChange f).zeroSection).mapIso eTop'
  exact ⟨(SheafOfModules.isInvertible _).ι.mapIso (eComp1 ≪≫ eCongr ≪≫ eComp2 ≪≫ ePull)⟩

theorem hodgeLinePow_baseChange_iso {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (A : AbelianScheme (Spec (.of R))) (g k : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    haveI : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom f))
    Nonempty (((InvertibleSheaf.pullback f).obj (hodgeLinePow R A g k)).obj ≅
      (hodgeLinePow S (A.baseChange f) g k).obj) := by
  intro f
  obtain ⟨e1⟩ := InvertibleSheaf.nonempty_pullback_tensorPow_iso f (hodgeLine R A g) k
  obtain ⟨e2⟩ := InvertibleSheaf.nonempty_tensorPow_obj_iso
    (hodgeLine_baseChange_iso (S := S) A g) k
  exact ⟨e1 ≪≫ e2⟩

theorem hodgeLinePow_add_iso (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (g k₁ k₂ : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    Nonempty ((hodgeLinePow R A g (k₁ + k₂)).obj ≅
      (hodgeLinePow R A g k₁).obj ⊗ (hodgeLinePow R A g k₂).obj) := by
  obtain ⟨e1⟩ := InvertibleSheaf.nonempty_tensorPow_add_iso (hodgeLine R A g) k₁ k₂
  exact ⟨e1 ≪≫ InvertibleSheaf.tensorProductObjIso _ _⟩

theorem hodgeLinePow_period_iso (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (g m q : ℕ) (r : Fin m) [SmoothOfRelativeDimension g A.toOver.hom] :
    Nonempty ((hodgeLinePow R A g (m * q + r.1)).obj ≅
      (TauCeti.tensorPow (hodgeLinePow R A g m) q).obj ⊗ (hodgeLinePow R A g r.1).obj) :=
  nonempty_tensorPow_period_iso (hodgeLine R A g) m q r

theorem isQuasicoherent_and_isFiniteType_hodgeLinePow (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (g k : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    (hodgeLinePow R A g k).obj.IsQuasicoherent ∧ (hodgeLinePow R A g k).obj.IsFiniteType :=
  ⟨inferInstance, inferInstance⟩

end Lib.HilbertModularForms.Geometry.Engine
