module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ComplexMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.DualBasisDet
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.OrbitCompEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.OrbitStdIntegrality
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdTensorHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherUnit
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinor
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Standard-`∞` Theta Open, Hodge Iso, and Voronoi Minor Locus (`StdThetaGeom`)

Sets up on `mkTrueSetup P p 𝔫` for each `c : NarrowClassGroup F`:
1. `stdM P p 𝔫 c`: the refined standard-`∞` `q`-expansion lattice `ref.M_hi`.
2. `stdThetaOpen`, `stdThetaToY`, `stdThetaToTrueAb`, `stdThetaToUnr`, `stdThetaToUab`,
   `stdThetaToGlobAb`, and the Hodge bundle identification `stdHodgeIsoOnTheta`.
3. `stdThetaCtx`, `stdMinorSec` (the Voronoi minor `stdVoronoiMinor U c_q`), `stdMinorNvOpen`,
   `stdMinorNvOpenY`, and `openImmersionTransfer`.
4. Complex-point lift `stdThetaLiftPt`, `landsIn_stdMinorNvOpen_of_ne_zero`, and
   `nonempty_stdMinorNvOpen` / `nonempty_stdMinorNvOpenY`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsLocalRing Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section OpenTransfer

/-- Ring isomorphism `Γ(Y, f ''ᵁ V) ≃+* Γ(X, V)` induced by an open immersion `f : X ⟶ Y`. -/
def openImmersionTransfer {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] (V : X.Opens) :
    Γ(Y, f ''ᵁ V) ≃+* Γ(X, V) :=
  have hpre : f ⁻¹ᵁ (f ''ᵁ V) = V := by
    ext x; constructor
    · rintro ⟨y, hy, hyx⟩; exact (f.isOpenEmbedding.injective hyx) ▸ hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have hle : V ≤ f ⁻¹ᵁ (f ''ᵁ V) := hpre.ge
  haveI : IsIso (f.app (f ''ᵁ V)) :=
    f.isIso_app (f ''ᵁ V) (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
  haveI : IsIso (X.presheaf.map (homOfLE hle).op) := by
    have heq : (homOfLE hle : V ⟶ f ⁻¹ᵁ (f ''ᵁ V)) = eqToHom hpre.symm := Subsingleton.elim _ _
    rw [heq]; infer_instance
  haveI : IsIso (f.appLE (f ''ᵁ V) V hle) := by rw [Scheme.Hom.appLE]; infer_instance
  (asIso (f.appLE (f ''ᵁ V) V hle)).commRingCatIsoToRingEquiv

lemma openImmersionTransfer_apply {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (V : X.Opens) (s : Γ(Y, f ''ᵁ V)) :
    openImmersionTransfer f V s = (f.appLE (f ''ᵁ V) V (fun x hx ↦ ⟨x, hx, rfl⟩)).hom s := rfl

end OpenTransfer

section StdThetaSetup

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Orbit class representative `orbitClass 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) (orbitQOfClass 𝔫 c)`
(equal to `c` via `orbitClass_orbitIdx_orbitQ 𝔫 c`). -/
abbrev stdClass (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) : NarrowClassGroup F :=
  orbitClass 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) (orbitQOfClass 𝔫 c)

/-- Standard-`∞` cusp matrix `g_std = (orbitElem U.G 𝔫 c₀ 1 q_c)⁻¹`. -/
abbrev stdCuspMat (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : GL (Fin 2) F :=
  (orbitElem (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) 1 (orbitQOfClass 𝔫 c))⁻¹

/-- Standard-`∞` refined `q`-expansion lattice `stdM P p 𝔫 c` on `mkTrueSetup P p 𝔫`. -/
abbrev stdM (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  (yOrbUnrChartRefine (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c)).M_hi

/-- Unramified pullback of `trueCoverGluedHodgeSheaf P p 𝔫` to `levelCoverTrueAbelianOpen`. -/
abbrev stdHodgeSheaf (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    InvertibleSheaf (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme :=
  (InvertibleSheaf.pullback
    (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))).obj
    (trueCoverGluedHodgeSheaf P p 𝔫)

/-- Standard-`∞` theta-null nonvanishing open `W_θ` inside `yOrbUnrAbOpen U 𝔫 o`. -/
abbrev stdThetaOpen (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (yOrbUnrAbOpen (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c)).toScheme.Opens :=
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
  let c_q := stdClass 𝔫 c
  yOrbUnrAbToUnramified U 𝔫 o (1, q_c) ⁻¹ᵁ (unramifiedToUab U c_q ⁻¹ᵁ rmThetaOpen (U.G.X c_q) 0)

def stdThetaToY (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (stdThetaOpen P p 𝔫 c).toScheme ⟶ yOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c) :=
  (stdThetaOpen P p 𝔫 c).ι ≫ (yOrbUnrAbOpen (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c)).ι

instance isOpenImmersion_stdThetaToY (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    IsOpenImmersion (stdThetaToY P p 𝔫 c) := by
  dsimp only [stdThetaToY]; infer_instance

def stdThetaToTrueAb (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (stdThetaOpen P p 𝔫 c).toScheme ⟶ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme :=
  (stdThetaOpen P p 𝔫 c).ι ≫
    yOrbUnrAbToTrueAb (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c) (orbitQOfClass 𝔫 c)

def stdThetaToUnr (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (stdThetaOpen P p 𝔫 c).toScheme ⟶ unramifiedCurve (mkTrueSetup P p 𝔫) (stdClass 𝔫 c) :=
  (stdThetaOpen P p 𝔫 c).ι ≫
    yOrbUnrAbToUnramified (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c)

def stdThetaToUab (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (stdThetaOpen P p 𝔫 c).toScheme ⟶ ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).U_ab.toScheme :=
  stdThetaToUnr P p 𝔫 c ≫ unramifiedToUab (mkTrueSetup P p 𝔫) (stdClass 𝔫 c)

def stdThetaToGlobAb (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (stdThetaOpen P p 𝔫 c).toScheme ⟶
      (yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c))).toScheme :=
  (stdThetaOpen P p 𝔫 c).ι ≫ yOrbUnrAbToGlobal (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c)

lemma stdThetaToTrueAb_comp_proj (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
    stdThetaToTrueAb P p 𝔫 c ≫ levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫) =
      stdThetaToGlobAb P p 𝔫 c ≫
        (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q_c⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q_c⟩).ι := by
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (yOrbUnrAbToTrueAb_comp_proj _ _ _ _)).trans (Category.assoc _ _ _).symm)

lemma stdThetaToUab_eq (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
    stdThetaToUab P p 𝔫 c = stdThetaToGlobAb P p 𝔫 c ≫ orbToAbelian U.G 𝔫 o (1, q_c) := by
  dsimp only [stdThetaToUab, stdThetaToUnr, stdThetaToGlobAb]
  rw [Category.assoc, yOrbUnrAbToUnramified_comp_uab, ← Category.assoc]

lemma stdThetaToTrueAb_base (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c
    stdThetaToTrueAb P p 𝔫 c ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
      stdThetaToY P p 𝔫 c ≫ yOrbUnrBase U 𝔫 o := by
  exact (Category.assoc _ _ _).trans
    ((congrArg _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (yOrbUnrAbToTrueAb_comp_ι _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg _ (yTrueUnrι_base _ _ _ _)))))).trans
      (Category.assoc _ _ _).symm)

/-- Hodge line bundle isomorphism on `stdThetaOpen P p 𝔫 c` induced by pulling back
`eω_orb_trueSetup P p 𝔫 c` along `stdThetaToGlobAb`. -/
def stdHodgeIsoOnTheta (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (InvertibleSheaf.pullback (stdThetaToTrueAb P p 𝔫 c)).obj (stdHodgeSheaf P p 𝔫) ≅
      (InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))) :=
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
  let c_q := stdClass 𝔫 c
  let ω_glob := trueCoverGluedHodgeSheaf P p 𝔫
  let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
  let p_ω := stdThetaToTrueAb P p 𝔫 c
  let f_θ := stdThetaToGlobAb P p 𝔫 c
  (InvertibleSheaf.pullbackComp p_ω pOpen).app ω_glob ≪≫
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob)
      (stdThetaToTrueAb_comp_proj P p 𝔫 c)) ≪≫
    (InvertibleSheaf.pullbackComp f_θ
      ((yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q_c⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q_c⟩).ι)).symm.app ω_glob ≪≫
    (InvertibleSheaf.pullback f_θ).mapIso (eω_orb_trueSetup P p 𝔫 c) ≪≫
    (InvertibleSheaf.pullbackComp f_θ (orbToAbelian U.G 𝔫 o (1, q_c))).app
      (rmHodgeLine (U.G.X c_q)) ≪≫
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine (U.G.X c_q)))
      (stdThetaToUab_eq P p 𝔫 c).symm)

def stdThetaCtx (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    RMThetaChartCtx ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) (stdThetaToUab P p 𝔫 c) where
  m₀ := 0
  hι_m₀ := fun x _ ↦ x.2

/-- Pulled-back Voronoi minor section on `stdThetaOpen P p 𝔫 c`. -/
def stdMinorSec (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    Γ(((InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj
      (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))).obj, ⊤) :=
  (stdThetaCtx P p 𝔫 c).globalMinor (stdVoronoiMinor (mkTrueSetup P p 𝔫) (stdClass 𝔫 c))

/-- Nonvanishing open `W_nv ⊆ W_θ` of the Voronoi minor `stdMinorSec`. -/
abbrev stdMinorNvOpen (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : (stdThetaOpen P p 𝔫 c).toScheme.Opens :=
  ((InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj
    (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))).obj.nonvanishingLocus
    (stdMinorSec P p 𝔫 c)

/-- Image open `W_nvY := stdThetaToY ''ᵁ W_nv ⊆ yOrbUnr U 𝔫 o`. -/
abbrev stdMinorNvOpenY (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (yOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c)).Opens :=
  stdThetaToY P p 𝔫 c ''ᵁ stdMinorNvOpen P p 𝔫 c

end StdThetaSetup

section MinorCoords

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Pullback of a weight-`k` section `s` of `stdHodgeSheaf` to `rmHodgeLine^{⊗ k}` on `stdThetaOpen`. -/
def stdPullHodgeSec (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (k : ℕ)
    (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj
      (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))) k).obj, ⊤) :=
  (TauCeti.tensorPowMapIso (stdHodgeIsoOnTheta P p 𝔫 c) k).hom.hom.app ⊤
    ((monoidalTensorPowIso (InvertibleSheaf.pullback (stdThetaToTrueAb P p 𝔫 c))
      (stdHodgeSheaf P p 𝔫) k).hom.hom.app ⊤
      ((stdThetaToTrueAb P p 𝔫 c).pullbackSections (TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj ⊤ s))

/-- Unique function `f_s ∈ Γ(W_θ, W_nv)` with `(stdPullHodgeSec s)|_{W_nv} = f_s • σ|_{W_nv}^{⊗ k}`. -/
def stdMinorCoord (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (k : ℕ)
    (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    Γ((stdThetaOpen P p 𝔫 c).toScheme, stdMinorNvOpen P p 𝔫 c) :=
  let L := (InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj
    (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))
  (exists_smul_sectionTensorPow L (stdMinorSec P p 𝔫 c) le_rfl k
    ((TauCeti.tensorPow L k).obj.presheaf.map
      (homOfLE (le_top : stdMinorNvOpen P p 𝔫 c ≤ ⊤)).op (stdPullHodgeSec P p 𝔫 c k s))).choose

lemma stdMinorCoord_spec (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (k : ℕ)
    (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    let L := (InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj
      (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))
    (TauCeti.tensorPow L k).obj.presheaf.map
        (homOfLE (le_top : stdMinorNvOpen P p 𝔫 c ≤ ⊤)).op (stdPullHodgeSec P p 𝔫 c k s) =
      stdMinorCoord P p 𝔫 c k s •
        sectionTensorPow L k
          (L.obj.presheaf.map (homOfLE (le_top : stdMinorNvOpen P p 𝔫 c ≤ ⊤)).op
            (stdMinorSec P p 𝔫 c)) :=
  (exists_smul_sectionTensorPow _ (stdMinorSec P p 𝔫 c) le_rfl k _).choose_spec

/-- Transfer of `stdMinorCoord` to `stdMinorNvOpenY ⊆ yOrbUnr U 𝔫 o`. -/
def stdMinorCoordY (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (k : ℕ)
    (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    Γ(yOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c), stdMinorNvOpenY P p 𝔫 c) :=
  (openImmersionTransfer (stdThetaToY P p 𝔫 c) (stdMinorNvOpen P p 𝔫 c)).symm
    (stdMinorCoord P p 𝔫 c k s)

lemma stdMinorCoordY_transfer (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (k : ℕ)
    (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    openImmersionTransfer (stdThetaToY P p 𝔫 c) (stdMinorNvOpen P p 𝔫 c)
        (stdMinorCoordY P p 𝔫 c k s) =
      stdMinorCoord P p 𝔫 c k s :=
  (openImmersionTransfer (stdThetaToY P p 𝔫 c) (stdMinorNvOpen P p 𝔫 c)).apply_symm_apply _

lemma stdMinorCoord_add (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (k : ℕ)
    (s₁ s₂ : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    stdMinorCoord P p 𝔫 c k (s₁ + s₂) =
      stdMinorCoord P p 𝔫 c k s₁ + stdMinorCoord P p 𝔫 c k s₂ := by
  let L := (InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj
    (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))
  let W := stdMinorNvOpen P p 𝔫 c
  let σ_W := L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (stdMinorSec P p 𝔫 c)
  have hW_nv : W ≤ L.obj.nonvanishingLocus σ_W := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
  refine smul_sectionTensorPow_injective L σ_W hW_nv k ?_
  rw [← stdMinorCoord_spec P p 𝔫 c k (s₁ + s₂), add_smul,
    ← stdMinorCoord_spec P p 𝔫 c k s₁, ← stdMinorCoord_spec P p 𝔫 c k s₂]
  have hadd : stdPullHodgeSec P p 𝔫 c k (s₁ + s₂) =
      stdPullHodgeSec P p 𝔫 c k s₁ + stdPullHodgeSec P p 𝔫 c k s₂ := by
    dsimp only [stdPullHodgeSec]; rw [map_add]; erw [map_add, map_add]
  rw [hadd, map_add]

lemma stdMinorCoord_smul (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (k : ℕ) (r : (mkTrueSetup P p 𝔫).S.OUnr)
    (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c
    letI : (levelCoverTrueAbelianOpen U 𝔫).toScheme.Over (Spec (.of U.S.OUnr)) :=
      ⟨(levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY'⟩
    letI : Module U.S.OUnr Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule U.S.OUnr _ ⊤
    stdMinorCoord P p 𝔫 c k (r • s) =
      openImmersionTransfer (stdThetaToY P p 𝔫 c) (stdMinorNvOpen P p 𝔫 c)
        (toOpenO (yOrbUnrBase U 𝔫 o) (stdMinorNvOpenY P p 𝔫 c) r) *
      stdMinorCoord P p 𝔫 c k s := by
  intro U o
  let L := (InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj (rmHodgeLine (U.G.X (stdClass 𝔫 c)))
  let W := stdMinorNvOpen P p 𝔫 c
  let W_Y := stdMinorNvOpenY P p 𝔫 c
  let σ_W := L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (stdMinorSec P p 𝔫 c)
  have hW_nv : W ≤ L.obj.nonvanishingLocus σ_W := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
  let p_ω := stdThetaToTrueAb P p 𝔫 c
  let ι_Y := stdThetaToY P p 𝔫 c
  let sU := (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY'
  let r_spec : Γ(Spec (.of U.S.OUnr), ⊤) := (Scheme.ΓSpecIso (.of U.S.OUnr)).inv r
  let r_U : Γ((levelCoverTrueAbelianOpen U 𝔫).toScheme, ⊤) := sU.appTop r_spec
  let r_θ : Γ((stdThetaOpen P p 𝔫 c).toScheme, ⊤) := p_ω.appTop r_U
  have hr_smul : (letI : (levelCoverTrueAbelianOpen U 𝔫).toScheme.Over (Spec (.of U.S.OUnr)) := ⟨sU⟩
      letI : Module U.S.OUnr Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤) :=
        Scheme.Modules.sectionsBaseModule U.S.OUnr _ ⊤
      r • s) = r_U • s := by
    let _ : (levelCoverTrueAbelianOpen U 𝔫).toScheme.Over (Spec (.of U.S.OUnr)) := ⟨sU⟩
    change (((levelCoverTrueAbelianOpen U 𝔫).toScheme.baseRingToStructurePresheaf U.S.OUnr).app
        (op ⊤)).hom r • s = r_U • s
    congr 1
    exact (congrArg (fun φ : CommRingCat.of U.S.OUnr ⟶ _ ↦ φ.hom r)
      (Scheme.baseRingToStructurePresheaf_app_top U.S.OUnr (levelCoverTrueAbelianOpen U 𝔫).toScheme)).trans
      (Scheme.Modules.baseRingToGlobalSections_apply U.S.OUnr (levelCoverTrueAbelianOpen U 𝔫).toScheme r)
  have hr_eq : (stdThetaOpen P p 𝔫 c).toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op r_θ =
      openImmersionTransfer ι_Y W (toOpenO (yOrbUnrBase U 𝔫 o) W_Y r) := by
    have h1 : r_θ = (p_ω ≫ sU).appTop r_spec :=
      (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop p_ω sU) r_spec).symm
    have h2 : (p_ω ≫ sU).appTop r_spec = (ι_Y ≫ yOrbUnrBase U 𝔫 o).appTop r_spec :=
      congrArg (fun f : _ ⟶ Spec (.of U.S.OUnr) ↦ f.appTop r_spec) (stdThetaToTrueAb_base P p 𝔫 c)
    rw [h1, h2, openImmersionTransfer_apply]
    change (stdThetaOpen P p 𝔫 c).toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
        ((ι_Y ≫ yOrbUnrBase U 𝔫 o).appTop r_spec) =
      (ι_Y.appLE W_Y W (fun x hx ↦ ⟨x, hx, rfl⟩))
        ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE (le_top : W_Y ≤ ⊤)).op
          ((yOrbUnrBase U 𝔫 o).appTop r_spec))
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    have hle_eq : (yOrbUnr U 𝔫 o).presheaf.map (homOfLE (le_top : W_Y ≤ ⊤)).op ≫
          ι_Y.appLE W_Y W (fun x hx ↦ ⟨x, hx, rfl⟩) =
        ι_Y.appTop ≫ (stdThetaOpen P p 𝔫 c).toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op :=
      (Scheme.Hom.map_appLE ι_Y (U := W_Y) (V := W) (fun x hx ↦ ⟨x, hx, rfl⟩)
        (homOfLE (le_top : W_Y ≤ ⊤)).op).trans
        ((Scheme.Hom.appLE_map ι_Y (U := ⊤) (V := ⊤) ι_Y.preimage_top.ge
          (homOfLE (le_top : W ≤ ⊤)).op).symm.trans
          (congrArg (· ≫ _) (Scheme.Hom.appLE_eq_app ι_Y)))
    exact (ConcreteCategory.congr_hom hle_eq ((yOrbUnrBase U 𝔫 o).appTop r_spec)).symm
  refine smul_sectionTensorPow_injective L σ_W hW_nv k ?_
  rw [← stdMinorCoord_spec P p 𝔫 c k _, mul_smul, ← stdMinorCoord_spec P p 𝔫 c k s]
  have hpull : stdPullHodgeSec P p 𝔫 c k (r_U • s) = r_θ • stdPullHodgeSec P p 𝔫 c k s := by
    dsimp only [stdPullHodgeSec]
    rw [(p_ω.pullbackSections (TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj ⊤).map_smulₛₗ r_U s]
    erw [(monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) (stdHodgeSheaf P p 𝔫) k).hom.hom.app_smul,
      (TauCeti.tensorPowMapIso (stdHodgeIsoOnTheta P p 𝔫 c) k).hom.hom.app_smul]
    rfl
  exact (congrArg ((TauCeti.tensorPow L k).obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)
    ((congrArg (stdPullHodgeSec P p 𝔫 c k) hr_smul).trans hpull)).trans
    ((Scheme.Modules.map_smul (TauCeti.tensorPow L k).obj (homOfLE (le_top : W ≤ ⊤)) r_θ _).trans
      (congrArg (· • _) hr_eq))

end MinorCoords

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
