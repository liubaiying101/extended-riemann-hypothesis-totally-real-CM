module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FlatBaseChangeRPrime
public import Lib.HilbertModularForms.Silliman.DegreeOne.ConstTermBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.LevelChoice
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurve
public import Lib.HilbertModularForms.Silliman.DegreeOne.ProjSpaceEmbedding
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Geometric Base Change `Y' := Y_mid ×_{Spec R_loc} Spec R'` (`g = 1`)

For `R' := ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R`:
1. Named `Algebra` instance `rLocAlgExt B R : Algebra B.RLoc R'` via `B.rLocToO'` (no `letI` in types),
   with flatness `moduleFlat_rLoc_extRing`.
2. Base-changed curve `Y' B hmN R`, projection `p_O`, structure map `s'`, `Over` / `IsProper` /
   `IsAffineHom` instances, ring map `eR' : R' →+* Γ(Y', ⊤)`, and ample bundle `ℒ'`.
3. Opaque (`Classical.choose`) projective closed immersion `j'` and isomorphism
   `hℒ' : Nonempty ((tensorPow ℒ' d').obj ≅ pullback j' (Proj.twistingSheaf _ 1))` ready for
   `odd_weight_coverage_of_restriction_twist`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section BaseChangeRing

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- Canonical ring homomorphism `B.RLoc →+* ConstTerm.extRing (UnramifiedPadicExt.ofCyclotomic E) R`
factoring through `B.rLocToO' : B.RLoc →+* E.O'`. -/
def rLocToExtRing (B : RLocCyclotomicBridge p hm hcop E) (R : Type) [CommRing R]
    [Algebra ℤ_[p] R] :
    B.RLoc →+* ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R :=
  (@algebraMap E.O' (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) _ _
    (ConstTerm.instAlgebra_O'_extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)).comp
    B.rLocToO'

/-- Named `B.RLoc`-algebra instance on `ConstTerm.extRing (UnramifiedPadicExt.ofCyclotomic E) R`
(no `letI` in downstream signatures). -/
@[instance_reducible]
def rLocAlgExt (B : RLocCyclotomicBridge p hm hcop E) (R : Type) [CommRing R]
    [Algebra ℤ_[p] R] :
    Algebra B.RLoc (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
  (rLocToExtRing B R).toAlgebra

theorem rLocAlgExt_algebraMap (B : RLocCyclotomicBridge p hm hcop E) (R : Type) [CommRing R]
    [Algebra ℤ_[p] R] :
    @algebraMap B.RLoc (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) _ _
      (rLocAlgExt B R) = rLocToExtRing B R :=
  rfl

/-- `ConstTerm.extRing (UnramifiedPadicExt.ofCyclotomic E) R` is flat over `B.RLoc` via `rLocAlgExt`. -/
theorem moduleFlat_rLoc_extRing (B : RLocCyclotomicBridge p hm hcop E) (R : Type) [CommRing R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] :
    @Module.Flat B.RLoc (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) _ _
      (rLocAlgExt B R).toModule := by
  let E₀ := ConstTerm.UnramifiedPadicExt.ofCyclotomic E
  let _ : Algebra B.RLoc E₀.O' := B.rLocToO'.toAlgebra
  let _ : Algebra E₀.O' (ConstTerm.extRing E₀ R) := ConstTerm.instAlgebra_O'_extRing E₀ R
  let _ : Algebra B.RLoc (ConstTerm.extRing E₀ R) := rLocAlgExt B R
  have _ : IsScalarTower B.RLoc E₀.O' (ConstTerm.extRing E₀ R) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : Module.Flat B.RLoc E₀.O' := B.moduleFlat_O'
  have _ : Module.Free E₀.O' (ConstTerm.extRing E₀ R) := ConstTerm.instModuleFree_O'_extRing E₀ R
  exact Module.Flat.trans B.RLoc E₀.O' (ConstTerm.extRing E₀ R)

end BaseChangeRing

section BaseChangeGeometry

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- Base-changed modular curve `Y' := Y_mid ×_{Spec R_loc} Spec R'`. -/
def Y' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] : Scheme.{0} :=
  pullback (yMid B hmN ↘ Spec (.of B.RLoc)) (Spec.map (CommRingCat.ofHom (rLocToExtRing B R)))

/-- Base-change projection `p_O : Y' ⟶ yMid B hmN`. -/
def p_O (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] : Y' B hmN R ⟶ yMid B hmN :=
  pullback.fst (yMid B hmN ↘ Spec (.of B.RLoc)) (Spec.map (CommRingCat.ofHom (rLocToExtRing B R)))

/-- Structure morphism `s' : Y' ⟶ Spec R'`. -/
def s' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    Y' B hmN R ⟶
      Spec (.of (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)) :=
  pullback.snd (yMid B hmN ↘ Spec (.of B.RLoc)) (Spec.map (CommRingCat.ofHom (rLocToExtRing B R)))

instance instOverY' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    (Y' B hmN R).Over
      (Spec (.of (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R))) where
  hom := s' B hmN R

instance isProper_Y' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    IsProper (Y' B hmN R ↘
      Spec (.of (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R))) :=
  inferInstanceAs (IsProper (pullback.snd (yMid B hmN ↘ Spec (.of B.RLoc))
    (Spec.map (CommRingCat.ofHom (rLocToExtRing B R)))))

instance isAffineHom_p_O (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    IsAffineHom (p_O B hmN R) :=
  isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback _ _).flip inferInstance

/-- Base-ring homomorphism `eR' : R' →+* Γ(Y', ⊤)` induced by `s'`. -/
def eR' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R →+* Γ(Y' B hmN R, ⊤) :=
  (s' B hmN R).appTop.hom.comp
    (Scheme.ΓSpecIso
      (.of (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R))).inv.hom

/-- Base-changed ample invertible sheaf `ℒ' := p_O^* ℒ_mid` on `Y'`. -/
def ℒ' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] : InvertibleSheaf (Y' B hmN R) :=
  (InvertibleSheaf.pullback (p_O B hmN R)).obj (ℒ_mid B hmN)

theorem isAmple_ℒ' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    (LineBundleClass.mk (ℒ' B hmN R)).IsAmple :=
  isAmple_pullback_baseChange (rLocToExtRing B R) (yMid B hmN) (ℒ_mid B hmN)
    (isAmple_ℒ_mid B hmN)

section ProjectiveEmbedding

/-- Bundled projective closed immersion data for `Y' B hmN R` over `R'`. -/
structure BaseChangeProjData (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (R : Type) [CommRing R] [Algebra ℤ_[p] R] : Type 1 where
  d : ℕ
  hd : 0 < d
  embedDim : ℕ
  j :
    Y' B hmN R ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule
        (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
        (Fin (embedDim + 1) →
          ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R))
  [instClosedJ : IsClosedImmersion j]
  hj_projToSpec :
    j ≫ TauCeti.SymmetricAlgebra.projToSpec
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
      (Fin (embedDim + 1) →
        ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) =
      s' B hmN R
  hℒ :
    Nonempty ((TauCeti.tensorPow (ℒ' B hmN R) d).obj ≅
      (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule
            (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
            (Fin (embedDim + 1) →
              ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)) 1))

theorem nonempty_baseChangeProjData (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] :
    Nonempty (BaseChangeProjData B hmN R) := by
  obtain ⟨d, hd, embedDim, j, hj, hspec, hiso⟩ :=
    exists_closedImmersion_proj_yMid_baseChange B hmN (rLocToExtRing B R)
  exact ⟨{ d := d, hd := hd, embedDim := embedDim, j := j, instClosedJ := hj,
           hj_projToSpec := hspec, hℒ := hiso }⟩

/-- Canonical projective embedding package for `Y' B hmN R`. -/
def projData (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] : BaseChangeProjData B hmN R :=
  Classical.choice (nonempty_baseChangeProjData B hmN R)

/-- Positive tensor power `d'` such that `(ℒ')^{⊗ d'} ≅ j'^* 𝒪(1)`. -/
abbrev d' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] : ℕ :=
  (projData B hmN R).d

theorem hd' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] : 0 < d' B hmN R :=
  (projData B hmN R).hd

/-- Projective embedding dimension parameter `embedDim'`. -/
abbrev embedDim' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] : ℕ :=
  (projData B hmN R).embedDim

/-- Closed immersion `j' : Y' ⟶ Proj (Sym_{R'} (Fin (embedDim' + 1) → R'))`. -/
abbrev j' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] :
    Y' B hmN R ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule
        (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
        (Fin (embedDim' B hmN R + 1) →
          ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)) :=
  (projData B hmN R).j

instance isClosedImmersion_j' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] : IsClosedImmersion (j' B hmN R) :=
  (projData B hmN R).instClosedJ

theorem j'_comp_projToSpec (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] :
    j' B hmN R ≫ TauCeti.SymmetricAlgebra.projToSpec
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
      (Fin (embedDim' B hmN R + 1) →
        ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) =
      s' B hmN R :=
  (projData B hmN R).hj_projToSpec

theorem hℒ' (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] :
    Nonempty ((TauCeti.tensorPow (ℒ' B hmN R) (d' B hmN R)).obj ≅
      (Scheme.Modules.pullback (j' B hmN R)).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule
            (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
            (Fin (embedDim' B hmN R + 1) →
              ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)) 1)) :=
  (projData B hmN R).hℒ

end ProjectiveEmbedding

end BaseChangeGeometry

end Lib.HilbertModularForms.Silliman.DegreeOne
