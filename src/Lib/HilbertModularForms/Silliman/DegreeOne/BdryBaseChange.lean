module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBoundarySheaf
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMapBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormalCodimTwo
public import Lib.HilbertModularForms.Silliman.DegreeOne.BaseChangeGeom
public import Lib.HilbertModularForms.Silliman.DegreeOne.BdryPrimeDefs
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTarget
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-!
# Flat Base Change of `iBdry` and `𝒬_loc` to `Y'` (`g = 1`)

Instantiates `BdryPrimeDefsGOne` on `Y' B (dvd_mul_left m pe) R` over
`R' := ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R`, providing `iBdry'`,
`isPullback_iBdry'`, `isClosedImmersion_iBdry'`, `bdryModBaseChangeIso`, `e𝒬'`, and
`e𝒬'_equivariant`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.IntegralConstTerm

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section BdryBaseChange

attribute [local instance] trivMulActionFinTwo

variable {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma spec_piMap_const_comm (κ : Type) {O R' : Type} [CommRing O] [CommRing R']
    (ι : O →+* R') :
    Spec.map (CommRingCat.ofHom (piMapRingHom κ ι)) ≫
        Spec.map (CommRingCat.ofHom (Pi.constRingHom κ O)) =
      Spec.map (CommRingCat.ofHom (Pi.constRingHom κ R')) ≫
        Spec.map (CommRingCat.ofHom ι) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))

def mkPullbackBdry (κ : Type) {O R' : Type} [CommRing O] [CommRing R'] (ι : O →+* R')
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) (i : Spec (.of (κ → O)) ⟶ Y)
    (hi : i ≫ sY = Spec.map (CommRingCat.ofHom (Pi.constRingHom κ O))) :
    Spec (.of (κ → R')) ⟶ pullback sY (Spec.map (CommRingCat.ofHom ι)) :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom (piMapRingHom κ ι)) ≫ i)
    (Spec.map (CommRingCat.ofHom (Pi.constRingHom κ R')))
    (by rw [Category.assoc, hi]; exact spec_piMap_const_comm κ ι)

private lemma isPullback_mkPullbackBdry (κ : Type) [Fintype κ] {O R' : Type} [CommRing O]
    [CommRing R'] (ι : O →+* R') {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O))
    (i : Spec (.of (κ → O)) ⟶ Y)
    (hi : i ≫ sY = Spec.map (CommRingCat.ofHom (Pi.constRingHom κ O))) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (piMapRingHom κ ι)))
      (mkPullbackBdry κ ι sY i hi)
      i
      (pullback.fst sY (Spec.map (CommRingCat.ofHom ι))) := by
  have houter : IsPullback
      (Spec.map (CommRingCat.ofHom (piMapRingHom κ ι)))
      (mkPullbackBdry κ ι sY i hi ≫ pullback.snd sY (Spec.map (CommRingCat.ofHom ι)))
      (i ≫ sY)
      (Spec.map (CommRingCat.ofHom ι)) := by
    rw [mkPullbackBdry, pullback.lift_snd, hi]
    exact isPullback_spec_pi κ ι
  exact IsPullback.of_bot houter (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)

/-- Base-changed boundary ring map `bdryRing B pe →+* bdryRing' pe m R'`. -/
abbrev bdryRingMap (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    bdryRing B pe →+*
      bdryRing' pe m (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
  piMapRingHom (CuspOrbits pe m) (rLocToExtRing B R)

/-- Base-changed boundary immersion `iBdry' : Spec (bdryRing' pe m R') ⟶ Y'`. -/
def iBdry' {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    Spec (.of (bdryRing' pe m (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R))) ⟶
      Y' B (dvd_mul_left m pe) R :=
  mkPullbackBdry (CuspOrbits pe m) (rLocToExtRing B R)
    (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) (iBdry C hcop_pe) (iBdry_over C hcop_pe)

private lemma mkPullbackBdry_fst (κ : Type) {O R' : Type} [CommRing O] [CommRing R'] (ι : O →+* R')
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) (i : Spec (.of (κ → O)) ⟶ Y)
    (hi : i ≫ sY = Spec.map (CommRingCat.ofHom (Pi.constRingHom κ O))) :
    mkPullbackBdry κ ι sY i hi ≫ pullback.fst sY (Spec.map (CommRingCat.ofHom ι)) =
      Spec.map (CommRingCat.ofHom (piMapRingHom κ ι)) ≫ i :=
  pullback.lift_fst _ _ _

private lemma mkPullbackBdry_snd (κ : Type) {O R' : Type} [CommRing O] [CommRing R'] (ι : O →+* R')
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) (i : Spec (.of (κ → O)) ⟶ Y)
    (hi : i ≫ sY = Spec.map (CommRingCat.ofHom (Pi.constRingHom κ O))) :
    mkPullbackBdry κ ι sY i hi ≫ pullback.snd sY (Spec.map (CommRingCat.ofHom ι)) =
      Spec.map (CommRingCat.ofHom (Pi.constRingHom κ R')) :=
  pullback.lift_snd _ _ _

lemma iBdry'_comp_p_O {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    iBdry' C hcop_pe R ≫ p_O B (dvd_mul_left m pe) R =
      Spec.map (CommRingCat.ofHom (bdryRingMap B pe R)) ≫ iBdry C hcop_pe :=
  mkPullbackBdry_fst (CuspOrbits pe m) (rLocToExtRing B R)
    (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) (iBdry C hcop_pe) (iBdry_over C hcop_pe)

/-- Canonical map `Spec (κ → R') ⟶ Spec R'` induced by `Pi.constRingHom`, using the `CommRing`
projection on `R'` to avoid `Semiring` instance diamonds on tensor-product rings. -/
def specPiConst (κ R' : Type) [CommRing R'] :
    Spec (.of (κ → R')) ⟶ Spec (.of R') :=
  Spec.map (CommRingCat.ofHom (Pi.constRingHom κ R'))

lemma iBdry'_comp_s' {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    iBdry' C hcop_pe R ≫ s' B (dvd_mul_left m pe) R =
      specPiConst (CuspOrbits pe m)
        (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
  mkPullbackBdry_snd (CuspOrbits pe m) (rLocToExtRing B R)
    (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) (iBdry C hcop_pe) (iBdry_over C hcop_pe)

theorem isPullback_iBdry' {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    IsPullback
      (Spec.map (CommRingCat.ofHom (bdryRingMap B pe R)))
      (iBdry' C hcop_pe R)
      (iBdry C hcop_pe)
      (p_O B (dvd_mul_left m pe) R) :=
  isPullback_mkPullbackBdry (CuspOrbits pe m) (rLocToExtRing B R)
    (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) (iBdry C hcop_pe) (iBdry_over C hcop_pe)

theorem isClosedImmersion_iBdry' {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    IsClosedImmersion (iBdry' C hcop_pe R) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsClosedImmersion) (isPullback_iBdry' C hcop_pe R)
    (isClosedImmersion_iBdry C hN3 hcop_pe)

/-- Identity isomorphism `bdryMod B pe ≅ bdryMod' pe m B.RLoc` in `ModuleCat (bdryRing B pe)`. -/
def bdryModToPrimeIso (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    ModuleCat.of (bdryRing B pe) (bdryMod B pe) ≅
      ModuleCat.of (bdryRing' pe m B.RLoc) (bdryMod' pe m B.RLoc) :=
  LinearEquiv.toModuleIso
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

def mkBdryModBaseChangeIso (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    {R' : Type} [CommRing R'] (ι : B.RLoc →+* R') :
    (ModuleCat.extendScalars (piMapRingHom (CuspOrbits pe m) ι)).obj
        (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ≅
      ModuleCat.of (bdryRing' pe m R') (bdryMod' pe m R') :=
  (ModuleCat.extendScalars (piMapRingHom (CuspOrbits pe m) ι)).mapIso (bdryModToPrimeIso B pe) ≪≫
    bdryMod'BaseChangeIso pe m ι

private lemma mkBdryModBaseChangeIso_hom_unit (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ)
    [NeZero pe] {R' : Type} [CommRing R'] (ι : B.RLoc →+* R') (φ : bdryMod B pe) :
    (mkBdryModBaseChangeIso B pe ι).hom.hom
        (((ModuleCat.extendRestrictScalarsAdj (piMapRingHom (CuspOrbits pe m) ι)).unit.app
          (ModuleCat.of (bdryRing B pe) (bdryMod B pe))).hom φ) =
      (fun u ↦ ι (φ u)) := by
  have hnat :
      ((ModuleCat.extendScalars (piMapRingHom (CuspOrbits pe m) ι)).map
          (bdryModToPrimeIso B pe).hom).hom
        (((ModuleCat.extendRestrictScalarsAdj (piMapRingHom (CuspOrbits pe m) ι)).unit.app
          (ModuleCat.of (bdryRing B pe) (bdryMod B pe))).hom φ) =
      ((ModuleCat.extendRestrictScalarsAdj (piMapRingHom (CuspOrbits pe m) ι)).unit.app
          (ModuleCat.of (bdryRing' pe m B.RLoc) (bdryMod' pe m B.RLoc))).hom
        ((bdryModToPrimeIso B pe).hom.hom φ) :=
    (ConcreteCategory.congr_hom
      ((ModuleCat.extendRestrictScalarsAdj (piMapRingHom (CuspOrbits pe m) ι)).unit.naturality
        (bdryModToPrimeIso B pe).hom) φ).symm
  exact (congrArg (bdryMod'BaseChangeIso pe m ι).hom.hom hnat).trans
    (bdryMod'BaseChangeIso_hom_unit pe m ι φ)

private lemma mkBdryModBaseChangeIso_hom_equivariant (B : RLocCyclotomicBridge p hm hcop E)
    (pe : ℕ) [NeZero pe] (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    {R' : Type} [CommRing R'] (ι : B.RLoc →+* R') (a : (ZMod (pe * m))ˣ) :
    (ModuleCat.extendScalars (piMapRingHom (CuspOrbits pe m) ι)).map
        (ModuleCat.ofHom (ρbdryMod B pe hpe a)) ≫
        (mkBdryModBaseChangeIso B pe ι).hom =
      (mkBdryModBaseChangeIso B pe ι).hom ≫ ModuleCat.ofHom (ρbdryMod' hpe R' a) := by
  let F := ModuleCat.extendScalars (piMapRingHom (CuspOrbits pe m) ι)
  have h0 : ModuleCat.ofHom (ρbdryMod B pe hpe a) ≫ (bdryModToPrimeIso B pe).hom =
      (bdryModToPrimeIso B pe).hom ≫ ModuleCat.ofHom (ρbdryMod' hpe B.RLoc a) :=
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  change F.map _ ≫ (F.map (bdryModToPrimeIso B pe).hom ≫ (bdryMod'BaseChangeIso pe m ι).hom) =
    (F.map (bdryModToPrimeIso B pe).hom ≫ (bdryMod'BaseChangeIso pe m ι).hom) ≫ _
  rw [← Category.assoc, ← F.map_comp, h0, F.map_comp, Category.assoc,
    bdryMod'BaseChangeIso_hom_equivariant hpe ι a, Category.assoc]

/-- Base-change isomorphism `(extendScalars bdryRingMap).obj (bdryMod B pe) ≅ bdryMod' pe m R'`. -/
def bdryModBaseChangeIso (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] :
    (ModuleCat.extendScalars (bdryRingMap B pe R)).obj
        (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ≅
      ModuleCat.of
        (bdryRing' pe m (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R))
        (bdryMod' pe m (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)) :=
  mkBdryModBaseChangeIso B pe (rLocToExtRing B R)

lemma bdryModBaseChangeIso_hom_unit (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : bdryMod B pe) :
    (bdryModBaseChangeIso B pe R).hom.hom
        (((ModuleCat.extendRestrictScalarsAdj (bdryRingMap B pe R)).unit.app
          (ModuleCat.of (bdryRing B pe) (bdryMod B pe))).hom φ) =
      (fun u ↦ rLocToExtRing B R (φ u)) :=
  mkBdryModBaseChangeIso_hom_unit B pe (rLocToExtRing B R) φ

lemma bdryModBaseChangeIso_hom_equivariant (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ)
    [NeZero pe] (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] (a : (ZMod (pe * m))ˣ) :
    (ModuleCat.extendScalars (bdryRingMap B pe R)).map (ModuleCat.ofHom (ρbdryMod B pe hpe a)) ≫
        (bdryModBaseChangeIso B pe R).hom =
      (bdryModBaseChangeIso B pe R).hom ≫
        ModuleCat.ofHom (ρbdryMod' hpe
          (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) a) :=
  mkBdryModBaseChangeIso_hom_equivariant B pe hpe (rLocToExtRing B R) a

def mkPushforwardTildeIso {A A' : CommRingCat} {Y Y' : Scheme.{0}}
    (φ_inc : A ⟶ A') (i : Spec A ⟶ Y) (i' : Spec A' ⟶ Y') (g : Y' ⟶ Y)
    (H : IsPullback (Spec.map φ_inc) i' i g) [QuasiCompact i] [QuasiSeparated i] [Flat g]
    {M₀ : ModuleCat A} {M₁ : ModuleCat A'}
    (eM : (ModuleCat.extendScalars φ_inc.hom).obj M₀ ≅ M₁) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward i).obj (tilde M₀)) ≅
      (Scheme.Modules.pushforward i').obj (tilde M₁) :=
  let hβ := Scheme.Modules.isIso_pushforwardBaseChange_app H (tilde M₀)
  (@asIso _ _ _ _ _ hβ) ≪≫
    (Scheme.Modules.pushforward i').mapIso
      ((tildeFunctorCompPullbackIso φ_inc).app M₀ ≪≫ (tilde.functor A').mapIso eM)

private lemma mkPushforwardTildeIso_comm {A A' : CommRingCat} {Y Y' : Scheme.{0}}
    (φ_inc : A ⟶ A') (i : Spec A ⟶ Y) (i' : Spec A' ⟶ Y') (g : Y' ⟶ Y)
    (H : IsPullback (Spec.map φ_inc) i' i g) [QuasiCompact i] [QuasiSeparated i] [Flat g]
    {M₀ : ModuleCat A} {M₁ : ModuleCat A'}
    (eM : (ModuleCat.extendScalars φ_inc.hom).obj M₀ ≅ M₁)
    (d₀ : M₀ ⟶ M₀) (d₁ : M₁ ⟶ M₁)
    (hd : (ModuleCat.extendScalars φ_inc.hom).map d₀ ≫ eM.hom = eM.hom ≫ d₁) :
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward i).map (tilde.map d₀)) ≫
        (mkPushforwardTildeIso φ_inc i i' g H eM).hom =
      (mkPushforwardTildeIso φ_inc i i' g H eM).hom ≫
        (Scheme.Modules.pushforward i').map (tilde.map d₁) :=
  ConstTerm.comm_comp_map_of_comm (Scheme.Modules.pushforward i')
    ((Scheme.Modules.pushforwardBaseChange H.toCommSq).naturality (tilde.map d₀))
    (ConstTerm.comm_comp_map_of_comm (tilde.functor A')
      ((tildeFunctorCompPullbackIso φ_inc).hom.naturality d₀) hd)

/-- `(ZMod (pe * m))ˣ`-equivariant flat base-change isomorphism
`p_O^* (𝒬_loc C hcop_pe) ≅ cuspSkyscraperSheaf (iBdry' C hcop_pe R) (bdryMod' pe m R')`. -/
def e𝒬' {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) (R : Type) [CommRing R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] :
    (Scheme.Modules.pullback (p_O B (dvd_mul_left m pe) R)).obj (𝒬_loc C hcop_pe) ≅
      ConstTerm.cuspSkyscraperSheaf (iBdry' C hcop_pe R)
        (bdryMod' pe m (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)) := by
  let : Algebra B.RLoc
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
    rLocAlgExt B R
  have : Module.Flat B.RLoc
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
    moduleFlat_rLoc_extRing B R
  have : Flat (Spec.map (CommRingCat.ofHom (rLocToExtRing B R))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat (p_O B (dvd_mul_left m pe) R) :=
    inferInstanceAs (Flat (pullback.fst _ _))
  have : IsClosedImmersion (iBdry C hcop_pe) := isClosedImmersion_iBdry C hN3 hcop_pe
  exact mkPushforwardTildeIso (CommRingCat.ofHom (bdryRingMap B pe R))
    (iBdry C hcop_pe) (iBdry' C hcop_pe R) (p_O B (dvd_mul_left m pe) R)
    (isPullback_iBdry' C hcop_pe R) (bdryModBaseChangeIso B pe R)

theorem e𝒬'_equivariant {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (R : Type) [CommRing R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] :
    SheafEquivariant
      (ConstTerm.pullbackAction (p_O B (dvd_mul_left m pe) R) (ρ𝒬_loc C hcop_pe hpe))
      (ConstTerm.cuspSkyscraperAction (iBdry' C hcop_pe R)
        (ρbdryMod' hpe (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)))
      (e𝒬' C hN3 hcop_pe R).hom := by
  let : Algebra B.RLoc
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
    rLocAlgExt B R
  have : Module.Flat B.RLoc
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
    moduleFlat_rLoc_extRing B R
  have : Flat (Spec.map (CommRingCat.ofHom (rLocToExtRing B R))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat (p_O B (dvd_mul_left m pe) R) :=
    inferInstanceAs (Flat (pullback.fst _ _))
  have : IsClosedImmersion (iBdry C hcop_pe) := isClosedImmersion_iBdry C hN3 hcop_pe
  intro a
  exact mkPushforwardTildeIso_comm (CommRingCat.ofHom (bdryRingMap B pe R))
    (iBdry C hcop_pe) (iBdry' C hcop_pe R) (p_O B (dvd_mul_left m pe) R)
    (isPullback_iBdry' C hcop_pe R) (bdryModBaseChangeIso B pe R)
    (ModuleCat.ofHom (ρbdryMod B pe hpe a))
    (ModuleCat.ofHom (ρbdryMod' hpe _ a))
    (bdryModBaseChangeIso_hom_equivariant B pe hpe R a)

end BdryBaseChange

end Lib.HilbertModularForms.Silliman.DegreeOne
