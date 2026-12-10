module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeGlue
import Mathlib.Tactic.HaveI

/-!
# Explicit Constructive Gluing and Pullback Isomorphisms

Provides explicit `def` versions (returning concrete `Iso` rather than `Nonempty`) of the
pullback comparison isomorphisms in `OrbitHodgeGlue.lean`:
1. `pullbackAugMinCompactHodgeOpenIsoGlobalHodgeLineBundle` &
   `pullbackAugMinCompactHodgeOpenIsoGlobalHodgeLine`: identifies
   `orbToAug^* (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c))` with
   `globalHodgeLine U₀ ((rmAbelianScheme (M.X c)).baseChange u) g` directly via
   `globalHodgeLineBaseChangeIso`.
2. `pullbackInvertibleSheafDisjointGlueIso`, `mkTrueCoverGluedPullbackIsoExplicitBundle`,
   `mkTrueCoverGluedPullbackIsoExplicit`, and `mkTrueCoverGluedFactorHodgeIsoExplicit`:
   explicit pullback isomorphisms for `invertibleSheafDisjointGlue` and
   `mkTrueCoverGluedHodgeSheaf` via `restrictDisjointGlueIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
open scoped Function NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst

section ExplicitFactorToAug

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Explicit `InvertibleSheaf` isomorphism identifying
`orbToAug^* (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c))` with
`globalHodgeLine U₀ ((rmAbelianScheme (M.X c)).baseChange u) (Module.finrank ℚ F)`. -/
def pullbackAugMinCompactHodgeOpenIsoGlobalHodgeLineBundle
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    {U₀ : Scheme.{0}}
    (orbToAug : letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      U₀ ⟶ (augMinCompactOpen (M.X c) (M.C_aug c)).toScheme)
    (u : U₀ ⟶ (M.X c).U_ab.toScheme)
    (hu : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
      orbToAug ≫ finiteToAbelianOfRmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c) = u) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (M.X c)).toOver.hom :=
      (M.X c).relDim
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        ((rmAbelianScheme (M.X c)).baseChange u).toOver.hom :=
      smooth_baseChange (rmAbelianScheme (M.X c)) (Module.finrank ℚ F) u
    (InvertibleSheaf.pullback orbToAug).obj
        (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c)) ≅
      globalHodgeLine U₀ ((rmAbelianScheme (M.X c)).baseChange u) (Module.finrank ℚ F) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (M.X c)).toOver.hom :=
    (M.X c).relDim
  let φ := finiteToAbelianOfRmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c)
  let ω_ab := globalHodgeLine (M.X c).U_ab.toScheme (rmAbelianScheme (M.X c)) (Module.finrank ℚ F)
  (((InvertibleSheaf.pullbackComp orbToAug φ).app ω_ab :
      (InvertibleSheaf.pullback orbToAug).obj
        (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c)) ≅ _) ≪≫
      eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_ab) hu)) ≪≫
    globalHodgeLineBaseChangeIso u (rmAbelianScheme (M.X c)) (Module.finrank ℚ F)

/-- Constructive module-sheaf version of `pullback_augMinCompactHodgeOpen_iso_globalHodgeLine`
returning an explicit `Iso`. -/
def pullbackAugMinCompactHodgeOpenIsoGlobalHodgeLine
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    {U₀ : Scheme.{0}}
    (orbToAug : letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      U₀ ⟶ (augMinCompactOpen (M.X c) (M.C_aug c)).toScheme)
    (u : U₀ ⟶ (M.X c).U_ab.toScheme)
    (hu : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
      orbToAug ≫ finiteToAbelianOfRmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c) = u) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (M.X c)).toOver.hom :=
      (M.X c).relDim
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        ((rmAbelianScheme (M.X c)).baseChange u).toOver.hom :=
      smooth_baseChange (rmAbelianScheme (M.X c)) (Module.finrank ℚ F) u
    ((InvertibleSheaf.pullback orbToAug).obj
        (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c))).obj ≅
      (globalHodgeLine U₀ ((rmAbelianScheme (M.X c)).baseChange u) (Module.finrank ℚ F)).obj :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  (ObjectProperty.ι _).mapIso
    (pullbackAugMinCompactHodgeOpenIsoGlobalHodgeLineBundle M c orbToAug u hu)

end ExplicitFactorToAug

section ExplicitDisjointOrbitGluing

variable {U_glob : Scheme.{0}}
  {O : Type} {Q : O → Type}
  (W : (Σ o : O, Q o) → U_glob.Opens)
  (hdisj : Pairwise (Disjoint on W)) (hcover : ⨆ idx, W idx = ⊤)
  (U₀ : O → Scheme.{0}) (subIso : ∀ idx : Σ o : O, Q o, (W idx).toScheme ≅ U₀ idx.1)
  (ω₀ : ∀ o : O, InvertibleSheaf (U₀ o))

/-- Explicit pullback isomorphism identifying the restriction of `invertibleSheafDisjointGlue`
along `(V j).ι` with `ω j`. -/
def pullbackInvertibleSheafDisjointGlueIso {X : Scheme.{0}} {J : Type}
    (V : J → X.Opens) (hV_disj : Pairwise (Disjoint on V)) (hV_cover : ⨆ j, V j = ⊤)
    (ω : ∀ j, InvertibleSheaf (V j).toScheme) (j : J) :
    (InvertibleSheaf.pullback (V j).ι).obj
        (invertibleSheafDisjointGlue V hV_disj hV_cover ω) ≅
      ω j :=
  ObjectProperty.isoMk (SheafOfModules.isInvertible (V j).toScheme)
    (eqToIso (InvertibleSheaf.pullback_obj_obj (V j).ι _) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (V j).ι).app
        (invertibleSheafDisjointGlue V hV_disj hV_cover ω).obj).symm ≪≫
      restrictDisjointGlueIso (fun k ↦ (ω k).obj) hV_disj j)

/-- Explicit `InvertibleSheaf` isomorphism identifying
`((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)^* ω_glob` with `ω₀ o` on every component `⟨o, q⟩`. -/
def mkTrueCoverGluedPullbackIsoExplicitBundle (o : O) (q : Q o) :
    (InvertibleSheaf.pullback ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)).obj
        (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀) ≅
      ω₀ o :=
  let ω_glob := mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀
  (InvertibleSheaf.pullbackComp (subIso ⟨o, q⟩).inv (W ⟨o, q⟩).ι).symm.app ω_glob ≪≫
    (InvertibleSheaf.pullback (subIso ⟨o, q⟩).inv).mapIso
      (pullbackInvertibleSheafDisjointGlueIso W hdisj hcover
        (fun idx ↦ (InvertibleSheaf.pullback (subIso idx).hom).obj (ω₀ idx.1)) ⟨o, q⟩) ≪≫
    (InvertibleSheaf.pullbackComp (subIso ⟨o, q⟩).inv (subIso ⟨o, q⟩).hom).app (ω₀ o) ≪≫
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (ω₀ o))
      (subIso ⟨o, q⟩).inv_hom_id) ≪≫
    (InvertibleSheaf.pullbackId (U₀ o)).app (ω₀ o)

/-- Constructive module-sheaf version of `mkTrueCoverGluedPullbackIso` returning an explicit `Iso`. -/
def mkTrueCoverGluedPullbackIsoExplicit (o : O) (q : Q o) :
    ((InvertibleSheaf.pullback ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)).obj
        (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀)).obj ≅
      (ω₀ o).obj :=
  (ObjectProperty.ι _).mapIso
    (mkTrueCoverGluedPullbackIsoExplicitBundle W hdisj hcover U₀ subIso ω₀ o q)

/-- Constructive version of `mkTrueCoverGluedFactorHodgeIso` returning an explicit `Iso`. -/
def mkTrueCoverGluedFactorHodgeIsoExplicit {V : Scheme.{0}} (o : O) (q : Q o)
    (orbToAug : U₀ o ⟶ V) (L : InvertibleSheaf V)
    (e₁ : ((InvertibleSheaf.pullback orbToAug).obj L).obj ≅ (ω₀ o).obj) :
    ((InvertibleSheaf.pullback orbToAug).obj L).obj ≅
      ((InvertibleSheaf.pullback ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)).obj
        (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀)).obj :=
  e₁ ≪≫ (mkTrueCoverGluedPullbackIsoExplicit W hdisj hcover U₀ subIso ω₀ o q).symm

end ExplicitDisjointOrbitGluing

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
