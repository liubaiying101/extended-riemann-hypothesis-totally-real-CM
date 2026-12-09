module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.OrbitTateTriv
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspDim
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherBypass
import Mathlib.Tactic.HaveI

/-!
# Normalized Formal Tate Trivialisations on `levelCoverTrue`

Companion to `OrbitTateTriv.lean` exposing explicit `eω_fac`-parameterized and
minor-normalized trivialisations on `levelCoverTrue U 𝔫`:
1. `factorHodgeLineIsoOfAbelian`: lifts an explicit global factor Hodge isomorphism on
   `yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩` to the `eω_fac` type on `levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩`.
2. `formalTateHodgeTriv_trueCover_of_factor_with_iso`: transports `D_X : TateFormalHodgeTriv`
   using a caller-supplied `eω_fac` (avoiding unnormalized `Classical.choice`).
3. `exists_formalTateHodgeTriv_trueCover_of_unramified_thetaChart_normalized`: preserves both
   `eω_fac` and the relation `∀ m, D_X.trivSections₁ ... = puncturedFun (h_T m)`.
4. `mkTrueFormalTateTrivInput_of_trivHodge`, `mkTrueFormalTateTrivInput_of_optionC_with_iso`, and
   `formalTateHodgeTriv_of_optionC_with_iso_spec`: builds `TrueFormalTateTrivInput`
   from any normalized/orbit-transported `trivHodge` or from `OptionCCuspTrivData` and `eω_fac`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section NormalizedFactorBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Lifts an explicit global factor Hodge line isomorphism on `yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩` to the
`eω_fac` module isomorphism on `levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩`. -/
def factorHodgeLineIsoOfAbelian (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (ψ :
      letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
      letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
      let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
      (InvertibleSheaf.pullback (H_lin.factorToAugOpen o q j ≫
          finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).obj
        (rmHodgeLine (U.G.X c_j)) ≅
      (InvertibleSheaf.pullback (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).obj H_lin.ω_glob) :
    ((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  have hres : levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι =
      (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ levelCoverTrueOpenProj U 𝔫 :=
    Scheme.Hom.resLE_comp_ι _ _
  (ObjectProperty.ι _).mapIso
    ((InvertibleSheaf.pullbackComp (levelCoverTrueSubOpenProj U 𝔫 o q)
        (H_lin.factorToAugOpen o q j ≫
          finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).symm.app
        (rmHodgeLine (U.G.X c_j)) ≪≫
      (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).mapIso ψ ≪≫
      (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpenProj U 𝔫 o q)
        (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).app H_lin.ω_glob ≪≫
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H_lin.ω_glob) hres) ≪≫
      (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
        (levelCoverTrueOpenProj U 𝔫)).symm.app H_lin.ω_glob)

/-- Transports a `TateFormalHodgeTriv (rmHodgeLine (U.G.X c_j)) T I` across a factor lift `ι_sub`
using an explicit caller-supplied factor Hodge isomorphism `eω_fac`. -/
def formalTateHodgeTriv_trueCover_of_factor_with_iso (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (m : ℕ) (hm : 0 < m)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (eω_fac :
      ((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj)
    {T : Type} [CommRing T] {I : Ideal T}
    (D_X : TateFormalHodgeTriv (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) T I)
    (ι_sub : (formalPuncturedSpec T I).toScheme ⟶ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme)
    (hι : ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q j = D_X.ι) :
    FormalTateHodgeTriv
      (mkS7HodgeSheafODataTrue hg U 𝔫 Q H_lin.ω_glob H_lin.lin_glob m hm).ω T I :=
  ofPullbackFormalTateTriv (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
    (transportObjIsoFormalTateTriv
      (pullbackFormalTateTriv (factorToUnramifiedAbelian U 𝔫 H_lin o q j)
        (formalTateHodgeTrivOfTate D_X) ι_sub hι)
      eω_fac)

theorem formalTateHodgeTriv_trueCover_of_factor_with_iso_ι (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (m : ℕ) (hm : 0 < m)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (eω_fac :
      ((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj)
    {T : Type} [CommRing T] {I : Ideal T}
    (D_X : TateFormalHodgeTriv (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) T I)
    (ι_sub : (formalPuncturedSpec T I).toScheme ⟶ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme)
    (hι : ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q j = D_X.ι) :
    (formalTateHodgeTriv_trueCover_of_factor_with_iso hg U 𝔫 Q H_lin m hm o q j eω_fac
      D_X ι_sub hι).ι = ι_sub ≫ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι := rfl

/-- Normalized Option-C existence of `FormalTateHodgeTriv H.ω T I` on `levelCoverTrue U 𝔫`:
uses the explicit `eω_fac` and preserves the minor-normalization equation
`D_X.trivSections₁ ... (gluedLocalMinor ... m_idx) = puncturedFun ... (compat.h_T m_idx)`. -/
theorem exists_formalTateHodgeTriv_trueCover_of_unramified_thetaChart_normalized
    (hg : 2 ≤ Module.finrank ℚ F) (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫)) (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (m : ℕ) (hm : 0 < m) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (eω_fac :
      ((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ) (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    (ι_sub : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme)
    (ctx : RMThetaChartCtx (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
      (ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q j))
    (compat : RMThetaQExpCompat (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) ctx)
    (compat_unr : RMThetaUnrQExpCompat U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) ctx compat)
    (Ych : AffineCuspChart (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) ctx compat)
    (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
      (U.G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
      (U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) *
        U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) * 1))
    (hunit₃ : (⟨specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ,
        specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
        (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr)).toScheme) ∈
      (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)).toScheme.basicOpen
        (puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T i₃))) :
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
    let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
    ∃ (D_X : TateFormalHodgeTriv (rmHodgeLine (U.G.X c_j)) T I)
      (hι_X : D_X.ι = ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q j)
      (D : FormalTateHodgeTriv
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q H_lin.ω_glob H_lin.lin_glob m hm).ω T I),
      D = formalTateHodgeTriv_trueCover_of_factor_with_iso hg U 𝔫 Q H_lin m hm o q j eω_fac
        D_X ι_sub hι_X.symm ∧
      D.ι = ι_sub ≫ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ∧
      ∀ m_idx, D_X.trivSections₁ (rmThetaOpen (U.G.X c_j) ctx.m₀) (hι_X.symm ▸ ctx.htop_Dθ)
          (gluedLocalMinor (U.G.X c_j) ctx.m₀ m_idx) =
        puncturedFun T I (compat.h_T m_idx) := by
  obtain ⟨D_X, hι_X, hnorm⟩ := exists_tateFormalHodgeTriv_of_unramified_thetaChart hg U
    (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) ϖ hϖ hL_pos ctx compat compat_unr Ych i₃ hunit₃
  exact ⟨D_X, hι_X, formalTateHodgeTriv_trueCover_of_factor_with_iso hg U 𝔫 Q H_lin m hm o q j
    eω_fac D_X ι_sub hι_X.symm, rfl, rfl, hnorm⟩

/-- Assembles `TrueFormalTateTrivInput U 𝔫 pkgHT OC` directly from any family of per-cusp
`FormalTateHodgeTriv` witnesses (e.g., normalized at orbit reps and transported along `cuspStepG`). -/
def mkTrueFormalTateTrivInput_of_trivHodge {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex)
    (trivHodge : ∀ c : CuspPUnramFin p 𝔫,
      let H := mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm
      FormalTateHodgeTriv H.ω (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'))
    (hι_over : ∀ c : CuspPUnramFin p 𝔫,
      let H := mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm
      (trivHodge c).ι ≫ H.U'.ι ≫ (levelCoverTrue U 𝔫).sY' =
        (formalPuncturedSpec (OC.chart c).T
          (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
          Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'))) :
    TrueFormalTateTrivInput U 𝔫 pkgHT OC :=
  letI : IsDomain (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDomain
  letI : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  { trivHodge := trivHodge
    instNoethT := fun c ↦ let _ := hU_fin c
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg (hL_ne c) (levelCoverTrue U 𝔫).E.O'
    instICT := fun _ ↦ isIntegrallyClosed_formalRingQ0Lat_of_dvr
    hcodim := fun c x hx ↦ let _ := hU_fin c
      two_le_coheight_formalRingQ0Lat_augIdeal hg (hL_ne c) x (by
        change ¬ ¬ (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O' ≤ x.asIdeal) at hx
        exact not_not.mp hx)
    hι_over := hι_over }

/-- Normalized per-cusp `FormalTateHodgeTriv` constructed from `OptionCCuspTrivData` and an
explicit factor Hodge isomorphism `eω_fac`. -/
def formalTateHodgeTriv_of_optionC_with_iso {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q) (c : CuspPUnramFin p 𝔫)
    (d : OptionCCuspTrivData hg U 𝔫 H_lin OC c)
    (eω_fac :
      ((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin d.o d.q d.j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 d.o) d.j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨d.o, d.q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj) :
    FormalTateHodgeTriv
      (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm).ω
      (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') :=
  letI : IsDomain (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDomain
  letI : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  letI := d.instIntUnr
  let hEx := exists_tateFormalHodgeTriv_of_unramified_thetaChart hg U
    (orbitClass 𝔫 (orbitBaseClass 𝔫 d.o) d.j.2) d.ϖ d.hϖ d.hL_pos d.ctx d.compat d.compat_unr
    d.Ych d.i₃ d.hunit₃
  formalTateHodgeTriv_trueCover_of_factor_with_iso hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin
    pkgHT.m pkgHT.hm d.o d.q d.j eω_fac hEx.choose d.ι_sub hEx.choose_spec.choose.symm

theorem formalTateHodgeTriv_of_optionC_with_iso_spec {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q) (c : CuspPUnramFin p 𝔫)
    (d : OptionCCuspTrivData hg U 𝔫 H_lin OC c)
    (eω_fac :
      ((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin d.o d.q d.j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 d.o) d.j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨d.o, d.q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj) :
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 d.o) d.j.2
    let I : Ideal (OC.chart c).T := FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'
    ∃ (D_X : TateFormalHodgeTriv (rmHodgeLine (U.G.X c_j)) (OC.chart c).T I)
      (hι_X : D_X.ι = d.ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin d.o d.q d.j),
      formalTateHodgeTriv_of_optionC_with_iso U 𝔫 pkgHT OC c d eω_fac =
        formalTateHodgeTriv_trueCover_of_factor_with_iso hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin
          pkgHT.m pkgHT.hm d.o d.q d.j eω_fac D_X d.ι_sub hι_X.symm ∧
      (formalTateHodgeTriv_of_optionC_with_iso U 𝔫 pkgHT OC c d eω_fac).ι =
        d.ι_sub ≫ (levelCoverTrueSubOpen U 𝔫 ⟨d.o, d.q⟩).ι ∧
      ∀ m_idx, D_X.trivSections₁ (rmThetaOpen (U.G.X c_j) d.ctx.m₀) (hι_X.symm ▸ d.ctx.htop_Dθ)
          (gluedLocalMinor (U.G.X c_j) d.ctx.m₀ m_idx) =
        puncturedFun (OC.chart c).T I (d.compat.h_T m_idx) := by
  let : IsDomain (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDomain
  let : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  let := d.instIntUnr
  let hEx := exists_tateFormalHodgeTriv_of_unramified_thetaChart hg U
    (orbitClass 𝔫 (orbitBaseClass 𝔫 d.o) d.j.2) d.ϖ d.hϖ d.hL_pos d.ctx d.compat d.compat_unr
    d.Ych d.i₃ d.hunit₃
  exact ⟨hEx.choose, hEx.choose_spec.choose, rfl, rfl, hEx.choose_spec.choose_spec⟩

/-- Normalized `TrueFormalTateTrivInput` assembled from `OptionCCuspTrivData` and explicit
per-cusp factor Hodge isomorphisms `eω_fac`. -/
def mkTrueFormalTateTrivInput_of_optionC_with_iso {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (data : ∀ c : CuspPUnramFin p 𝔫, OptionCCuspTrivData hg U 𝔫 H_lin OC c)
    (eω_fac : ∀ c : CuspPUnramFin p 𝔫,
      ((InvertibleSheaf.pullback
          (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj) :
    TrueFormalTateTrivInput U 𝔫 pkgHT OC :=
  mkTrueFormalTateTrivInput_of_trivHodge U 𝔫 pkgHT OC
    (fun c hbot ↦ by
      obtain ⟨ν, hν, hν_pos⟩ := (data c).hL_pos
      rw [hbot, Submodule.mem_bot] at hν; subst hν
      let w : InfinitePlace F := (Fintype.card_pos_iff.mp
        (by rw [rmCardInfinitePlace]; exact Module.finrank_pos)).some
      exact ((isTotallyPositive_iff.mp hν_pos) w (NumberField.IsTotallyReal.isReal w)).ne' (by simp))
    (fun c ↦ (data c).instFinIdx)
    (fun c ↦ formalTateHodgeTriv_of_optionC_with_iso U 𝔫 pkgHT OC c (data c) (eω_fac c))
    (fun c ↦ (data c).hι_over)

end NormalizedFactorBridge

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
