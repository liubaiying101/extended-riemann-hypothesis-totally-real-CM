module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.OrbitTateTriv
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspDim
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherBypass
import Mathlib.Tactic.HaveI

/-!
# Normalized Formal Tate Trivializations on `levelCoverTrue`

Explicit factor-pullback Hodge-line isomorphisms and normalized formal Tate trivializations:
1. `factorHodgeLineIsoOf`: explicit factor-pullback Hodge-line isomorphism parameterized on an
   explicit global factor isomorphism `ψ`.
2. `formalTateHodgeTriv_trueCover_of_factor_with_iso`: transports `D_X : TateFormalHodgeTriv` using
   `factorHodgeLineIsoOf` rather than `Classical.choice (factorHodgeLineIso ...)`.
3. `NormalizedOptionCTateTriv` & `mkNormalizedTrueFormalTateTrivInput`: builds
   `TrueFormalTateTrivInput` from `OptionCCuspTrivData` while retaining `D_X` and
   `D_X.trivSections₁ (rmThetaOpen _ ctx.m₀) _ (gluedLocalMinor _ ctx.m₀ m) = puncturedFun (compat.h_T m)`
   from `exists_tateFormalHodgeTriv_of_unramified_thetaChart`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section NormalizedTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Explicit factor-pullback Hodge-line isomorphism on `levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩` from an
explicit global isomorphism `ψ : (factorToAugOpen o q j)^* augMinCompactHodgeOpen ≅ ι^* ω_glob`. -/
def factorHodgeLineIsoOf (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (ψ : letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
         letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
         letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
         let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
         ((InvertibleSheaf.pullback (H_lin.factorToAugOpen o q j)).obj
           (augMinCompactHodgeOpen (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).obj ≅
         ((InvertibleSheaf.pullback (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).obj H_lin.ω_glob).obj) :
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    ((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
        (rmHodgeLine (U.G.X c_j))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  let h1 :
      (InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
          (rmHodgeLine (U.G.X c_j)) ≅
        (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).obj
          ((InvertibleSheaf.pullback (H_lin.factorToAugOpen o q j)).obj
            (augMinCompactHodgeOpen (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))) :=
    (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpenProj U 𝔫 o q)
      (H_lin.factorToAugOpen o q j ≫
        finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).symm.app _ ≪≫
    (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).mapIso
      ((InvertibleSheaf.pullbackComp (H_lin.factorToAugOpen o q j)
        (finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).symm.app
        (rmHodgeLine (U.G.X c_j)))
  let hψ :
      (InvertibleSheaf.pullback (H_lin.factorToAugOpen o q j)).obj
          (augMinCompactHodgeOpen (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j)) ≅
        (InvertibleSheaf.pullback (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).obj H_lin.ω_glob :=
    Iso.mk (ObjectProperty.homMk ψ.hom) (ObjectProperty.homMk ψ.inv)
      (ObjectProperty.hom_ext _ ψ.hom_inv_id) (ObjectProperty.hom_ext _ ψ.inv_hom_id)
  let h2 := (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).mapIso hψ
  let hres : levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι =
      (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ levelCoverTrueOpenProj U 𝔫 :=
    Scheme.Hom.resLE_comp_ι _ _
  let h3 :
      (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).obj
          ((InvertibleSheaf.pullback (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).obj H_lin.ω_glob) ≅
        (InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
          ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) :=
    (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpenProj U 𝔫 o q)
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).app H_lin.ω_glob ≪≫
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H_lin.ω_glob) hres) ≪≫
    (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
      (levelCoverTrueOpenProj U 𝔫)).symm.app H_lin.ω_glob
  (ObjectProperty.ι _).mapIso (h1 ≪≫ h2 ≪≫ h3)

/-- Transports `D_X : TateFormalHodgeTriv` to `FormalTateHodgeTriv H.ω T I` along an explicit
factor-pullback isomorphism `e_fac` (avoiding `Classical.choice`). -/
def formalTateHodgeTriv_trueCover_of_factor_with_iso (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (m : ℕ) (hm : 0 < m)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (e_fac : ((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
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
        (formalTateHodgeTrivOfTate D_X) ι_sub hι) e_fac)

/-- Normalized `TrueFormalTateTrivInput` retaining each per-cusp `D_X` and its `gluedLocalMinor`
normalization (`htriv_minor`, the 3rd conjunct of `exists_tateFormalHodgeTriv_of_unramified_thetaChart`). -/
structure NormalizedOptionCTateTriv {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (data : ∀ c : CuspPUnramFin p 𝔫, OptionCCuspTrivData hg U 𝔫 H_lin OC c)
    (e_fac : ∀ c : CuspPUnramFin p 𝔫,
      ((InvertibleSheaf.pullback
          (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj) where
  D_X : ∀ c : CuspPUnramFin p 𝔫,
    TateFormalHodgeTriv
      (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2)))
      (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
  hι_X : ∀ c : CuspPUnramFin p 𝔫,
    (D_X c).ι = (data c).ι_sub ≫
      factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j
  htriv_minor : ∀ (c : CuspPUnramFin p 𝔫)
      (m : Fin (Module.finrank ℚ F) →
        RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
          (U.G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
          (U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2) *
            U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2) * 1)),
    (D_X c).trivSections₁
        (rmThetaOpen (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2)) (data c).ctx.m₀)
        ((hι_X c).symm ▸ (data c).ctx.htop_Dθ)
        (gluedLocalMinor (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
          (data c).ctx.m₀ m) =
      puncturedFun (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
        ((data c).compat.h_T m)
  TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC
  hTT_triv : ∀ c : CuspPUnramFin p 𝔫,
    TT.trivHodge c = formalTateHodgeTriv_trueCover_of_factor_with_iso hg U 𝔫
      pkgHT.Q.toPow.toQuot H_lin pkgHT.m pkgHT.hm (data c).o (data c).q (data c).j
      (e_fac c) (D_X c) (data c).ι_sub (hι_X c).symm

/-- Builds `NormalizedOptionCTateTriv` from per-cusp `OptionCCuspTrivData` and explicit `e_fac`. -/
def mkNormalizedTrueFormalTateTrivInput {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (data : ∀ c : CuspPUnramFin p 𝔫, OptionCCuspTrivData hg U 𝔫 H_lin OC c)
    (e_fac : ∀ c : CuspPUnramFin p 𝔫,
      ((InvertibleSheaf.pullback
          (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj) :
    NormalizedOptionCTateTriv U 𝔫 pkgHT OC data e_fac :=
  letI : IsDomain (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDomain
  letI : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  let hL_ne (c : CuspPUnramFin p 𝔫) : (OC.chart c).L ≠ ⊥ := fun hbot ↦ by
    obtain ⟨ν, hν, hν_pos⟩ := (data c).hL_pos
    rw [hbot, Submodule.mem_bot] at hν; subst hν
    let w : InfinitePlace F := (Fintype.card_pos_iff.mp
      (by rw [rmCardInfinitePlace]; exact Module.finrank_pos)).some
    exact ((isTotallyPositive_iff.mp hν_pos) w (NumberField.IsTotallyReal.isReal w)).ne' (by simp)
  let hEx (c : CuspPUnramFin p 𝔫) :=
    let _ := (data c).instIntUnr
    exists_tateFormalHodgeTriv_of_unramified_thetaChart hg U
      (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2) (data c).ϖ (data c).hϖ
      (data c).hL_pos (data c).ctx (data c).compat (data c).compat_unr
      (data c).Ych (data c).i₃ (data c).hunit₃
  let DX (c : CuspPUnramFin p 𝔫) := Classical.choose (hEx c)
  let hιX (c : CuspPUnramFin p 𝔫) := Classical.choose (Classical.choose_spec (hEx c))
  let htrX (c : CuspPUnramFin p 𝔫) := Classical.choose_spec (Classical.choose_spec (hEx c))
  { D_X := DX
    hι_X := hιX
    htriv_minor := htrX
    TT :=
      { trivHodge := fun c ↦ formalTateHodgeTriv_trueCover_of_factor_with_iso hg U 𝔫
          pkgHT.Q.toPow.toQuot H_lin pkgHT.m pkgHT.hm (data c).o (data c).q (data c).j
          (e_fac c) (DX c) (data c).ι_sub (hιX c).symm
        instNoethT := fun c ↦ let _ := (data c).instFinIdx
          isNoetherianRing_formalRingQ0Lat_of_ne_bot hg (hL_ne c) (levelCoverTrue U 𝔫).E.O'
        instICT := fun _ ↦ isIntegrallyClosed_formalRingQ0Lat_of_dvr
        hcodim := fun c x hx ↦ let _ := (data c).instFinIdx
          two_le_coheight_formalRingQ0Lat_augIdeal hg (hL_ne c) x (by
            change ¬ ¬ (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O' ≤ x.asIdeal) at hx
            exact not_not.mp hx)
        hι_over := fun c ↦ (data c).hι_over }
    hTT_triv := fun _ ↦ rfl }

end NormalizedTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
