module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.TateSheafGenerators
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspDim
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.FactorPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.AffineCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherBypass
import Mathlib.Tactic.HaveI

/-!
# Formal Tate Trivialisations on `levelCoverTrue` and `TrueFormalTateTrivInput`

Connects the unramified-curve `TateFormalHodgeTriv` construction (`UnramifiedKoecherBypass`)
to `AnalyticFrame`:
1. `formalTateHodgeTrivOfTate` / `tateFormalHodgeTrivOfFormal` and Hartogs agreement
   `formalPuncturedTopEquiv_eq_tate`.
2. `trivClass_of_nonempty` (`triv_cl`), `trivGenerator` (`triv_gen`), and `trivCocycle` /
   `sectionsEquivOfTriv_cocycle` (unit cocycle comparing two trivialisations).
3. `factorToUnramifiedAbelian`, `factorHodgeLineIso`, `formalTateHodgeTriv_trueCover_of_factor`,
   and `exists_formalTateHodgeTriv_trueCover_of_unramified_thetaChart` transporting `rmHodgeLine`
   trivialisations to `H.ω` on `levelCoverTrue U 𝔫`.
4. `OptionCCuspTrivData` and `mkTrueFormalTateTrivInput_of_optionC` constructing
   `TrueFormalTateTrivInput U 𝔫 pkgHT OC`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory NumberField Opposite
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
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section TrivBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Converts `TateScheme.TateFormalHodgeTriv` to `AnalyticFrame.FormalTateHodgeTriv`. -/
def formalTateHodgeTrivOfTate {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] {I : Ideal T} (D : TateFormalHodgeTriv ω T I) :
    FormalTateHodgeTriv ω T I where
  ι := D.ι
  triv := D.triv

/-- Converts `AnalyticFrame.FormalTateHodgeTriv` to `TateScheme.TateFormalHodgeTriv`. -/
def tateFormalHodgeTrivOfFormal {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] {I : Ideal T} (D : FormalTateHodgeTriv ω T I) :
    TateFormalHodgeTriv ω T I where
  ι := D.ι
  triv := D.triv

theorem formalPuncturedTopEquiv_eq_tate {T : Type} [CommRing T] (I : Ideal T)
    [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    (x : Γ((formalPuncturedSpec T I).toScheme, ⊤)) :
    AnalyticFrame.formalPuncturedTopEquiv T I hcodim x =
      TateScheme.formalPuncturedTopEquiv T I hcodim x := by
  let t := TateScheme.formalPuncturedTopEquiv T I hcodim x
  have h1 : (AnalyticFrame.formalPuncturedTopEquiv T I hcodim).symm t =
      ((formalPuncturedSpec T I).ι.appTop.hom) ((Scheme.ΓSpecIso (.of T)).inv t) :=
    (ConcreteCategory.congr_hom ((formalPuncturedSpec T I).ι_appTop)
      ((Scheme.ΓSpecIso (.of T)).inv t)).symm
  have h2 : (TateScheme.formalPuncturedTopEquiv T I hcodim).symm t =
      ((formalPuncturedSpec T I).ι.appTop.hom) ((Scheme.ΓSpecIso (.of T)).inv t) :=
    (ConcreteCategory.congr_hom ((formalPuncturedSpec T I).ι_appTop)
      ((Scheme.ΓSpecIso (.of T)).inv t)).symm
  have hsymm : (AnalyticFrame.formalPuncturedTopEquiv T I hcodim).symm t = x := by
    rw [h1, ← h2]
    exact (TateScheme.formalPuncturedTopEquiv T I hcodim).symm_apply_apply x
  exact ((AnalyticFrame.formalPuncturedTopEquiv T I hcodim).eq_symm_apply).mp hsymm.symm

/-- `triv_cl`: produces `FormalTateHodgeTriv` from `Nonempty` triviality of the pullback class. -/
def trivClass_of_nonempty {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] {I : Ideal T}
    (ι : (formalPuncturedSpec T I).toScheme ⟶ X)
    (h : Nonempty ((InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial _)) :
    FormalTateHodgeTriv ω T I where
  ι := ι
  triv := Classical.choice h

/-- `triv_gen`: canonical global generator of `ι^* ω` attached to `D : FormalTateHodgeTriv ω T I`. -/
def trivGenerator {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] {I : Ideal T} (D : FormalTateHodgeTriv ω T I) :
    Γ(((InvertibleSheaf.pullback D.ι).obj ω).obj, ⊤) :=
  (AnalyticFrame.sectionsEquivOfTriv D.triv ⊤).symm 1

private lemma sectionsEquivOfTriv_mul_apply {Y : Scheme.{0}} {L : InvertibleSheaf Y}
    (e₁ e₂ : L ≅ InvertibleSheaf.trivial Y) (x : Γ(L.obj, ⊤)) :
    AnalyticFrame.sectionsEquivOfTriv e₂ ⊤ x =
      AnalyticFrame.sectionsEquivOfTriv e₂ ⊤ ((AnalyticFrame.sectionsEquivOfTriv e₁ ⊤).symm 1) *
        AnalyticFrame.sectionsEquivOfTriv e₁ ⊤ x := by
  let a := AnalyticFrame.sectionsEquivOfTriv e₁ ⊤ x
  have hx : x = a • (AnalyticFrame.sectionsEquivOfTriv e₁ ⊤).symm 1 := by
    have ha := (AnalyticFrame.sectionsEquivOfTriv e₁ ⊤).symm.map_smul a (1 : Γ(Y, ⊤))
    rw [smul_eq_mul, mul_one] at ha
    exact ((AnalyticFrame.sectionsEquivOfTriv e₁ ⊤).symm_apply_apply x).symm.trans ha
  conv_lhs => rw [hx]
  rw [(AnalyticFrame.sectionsEquivOfTriv e₂ ⊤).map_smul, smul_eq_mul, mul_comm]

/-- Cocycle ratio unit `u ∈ Γ(Y, ⊤)ˣ` comparing two trivializations `e₁, e₂ : L ≅ 𝒪_Y`. -/
def trivCocycle {Y : Scheme.{0}} {L : InvertibleSheaf Y}
    (e₁ e₂ : L ≅ InvertibleSheaf.trivial Y) : Γ(Y, ⊤)ˣ :=
  ⟨AnalyticFrame.sectionsEquivOfTriv e₂ ⊤ ((AnalyticFrame.sectionsEquivOfTriv e₁ ⊤).symm 1),
   AnalyticFrame.sectionsEquivOfTriv e₁ ⊤ ((AnalyticFrame.sectionsEquivOfTriv e₂ ⊤).symm 1),
   by
     have h := (sectionsEquivOfTriv_mul_apply e₁ e₂
       ((AnalyticFrame.sectionsEquivOfTriv e₂ ⊤).symm 1)).symm
     rwa [LinearEquiv.apply_symm_apply] at h,
   by
     have h := (sectionsEquivOfTriv_mul_apply e₂ e₁
       ((AnalyticFrame.sectionsEquivOfTriv e₁ ⊤).symm 1)).symm
     rwa [LinearEquiv.apply_symm_apply] at h⟩

theorem sectionsEquivOfTriv_cocycle {Y : Scheme.{0}} {L : InvertibleSheaf Y}
    (e₁ e₂ : L ≅ InvertibleSheaf.trivial Y) (x : Γ(L.obj, ⊤)) :
    AnalyticFrame.sectionsEquivOfTriv e₂ ⊤ x =
      (trivCocycle e₁ e₂ : Γ(Y, ⊤)) * AnalyticFrame.sectionsEquivOfTriv e₁ ⊤ x :=
  sectionsEquivOfTriv_mul_apply e₁ e₂ x

/-- Pullback of `FormalTateHodgeTriv` along a morphism `p : X₁ ⟶ X₂` and lift `ι₁ ≫ p = D.ι`. -/
def pullbackFormalTateTriv {X₁ X₂ : Scheme.{0}} {ω₂ : InvertibleSheaf X₂}
    {T : Type} [CommRing T] {I : Ideal T}
    (p : X₁ ⟶ X₂) (D : FormalTateHodgeTriv ω₂ T I)
    (ι₁ : (formalPuncturedSpec T I).toScheme ⟶ X₁) (hι : ι₁ ≫ p = D.ι) :
    FormalTateHodgeTriv ((InvertibleSheaf.pullback p).obj ω₂) T I where
  ι := ι₁
  triv := (InvertibleSheaf.pullbackComp ι₁ p).app ω₂ ≪≫
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω₂) hι) ≪≫ D.triv

/-- Pushes forward a `FormalTateHodgeTriv` from `(pullback p).obj ω₂` to `ω₂`. -/
def ofPullbackFormalTateTriv {X₁ X₂ : Scheme.{0}} {ω₂ : InvertibleSheaf X₂}
    {T : Type} [CommRing T] {I : Ideal T}
    (p : X₁ ⟶ X₂) (D : FormalTateHodgeTriv ((InvertibleSheaf.pullback p).obj ω₂) T I) :
    FormalTateHodgeTriv ω₂ T I where
  ι := D.ι ≫ p
  triv := (InvertibleSheaf.pullbackComp D.ι p).symm.app ω₂ ≪≫ D.triv

/-- Transports `FormalTateHodgeTriv` across an isomorphism of underlying `X.Modules`. -/
def transportObjIsoFormalTateTriv {X : Scheme.{0}} {ω₁ ω₂ : InvertibleSheaf X}
    {T : Type} [CommRing T] {I : Ideal T}
    (D : FormalTateHodgeTriv ω₁ T I) (ψ : ω₁.obj ≅ ω₂.obj) :
    FormalTateHodgeTriv ω₂ T I :=
  D.transport (Iso.mk (ObjectProperty.homMk ψ.hom) (ObjectProperty.homMk ψ.inv)
    (ObjectProperty.hom_ext _ ψ.hom_inv_id) (ObjectProperty.hom_ext _ ψ.inv_hom_id))

end TrivBridge

section FactorBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Composite factor projection from `levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩` to
`(U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).U_ab.toScheme`. -/
def factorToUnramifiedAbelian (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme ⟶
      (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).U_ab.toScheme :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  levelCoverTrueSubOpenProj U 𝔫 o q ≫ H_lin.factorToAugOpen o q j ≫
    finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j)

/-- Factor-pullback identification between `rmHodgeLine (U.G.X c_j)` and `H.ω` restricted to
`levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩`. -/
theorem factorHodgeLineIso (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    Nonempty (((InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
        (rmHodgeLine (U.G.X c_j))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj) := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  have h_fac : factorToUnramifiedAbelian U 𝔫 H_lin o q j =
      levelCoverTrueSubOpenProj U 𝔫 o q ≫ H_lin.factorToAugOpen o q j ≫
        finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j) := rfl
  have hfin : (InvertibleSheaf.pullback
      (finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).obj
        (rmHodgeLine (U.G.X c_j)) =
      augMinCompactHodgeOpen (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j) := rfl
  have h1 :
      (InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
          (rmHodgeLine (U.G.X c_j)) ≅
        (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).obj
          ((InvertibleSheaf.pullback (H_lin.factorToAugOpen o q j)).obj
            (augMinCompactHodgeOpen (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))) :=
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (rmHodgeLine (U.G.X c_j))) h_fac) ≪≫
    (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpenProj U 𝔫 o q)
      (H_lin.factorToAugOpen o q j ≫
        finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).symm.app _ ≪≫
    (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).mapIso
      (((InvertibleSheaf.pullbackComp (H_lin.factorToAugOpen o q j)
        (finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).symm.app
        (rmHodgeLine (U.G.X c_j))) ≪≫ eqToIso (congrArg
          (InvertibleSheaf.pullback (H_lin.factorToAugOpen o q j)).obj hfin))
  obtain ⟨ψ⟩ := H_lin.factorHodgeIso o q j
  have hψ :
      (InvertibleSheaf.pullback (H_lin.factorToAugOpen o q j)).obj
          (augMinCompactHodgeOpen (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j)) ≅
        (InvertibleSheaf.pullback (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).obj H_lin.ω_glob :=
    Iso.mk (ObjectProperty.homMk ψ.hom) (ObjectProperty.homMk ψ.inv)
      (ObjectProperty.hom_ext _ ψ.hom_inv_id) (ObjectProperty.hom_ext _ ψ.inv_hom_id)
  have h2 := (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).mapIso hψ
  have hres : levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι =
      (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ levelCoverTrueOpenProj U 𝔫 :=
    Scheme.Hom.resLE_comp_ι _ _
  have h3 :
      (InvertibleSheaf.pullback (levelCoverTrueSubOpenProj U 𝔫 o q)).obj
          ((InvertibleSheaf.pullback (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).obj H_lin.ω_glob) ≅
        (InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
          ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) :=
    (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpenProj U 𝔫 o q)
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι).app H_lin.ω_glob ≪≫
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H_lin.ω_glob) hres) ≪≫
    (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
      (levelCoverTrueOpenProj U 𝔫)).symm.app H_lin.ω_glob
  exact ⟨((ObjectProperty.ι _).mapIso (h1 ≪≫ h2 ≪≫ h3))⟩

/-- Transports a `TateFormalHodgeTriv (rmHodgeLine (U.G.X c_j)) T I` on the unramified RM family
across a factor lift `ι_sub` to `FormalTateHodgeTriv H.ω T I` on `levelCoverTrue U 𝔫`. -/
def formalTateHodgeTriv_trueCover_of_factor (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (m : ℕ) (hm : 0 < m)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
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
      (Classical.choice (factorHodgeLineIso U 𝔫 H_lin o q j)))

theorem formalTateHodgeTriv_trueCover_of_factor_ι (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (m : ℕ) (hm : 0 < m)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {T : Type} [CommRing T] {I : Ideal T}
    (D_X : TateFormalHodgeTriv (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) T I)
    (ι_sub : (formalPuncturedSpec T I).toScheme ⟶ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme)
    (hι : ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q j = D_X.ι) :
    (formalTateHodgeTriv_trueCover_of_factor hg U 𝔫 Q H_lin m hm o q j D_X ι_sub hι).ι =
      ι_sub ≫ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι := rfl

/-- Direct Option-C existence of `FormalTateHodgeTriv H.ω T I` on `levelCoverTrue U 𝔫`
from an unramified-curve `RMThetaChartCtx` + P5 unit witness over a factor lift `ι_sub`. -/
theorem exists_formalTateHodgeTriv_trueCover_of_unramified_thetaChart
    (hg : 2 ≤ Module.finrank ℚ F) (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫)) (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (m : ℕ) (hm : 0 < m) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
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
    ∃ D : FormalTateHodgeTriv
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q H_lin.ω_glob H_lin.lin_glob m hm).ω
        (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr) (FormalRingQ0Lat.augIdeal O_unr),
      D.ι = ι_sub ≫ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι := by
  obtain ⟨D_X, hι_X, -⟩ := exists_tateFormalHodgeTriv_of_unramified_thetaChart hg U
    (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) ϖ hϖ hL_pos ctx compat compat_unr Ych i₃ hunit₃
  exact ⟨formalTateHodgeTriv_trueCover_of_factor hg U 𝔫 Q H_lin m hm o q j D_X ι_sub hι_X.symm, rfl⟩

/-- Per-cusp Option-C formal Tate trivialisation payload on `levelCoverTrue U 𝔫` over `OC`. -/
structure OptionCCuspTrivData (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) : Type 2 where
  o : OrbitIndex 𝔫
  q : OrbitQ 𝔫
  j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫
  [instIntUnr : AlgebraicGeometry.IsIntegral
    (unramifiedCurve U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))]
  [instFinIdx : (OC.chart c).U.FiniteIndex]
  hL_pos : ∃ ν ∈ (OC.chart c).L, NumberField.IsTotallyPositive ν
  ϖ : (levelCoverTrue U 𝔫).E.O'
  hϖ : Irreducible ϖ
  ι_sub : (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
    (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme
  hι_over : (ι_sub ≫ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι) ≫
      (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
    (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
      Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'))
  ctx : RMThetaChartCtx (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
    (ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q j)
  compat : RMThetaQExpCompat (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) ctx
  compat_unr : RMThetaUnrQExpCompat U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) ctx compat
  Ych : AffineCuspChart (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) ctx compat
  i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
    (U.G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
    (U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) *
      U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) * 1)
  hunit₃ : (⟨specialFiberPointOfDVR (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL
      (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL (levelCoverTrue U 𝔫).E.O' ϖ hϖ,
      specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme) ∈
    (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.basicOpen
      (puncturedFun (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') (compat.h_T i₃))

/-- **Assembles `TrueFormalTateTrivInput U 𝔫 pkgHT OC`** unconditionally from Option-C
per-cusp data (`OptionCCuspTrivData`). -/
def mkTrueFormalTateTrivInput_of_optionC {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (data : ∀ c : CuspPUnramFin p 𝔫, OptionCCuspTrivData hg U 𝔫 H_lin OC c) :
    TrueFormalTateTrivInput U 𝔫 pkgHT OC :=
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
    exists_formalTateHodgeTriv_trueCover_of_unramified_thetaChart hg U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin pkgHT.m pkgHT.hm (data c).o (data c).q (data c).j (data c).ϖ (data c).hϖ
      (data c).hL_pos (data c).ι_sub (data c).ctx (data c).compat (data c).compat_unr
      (data c).Ych (data c).i₃ (data c).hunit₃
  { trivHodge := fun c ↦ Classical.choose (hEx c)
    instNoethT := fun c ↦ let _ := (data c).instFinIdx
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg (hL_ne c) (levelCoverTrue U 𝔫).E.O'
    instICT := fun _ ↦ isIntegrallyClosed_formalRingQ0Lat_of_dvr
    hcodim := fun c x hx ↦ let _ := (data c).instFinIdx
      two_le_coheight_formalRingQ0Lat_augIdeal hg (hL_ne c) x (by
        change ¬ ¬ (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O' ≤ x.asIdeal) at hx
        exact not_not.mp hx)
    hι_over := fun c ↦ by rw [Classical.choose_spec (hEx c)]; exact (data c).hι_over }

end FactorBridge
