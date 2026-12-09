module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrameInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticHoloSpec
public import Lib.HilbertModularForms.Silliman.ConstTerm.DirectAnalyticBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelCuspSplit
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitExactK1Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitHodgeSheafO
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SillimanAssembly
import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticBdryCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermLiftFromInput

/-!
# End-to-End Frontier Construction from Minimal Analytic and Cusp Hypotheses

Packages the minimal analytic and cusp hypotheses:
- `S7UpstreamAnalyticContract`: `OrbitExactK1Data` (killing `ζ_{p^e}` when `p ∣ 𝔫`),
  per-orbit `OrbitBorelGroup`-linearization `hlin`, rank `m > 0`, and `S7OLevelAnalyticFrameInput`;
- `S7UpstreamCuspContract`: boundary codimension-2 `hcodim`, `G_dia`-invariant cusp sections `sec`,
  `O_unr`-level cusp map `S7CuspMapOInput`, and `S7OLevelCuspChartInput`;
- `Rationality.CharZeroHodgeKeyProp`;

and proves:
1. `s7DirectRouteCppFrontier_of_oLevel` (generic on `D : S7OLevelBoundaryData`);
2. `nonempty_s7DirectRouteCppFrontier_of_upstream`;
3. `routeCppConstTermLift_ge2_of_upstream`;
4. `sillimanPillar_of_upstream_contracts` (constructing `Lib.BrumerStark.SillimanPillar`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section UpstreamContracts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Minimal `rc-s3-m3a` analytic + `O_unr`-Hodge-linearization contract on top of
`(setup, keyPkg)`. -/
structure S7UpstreamAnalyticContract {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm_aux : ¬ p ∣ m_aux} (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (setup : S7CommonUnramifiedSetup P p m_aux hpm_aux)
    (keyPkg : S7CommonKeyFormulaPkg setup.G) : Type 2 where
  KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data setup.G 𝔫 (orbitBaseClass 𝔫 o)
  hlin : ∀ o : OrbitIndex 𝔫,
    SheafLinearization
      (restrictAction (orbitBorelAct setup.G 𝔫 (orbitBaseClass 𝔫 o) (KD o))
        (isInvariant_orbitGaloisAbelianOpen setup.G 𝔫 o (KD o)))
      (orbitGaloisHodgeOpen setup.G 𝔫 (orbitBaseClass 𝔫 o) (1, 1)).obj
  m : ℕ
  hm : 0 < m
  frame :
    let L := mkS7LevelCoverInputOfGlobalCover setup 𝔫 (mkExactMuNGlobalCover setup.G 𝔫 KD)
    let Q := (mkS7QuotientProjPowModel L keyPkg.commonExp_pos).toQuot
    ∀ D : S7OLevelBoundaryData P L Q, S7OLevelAnalyticFrameInput D

/-- Builds `S7UpstreamAnalyticContract` from per-orbit `OrbitExactK1Input` wrappers
(`RMOrbitQExpDescent.exactK1IntermediateField`). -/
def S7UpstreamAnalyticContract.ofExactK1Input {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm_aux : ¬ p ∣ m_aux} {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {setup : S7CommonUnramifiedSetup P p m_aux hpm_aux}
    {keyPkg : S7CommonKeyFormulaPkg setup.G}
    (exactK1 : ∀ o : OrbitIndex 𝔫, OrbitExactK1Input setup.G 𝔫 (orbitBaseClass 𝔫 o))
    (hlin : ∀ o : OrbitIndex 𝔫,
      SheafLinearization
        (restrictAction (orbitBorelAct setup.G 𝔫 (orbitBaseClass 𝔫 o) (exactK1 o).toOrbitExactK1Data)
          (isInvariant_orbitGaloisAbelianOpen setup.G 𝔫 o (exactK1 o).toOrbitExactK1Data))
        (orbitGaloisHodgeOpen setup.G 𝔫 (orbitBaseClass 𝔫 o) (1, 1)).obj)
    (m : ℕ) (hm : 0 < m)
    (frame :
      let L := mkS7LevelCoverInputOfGlobalCover setup 𝔫
        (mkExactMuNGlobalCover setup.G 𝔫 fun o ↦ (exactK1 o).toOrbitExactK1Data)
      let Q := (mkS7QuotientProjPowModel L keyPkg.commonExp_pos).toQuot
      ∀ D : S7OLevelBoundaryData P L Q, S7OLevelAnalyticFrameInput D) :
    S7UpstreamAnalyticContract P 𝔫 setup keyPkg where
  KD o := (exactK1 o).toOrbitExactK1Data
  hlin := hlin
  m := m
  hm := hm
  frame := frame

/-- Minimal `rc-s2-cusp` geometric + formal cusp-chart contract on `(setup, keyPkg, KD)`. -/
structure S7UpstreamCuspContract {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm_aux : ¬ p ∣ m_aux} (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (setup : S7CommonUnramifiedSetup P p m_aux hpm_aux)
    (keyPkg : S7CommonKeyFormulaPkg setup.G)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data setup.G 𝔫 (orbitBaseClass 𝔫 o)) : Type 2 where
  hcodim : ∀ o : OrbitIndex 𝔫,
    ∀ y ∉ orbitGaloisAbelianOpen setup.G 𝔫 (orbitBaseClass 𝔫 o), 2 ≤ Order.coheight y
  sec :
    let L := mkS7LevelCoverInputOfGlobalCover setup 𝔫 (mkExactMuNGlobalCover setup.G 𝔫 KD)
    CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY')
  hsec_over :
    let L := mkS7LevelCoverInputOfGlobalCover setup 𝔫 (mkExactMuNGlobalCover setup.G 𝔫 KD)
    let Q := (mkS7QuotientProjPowModel L keyPkg.commonExp_pos).toQuot
    ∀ c, sec c ≫ Q.sBase = 𝟙 (Spec (.of L.E.O'))
  hsec_dia :
    ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
        sec ⟨mkAdelicCusp 𝔫 g, hg⟩
  cuspMap :
    let L := mkS7LevelCoverInputOfGlobalCover setup 𝔫 (mkExactMuNGlobalCover setup.G 𝔫 KD)
    let Q := (mkS7QuotientProjPowModel L keyPkg.commonExp_pos).toQuot
    ∀ hodge : S7HodgeSheafOData L Q,
      S7CuspMapOInput (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia) hodge
  hCharts :
    let L := mkS7LevelCoverInputOfGlobalCover setup 𝔫 (mkExactMuNGlobalCover setup.G 𝔫 KD)
    let Q := (mkS7QuotientProjPowModel L keyPkg.commonExp_pos).toQuot
    ∀ (hodge : S7HodgeSheafOData L Q)
      (cm : S7CuspMapOInput (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia) hodge)
      (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
        0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
      (r : Fin hodge.m) (y : ↥(quotient L.σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (sec c).base →
        Nonempty (S7OLevelCuspChartInput
          ({ sec := sec
             hsec_over := hsec_over
             hsec_dia := hsec_dia
             hodge := hodge
             cuspMap := cm } : S7OLevelBoundaryData P L Q) hpos r y)

end UpstreamContracts

section Discharge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Assembles `S7DirectRouteCppFrontier` generically from `S7OLevelBoundaryData` and
`S7OLevelAnalyticFrameInput` (parameterized cleanly on `D`, Design 2 ready). -/
def s7DirectRouteCppFrontier_of_oLevel {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {m_aux : ℕ} [NeZero m_aux] {hpm_aux : ¬ p ∣ m_aux}
    (setup : S7CommonUnramifiedSetup P p m_aux hpm_aux)
    (keyPkg : S7CommonKeyFormulaPkg setup.G)
    (levelCover : S7LevelCoverInput p F 𝔫)
    (D : S7OLevelBoundaryData P levelCover
      (mkS7QuotientProjPowModel levelCover keyPkg.commonExp_pos).toQuot)
    (F_an : S7OLevelAnalyticFrameInput D)
    (hcuspSplit : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
      (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
        0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
      (r : Fin D.hodge.m),
      let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
      ∀ y : B.Y, y ∈ Set.range B.iBdry.base → B.CuspSplit r y) :
    S7DirectRouteCppFrontier p F P 𝔫 hg where
  hLat := hLat
  m_aux := m_aux
  hpm_aux := hpm_aux
  setup := setup
  keyPkg := keyPkg
  levelCover := levelCover
  bdryData := D.toQuotientBoundarySheafData
  uNorm := uNormOfFrame F_an
  huNorm_K1 := fun _ _ _ _ _ _ _ _ _ g w hw ↦ uNormOfFrame_K1 F_an _ _ _ g w hw
  huNorm_borel := fun _ _ _ _ _ _ _ _ _ g b hb ↦ uNormOfFrame_borel F_an _ _ _ g b hb
  huNorm_dia := fun _ _ _ _ _ _ _ _ _ 𝔞 g ↦ uNormOfFrame_dia F_an _ _ _ 𝔞 g
  qExpSec := qExpSecOfFrame F_an
  holoSpec := holoSpec_of_oLevelFrame hg P D F_an T hsqf
  cuspSplit := hcuspSplit

/-- Discharges `Nonempty (S7DirectRouteCppFrontier p F P 𝔫 hg)` from the upstream contracts
(`CharZeroHodgeKeyProp`, `S7UpstreamAnalyticContract`, `S7UpstreamCuspContract`). -/
theorem nonempty_s7DirectRouteCppFrontier_of_upstream {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
    (hKey : Rationality.CharZeroHodgeKeyProp) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {m_aux : ℕ} [NeZero m_aux] {hpm_aux : ¬ p ∣ m_aux}
    (setup : S7CommonUnramifiedSetup P p m_aux hpm_aux)
    (an : S7UpstreamAnalyticContract P 𝔫 setup (s7CommonKeyFormulaPkg_of_hodgeKey hg setup.G hKey))
    (cusp : S7UpstreamCuspContract P 𝔫 setup
      (s7CommonKeyFormulaPkg_of_hodgeKey hg setup.G hKey) an.KD) :
    Nonempty (S7DirectRouteCppFrontier p F P 𝔫 hg) := by
  let keyPkg := s7CommonKeyFormulaPkg_of_hodgeKey hg setup.G hKey
  let L := mkS7LevelCoverInputOfGlobalCover setup 𝔫 (mkExactMuNGlobalCover setup.G 𝔫 an.KD)
  let Q := (mkS7QuotientProjPowModel L keyPkg.commonExp_pos).toQuot
  let hodge : S7HodgeSheafOData L Q :=
    mkS7HodgeSheafOData setup 𝔫 an.KD Q cusp.hcodim an.hlin an.m an.hm
  let cm := cusp.cuspMap hodge
  let D : S7OLevelBoundaryData P L Q :=
    { sec := cusp.sec
      hsec_over := cusp.hsec_over
      hsec_dia := cusp.hsec_dia
      hodge := hodge
      cuspMap := cm }
  exact ⟨s7DirectRouteCppFrontier_of_oLevel hg hLat T hsqf setup keyPkg L D (an.frame D)
    fun R _ _ _ _ _ _ hpos r y' hy' ↦
      cuspSplit_of_oLevel_charts D (cusp.hCharts hodge cm) R hpos r y' hy'⟩

/-- Discharges the `g ≥ 2` odd-weight constant-term lift directly from the upstream contracts. -/
theorem routeCppConstTermLift_ge2_of_upstream {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
    (hKey : Rationality.CharZeroHodgeKeyProp) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {m_aux : ℕ} [NeZero m_aux] {hpm_aux : ¬ p ∣ m_aux}
    (setup : S7CommonUnramifiedSetup P p m_aux hpm_aux)
    (an : S7UpstreamAnalyticContract P 𝔫 setup (s7CommonKeyFormulaPkg_of_hodgeKey hg setup.G hKey))
    (cusp : S7UpstreamCuspContract P 𝔫 setup
      (s7CommonKeyFormulaPkg_of_hodgeKey hg setup.G hKey) an.KD)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
        ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
        ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v := by
  obtain ⟨Fr⟩ := nonempty_s7DirectRouteCppFrontier_of_upstream hg hLat hKey P 𝔫 T hsqf setup an cusp
  exact routeCppConstTermLift_ge2_of_directFrontier hg P 𝔫 Fr R ψ₀

/-- **Full `SillimanPillar` Discharge from Upstream Contracts:** combines `IntegralLatticeFullProp`,
`Rationality.CharZeroHodgeKeyProp`, `RouteCppHasseLiftProp`, `DyadicPowerTwoProp`, rank-1 `F = ℚ`
constant-term lifting, and the `S7` upstream contracts (`S7UpstreamAnalyticContract` +
`S7UpstreamCuspContract`) to discharge `Lib.BrumerStark.SillimanPillar`. -/
theorem sillimanPillar_of_upstream_contracts
    (hLat : IntegralLatticeFullProp)
    (hKey : Rationality.CharZeroHodgeKeyProp)
    (hHasse : RouteCppHasseLiftProp)
    (hPow : Lib.BrumerStark.DyadicPowerTwoProp)
    (hT : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
      S7AutCTransportInput p F P 𝔫)
    (hrank1 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
      (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ),
      Module.finrank ℚ F = 1 →
      ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
        IsAdmissibleWeight p k 𝔫 R →
        let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
          ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
        ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
          ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
            ∀ (φ : R →+* ℂ) (f : AdelicFn F),
              f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
              qExp P k f = QExpansion.map φ G_k →
              constTermMap P p k 𝔫 f = φ ∘ v)
    (hUpstream : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F),
      ∃ (m_aux : ℕ) (_ : NeZero m_aux) (hpm_aux : ¬ p ∣ m_aux),
        Nonempty (Σ (setup : S7CommonUnramifiedSetup P p m_aux hpm_aux)
          (an : S7UpstreamAnalyticContract P 𝔫 setup (s7CommonKeyFormulaPkg_of_hodgeKey hg setup.G hKey)),
          S7UpstreamCuspContract P 𝔫 setup (s7CommonKeyFormulaPkg_of_hodgeKey hg setup.G hKey) an.KD)) :
    Lib.BrumerStark.SillimanPillar := by
  have hge2 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
      PrimeToPSquarefreeProp F p 𝔫 → 1 < Module.finrank ℚ F → Nonempty (S7GeomInput p F P 𝔫) := by
    intro p _ F _ _ _ P 𝔫 hsqf hgt1
    have hg : 2 ≤ Module.finrank ℚ F := hgt1
    obtain ⟨m_aux, _, hpm_aux, ⟨⟨setup, an, cusp⟩⟩⟩ := hUpstream p P 𝔫 hg
    obtain ⟨Fr⟩ := nonempty_s7DirectRouteCppFrontier_of_upstream hg hLat hKey P 𝔫 (hT p P 𝔫)
      hsqf setup an cusp
    exact ⟨s7GeomInput_of_directFrontier Fr⟩
  exact sillimanPillar_of_routeCpp_seams hLat hHasse
    (routeCppConstTermLiftProp_of_geomInput_and_rankOne hge2 hrank1) hPow

end Discharge

end Lib.HilbertModularForms.Silliman.ConstTerm
