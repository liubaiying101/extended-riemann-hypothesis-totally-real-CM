module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelBoundaryBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.FrontierDischarge
import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermLiftFromInput
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SillimanAssembly

/-!
# Constant-Term Lifting and `SillimanPillar` from `Design2NormModelContract`

Combines `HodgeThetaBaseO.mkS7CommonKeyFormulaPkg`, `LevelBoundaryBridge`, and `FrontierDischarge`:
1. `routeCppConstTermLift_ge2_of_design2Contract` & `sillimanPillar_of_design2Contract`:
   establishes `g ≥ 2` odd-weight constant-term lifting and `Lib.BrumerStark.SillimanPillar`
   directly from `Design2NormModelContract` without assuming `CharZeroHodgeKeyProp`.
2. `nonempty_s7DirectRouteCppFrontier_of_upstream_noKey`,
   `routeCppConstTermLift_ge2_of_upstream_noKey`, and
   `sillimanPillar_of_upstream_noKey`: removes the `CharZeroHodgeKeyProp` hypothesis from
   `FrontierDischarge` via `HodgeThetaBaseO.mkS7CommonKeyFormulaPkg`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section Design2ContractDischarge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **`g ≥ 2` Odd-Weight Constant-Term Lifting Theorem (fixed `(F, P, 𝔫)` fullness):**
discharges the `g ≥ 2` odd-weight constant-term lifting seam directly from
`Design2NormModelContract` and `IntegralLatticeFull P k 𝔫` for `k ≥ 2`. -/
theorem routeCppConstTermLift_ge2_of_design2Contract_of_full {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hLat : ∀ k : ℤ, 2 ≤ k → IntegralLatticeFull P k 𝔫)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (C : Design2NormModelContract P p 𝔫 hg)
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
            constTermMap P p k 𝔫 f = φ ∘ v :=
  routeCppConstTermLift_of_s7GeomInput P 𝔫 (C.toS7GeomInputOfFull hLat T hsqf) R ψ₀

/-- **`g ≥ 2` Odd-Weight Constant-Term Lifting Theorem (ZERO `CharZeroHodgeKeyProp`):**
discharges the `g ≥ 2` odd-weight constant-term lifting seam directly from
`Design2NormModelContract` and `hLat : IntegralLatticeFullProp`. -/
theorem routeCppConstTermLift_ge2_of_design2Contract {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (C : Design2NormModelContract P p 𝔫 hg)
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
            constTermMap P p k 𝔫 f = φ ∘ v :=
  routeCppConstTermLift_ge2_of_design2Contract_of_full hg P 𝔫 (fun k hk ↦ (hLat F P k hk 𝔫).1)
    T hsqf C R ψ₀

/-- **Full `SillimanPillar` Discharge from `Design2NormModelContract` (ZERO `CharZeroHodgeKeyProp`):**
combines `IntegralLatticeFullProp`, `RouteCppHasseLiftProp`, `DyadicPowerTwoProp`, rank-1 `F = ℚ`
constant-term lifting, and `Design2NormModelContract` to discharge `Lib.BrumerStark.SillimanPillar`. -/
theorem sillimanPillar_of_design2Contract
    (hLat : IntegralLatticeFullProp)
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
    (hContract : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F), Nonempty (Design2NormModelContract P p 𝔫 hg)) :
    Lib.BrumerStark.SillimanPillar := by
  have hge2 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
      PrimeToPSquarefreeProp F p 𝔫 → 1 < Module.finrank ℚ F → Nonempty (S7GeomInput p F P 𝔫) := by
    intro p _ F _ _ _ P 𝔫 hsqf hgt1
    obtain ⟨C⟩ := hContract p P 𝔫 hgt1
    exact ⟨C.toS7GeomInput hLat (hT p P 𝔫) hsqf⟩
  exact sillimanPillar_of_routeCpp_seams hLat hHasse
    (routeCppConstTermLiftProp_of_geomInput_and_rankOne hge2 hrank1) hPow

end Design2ContractDischarge

section UpstreamNoKeyDischarge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Upgrades `nonempty_s7DirectRouteCppFrontier_of_upstream` by eliminating
`Rationality.CharZeroHodgeKeyProp` unconditionally via Piece A's `mkS7CommonKeyFormulaPkg`. -/
theorem nonempty_s7DirectRouteCppFrontier_of_upstream_noKey {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {m_aux : ℕ} [NeZero m_aux] {hpm_aux : ¬ p ∣ m_aux}
    (setup : S7CommonUnramifiedSetup P p m_aux hpm_aux)
    (an : S7UpstreamAnalyticContract P 𝔫 setup (mkS7CommonKeyFormulaPkg hg setup.G))
    (cusp : S7UpstreamCuspContract P 𝔫 setup (mkS7CommonKeyFormulaPkg hg setup.G) an.KD) :
    Nonempty (S7DirectRouteCppFrontier p F P 𝔫 hg) := by
  let keyPkg := mkS7CommonKeyFormulaPkg hg setup.G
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

/-- Upgrades `routeCppConstTermLift_ge2_of_upstream` by eliminating `CharZeroHodgeKeyProp`
unconditionally via Piece A's `mkS7CommonKeyFormulaPkg`. -/
theorem routeCppConstTermLift_ge2_of_upstream_noKey {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {m_aux : ℕ} [NeZero m_aux] {hpm_aux : ¬ p ∣ m_aux}
    (setup : S7CommonUnramifiedSetup P p m_aux hpm_aux)
    (an : S7UpstreamAnalyticContract P 𝔫 setup (mkS7CommonKeyFormulaPkg hg setup.G))
    (cusp : S7UpstreamCuspContract P 𝔫 setup (mkS7CommonKeyFormulaPkg hg setup.G) an.KD)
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
  obtain ⟨Fr⟩ := nonempty_s7DirectRouteCppFrontier_of_upstream_noKey hg hLat P 𝔫 T hsqf setup an cusp
  exact routeCppConstTermLift_ge2_of_directFrontier hg P 𝔫 Fr R ψ₀

/-- Upgrades `sillimanPillar_of_upstream_contracts` by eliminating `CharZeroHodgeKeyProp`
unconditionally via Piece A's `mkS7CommonKeyFormulaPkg`. -/
theorem sillimanPillar_of_upstream_noKey
    (hLat : IntegralLatticeFullProp)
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
          (an : S7UpstreamAnalyticContract P 𝔫 setup (mkS7CommonKeyFormulaPkg hg setup.G)),
          S7UpstreamCuspContract P 𝔫 setup (mkS7CommonKeyFormulaPkg hg setup.G) an.KD)) :
    Lib.BrumerStark.SillimanPillar := by
  have hge2 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
      PrimeToPSquarefreeProp F p 𝔫 → 1 < Module.finrank ℚ F → Nonempty (S7GeomInput p F P 𝔫) := by
    intro p _ F _ _ _ P 𝔫 hsqf hgt1
    obtain ⟨m_aux, _, hpm_aux, ⟨⟨setup, an, cusp⟩⟩⟩ := hUpstream p P 𝔫 hgt1
    obtain ⟨Fr⟩ := nonempty_s7DirectRouteCppFrontier_of_upstream_noKey hgt1 hLat P 𝔫 (hT p P 𝔫)
      hsqf setup an cusp
    exact ⟨s7GeomInput_of_directFrontier Fr⟩
  exact sillimanPillar_of_routeCpp_seams hLat hHasse
    (routeCppConstTermLiftProp_of_geomInput_and_rankOne hge2 hrank1) hPow

end UpstreamNoKeyDischarge

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
