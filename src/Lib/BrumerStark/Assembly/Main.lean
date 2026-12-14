module

public import Lib.BrumerStark.Assembly.CoreAndSelmerAdapter
public import Lib.BrumerStark.Assembly.DyadicMain
public import Lib.BrumerStark.Assembly.OddMain
public import Lib.BrumerStark.Assembly.Pillars
public import Lib.BrumerStark.DyadicEq.Main
public import Lib.BrumerStark.DyadicRW.DatumInstance
public import Lib.BrumerStark.DyadicRibet.Main
public import Lib.BrumerStark.GroupRingForms.Main
import Lib.BrumerStark.DyadicEq.InertiaGrowth
import Lib.BrumerStark.DyadicEq.LiftAnnihilation
import Lib.BrumerStark.DyadicRibet.Cor72Glue
import Lib.BrumerStark.DyadicRibet.Theorem71

/-!
# End-to-End Brumer–Stark Assembly from the Silliman and Galois Pillars

Combines the odd-prime and dyadic Brumer–Stark assemblies with `SillimanPillar` and `GaloisPillar`
to prove both the odd-prime and dyadic Brumer–Stark targets unconditionally from
`SillimanPillar ∧ GaloisPillar`:

* `oddTarget_of_pillars : SillimanPillar → GaloisPillar → OddTarget`
  (re-exported from `Assembly/OddMain.lean`; exact proposition of
  the strong Brumer–Stark Fitting-ideal theorem (Dasgupta–Kakde 2023, Thm 1.3, eq. (6)), Dasgupta–Kakde (2023), Thm 1.3, eq. (6)).
* `dyadicTargetOneSubConj_of_pillars : SillimanPillar → GaloisPillar → DyadicTargetOneSubConj`
  (abstract `(1 - c)(τ - 1)`-form of the dyadic target, Dasgupta–Kakde–Silliman–Wang).
* `dyadicTarget_of_pillars : SillimanPillar → GaloisPillar → DyadicTarget`
  (specialized `(1 - c)(τ - 1)`-form used by `Lib.BrumerStark.DyadicBound`).
* `dyadicTargetCycChar_of_pillars : SillimanPillar → GaloisPillar → DyadicTargetCycChar`
  (cyclotomic-character congruence `κ(g) ≡ 1 (mod 2^{k₁})` form via `dyadicInertiaGrowth`).
* `brumerStark_phase1_main : SillimanPillar → GaloisPillar → OddTarget ∧ DyadicTarget`.
* `brumerStark_phase1_full : SillimanPillar → GaloisPillar →
    OddTarget ∧ DyadicTargetOneSubConj ∧ DyadicTarget ∧ DyadicTargetCycChar`.

Every theorem here depends strictly on Lean's standard axioms; every theorem depends strictly on Lean's three
standard axioms `{propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

namespace Lib.BrumerStark

/-- **Contract `#4-odd` from `SillimanPillar`** (`T-GRF` W3 / `M5b-upper`, DK Thm 8.23). -/
theorem eisensteinCongruence_of_pillars (hSill : SillimanPillar) : EisensteinCongruenceProp :=
  (grfTrack hSill).1

/-- **Contract `#4₂` from `SillimanPillar`** (`T-GRF` W3 / `M5b-upper`, BS2 Thm 5.3). -/
theorem dyadicCongruence_of_pillars (hSill : SillimanPillar) : DyadicCongruenceProp :=
  (grfTrack hSill).2

/-- **Dyadic Fitting inclusion on `R_hi` over `C` from the two Phase II pillars.** -/
theorem dyadicFittingHiFor_of_pillars (C : BaseFieldClass)
    (hSill : SillimanPillarFor C) (hGal : GaloisPillarFor C) :
    DyadicFittingHiFor C :=
  DyadicRibet.dyadicRibetTrackFor C
    DyadicRW.ritterWeiss₂
    DyadicRibet.indistinguishableRibet
    (dyadicGaloisRepFor_of_pillars C hSill hGal)

/-- **Dyadic Fitting inclusion on `R_hi` from the two Phase II pillars** (BS2 Cor. 7.2 / (4.2)):
combines `T-DYC` (`DyadicRW.ritterWeiss₂`), `T-DRIB` (`DyadicRibet.indistinguishableRibet` and
`DyadicRibet.dyadicRibetTrack`), and the F3 pillar bridge (`dyadicGaloisRepProp_of_pillars`). -/
theorem dyadicFittingHi_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) :
    DyadicFittingHiProp :=
  dyadicFittingHiFor_all_iff.mp <|
    dyadicFittingHiFor_of_pillars .all
      (sillimanPillarFor_all_iff.mpr hSill) (galoisPillarFor_all_iff.mpr hGal)

/-- **Dyadic annihilation on `Cl_S^T(H)[2^∞]` over `C` from the two Phase II pillars.** -/
theorem dyadicAnnihilationFor_of_pillars (C : BaseFieldClass)
    (hSill : SillimanPillarFor C) (hGal : GaloisPillarFor C) :
    DyadicAnnihilationFor C :=
  dyadicEqualityFor C DyadicRW.ritterWeiss₂ (dyadicFittingHiFor_of_pillars C hSill hGal)

/-- **Dyadic annihilation on `Cl_S^T(H)[2^∞]` from the two Phase II pillars** (BS2 Thm 1.4 / 4.2):
combines `dyadicFittingHi_of_pillars` with `T-DYEQ` (`dyadicEquality`). -/
theorem dyadicAnnihilation_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) :
    DyadicAnnihilationProp :=
  dyadicAnnihilationFor_all_iff.mp <|
    dyadicAnnihilationFor_of_pillars .all
      (sillimanPillarFor_all_iff.mpr hSill) (galoisPillarFor_all_iff.mpr hGal)

/-- **Abstract dyadic target (`DyadicTargetOneSubConjFor C`) from the two Phase II pillars.** -/
theorem dyadicTargetOneSubConjFor_of_pillars (C : BaseFieldClass)
    (hSill : SillimanPillarFor C) (hGal : GaloisPillarFor C) :
    DyadicTargetOneSubConjFor C :=
  dyadicTargetOneSubConjFor_of_trackProps C
    (dyadicEqualityFor C)
    (DyadicRibet.dyadicRibetTrackFor C)
    DyadicRW.ritterWeiss₂
    DyadicRibet.indistinguishableRibet
    (dyadicGaloisRepFor_of_pillars C hSill hGal)
    condOneOfDeligneRibet
    lValueBridge

/-- **Abstract dyadic target (`DyadicTargetOneSubConj`) from the two Phase II pillars**:
BS2 Thm 1.4 / (0.2) in the abstract `(1 - c)(τ - 1)`-form on `Cl(𝓞_H[1/2])`. -/
theorem dyadicTargetOneSubConj_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) :
    DyadicTargetOneSubConj :=
  dyadicTargetOneSubConjFor_all_iff.mp <|
    dyadicTargetOneSubConjFor_of_pillars .all
      (sillimanPillarFor_all_iff.mpr hSill) (galoisPillarFor_all_iff.mpr hGal)

/-- **Milestone B3 (`DyadicTarget` from the two Phase II pillars over `.goodBase`)**: the `2-RAM`
dyadic target at the live call site `H_b = E(μ_{2^b}) / E⁺` consumed by
`Lib.BrumerStark.DyadicBound`. -/
theorem dyadicTarget_of_pillars_goodBase
    (hSill : SillimanPillarFor .goodBase) (hGal : GaloisPillarFor .goodBase) : DyadicTarget :=
  dyadicTarget_of_trackPropsFor_goodBase
    (dyadicEqualityFor .goodBase)
    (DyadicRibet.dyadicRibetTrackFor .goodBase)
    DyadicRW.ritterWeiss₂
    DyadicRibet.indistinguishableRibet
    (dyadicGaloisRepFor_of_pillars .goodBase hSill hGal)
    condOneOfDeligneRibet

/-- **Milestone B3 (`DyadicTarget` from the two Phase II pillars)**: the `2-RAM` dyadic target at
the live call site `H_b = E(μ_{2^b}) / E⁺` consumed by `Lib.BrumerStark.DyadicBound`. -/
theorem dyadicTarget_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) : DyadicTarget :=
  dyadicTarget_of_trackProps
    dyadicEquality
    DyadicRibet.dyadicRibetTrack
    DyadicRW.ritterWeiss₂
    DyadicRibet.indistinguishableRibet
    (dyadicGaloisRepProp_of_pillars hSill hGal)
    condOneOfDeligneRibet

/-- **Consumer-form dyadic target (`DyadicTargetCycChar`) from the two Phase II pillars over
`.goodBase`.** -/
theorem dyadicTargetCycChar_of_pillars_goodBase
    (hSill : SillimanPillarFor .goodBase) (hGal : GaloisPillarFor .goodBase) :
    DyadicTargetCycChar :=
  dyadicTargetCycChar_of_trackPropsFor_goodBase
    (dyadicEqualityFor .goodBase)
    (DyadicRibet.dyadicRibetTrackFor .goodBase)
    DyadicRW.ritterWeiss₂
    DyadicRibet.indistinguishableRibet
    (dyadicGaloisRepFor_of_pillars .goodBase hSill hGal)
    condOneOfDeligneRibet
    dyadicInertiaGrowth

/-- **Consumer-form dyadic target (`DyadicTargetCycChar`) from the two Phase II pillars**: replaces
the inertia hypothesis at primes above `2` with the cyclotomic-character congruence
`2^{k₁} ∣ κ(g) - 1` via `dyadicInertiaGrowth` (`InertiaGrowth₂`). -/
theorem dyadicTargetCycChar_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) :
    DyadicTargetCycChar :=
  dyadicTargetCycChar_of_trackProps
    dyadicEquality
    DyadicRibet.dyadicRibetTrack
    DyadicRW.ritterWeiss₂
    DyadicRibet.indistinguishableRibet
    (dyadicGaloisRepProp_of_pillars hSill hGal)
    condOneOfDeligneRibet
    dyadicInertiaGrowth

/-- **Milestone B4 (Phase I Main Theorem over `.goodBase`)**: `OddTargetFor .goodBase` and the
unchanged `DyadicTarget` follow from `SillimanPillarFor .goodBase` and
`GaloisPillarFor .goodBase`. -/
theorem brumerStark_phase1_main_goodBase
    (hSill : SillimanPillarFor .goodBase) (hGal : GaloisPillarFor .goodBase) :
    OddTargetFor .goodBase ∧ DyadicTarget :=
  ⟨oddTargetFor_of_pillars .goodBase hSill hGal, dyadicTarget_of_pillars_goodBase hSill hGal⟩

/-- **Milestone B4 (Full Phase I Bundle over `.goodBase`)**: packages `OddTargetFor .goodBase`,
`DyadicTargetOneSubConjFor .goodBase`, `DyadicTarget`, and `DyadicTargetCycChar`. -/
theorem brumerStark_phase1_full_goodBase
    (hSill : SillimanPillarFor .goodBase) (hGal : GaloisPillarFor .goodBase) :
    OddTargetFor .goodBase ∧ DyadicTargetOneSubConjFor .goodBase ∧
      DyadicTarget ∧ DyadicTargetCycChar :=
  ⟨oddTargetFor_of_pillars .goodBase hSill hGal,
   dyadicTargetOneSubConjFor_of_pillars .goodBase hSill hGal,
   dyadicTarget_of_pillars_goodBase hSill hGal,
   dyadicTargetCycChar_of_pillars_goodBase hSill hGal⟩

/-- **Milestone B4 (Phase I Main Theorem)**: both the odd-prime strong Brumer–Stark target
(`OddTarget`) and the `2-RAM` dyadic target (`DyadicTarget`) follow unconditionally from
`SillimanPillar` and `GaloisPillar`. -/
theorem brumerStark_phase1_main (hSill : SillimanPillar) (hGal : GaloisPillar) :
    OddTarget ∧ DyadicTarget :=
  ⟨oddTarget_of_pillars hSill hGal, dyadicTarget_of_pillars hSill hGal⟩

/-- **Milestone B4 (Full Phase I Bundle)**: packages `OddTarget`, `DyadicTargetOneSubConj`,
`DyadicTarget`, and `DyadicTargetCycChar` from `SillimanPillar` and `GaloisPillar`. -/
theorem brumerStark_phase1_full (hSill : SillimanPillar) (hGal : GaloisPillar) :
    OddTarget ∧ DyadicTargetOneSubConj ∧ DyadicTarget ∧ DyadicTargetCycChar :=
  ⟨oddTarget_of_pillars hSill hGal,
   dyadicTargetOneSubConj_of_pillars hSill hGal,
   dyadicTarget_of_pillars hSill hGal,
   dyadicTargetCycChar_of_pillars hSill hGal⟩

end Lib.BrumerStark
