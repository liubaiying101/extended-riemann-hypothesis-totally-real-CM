module

public import Lib.BrumerStark.Assembly.CoreAndSelmerAdapter
public import Lib.BrumerStark.Assembly.OddPrimeMain
public import Lib.BrumerStark.Assembly.Pillars
public import Lib.BrumerStark.ClassNumber.StickelbergerIntegrality
public import Lib.BrumerStark.Ribet.Main
public import Lib.BrumerStark.RitterWeiss.Main
import Lib.BrumerStark.ClassNumber.Main
import Lib.BrumerStark.Ribet.Inclusion
import Lib.BrumerStark.RitterWeiss.DatumInstance

/-!
# Odd-`ℓ` Brumer–Stark Assembly from `SillimanPillar` and `GaloisPillar`

Combines `oddTarget_of_trackProps` (`Assembly/OddPrimeMain.lean`) with the odd-prime component
proofs and the pillar bridge (`Assembly/Pillars.lean`) to prove:

* `fittingInclusion_of_pillars : SillimanPillar → GaloisPillar → FittingInclusionProp`
  (Dasgupta–Kakde (2023), Thm 5.1, inclusion (60)).
* `oddKeystone_of_pillars : SillimanPillar → GaloisPillar → OddKeystoneProp`
  (Dasgupta–Kakde (2023), Thm 3.3, Fitting-ideal equality).
* `oddTarget_of_pillars : SillimanPillar → GaloisPillar → OddTarget`
  (Dasgupta–Kakde (2023), Thm 1.3, eq. (6), matching
  the strong Brumer–Stark Fitting-ideal theorem (Dasgupta–Kakde 2023, Thm 1.3, eq. (6))).

Every theorem here depends strictly on Lean's standard axioms; all theorems depend only on the standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

namespace Lib.BrumerStark

/-- **DK Theorem 5.1 inclusion (60) from the two Phase II pillars**: combines `T-RW-b`
(`RitterWeiss.ritterWeiss`), `T-RIB` (`Ribet.ribetTrack`), and the F3 pillar bridge. -/
theorem fittingInclusion_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) :
    FittingInclusionProp :=
  Ribet.ribetTrack RitterWeiss.ritterWeiss (ordinaryHilbertGaloisRepProp_of_pillars hSill hGal)

/-- **DK Theorem 3.3 Fitting-ideal equality from the two Phase II pillars**: combines
`fittingInclusion_of_pillars` with `T-CNF-b` (`ClassNumber.inclusionImpliesEquality`). -/
theorem oddKeystone_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) :
    OddKeystoneProp :=
  ClassNumber.inclusionImpliesEquality (fittingInclusion_of_pillars hSill hGal)

/-- **Milestone B2 (`OddTarget` from the two Phase II pillars)**: the odd-prime strong
Brumer–Stark theorem (`OddTarget`, matching the strong Brumer–Stark Fitting-ideal theorem (Dasgupta–Kakde 2023, Thm 1.3, eq. (6)))
follows unconditionally from `SillimanPillar` and `GaloisPillar`. -/
theorem oddTarget_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) : OddTarget :=
  oddTarget_of_trackProps
    ClassNumber.inclusionImpliesEquality
    Ribet.ribetTrack
    RitterWeiss.ritterWeiss
    (ordinaryHilbertGaloisRepProp_of_pillars hSill hGal)
    selmerToRayDual
    eulerFactorDepletion
    ClassNumber.stickelbergerIntegrality
    condOneOfDeligneRibet
    lValueBridge

end Lib.BrumerStark
