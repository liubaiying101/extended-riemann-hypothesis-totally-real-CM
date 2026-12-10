module

public import Lib.BrumerStark.Assembly.GlobalAssembly
public import Lib.BrumerStark.Assembly.Pillars
public import Lib.HilbertGalois.Carayol.CarayolGeomCoverDischarge

/-!
# Unconditional `GaloisPillar` (`galoisPillar_unconditional`)

Seals `Lib.BrumerStark.GaloisPillar` (`OddGaloisPillar ∧ DyadicGaloisPillar`) unconditionally by
wiring `galoisPillar_of_carayol` with `carayolSplitPrimeShimuraProp_unconditional`.
-/

@[expose] public section

noncomputable section

namespace Lib.BrumerStark

/-- **Unconditional `GaloisPillar`**: discharges both `OddGaloisPillar` and `DyadicGaloisPillar`
with zero remaining hypotheses. -/
theorem galoisPillar_unconditional : Lib.BrumerStark.GaloisPillar :=
  galoisPillar_of_carayol Lib.HilbertGalois.Carayol.carayolSplitPrimeShimuraProp_unconditional

end Lib.BrumerStark
