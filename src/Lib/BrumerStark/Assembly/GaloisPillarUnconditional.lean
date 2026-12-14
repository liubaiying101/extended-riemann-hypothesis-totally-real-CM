module

public import Lib.BrumerStark.Assembly.GlobalAssembly
public import Lib.BrumerStark.Assembly.Pillars
public import Lib.HilbertGalois.Carayol.CarayolGeomCoverDischarge

/-!
# Unconditional `GaloisPillarFor .goodBase` (`galoisPillar_unconditional`)

Seals `Lib.BrumerStark.GaloisPillarFor .goodBase` unconditionally by wiring
`galoisPillar_of_carayol` with `carayolSplitPrimeShimuraProp_unconditional`.
-/

@[expose] public section

noncomputable section

namespace Lib.BrumerStark

/-- **Unconditional `GaloisPillarFor .goodBase`**: discharges both `OddGaloisPillarFor .goodBase`
and `DyadicGaloisPillarFor .goodBase` with zero remaining hypotheses. -/
theorem galoisPillar_unconditional : Lib.BrumerStark.GaloisPillarFor .goodBase :=
  galoisPillar_of_carayol Lib.HilbertGalois.Carayol.carayolSplitPrimeShimuraProp_unconditional

end Lib.BrumerStark
