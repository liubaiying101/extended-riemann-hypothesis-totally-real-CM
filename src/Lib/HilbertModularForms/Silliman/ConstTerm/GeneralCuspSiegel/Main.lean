module


/-!
# General-Cusp `S7SiegelYOrbInstInput` Interface

Re-exports the general-cusp Siegel algebraicity and chart-tightening modules:
- `ChartTighten` / `ChartTightenOrbit`: `tightenChart`, `ChartTightenSpec`,
  `tightenS7OrbitChartInstData`, `ker_sectionCompletedEvalHom_self`.
- `GenChartCompat`: `GenOrbitChartCompat`.
- `GeneralSiegelPkg`: `GenFormalChartSiegelPkg`, `exists_genFormalChartSiegelPkg`.
- `SplitStabArithmetic`: `split_upper_tri_mem_stab` (direct splitting `s = 0` at every
  `p`-unramified cusp under `PrimeToPSquarefreeProp F p 𝔫`).
- `StabChartTighten`: `stabUnitGroup`, `stabLattice`, `stabChartTightenSpec`.
- `ExactStabAndBundle`: `stabExactCuspStabilizer`, `genChart_tightened_bundle`,
  `mkTightenedOrbitChartAndSiegelData`, `mkTightenedOrbitChartAndSiegelInput`.
-/

@[expose] public section
