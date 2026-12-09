module


/-!
# Real-Multiplication Level-`r² n` Theta Coordinate Reduction Theory

Re-exports the CM-free reduction theory of the level-`r² n` RM theta coordinates
`rmLevelThetaCoord`:
- change of level on torsion indices and level scaling (`RMLevelIndexMap`);
- theta-space membership, Heisenberg translation law, norms, parity (`RMLevelCoordBasics`,
  `RMLevelCoordShift`, `RMLevelCoordNorm`, `RMLevelCoordParity`);
- good reduction at the trivial valuation, integral normal generation, no common zero
  (`RMGoodReductionOne`, `RMNormalGeneration`, `RMThetaNoCommonZero`);
- the `(1, 0)`-tuple Riemann relation and the peak pattern of theta constants (`RMRiemannOneZero`,
  `RMPeakValuation`);
- small forms, cut-out reductions at arbitrary valuations and at complex points, and good
  reduction along arcs (`RMSmallForms`, `RMCutOutReduction`, `RMCutOutComplex`, `RMArcReduction`).

These provide the fibrewise inputs of `New.Variety.ThetaNull.exists_isFlatClosure` and the peak
charts used by `RMFamilyMaps` for the RM universal abelian scheme over `U_ab`.
-/
