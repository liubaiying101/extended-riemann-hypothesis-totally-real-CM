module


/-!
# Tate Chart Comparison and Unramified-Curve Koecher Bridge

Re-exports the unramified-curve theta-chart comparison and formal Tate trivialisation components
(valid for all primes `p` including `p = 2`):
1. Unramified birational and tensor-power Koecher bridge (`UnramifiedBirational*`,
   `UnramifiedKoecherAffine`, `UnramifiedKoecherBound`, `UnramifiedKoecherConst`,
   `UnramifiedKoecherDenseUniq`, `UnramifiedKoecherHol`, `UnramifiedKoecherPull*`,
   `UnramifiedKoecherTensor`, `UnramifiedKoecherLocalCoord`, `UnramifiedKoecherRel`).
2. Glued theta-Jacobian minors, `HodgeThetaIsoInst`, `ThetaChartCompat`, `AffineCuspChart`, and
   `ThetaMinorRel` (`exists_thetaMinor_cross_rel`).
3. `TateFormalHodgeTriv` construction (`UnramifiedKoecherBypass`:
   `exists_tateFormalHodgeTriv_of_unramified_thetaChart`, standard `∞`, and general cusps).
4. `OrbitTateTriv` (`formalTateHodgeTrivOfTate`, `trivClass_of_nonempty`, `trivGenerator`,
   `trivCocycle`, `factorHodgeLineIso`, `mkTrueFormalTateTrivInput_of_optionC`).
5. `ComplexDlogBridge` (`gluedLocalMinor_complex_eq_dlog_twoPiI`,
   `normFactor_mul_rescaled_evalViaTriv₁`, `hconv_std_of_cleared_denom`,
   `hraw_orb_of_isConvergentQSeries`, `hraw_orb_of_cleared_denom`,
   `mkTrueAnalyticTateBridgeInput_of_tateTriv`).
-/

@[expose] public section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
