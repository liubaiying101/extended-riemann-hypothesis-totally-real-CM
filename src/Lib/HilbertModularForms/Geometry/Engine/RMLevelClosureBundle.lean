module


/-!
# Concrete Real-Multiplication Universal Abelian Scheme over `U_ab`

Re-exports the modules constructing the concrete RM universal abelian scheme over `U_ab`
instantiating `RMModuli.RMUniversalFamily`:
- `τ`-independent Riemann constant and regular local combinations (`RMRiemannExact`,
  `RMRiemannLocalComb`, `RMRiemannMaps`);
- holomorphicity of scaled RM theta coordinates in `τ ∈ ℍ^F`, level closure `RMLevelClosure`, and
  dense generic complex point (`RMThetaHolomorphic`, `RMLevelClosure`);
- geometric connectedness of `New.IsAbelianScheme`, stalk-closure flatness and smooth-locus
  transfer, `smoothFiberOpen` / `openAbelianLocus` membership, and restriction to `U_ab`
  (`RMConnectedAbelian`, `RMStalkClosure`, `RMSmoothOpenLocus`, `RMOpenRestriction`);
- CM-free complex fibre uniformisation, `𝓞_F`-equivariant level sections, relative dimension
  `[F : ℚ]`, and assembly of `RMUniversalFamily` (`RMUniformisation`, `RMLevelSections`,
  `RMUniversalAbelian`).
-/
