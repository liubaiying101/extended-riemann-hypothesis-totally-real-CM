module


/-!
# Ritter–Weiss Module and Duality Assembly (Dasgupta–Kakde §6 & Appendix A)

Re-exports `Lib.BrumerStark.RitterWeiss.Basic` together with the duality and extension-class
modules proving `Lib.BrumerStark.RitterWeiss.ritterWeiss : RitterWeissProp`:

1. `RichTop`, `RichBottom`, `RichData`: enriched diagram data exposing `S'`, `wInf`/`wFin`,
   `ψFin`/`ψInf`, `Wθ`, explicit `S_∞ ∪ S` component maps, and free `ℤ[G]`-basis of `Bθ`.
2. `RichSelmerBridge`: DK Appendix A.4 bridge to `SelmerPresentationModule`.
3. `RichLift`: DK Appendix A.5 explicit lifts `xLift v ∈ ∇` and coboundaries.
4. `MinusRing`, `MinusPlaces`: ring properties of `ℤ_ℓ[G]⁻` and `(X_{H,Σ})_ℓ⁻` decomposition.
5. `MinusRank`, `MinusPresentation`: quadratic presentation `minusQuadraticPresentation`.
6. `TransposeDuality`: transpose duality `(∇_ℓ⁻)^tr ≃ Sel_Σ^T(H)_ℓ⁻`.
7. `ReciprocitySign`, `Coinflation*` submodules, `CocycleDuality*` submodules, and `ExtensionClass`:
   extension-class theorem via local-global coinflation and unramified uniformizer reciprocity.
8. `DatumInstance`: assembly of `RitterWeissDatum` and `ritterWeiss : RitterWeissProp`.
-/
