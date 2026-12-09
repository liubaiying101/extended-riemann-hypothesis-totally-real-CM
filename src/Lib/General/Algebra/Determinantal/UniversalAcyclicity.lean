module

public import Lib.General.Algebra.Determinantal.BuchsbaumRimComplex
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Lib.General.Algebra.Determinantal.BarBRComparison
import Lib.General.Algebra.Determinantal.UniversalAcyclicityDepth
import Lib.General.Algebra.Determinantal.UniversalAcyclicityField
import Lib.General.Algebra.Determinantal.UniversalAcyclicityInt

/-!
# Buchsbaum–Rim / Eagon–Northcott Acyclicity (Buchsbaum–Rim 1964, Thm 2.4(2))

Proves the depth-based acyclicity theorem for `2 × m` Eagon–Northcott and bar-expanded
Buchsbaum–Rim complexes (Buchsbaum–Rim (1964), Thm 2.4(2), Cor 2.6):
* `depth_acyclicity_criterion`: a bounded finite-free chain complex of length `n` whose positive
  homology is `I`-power torsion is exact in all positive degrees whenever `n ≤ I.depth R`.
* `height_le_depth_of_isCohenMacaulay`: in any Cohen–Macaulay ring `R`, `I.height ≤ I.depth R`.
* `eagonNorthcottComplex_exactAt_of_depth_ge` and `barBRComplex_exactAt_of_depth_ge`
  (Buchsbaum–Rim (1964), Thm 2.4(2)): over any Noetherian ring `R`, any `2 × m` map `φ : R^m → R^2`
  with `m - 1 ≤ (minorsIdeal2 φ).depth R` has exact Eagon–Northcott and bar-expanded
  Buchsbaum–Rim complexes in all positive degrees.
* `genericEagonNorthcottComplex_exactAt_field`, `genericBarBRComplex_exactAt_field`,
  `genericEagonNorthcottComplex_exactAt_int`, `genericBarBRComplex_exactAt_int`: universal
  acyclicity of the generic `2 × m` complexes over every field `F` and over `ℤ` (via
  `DeterminantalCM` and `GradedKoszulUCT`).
-/

@[expose] public section

open CategoryTheory

namespace Lib.General.Algebra.Determinantal

universe u

section DepthAcyclicity

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- **Depth-acyclicity criterion (Peskine–Szpiro / Buchsbaum–Eisenbud lemma):**
If `C` is an `ℕ`-indexed chain complex of finitely generated free `R`-modules vanishing in degrees
`> n`, every positive homology class is killed by a power of each `r ∈ I`, and `n ≤ I.depth R`,
then `C` is exact in all positive degrees. -/
theorem depth_acyclicity_criterion (I : Ideal R) (n : ℕ)
    (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (hfree : ∀ q, Module.Free R (C.X q))
    (hfin : ∀ q, Module.Finite R (C.X q))
    (hvanish : ∀ q, n < q → Subsingleton (C.X q))
    (htors : ∀ q, ∀ r ∈ I, ∀ x : C.homology (q + 1), ∃ k : ℕ, r ^ k • x = 0)
    (hdepth : (n : ℕ∞) ≤ I.depth (ModuleCat.of R R))
    (q : ℕ) : C.ExactAt (q + 1) :=
  depth_acyclicity_criterion_aux I n C hfree hfin hvanish htors hdepth q

omit [IsNoetherianRing R] in
/-- In a Cohen–Macaulay ring `R`, every ideal `I` satisfies `I.height ≤ I.depth R`. -/
theorem height_le_depth_of_isCohenMacaulay [TauCeti.Ring.IsCohenMacaulay R] (I : Ideal R) :
    I.height ≤ I.depth (ModuleCat.of R R) :=
  height_le_depth_of_isCohenMacaulay_aux I

/-- **Eagon–Northcott acyclicity for `2 × m` matrices (`EN62` Thm 2):**
Over any Noetherian ring `R`, if `m - 1 ≤ (minorsIdeal2 φ).depth R`, then
`eagonNorthcottComplex φ` is exact in all positive degrees. -/
theorem eagonNorthcottComplex_exactAt_of_depth_ge {m : ℕ}
    (φ : (Fin m → R) →ₗ[R] (Fin 2 → R))
    (hdepth : ((m - 1 : ℕ) : ℕ∞) ≤ (minorsIdeal2 φ).depth (ModuleCat.of R R))
    (q : ℕ) : (eagonNorthcottComplex φ).ExactAt (q + 1) :=
  eagonNorthcottComplex_exactAt_of_depth_ge_aux φ hdepth q

/-- **Buchsbaum–Rim acyclicity (`BR64` Thm 2.4(2) / Cor 2.6):**
Over any Noetherian ring `R`, if `m - 1 ≤ (minorsIdeal2 φ).depth R`, then the bar-expanded
Buchsbaum–Rim complex `barBRComplex φ` is exact in all positive degrees. -/
theorem barBRComplex_exactAt_of_depth_ge {m : ℕ}
    (φ : (Fin m → R) →ₗ[R] (Fin 2 → R))
    (hdepth : ((m - 1 : ℕ) : ℕ∞) ≤ (minorsIdeal2 φ).depth (ModuleCat.of R R))
    (q : ℕ) : (barBRComplex φ).ExactAt (q + 1) :=
  (barBRComplex_exactAt_iff_eagonNorthcottComplex_exactAt φ q).mpr
    (eagonNorthcottComplex_exactAt_of_depth_ge φ hdepth q)

end DepthAcyclicity

section GenericAcyclicity

/-- Over any field `F` and `m ≥ 1`, the `2 × 2` determinantal ideal `detIdeal2 F m` has exact
height `m - 1` in `F[X_{2 × m}]` (via W1's `DeterminantalCM`). -/
theorem height_detIdeal2_field (F : Type u) [Field F] (m : ℕ) (hm : 1 ≤ m) :
    (detIdeal2 F m).height = ((m - 1 : ℕ) : ℕ∞) :=
  height_detIdeal2_field_aux F m hm

/-- Over any field `F` (including `𝔽₂` and `ℚ`), the generic `2 × m` Eagon–Northcott complex is
exact in all positive degrees. -/
theorem genericEagonNorthcottComplex_exactAt_field (F : Type u) [Field F] (m q : ℕ) :
    (eagonNorthcottComplex (genericTwoByMLin F m)).ExactAt (q + 1) :=
  genericEagonNorthcottComplex_exactAt_field_aux F m q

/-- Over any field `F` (including `𝔽₂` and `ℚ`), the generic `2 × m` bar-expanded Buchsbaum–Rim
complex is exact in all positive degrees (`BS2` §7.6, Prop 7.13 Step 1). -/
theorem genericBarBRComplex_exactAt_field (F : Type u) [Field F] (m q : ℕ) :
    (barBRComplex (genericTwoByMLin F m)).ExactAt (q + 1) :=
  (barBRComplex_exactAt_iff_eagonNorthcottComplex_exactAt (genericTwoByMLin F m) q).mpr
    (genericEagonNorthcottComplex_exactAt_field F m q)

/-- Over `ℤ`, the universal generic `2 × m` Eagon–Northcott complex is exact in all positive
degrees (proved from `genericEagonNorthcottComplex_exactAt_field (ZMod p)` via W1's graded UCT
`exactAt_of_forall_prime_tensorZMod`). -/
theorem genericEagonNorthcottComplex_exactAt_int (m q : ℕ) :
    (eagonNorthcottComplex (genericTwoByMLin ℤ m)).ExactAt (q + 1) :=
  genericEagonNorthcottComplex_exactAt_int_aux m q

/-- Over `ℤ`, the universal generic `2 × m` bar-expanded Buchsbaum–Rim complex is exact in all
positive degrees (`BS2` §7.6, Prop 7.13 Step 1). -/
theorem genericBarBRComplex_exactAt_int (m q : ℕ) :
    (barBRComplex (genericTwoByMLin ℤ m)).ExactAt (q + 1) :=
  (barBRComplex_exactAt_iff_eagonNorthcottComplex_exactAt (genericTwoByMLin ℤ m) q).mpr
    (genericEagonNorthcottComplex_exactAt_int m q)

end GenericAcyclicity

end Lib.General.Algebra.Determinantal
