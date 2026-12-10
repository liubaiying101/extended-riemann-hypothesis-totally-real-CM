module


/-!
# Buchsbaum–Rim / Eagon–Northcott Acyclicity and Naturality

Re-exports `Basic` and the Buchsbaum–Rim / Eagon–Northcott modules of
`Lib.General.Algebra.Determinantal`:
1. `ExteriorContract`: higher interior contractions `contractLeft1ₗ`, `contractLeft2`, `extAct`,
   and distinct-index exterior submodules `exteriorPowerDistinct`.
2. `EagonNorthcottComplex`: minimal Eagon–Northcott / divided-power complex for `2 × m` maps and
   integral minor-square null-homotopy.
3. `BuchsbaumRimComplex`: bar-expanded Buchsbaum–Rim complex `R(det(φ))` (Buchsbaum–Rim (1964), §1).
4. `BuchsbaumRimDistinct`: distinct-index subcomplex `R(det(φ))'` and functorial chain map
   `R(det(φ')) ⟶ R(det(φ))'`.
5. `BarBRComparison`: shuffle chain map and chain homotopy equivalence between `eagonNorthcottComplex`
   and `barBRComplex` over every commutative ring `R`.
6. `UniversalAcyclicity`: depth-acyclicity criterion, Buchsbaum–Rim (1964) Thm 2.4(2), and universal
   acyclicity of the generic `2 × m` complexes over every field `F` and over `ℤ`.
7. `BaseChangeNaturality`: arbitrary ring-homomorphism base change, flat specialization, and
   semilinear naturality under ring equivalences.
-/

@[expose] public section
