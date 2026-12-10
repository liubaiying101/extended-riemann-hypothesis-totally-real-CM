module

public import Lib.General.Groups.RationalGL2.MatrixCoordRing
public import Lib.General.Groups.RationalGL2.RationalModules
import Lib.General.Groups.RationalGL2.MatrixCoordPropsHelper1
import Lib.General.Groups.RationalGL2.MatrixCoordPropsHelper2

/-!
# Borel coaction, torus weights, invariants, and base change on `R₀[M₂ʳ]`

States the fundamental equivariance properties of the conjugation `GL₂`-action on `R₀[M₂ʳ]`:
* `bᵢ` transforms by `twistChar R 1 = χ(1, -1)` under `B`, while `aᵢ, dᵢ` are `B`-invariant
  modulo `(bᵢ)` and `cᵢ` has `T`-weight `(-1, 1)`.
* `det(ρᵢ)` and `tr(ρ_{i₁} ⋯ ρ_{iₘ})` are `GL₂`-invariant.
* Base change commutes with `matrixCoordDegObj`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section Properties

variable (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀] [Algebra R R₀] {r : ℕ}

/-- Under `resB`, `bᵢ` scales by the twist character `χ(1, -1) = twistChar R 1`. -/
theorem borelCoact_matB (i : Fin r) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r))
        (matB R₀ i) =
      (matB R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] (twistChar R 1 : OB R) := by
  exact MatrixCoordPropsHelper.borelCoact_matB R R₀ i

/-- Under `resB`, `aᵢ` is `B`-invariant modulo `(bᵢ)`. -/
theorem borelCoact_matA (i : Fin r) :
    ∃ u : OB R,
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r))
          (matA R₀ i) =
        (matA R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] (1 : OB R) +
          (matB R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] u := by
  exact MatrixCoordPropsHelper.borelCoact_matA R R₀ i

/-- Under `resB`, `dᵢ` is `B`-invariant modulo `(bᵢ)`. -/
theorem borelCoact_matD (i : Fin r) :
    ∃ u : OB R,
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r))
          (matD R₀ i) =
        (matD R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] (1 : OB R) +
          (matB R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] u := by
  exact MatrixCoordPropsHelper.borelCoact_matD R R₀ i

/-- Under the diagonal torus `T`, `cᵢ` has weight `(-1, 1)`. -/
theorem matC_mem_borelWeightSpace (i : Fin r) :
    (matC R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ∈
      borelWeightSpace R ((resB R).obj (matrixCoordExtObj R R₀ r)) (-1) 1 := by
  exact MatrixCoordPropsHelper.matC_mem_borelWeightSpace R R₀ i

/-- `det(ρᵢ)` is `GL₂`-invariant in `R₀[M₂ʳ]`. -/
theorem mem_fixedSubcomodule_matDet (i : Fin r) :
    (matDet R₀ i : matrixCoordExtObj R R₀ r) ∈
      TauCeti.Comodule.fixedSubcomodule R (OGL2 R) (matrixCoordExtObj R R₀ r) := by
  exact MatrixCoordPropsHelper.mem_fixedSubcomodule_matDet R R₀ i

/-- `tr(ρ_{i₁} ⋯ ρ_{iₘ})` is `GL₂`-invariant in `R₀[M₂ʳ]`. -/
theorem mem_fixedSubcomodule_matTrWord (w : List (Fin r)) :
    (matTrWord R₀ w : matrixCoordExtObj R R₀ r) ∈
      TauCeti.Comodule.fixedSubcomodule R (OGL2 R) (matrixCoordExtObj R R₀ r) := by
  exact MatrixCoordPropsHelper.mem_fixedSubcomodule_matTrWord R R₀ w

/-- Coefficient base change preserves the homogeneous degree-`d` piece of `R[M₂ʳ]`. -/
theorem gl2BaseChange_matrixCoordDegObj_iso {S : Type u} [CommRing S] [Algebra R S]
    (r d : ℕ) :
    Nonempty (gl2BaseChange S (matrixCoordDegObj R r d) ≅ matrixCoordDegObj S r d) := by
  exact MatrixCoordPropsHelper.gl2BaseChange_matrixCoordDegObj_iso R r d

end Properties

end RationalGL2
