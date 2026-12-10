module

public import Lib.HilbertGalois.Carayol.CarayolPELDatum
public import Lib.Shimura.ComplexTheta.AppellHumbertData
public import Lib.Shimura.ThetaModuli.FlatClosure

/-!
# Complex `4g`-dimensional `B`-abelian tori and Appell–Humbert theta coordinates

Models the complex points `A_z = V / Λ` of the universal `4g`-dimensional PEL abelian variety over
Carayol's Shimura curve `M_{D, E_d}(ℂ)`, reusing `Lib.Shimura.ComplexTheta.AppellHumbertData` and
`Lib.Shimura.ThetaModuli.FlatClosure` (`New.IsAppellHumbert`, `New.IsPosRiemann`, `thetaSpace`,
`thetaShift`, `IsCutDegree`) without `HasPrimitiveRoot5040` or `WeilData`.
-/

@[expose] public section

noncomputable section

open NumberField Complex
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

/-- A complex `4g`-dimensional polarized `B`-abelian torus `A = V / Λ` attached to Carayol's
division-algebra PEL datum `(B = D ⊗_F E, †, V = B, ψ)`. -/
structure CarayolComplexTorus (F : Type) [Field F] [NumberField F] where
  /-- The `4g`-dimensional complex tangent space `V ≅ B ⊗_ℚ ℝ` (with complex structure `h_z`). -/
  V : Type
  [finComplex : New.FinComplexSpace V]
  /-- `dim_ℂ V = 4g = carayolAbelianDim F` (Audit B M2). -/
  finrank_complex : Module.finrank ℂ V = carayolAbelianDim F
  /-- Full-rank period lattice `Λ ⊆ V`. -/
  Λ : Submodule ℤ V
  [fullRank : New.IsFullRankLattice Λ]
  /-- Polarizing real-complex form `B` on `V` whose Riemann form is the integral polarization. -/
  B : New.ThetaTori.LatticeForm Λ
  /-- Appell–Humbert semicharacter `χ : V → ℂ`. -/
  χ : V → ℂ
  [appellHumbert : New.IsAppellHumbert B χ]
  [posRiemann : New.IsPosRiemann B]

attribute [instance] CarayolComplexTorus.finComplex CarayolComplexTorus.fullRank
  CarayolComplexTorus.appellHumbert CarayolComplexTorus.posRiemann

section TorusProperties

variable {F : Type} [Field F] [NumberField F] (T : CarayolComplexTorus F)

/-- The underlying real tangent space of a Carayol complex torus has dimension `8g = 2 · (4g)`. -/
theorem CarayolComplexTorus.finrank_real :
    Module.finrank ℝ T.V = 2 * carayolAbelianDim F := by
  rw [← Module.finrank_mul_finrank ℝ ℂ T.V, Complex.finrank_real_complex, T.finrank_complex]

/-- The period lattice `Λ` is contained in its Riemann dual lattice `B.dualLattice`. -/
theorem CarayolComplexTorus.lattice_le_dual :
    T.Λ ≤ T.B.dualLattice :=
  T.appellHumbert.le_dualLattice

/-- Twisted translations by elements of the dual lattice preserve the theta space `B.thetaSpace χ`. -/
theorem CarayolComplexTorus.thetaShift_mem {a : T.V} (ha : a ∈ T.B.dualLattice)
    {f : T.V → ℂ} (hf : f ∈ T.B.thetaSpace T.χ) :
    T.B.thetaShift a f ∈ T.B.thetaSpace T.χ :=
  T.appellHumbert.thetaShift_mem_of_mem_dualLattice ha hf

/-- Twisted translations by `u, v ∈ V` commute up to the Riemann phase `𝐞 (E(u, v))`. -/
theorem CarayolComplexTorus.thetaShift_comm (u v : T.V) (f : T.V → ℂ) :
    T.B.thetaShift u (T.B.thetaShift v f) =
      T.B.riemannPhase u v • T.B.thetaShift v (T.B.thetaShift u f) :=
  T.appellHumbert.thetaShift_comm u v

/-- The pointwise product of two theta functions of type `(B, χ)` has type `(B + B, χ * χ)`. -/
theorem CarayolComplexTorus.thetaSpace_mul {f g : T.V → ℂ}
    (hf : f ∈ T.B.thetaSpace T.χ) (hg : g ∈ T.B.thetaSpace T.χ) :
    f * g ∈ (T.B + T.B).thetaSpace (T.χ * T.χ) :=
  New.thetaSpace.mul hf hg

/-- The `r`-th power of a theta function of type `(B, χ)` has type `(r • B, χ ^ r)`. -/
theorem CarayolComplexTorus.thetaSpace_pow (r : ℕ) {f : T.V → ℂ}
    (hf : f ∈ T.B.thetaSpace T.χ) :
    f ^ r ∈ (r • T.B).thetaSpace (T.χ ^ r) :=
  New.thetaSpace.pow hf r

/-- Every positive integer multiple `r • B` (`r ≠ 0`) has a positive Riemann form. -/
theorem CarayolComplexTorus.isPosRiemann_nsmul {r : ℕ} (hr : r ≠ 0) :
    New.IsPosRiemann (r • T.B) :=
  T.posRiemann.nsmul hr

/-- Existence of a finite cut degree `d` (`New.Variety.ThetaNull.IsCutDegree`) for monomial ideals
in finitely many theta coordinates `J` with prescribed degree-`r^i` rank counts `σ`. -/
theorem CarayolComplexTorus.exists_cutDegree (J : Type) [Finite J] (r : ℕ) (σ : ℕ → ℕ) :
    ∃ d : ℕ, New.Variety.ThetaNull.IsCutDegree J d r σ :=
  (New.Variety.ThetaNull.eventually_isCutDegree J r σ).exists

end TorusProperties

end Lib.HilbertGalois.Carayol
