module

public import Lib.HilbertModularForms.Geometry.Engine.ThetaProjectivePoints
public import Lib.HilbertModularForms.Geometry.RMModuli.IntegralRiemannRelations
import Lib.HilbertModularForms.Geometry.Engine.RMThetaBasis
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension

/-!
# RM Level-Torsion Points, Pure `ℤ`-Riemann Products, and `LevelThetaClosure → ThetaNullClosure`

Packages the finite level-torsion index group `RMLevelIndex P e n = RMThetaIndex × RMDualIndex1`,
its canonical zero-preserving lift `rmLevelLift` to `RMComplexSpace F`, the projective level-torsion
points `rmLevelThetaPoint`, the flat-closure monomial degree bound `exists_rmTheta_cutDegree`
(`New.Variety.ThetaNull.IsCutDegree`), the pure `ℤ`-Riemann product automorphy on `rmThetaCoord`,
and the unique projection `LevelThetaClosure ⟶ ThetaNullClosure`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Finite level-torsion index group `RMThetaIndex P e n × RMDualIndex1 P e n` parametrizing
level-torsion points of the complex RM torus `ℂ^g / L_τ`. -/
abbrev RMLevelIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) : Type :=
  RMThetaIndex P e n × RMDualIndex1 P e n

/-- Canonical embedding of the first Lagrangian factor `RMThetaIndex P e n` into `RMLevelIndex`
(feeding `RMModuli.peakChartsOpen` and `openAbelianLocus`). -/
def rmLevelIncl (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) :
    RMThetaIndex P e n → RMLevelIndex P e n :=
  fun a ↦ (a, 0)

/-- Zero-preserving lift of `ω : RMLevelIndex P e n` into `RMComplexSpace F`, sending `0 ↦ 0`. -/
def rmLevelLift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e n) : RMComplexSpace F :=
  open Classical in
  rmPeriodMap τ
    ![if ω.1 = 0 then 0 else rmThetaLift P e n ω.1,
      if ω.2 = 0 then 0 else rmDualLift1 P e n ω.2]

/-- Complex upper half-space points where every level-torsion point has at least one nonzero
RM theta coordinate. -/
abbrev RMLevelGoodPts (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) : Type :=
  {τ : HilbertHalfSpace F //
    ∀ ω : RMLevelIndex P e n, ∃ a : RMThetaIndex P e n,
      rmThetaCoord P e n τ a (rmLevelLift P e n τ ω) ≠ 0}

/-- Projective level-torsion theta point in `ProjSpace (RMThetaIndex P e n) ⨯ Spec O`. -/
def rmLevelThetaPoint (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (ω : RMLevelIndex P e n)
    (τ : RMLevelGoodPts P e n) :
    Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
      Over.mk (prod.snd : ProjSpace (RMThetaIndex P e n) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  rmThetaEvalPoint P e n ι τ.1 (rmLevelLift P e n τ.1 ω) (τ.2 ω)

theorem finite_rmLevelIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0) :
    Finite (RMLevelIndex P e n) := by
  let τ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  have hd0 : polDegree P e ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr
      (polIndexIdeal_ne_bot_of_mem_ne_zero P he.1 (ne_zero_of_isTotallyPositive he.2.1))
  have hcard : Nat.card (rmDualTorsion P e n τ) ≠ 0 := by
    rw [card_rmDualTorsion P he hn τ]
    exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hn) hd0)
  have : Finite (rmDualTorsion P e n τ) := Nat.finite_of_card_ne_zero hcard
  obtain ⟨eqv⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hn τ
  exact Finite.of_equiv _ eqv.toEquiv

theorem rmLevelIncl_injective (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) :
    Function.Injective (rmLevelIncl P e n) := by
  have _ := ‹NumberField.IsTotallyReal F›
  exact fun _ _ h ↦ (Prod.mk.inj h).1

theorem rmLevelLift_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) :
    rmLevelLift P e n τ 0 = 0 := by
  have h0 : (![0, 0] : Fin 2 → F) = 0 := funext fun i ↦ by fin_cases i <;> rfl
  simp [rmLevelLift, h0]

theorem rmLevelLift_mem_rmDualLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e n) :
    rmLevelLift P e n τ ω ∈ rmDualLattice P e n τ := by
  rw [rmLevelLift, mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_⟩
  · split_ifs
    · exact Submodule.zero_mem _
    · exact rmThetaLift_mem P e n ω.1
  · split_ifs
    · exact Submodule.zero_mem _
    · exact (Quotient.out ω.2 : rmDualIdeal1 e n).2

theorem rmLevelThetaPoint_zero_isHomogeneousCoords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n : ℕ) {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : RMLevelGoodPts P e n) :
    ((ProjSpace.hyperplaneBundle (RMThetaIndex P e n)).pull prod.fst).IsHomogeneousCoords
      (rmLevelThetaPoint P e n ι 0 τ).left (fun a ↦ rmThetaNull P e n a τ.1) := by
  rw [show (fun a ↦ rmThetaNull P e n a τ.1) =
      fun a ↦ rmThetaCoord P e n τ.1 a (rmLevelLift P e n τ.1 0) from
    funext fun a ↦ by simp [rmLevelLift_zero, rmThetaNull]]
  exact rmThetaEvalPoint_isHomogeneousCoords P e n ι τ.1 (rmLevelLift P e n τ.1 0) (τ.2 0)

theorem exists_rmTheta_cutDegree (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n r : ℕ} (hn : n ≠ 0) (hr : r = 3 ∨ r = 5)
    (τ : HilbertHalfSpace F) :
    ∃ d₀ : ℕ, IsCutDegree (RMThetaIndex P e n) d₀ r
      (thetaRanks (rmDualLattice P e n τ).toAddSubgroup r) := by
  have : Finite (RMThetaIndex P e n) := finite_rmThetaIndex P he hn
  exact exists_isCutDegree_of_odd_riemann (rmDualLattice P e n τ).toAddSubgroup
    (RMThetaIndex P e n) hr

theorem rmThetaCoord_addTuple_mem_thetaSpace (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he_mem : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F))
    (he_pos : NumberField.IsTotallyPositive e) {n r : ℕ} (hn : n ≠ 0) (hr : 2 ≤ r)
    (τ : HilbertHalfSpace F) (μ : Fin r → RMThetaIndex P e n) (w : RMComplexSpace F) :
    intThetaProduct (fun i ↦ rmThetaCoord P e n τ (μ i)) (addTupleOfDegree r) w ∈
      ((r • rmAutomorphyForm e n τ : New.RealComplexForm (RMComplexSpace F)) :
        New.ThetaTori.LatticeForm (rmLattice P τ)).thetaSpace (L := rmLattice P τ)
          (fun z ↦ rmMultiplier e n τ z ^ r) := by
  have := rmIsAppellHumbert P he_mem n τ
  exact addTupleOfDegree_product_mem_thetaSpace hr
    (fun i ↦ rmThetaCoord_mem_rmThetaSpace P he_mem he_pos hn τ (μ i)) w

theorem exists_unique_rmThetaNullProj_from_level (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n : ℕ) [Finite (RMLevelIndex P e n)] {O : Type} [CommRing O] (ι : O →+* ℂ)
    (C : LevelThetaClosure (rmLevelThetaPoint P e n ι))
    (C0 : ThetaNullClosure (fun (_ : Unit) τ ↦ rmLevelThetaPoint P e n ι 0 τ)) :
    ∃! Θ₀ : C.scheme ⟶ C0.scheme,
      Θ₀ ≫ C0.proj () = C.proj 0 ∧ ∀ τ : RMLevelGoodPts P e n, C.point τ ≫ Θ₀ = C0.point τ :=
  exists_unique_thetaNullProjection_from_level ι (0 : RMLevelIndex P e n) C C0

end Lib.HilbertModularForms.Geometry.Engine
