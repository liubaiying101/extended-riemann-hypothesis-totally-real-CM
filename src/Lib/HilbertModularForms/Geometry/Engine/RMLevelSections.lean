module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMUniformisation
import Mathlib.Tactic.Lemma

/-!
# Level-Torsion Sections and Relative Dimension `g` of the RM Abelian Family

Constructs the `𝓞_F`-equivariant level-`r^i · r² n` torsion sections `σ ω : 𝟙_ (Over S) ⟶ A`
pulling `N` back to the coordinate line bundles `c ω`, and establishes
`SmoothOfRelativeDimension (Module.finrank ℚ F) A.hom` from complex fibre uniformisations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rmIntAction_rmLevelLift_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (M : ℕ)
    (τ : HilbertHalfSpace F) (d : 𝓞 F) (ω : RMLevelIndex P e M) :
    rmIntAction d (rmLevelLift P e M τ ω) -
        rmLevelLift P e M τ (rmLevelIndexSmul P e M d ω) ∈ rmLattice P τ := by
  classical
  let ω' := rmLevelIndexSmul P e M d ω
  let x0 : F := if ω.1 = 0 then 0 else rmThetaLift P e M ω.1
  let x1 : F := if ω.2 = 0 then 0 else rmDualLift1 P e M ω.2
  let y0 : F := if ω'.1 = 0 then 0 else rmThetaLift P e M ω'.1
  let y1 : F := if ω'.2 = 0 then 0 else rmDualLift1 P e M ω'.2
  have h_lift0 (a : RMThetaIndex P e M) :
      rmThetaLift P e M a - (if a = 0 then 0 else rmThetaLift P e M a) ∈ rmLatIdeal0 (F := F) := by
    split_ifs with h
    · simpa [h] using rmThetaLift_zero_mem_lat P e M
    · simp
  have h_lift1 (b : RMDualIndex1 P e M) :
      rmDualLift1 P e M b - (if b = 0 then 0 else rmDualLift1 P e M b) ∈ rmLatIdeal1 P := by
    split_ifs with h
    · have hb : rmDualLift1 P e M (0 : RMDualIndex1 P e M) ∈ rmLatIdeal1 P :=
        (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e M))).mp
          (Quotient.out_eq (0 : RMDualIndex1 P e M))
      simpa [h] using hb
    · simp
  have hq0 : (d : F) * rmThetaLift P e M ω.1 - rmThetaLift P e M ω'.1 ∈ rmLatIdeal0 (F := F) :=
    (Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e M))).mp
      (Quotient.out_eq ω'.1).symm
  have hq1 : (d : F) * rmDualLift1 P e M ω.2 - rmDualLift1 P e M ω'.2 ∈ rmLatIdeal1 P :=
    (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e M))).mp
      (Quotient.out_eq ω'.2).symm
  have hd0 : (d : F) * x0 - y0 ∈ rmLatIdeal0 (F := F) := by
    have hsm := Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) d
      (h_lift0 ω.1)
    rw [Algebra.smul_def] at hsm
    have h1 : (d : F) * x0 - y0 = -((d : F) * (rmThetaLift P e M ω.1 - x0)) +
        ((d : F) * rmThetaLift P e M ω.1 - rmThetaLift P e M ω'.1) +
        (rmThetaLift P e M ω'.1 - y0) := by ring
    rw [h1]
    exact add_mem (add_mem (neg_mem hsm) hq0) (h_lift0 ω'.1)
  have hd1 : (d : F) * x1 - y1 ∈ rmLatIdeal1 P := by
    have hsm := Submodule.smul_mem
      ((TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F) d (h_lift1 ω.2)
    rw [Algebra.smul_def] at hsm
    have h1 : (d : F) * x1 - y1 = -((d : F) * (rmDualLift1 P e M ω.2 - x1)) +
        ((d : F) * rmDualLift1 P e M ω.2 - rmDualLift1 P e M ω'.2) +
        (rmDualLift1 P e M ω'.2 - y1) := by ring
    rw [h1]
    exact add_mem (add_mem (neg_mem hsm) hq1) (h_lift1 ω'.2)
  have hdiff : rmIntAction d (rmLevelLift P e M τ ω) - rmLevelLift P e M τ ω' =
      rmPeriodMap τ ![(d : F) * x0 - y0, (d : F) * x1 - y1] := by
    rw [rmLevelLift, rmIntAction_rmPeriodMap, rmLevelLift, ← map_sub]
    congr 1
    ext j
    fin_cases j <;> rfl
  rw [hdiff]
  exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr
    ⟨hd0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ hd1⟩, rfl⟩

theorem exists_rmLevelSections (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    [Finite (RMLevelIndex P e (r * r * n))]
    {S : Scheme.{0}} {κ : Type} {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F}
    (hη_sep : IsSeparatingFamily fun k : κ ↦ (toUnit (Over.mk (η k))).left)
    {c : RMLevelIndex P e (r ^ i * (r * r * n)) → LineBundle S (RMLevelIndex P e (r * r * n))}
    (hc : ∀ ω, (c ω).IsLinearSystem)
    (hx : ∀ k ω, (c ω).IsHomogeneousCoords (η k)
      (fun s ↦ rmLevelThetaCoord P e n r (τ k) s
        (rmLevelLift P e (r ^ i * (r * r * n)) (τ k) ω)))
    {A : Over S} [AddObj A] [ModuleObj (𝓞 F) A]
    {N : LineBundle A.left (RMLevelIndex P e (r * r * n))} (hN : N.IsProjEmbedding A.hom)
    {eA : ∀ k : κ, RMComplexSpace F →+ (Over.mk (η k) ⟶ A)}
    (he_coords : ∀ (k : κ) (z : RMComplexSpace F),
      N.IsHomogeneousCoords (eA k z).left (fun s ↦ rmLevelThetaCoord P e n r (τ k) s z))
    (he_smul : ∀ (d : 𝓞 F) (k : κ) (z : RMComplexSpace F),
      d • eA k z = eA k (rmIntAction d z)) :
    ∃ σ : RMLevelIndex P e (r ^ i * (r * r * n)) → (𝟙_ (Over S) ⟶ A),
      (∀ ω k, toUnit (Over.mk (η k)) ≫ σ ω =
        eA k (rmLevelLift P e (r ^ i * (r * r * n)) (τ k) ω)) ∧
      (∀ ω, N.pull (σ ω).left = c ω) ∧
      (∀ ω₁ ω₂, σ (ω₁ + ω₂) = σ ω₁ + σ ω₂) ∧
      (∀ (d : 𝓞 F) ω, σ (rmLevelIndexSmul P e (r ^ i * (r * r * n)) d ω) = d • σ ω) := by
  have h_proper : IsProper A.hom := hN.isProper
  have h_sec (ω : RMLevelIndex P e (r ^ i * (r * r * n))) : ∃ σ : 𝟙_ (Over S) ⟶ A,
      (∀ k : κ, toUnit (Over.mk (η k)) ≫ σ =
        eA k (rmLevelLift P e (r ^ i * (r * r * n)) (τ k) ω)) ∧
      N.pull σ.left = c ω :=
    hη_sep.exists_map_of_coords (hc ω) hN (fun k ↦ hx k ω) fun k ↦ he_coords k _
  choose σ hσ hσ_pull using h_sec
  have h_kill (k : κ) {l : RMComplexSpace F} (hl : l ∈ rmLattice P (τ k)) : eA k l = 0 :=
    rmLevelThetaCoord_map_eq_zero_of_mem_rmLattice P he hn hr (τ k) hN (he_coords k) hl
  refine ⟨σ, hσ, hσ_pull, fun ω₁ ω₂ ↦ ?_, fun d ω ↦ ?_⟩
  · refine hη_sep.hom_ext fun k ↦ sub_eq_zero.1 ?_
    rw [comp_add, hσ, hσ, hσ, ← map_add, ← map_sub]
    exact h_kill k (neg_mem_iff.mp (by
      simpa [neg_sub] using rmLevelLift_add_sub_mem' P e (r ^ i * (r * r * n)) (τ k) ω₁ ω₂))
  · refine hη_sep.hom_ext fun k ↦ sub_eq_zero.1 ?_
    rw [ModuleObj.comp_smul, hσ, hσ, he_smul, ← map_sub]
    exact h_kill k (neg_mem_iff.mp (by
      simpa [neg_sub] using rmIntAction_rmLevelLift_sub_mem P e (r ^ i * (r * r * n)) (τ k) d ω))

theorem rmAbelian_smoothOfRelativeDimension (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    {S : Scheme.{0}} {κ : Type} {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F}
    {A : Over S} [New.IsAbelianScheme A] [ModuleObj (𝓞 F) A]
    {N : LineBundle A.left (RMLevelIndex P e (r * r * n))} (hN : N.IsProjEmbedding A.hom)
    (h_par : N.picClass.ParallelogramLaw)
    {eA : ∀ k : κ, RMComplexSpace F →+ (Over.mk (η k) ⟶ A)}
    (he_coords : ∀ (k : κ) (z : RMComplexSpace F),
      N.IsHomogeneousCoords (eA k z).left (fun s ↦ rmLevelThetaCoord P e n r (τ k) s z))
    (he_fibre : ∀ k : κ, IsSeparatingFamily fun z : RMComplexSpace F ↦
      (lift (eA k z) (𝟙 (Over.mk (η k)))).left)
    (he_sep : IsSeparatingFamily fun s : κ × RMComplexSpace F ↦ (eA s.1 s.2).left) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) A.hom := by
  refine AddObj.smoothOfRelativeDimension_of_fibres he_sep.2 fun s d h_smooth ↦ ?_
  have he_lattice (l : RMComplexSpace F) (hl : l ∈ rmLattice P (τ s.1)) : eA s.1 l = 0 :=
    rmLevelThetaCoord_map_eq_zero_of_mem_rmLattice P he hn hr (τ s.1) hN (he_coords s.1) hl
  obtain ⟨-, -, -, -, hd⟩ := exists_rmUniformisation_pullback P he hn hr (τ s.1) hN h_par
    (he_coords s.1) (he_fibre s.1) he_lattice d h_smooth
  exact hd

end Lib.HilbertModularForms.Geometry.Engine
