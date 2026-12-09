module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicMatrix
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.MoebiusExpPair
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Adelic Period Coordinates for Orbit Möbius Maps (`Constants/AdelicCoords`)

1. `toAdel` and `mem_polarizationLattice_iff_toAdel`: adelic coordinates aligned with `P.ϖ c`.
2. `toAdel_moebius_eq`: exact adelic transformation formula under `γ'` with adelic decomposition
   `diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹`.
3. `orbitElem_rel_adelic_decomp`: relative adelic decomposition for `γ'_j := orbitElem j * (orbitElem j₀)⁻¹`.
4. `moebius_scalar_mem_integralAdeles`: integrality of the scaling idele `c_j`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits MonoidalCategory NumberField Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section AdelicCoords

variable {F : Type} [Field F] [NumberField F]

/-- Adelic coordinate vector `![v 0, (P.ϖ c)⁻¹ * v 1] ∈ (𝔸ᶠ)²` aligned with `polarizationLattice (P.t c)`. -/
def toAdel (P : PolarizationData F) (c : NarrowClassGroup F) (v : Fin 2 → F) :
    Fin 2 → 𝔸ᶠ[𝓞 F, F] :=
  ![algebraMap F 𝔸ᶠ[𝓞 F, F] (v 0),
    (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1)]

lemma toAdel_add (P : PolarizationData F) (c : NarrowClassGroup F) (u v : Fin 2 → F) :
    toAdel P c (u + v) = toAdel P c u + toAdel P c v := by
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [toAdel, mul_add]

lemma toAdel_sub (P : PolarizationData F) (c : NarrowClassGroup F) (u v : Fin 2 → F) :
    toAdel P c (u - v) = toAdel P c u - toAdel P c v := by
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [toAdel, mul_sub]

lemma toAdel_smul (P : PolarizationData F) (c : NarrowClassGroup F) (a : F) (v : Fin 2 → F) :
    toAdel P c (a • v) = (algebraMap F 𝔸ᶠ[𝓞 F, F] a) • toAdel P c v := by
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp [toAdel]
  · simp [toAdel]; ring

lemma mem_polarizationLattice_iff_toAdel (P : PolarizationData F) (c : NarrowClassGroup F)
    (v : Fin 2 → F) :
    v ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∀ i : Fin 2, toAdel P c v i ∈ integralAdeles (𝓞 F) F := by
  rw [mem_polarizationLattice]
  constructor
  · rintro ⟨h0, h1⟩ i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · change algebraMap F 𝔸ᶠ[𝓞 F, F] (v 0) ∈ integralAdeles (𝓞 F) F
      have h1' : v 0 ∈ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := h0
      simpa using (mem_finiteAdelicIdeal_iff (1 : 𝔸ᶠ[𝓞 F, F]ˣ) (map_one _)).mp
        ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr h1')
    · change (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1) ∈
        integralAdeles (𝓞 F) F
      have h1' : v 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by simpa [periodIdeal] using h1
      exact (mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mp
        ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr h1')
  · intro h
    refine ⟨?_, ?_⟩
    · change v 0 ∈ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
      rw [← algebraMap_mem_finiteAdelicIdeal_iff]
      exact (mem_finiteAdelicIdeal_iff (1 : 𝔸ᶠ[𝓞 F, F]ˣ) (map_one _)).mpr (by simpa [toAdel] using h 0)
    · suffices h1 : v 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) by simpa [periodIdeal] using h1
      rw [← algebraMap_mem_finiteAdelicIdeal_iff, periodIdeal]
      exact (mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mpr (by simpa [toAdel] using h 1)

private def adelDiag (P : PolarizationData F) (c : NarrowClassGroup F) :
    Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  Matrix.diagonal ![1, (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])]

private lemma toAdel_eq_vecMul_adelDiag (P : PolarizationData F) (c : NarrowClassGroup F) (v : Fin 2 → F) :
    toAdel P c v = (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (v i)) ᵥ* adelDiag P c := by
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    simp [toAdel, adelDiag, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma componentRep_val_eq_smul_adelDiag (P : PolarizationData F) (c : NarrowClassGroup F) :
    ((componentRep P c : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) • adelDiag P c := by
  ext i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp [componentRep, adelDiag, diagGL]
  · simp [componentRep, adelDiag, diagGL]
  · simp [componentRep, adelDiag, diagGL]
  · simp [componentRep, adelDiag, diagGL, ← Units.val_mul]

/-- Exact adelic transformation formula for `v ↦ (s₁ : F) • (v ᵥ* γ'⁻¹)` under
`diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹`. -/
theorem toAdel_moebius_eq (P : PolarizationData F) (c₁ c_q : NarrowClassGroup F)
    {γ' : GL (Fin 2) F} {u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {s' : 𝔸ᶠ[𝓞 F, F]ˣ}
    (hdecomp : diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹)
    {s₁ : ℕ} (hs₁ : s₁ ≠ 0) (v : Fin 2 → F) :
    let c_j : 𝔸ᶠ[𝓞 F, F]ˣ :=
      unitEmbedding (𝓞 F) F (Units.mk0 (s₁ : F) (Nat.cast_ne_zero.mpr hs₁)) *
        P.ϖ c₁ * (P.ϖ c_q)⁻¹ * s'
    toAdel P c_q ((s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) =
      (c_j : 𝔸ᶠ[𝓞 F, F]) •
        (toAdel P c₁ v ᵥ* ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
  intro c_j
  have hrel : diagEmb γ'⁻¹ * componentRep P c_q = componentRep P c₁ * scalarGL s' * u'⁻¹ := by
    have h1 := congrArg (fun z ↦ diagEmb γ'⁻¹ * z * scalarGL s' * u'⁻¹) hdecomp
    have hL : diagEmb γ'⁻¹ * (diagEmb γ' * componentRep P c₁) * scalarGL s' * u'⁻¹ =
        componentRep P c₁ * scalarGL s' * u'⁻¹ := by
      simp only [← mul_assoc]; rw [← map_mul, inv_mul_cancel, map_one, one_mul]
    have hR : diagEmb γ'⁻¹ * (componentRep P c_q * u' * (scalarGL s')⁻¹) * scalarGL s' * u'⁻¹ =
        diagEmb γ'⁻¹ * componentRep P c_q := by
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    exact hR.symm.trans (h1.symm.trans hL)
  have hmat : ((diagEmb γ'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * adelDiag P c_q =
      ((P.ϖ c₁ * (P.ϖ c_q)⁻¹ * s' : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
        (adelDiag P c₁ * ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    have hv := congrArg Units.val hrel
    simp only [Units.val_mul, componentRep_val_eq_smul_adelDiag] at hv
    have hsc : ((scalarGL s' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        (s' : 𝔸ᶠ[𝓞 F, F]) • (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      ext i j; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        simp [scalarGL]
    rw [hsc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul] at hv
    have hmul := congrArg ((((P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • ·) hv
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_smul] at hmul
    convert hmul using 2
    simp only [Units.val_mul]; ring
  have hvec : (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F]
        ((v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) i)) =
      (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (v i)) ᵥ*
        ((diagEmb γ'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    funext i
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul, diagEmb,
      Matrix.GeneralLinearGroup.map_apply]
  rw [toAdel_smul, toAdel_eq_vecMul_adelDiag, hvec, Matrix.vecMul_vecMul, hmat, Matrix.vecMul_smul,
    smul_smul, ← Matrix.vecMul_vecMul, ← toAdel_eq_vecMul_adelDiag]
  congr 1
  simp only [c_j, Units.val_mul, unitEmbedding_apply, Units.val_mk0]; ring

variable [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Relative adelic decomposition for `γ'_j := orbitElem j * (orbitElem j₀)⁻¹`. -/
theorem orbitElem_rel_adelic_decomp (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j₀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    ∃ (u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (s' : 𝔸ᶠ[𝓞 F, F]ˣ),
      u' ∈ K1 𝔫 ∧
      diagEmb (orbitElem M 𝔫 c₀ j.1 j.2 * (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹) *
          componentRep P (orbitClass 𝔫 c₀ j₀.2) =
        componentRep P (orbitClass 𝔫 c₀ j.2) * u' * (scalarGL s')⁻¹ := by
  obtain ⟨u_j, s_j, hu_j, hj⟩ := orbitElem_adelic_decomp M 𝔫 c₀ j.1 j.2
  obtain ⟨u_0, s_0, hu_0, h0⟩ := orbitElem_adelic_decomp M 𝔫 c₀ j₀.1 j₀.2
  refine ⟨u_j * u_0⁻¹, s_j * s_0⁻¹, (K1 𝔫).mul_mem hu_j ((K1 𝔫).inv_mem hu_0), ?_⟩
  have h0_inv : diagEmb (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹ * componentRep P (orbitClass 𝔫 c₀ j₀.2) =
      componentRep P c₀ * scalarGL s_0 * u_0⁻¹ := by
    have h1 := congrArg (fun z ↦ diagEmb (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹ * z * scalarGL s_0 * u_0⁻¹) h0
    have hL : diagEmb (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹ *
        (diagEmb (orbitElem M 𝔫 c₀ j₀.1 j₀.2) * componentRep P c₀) * scalarGL s_0 * u_0⁻¹ =
        componentRep P c₀ * scalarGL s_0 * u_0⁻¹ := by
      simp only [← mul_assoc]; rw [← map_mul, inv_mul_cancel, map_one, one_mul]
    have hR : diagEmb (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹ *
        (componentRep P (orbitClass 𝔫 c₀ j₀.2) * u_0 * (scalarGL s_0)⁻¹) * scalarGL s_0 * u_0⁻¹ =
        diagEmb (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹ * componentRep P (orbitClass 𝔫 c₀ j₀.2) := by
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    exact hR.symm.trans (h1.symm.trans hL)
  calc diagEmb (orbitElem M 𝔫 c₀ j.1 j.2 * (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹) *
        componentRep P (orbitClass 𝔫 c₀ j₀.2)
      = diagEmb (orbitElem M 𝔫 c₀ j.1 j.2) *
          (diagEmb (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹ * componentRep P (orbitClass 𝔫 c₀ j₀.2)) := by
        rw [map_mul, mul_assoc]
    _ = (diagEmb (orbitElem M 𝔫 c₀ j.1 j.2) * componentRep P c₀) * scalarGL s_0 * u_0⁻¹ := by
        rw [h0_inv]; simp only [mul_assoc]
    _ = componentRep P (orbitClass 𝔫 c₀ j.2) * u_j * (scalarGL s_j)⁻¹ * scalarGL s_0 * u_0⁻¹ := by
        rw [hj]
    _ = componentRep P (orbitClass 𝔫 c₀ j.2) * (u_j * u_0⁻¹) * (scalarGL (s_j * s_0⁻¹))⁻¹ := by
        rw [map_mul, map_inv, mul_inv_rev, inv_inv]
        have hc1 : scalarGL s_0 * u_0⁻¹ = u_0⁻¹ * scalarGL s_0 := (scalarGL_comm s_0 u_0⁻¹).symm
        have hc2 : (scalarGL s_j)⁻¹ * u_0⁻¹ = u_0⁻¹ * (scalarGL s_j)⁻¹ := by
          rw [← map_inv]; exact (scalarGL_comm s_j⁻¹ u_0⁻¹).symm
        calc componentRep P (orbitClass 𝔫 c₀ j.2) * u_j * (scalarGL s_j)⁻¹ * scalarGL s_0 * u_0⁻¹
            = componentRep P (orbitClass 𝔫 c₀ j.2) * u_j * (scalarGL s_j)⁻¹ * (scalarGL s_0 * u_0⁻¹) := by
              simp only [mul_assoc]
          _ = componentRep P (orbitClass 𝔫 c₀ j.2) * u_j * ((scalarGL s_j)⁻¹ * u_0⁻¹) * scalarGL s_0 := by
              rw [hc1]; simp only [mul_assoc]
          _ = componentRep P (orbitClass 𝔫 c₀ j.2) * (u_j * u_0⁻¹) * ((scalarGL s_j)⁻¹ * scalarGL s_0) := by
              rw [hc2]; simp only [mul_assoc]
          _ = componentRep P (orbitClass 𝔫 c₀ j.2) * (u_j * u_0⁻¹) * (scalarGL s_0 * (scalarGL s_j)⁻¹) := by
              congr 1; rw [← map_inv, ← map_mul, ← map_mul, mul_comm]

omit [NumberField.IsTotallyReal F] in
/-- The scalar idele `c_j := s₁ * ϖ_{c₁} * ϖ_{c_q}⁻¹ * s'` is integral whenever `s₁ • (Λ_{c₁} ᵥ* γ'⁻¹) ⊆ Λ_{c_q}`. -/
lemma moebius_scalar_mem_integralAdeles (P : PolarizationData F) (c₁ c_q : NarrowClassGroup F)
    {γ' : GL (Fin 2) F} {u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {s' : 𝔸ᶠ[𝓞 F, F]ˣ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hu' : u' ∈ K1 𝔫)
    (hdecomp : diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹)
    {s₁ : ℕ} (hs₁ : s₁ ≠ 0)
    (hs₁_lat : ∀ v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F),
      (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F)) :
    let c_j : 𝔸ᶠ[𝓞 F, F]ˣ :=
      unitEmbedding (𝓞 F) F (Units.mk0 (s₁ : F) (Nat.cast_ne_zero.mpr hs₁)) *
        P.ϖ c₁ * (P.ϖ c_q)⁻¹ * s'
    (c_j : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
  intro c_j
  obtain ⟨hu'_int, -, -, -⟩ := mem_level1_iff.mp hu'
  have h10 : ![1, 0] ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F) :=
    mem_polarizationLattice.mpr ⟨FractionalIdeal.one_mem_one _, Submodule.zero_mem _⟩
  have him := (mem_polarizationLattice_iff_toAdel P c_q _).mp (hs₁_lat _ h10)
  rw [toAdel_moebius_eq P c₁ c_q hdecomp hs₁ ![1, 0]] at him
  have hmul : (c_j : 𝔸ᶠ[𝓞 F, F]) =
      (((c_j : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₁ ![1, 0] ᵥ*
          ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))) 0) *
        ((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 +
      (((c_j : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₁ ![1, 0] ᵥ*
          ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))) 1) *
        ((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
    have hid := congrFun (congrFun u'.inv_mul 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hid
    simp only [Pi.smul_apply, smul_eq_mul, toAdel, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, mul_zero, one_mul]
    linear_combination (c_j : 𝔸ᶠ[𝓞 F, F]) * hid.symm
  rw [hmul]
  exact add_mem (mul_mem (him 0) (hu'_int 0 0)) (mul_mem (him 1) (hu'_int 1 0))

end AdelicCoords

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
