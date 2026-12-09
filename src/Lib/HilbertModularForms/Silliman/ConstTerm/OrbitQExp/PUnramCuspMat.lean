module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# `p`-Unramified Cusp Matrices & Ideal Ratio Bounds (`PUnramCuspMat`)

Defines `IsPUnramCuspMat P p 𝔫 c γ` (adelic factorization `diagEmb γ = componentRep P c * M * diagGL x₁ x₂`
with `M ∈ M₂(Ô)`, `det M ∈ Ôˣ`, `M 1 0 ∈ (pPartIdeal p 𝔫) · Ô`) and proves:
- `isPUnramCuspMat_ratios`: global ideal memberships `βc/Δ ∈ 𝔓`, `αβ/Δ ∈ periodIdeal P c`,
  and `cδ/Δ ∈ (periodIdeal P c)⁻¹ * 𝔓` (ALL primes including `p = 2` and ramified `p ∣ discr F`!).
- `isPUnramCuspMat_orbitElem_mul_inv`: holds for every standard `∞`-cusp factor matrix `γ_k * γ_j⁻¹`.
- `isPUnramCuspMat_e12_mul`: preserved under left-multiplication by `E12 (-m)` for `m ∈ periodIdeal P c`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section PUnramCuspMat

variable {F : Type} [Field F] [NumberField F]

/-- Adelic characterization of a matrix `γ ∈ GL₂⁺(F)` representing a `p`-unramified cusp at
component `c`: `diagEmb γ = componentRep P c * M * diagGL x₁ x₂` with `M` integral, unit
determinant, and `(1, 0)`-entry in `completedIdeal F (pPartIdeal p 𝔫).1`. -/
def IsPUnramCuspMat (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (γ : GL (Fin 2) F) : Prop :=
  γ ∈ GL2Plus F ∧
  ∃ (M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (x₁ x₂ : 𝔸ᶠ[𝓞 F, F]ˣ),
    diagEmb γ = componentRep P c * M * diagGL x₁ x₂ ∧
    (∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F) ∧
    M.det ∈ integralUnits (𝓞 F) F ∧
    ∃ h10 : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ integralAdeles (𝓞 F) F,
      (⟨_, h10⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F (pPartIdeal p 𝔫).1

/-- Helper converting completed-ideal membership of `w⁻¹ * algebraMap x` to `x ∈ J * I`. -/
lemma mem_mul_of_completedIdeal {I : (Ideal (𝓞 F))⁰} {x : F}
    {w : 𝔸ᶠ[𝓞 F, F]ˣ} {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hw : toFractionalIdeal w = J)
    (hx_int : (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] x) ∈
      integralAdeles (𝓞 F) F)
    (hx_c : (⟨_, hx_int⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F I.1) :
    x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) * (I.1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hI0 : I.1 ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero I.2
  have hfa := (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hI0 ⟨_, hx_int⟩).mpr hx_c
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F I)
  rw [mem_finiteAdelicIdeal_iff t ht, ← mul_assoc,
    show (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) =
      (((w * t)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) from by simp [mul_inv_rev],
    ← mem_finiteAdelicIdeal_iff (w * t) (by rw [map_mul, hw, ht]),
    algebraMap_mem_finiteAdelicIdeal_iff] at hfa
  simpa using hfa

/-- Inverse of `componentRep P c` is `diagGL (P.ϖ c)⁻¹ 1`. -/
lemma componentRep_inv_eq (P : PolarizationData F) (c : NarrowClassGroup F) :
    (componentRep P c)⁻¹ = diagGL (P.ϖ c)⁻¹ 1 := by
  apply inv_eq_of_mul_eq_one_right
  simp only [componentRep, diagGL, ← map_mul]
  convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
  ext i; fin_cases i <;> simp

/-- Global ideal memberships of `βc/Δ`, `αβ/Δ`, `cδ/Δ` for ANY `IsPUnramCuspMat`. -/
theorem isPUnramCuspMat_ratios {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {γ : GL (Fin 2) F} (h : IsPUnramCuspMat P p 𝔫 c γ) :
    let α := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
    let β := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
    let g := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    let δ := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
    let Δ : F := (γ.det : F)
    β * g / Δ ∈ ((pPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) ∧
    α * β / Δ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ∧
    g * δ / Δ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      ((pPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) := by
  intro α β g δ Δ
  obtain ⟨-, M, x₁, x₂, hfac, hMint, hMdet, h10int, h10c⟩ := h
  have hentry (i j : Fin 2) :
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) i j) =
        ((componentRep P c : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i i) *
          (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j *
          ((diagGL x₁ x₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) j j) := by
    have hm := congrArg (fun u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) hfac
    change algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) i j) =
      ((componentRep P c : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (diagGL x₁ x₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j at hm
    rw [hm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [componentRep, diagGL, TauCeti.diagGL_apply]
  have hdetA : algebraMap F 𝔸ᶠ[𝓞 F, F] Δ =
      (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (M.det : 𝔸ᶠ[𝓞 F, F]) * (x₁ : 𝔸ᶠ[𝓞 F, F]) * (x₂ : 𝔸ᶠ[𝓞 F, F]) := by
    have hd := congrArg (fun u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (u.det : 𝔸ᶠ[𝓞 F, F])) hfac
    have hdiag : ((diagGL x₁ x₂).det : 𝔸ᶠ[𝓞 F, F]) = (x₁ : 𝔸ᶠ[𝓞 F, F]) * (x₂ : 𝔸ᶠ[𝓞 F, F]) := by
      simp [diagGL, TauCeti.det_diagGL]
    have hcomp : ((componentRep P c).det : 𝔸ᶠ[𝓞 F, F]) = (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) := by
      simp [componentRep, diagGL, TauCeti.det_diagGL]
    have hL : ((diagEmb γ).det : 𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] Δ := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      change algebraMap F 𝔸ᶠ[𝓞 F, F] α * algebraMap F 𝔸ᶠ[𝓞 F, F] δ -
          algebraMap F 𝔸ᶠ[𝓞 F, F] β * algebraMap F 𝔸ᶠ[𝓞 F, F] g = _
      rw [← map_mul, ← map_mul, ← map_sub]
      congr 1; rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply γ).symm
    rw [← hL, hd, map_mul, map_mul, Units.val_mul, Units.val_mul, hcomp, hdiag]; ring
  have hαA : algebraMap F 𝔸ᶠ[𝓞 F, F] α = (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (x₁ : 𝔸ᶠ[𝓞 F, F]) := by
    simpa [componentRep, diagGL, TauCeti.diagGL_apply] using hentry 0 0
  have hβA : algebraMap F 𝔸ᶠ[𝓞 F, F] β = (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 * (x₂ : 𝔸ᶠ[𝓞 F, F]) := by
    simpa [componentRep, diagGL, TauCeti.diagGL_apply] using hentry 0 1
  have hgA : algebraMap F 𝔸ᶠ[𝓞 F, F] g = (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (x₁ : 𝔸ᶠ[𝓞 F, F]) := by
    simpa [componentRep, diagGL, TauCeti.diagGL_apply] using hentry 1 0
  have hδA : algebraMap F 𝔸ᶠ[𝓞 F, F] δ = (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 * (x₂ : 𝔸ᶠ[𝓞 F, F]) := by
    simpa [componentRep, diagGL, TauCeti.diagGL_apply] using hentry 1 1
  have hu_mul (u : 𝔸ᶠ[𝓞 F, F]ˣ) : (u : 𝔸ᶠ[𝓞 F, F]) * ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu_inv_mul (u : 𝔸ᶠ[𝓞 F, F]ˣ) : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (u : 𝔸ᶠ[𝓞 F, F]) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hΔ_inv : algebraMap F 𝔸ᶠ[𝓞 F, F] Δ⁻¹ =
      ((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) := by
    have hmul : algebraMap F 𝔸ᶠ[𝓞 F, F] Δ *
        (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) = 1 := by
      rw [hdetA]
      calc (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (M.det : 𝔸ᶠ[𝓞 F, F]) * (x₁ : 𝔸ᶠ[𝓞 F, F]) * (x₂ : 𝔸ᶠ[𝓞 F, F]) *
            (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ))
          = ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * ((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
            ((M.det : 𝔸ᶠ[𝓞 F, F]) * ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
            ((x₁ : 𝔸ᶠ[𝓞 F, F]) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
            ((x₂ : 𝔸ᶠ[𝓞 F, F]) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) := by ring
        _ = 1 := by rw [hu_mul, hu_mul, hu_mul, hu_mul]; ring
    have h1 : algebraMap F 𝔸ᶠ[𝓞 F, F] Δ * algebraMap F 𝔸ᶠ[𝓞 F, F] Δ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ γ.det.ne_zero, map_one]
    have h2 := congrArg (algebraMap F 𝔸ᶠ[𝓞 F, F] Δ⁻¹ * ·) (hmul.trans h1.symm)
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ γ.det.ne_zero, map_one, one_mul,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ γ.det.ne_zero, map_one, one_mul] at h2
    exact h2.symm
  have hMdet_inv_int : ((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralUnits_iff_val_mem_and_inv_mem.mp hMdet).2
  have hbc_eq : algebraMap F 𝔸ᶠ[𝓞 F, F] (β * g / Δ) =
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 *
        ((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
    rw [div_eq_mul_inv, map_mul, map_mul, hβA, hgA, hΔ_inv]
    calc (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 * (x₂ : 𝔸ᶠ[𝓞 F, F]) *
          ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (x₁ : 𝔸ᶠ[𝓞 F, F])) *
          (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ))
        = ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 *
            ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
          ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * ((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
          ((x₁ : 𝔸ᶠ[𝓞 F, F]) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
          ((x₂ : 𝔸ᶠ[𝓞 F, F]) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) := by ring
      _ = _ := by rw [hu_mul, hu_mul, hu_mul]; ring
  have hαβ_eq : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (α * β / Δ) =
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 *
        ((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
    rw [div_eq_mul_inv, map_mul, map_mul, hαA, hβA, hΔ_inv]
    calc (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (x₁ : 𝔸ᶠ[𝓞 F, F]) *
            ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 * (x₂ : 𝔸ᶠ[𝓞 F, F])) *
            (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)))
        = ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 *
            ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
          ((((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (P.ϖ c : 𝔸ᶠ[𝓞 F, F])) *
            ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * ((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ))) *
          ((x₁ : 𝔸ᶠ[𝓞 F, F]) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
          ((x₂ : 𝔸ᶠ[𝓞 F, F]) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) := by ring
      _ = _ := by rw [hu_inv_mul, hu_mul, hu_mul, hu_mul]; ring
  have hgδ_eq : (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (g * δ / Δ) =
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 *
        ((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
    rw [div_eq_mul_inv, map_mul, map_mul, hgA, hδA, hΔ_inv]
    calc (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) *
          ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (x₁ : 𝔸ᶠ[𝓞 F, F]) *
            ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 * (x₂ : 𝔸ᶠ[𝓞 F, F])) *
            (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)))
        = ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 *
            ((M.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
          ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * ((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
          ((x₁ : 𝔸ᶠ[𝓞 F, F]) * (x₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) *
          ((x₂ : 𝔸ᶠ[𝓞 F, F]) * (x₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)) := by ring
      _ = _ := by rw [hu_mul, hu_mul, hu_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hbc_int : ((1⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (β * g / Δ) ∈
        integralAdeles (𝓞 F) F := by
      rw [inv_one, Units.val_one, one_mul, hbc_eq]
      exact mul_mem (mul_mem (hMint 0 1) h10int) hMdet_inv_int
    have hbc_c : (⟨_, hbc_int⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F (pPartIdeal p 𝔫).1 := by
      have heq : (⟨_, hbc_int⟩ : integralAdeles (𝓞 F) F) =
          ⟨_, hMint 0 1⟩ * ⟨_, h10int⟩ * ⟨_, hMdet_inv_int⟩ := Subtype.ext (by simp [hbc_eq])
      rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h10c)
    simpa [one_mul] using mem_mul_of_completedIdeal (w := 1) (J := 1) (map_one _) hbc_int hbc_c
  · have hαβ_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (α * β / Δ) ∈
        integralAdeles (𝓞 F) F := by
      rw [hαβ_eq]; exact mul_mem (mul_mem (hMint 0 0) (hMint 0 1)) hMdet_inv_int
    exact (algebraMap_mem_finiteAdelicIdeal_iff (periodIdeal P c) _).mp
      ((mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mpr hαβ_int)
  · have hgδ_int : ((((P.ϖ c)⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (g * δ / Δ) ∈
        integralAdeles (𝓞 F) F := by
      rw [inv_inv, hgδ_eq]; exact mul_mem (mul_mem h10int (hMint 1 1)) hMdet_inv_int
    have hgδ_c : (⟨_, hgδ_int⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F (pPartIdeal p 𝔫).1 := by
      have heq : (⟨_, hgδ_int⟩ : integralAdeles (𝓞 F) F) =
          ⟨_, h10int⟩ * ⟨_, hMint 1 1⟩ * ⟨_, hMdet_inv_int⟩ := Subtype.ext (by simp [hgδ_eq])
      rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h10c)
    have hmem := mem_mul_of_completedIdeal (w := (P.ϖ c)⁻¹) (J := (periodIdeal P c)⁻¹)
      (by rw [map_inv, P.toFractionalIdeal_ϖ c]; rfl) hgδ_int hgδ_c
    rwa [Units.val_inv_eq_inv_val] at hmem

/-- Standard `∞`-cusp factor matrices `γ_k * γ_j⁻¹` satisfy `IsPUnramCuspMat`. -/
theorem isPUnramCuspMat_orbitElem_mul_inv [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (k j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2)
      (orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹) := by
  obtain ⟨uk, sk, huk, hk_dec⟩ := orbitElem_adelic_decomp M 𝔫 c₀ k.1 k.2
  obtain ⟨uj, sj, huj, hj_dec⟩ := orbitElem_adelic_decomp M 𝔫 c₀ j.1 j.2
  have hγ_pos : orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹ ∈ GL2Plus F :=
    mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2) (inv_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2))
  have hfac : diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹) =
      componentRep P (orbitClass 𝔫 c₀ k.2) * (uk * uj⁻¹) *
        diagGL (sk⁻¹ * sj * (P.ϖ (orbitClass 𝔫 c₀ j.2))⁻¹) (sk⁻¹ * sj) := by
    have hj_inv' : (componentRep P c₀)⁻¹ * diagEmb (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹ =
        scalarGL sj * uj⁻¹ * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹ := by
      have h1 := congrArg Inv.inv hj_dec
      simpa [mul_inv_rev, map_inv, inv_inv, mul_assoc] using h1
    have hdiag_eq : scalarGL (sk⁻¹ * sj) * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹ =
        diagGL (sk⁻¹ * sj * (P.ϖ (orbitClass 𝔫 c₀ j.2))⁻¹) (sk⁻¹ * sj) := by
      have hsc (z : 𝔸ᶠ[𝓞 F, F]ˣ) : scalarGL z = diagGL z z := by
        apply Units.ext; apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
          simp [scalarGL, diagGL]
      rw [hsc (sk⁻¹ * sj), componentRep_inv_eq]
      simp only [diagGL, ← map_mul]; congr 1; ext i; fin_cases i <;> simp
    calc diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹)
        = (diagEmb (orbitElem M 𝔫 c₀ k.1 k.2) * componentRep P c₀) *
            ((componentRep P c₀)⁻¹ * diagEmb (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹) := by
          rw [map_mul]; group
      _ = (componentRep P (orbitClass 𝔫 c₀ k.2) * uk * (scalarGL sk)⁻¹) *
            (scalarGL sj * uj⁻¹ * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹) := by
          rw [hk_dec, hj_inv']
      _ = componentRep P (orbitClass 𝔫 c₀ k.2) * (uk * uj⁻¹) *
            (scalarGL (sk⁻¹ * sj) * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹) := by
          rw [← map_inv scalarGL]
          have hc1 : scalarGL sk⁻¹ * (scalarGL sj * uj⁻¹) = uj⁻¹ * scalarGL (sk⁻¹ * sj) := by
            rw [← mul_assoc, ← map_mul scalarGL, scalarGL_comm]
          calc componentRep P (orbitClass 𝔫 c₀ k.2) * uk * scalarGL sk⁻¹ *
                (scalarGL sj * uj⁻¹ * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹)
              = componentRep P (orbitClass 𝔫 c₀ k.2) * uk * (scalarGL sk⁻¹ * (scalarGL sj * uj⁻¹)) *
                  (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹ := by group
            _ = _ := by rw [hc1]; group
      _ = _ := by rw [hdiag_eq]
  have hu : uk * uj⁻¹ ∈ K1 𝔫 := mul_mem huk (inv_mem huj)
  obtain ⟨hMint, hMinv, h10, -⟩ := mem_level1_iff.mp hu
  have hdet_int : (uk * uj⁻¹).det ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem]
    refine ⟨?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact sub_mem (mul_mem (hMint 0 0) (hMint 1 1)) (mul_mem (hMint 0 1) (hMint 1 0))
    · rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact sub_mem (mul_mem (hMinv 0 0) (hMinv 1 1)) (mul_mem (hMinv 0 1) (hMinv 1 0))
  have h𝔫_le_P : 𝔫.1 ≤ (pPartIdeal p 𝔫).1 := by
    rw [congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1]; exact Ideal.mul_le_right
  exact ⟨hγ_pos, uk * uj⁻¹, _, _, hfac, hMint, hdet_int, hMint 1 0, completedIdeal_mono F h𝔫_le_P h10⟩

/-- Left multiplication by `E12 (-m)` preserves `IsPUnramCuspMat` when `m ∈ periodIdeal P c`. -/
theorem isPUnramCuspMat_e12_mul [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    {γ : GL (Fin 2) F} (h : IsPUnramCuspMat P p 𝔫 c γ) {m : ℕ}
    (hm : (m : F) ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
    IsPUnramCuspMat P p 𝔫 c (E12 (-(m : F)) * γ) := by
  obtain ⟨hγ, M, x₁, x₂, hfac, hMint, hMdet, h10int, h10c⟩ := h
  let u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    (componentRep P c)⁻¹ * diagEmb (E12 (-(m : F))) * componentRep P c
  have hu_mat : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![1, (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (-(m : F)); 0, 1] := by
    have hci := componentRep_inv_eq P c
    apply Matrix.ext; intro i j
    change ((↑(componentRep P c)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
      (↑(diagEmb (E12 (-(m : F)))) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
      (↑(componentRep P c) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j = _
    rw [hci]
    have hde (r s : Fin 2) : (↑(diagEmb (E12 (-(m : F)))) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((E12 (-(m : F)) : Matrix (Fin 2) (Fin 2) F) r s) := rfl
    fin_cases i <;> fin_cases j <;>
      simp [componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, hde, E12_coe]
  have hm_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (-(m : F)) ∈
      integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mp
      ((algebraMap_mem_finiteAdelicIdeal_iff (periodIdeal P c) (-(m : F))).mpr (Submodule.neg_mem _ hm))
  have hu_int (i j : Fin 2) : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hu_mat]
    fin_cases i <;> fin_cases j
    · exact one_mem _
    · exact hm_int
    · exact zero_mem _
    · exact one_mem _
  have hu_det : u.det = 1 := Units.ext <| by rw [Matrix.GeneralLinearGroup.val_det_apply, hu_mat]; simp
  refine ⟨mul_mem (E12_mem_GL2Plus _) hγ, u * M, x₁, x₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hfac]; dsimp only [u]; group
  · intro i j; change ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu_int i 0) (hMint 0 j)) (mul_mem (hu_int i 1) (hMint 1 j))
  · rw [map_mul, hu_det, one_mul]; exact hMdet
  · change ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 ∈ _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hu_mat]; simpa using h10int
  · have h10eq : ((u * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
        (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
      change ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, hu_mat]; simp
    convert h10c using 1; exact Subtype.ext h10eq

end PUnramCuspMat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
