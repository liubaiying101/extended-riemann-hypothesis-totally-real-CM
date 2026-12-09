module

public import Lib.HilbertGalois.Carayol.CarayolOrbital1D
import Mathlib.Tactic.Lemma

/-!
# Cayley Coordinate at an Elliptic Fixed Point (`CarayolKugaSatoChartCayley`)

Base part of the linearized Woods Hole coincidence chart: on the Cayley coordinate
`ζ ↦ (z₀ - conj z₀ * ζ) / (1 - ζ)` centred at a fixed point `z₀ ∈ ℍ` of `g ∈ GL₂(ℝ)⁺`,

* `carayolCayley_smul`: `g` acts by the exact rotation `ζ ↦ (conj ξ / ξ) * ζ`, `ξ = denom g z₀`,
* `carayolCayley_denom`: the automorphy factor is `denom g z(ζ) = (ξ - conj ξ * ζ) / (1 - ζ)`,
* `carayolCayley_smul_ellipticMultiplier`, `carayolCayley_denom_ellipticMultiplier`: the same
  statements at the rotated point `z(λ ζ)`, `λ = ellipticMultiplier g z₀`,
* `analyticAt_carayolCayley`, `eventually_carayolCayley_im_pos`, `carayolCayleyInv_cayley`,
  `differentiableAt_carayolCayleyInv`: the coordinate is a local biholomorphism into `ℍ` at `0`.
-/

@[expose] public section

noncomputable section

open Complex UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section Cayley

/-- Cayley coordinate `ζ ↦ (z₀ - conj z₀ * ζ) / (1 - ζ)` centred at `z₀ ∈ ℍ`. -/
def carayolCayley (z₀ : UpperHalfPlane) (ζ : ℂ) : ℂ :=
  ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * ζ) / (1 - ζ)

/-- Inverse Cayley coordinate `z ↦ (z - z₀) / (z - conj z₀)`. -/
def carayolCayleyInv (z₀ : UpperHalfPlane) (z : ℂ) : ℂ :=
  (z - (z₀ : ℂ)) / (z - starRingEnd ℂ (z₀ : ℂ))

variable (z₀ : UpperHalfPlane)

lemma carayolCayley_zero : carayolCayley z₀ 0 = z₀ := by simp [carayolCayley]

lemma carayol_coe_sub_conj_ne_zero : (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
  have hpos : 0 < (z₀ : ℂ).im := z₀.im_pos
  linarith

lemma analyticAt_carayolCayley : AnalyticAt ℂ (carayolCayley z₀) 0 := by
  have h : AnalyticAt ℂ (fun ζ : ℂ ↦ ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * ζ) / (1 - ζ)) 0 :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) (by simp)
  exact h

lemma eventually_carayolCayley_im_pos : ∀ᶠ ζ in nhds (0 : ℂ), 0 < (carayolCayley z₀ ζ).im := by
  have hcont := (analyticAt_carayolCayley z₀).continuousAt
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact hcont.preimage_mem_nhds (hopen.mem_nhds (by
    rw [carayolCayley_zero]; exact z₀.im_pos))

lemma carayolCayley_mul_one_sub {ζ : ℂ} (h1 : 1 - ζ ≠ 0) :
    carayolCayley z₀ ζ * (1 - ζ) = (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * ζ :=
  div_mul_cancel₀ _ h1

lemma carayolCayleyInv_cayley {ζ : ℂ} (h1 : 1 - ζ ≠ 0) :
    carayolCayleyInv z₀ (carayolCayley z₀ ζ) = ζ := by
  have h2 := carayol_coe_sub_conj_ne_zero z₀
  have hA : carayolCayley z₀ ζ - (z₀ : ℂ) =
      ζ * ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (1 - ζ) := by
    rw [carayolCayley]; field_simp; ring
  have hB : carayolCayley z₀ ζ - starRingEnd ℂ (z₀ : ℂ) =
      ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (1 - ζ) := by
    rw [carayolCayley]; field_simp; ring
  rw [carayolCayleyInv, hA, hB]; field_simp

lemma differentiableAt_carayolCayleyInv : DifferentiableAt ℂ (carayolCayleyInv z₀) (z₀ : ℂ) := by
  have h : DifferentiableAt ℂ (fun z : ℂ ↦ (z - (z₀ : ℂ)) / (z - starRingEnd ℂ (z₀ : ℂ)))
      (z₀ : ℂ) :=
    (differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _)
      (carayol_coe_sub_conj_ne_zero z₀)
  exact h

/-- Automorphy factor on the Cayley coordinate:
`denom g z(ζ) * (1 - ζ) = denom g z₀ - conj (denom g z₀) * ζ`. -/
theorem carayolCayley_denom (g : GL (Fin 2) ℝ) {ζ : ℂ} (h1 : 1 - ζ ≠ 0) :
    denom g (carayolCayley z₀ ζ) * (1 - ζ) =
      denom g z₀ - starRingEnd ℂ (denom g z₀) * ζ := by
  have hZ := carayolCayley_mul_one_sub z₀ h1
  have hconj : starRingEnd ℂ (denom g z₀) =
      (g 1 0 : ℂ) * starRingEnd ℂ (z₀ : ℂ) + g 1 1 := by simp [denom]
  rw [hconj]
  simp only [denom]
  linear_combination (g 1 0 : ℂ) * hZ

/-- **Exact linearization of an elliptic Möbius map**: if `g ∈ GL₂(ℝ)⁺` fixes `z₀`, then on the
Cayley coordinate `g • z(ζ) = z((conj ξ / ξ) * ζ)` with `ξ = denom g z₀`. -/
theorem carayolCayley_smul {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) (hfix : g • z₀ = z₀)
    {ζ : ℂ} (h1 : 1 - ζ ≠ 0) (hζ : 0 < (carayolCayley z₀ ζ).im)
    (h2 : denom g z₀ - starRingEnd ℂ (denom g z₀) * ζ ≠ 0) :
    ((g • (⟨carayolCayley z₀ ζ, hζ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) =
      carayolCayley z₀ (starRingEnd ℂ (denom g z₀) / denom g z₀ * ζ) := by
  have hξ : denom g z₀ ≠ 0 := denom_ne_zero g z₀
  have hnum₀ : num g z₀ = (z₀ : ℂ) * denom g z₀ := by
    have h := coe_smul_of_det_pos hdet z₀
    rw [hfix] at h
    exact ((eq_div_iff hξ).mp h).symm
  have hZ := carayolCayley_mul_one_sub z₀ h1
  have hden := carayolCayley_denom z₀ g h1
  have hnum : num g (carayolCayley z₀ ζ) * (1 - ζ) =
      (z₀ : ℂ) * denom g z₀ - starRingEnd ℂ (z₀ : ℂ) * starRingEnd ℂ (denom g z₀) * ζ := by
    have hconj : starRingEnd ℂ (z₀ : ℂ) * starRingEnd ℂ (denom g z₀) =
        (g 0 0 : ℂ) * starRingEnd ℂ (z₀ : ℂ) + g 0 1 := by
      rw [← map_mul, ← hnum₀]; simp [num]
    rw [hconj, ← hnum₀]
    simp only [num]
    linear_combination (g 0 0 : ℂ) * hZ
  have h3 : 1 - starRingEnd ℂ (denom g z₀) / denom g z₀ * ζ ≠ 0 := by
    have hrw : 1 - starRingEnd ℂ (denom g z₀) / denom g z₀ * ζ =
        (denom g z₀ - starRingEnd ℂ (denom g z₀) * ζ) / denom g z₀ := by field_simp
    rw [hrw]; exact div_ne_zero h2 hξ
  rw [coe_smul_of_det_pos hdet]
  change num g (carayolCayley z₀ ζ) / denom g (carayolCayley z₀ ζ) = _
  rw [← mul_div_mul_right _ _ h1, hnum, hden, carayolCayley, div_eq_div_iff h2 h3]
  field_simp

/-- Inverse direction with `ellipticMultiplier g z₀ = ξ / conj ξ`: the point with Cayley
coordinate `ellipticMultiplier g z₀ * ζ` is mapped by `g` to the point with coordinate `ζ`. -/
theorem carayolCayley_smul_ellipticMultiplier {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val)
    (hfix : g • z₀ = z₀) {ζ : ℂ} (h1 : 1 - ζ ≠ 0) (h1' : 1 - ellipticMultiplier g z₀ * ζ ≠ 0)
    (hζ : 0 < (carayolCayley z₀ (ellipticMultiplier g z₀ * ζ)).im) :
    ((g • (⟨carayolCayley z₀ (ellipticMultiplier g z₀ * ζ), hζ⟩ : UpperHalfPlane) :
      UpperHalfPlane) : ℂ) = carayolCayley z₀ ζ := by
  have hξ : denom g z₀ ≠ 0 := denom_ne_zero g z₀
  have hξ' : starRingEnd ℂ (denom g z₀) ≠ 0 := (map_ne_zero _).mpr hξ
  have h2 : denom g z₀ - starRingEnd ℂ (denom g z₀) * (ellipticMultiplier g z₀ * ζ) ≠ 0 := by
    have hrw : denom g z₀ - starRingEnd ℂ (denom g z₀) * (ellipticMultiplier g z₀ * ζ) =
        denom g z₀ * (1 - ζ) := by rw [ellipticMultiplier]; field_simp
    rw [hrw]; exact mul_ne_zero hξ h1
  rw [carayolCayley_smul z₀ hdet hfix h1' hζ h2]
  congr 1
  rw [ellipticMultiplier]; field_simp

/-- Automorphy factor at the rotated point:
`denom g z(λ ζ) * (1 - λ ζ) = denom g z₀ * (1 - ζ)` with `λ = ellipticMultiplier g z₀`; hence the
gauge `(1 - ζ)⁻¹` linearizes the factor `denom g z(λ ζ)` to the constant `denom g z₀`. -/
theorem carayolCayley_denom_ellipticMultiplier (g : GL (Fin 2) ℝ) {ζ : ℂ}
    (h1' : 1 - ellipticMultiplier g z₀ * ζ ≠ 0) :
    denom g (carayolCayley z₀ (ellipticMultiplier g z₀ * ζ)) *
        (1 - ellipticMultiplier g z₀ * ζ) = denom g z₀ * (1 - ζ) := by
  have hξ' : starRingEnd ℂ (denom g z₀) ≠ 0 := (map_ne_zero _).mpr (denom_ne_zero g z₀)
  rw [carayolCayley_denom z₀ g h1', ellipticMultiplier]
  field_simp

end Cayley

end Lib.HilbertGalois.Carayol
