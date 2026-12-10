module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartCayley
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Tactic.Lemma

/-!
# Explicit Gauge of the Linearized Woods Hole Chart (`CarayolKugaSatoChartCoord`)

Step (a) of the `h_chart` field of `CarayolFiberCoincidencePkgE`: the concrete holomorphic gauge
on `ℂ × (Fin ν → carayolTangentSpace F)` around a point `(z₀, m₀)`.

* `carayolTanFwd`, `carayolTanInv`: the coordinate maps `T_z`, `T_z⁻¹` of `carayolTangentMap` at
  `sgn = -1`, with `carayolTanFwd_eq`: `T_z X = z • carayolTanLin X + carayolTanConst X` is affine
  in `z`.
* `carayolSplitProj`, `carayolChartGauge`: the gauge `v ↦ c • v` on the `τ₀`-block (identity on the
  other blocks).
* `carayolChartG`: `G (ζ, δ) = (z(ζ), T_{z(ζ)} X₀ + gauge (1 - ζ)⁻¹ δ)` with `z = carayolCayley z₀`,
  and its left inverse `carayolChartH`.
* `analyticAt_carayolChartG`, `differentiableAt_carayolChartH`, `eventually_carayolChartH_G`:
  the hypotheses `hG`, `hH`, `hHG` of `carayol_exists_chart_of_gauge`.
-/

@[expose] public section

noncomputable section

open Complex UpperHalfPlane Matrix NumberField
open scoped Classical

namespace Lib.HilbertGalois.Carayol

section Coord

variable {F : Type} [Field F] [NumberField F] (τ₀ : InfinitePlace F)

/-- Holomorphic coordinates `T_z = carayolTangentMap τ₀ (-1) z` on `carayolTangentSpace F`. -/
def carayolTanFwd (z : UpperHalfPlane) (X : carayolComplexMatrix F) : carayolTangentSpace F :=
  fun τ i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) z X τ i j

/-- Inverse coordinates `T_z⁻¹ = carayolTangentInvMap τ₀ (-1) z`. -/
def carayolTanInv (z : UpperHalfPlane) (v : carayolTangentSpace F) : carayolComplexMatrix F :=
  carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ ↦ Matrix.of (v τ))

lemma carayolTanInv_fwd (z : UpperHalfPlane) (X : carayolComplexMatrix F) :
    carayolTanInv τ₀ z (carayolTanFwd τ₀ z X) = X :=
  (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z).1 X

lemma carayolTanFwd_inv (z : UpperHalfPlane) (v : carayolTangentSpace F) :
    carayolTanFwd τ₀ z (carayolTanInv τ₀ z v) = v := by
  have h := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z).2.1
    (fun τ ↦ Matrix.of (v τ))
  ext τ i j
  exact congrFun (congrFun (congrFun h τ) i) j

/-- `z`-linear part of `T_z X`. -/
def carayolTanLin (X : carayolComplexMatrix F) : carayolTangentSpace F :=
  fun τ i j ↦ if τ = τ₀ then (if j = 0 then X τ i 0 else star (X τ i 0)) else 0

/-- `z`-constant part of `T_z X`. -/
def carayolTanConst (X : carayolComplexMatrix F) : carayolTangentSpace F :=
  fun τ i j ↦ if τ = τ₀ then (if j = 0 then X τ i 1 else star (X τ i 1)) else star (X τ i j)

/-- `T_z X` is affine in `z`. -/
lemma carayolTanFwd_eq (z : UpperHalfPlane) (X : carayolComplexMatrix F) :
    carayolTanFwd τ₀ z X = (z : ℂ) • carayolTanLin τ₀ X + carayolTanConst τ₀ X := by
  have hsgn : ¬ (0 < (-1 : ℝ)) := by norm_num
  ext τ i j
  by_cases hτ : τ = τ₀
  · subst hτ
    fin_cases j
    · simp [carayolTanFwd, carayolTangentMap, splitTangentFun, uhpDiagMatrix, carayolTanLin,
        carayolTanConst, hsgn, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · simp [carayolTanFwd, carayolTangentMap, splitTangentFun, uhpDiagMatrix, carayolTanLin,
        carayolTanConst, hsgn, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [carayolTanFwd, carayolTangentMap, carayolTanLin, carayolTanConst, hτ, hsgn]

lemma carayolTanFwd_add (z : UpperHalfPlane) (X Y : carayolComplexMatrix F) :
    carayolTanFwd τ₀ z (X + Y) = carayolTanFwd τ₀ z X + carayolTanFwd τ₀ z Y := by
  have h := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z).2.2.1 X Y
  ext τ i j
  exact congrFun (congrFun (congrFun h τ) i) j

lemma carayolTanInv_add (z : UpperHalfPlane) (u v : carayolTangentSpace F) :
    carayolTanInv τ₀ z (u + v) = carayolTanInv τ₀ z u + carayolTanInv τ₀ z v := by
  rw [← carayolTanInv_fwd τ₀ z (carayolTanInv τ₀ z u + carayolTanInv τ₀ z v), carayolTanFwd_add,
    carayolTanFwd_inv, carayolTanFwd_inv]

/-- Projection of `carayolTangentSpace F` onto its `τ₀`-block. -/
def carayolSplitProj : carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
  ContinuousLinearMap.pi fun τ ↦ if τ = τ₀ then ContinuousLinearMap.proj τ else 0

lemma carayolSplitProj_apply (v : carayolTangentSpace F) (τ : InfinitePlace F) :
    carayolSplitProj τ₀ v τ = if τ = τ₀ then v τ else 0 := by
  by_cases h : τ = τ₀ <;> simp [carayolSplitProj, h]

/-- Gauge `v ↦ c • v` on the `τ₀`-block, identity on the blocks `τ ≠ τ₀`. -/
def carayolChartGauge (c : ℂ) (v : carayolTangentSpace F) : carayolTangentSpace F :=
  v + (c - 1) • carayolSplitProj τ₀ v

lemma carayolChartGauge_apply (c : ℂ) (v : carayolTangentSpace F) (τ : InfinitePlace F) :
    carayolChartGauge τ₀ c v τ = if τ = τ₀ then c • v τ else v τ := by
  have hP := carayolSplitProj_apply τ₀ v τ
  change v τ + (c - 1) • carayolSplitProj τ₀ v τ = _
  by_cases h : τ = τ₀
  · rw [hP, ite_eq_left h, ite_eq_left h, sub_smul, one_smul, add_sub_cancel]
  · rw [hP, ite_eq_right h, ite_eq_right h, smul_zero, add_zero]

lemma carayolChartGauge_gauge (c c' : ℂ) (v : carayolTangentSpace F) :
    carayolChartGauge τ₀ c (carayolChartGauge τ₀ c' v) = carayolChartGauge τ₀ (c * c') v := by
  ext τ i j
  by_cases h : τ = τ₀ <;> simp [carayolChartGauge_apply, h, mul_assoc]

lemma carayolChartGauge_one (v : carayolTangentSpace F) : carayolChartGauge τ₀ 1 v = v := by
  simp [carayolChartGauge]

lemma carayolChartGauge_zero_right (c : ℂ) :
    carayolChartGauge τ₀ c (0 : carayolTangentSpace F) = 0 := by
  simp [carayolChartGauge]

variable (z₀ : UpperHalfPlane) {ν : ℕ} (X₀ : Fin ν → carayolComplexMatrix F)

/-- The gauge `G (ζ, δ) = (z(ζ), T_{z(ζ)} X₀ + gauge (1 - ζ)⁻¹ δ)`, `z = carayolCayley z₀`. -/
def carayolChartG (x : ℂ × (Fin ν → carayolTangentSpace F)) :
    ℂ × (Fin ν → carayolTangentSpace F) :=
  (carayolCayley z₀ x.1, fun i ↦ carayolCayley z₀ x.1 • carayolTanLin τ₀ (X₀ i) +
    carayolTanConst τ₀ (X₀ i) + carayolChartGauge τ₀ (1 - x.1)⁻¹ (x.2 i))

/-- Left inverse `H (z, m) = (ζ, gauge (1 - ζ) (m - T_z X₀))`, `ζ = carayolCayleyInv z₀ z`. -/
def carayolChartH (p : ℂ × (Fin ν → carayolTangentSpace F)) :
    ℂ × (Fin ν → carayolTangentSpace F) :=
  (carayolCayleyInv z₀ p.1, fun i ↦ carayolChartGauge τ₀ (1 - carayolCayleyInv z₀ p.1)
    (p.2 i - (p.1 • carayolTanLin τ₀ (X₀ i) + carayolTanConst τ₀ (X₀ i))))

lemma carayolChartG_zero :
    carayolChartG τ₀ z₀ X₀ 0 = ((z₀ : ℂ), fun i ↦ carayolTanFwd τ₀ z₀ (X₀ i)) := by
  refine Prod.ext (carayolCayley_zero z₀) (funext fun i ↦ ?_)
  change carayolCayley z₀ 0 • carayolTanLin τ₀ (X₀ i) + carayolTanConst τ₀ (X₀ i) +
    carayolChartGauge τ₀ (1 - 0)⁻¹ 0 = _
  rw [carayolChartGauge_zero_right, add_zero, carayolCayley_zero]
  exact (carayolTanFwd_eq τ₀ z₀ (X₀ i)).symm

/-- Fiber component of `G` at a point of the upper half-plane. -/
lemma carayolChartG_snd (x : ℂ × (Fin ν → carayolTangentSpace F))
    (hx : 0 < (carayolChartG τ₀ z₀ X₀ x).1.im) (i : Fin ν) :
    (carayolChartG τ₀ z₀ X₀ x).2 i =
      carayolTanFwd τ₀ ⟨(carayolChartG τ₀ z₀ X₀ x).1, hx⟩ (X₀ i) +
        carayolChartGauge τ₀ (1 - x.1)⁻¹ (x.2 i) := by
  rw [carayolTanFwd_eq]
  rfl

lemma carayolChartH_G {x : ℂ × (Fin ν → carayolTangentSpace F)} (hx : 1 - x.1 ≠ 0) :
    carayolChartH τ₀ z₀ X₀ (carayolChartG τ₀ z₀ X₀ x) = x := by
  refine Prod.ext (carayolCayleyInv_cayley z₀ hx) (funext fun i ↦ ?_)
  change carayolChartGauge τ₀ (1 - carayolCayleyInv z₀ (carayolCayley z₀ x.1))
    (carayolCayley z₀ x.1 • carayolTanLin τ₀ (X₀ i) + carayolTanConst τ₀ (X₀ i) +
      carayolChartGauge τ₀ (1 - x.1)⁻¹ (x.2 i) -
      (carayolCayley z₀ x.1 • carayolTanLin τ₀ (X₀ i) + carayolTanConst τ₀ (X₀ i))) = x.2 i
  rw [carayolCayleyInv_cayley z₀ hx, add_sub_cancel_left, carayolChartGauge_gauge,
    mul_inv_cancel₀ hx, carayolChartGauge_one]

lemma eventually_carayolChartH_G :
    ∀ᶠ x in nhds (0 : ℂ × (Fin ν → carayolTangentSpace F)),
      carayolChartH τ₀ z₀ X₀ (carayolChartG τ₀ z₀ X₀ x) = x := by
  have hcont : ContinuousAt (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦ 1 - x.1) 0 :=
    (continuous_const.sub continuous_fst).continuousAt
  have hne : (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦ 1 - x.1) 0 ≠ 0 := by simp
  filter_upwards [hcont.eventually_ne hne] with x hx
  exact carayolChartH_G τ₀ z₀ X₀ hx

theorem analyticAt_carayolChartG : AnalyticAt ℂ (carayolChartG τ₀ z₀ X₀) 0 := by
  have hfst : AnalyticAt ℂ (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦ x.1) 0 :=
    analyticAt_fst
  have hcay : AnalyticAt ℂ (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦
      carayolCayley z₀ x.1) 0 :=
    (analyticAt_carayolCayley z₀).comp_of_eq hfst rfl
  have hinv : AnalyticAt ℂ (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦ (1 - x.1)⁻¹) 0 :=
    (analyticAt_const.sub hfst).inv (by simp)
  refine hcay.prod ((analyticAt_pi_iff).mpr fun i ↦ ?_)
  have hsnd : AnalyticAt ℂ (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦ x.2 i) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ ℂ (Fin ν → carayolTangentSpace F))).analyticAt 0
  have hP : AnalyticAt ℂ (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦
      carayolSplitProj τ₀ (x.2 i)) 0 :=
    ((carayolSplitProj τ₀).comp ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ ℂ (Fin ν → carayolTangentSpace F)))).analyticAt 0
  exact ((hcay.smul analyticAt_const).add analyticAt_const).add
    (hsnd.add ((hinv.sub analyticAt_const).smul hP))

theorem differentiableAt_carayolChartH :
    DifferentiableAt ℂ (carayolChartH τ₀ z₀ X₀) (carayolChartG τ₀ z₀ X₀ 0) := by
  have h0 : (carayolChartG τ₀ z₀ X₀ 0).1 = (z₀ : ℂ) := carayolCayley_zero z₀
  have hfst : DifferentiableAt ℂ (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦ p.1)
      (carayolChartG τ₀ z₀ X₀ 0) := differentiableAt_fst
  have hc : DifferentiableAt ℂ (carayolCayleyInv z₀) (carayolChartG τ₀ z₀ X₀ 0).1 := by
    rw [h0]
    exact differentiableAt_carayolCayleyInv z₀
  have hci : DifferentiableAt ℂ (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
      carayolCayleyInv z₀ p.1) (carayolChartG τ₀ z₀ X₀ 0) := hc.comp _ hfst
  refine hci.prodMk (differentiableAt_pi.mpr fun i ↦ ?_)
  have hw : DifferentiableAt ℂ (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
      p.2 i - (p.1 • carayolTanLin τ₀ (X₀ i) + carayolTanConst τ₀ (X₀ i)))
      (carayolChartG τ₀ z₀ X₀ 0) :=
    ((differentiableAt_pi.mp differentiableAt_snd) i).sub
      ((hfst.smul_const _).add_const _)
  exact hw.add ((((differentiableAt_const _).sub hci).sub_const _).smul
    ((carayolSplitProj τ₀).differentiableAt.comp _ hw))

end Coord

end Lib.HilbertGalois.Carayol
