module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso

/-!
# Explicit Automorphy Factor of Right Multiplication on the Lie Bundle (`CarayolKugaSatoChartGauge`)

Fiber part of the linearized Woods Hole coincidence chart: in the holomorphic coordinates
`carayolTangentMap τ₀ (-1) z` of `carayolTangentSpace F`,

* `uhpDiagMatrix_gl_mul`: `g · C(z) = C(g • z) · diag(j, conj j)` with `j = denom g z`,
* `carayolRightMatCLE_apply_split`: at `τ₀`, right multiplication by `Γ τ₀ = lam • gℝ`
  (`gℝ • z₂ = z₁`) from `V_ℂ(z₁)` to `V_ℂ(z₂)` is the scalar `lam * denom gℝ z₂` on column `0` and
  `conj lam * denom gℝ z₂` on column `1`,
* `carayolRightMatCLE_apply_ram`: at `τ ≠ τ₀` it is the `z`-independent conjugated right
  multiplication by `Γ τ`.

Hence on the Cayley coordinate (`carayolCayley_denom`) the gauge `(1 - ζ)⁻¹` on the `τ₀`-block
linearizes `carayolCanonRightMul γ z(ζ)` exactly.
-/

@[expose] public section

noncomputable section

open Complex UpperHalfPlane Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section Gauge

/-- `g · C(z) = C(g • z) · diag(j, conj j)` for `g ∈ GL₂(ℝ)⁺`, `j = denom g z`. -/
theorem uhpDiagMatrix_gl_mul {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) (z : UpperHalfPlane) :
    g.val.map (algebraMap ℝ ℂ) * uhpDiagMatrix z =
      uhpDiagMatrix (g • z) * Matrix.diagonal ![denom g z, starRingEnd ℂ (denom g z)] := by
  have hd := denom_ne_zero g z
  have hz : ((g • z : UpperHalfPlane) : ℂ) * denom g z = (g 0 0 : ℂ) * z + g 0 1 := by
    rw [coe_smul_of_det_pos hdet, div_mul_cancel₀ _ hd]; rfl
  have hden : denom g z = (g 1 0 : ℂ) * z + g 1 1 := rfl
  have hz' : starRingEnd ℂ ((g • z : UpperHalfPlane) : ℂ) * starRingEnd ℂ (denom g z) =
      (g 0 0 : ℂ) * starRingEnd ℂ (z : ℂ) + g 0 1 := by
    rw [← map_mul, hz]; simp
  have hden' : starRingEnd ℂ (denom g z) = (g 1 0 : ℂ) * starRingEnd ℂ (z : ℂ) + g 1 1 := by
    rw [hden]; simp
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, uhpDiagMatrix] using hz.symm
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, uhpDiagMatrix] using hz'.symm
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, uhpDiagMatrix] using hden.symm
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, uhpDiagMatrix] using hden'.symm

variable {F : Type} [Field F] [NumberField F] {τ₀ : InfinitePlace F} {z₁ z₂ : UpperHalfPlane}

/-- **Split-place automorphy factor**: if `Γ τ₀ = lam • gℝ` with `gℝ • z₂ = z₁`, then
`carayolRightMatCLE Γ` acts on the `τ₀`-block by `lam * denom gℝ z₂` on column `0` and by
`conj lam * denom gℝ z₂` on column `1`. -/
theorem carayolRightMatCLE_apply_split (Γ Γinv : carayolComplexMatrix F)
    (hΓ_mul : ∀ τ, Γ τ * Γinv τ = 1) (hΓ_inv_mul : ∀ τ, Γinv τ * Γ τ = 1)
    (hτ₀ : ∃ (lam : ℂ) (gℝ : GL (Fin 2) ℝ), 0 < gℝ.det.val ∧
      Γ τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ) ∧ gℝ • z₂ = z₁)
    {lam : ℂ} {gℝ : GL (Fin 2) ℝ} (hdet : 0 < gℝ.det.val)
    (hΓ₀ : Γ τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ)) (hgℝ : gℝ • z₂ = z₁)
    (v : carayolTangentSpace F) (i : Fin 2) :
    carayolRightMatCLE (τ₀ := τ₀) (z₁ := z₁) (z₂ := z₂) Γ Γinv hΓ_mul hΓ_inv_mul hτ₀ v τ₀ i 0 =
        lam * denom gℝ z₂ * v τ₀ i 0 ∧
      carayolRightMatCLE (τ₀ := τ₀) (z₁ := z₁) (z₂ := z₂) Γ Γinv hΓ_mul hΓ_inv_mul hτ₀ v τ₀ i 1 =
        starRingEnd ℂ lam * denom gℝ z₂ * v τ₀ i 1 := by
  have hsgn : ¬ (0 < (-1 : ℝ)) := by norm_num
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i' j' ↦ if j' = 0 then v τ₀ i' 0 else star (v τ₀ i' 1)
  have hinv : splitTangentInv (-1) z₁ (Matrix.of (v τ₀)) = A * uhpDiagMatrixInv z₁ := by
    simp [splitTangentInv, hsgn, A]
  have hK := uhpDiagMatrix_gl_mul hdet z₂
  rw [hgℝ] at hK
  have hmul : (A * uhpDiagMatrixInv z₁ * Γ τ₀) * uhpDiagMatrix z₂ =
      A * Matrix.diagonal ![lam * denom gℝ z₂, lam * starRingEnd ℂ (denom gℝ z₂)] := by
    rw [hΓ₀, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (A * uhpDiagMatrixInv z₁), hK,
      ← Matrix.mul_assoc (A * uhpDiagMatrixInv z₁), Matrix.mul_assoc A,
      (uhpDiagMatrix_spec z₁).2.2, Matrix.mul_one, ← Matrix.mul_smul]
    congr 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]
  have hval (j : Fin 2) :
      carayolRightMatCLE (τ₀ := τ₀) (z₁ := z₁) (z₂ := z₂) Γ Γinv hΓ_mul hΓ_inv_mul hτ₀ v τ₀ i j =
        splitTangentFun (-1) z₂ (splitTangentInv (-1) z₁ (Matrix.of (v τ₀)) * Γ τ₀) i j := by
    change carayolTangentMap τ₀ (fun _ ↦ -1) z₂ (fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) z₁
      (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') τ₀ i j = _
    simp only [carayolTangentMap, carayolTangentInvMap, ↓reduceIte]
  constructor
  · rw [hval, hinv]
    simp only [splitTangentFun, hsgn, ↓reduceIte, hmul]
    simp [A, Matrix.mul_apply, Matrix.diagonal]
    ring
  · rw [hval, hinv]
    simp only [splitTangentFun, hsgn, ↓reduceIte, hmul]
    simp [A, Matrix.mul_apply, Matrix.diagonal]
    ring

/-- **Ramified places**: at `τ ≠ τ₀`, `carayolRightMatCLE Γ` is the `z`-independent conjugated
right multiplication by `Γ τ`. -/
theorem carayolRightMatCLE_apply_ram (Γ Γinv : carayolComplexMatrix F)
    (hΓ_mul : ∀ τ, Γ τ * Γinv τ = 1) (hΓ_inv_mul : ∀ τ, Γinv τ * Γ τ = 1)
    (hτ₀ : ∃ (lam : ℂ) (gℝ : GL (Fin 2) ℝ), 0 < gℝ.det.val ∧
      Γ τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ) ∧ gℝ • z₂ = z₁)
    {τ : InfinitePlace F} (hτ : τ ≠ τ₀) (v : carayolTangentSpace F) (i j : Fin 2) :
    carayolRightMatCLE (τ₀ := τ₀) (z₁ := z₁) (z₂ := z₂) Γ Γinv hΓ_mul hΓ_inv_mul hτ₀ v τ i j =
      star (((Matrix.of fun a b ↦ star (v τ a b)) * Γ τ) i j) := by
  have hsgn : ¬ (0 < (-1 : ℝ)) := by norm_num
  change carayolTangentMap τ₀ (fun _ ↦ -1) z₂ (fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) z₁
    (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') τ i j = _
  simp only [carayolTangentMap, carayolTangentInvMap, hτ, ↓reduceIte, hsgn]
  rfl

end Gauge

end Lib.HilbertGalois.Carayol
