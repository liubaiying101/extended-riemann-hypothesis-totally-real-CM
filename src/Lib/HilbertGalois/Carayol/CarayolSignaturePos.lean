module

public import Lib.HilbertGalois.Carayol.CarayolComplexStruct
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Lemma

/-!
# Carayol Hermitian signature positivity & explicit `ℂ`-tangent isomorphism `Φ_z`

Proves:
1. Elementary `2 × 2` Frobenius positivity: for positive-definite Hermitian `H, P ∈ M₂(ℂ)` and
   `X ≠ 0`, `Re(tr(H * X * P * Xᴴ)) > 0`.
2. Positivity of the Carayol Hermitian matrices `H_α(τ₀) = (sgn τ₀ · i) J₀ α` (at `τ₀`) and
   `(sgn τ) α` (at `τ ≠ τ₀`) for any Carayol twist `α` from `ExistsCarayolPEL`.
3. Explicit `ℝ`-linear equivalence `carayolTangentEquiv τ₀ sgn z : carayolComplexMatrix F ≃ₗ[ℝ]
   carayolComplexMatrix F` intertwining `carayolJ τ₀ sgn z` with standard scalar multiplication
   `Complex.I • ·`, exhibiting the exact `(2, 2)` / `(0, 4)` `E_d`-eigenvalue signature on `ℂ^{4g}`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix
open scoped Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

/-- Change-of-basis matrix `C(z) = !![z, conj z; 1, 1]` diagonalizing `uhpComplexMatrix z`
(`j(z) * C(z) = C(z) * diag(i, -i)`). -/
def uhpDiagMatrix (z : UpperHalfPlane) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ), star (z : ℂ); 1, 1]

/-- Inverse of `uhpDiagMatrix z`: `(1 / (2 i Im z)) !![1, -conj z; -1, z]`. -/
def uhpDiagMatrixInv (z : UpperHalfPlane) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * Complex.I * (z.im : ℂ))⁻¹) • !![1, -star (z : ℂ); -1, (z : ℂ)]

/-- At `τ₀`, maps `X ∈ M₂(ℂ)` to `Y = X * C(z)` with column 0 (if `0 < s`) or column 1 (if
`s ≤ 0`) conjugated, turning right multiplication by `-s · j(z)` into scalar multiplication by `I`. -/
def splitTangentFun (s : ℝ) (z : UpperHalfPlane) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let Y := X * uhpDiagMatrix z
  if 0 < s then fun i j ↦ if j = 0 then star (Y i 0) else Y i 1
  else fun i j ↦ if j = 0 then Y i 0 else star (Y i 1)

/-- Explicit inverse of `splitTangentFun s z`. -/
def splitTangentInv (s : ℝ) (z : UpperHalfPlane) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.of fun i j ↦
    if 0 < s then (if j = 0 then star (W i 0) else W i 1)
    else (if j = 0 then W i 0 else star (W i 1))) * uhpDiagMatrixInv z

/-- Explicit `ℝ`-linear equivalence `carayolComplexMatrix F ≃ₗ[ℝ] carayolComplexMatrix F`
turning `carayolJ τ₀ sgn z` into standard multiplication by `Complex.I`. -/
def carayolTangentMap {F : Type} [Field F] [NumberField F] (τ₀ : InfinitePlace F)
    (sgn : InfinitePlace F → ℝ) (z : UpperHalfPlane) (X : carayolComplexMatrix F) :
    carayolComplexMatrix F :=
  fun τ ↦ open scoped Classical in
    if τ = τ₀ then splitTangentFun (sgn τ₀) z (X τ)
    else if 0 < sgn τ then X τ else fun i j ↦ star (X τ i j)

/-- Explicit inverse of `carayolTangentMap τ₀ sgn z`. -/
def carayolTangentInvMap {F : Type} [Field F] [NumberField F] (τ₀ : InfinitePlace F)
    (sgn : InfinitePlace F → ℝ) (z : UpperHalfPlane) (W : carayolComplexMatrix F) :
    carayolComplexMatrix F :=
  fun τ ↦ open scoped Classical in
    if τ = τ₀ then splitTangentInv (sgn τ₀) z (W τ)
    else if 0 < sgn τ then W τ else fun i j ↦ star (W τ i j)

section PositivityAndSignature

/-- `2 × 2` Frobenius positivity: if `H, P ∈ M₂(ℂ)` are Hermitian positive definite and `X ≠ 0`,
then `0 < Re(tr(H * X * P * Xᴴ))`. -/
theorem trace_posDef_mul_posDef_re_pos {H P : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.PosDef) (hP : P.PosDef) {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ≠ 0) :
    0 < (H * X * P * Xᴴ).trace.re := by
  let hHerm := hH.isHermitian; let U : Matrix (Fin 2) (Fin 2) ℂ := hHerm.eigenvectorUnitary
  let lam := hHerm.eigenvalues; let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal (RCLike.ofReal ∘ lam)
  have hspec : H = U * D * Uᴴ := by simpa [U, D, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hHerm.spectral_theorem
  have hlam : ∀ i, 0 < lam i := fun i ↦ by
    have hv : (hHerm.eigenvectorBasis i).ofLp ≠ 0 := fun h ↦ hHerm.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun k ↦ congrFun h k)
    change 0 < hHerm.eigenvalues i; rw [hHerm.eigenvalues_eq i]; exact (Complex.lt_def.mp (hH.dotProduct_mulVec_pos hv)).1
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ * X
  have hY : Y ≠ 0 := fun h ↦ hX <| by rw [← one_mul X, ← hUU, mul_assoc, show Uᴴ * X = 0 from h, mul_zero]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Y * P * Yᴴ
  have hQ_nonneg : ∀ i, 0 ≤ (Q i i).re := fun i ↦ (Complex.le_def.mp ((hP.posSemidef.mul_mul_conjTranspose_same Y).diag_nonneg (i := i))).1
  have htr : (H * X * P * Xᴴ).trace.re = ∑ i : Fin 2, lam i * (Q i i).re := by
    have hY' : Yᴴ = Xᴴ * U := by simp [Y, conjTranspose_mul]
    have hcyc : (H * X * P * Xᴴ).trace = (D * Q).trace := by
      rw [hspec]; calc (U * D * Uᴴ * X * P * Xᴴ).trace = ((D * Y * P * Xᴴ) * U).trace := by simpa only [Y, mul_assoc] using Matrix.trace_mul_comm U (D * Y * P * Xᴴ)
        _ = (D * Q).trace := by simp only [Q, hY', mul_assoc]
    rw [hcyc]; dsimp [Matrix.trace]; simp [D, Complex.mul_re]
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, Y i j ≠ 0 := by by_contra h; push Not at h; exact hY (Matrix.ext h)
  have hQi₀ : 0 < (Q i₀ i₀).re := by
    let v : Fin 2 → ℂ := fun j ↦ star (Y i₀ j)
    have hv : v ≠ 0 := fun h ↦ hij (star_inj.mp (by simpa [v] using congrFun h j₀))
    have hpos := (Complex.lt_def.mp (hP.dotProduct_mulVec_pos hv)).1
    rwa [show star v ⬝ᵥ (P *ᵥ v) = Q i₀ i₀ by simp [Q, v, dotProduct, mulVec, Matrix.mul_apply, mul_assoc]] at hpos
  rw [htr]; exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hlam i).le (hQ_nonneg i)) ⟨i₀, Finset.mem_univ i₀, mul_pos (hlam i₀) hQi₀⟩

/-- Diagonalization identity: `j(z) * C(z) = C(z) * diag(i, -i)` and `C(z) * C(z)⁻¹ = 1`. -/
theorem uhpDiagMatrix_spec (z : UpperHalfPlane) :
    (uhpComplexMatrix z).map (algebraMap ℝ ℂ) * uhpDiagMatrix z =
      uhpDiagMatrix z * !![Complex.I, 0; 0, -Complex.I] ∧
    uhpDiagMatrix z * uhpDiagMatrixInv z = 1 ∧
    uhpDiagMatrixInv z * uhpDiagMatrix z = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, uhpComplexMatrix, uhpDiagMatrix, uhpDiagMatrixInv,
          Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul] <;>
        apply Complex.ext <;> simp [sq] <;> field_simp [z.im_pos.ne'] <;> ring

/-- `carayolTangentMap τ₀ sgn z` and `carayolTangentInvMap τ₀ sgn z` are mutual `ℝ`-linear
inverses intertwining `carayolJ τ₀ sgn z` with `Complex.I • ·`. -/
theorem carayolTangentMap_intertwines {F : Type} [Field F] [NumberField F] (τ₀ : InfinitePlace F)
    (sgn : InfinitePlace F → ℝ) (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (z : UpperHalfPlane) :
    (∀ X, carayolTangentInvMap τ₀ sgn z (carayolTangentMap τ₀ sgn z X) = X) ∧
    (∀ W, carayolTangentMap τ₀ sgn z (carayolTangentInvMap τ₀ sgn z W) = W) ∧
    (∀ X Y, carayolTangentMap τ₀ sgn z (X + Y) =
      carayolTangentMap τ₀ sgn z X + carayolTangentMap τ₀ sgn z Y) ∧
    (∀ (r : ℝ) X, carayolTangentMap τ₀ sgn z (r • X) = r • carayolTangentMap τ₀ sgn z X) ∧
    (∀ X, carayolTangentMap τ₀ sgn z (carayolJ τ₀ sgn z X) =
      Complex.I • carayolTangentMap τ₀ sgn z X) := by
  have ⟨hJC, hCCi, hCiC⟩ := uhpDiagMatrix_spec z
  refine ⟨fun X ↦ ?_, fun W ↦ ?_, fun X Y ↦ ?_, fun r X ↦ ?_, fun X ↦ ?_⟩ <;> ext τ i j <;>
    open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ
    have hM : (Matrix.of fun i j ↦ if 0 < sgn τ then if j = 0 then star (splitTangentFun (sgn τ) z (X τ) i 0)
        else splitTangentFun (sgn τ) z (X τ) i 1 else if j = 0 then splitTangentFun (sgn τ) z (X τ) i 0
        else star (splitTangentFun (sgn τ) z (X τ) i 1)) = X τ * uhpDiagMatrix z := by
      ext i' j'; fin_cases j' <;> by_cases hs : 0 < sgn τ <;> simp [splitTangentFun, hs]
    simp only [carayolTangentInvMap, carayolTangentMap, ↓reduceIte, splitTangentInv, hM, mul_assoc, hCCi, mul_one]
  · by_cases hs : 0 < sgn τ <;> simp [carayolTangentInvMap, carayolTangentMap, hτ, hs]
  · subst hτ
    have hmul : splitTangentInv (sgn τ) z (W τ) * uhpDiagMatrix z = Matrix.of fun i j ↦
        if 0 < sgn τ then (if j = 0 then star (W τ i 0) else W τ i 1)
        else (if j = 0 then W τ i 0 else star (W τ i 1)) := by simp only [splitTangentInv, mul_assoc, hCiC, mul_one]
    simp only [carayolTangentMap, carayolTangentInvMap, ↓reduceIte, splitTangentFun, hmul]
    fin_cases j <;> by_cases hs : 0 < sgn τ <;> simp [hs]
  · by_cases hs : 0 < sgn τ <;> simp [carayolTangentMap, carayolTangentInvMap, hτ, hs]
  · simp only [carayolTangentMap, Pi.add_apply, Matrix.add_apply, hτ, ↓reduceIte, splitTangentFun]
    by_cases hs : 0 < sgn τ₀ <;> fin_cases j <;> simp [hs, add_mul]
  · simp only [carayolTangentMap, Pi.add_apply, Matrix.add_apply, hτ, ↓reduceIte]; by_cases hs : 0 < sgn τ <;> simp [hs]
  · simp only [carayolTangentMap, Pi.smul_apply, Matrix.smul_apply, hτ, ↓reduceIte, splitTangentFun]
    by_cases hs : 0 < sgn τ₀ <;> fin_cases j <;> simp [hs, Complex.real_smul]
  · simp only [carayolTangentMap, Pi.smul_apply, Matrix.smul_apply, hτ, ↓reduceIte]; by_cases hs : 0 < sgn τ <;> simp [hs, Complex.real_smul]
  · subst hτ
    have hY : X τ * (-(sgn τ : ℂ) • (uhpComplexMatrix z).map (algebraMap ℝ ℂ)) * uhpDiagMatrix z =
        -(sgn τ : ℂ) • ((X τ * uhpDiagMatrix z) * !![Complex.I, 0; 0, -Complex.I]) := by
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc _ _ (uhpDiagMatrix z), hJC, ← mul_assoc]
    simp only [carayolTangentMap, carayolJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, splitTangentFun]
    rw [hY]; rcases hsgn τ with h1 | h1
    · fin_cases j <;> simp [h1, Matrix.mul_apply] <;> ring
    · fin_cases j <;> simp [h1, show ¬((0 : ℝ) < -1) by norm_num, Matrix.mul_apply] <;> ring
  · simp only [carayolTangentMap, carayolJ, LinearMap.coe_mk, AddHom.coe_mk, hτ, ↓reduceIte, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rcases hsgn τ with h1 | h1 <;> [simp [h1]; simp [h1, show ¬((0 : ℝ) < -1) by norm_num]]

/-- **Exact `(2, 2)` / `(0, 4)` `E_d`-signature**: after transporting to standard `ℂ`-coordinates
via `carayolTangentMap`, scalar multiplication by `c ∈ E_d` acts at `τ₀` with eigenvalues
`{cmEmbAt τ₀ c, conj(cmEmbAt τ₀ c)}` (each of multiplicity `2`), and at `τ ≠ τ₀` uniformly by
`cmEmbAt τ c` (if `0 < sgn τ`) or `conj(cmEmbAt τ c)` (if `sgn τ ≤ 0`). -/
theorem carayolTangentMap_cm_signature {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ) (d : ℕ) [Fact (d % 4 = 3)]
    (z : UpperHalfPlane) (c : cmCompositum F d) (X : carayolComplexMatrix F) :
    (∀ i, carayolTangentMap τ₀ sgn z (fun τ ↦ cmEmbAt F d τ c • X τ) τ₀ i 0 =
      (if 0 < sgn τ₀ then star (cmEmbAt F d τ₀ c) else cmEmbAt F d τ₀ c) *
        carayolTangentMap τ₀ sgn z X τ₀ i 0) ∧
    (∀ i, carayolTangentMap τ₀ sgn z (fun τ ↦ cmEmbAt F d τ c • X τ) τ₀ i 1 =
      (if 0 < sgn τ₀ then cmEmbAt F d τ₀ c else star (cmEmbAt F d τ₀ c)) *
        carayolTangentMap τ₀ sgn z X τ₀ i 1) ∧
    (∀ τ, τ ≠ τ₀ → ∀ i j,
      carayolTangentMap τ₀ sgn z (fun τ' ↦ cmEmbAt F d τ' c • X τ') τ i j =
        (if 0 < sgn τ then cmEmbAt F d τ c else star (cmEmbAt F d τ c)) *
          carayolTangentMap τ₀ sgn z X τ i j) := by
  open scoped Classical in refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun τ hτ i j ↦ ?_⟩
  · by_cases hs : 0 < sgn τ₀ <;> simp [carayolTangentMap, splitTangentFun, hs]
  · by_cases hs : 0 < sgn τ₀ <;> simp [carayolTangentMap, splitTangentFun, hs]
  · by_cases hs : 0 < sgn τ <;> simp [carayolTangentMap, hτ, hs]

private lemma exists_cmCompositum_approx {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (τ : InfinitePlace F) (w : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : cmCompositum F d, ‖cmEmbAt F d τ c - w‖ < δ := by
  have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := Fact.out (p := d % 4 = 3); omega)))
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (by linarith : w.re - δ / 2 < w.re + δ / 2)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (by linarith [div_pos hδ (by positivity : (0 : ℝ) < 2 * Real.sqrt d)] :
    w.im / Real.sqrt d - δ / (2 * Real.sqrt d) < w.im / Real.sqrt d + δ / (2 * Real.sqrt d))
  let c : cmCompositum F d := algebraMap ℚ (cmCompositum F d) q₁ + algebraMap ℚ (cmCompositum F d) q₂ * sqrtNegDGen F d
  have hspec := cmEmbAt_spec (F := F) d τ
  have hmap (q : ℚ) : cmEmbAt F d τ (algebraMap ℚ (cmCompositum F d) q) = (q : ℂ) := by
    simp [IsScalarTower.algebraMap_apply ℚ F (cmCompositum F d)]
  refine ⟨c, ?_⟩
  rw [show cmEmbAt F d τ c - w = (((q₁ : ℝ) - w.re : ℝ) : ℂ) + Complex.I * (((q₂ : ℝ) * Real.sqrt d - w.im : ℝ) : ℂ) by
    simp only [c, map_add, map_mul, hmap, hspec.2.1]; apply Complex.ext <;> simp]
  have h1 : ‖(((q₁ : ℝ) - w.re : ℝ) : ℂ)‖ < δ / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have h2 : ‖Complex.I * (((q₂ : ℝ) * Real.sqrt d - w.im : ℝ) : ℂ)‖ < δ / 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show ((q₂ : ℝ) * Real.sqrt d - w.im) = ((q₂ : ℝ) - w.im / Real.sqrt d) * Real.sqrt d by field_simp [hd.ne'],
      abs_mul, abs_of_pos hd, ← lt_div_iff₀ hd, abs_lt]
    constructor <;> linarith [show δ / 2 / Real.sqrt d = δ / (2 * Real.sqrt d) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma exists_mat_approx {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (τ : InfinitePlace F)
    (f : carayolAlg D (cmCompositum F d) → Matrix (Fin 2) (Fin 2) ℂ) (hf0 : f 0 = 0)
    (M₀ M₁ M₂ M₃ X₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hfeq : ∀ x, f x = cmEmbAt F d τ x.re • M₀ + cmEmbAt F d τ x.imI • M₁ + cmEmbAt F d τ x.imJ • M₂ + cmEmbAt F d τ x.imK • M₃)
    (z₀ z₁ z₂ z₃ : ℂ) (hX₀ : z₀ • M₀ + z₁ • M₁ + z₂ • M₂ + z₃ • M₃ = X₀) (hX₀_ne : X₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : carayolAlg D (cmCompositum F d), x ≠ 0 ∧ ∀ i j, ‖f x i j - X₀ i j‖ < ε := by
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, X₀ i j ≠ 0 := by by_contra h; push Not at h; exact hX₀_ne (Matrix.ext h)
  let ε' := min ε ‖X₀ i₀ j₀‖; have hε' : 0 < ε' := lt_min hε (norm_pos_iff.mpr hij₀)
  let K : ℝ := 1 + ∑ i : Fin 2, ∑ j : Fin 2, (‖M₀ i j‖ + ‖M₁ i j‖ + ‖M₂ i j‖ + ‖M₃ i j‖)
  have hK : 0 < K := by positivity
  obtain ⟨x₀, hx₀⟩ := exists_cmCompositum_approx d τ z₀ (div_pos hε' (by positivity : (0 : ℝ) < 4 * K))
  obtain ⟨x₁, hx₁⟩ := exists_cmCompositum_approx d τ z₁ (div_pos hε' (by positivity : (0 : ℝ) < 4 * K))
  obtain ⟨x₂, hx₂⟩ := exists_cmCompositum_approx d τ z₂ (div_pos hε' (by positivity : (0 : ℝ) < 4 * K))
  obtain ⟨x₃, hx₃⟩ := exists_cmCompositum_approx d τ z₃ (div_pos hε' (by positivity : (0 : ℝ) < 4 * K))
  let x : carayolAlg D (cmCompositum F d) := ⟨x₀, x₁, x₂, x₃⟩
  have hclose : ∀ i j, ‖f x i j - X₀ i j‖ < ε' := fun i j ↦ by
    have hS : ‖M₀ i j‖ + ‖M₁ i j‖ + ‖M₂ i j‖ + ‖M₃ i j‖ ≤ K := by
      have h1 := Finset.single_le_sum (f := fun b ↦ ‖M₀ i b‖ + ‖M₁ i b‖ + ‖M₂ i b‖ + ‖M₃ i b‖) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun a ↦ ∑ b, (‖M₀ a b‖ + ‖M₁ a b‖ + ‖M₂ a b‖ + ‖M₃ a b‖)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i); linarith
    have hmul {a : ℂ} (b : ℂ) (ha : ‖a‖ < ε' / (4 * K)) (hb : ‖b‖ ≤ K) : ‖a * b‖ < ε' / 4 := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans_lt ((mul_lt_mul_of_pos_right ha hK).trans_eq (by field_simp [hK.ne']))
    rw [show f x i j - X₀ i j = (cmEmbAt F d τ x₀ - z₀) * M₀ i j + (cmEmbAt F d τ x₁ - z₁) * M₁ i j +
        (cmEmbAt F d τ x₂ - z₂) * M₂ i j + (cmEmbAt F d τ x₃ - z₃) * M₃ i j by rw [hfeq x, ← hX₀]; simp [x]; ring]
    have hb0 := hmul (M₀ i j) hx₀ (by linarith [norm_nonneg (M₁ i j), norm_nonneg (M₂ i j), norm_nonneg (M₃ i j)])
    have hb1 := hmul (M₁ i j) hx₁ (by linarith [norm_nonneg (M₀ i j), norm_nonneg (M₂ i j), norm_nonneg (M₃ i j)])
    have hb2 := hmul (M₂ i j) hx₂ (by linarith [norm_nonneg (M₀ i j), norm_nonneg (M₁ i j), norm_nonneg (M₃ i j)])
    have hb3 := hmul (M₃ i j) hx₃ (by linarith [norm_nonneg (M₀ i j), norm_nonneg (M₁ i j), norm_nonneg (M₂ i j)])
    linarith [(norm_add_le _ _).trans_lt (add_lt_add ((norm_add_le _ _).trans_lt (add_lt_add ((norm_add_le _ _).trans_lt (add_lt_add hb0 hb1)) hb2)) hb3)]
  refine ⟨x, fun h ↦ ?_, fun i j ↦ (hclose i j).trans_le (min_le_left _ _)⟩
  have hlt := hclose i₀ j₀; rw [h, hf0, Matrix.zero_apply, zero_sub, norm_neg] at hlt; exact absurd hlt (not_lt.mpr (min_le_right ε ‖X₀ i₀ j₀‖))

private lemma exists_posDef_sign_of_dense_trace_pos {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : H.IsHermitian) (hUnit : IsUnit H)
    (hDense : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℂ, X₀ ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, ‖X i j - X₀ i j‖ < ε) ∧ 0 < (X * H⁻¹ * Xᴴ * H).trace.re) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ((s : ℂ) • H).PosDef := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := hHerm.eigenvectorUnitary; let lam : Fin 2 → ℝ := hHerm.eigenvalues
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal (RCLike.ofReal ∘ lam)
  have hspec : H = U * D * Uᴴ := by simpa [U, D, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hHerm.spectral_theorem
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary; have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i hi ↦ (Matrix.isUnit_iff_isUnit_det H).mp hUnit |>.ne_zero
    (by rw [show H.det = ∏ j : Fin 2, (lam j : ℂ) by simpa [lam] using hHerm.det_eq_prod_eigenvalues]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]))
  let Dinv : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun i ↦ ((lam i)⁻¹ : ℂ))
  have hHinv : H⁻¹ = U * Dinv * Uᴴ := Matrix.inv_eq_right_inv <| by
    have hDD : D * Dinv = 1 := by ext i j; by_cases h : i = j <;> simp [D, Dinv, h, hlam_ne, Matrix.one_apply]
    rw [hspec]; calc U * D * Uᴴ * (U * Dinv * Uᴴ) = U * (D * (Uᴴ * U) * Dinv) * Uᴴ := by simp only [mul_assoc]
      _ = 1 := by rw [hU'U, mul_one, hDD, mul_one, hUU]
  let E₀₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]; let X₀ : Matrix (Fin 2) (Fin 2) ℂ := U * E₀₁ * Uᴴ
  have hX₀ : X₀ ≠ 0 := fun h ↦ one_ne_zero <| congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) <| by
    calc E₀₁ = (Uᴴ * U) * E₀₁ * (Uᴴ * U) := by rw [hU'U, one_mul, mul_one]
      _ = Uᴴ * X₀ * U := by simp only [X₀, mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  have htr₀ : (X₀ * H⁻¹ * X₀ᴴ * H).trace.re = lam 0 / lam 1 := by
    have hX₀' : X₀ᴴ = U * E₀₁ᴴ * Uᴴ := by simp [X₀, conjTranspose_mul, mul_assoc]
    have hcyc : (X₀ * H⁻¹ * X₀ᴴ * H).trace = (E₀₁ * Dinv * E₀₁ᴴ * D).trace := by
      rw [hX₀', hHinv, hspec, show U * E₀₁ * Uᴴ * (U * Dinv * Uᴴ) * (U * E₀₁ᴴ * Uᴴ) * (U * D * Uᴴ) =
        U * ((E₀₁ * (Uᴴ * U) * Dinv * (Uᴴ * U) * E₀₁ᴴ * (Uᴴ * U) * D) * Uᴴ) by simp only [mul_assoc],
        Matrix.trace_mul_comm, mul_assoc _ Uᴴ U, hU'U, mul_one]; simp only [mul_one]
    rw [hcyc, show (E₀₁ * Dinv * E₀₁ᴴ * D).trace = ((lam 0 / lam 1 : ℝ) : ℂ) by dsimp [Matrix.trace]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, E₀₁, Dinv, D, div_eq_mul_inv]; ring, Complex.ofReal_re]
  have hcont : Continuous (fun X : Fin 2 → Fin 2 → ℂ ↦ ((Matrix.of X) * H⁻¹ * (Matrix.of X)ᴴ * H).trace.re) := by
    apply Continuous.comp Complex.continuous_re; dsimp [Matrix.trace]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; fun_prop
  have hpos_div : 0 < lam 0 / lam 1 := by
    refine lt_of_le_of_ne ?_ (div_ne_zero (hlam_ne 0) (hlam_ne 1)).symm
    by_contra hlt; push Not at hlt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) (fun i j ↦ X₀ i j)
      (show ((Matrix.of fun i j ↦ X₀ i j) * H⁻¹ * (Matrix.of fun i j ↦ X₀ i j)ᴴ * H).trace.re < 0 by rwa [show (Matrix.of fun i j ↦ X₀ i j) = X₀ from rfl, htr₀])
    obtain ⟨X, hXclose, hXpos⟩ := hDense X₀ hX₀ ε hε
    have hmem : (fun i j ↦ X i j) ∈ Metric.ball (fun i j ↦ X₀ i j) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; rw [dist_pi_lt_iff hε]; intro j; simpa [Complex.dist_eq] using hXclose i j
    have hltX : (X * H⁻¹ * Xᴴ * H).trace.re < 0 := hball hmem; linarith
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hUU, hU'U⟩, rfl⟩
  rcases lt_or_gt_of_ne (hlam_ne 0) with h0 | h0
  · have h1 : lam 1 < 0 := by by_contra h1'; push Not at h1'; linarith [div_nonpos_of_nonpos_of_nonneg h0.le h1']
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [show ((-1 : ℝ) : ℂ) • H = U * diagonal (fun i ↦ ((-lam i : ℝ) : ℂ)) * star U by
      rw [hspec, star_eq_conjTranspose, ← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [D, Complex.ofReal_neg]]
    exact (hU_unit.posDef_star_right_conjugate_iff).mpr (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> exact Complex.lt_def.mpr ⟨by simp; linarith, by simp⟩)
  · have h1 : 0 < lam 1 := by by_contra h1'; push Not at h1'; linarith [div_nonpos_of_nonneg_of_nonpos h0.le h1']
    refine ⟨1, Or.inl rfl, by rw [show ((1 : ℝ) : ℂ) • H = U * D * star U by simp [hspec, star_eq_conjTranspose]]
                              exact (hU_unit.posDef_star_right_conjugate_iff).mpr (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> exact Complex.lt_def.mpr ⟨by simp; linarith, by simp⟩)⟩

/-- For any `CarayolPELDatum P` (in particular from `exists_carayolPELDatum_twistSkew`), there exists
a sign vector `sgn : InfinitePlace F → ℝ` (`sgn τ ∈ {±1}`) such that at `τ₀`,
`((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)` is `PosDef`, and at every
`τ ≠ τ₀`, `(sgn τ : ℂ) • ramQuatToMat F d τ P.α.val` is `PosDef`. -/
theorem exists_carayol_posDef_signs {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) :
    ∃ sgn : InfinitePlace F → ℝ,
      (∀ τ, sgn τ = 1 ∨ sgn τ = -1) ∧
      (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef ∧
      ∀ τ, τ ≠ τ₀ → ((sgn τ : ℂ) • ramQuatToMat F d τ P.α.val).PosDef := by
  have hw_pos : ∀ τ (x : carayolAlg D (cmCompositum F d)), x ≠ 0 → 0 < (cmEmbAt F d τ (quatTrd (x * carayolInv P.α x))).re := fun τ x hx ↦ by
    have hpos := P.α_pos (InfinitePlace.mk (cmEmbAt F d τ)) x hx
    rcases InfinitePlace.embedding_mk_eq (cmEmbAt F d τ) with heq | heq <;> [simpa [heq] using hpos; simpa [heq, ComplexEmbedding.conjugate_coe_eq] using hpos]
  let A₀ := splitQuatToMat F d e₀ P.α.val; let B₀ := splitQuatToMat F d e₀ (P.α⁻¹ : _).val; let H₀ := Complex.I • (sympJ0C * A₀)
  have hJ0 : sympJ0C * (-sympJ0C) = 1 ∧ (-sympJ0C) * sympJ0C = 1 := ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C], by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]⟩
  have hJ0H : sympJ0Cᴴ = -sympJ0C := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hs0 := splitQuatToMat_hom_and_trace (F := F) d e₀
  have hAB₀ : A₀ * B₀ = 1 ∧ B₀ * A₀ = 1 := ⟨by rw [← hs0.2.2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, hs0.1], by rw [← hs0.2.2.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, hs0.1]⟩
  have hHerm₀ : H₀.IsHermitian := by
    have hAstar : A₀ = (-sympJ0C) * A₀ᴴ * sympJ0C := by simpa [A₀, P.α_herm] using splitQuatToMat_star (F := F) d e₀ P.α.val
    have hsymp : sympJ0C * A₀ = A₀ᴴ * sympJ0C := by calc sympJ0C * A₀ = (sympJ0C * (-sympJ0C)) * A₀ᴴ * sympJ0C := by nth_rw 1 [hAstar]; simp only [mul_assoc]
      _ = A₀ᴴ * sympJ0C := by rw [hJ0.1, one_mul]
    dsimp only [H₀]; rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_I, conjTranspose_mul, hJ0H, mul_neg, smul_neg, neg_smul, neg_neg, ← hsymp]
  let H₀inv := B₀ * (Complex.I • sympJ0C)
  have hH₀inv_L : H₀inv * H₀ = 1 := by
    simp only [H₀inv, H₀, mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, mul_assoc]
    rw [show sympJ0C * (sympJ0C * A₀) = -(sympJ0C * (-sympJ0C)) * A₀ by simp [mul_assoc], hJ0.1, neg_mul, one_mul, mul_neg, hAB₀.2, smul_neg, neg_one_smul, neg_neg]
  have hH₀inv_R : H₀ * H₀inv = 1 := by
    simp only [H₀inv, H₀, mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, mul_assoc]
    rw [← mul_assoc A₀ B₀ sympJ0C, hAB₀.1, one_mul, show sympJ0C * sympJ0C = -(sympJ0C * (-sympJ0C)) by simp, hJ0.1]; simp
  obtain ⟨s₀, hs₀_sign, hs₀_pos⟩ := exists_posDef_sign_of_dense_trace_pos hHerm₀ ⟨⟨H₀, H₀inv, hH₀inv_R, hH₀inv_L⟩, rfl⟩ fun X₀ hX₀ ε hε ↦ by
    let qre := e₀.symm (fun i j ↦ (X₀ i j).re); let qim := e₀.symm (fun i j ↦ (X₀ i j).im)
    let M₀ := (e₀ 1).map (algebraMap ℝ ℂ); let M₁ := (e₀ ⟨0, 1, 0, 0⟩).map (algebraMap ℝ ℂ)
    let M₂ := (e₀ ⟨0, 0, 1, 0⟩).map (algebraMap ℝ ℂ); let M₃ := (e₀ ⟨0, 0, 0, 1⟩).map (algebraMap ℝ ℂ)
    have hX₀_eq : ((qre.re : ℂ) + Complex.I * (qim.re : ℂ)) • M₀ + ((qre.imI : ℂ) + Complex.I * (qim.imI : ℂ)) • M₁ +
        ((qre.imJ : ℂ) + Complex.I * (qim.imJ : ℂ)) • M₂ + ((qre.imK : ℂ) + Complex.I * (qim.imK : ℂ)) • M₃ = X₀ := by
      have hdecomp (q : D.atInfPlace τ₀) : q = q.re • 1 + q.imI • ⟨0, 1, 0, 0⟩ + q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by rcases q with ⟨_, _, _, _⟩; ext <;> simp
      have hre := (e₀.apply_symm_apply _).symm.trans (congrArg e₀ (hdecomp qre)); have him := (e₀.apply_symm_apply _).symm.trans (congrArg e₀ (hdecomp qim))
      simp only [map_add, map_smul] at hre him
      ext i j; apply Complex.ext <;> simp [M₀, M₁, M₂, M₃, congrFun (congrFun hre i) j, congrFun (congrFun him i) j, Matrix.one_apply] <;> split_ifs <;> simp
    obtain ⟨x, hx_ne, hclose⟩ := exists_mat_approx d τ₀ (splitQuatToMat F d e₀) (by simp [splitQuatToMat]) M₀ M₁ M₂ M₃ X₀ (fun _ ↦ rfl) _ _ _ _ hX₀_eq hX₀ hε
    refine ⟨splitQuatToMat F d e₀ x, hclose, ?_⟩
    rw [show (splitQuatToMat F d e₀ x * H₀⁻¹ * (splitQuatToMat F d e₀ x)ᴴ * H₀).trace = cmEmbAt F d τ₀ (quatTrd (x * carayolInv P.α x)) by
      rw [← hs0.2.2.2, carayolInv, hs0.2.2.1, hs0.2.2.1, hs0.2.2.1, splitQuatToMat_star (F := F) d e₀ x, Matrix.inv_eq_right_inv hH₀inv_R]
      congr 1; simp only [H₀inv, H₀, A₀, B₀, mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, mul_assoc, neg_one_smul, neg_mul, mul_neg]]
    exact hw_pos τ₀ x hx_ne
  have hram_ex : ∀ τ, τ ≠ τ₀ → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ((s : ℂ) • ramQuatToMat F d τ P.α.val).PosDef := fun τ hτ ↦ by
    have hram := hindef.2 τ hτ; have hsr := ramQuatToMat_hom_and_trace (F := F) d hram
    let Hτ := ramQuatToMat F d τ P.α.val; let Bτ := ramQuatToMat F d τ (P.α⁻¹ : _).val
    have hABτ : Hτ * Bτ = 1 ∧ Bτ * Hτ = 1 := ⟨by rw [← hsr.2.2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, hsr.1], by rw [← hsr.2.2.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, hsr.1]⟩
    refine exists_posDef_sign_of_dense_trace_pos (by rw [Matrix.IsHermitian, ← ramQuatToMat_star d hram P.α.val, P.α_herm]) ⟨⟨Hτ, Bτ, hABτ.1, hABτ.2⟩, rfl⟩ fun X₀ hX₀ ε hε ↦ ?_
    have hneg := realEmb_a_b_neg_of_not_split hram; let sa : ℂ := Real.sqrt (-Lib.HilbertModularForms.realEmb τ D.a); let sb : ℂ := Real.sqrt (-Lib.HilbertModularForms.realEmb τ D.b)
    have hsa : sa ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hneg.1)).ne'
    have hsb : sb ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hneg.2)).ne'
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := 1; let M₁ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I * sa, 0; 0, -Complex.I * sa]
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, sb; -sb, 0]; let M₃ : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I * sa * sb; Complex.I * sa * sb, 0]
    have hX₀_eq : ((X₀ 0 0 + X₀ 1 1) / 2) • M₀ + ((X₀ 0 0 - X₀ 1 1) / (2 * Complex.I * sa)) • M₁ +
        ((X₀ 0 1 - X₀ 1 0) / (2 * sb)) • M₂ + ((X₀ 0 1 + X₀ 1 0) / (2 * Complex.I * sa * sb)) • M₃ = X₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, M₁, M₂, M₃] <;> field_simp [hsa, hsb, Complex.I_ne_zero] <;> ring
    have hram_eq (y : carayolAlg D (cmCompositum F d)) : ramQuatToMat F d τ y =
        cmEmbAt F d τ y.re • M₀ + cmEmbAt F d τ y.imI • M₁ + cmEmbAt F d τ y.imJ • M₂ + cmEmbAt F d τ y.imK • M₃ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat, M₀, M₁, M₂, M₃, sa, sb] <;> ring
    obtain ⟨x, hx_ne, hclose⟩ := exists_mat_approx d τ (ramQuatToMat F d τ) (by ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat]) M₀ M₁ M₂ M₃ X₀ hram_eq _ _ _ _ hX₀_eq hX₀ hε
    refine ⟨ramQuatToMat F d τ x, hclose, ?_⟩
    rw [show (ramQuatToMat F d τ x * Hτ⁻¹ * (ramQuatToMat F d τ x)ᴴ * Hτ).trace = cmEmbAt F d τ (quatTrd (x * carayolInv P.α x)) by
      rw [← hsr.2.2.2, carayolInv, hsr.2.2.1, hsr.2.2.1, hsr.2.2.1, ramQuatToMat_star d hram x, Matrix.inv_eq_right_inv hABτ.1]; simp only [Hτ, Bτ, mul_assoc]]
    exact hw_pos τ x hx_ne
  open scoped Classical in refine ⟨fun τ ↦ if h : τ = τ₀ then s₀ else Classical.choose (hram_ex τ h), fun τ ↦ ?_, ?_, fun τ hτ ↦ ?_⟩
  · by_cases h : τ = τ₀ <;> simp [h, hs₀_sign, (Classical.choose_spec (hram_ex τ _)).1]
  · simpa [H₀, smul_smul, mul_comm (s₀ : ℂ) Complex.I] using hs₀_pos
  · simpa [hτ] using (Classical.choose_spec (hram_ex τ hτ)).2

/-- For the sign vector `sgn` of `exists_carayol_posDef_signs`, the pairing
`Re(tr(H_α * X * P(z) * Xᴴ))` at `τ₀` plus `Re(tr((sgn τ • α) * X * Xᴴ))` at `τ ≠ τ₀` is
strictly positive for every nonzero `X : carayolComplexMatrix F`. -/
theorem carayol_archimedean_form_pos {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (sgn : InfinitePlace F → ℝ)
    (h0 : (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)).PosDef)
    (hram : ∀ τ, τ ≠ τ₀ → ((sgn τ : ℂ) • ramQuatToMat F d τ α).PosDef)
    (z : UpperHalfPlane) {X : carayolComplexMatrix F} (hX : X ≠ 0) :
    0 < ((((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)) *
          X τ₀ * (uhpPosSymMatrix z).map (algebraMap ℝ ℂ) * (X τ₀)ᴴ).trace.re +
        ∑ τ ∈ Finset.univ.erase τ₀,
          (((sgn τ : ℂ) • ramQuatToMat F d τ α) * X τ * (X τ)ᴴ).trace.re := by
  have hnonneg : ∀ {H P : Matrix (Fin 2) (Fin 2) ℂ}, H.PosDef → P.PosDef → ∀ M, 0 ≤ (H * M * P * Mᴴ).trace.re := fun hH hP M ↦
    if hM : M = 0 then by simp [hM] else (trace_posDef_mul_posDef_re_pos hH hP hM).le
  have hP0 := uhpPosSymMatrix_posDef z
  have hterm_ram : ∀ τ ∈ Finset.univ.erase τ₀, 0 ≤ (((sgn τ : ℂ) • ramQuatToMat F d τ α) * X τ * (X τ)ᴴ).trace.re :=
    fun τ hτ ↦ by simpa using hnonneg (hram τ (Finset.mem_erase.mp hτ).1) Matrix.PosDef.one (X τ)
  by_cases hX0 : X τ₀ ≠ 0
  · exact add_pos_of_pos_of_nonneg (trace_posDef_mul_posDef_re_pos h0 hP0 hX0) (Finset.sum_nonneg hterm_ram)
  · obtain ⟨τ₁, hτ₁⟩ : ∃ τ, X τ ≠ 0 := by by_contra h; push Not at h; exact hX (funext h)
    exact add_pos_of_nonneg_of_pos (hnonneg h0 hP0 (X τ₀)) (Finset.sum_pos' hterm_ram ⟨τ₁, Finset.mem_erase.mpr
      ⟨fun heq ↦ hτ₁ (heq ▸ not_ne_iff.mp hX0), Finset.mem_univ _⟩, by simpa using trace_posDef_mul_posDef_re_pos (hram τ₁ (fun heq ↦ hτ₁ (heq ▸ not_ne_iff.mp hX0))) Matrix.PosDef.one hτ₁⟩)

end PositivityAndSignature

end Lib.HilbertGalois.Carayol
