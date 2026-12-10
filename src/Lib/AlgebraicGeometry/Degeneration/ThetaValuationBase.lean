module

public import Lib.AlgebraicGeometry.Degeneration.ThetaHeisenberg
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Valuation Infrastructure for Theta Functions

Pointwise evaluation and ultrametric dominance for `EntireLaurent K g`, rigidified 2-torsion
values for symmetric automorphy factors, positive-definite extension `valBilinExt` / `valQuadExt`
of `valBilin` to `ℝ^g` with completion of the square, and ultrametric dominance for elementary
symmetric coefficients in arbitrary residue characteristic.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Matrix

namespace Lib.AlgebraicGeometry.Degeneration

/-! ### Ultrametric `tsum` dominance and pointwise evaluation of `EntireLaurent` -/

section UltrametricEval
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

private lemma norm_tsum_lt_of_forall_lt {α E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {F : α → E} (hF : Summable F) {B : ℝ} (hB : 0 < B) (h : ∀ a, ‖F a‖ < B) : ‖∑' a, F a‖ < B := by
  classical
  have hfin : {a | B / 2 ≤ ‖F a‖}.Finite := by
    simpa [eventually_cofinite, not_lt, Real.dist_eq] using Metric.tendsto_nhds.mp hF.tendsto_cofinite_zero (B / 2) (half_pos hB)
  let s := hfin.toFinset
  rcases s.eq_empty_or_nonempty with hs | hs
  · have hle : ∀ a, ‖F a‖ ≤ B / 2 := fun a ↦ le_of_not_gt fun hgt ↦ by have : a ∈ s := hfin.mem_toFinset.mpr hgt.le; simp [hs] at this
    exact (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hB).le hle).trans_lt (half_lt_self hB)
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' hs (fun a ↦ ‖F a‖)
    have hle : ∀ a, ‖F a‖ ≤ max ‖F a₀‖ (B / 2) := fun a ↦ if ha : a ∈ s
      then ((Finset.le_sup' (fun x ↦ ‖F x‖) ha).trans_eq ha₀).trans (le_max_left _ _)
      else (lt_of_not_ge fun hge ↦ ha (hfin.mem_toFinset.mpr hge)).le.trans (le_max_right _ _)
    exact (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (le_max_left _ _)) hle).trans_lt (max_lt (h a₀) (half_lt_self hB))

namespace EntireLaurent

theorem summable_eval_term {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (x : Fin g → Lˣ) (f : EntireLaurent K g) :
    Summable fun m : Fin g → ℤ ↦ algebraMap K L (f.coeff m) * (evalChar m x).val :=
  Polyannulus.summable_evalTerm (PolyannulusRadii.sphere (fun i ↦ ‖(x i).val‖) fun i ↦ norm_pos_iff.mpr (x i).ne_zero)
    x (fun _ ↦ ⟨le_rfl, le_rfl⟩) (toPolyannulus _ f)

theorem eval_add {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (x : Fin g → Lˣ) (f h : EntireLaurent K g) : eval x (f + h) = eval x f + eval x h := map_add (eval x) f h
theorem eval_smul {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (x : Fin g → Lˣ) (c : K) (f : EntireLaurent K g) : eval x (c • f) = c • eval x f := map_smul (eval x) c f
theorem eval_mul {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (x : Fin g → Lˣ) (f h : EntireLaurent K g) : eval x (f * h) = eval x f * eval x h := map_mul (eval x) f h
theorem eval_translate (y x : Fin g → Kˣ) (f : EntireLaurent K g) :
    eval x (translate y f) = eval (y * x) f := by
  simp only [eval_apply, Algebra.algebraMap_self_apply]
  exact tsum_congr fun m ↦ by rw [translate_coeff, evalChar_mul, Units.val_mul]; ring
theorem eval_thetaTranslate (x₀ x : Fin g → Kˣ) (χ : Fin g → ℤ) (c : Kˣ) (f : EntireLaurent K g) :
    eval x (thetaTranslate x₀ χ c f) = (c : K) * (evalChar χ x).val * eval (x₀ * x) f := by
  rw [thetaTranslate, eval_mul, eval_monomial, eval_translate, Algebra.algebraMap_self_apply]
theorem norm_eval_le_of_forall_le (x : Fin g → Kˣ) (f : EntireLaurent K g) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ m, ‖f.coeff m * (evalChar m x).val‖ ≤ M) : ‖eval x f‖ ≤ M := by
  rw [eval_apply]; exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hM (fun m ↦ by simpa using h m)
theorem norm_eval_lt_of_forall_lt (x : Fin g → Kˣ) (f : EntireLaurent K g) {M : ℝ} (hM : 0 < M)
    (h : ∀ m, ‖f.coeff m * (evalChar m x).val‖ < M) : ‖eval x f‖ < M := by
  rw [eval_apply]; exact norm_tsum_lt_of_forall_lt (summable_eval_term x f) hM (fun m ↦ by simpa using h m)

theorem norm_eval_sub_dominant_lt (x : Fin g → Kˣ) (f : EntireLaurent K g) {m₀ : Fin g → ℤ} {M : ℝ}
    (hM : 0 < M) (hm₀ : ‖f.coeff m₀ * (evalChar m₀ x).val‖ = M)
    (h : ∀ m ≠ m₀, ‖f.coeff m * (evalChar m x).val‖ < M) :
    ‖eval x f - f.coeff m₀ * (evalChar m₀ x).val‖ < M ∧ ‖eval x f‖ = M := by
  classical
  let term : (Fin g → ℤ) → K := fun m ↦ f.coeff m * (evalChar m x).val
  let S : (Fin g → ℤ) → K := fun m ↦ if m = m₀ then term m₀ else 0
  have hterm : Summable term := by simpa [term] using summable_eval_term x f
  have hS : Summable S := (hasSum_single m₀ (f := S) fun m hm ↦ ite_eq_right hm).summable
  have hlt : ‖eval x f - term m₀‖ < M := by
    rw [eval_apply, ← show ∑' m, S m = term m₀ from by simp [S],
      show (fun m ↦ algebraMap K K (f.coeff m) * (evalChar m x).val) = term from rfl, ← hterm.tsum_sub hS]
    refine norm_tsum_lt_of_forall_lt (hterm.sub hS) hM fun m ↦ ?_
    dsimp only [S]; split_ifs with hm; exacts [by simpa [hm] using hM, by simpa [term] using h m hm]
  refine ⟨hlt, ?_⟩
  have hne : ‖eval x f - term m₀‖ ≠ ‖term m₀‖ := (hlt.trans_eq hm₀.symm).ne
  rw [← sub_add_cancel (eval x f) (term m₀), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_right (hlt.le.trans_eq hm₀.symm), hm₀]

end EntireLaurent

theorem EntireAutomorphyFactor.eval_of_isEquivariant {Y : Subgroup (Fin g → Kˣ)}
    {a : EntireAutomorphyFactor K g Y} {f : EntireLaurent K g} (ha : a.IsEquivariant f) (y : Y) (x : Fin g → Kˣ) :
    EntireLaurent.eval (y.1 * x) f = ((a.d y : K) * (evalChar (a.φ y) x).val)⁻¹ * EntireLaurent.eval x f := by
  have h := congrArg (EntireLaurent.eval (K := K) x) (ha y)
  rw [EntireLaurent.eval_translate, EntireLaurent.eval_mul, a.factor_eq_monomial, EntireLaurent.eval_monomial,
    Algebra.algebraMap_self_apply, evalChar_neg, Units.val_inv_eq_inv_val] at h
  simpa [mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

theorem EntireAutomorphyFactor.eval_of_isEquivariant' {Y : Subgroup (Fin g → Kˣ)}
    {a : EntireAutomorphyFactor K g Y} {f : EntireLaurent K g} (ha : a.IsEquivariant f) (y : Y) (x : Fin g → Kˣ) :
    (a.d y : K) * (evalChar (a.φ y) x).val * EntireLaurent.eval (y.1 * x) f = EntireLaurent.eval x f := by
  rw [a.eval_of_isEquivariant ha y x, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero (a.d y).ne_zero (evalChar (a.φ y) x).ne_zero), one_mul]

end UltrametricEval

/-! ### Symmetric automorphy factors and rigidified 2-torsion values -/

section SymmetricAutomorphy
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  (a : EntireAutomorphyFactor K g Y) (χ₀ : Fin g → ℤ)

namespace EntireAutomorphyFactor

theorem two_mul_valLin_eq (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) (y : Y) :
    2 * a.valLin y = ∑ i : Fin g, (χ₀ i : ℝ) * logNorm y.1 i := by
  have hlog : -Real.log ‖(a.d y : K)‖ = -Real.log ‖(a.d y⁻¹ : K)‖ + -Real.log ‖(evalChar χ₀ y.1).val‖ := by
    conv_lhs => rw [hsym y, Units.val_mul, norm_mul]
    rw [Real.log_mul (norm_pos_iff.mpr (a.d y⁻¹).ne_zero).ne' (norm_pos_iff.mpr (evalChar χ₀ y.1).ne_zero).ne']; ring
  change a.valQuad y = a.valQuad y⁻¹ + -Real.log ‖(evalChar χ₀ y.1).val‖ at hlog
  rw [a.valQuad_inv, a.valQuad_eq_valLin_add_half_valBilin, neg_log_norm_evalChar] at hlog; linarith

theorem d_sq_eq (y : Y) : a.d (y ^ 2) = a.d y ^ 2 * evalChar (a.φ y) y.1 := by rw [sq, a.d_mul y y, sq]

theorem evalChar_φ_self_eq (y : Y) : evalChar (a.φ y) y.1 = a.d y * a.d y⁻¹ := by rw [a.d_inv y]; group

theorem d_pow_four_eq (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) (y : Y) :
    a.d y ^ 4 = a.d (y ^ 2) * evalChar χ₀ y.1 := by
  rw [a.d_sq_eq, a.evalChar_φ_self_eq]; apply Units.ext; push_cast
  have h := congrArg (Units.val : Kˣ → K) (hsym y); push_cast at h
  calc ((a.d y : K) ^ 4) = (a.d y : K) ^ 3 * ((a.d y⁻¹ : K) * (evalChar χ₀ y.1).val) := by rw [← h]; ring
    _ = (a.d y : K) ^ 2 * ((a.d y : K) * (a.d y⁻¹ : K)) * (evalChar χ₀ y.1).val := by ring

/-- Rigidified 2-torsion value `(f(x))^4 · χ₀(x) · d(y_δ)` invariant under `(x, y_δ) ↦ (y·x, y^2·y_δ)`. -/
def rigidTwoVal (f : EntireLaurent K g) (x : Fin g → Kˣ) (y_δ : Y) : K :=
  (EntireLaurent.eval x f) ^ 4 * ((evalChar χ₀ x).val * (a.d y_δ : K))

theorem rigidTwoVal_mul_period {f : EntireLaurent K g} (heq : a.IsEquivariant f)
    (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1)
    {x : Fin g → Kˣ} {y_δ : Y} (hx : x ^ 2 = y_δ.1) (y : Y) :
    a.rigidTwoVal χ₀ f (y.1 * x) (y ^ 2 * y_δ) = a.rigidTwoVal χ₀ f x y_δ := by
  have heval := a.eval_of_isEquivariant heq y x
  have hφ2 : evalChar (a.φ (y ^ 2)) y_δ.1 = evalChar (a.φ y) x ^ 4 := by
    rw [← hx, sq, a.φ_mul, evalChar_add, sq, evalChar_mul, ← pow_two (evalChar (a.φ y) x), ← pow_add]
  have hd4 : (evalChar χ₀ y.1).val * (a.d (y ^ 2) : K) = (a.d y : K) ^ 4 := by
    simpa [mul_comm] using congrArg (Units.val : Kˣ → K) (a.d_pow_four_eq χ₀ hsym y).symm
  have hunit : (a.d y : K) ^ 4 * (evalChar (a.φ y) x).val ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 (a.d y).ne_zero) (pow_ne_zero 4 (evalChar (a.φ y) x).ne_zero)
  simp only [rigidTwoVal, heval, mul_pow, inv_pow, evalChar_mul, a.d_mul, hφ2, Units.val_mul, Units.val_pow_eq_pow_val]
  calc (((a.d y : K) ^ 4 * (evalChar (a.φ y) x).val ^ 4)⁻¹ * EntireLaurent.eval x f ^ 4) *
        ((evalChar χ₀ y.1).val * (evalChar χ₀ x).val * ((a.d (y ^ 2) : K) * (a.d y_δ : K) * (evalChar (a.φ y) x).val ^ 4))
      = (((a.d y : K) ^ 4 * (evalChar (a.φ y) x).val ^ 4)⁻¹ *
          (((evalChar χ₀ y.1).val * (a.d (y ^ 2) : K)) * (evalChar (a.φ y) x).val ^ 4)) *
          (EntireLaurent.eval x f ^ 4 * ((evalChar χ₀ x).val * (a.d y_δ : K))) := by ring
    _ = EntireLaurent.eval x f ^ 4 * ((evalChar χ₀ x).val * (a.d y_δ : K)) := by rw [hd4, inv_mul_cancel₀ hunit, one_mul]

end EntireAutomorphyFactor
end SymmetricAutomorphy

/-! ### Real positive-definite extension `valBilinExt` / `valQuadExt` and completion of the square -/

section RealQuadraticExtension
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  {a : EntireAutomorphyFactor K g Y}

namespace EntireAutomorphyFactor

def ampleBasis (ha : a.IsAmple) : Fin g → Y := ha.2.2.choose
private lemma ampleBasis_lin (ha : a.IsAmple) : LinearIndependent ℝ (fun j ↦ logNorm ((ampleBasis ha j : Fin g → Kˣ))) :=
  ha.2.2.choose_spec.choose_spec.2.1
private lemma ampleBasis_gen (ha : a.IsAmple) : Subgroup.closure (Set.range fun j ↦ (ampleBasis ha j : Fin g → Kˣ)) = Y :=
  ha.2.2.choose_spec.choose_spec.2.2.1
def amplePhiMatrix (ha : a.IsAmple) : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun i k ↦ (a.φ (ampleBasis ha i) k : ℝ)
def ampleBilinMatrix (ha : a.IsAmple) : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun i j ↦ a.valBilin (ampleBasis ha i) (ampleBasis ha j)

private lemma amplePhiMatrix_det_ne_zero (ha : a.IsAmple) : (amplePhiMatrix ha).det ≠ 0 := by
  let ΦZ : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i k ↦ a.φ (ampleBasis ha i) k
  change ((Int.castRingHom ℝ).mapMatrix ΦZ).det ≠ 0
  rw [← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero]
  intro hdet; obtain ⟨n, hn0, hn⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet; apply hn0
  have hφ0 : a.φ (∏ i : Fin g, ampleBasis ha i ^ n i) = a.φ 1 := by
    rw [a.φ_prod, a.φ_one]; ext k; simpa [a.φ_zpow, ΦZ, Matrix.vecMul, dotProduct] using congrFun hn k
  have hlog : ∑ i : Fin g, (n i : ℝ) • logNorm (ampleBasis ha i : Fin g → Kˣ) = 0 := by
    simpa [logNorm_prod, logNorm_zpow] using congrArg (logNorm (K := K)) (congrArg Subtype.val (ha.2.1 hφ0))
  ext i; exact Int.cast_injective (α := ℝ) (by simpa using Fintype.linearIndependent_iff.mp (ampleBasis_lin ha) _ hlog i)

private lemma ampleBilinMatrix_posDef (ha : a.IsAmple) : (ampleBilinMatrix ha).PosDef := by
  have hne0 : a.thetaBasis ha 0 ≠ 0 := fun h ↦ (one_ne_zero (α := K))
    (by simpa [a.thetaBasis_coeff_self] using congrArg (fun f : EntireLaurent K g ↦ f.coeff 0) h)
  exact a.valBilinMatrix_posDef (ampleBasis_lin ha) ha.2.1 ⟨a.thetaBasis ha 0, hne0, a.thetaBasis_mem_thetaSpace ha 0⟩

/-- Extension of `a.valBilin` to a real symmetric bilinear form on `Fin g → ℝ`. -/
def valBilinExt (ha : a.IsAmple) (v₁ v₂ : Fin g → ℝ) : ℝ :=
  (v₁ ᵥ* (amplePhiMatrix ha)⁻¹) ⬝ᵥ (ampleBilinMatrix ha) *ᵥ (v₂ ᵥ* (amplePhiMatrix ha)⁻¹)

/-- Extension of `y ↦ a.valBilin y y` to a real positive-definite quadratic form on `Fin g → ℝ`. -/
def valQuadExt (ha : a.IsAmple) (v : Fin g → ℝ) : ℝ := valBilinExt ha v v

theorem valBilinExt_symm (ha : a.IsAmple) (v₁ v₂ : Fin g → ℝ) : valBilinExt ha v₁ v₂ = valBilinExt ha v₂ v₁ := by
  let u₁ := v₁ ᵥ* (amplePhiMatrix ha)⁻¹; let u₂ := v₂ ᵥ* (amplePhiMatrix ha)⁻¹
  have hsymM : (ampleBilinMatrix ha)ᵀ = ampleBilinMatrix ha := (a.valBilinMatrix_isSymm (ampleBasis ha)).eq
  calc valBilinExt ha v₁ v₂ = u₁ ⬝ᵥ (ampleBilinMatrix ha)ᵀ *ᵥ u₂ := by rw [valBilinExt, hsymM]
    _ = (ampleBilinMatrix ha *ᵥ u₁) ⬝ᵥ u₂ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = valBilinExt ha v₂ v₁ := dotProduct_comm _ _

theorem valBilinExt_add_left (ha : a.IsAmple) (v₁ v₂ v₃ : Fin g → ℝ) :
    valBilinExt ha (v₁ + v₂) v₃ = valBilinExt ha v₁ v₃ + valBilinExt ha v₂ v₃ := by
  simp only [valBilinExt, Matrix.add_vecMul, add_dotProduct]
theorem valBilinExt_add_right (ha : a.IsAmple) (v₁ v₂ v₃ : Fin g → ℝ) :
    valBilinExt ha v₁ (v₂ + v₃) = valBilinExt ha v₁ v₂ + valBilinExt ha v₁ v₃ := by
  rw [valBilinExt_symm, valBilinExt_add_left, valBilinExt_symm ha v₂, valBilinExt_symm ha v₃]
theorem valBilinExt_smul_left (ha : a.IsAmple) (r : ℝ) (v₁ v₂ : Fin g → ℝ) :
    valBilinExt ha (r • v₁) v₂ = r * valBilinExt ha v₁ v₂ := by
  simp only [valBilinExt, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul]
theorem valBilinExt_smul_right (ha : a.IsAmple) (r : ℝ) (v₁ v₂ : Fin g → ℝ) :
    valBilinExt ha v₁ (r • v₂) = r * valBilinExt ha v₁ v₂ := by
  rw [valBilinExt_symm, valBilinExt_smul_left, valBilinExt_symm]
@[simp] theorem valBilinExt_zero_left (ha : a.IsAmple) (v : Fin g → ℝ) : valBilinExt ha 0 v = 0 := by
  simpa using valBilinExt_smul_left ha 0 0 v
@[simp] theorem valBilinExt_zero_right (ha : a.IsAmple) (v : Fin g → ℝ) : valBilinExt ha v 0 = 0 := by
  rw [valBilinExt_symm, valBilinExt_zero_left]

private lemma phi_vecMul_inv (ha : a.IsAmple) (y : Y) :
    ∃ n : Fin g → ℤ, y = ∏ i, ampleBasis ha i ^ n i ∧
      (fun k ↦ (a.φ y k : ℝ)) ᵥ* (amplePhiMatrix ha)⁻¹ = fun i ↦ (n i : ℝ) := by
  obtain ⟨n, hn, -⟩ := IsPeriodLattice.exists_coords (ampleBasis_lin ha) (ampleBasis_gen ha) y
  have hy : y = ∏ i, ampleBasis ha i ^ n i := Subtype.ext <| by simpa [Subgroup.coe_prod, Subgroup.coe_zpow] using hn
  refine ⟨n, hy, ?_⟩
  have hphi : (fun k ↦ (a.φ y k : ℝ)) = (fun i ↦ (n i : ℝ)) ᵥ* amplePhiMatrix ha := by
    ext k; rw [hy, a.φ_prod]; simp [a.φ_zpow, amplePhiMatrix, Matrix.vecMul, dotProduct]
  rw [hphi, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (amplePhiMatrix_det_ne_zero ha).isUnit, Matrix.vecMul_one]

theorem valBilinExt_dot_logNorm (ha : a.IsAmple) (v : Fin g → ℝ) (y : Y) :
    valBilinExt ha v (fun i ↦ (a.φ y i : ℝ)) = ∑ i : Fin g, v i * logNorm y.1 i := by
  obtain ⟨n, hy, hinv⟩ := phi_vecMul_inv ha y
  have hM : (ampleBilinMatrix ha) *ᵥ (fun j ↦ (n j : ℝ)) = (amplePhiMatrix ha) *ᵥ logNorm y.1 := by
    ext i
    have hyb : ∑ j : Fin g, a.valBilin (ampleBasis ha i) (ampleBasis ha j) * (n j : ℝ) = a.valBilin (ampleBasis ha i) y := by
      conv_rhs => rw [hy, a.valBilin_prod_right]
      simp only [a.valBilin_zpow_right]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simpa [ampleBilinMatrix, amplePhiMatrix, Matrix.mulVec, dotProduct, a.valBilin_eq_sum] using hyb
  calc valBilinExt ha v (fun i ↦ (a.φ y i : ℝ))
      = (v ᵥ* (amplePhiMatrix ha)⁻¹) ⬝ᵥ ((amplePhiMatrix ha) *ᵥ logNorm y.1) := by rw [valBilinExt, hinv, hM]
    _ = ((v ᵥ* (amplePhiMatrix ha)⁻¹) ᵥ* amplePhiMatrix ha) ⬝ᵥ logNorm y.1 := Matrix.dotProduct_mulVec _ _ _
    _ = ∑ i : Fin g, v i * logNorm y.1 i := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (amplePhiMatrix_det_ne_zero ha).isUnit, Matrix.vecMul_one]; rfl

theorem valBilinExt_φ (ha : a.IsAmple) (y₁ y₂ : Y) :
    valBilinExt ha (fun i ↦ (a.φ y₁ i : ℝ)) (fun i ↦ (a.φ y₂ i : ℝ)) = a.valBilin y₁ y₂ := by
  rw [valBilinExt_dot_logNorm, a.valBilin_eq_sum]

theorem valQuadExt_φ (ha : a.IsAmple) (y : Y) :
    valQuadExt ha (fun i ↦ (a.φ y i : ℝ)) = a.valBilin y y := valBilinExt_φ ha y y

theorem valQuadExt_nonneg (ha : a.IsAmple) (v : Fin g → ℝ) : 0 ≤ valQuadExt ha v := by
  simpa [valQuadExt, valBilinExt] using (ampleBilinMatrix_posDef ha).posSemidef.dotProduct_mulVec_nonneg (v ᵥ* (amplePhiMatrix ha)⁻¹)

theorem valQuadExt_eq_zero_iff (ha : a.IsAmple) (v : Fin g → ℝ) : valQuadExt ha v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun h ↦ by simp [valQuadExt, h]⟩
  by_contra hv0
  have hu0 : v ᵥ* (amplePhiMatrix ha)⁻¹ ≠ 0 := fun hu ↦ hv0 <| by
    calc v = (v ᵥ* (amplePhiMatrix ha)⁻¹) ᵥ* amplePhiMatrix ha := by
          rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (amplePhiMatrix_det_ne_zero ha).isUnit, Matrix.vecMul_one]
      _ = 0 := by rw [hu, Matrix.zero_vecMul]
  have hpos := (ampleBilinMatrix_posDef ha).dotProduct_mulVec_pos hu0
  simp only [star_trivial] at hpos; exact hpos.ne' hv

theorem half_valQuadExt_add (ha : a.IsAmple) (u w : Fin g → ℝ) :
    (1 / 2 : ℝ) * valQuadExt ha u + valBilinExt ha u w + (1 / 2 : ℝ) * valQuadExt ha w =
      (1 / 2 : ℝ) * valQuadExt ha (u + w) := by
  simp only [valQuadExt, valBilinExt_add_left, valBilinExt_add_right, valBilinExt_symm ha w u]; ring

theorem valQuadExt_complete_square_of_logNorm_eq (ha : a.IsAmple) (u : Fin g → ℝ) {x : Fin g → Kˣ} {y : Y}
    {r : ℝ} (hx : logNorm x = r • logNorm y.1) :
    (1 / 2 : ℝ) * valQuadExt ha u + (∑ i : Fin g, u i * logNorm x i) + (r ^ 2 / 2 : ℝ) * a.valBilin y y =
      (1 / 2 : ℝ) * valQuadExt ha (u + r • fun i ↦ (a.φ y i : ℝ)) := by
  have h1 : ∑ i : Fin g, u i * logNorm x i = valBilinExt ha u (r • fun i ↦ (a.φ y i : ℝ)) := by
    rw [valBilinExt_smul_right, valBilinExt_dot_logNorm, hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring
  have h2 : (r ^ 2 / 2 : ℝ) * a.valBilin y y = (1 / 2 : ℝ) * valQuadExt ha (r • fun i ↦ (a.φ y i : ℝ)) := by
    simp only [valQuadExt, valBilinExt_smul_left, valBilinExt_smul_right, valBilinExt_φ]; ring
  rw [h1, h2, half_valQuadExt_add]

theorem valQuadExt_complete_square_twoTorsion (ha : a.IsAmple) (m χ₀ : Fin g → ℤ)
    (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) {x : Fin g → Kˣ} {y_δ : Y} (hx : x ^ 2 = y_δ.1) :
    (1 / 2 : ℝ) * valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)) +
        (∑ i : Fin g, (m i : ℝ) * logNorm x i) +
        (1 / 4 : ℝ) * (-Real.log ‖(evalChar χ₀ x).val * (a.d y_δ : K)‖) =
      (1 / 2 : ℝ) * valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) + (1 / 2 : ℝ) * (a.φ y_δ i : ℝ)) := by
  have hlog : logNorm x = (1 / 2 : ℝ) • logNorm y_δ.1 := by
    have h2 := congrArg (logNorm (K := K)) (show x ^ (2 : ℤ) = y_δ.1 by simpa using hx)
    rw [logNorm_zpow] at h2
    ext i; have := congrFun h2 i; simp only [Pi.smul_apply, smul_eq_mul, Int.cast_ofNat] at this ⊢; linarith
  have hval : -Real.log ‖(evalChar χ₀ x).val * (a.d y_δ : K)‖ =
      (∑ i : Fin g, (χ₀ i : ℝ) * logNorm y_δ.1 i) + (1 / 2 : ℝ) * a.valBilin y_δ y_δ := by
    rw [norm_mul, Real.log_mul (norm_pos_iff.mpr (evalChar χ₀ x).ne_zero).ne' (norm_pos_iff.mpr (a.d y_δ).ne_zero).ne',
      neg_add, neg_log_norm_evalChar, show -Real.log ‖(a.d y_δ : K)‖ = a.valQuad y_δ from rfl,
      a.valQuad_eq_valLin_add_half_valBilin]
    have hlin : a.valLin y_δ = (1 / 2 : ℝ) * ∑ i : Fin g, (χ₀ i : ℝ) * logNorm y_δ.1 i := by
      linarith [a.two_mul_valLin_eq χ₀ hsym y_δ]
    have hχ : ∑ i : Fin g, (χ₀ i : ℝ) * logNorm x i = (1 / 2 : ℝ) * ∑ i : Fin g, (χ₀ i : ℝ) * logNorm y_δ.1 i := by
      rw [hlog, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring
    linarith
  let u : Fin g → ℝ := fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)
  have hcs := valQuadExt_complete_square_of_logNorm_eq ha u hlog
  have hsum : ∑ i : Fin g, u i * logNorm x i =
      (∑ i : Fin g, (m i : ℝ) * logNorm x i) + (1 / 4 : ℝ) * ∑ i : Fin g, (χ₀ i : ℝ) * logNorm y_δ.1 i := by
    simp only [u, add_mul, Finset.sum_add_distrib, hlog, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs : u + (1 / 2 : ℝ) • (fun i ↦ (a.φ y_δ i : ℝ)) =
      fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) + (1 / 2 : ℝ) * (a.φ y_δ i : ℝ) := by ext i; dsimp [u]
  rw [← hrhs, ← hcs, hsum, hval]; ring

end EntireAutomorphyFactor
end RealQuadraticExtension

/-! ### Elementary symmetric polynomial dominance in arbitrary characteristic -/

section ElementarySymmetric
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma norm_sum_lt_of_forall_lt {α : Type*} (s : Finset α) (f : α → K) {B : ℝ} (hB : 0 < B)
    (h : ∀ a ∈ s, ‖f a‖ < B) : ‖∑ a ∈ s, f a‖ < B := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hB
  · obtain ⟨a₀, ha₀s, ha₀⟩ := Finset.exists_mem_eq_sup' hs (fun a ↦ ‖f a‖)
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (f a₀)) fun a ha ↦
      (Finset.le_sup' (fun x ↦ ‖f x‖) ha).trans_eq ha₀).trans_lt (h a₀ ha₀s)

private lemma prod_le_pow_card {α : Type*} (s : Finset α) (g : α → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hg0 : ∀ a ∈ s, 0 ≤ g a) (hgM : ∀ a ∈ s, g a ≤ M) : ∏ a ∈ s, g a ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    exact mul_le_mul (hgM a (Finset.mem_insert_self _ _))
      (ih (fun x hx ↦ hg0 x (Finset.mem_insert_of_mem hx)) (fun x hx ↦ hgM x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hg0 x (Finset.mem_insert_of_mem hx)) hM

theorem coeff_prod_X_sub_C_unique_dominant {ι : Type*} [Fintype ι] (v : ι → K) (S : Finset ι) {k : ℕ}
    (hSk : S.card = k) {M : ℝ} (hM : 0 < M) (hS : ∀ i ∈ S, ‖v i‖ = M) (hnotS : ∀ i ∉ S, ‖v i‖ < M) :
    ‖(-1 : K) ^ k * (∏ i : ι, (Polynomial.X - Polynomial.C (v i))).coeff (Fintype.card ι - k) -
        ∏ i ∈ S, v i‖ < M ^ k ∧
      ‖(∏ i : ι, (Polynomial.X - Polynomial.C (v i))).coeff (Fintype.card ι - k)‖ = M ^ k := by
  classical
  let n := Fintype.card ι; let c := (∏ i : ι, (Polynomial.X - Polynomial.C (v i))).coeff (n - k)
  have hprod : ∏ i : ι, (Polynomial.X - Polynomial.C (v i)) =
      ∑ T ∈ Finset.univ.powerset, Polynomial.C ((-1 : K) ^ T.card * ∏ i ∈ T, v i) * Polynomial.X ^ (n - T.card) := by
    simp_rw [sub_eq_neg_add, Finset.prod_add]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hX : ∏ _i ∈ Finset.univ \ T, (Polynomial.X : Polynomial K) = Polynomial.X ^ (n - T.card) := by
      rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hC : ∏ i ∈ T, (-Polynomial.C (v i)) = Polynomial.C ((-1 : K) ^ T.card * ∏ i ∈ T, v i) := by
      simp_rw [← map_neg, ← map_prod, Finset.prod_neg]
    rw [hX, hC]
  have hcoeff : c = ∑ T ∈ Finset.univ.powersetCard k, (-1 : K) ^ k * ∏ i ∈ T, v i := by
    dsimp only [c]; rw [hprod, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
    have hite : ∀ T ∈ Finset.univ.powerset,
        (if n - k = n - T.card then (-1 : K) ^ T.card * ∏ i ∈ T, v i else 0) =
          if T.card = k then (-1 : K) ^ k * ∏ i ∈ T, v i else 0 := fun T _ ↦ by
      have hk_le : k ≤ n := hSk ▸ S.card_le_univ; have hTn : T.card ≤ n := Finset.card_le_univ T
      by_cases hTk : T.card = k <;> simp [hTk, show n - k = n - T.card ↔ T.card = k by omega]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]; congr 1; ext T; simp [Finset.mem_powersetCard]
  have hmul : (-1 : K) ^ k * c = ∑ T ∈ Finset.univ.powersetCard k, ∏ i ∈ T, v i := by
    rw [hcoeff, Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hSmem : S ∈ Finset.univ.powersetCard k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩
  have hSnorm : ‖∏ i ∈ S, v i‖ = M ^ k := by rw [norm_prod, Finset.prod_congr rfl hS, Finset.prod_const, hSk]
  have hother : ∀ T ∈ (Finset.univ.powersetCard k).erase S, ‖∏ i ∈ T, v i‖ < M ^ k := fun T hT ↦ by
    obtain ⟨hTS, hTmem⟩ := Finset.mem_erase.mp hT; have hTk : T.card = k := (Finset.mem_powersetCard.mp hTmem).2
    obtain ⟨i₀, hi₀T, hi₀S⟩ := Finset.not_subset.mp fun hsub ↦ hTS (Finset.eq_of_subset_of_card_le hsub (by rw [hSk, hTk]))
    have hle : ∀ i ∈ T, ‖v i‖ ≤ M := fun i _ ↦ if hi : i ∈ S then (hS i hi).le else (hnotS i hi).le
    rw [norm_prod, ← Finset.mul_prod_erase T (fun i ↦ ‖v i‖) hi₀T]
    have hrest : ∏ i ∈ T.erase i₀, ‖v i‖ ≤ M ^ (k - 1) := by
      have hc : (T.erase i₀).card = k - 1 := by rw [Finset.card_erase_of_mem hi₀T, hTk]
      exact hc ▸ prod_le_pow_card (T.erase i₀) (fun i ↦ ‖v i‖) hM.le (fun _ _ ↦ norm_nonneg _)
        (fun i hi ↦ hle i (Finset.erase_subset _ _ hi))
    have hkpos : 1 ≤ k := by rw [← hTk]; exact Finset.card_pos.mpr ⟨i₀, hi₀T⟩
    calc ‖v i₀‖ * ∏ i ∈ T.erase i₀, ‖v i‖
        < M * M ^ (k - 1) := (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right (hnotS i₀ hi₀S) (pow_pos hM _))
      _ = M ^ k := by rw [← pow_succ', Nat.sub_add_cancel hkpos]
  have hlt : ‖(-1 : K) ^ k * c - ∏ i ∈ S, v i‖ < M ^ k := by
    rw [hmul, ← Finset.add_sum_erase _ _ hSmem, add_sub_cancel_left]; exact norm_sum_lt_of_forall_lt _ _ (pow_pos hM k) hother
  refine ⟨hlt, ?_⟩
  have hne : ‖(-1 : K) ^ k * c - ∏ i ∈ S, v i‖ ≠ ‖∏ i ∈ S, v i‖ := (hlt.trans_eq hSnorm.symm).ne
  have heq_mul : ‖(-1 : K) ^ k * c‖ = M ^ k := by
    rw [← sub_add_cancel ((-1 : K) ^ k * c) (∏ i ∈ S, v i),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_right (hlt.le.trans_eq hSnorm.symm), hSnorm]
  simpa [norm_mul, norm_pow] using heq_mul

end ElementarySymmetric
end Lib.AlgebraicGeometry.Degeneration
