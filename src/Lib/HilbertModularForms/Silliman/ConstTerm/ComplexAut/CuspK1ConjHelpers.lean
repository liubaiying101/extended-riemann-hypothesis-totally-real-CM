module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CuspRepConjPrep
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.DiamondAdelicConj
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Local Entry Formulas & `cuspC` Bounds for `CuspK1Conj` (`CuspK1ConjHelpers`)

Provides:
- `M_conj_entries`: determinant `1` and explicit 4-entry formulas for
  `(cuspRepToGL P 𝒜)⁻¹ * d⁻¹ * cuspRepToGL P 𝒜 * d`.
- `MConj_inv_mem_adicInt`: automatic integrality of `M⁻¹` when `M.det = 1` and `M` is integral.
- `cuspRep_local_bounds`: local integrality/divisibility bounds on `a * b`, `b * c`, and `ϖ * c * d`.
- `exponent_le_count_cuspC_of_notMem_S0`: `exponent (𝔫 * c.𝔠) v ≤ count v (cuspC P 𝒜)` outside `S₀`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.Descent
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section CuspK1ConjHelpers

variable {F : Type} [Field F] [NumberField F]

/-- Determinant `1` and explicit entry formulas for `(cuspRepToGL P 𝒜)⁻¹ * d⁻¹ * cuspRepToGL P 𝒜 * d`. -/
lemma M_conj_entries (P : PolarizationData F) (𝒜 : CuspRep F)
    (hdet : 𝒜.mat.det = 1) {c_σ : ℕ} (hc_pos : 0 < c_σ) :
    let hcF : (c_σ : F) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    let d : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
      diagGL 1 (unitEmbedding (𝓞 F) F (Units.mk0 (c_σ : F) hcF))
    let M_conj := (cuspRepToGL P 𝒜)⁻¹ * d⁻¹ * cuspRepToGL P 𝒜 * d
    let a := 𝒜.a
    let b := (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 1
    let cm := 𝒜.c
    let dm := (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1
    M_conj.det = 1 ∧
    ∀ v : HeightOneSpectrum (𝓞 F),
      let cv := algebraMap F (v.adicCompletion F) (c_σ : F)
      (((M_conj : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v =
        1 + algebraMap F (v.adicCompletion F) (b * cm) * (1 - cv⁻¹)) ∧
      (((M_conj : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1) v =
        ((P.ϖ 𝒜.cl)⁻¹.1 v) * algebraMap F (v.adicCompletion F) (a * b) * (1 - cv)) ∧
      (((M_conj : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v =
        ((P.ϖ 𝒜.cl).1 v) * algebraMap F (v.adicCompletion F) (cm * dm) * (1 - cv⁻¹)) ∧
      (((M_conj : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v =
        1 + algebraMap F (v.adicCompletion F) (b * cm) * (1 - cv)) := by
  intro hcF d M_conj a b cm dm
  let d_rat : GL (Fin 2) F := diagGLF 1 (Units.mk0 (c_σ : F) hcF)
  have hd_emb : diagEmb d_rat = d := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [d_rat, d, diagEmb, diagGLF, diagGL, TauCeti.diagGL_apply, unitEmbedding_apply]
  let g₀ := componentRep P 𝒜.cl
  have hcomm0 : Commute g₀ d := by
    rw [Commute, SemiconjBy]; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [g₀, componentRep, d, diagGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hMc_eq : M_conj = g₀⁻¹ * diagEmb (𝒜.mat * d_rat⁻¹ * 𝒜.mat⁻¹ * d_rat) * g₀ := by
    have hcomm0' : Commute g₀ (diagEmb d_rat) := hd_emb ▸ hcomm0
    dsimp only [M_conj, cuspRepToGL]
    rw [mul_inv_rev, ← map_inv, inv_inv, ← hd_emb]
    calc (g₀⁻¹ * diagEmb 𝒜.mat) * (diagEmb d_rat)⁻¹ * (diagEmb 𝒜.mat⁻¹ * g₀) * diagEmb d_rat
        = g₀⁻¹ * diagEmb 𝒜.mat * (diagEmb d_rat)⁻¹ * diagEmb 𝒜.mat⁻¹ * (g₀ * diagEmb d_rat) := by group
      _ = g₀⁻¹ * diagEmb 𝒜.mat * (diagEmb d_rat)⁻¹ * diagEmb 𝒜.mat⁻¹ * (diagEmb d_rat * g₀) := by
          rw [hcomm0'.eq]
      _ = g₀⁻¹ * diagEmb (𝒜.mat * d_rat⁻¹ * 𝒜.mat⁻¹ * d_rat) * g₀ := by
          simp only [map_mul, map_inv, mul_assoc]
  have hdet' : (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 0 * (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 1 * (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using congrArg Units.val hdet
  have hinv_mat : (↑𝒜.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) = !![dm, -b; -cm, a] := by
    let Minv : Matrix (Fin 2) (Fin 2) F := !![dm, -b; -cm, a]
    have hmul : Minv * (𝒜.mat : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Minv, a, b, cm, dm, CuspRep.a, CuspRep.c, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination hdet' | ring
    calc (↑𝒜.mat⁻¹ : Matrix (Fin 2) (Fin 2) F)
        = (Minv * (𝒜.mat : Matrix (Fin 2) (Fin 2) F)) * (↑𝒜.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
            rw [hmul, one_mul]
      _ = Minv := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hdr_inv : (↑d_rat⁻¹ : Matrix (Fin 2) (Fin 2) F) = !![1, 0; 0, (c_σ : F)⁻¹] := by
    have hmul : (!![1, 0; 0, (c_σ : F)⁻¹] : Matrix (Fin 2) (Fin 2) F) *
        (d_rat : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [d_rat, diagGLF, Matrix.mul_apply, Fin.sum_univ_two, hcF]
    calc (↑d_rat⁻¹ : Matrix (Fin 2) (Fin 2) F)
        = (!![1, 0; 0, (c_σ : F)⁻¹] * (d_rat : Matrix (Fin 2) (Fin 2) F)) *
            (↑d_rat⁻¹ : Matrix (Fin 2) (Fin 2) F) := by rw [hmul, one_mul]
      _ = !![1, 0; 0, (c_σ : F)⁻¹] := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hX_entry : ((𝒜.mat * d_rat⁻¹ * 𝒜.mat⁻¹ * d_rat : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![1 + b * cm * (1 - (c_σ : F)⁻¹), a * b * (1 - (c_σ : F));
         cm * dm * (1 - (c_σ : F)⁻¹), 1 + b * cm * (1 - (c_σ : F))] := by
    change (𝒜.mat : Matrix (Fin 2) (Fin 2) F) * (↑d_rat⁻¹ : Matrix (Fin 2) (Fin 2) F) *
      (↑𝒜.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) * (d_rat : Matrix (Fin 2) (Fin 2) F) = _
    rw [hinv_mat, hdr_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [d_rat, diagGLF, a, b, cm, dm, CuspRep.a, CuspRep.c, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet'
    · field_simp [hcF]; ring
    · ring
    · field_simp [hcF]; linear_combination hdet'
  have hMc_det : M_conj.det = 1 := by
    dsimp only [M_conj]; simp only [map_mul, map_inv]
    rw [mul_right_comm ((cuspRepToGL P 𝒜).det⁻¹) (d.det⁻¹) (cuspRepToGL P 𝒜).det,
      inv_mul_cancel, one_mul, inv_mul_cancel]
  have hg0_inv : g₀⁻¹ = diagGL (P.ϖ 𝒜.cl)⁻¹ 1 := by
    apply inv_eq_of_mul_eq_one_right; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [g₀, componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hMc_det, fun v ↦ ?_⟩
  have hdiag_entry (i j : Fin 2) :
      ((diagEmb (𝒜.mat * d_rat⁻¹ * 𝒜.mat⁻¹ * d_rat) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v =
        algebraMap F (v.adicCompletion F)
          (((𝒜.mat * d_rat⁻¹ * 𝒜.mat⁻¹ * d_rat : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j) := rfl
  have hg0_entry (i j : Fin 2) : ((g₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v =
      if i = j then (if i = 0 then (P.ϖ 𝒜.cl).1 v else 1) else 0 := by
    fin_cases i <;> fin_cases j <;> simp [g₀, componentRep, diagGL]
  have hg0i_entry (i j : Fin 2) : ((↑g₀⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v =
      if i = j then (if i = 0 then (P.ϖ 𝒜.cl)⁻¹.1 v else 1) else 0 := by
    rw [hg0_inv]; fin_cases i <;> fin_cases j <;> simp [diagGL]
  rw [hMc_eq]
  have hmat_v (i j : Fin 2) :
      (((g₀⁻¹ * diagEmb (𝒜.mat * d_rat⁻¹ * 𝒜.mat⁻¹ * d_rat) * g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v =
        ((↑g₀⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i i) v *
          algebraMap F (v.adicCompletion F)
            (((𝒜.mat * d_rat⁻¹ * 𝒜.mat⁻¹ * d_rat : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j) *
          ((g₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) j j) v := by
    rw [Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
      hg0_entry, hg0i_entry, hdiag_entry]
    fin_cases i <;> fin_cases j <;> simp
  have hϖ_ne : (P.ϖ 𝒜.cl).1 v ≠ 0 := coe_units_apply_ne_zero (P.ϖ 𝒜.cl) v
  have h00 : (!![1 + b * cm * (1 - (c_σ : F)⁻¹), a * b * (1 - (c_σ : F));
      cm * dm * (1 - (c_σ : F)⁻¹), 1 + b * cm * (1 - (c_σ : F))] : Matrix (Fin 2) (Fin 2) F) 0 0 =
      1 + b * cm * (1 - (c_σ : F)⁻¹) := rfl
  have h01 : (!![1 + b * cm * (1 - (c_σ : F)⁻¹), a * b * (1 - (c_σ : F));
      cm * dm * (1 - (c_σ : F)⁻¹), 1 + b * cm * (1 - (c_σ : F))] : Matrix (Fin 2) (Fin 2) F) 0 1 =
      a * b * (1 - (c_σ : F)) := rfl
  have h10 : (!![1 + b * cm * (1 - (c_σ : F)⁻¹), a * b * (1 - (c_σ : F));
      cm * dm * (1 - (c_σ : F)⁻¹), 1 + b * cm * (1 - (c_σ : F))] : Matrix (Fin 2) (Fin 2) F) 1 0 =
      cm * dm * (1 - (c_σ : F)⁻¹) := rfl
  have h11 : (!![1 + b * cm * (1 - (c_σ : F)⁻¹), a * b * (1 - (c_σ : F));
      cm * dm * (1 - (c_σ : F)⁻¹), 1 + b * cm * (1 - (c_σ : F))] : Matrix (Fin 2) (Fin 2) F) 1 1 =
      1 + b * cm * (1 - (c_σ : F)) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmat_v, hg0i_entry, hg0_entry, hX_entry, h00]
    simp [FiniteAdeleRing.coe_units_inv_apply]
    rw [mul_comm ((P.ϖ 𝒜.cl).1 v)⁻¹, mul_assoc, inv_mul_cancel₀ hϖ_ne, mul_one]
  · rw [hmat_v, hg0i_entry, hg0_entry, hX_entry, h01]
    simp; ring
  · rw [hmat_v, hg0i_entry, hg0_entry, hX_entry, h10]
    simp; ring
  · rw [hmat_v, hg0i_entry, hg0_entry, hX_entry, h11]
    simp

/-- If `M.det = 1` and `M` has integral entries at `v`, then `M⁻¹` also has integral entries at `v`. -/
lemma MConj_inv_mem_adicInt {v : HeightOneSpectrum (𝓞 F)} {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hdet : M.det = 1)
    (hM_int : ∀ i j, ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v ∈ v.adicCompletionIntegers F)
    (i j : Fin 2) :
    (((↑M⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ∈ v.adicCompletionIntegers F := by
  have hdet' : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using congrArg Units.val hdet
  let A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    !![(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, -(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1;
       -(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0]
  have hAM : A * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = 1 := by
    apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hdet' | ring
  have hinv_eq : (↑M⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = A := by
    calc (↑M⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])
        = (A * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) * (↑M⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
            rw [hAM, one_mul]
      _ = A := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [hinv_eq]; fin_cases i <;> fin_cases j <;> simp [A]
  · exact hM_int 1 1
  · exact hM_int 0 1
  · exact hM_int 1 0
  · exact hM_int 0 0

/-- Local valuation/integrality bounds for `a * b`, `b * c`, and `ϖ * c * d` at a `GoodCuspRep`. -/
lemma cuspRep_local_bounds [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {c : OddQuadShiftChar F}
    {𝒜 : CuspRep F} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (h𝒜 : GoodCuspRep P p 𝔫 c 𝒜 g) :
    let a := 𝒜.a; let b := (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 1
    let cm := 𝒜.c; let dm := (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1
    (∀ v, ((P.ϖ 𝒜.cl)⁻¹.1 v) * algebraMap F (v.adicCompletion F) (a * b) ∈ v.adicCompletionIntegers F) ∧
    (∃ r ∈ cuspC P 𝒜, algebraMap (𝓞 F) F r = b * cm) ∧
    (∀ v : HeightOneSpectrum (𝓞 F), Valued.v (((P.ϖ 𝒜.cl).1 v) *
        algebraMap F (v.adicCompletion F) (cm * dm)) ≤
      if 𝒜.c = 0 then 0 else WithZero.exp (-FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F))) ∧
    (∀ v ∈ S0Set P p 𝔫 𝒜, Valued.v (((P.ϖ 𝒜.cl).1 v) * algebraMap F (v.adicCompletion F) (cm * dm)) ≤
      WithZero.exp (-1 : ℤ)) := by
  intro a b cm dm
  have hab_per : a * b ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
    have haB : a ∈ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) :=
      (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ a ≤ _) (FractionalIdeal.mem_spanSingleton_self _ a)
    have hmul := FractionalIdeal.mul_mem_mul haB h𝒜.b_mem
    rwa [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
  have hab_int : ∀ v, ((P.ϖ 𝒜.cl)⁻¹.1 v) * algebraMap F (v.adicCompletion F) (a * b) ∈
      v.adicCompletionIntegers F := fun v ↦ by
    obtain ⟨x, hx, hxeq⟩ := (Subgroup.mem_inf.mp (E12_mem_gamma P 1 𝒜.cl hab_per)).2
    have h01 : ((x : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1) v =
        ((P.ϖ 𝒜.cl)⁻¹.1 v) * algebraMap F (v.adicCompletion F) (a * b) := by
      have hx' : x = (componentRep P 𝒜.cl)⁻¹ * diagEmb (E12 (a * b)) * componentRep P 𝒜.cl := by
        rw [← hxeq]; change x = (componentRep P 𝒜.cl)⁻¹ * (componentRep P 𝒜.cl * x * (componentRep P 𝒜.cl)⁻¹) *
          componentRep P 𝒜.cl; group
      rw [hx']; have hgi : (componentRep P 𝒜.cl)⁻¹ = diagGL (P.ϖ 𝒜.cl)⁻¹ 1 := by
        apply inv_eq_of_mul_eq_one_right; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
      rw [Units.val_mul, Units.val_mul, hgi]
      simp [componentRep, diagGL, diagEmb, E12_coe, Matrix.mul_apply, Fin.sum_univ_two]
      left; rfl
    rw [← h01]; exact mem_integralAdeles.mp ((mem_level1_iff.mp hx).1 0 1) v
  have hbc : ∃ r ∈ cuspC P 𝒜, algebraMap (𝓞 F) F r = b * cm := by
    have hmul := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ cm) h𝒜.b_mem
    rw [mul_comm cm, ← mul_assoc] at hmul
    change b * cm ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) *
        ↑(cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) at hmul
    rw [Units.val_inv_eq_inv_val, ← cuspC_coe_eq, FractionalIdeal.mem_coeIdeal] at hmul
    rcases hmul with ⟨r, hr, hreq⟩; exact ⟨r, hr, hreq⟩
  have he21_wcd : ∀ (𝔍 : (Ideal (𝓞 F))⁰),
      cm * dm ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔍.1 : FractionalIdeal (𝓞 F)⁰ F) →
      ∀ v : HeightOneSpectrum (𝓞 F),
        Valued.v (((P.ϖ 𝒜.cl).1 v) * algebraMap F (v.adicCompletion F) (cm * dm)) ≤
          WithZero.exp (-((narrowRayModulus 𝔍).exponent v : ℤ)) := fun 𝔍 hmem v ↦ by
    obtain ⟨x, hx, hxeq⟩ := (Subgroup.mem_inf.mp (E21_mem_gamma P 𝔍 𝒜.cl hmem)).2
    have h10 : ((x : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v =
        ((P.ϖ 𝒜.cl).1 v) * algebraMap F (v.adicCompletion F) (cm * dm) := by
      have hx' : x = (componentRep P 𝒜.cl)⁻¹ * diagEmb (E21 (cm * dm)) * componentRep P 𝒜.cl := by
        rw [← hxeq]; change x = (componentRep P 𝒜.cl)⁻¹ * (componentRep P 𝒜.cl * x * (componentRep P 𝒜.cl)⁻¹) *
          componentRep P 𝒜.cl; group
      rw [hx']; have hgi : (componentRep P 𝒜.cl)⁻¹ = diagGL (P.ϖ 𝒜.cl)⁻¹ 1 := by
        apply inv_eq_of_mul_eq_one_right; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
      rw [Units.val_mul, Units.val_mul, hgi]
      simp [componentRep, diagGL, diagEmb, E21_coe, Matrix.mul_apply, Fin.sum_univ_two]
      change algebraMap F (v.adicCompletion F) cm * algebraMap F (v.adicCompletion F) dm *
          ((P.ϖ 𝒜.cl).1 v) = _
      ring
    rw [← h10]
    exact valued_le_of_mem_completedIdeal
      (Ideal.le_of_dvd ((narrowRayModulus 𝔍).pow_exponent_dvd_finitePart v))
      (mem_level1_iff.mp hx).2.2.1
  refine ⟨hab_int, hbc, fun v ↦ ?_, fun v hvS ↦ ?_⟩
  · by_cases hc0 : 𝒜.c = 0
    · simp [hc0, cm]
    · have hc_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
        have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
        rw [cuspC_coe_eq] at hJ0; simp [hc0, Units.ne_zero] at hJ0
      let 𝔍 : (Ideal (𝓞 F))⁰ := ⟨cuspC P 𝒜, mem_nonZeroDivisors_of_ne_zero hc_ne⟩
      have hmem : cm * dm ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          (𝔍.1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hmul := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ cm) h𝒜.d_mem
        have heq : FractionalIdeal.spanSingleton (𝓞 F)⁰ cm * ↑(cuspB P 𝒜)⁻¹ =
            (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔍.1 : FractionalIdeal (𝓞 F)⁰ F) := by
          calc FractionalIdeal.spanSingleton (𝓞 F)⁰ cm * ↑(cuspB P 𝒜)⁻¹
              = ((periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
                  (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)) *
                  (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * ↑(cuspB P 𝒜)⁻¹) := by
                  rw [inv_mul_cancel₀ (Units.ne_zero _), one_mul]
            _ = (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
                  (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c *
                    (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * ↑(cuspB P 𝒜)⁻¹) := by ring
            _ = (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔍.1 : FractionalIdeal (𝓞 F)⁰ F) := by
                  simp only [Units.val_inv_eq_inv_val]; rw [← cuspC_coe_eq]
        rwa [heq] at hmul
      have hbd := he21_wcd 𝔍 hmem v
      simp only [hc0, ↓reduceIte]
      rwa [Modulus.exponent_def, narrowRayModulus_finitePart, ← FractionalIdeal.count_coeIdeal F v hc_ne] at hbd
  · have hc_perB : cm ∈ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) *
        (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have hcB : FractionalIdeal.spanSingleton (𝓞 F)⁰ cm * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) ≤
          (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := le_sup_right
      have hmul := mul_le_mul_of_nonneg_right hcB
        (zero_le : (0 : FractionalIdeal (𝓞 F)⁰ F) ≤ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
      rw [mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one] at hmul
      exact hmul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ cm)
    have hmem : cm * dm ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        ((primeIdeal0 v).1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hmul := FractionalIdeal.mul_mem_mul hc_perB (h𝒜.d_mem_S0 v hvS)
      have heq : ((cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
          ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * ↑(cuspB P 𝒜)⁻¹) =
          (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ((primeIdeal0 v).1 : FractionalIdeal (𝓞 F)⁰ F) := by
        calc ((cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
            ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * ↑(cuspB P 𝒜)⁻¹)
            = (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) *
              ((cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * ↑(cuspB P 𝒜)⁻¹) := by ring
          _ = (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ((primeIdeal0 v).1 : FractionalIdeal (𝓞 F)⁰ F) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]; rfl
      rwa [heq] at hmul
    simpa [narrowRayModulus_exponent_primeIdeal0] using he21_wcd (primeIdeal0 v) hmem v

/-- Outside `S₀`, `(narrowRayModulus (𝔫 * c.𝔠)).exponent v ≤ count F v (cuspC P 𝒜)`. -/
lemma exponent_le_count_cuspC_of_notMem_S0 [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {c : OddQuadShiftChar F}
    (hcop_c : IsCoprime c.𝔠.1 𝔫.1)
    (hsqf : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (p : 𝓞 F) ∈ v.asIdeal →
      (narrowRayModulus 𝔫).exponent v ≤ 1)
    {𝒜 : CuspRep F} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (h𝒜 : GoodCuspRep P p 𝔫 c 𝒜 g)
    (hc0 : 𝒜.c ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (hv_dvd : v.asIdeal ∣ (𝔫 * c.𝔠).1) (hv_nS0 : v ∉ S0Set P p 𝔫 𝒜) :
    ((narrowRayModulus (𝔫 * c.𝔠)).exponent v : ℤ) ≤
      FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hc_ne_bot : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
    have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
    rw [cuspC_coe_eq] at hJ0; simp [hc0, Units.ne_zero] at hJ0
  have hcount_ge {𝔮 : (Ideal (𝓞 F))⁰} (hdvd : 𝔮.1 ∣ cuspC P 𝒜) :
      ((narrowRayModulus 𝔮).exponent v : ℤ) ≤ FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle := Modulus.exponent_mono (Modulus.dvd_iff (𝔪 := narrowRayModulus 𝔮)
      (𝔫 := narrowRayModulus ⟨cuspC P 𝒜, mem_nonZeroDivisors_of_ne_zero hc_ne_bot⟩) |>.mpr
      ⟨hdvd, Finset.Subset.refl _⟩) v
    simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hle ⊢
    rw [FractionalIdeal.count_coeIdeal F v hc_ne_bot]
    exact_mod_cast hle
  have hexp_mul : (narrowRayModulus (𝔫 * c.𝔠)).exponent v =
      (narrowRayModulus 𝔫).exponent v + (narrowRayModulus c.𝔠).exponent v := by
    have h := FractionalIdeal.count_mul F v
      (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔫.2))
      (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero c.𝔠.2))
    rw [← FractionalIdeal.coeIdeal_mul,
      show (𝔫.1 * c.𝔠.1 : Ideal (𝓞 F)) = (𝔫 * c.𝔠).1 from rfl,
      FractionalIdeal.count_coeIdeal F v (by
        simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (𝔫 * c.𝔠).2),
      FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2),
      FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero c.𝔠.2),
      ← narrowRayModulus_finitePart, ← Modulus.exponent_def,
      ← narrowRayModulus_finitePart, ← Modulus.exponent_def,
      ← narrowRayModulus_finitePart, ← Modulus.exponent_def] at h
    omega
  rw [hexp_mul]
  rcases v.isPrime.mul_le.mp (Ideal.le_of_dvd hv_dvd) with hvn_le | hvc_le
  · have hvn : v.asIdeal ∣ 𝔫.1 := Ideal.dvd_iff_le.mpr hvn_le
    have hv_nc : ¬ v.asIdeal ∣ c.𝔠.1 := fun hvc ↦ v.isPrime.ne_top <| top_le_iff.mp <|
      Ideal.isCoprime_iff_sup_eq.mp hcop_c ▸ sup_le (Ideal.le_of_dvd hvc) hvn_le
    have hec : (narrowRayModulus c.𝔠).exponent v = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hv_nc <|
      ((dvd_pow_self v.asIdeal hpos.ne').trans ((narrowRayModulus c.𝔠).pow_exponent_dvd_finitePart v)).trans
        (by simp)
    rw [hec, add_zero]
    have hsupp : v ∈ (narrowRayModulus 𝔫).support :=
      (Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr (by simpa [narrowRayModulus_finitePart] using hvn)
    by_cases hvp : (p : 𝓞 F) ∈ v.asIdeal
    · have hexp_p : (narrowRayModulus (pPartIdeal p 𝔫)).exponent v = (narrowRayModulus 𝔫).exponent v := by
        rw [pPartIdeal, narrowRayModulus_exponent_prod_pow]
        split_ifs with h_mem
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨hsupp, hvp⟩) h_mem
      rw [← hexp_p]
      exact hcount_ge h𝒜.p_dvd_C
    · have hvdC : v.asIdeal ∣ cuspC P 𝒜 := by
        by_contra hndvd
        exact hv_nS0 (Finset.mem_filter.mpr ⟨hsupp, hvp, hndvd⟩)
      have h1 : (1 : ℤ) ≤ FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
        have := hcount_ge (𝔮 := primeIdeal0 v) hvdC
        simpa [narrowRayModulus_exponent_primeIdeal0] using this
      exact (Int.ofNat_le.mpr (hsqf v hvp)).trans h1
  · have hvc : v.asIdeal ∣ c.𝔠.1 := Ideal.dvd_iff_le.mpr hvc_le
    have hv_nn : ¬ v.asIdeal ∣ 𝔫.1 := fun hvn ↦ v.isPrime.ne_top <| top_le_iff.mp <|
      Ideal.isCoprime_iff_sup_eq.mp hcop_c ▸ sup_le hvc_le (Ideal.le_of_dvd hvn)
    have hen : (narrowRayModulus 𝔫).exponent v = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hv_nn <|
      ((dvd_pow_self v.asIdeal hpos.ne').trans ((narrowRayModulus 𝔫).pow_exponent_dvd_finitePart v)).trans
        (by simp)
    rw [hen, zero_add]
    exact hcount_ge h𝒜.c_dvd_C

end CuspK1ConjHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
