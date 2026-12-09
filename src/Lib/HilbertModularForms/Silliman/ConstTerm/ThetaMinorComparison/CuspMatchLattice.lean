module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspLatticeSplit
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cusp Lattice Functoriality and `hcusp_match` Comparison

Scalar and `E12` compatibility of `cuspU1`, `isEvenCuspMat_E12_mul`, `cuspU1_of_crossLat`, and
`cuspMatch_det_and_cuspU1`.
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section CuspMatch

variable {F : Type} [Field F] [NumberField F]

lemma cuspU1_scalar_mul (P : PolarizationData F) (cl : NarrowClassGroup F) (s : Fˣ)
    (γ : GL (Fin 2) F) :
    (cuspU1 P cl (Matrix.GeneralLinearGroup.scalar (Fin 2) s * γ) : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ (s : F) * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
  have h00 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) s * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (s : F) * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 := by
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) s * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 =
      (s : F) * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 := by
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  change spanSingleton (𝓞 F)⁰ _ + spanSingleton (𝓞 F)⁰ _ * _ =
    spanSingleton (𝓞 F)⁰ (s : F) * (spanSingleton (𝓞 F)⁰ _ + spanSingleton (𝓞 F)⁰ _ * _)
  rw [h00, h10, map_mul, map_mul, mul_assoc, mul_add]

lemma cuspU1_E12_mul (P : PolarizationData F) (cl : NarrowClassGroup F) {m : F}
    (hm : m ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)) (γ : GL (Fin 2) F) :
    cuspU1 P cl (E12 m * γ) = cuspU1 P cl γ := by
  apply Units.ext; ext y
  rw [mem_cuspU1_iff_exists_vecMul, mem_cuspU1_iff_exists_vecMul]
  have hE (v : Fin 2 → F) (t : F) (ht : t ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F))
      (hv : v ∈ polarizationLattice (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) :
      v ᵥ* (E12 t : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv
    rw [← coe_periodIdeal_eq_inv_mul_dual P cl] at hv1
    refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
    · simpa [E12_coe, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hv0
    · rw [← coe_periodIdeal_eq_inv_mul_dual P cl]
      have h1 : (v ᵥ* (E12 t : Matrix (Fin 2) (Fin 2) F)) 1 = v 0 * t + v 1 := by
        simp [E12_coe, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [h1]
      exact ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
        (by simpa [one_mul] using mul_mem_mul hv0 ht) hv1
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v ᵥ* (E12 m : Matrix (Fin 2) (Fin 2) F), hE v m hm hv,
      by rw [Matrix.vecMul_vecMul, ← Units.val_mul]⟩
  · rintro ⟨v, hv, rfl⟩
    have hmn : -m ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) :=
      ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem hm
    refine ⟨v ᵥ* (E12 (-m) : Matrix (Fin 2) (Fin 2) F), hE v (-m) hmn hv, ?_⟩
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, ← mul_assoc]
    have hinv : E12 (-m) * E12 m = 1 := Units.ext <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E12_coe, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv, one_mul]

/-- Left multiplication by `E12 m` with `m ∈ 2 · periodIdeal P cl` preserves `IsEvenCuspMat`. -/
theorem isEvenCuspMat_E12_mul {P : PolarizationData F} {cl : NarrowClassGroup F}
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) {m : F}
    (hm : m ∈ spanSingleton (𝓞 F)⁰ (2 : F) * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)) :
    IsEvenCuspMat P cl (E12 m * γ) := by
  obtain ⟨hγ_pos, M, x₁, x₂, hfac, hMint, hMdet, hev⟩ := hγ
  obtain ⟨m₀, hm₀, rfl⟩ := mem_singleton_mul.mp hm
  let u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P cl)⁻¹ * diagEmb (E12 (2 * m₀)) * componentRep P cl
  let mT₀ : 𝔸ᶠ[𝓞 F, F] := (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] m₀
  have hmT₀_int : mT₀ ∈ integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff (P.ϖ cl) (P.toFractionalIdeal_ϖ cl)).mp
      ((algebraMap_mem_finiteAdelicIdeal_iff (periodIdeal P cl) m₀).mpr hm₀)
  have hu_mat : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![1, algebraMap F 𝔸ᶠ[𝓞 F, F] (2 : F) * mT₀; 0, 1] := by
    apply Matrix.ext; intro i j
    rw [Units.val_mul, Units.val_mul, componentRep_inv_eq P cl]
    have h12 (r s : Fin 2) : (diagEmb (E12 (2 * m₀)) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((E12 (2 * m₀) : Matrix (Fin 2) (Fin 2) F) r s) := rfl
    fin_cases i <;> fin_cases j <;>
      simp [componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, h12, E12_coe, mT₀,
        map_mul, mul_left_comm]
  have h2_int : algebraMap F 𝔸ᶠ[𝓞 F, F] (2 : F) ∈ integralAdeles (𝓞 F) F := by
    rw [show (2 : F) = 1 + 1 by norm_num, map_add, map_one]
    exact add_mem (one_mem _) (one_mem _)
  have hu_int (i j : Fin 2) : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hu_mat]; fin_cases i <;> fin_cases j <;>
      first | exact one_mem _ | exact mul_mem h2_int hmT₀_int | exact zero_mem _
  have hu_det : u.det = 1 := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hu_mat]; simp
  refine ⟨mul_mem (E12_mem_GL2Plus _) hγ_pos, u * M, x₁, x₂, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hfac]; dsimp only [u]; group
  · intro i j; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu_int i 0) (hMint 0 j)) (mul_mem (hu_int i 1) (hMint 1 j))
  · rw [map_mul, hu_det, one_mul]; exact hMdet
  · intro v hv2
    rcases hev v hv2 with h00 | h10
    · left
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu_mat]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
      refine (Valuation.map_add _ _ _).trans (max_le h00 ?_)
      rw [map_mul, map_mul, valued_algebraMap_eq]
      have hle1 : Valued.v (mT₀ v) ≤ 1 :=
        (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp hmT₀_int v)
      have hle2 : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) ≤ 1 :=
        (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp (hMint 1 0) v)
      calc v.valuation F (2 : F) * Valued.v (mT₀ v) *
            Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v)
          ≤ v.valuation F (2 : F) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hle1 zero_le) hle2 zero_le zero_le
        _ = v.valuation F (2 : F) := by rw [mul_one, mul_one]
    · right
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu_mat]
      simpa using h10

/-- Cross-orbit lattice compatibility: if `v ∈ L(P.t c₀) ↔ v ᵥ* α⁻¹ ∈ 𝔞 • L(P.t c_j)`, then
`cuspU1 P c₀ g = 𝔞 * cuspU1 P c_j (α * g)`. -/
theorem cuspU1_of_crossLat (P : PolarizationData F) (c₀ c_j : NarrowClassGroup F)
    {α : GL (Fin 2) F} {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* ((α⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P.t c_j : FractionalIdeal (𝓞 F)⁰ F))
    (g : GL (Fin 2) F) :
    (cuspU1 P c₀ g : FractionalIdeal (𝓞 F)⁰ F) =
      (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * (cuspU1 P c_j (α * g) : FractionalIdeal (𝓞 F)⁰ F) := by
  have hmem_smul (w : Fin 2 → F) :
      w ∈ 𝔞 • polarizationLattice (P.t c_j : FractionalIdeal (𝓞 F)⁰ F) ↔
        w 0 ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) ∧
        w 1 ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P c_j : FractionalIdeal (𝓞 F)⁰ F) := by
    have hsm : 𝔞 • polarizationLattice (P.t c_j : FractionalIdeal (𝓞 F)⁰ F) =
        { carrier := {w | w 0 ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) ∧
            w 1 ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P c_j : FractionalIdeal (𝓞 F)⁰ F)}
          add_mem' := fun ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
          zero_mem' := ⟨zero_mem _, zero_mem _⟩
          smul_mem' := fun r _ hw ↦ ⟨Submodule.smul_mem _ r hw.1, Submodule.smul_mem _ r hw.2⟩ } := by
      apply le_antisymm
      · refine Submodule.smul_le.mpr fun r hr u hu ↦ ?_
        obtain ⟨hu0, hu1⟩ := mem_polarizationLattice.mp hu
        rw [← coe_periodIdeal_eq_inv_mul_dual P c_j] at hu1
        have hrF : algebraMap (𝓞 F) F r ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) :=
          (mem_coeIdeal (𝓞 F)⁰).mpr ⟨r, hr, rfl⟩
        exact ⟨by simpa [Algebra.smul_def, mul_one] using mul_mem_mul hrF hu0,
          by simpa [Algebra.smul_def] using mul_mem_mul hrF hu1⟩
      · rintro w ⟨hw0, hw1⟩
        have hw0' : ![w 0, (0 : F)] ∈ 𝔞 • polarizationLattice (P.t c_j : FractionalIdeal (𝓞 F)⁰ F) := by
          obtain ⟨r, hr, hreq⟩ := (mem_coeIdeal (𝓞 F)⁰).mp hw0
          rw [← hreq, show ![algebraMap (𝓞 F) F r, (0 : F)] = r • ![(1 : F), 0] by
            ext i; fin_cases i <;> simp [Algebra.smul_def]]
          exact Submodule.smul_mem_smul hr
            (mem_polarizationLattice.mpr ⟨one_mem_one (𝓞 F)⁰, zero_mem _⟩)
        have hw1' : ![(0 : F), w 1] ∈ 𝔞 • polarizationLattice (P.t c_j : FractionalIdeal (𝓞 F)⁰ F) := by
          have hw1_sub : w 1 ∈ ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) *
              ((periodIdeal P c_j : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
            rw [← FractionalIdeal.coeToSubmodule_mul]; exact hw1
          refine Submodule.mul_induction_on hw1_sub (fun a ha b hb ↦ ?_) (fun x y ha hb ↦ by
            rw [show ![(0 : F), x + y] = ![0, x] + ![0, y] by ext i; fin_cases i <;> simp]
            exact Submodule.add_mem _ ha hb)
          obtain ⟨r, hr, rfl⟩ := (mem_coeIdeal (𝓞 F)⁰).mp (show a ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) from ha)
          rw [show ![(0 : F), algebraMap (𝓞 F) F r * b] = r • ![0, b] by
            ext i; fin_cases i <;> simp [Algebra.smul_def]]
          exact Submodule.smul_mem_smul hr
            (mem_polarizationLattice.mpr ⟨zero_mem _, by rwa [← coe_periodIdeal_eq_inv_mul_dual P c_j]⟩)
        have hsum : w = ![w 0, 0] + ![0, w 1] := by ext i; fin_cases i <;> simp
        rw [hsum]; exact Submodule.add_mem _ hw0' hw1'
    exact (congrArg (w ∈ ·) hsm).to_iff
  let 𝔟j := (periodIdeal P c_j : FractionalIdeal (𝓞 F)⁰ F)
  let a' := ((α * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0
  let c' := ((α * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0
  have hRHS : (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * (cuspU1 P c_j (α * g) : FractionalIdeal (𝓞 F)⁰ F) =
      (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * spanSingleton (𝓞 F)⁰ a' ⊔
        ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) * 𝔟j) * spanSingleton (𝓞 F)⁰ c' := by
    change (𝔞 : FractionalIdeal (𝓞 F)⁰ F) *
      (spanSingleton (𝓞 F)⁰ a' + spanSingleton (𝓞 F)⁰ c' * 𝔟j) =
      (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * spanSingleton (𝓞 F)⁰ a' +
        ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) * 𝔟j) * spanSingleton (𝓞 F)⁰ c'
    rw [mul_add]; congr 1; ac_rfl
  let I₀ : FractionalIdeal (𝓞 F)⁰ F := (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * spanSingleton (𝓞 F)⁰ a'
  let I₁ : FractionalIdeal (𝓞 F)⁰ F := ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) * 𝔟j) * spanSingleton (𝓞 F)⁰ c'
  rw [hRHS]; ext y
  rw [mem_cuspU1_iff_exists_vecMul]
  constructor
  · rintro ⟨v, hv, rfl⟩
    let w := v ᵥ* ((α⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
    obtain ⟨hw0, hw1⟩ := (hmem_smul w).mp ((hlat v).mp hv)
    have hvg : v ᵥ* (g : Matrix (Fin 2) (Fin 2) F) =
        w ᵥ* ((α * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
      dsimp only [w]; rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel_left]
    rw [hvg]; show (w ᵥ* ((α * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 0 ∈
      (I₀ : Submodule (𝓞 F) F) ⊔ (I₁ : Submodule (𝓞 F) F)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact Submodule.mem_sup.mpr
      ⟨w 0 * a', mul_mem_mul hw0 (mem_spanSingleton_self (𝓞 F)⁰ a'),
       w 1 * c', mul_mem_mul hw1 (mem_spanSingleton_self (𝓞 F)⁰ c'), rfl⟩
  · intro hy
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ (I₀ : Submodule (𝓞 F) F) ⊔ (I₁ : Submodule (𝓞 F) F) from hy)
    have hy₀' : y₀ ∈ spanSingleton (𝓞 F)⁰ a' * (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := by rwa [mul_comm]
    have hy₁' : y₁ ∈ spanSingleton (𝓞 F)⁰ c' * ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) * 𝔟j) := by rwa [mul_comm]
    obtain ⟨w₀, hw₀, rfl⟩ := mem_singleton_mul.mp hy₀'
    obtain ⟨w₁, hw₁, rfl⟩ := mem_singleton_mul.mp hy₁'
    let w : Fin 2 → F := ![w₀, w₁]
    let v : Fin 2 → F := w ᵥ* (α : Matrix (Fin 2) (Fin 2) F)
    have hvw : v ᵥ* ((α⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = w := by
      simp [v, Matrix.vecMul_vecMul]
    refine ⟨v, (hlat v).mpr (hvw.symm ▸ (hmem_smul w).mpr ⟨hw₀, hw₁⟩), ?_⟩
    rw [show v ᵥ* (g : Matrix (Fin 2) (Fin 2) F) =
        w ᵥ* ((α * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) by
      simp [v, Matrix.vecMul_vecMul]]
    simp [w, a', c', Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Determinant and `cuspU1` comparison from `hcusp_match`:
`toPrincipalIdeal γ_g.det = P'.t cl * (P.t cl)⁻¹` and `cuspU1 P cl γ_g = toPrincipalIdeal γ_g.det * cuspB P' 𝒜`. -/
theorem cuspMatch_det_and_cuspU1 {P P' : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝒜 : CuspRep F} (h𝒜_det : 𝒜.mat.det = 1)
    {t : F} {γ_g : GL (Fin 2) F} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (hmatch : cuspRepToGL P' 𝒜 =
      diagEmb (E12 (-t)) * (diagEmb γ_g⁻¹ * componentRep P 𝒜.cl) * u) :
    toPrincipalIdeal (𝓞 F) F γ_g.det = P'.t 𝒜.cl * (P.t 𝒜.cl)⁻¹ ∧
    cuspU1 P 𝒜.cl γ_g = toPrincipalIdeal (𝓞 F) F γ_g.det * cuspB P' 𝒜 := by
  have hu_int : ∀ i j, (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
    ((mem_level1_iff (N := 𝔫.1)).mp hu).1
  have hu_det : u.det ∈ integralUnits (𝓞 F) F := (det_K1 𝔫) ▸ ⟨u, hu, rfl⟩
  have hu_tf : toFractionalIdeal u.det = 1 :=
    MonoidHom.mem_ker.mp ((ker_toFractionalIdeal (R := 𝓞 F) (K := F)).symm ▸ hu_det)
  have hdet_diag (g : GL (Fin 2) F) : (diagEmb g).det = unitEmbedding (𝓞 F) F g.det := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    change algebraMap F _ _ * algebraMap F _ _ - algebraMap F _ _ * algebraMap F _ _ =
      algebraMap F _ (g.det : F)
    rw [← map_mul, ← map_mul, ← map_sub, ← Matrix.det_fin_two,
      ← Matrix.GeneralLinearGroup.val_det_apply]
  have hE12_det : (E12 (-t)).det = 1 := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, E12_coe]; simp
  have hcomp_det (Q : PolarizationData F) (cl : NarrowClassGroup F) :
      (componentRep Q cl).det = Q.ϖ cl := Units.ext <| by
    simp [componentRep, diagGL, TauCeti.det_diagGL]
  have hdet_eq : P'.ϖ 𝒜.cl = (unitEmbedding (𝓞 F) F γ_g.det)⁻¹ * P.ϖ 𝒜.cl * u.det := by
    have hd := congrArg Matrix.GeneralLinearGroup.det hmatch
    simp only [cuspRepToGL, map_mul, map_inv, hdet_diag, h𝒜_det, hE12_det, map_one, inv_one,
      one_mul, hcomp_det] at hd
    exact hd
  have hper_ratio : toPrincipalIdeal (𝓞 F) F γ_g.det =
      periodIdeal P 𝒜.cl * (periodIdeal P' 𝒜.cl)⁻¹ := by
    have htf := congrArg toFractionalIdeal hdet_eq
    rw [map_mul, map_mul, map_inv, P'.toFractionalIdeal_ϖ, P.toFractionalIdeal_ϖ,
      toFractionalIdeal_unitEmbedding, hu_tf, mul_one] at htf
    change toPrincipalIdeal (𝓞 F) F γ_g.det =
      polarizationCoordinateIdeal (P.t 𝒜.cl) * (polarizationCoordinateIdeal (P'.t 𝒜.cl))⁻¹
    rw [htf]; group
  have hdet_t : toPrincipalIdeal (𝓞 F) F γ_g.det = P'.t 𝒜.cl * (P.t 𝒜.cl)⁻¹ := by
    apply Units.ext
    rw [hper_ratio, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_inv_eq_inv_val,
      coe_periodIdeal_eq_inv_mul_dual P, coe_periodIdeal_eq_inv_mul_dual P', mul_inv, inv_inv]
    have hd0 : dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := dual_ne_zero ℤ ℚ one_ne_zero
    calc (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          ((P'.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
        = (P'.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
              (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hd0, mul_one]
  refine ⟨hdet_t, ?_⟩
  let γ_t := γ_g * E12 t
  have hE_inv : (E12 (-t))⁻¹ = E12 t := inv_eq_of_mul_eq_one_right <| Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have hrel : diagEmb 𝒜.mat * (diagEmb γ_t)⁻¹ * componentRep P 𝒜.cl =
      componentRep P' 𝒜.cl * u⁻¹ := by
    have h1 : (diagEmb 𝒜.mat)⁻¹ * componentRep P' 𝒜.cl =
        diagEmb γ_t⁻¹ * componentRep P 𝒜.cl * u := by
      rw [show γ_t⁻¹ = E12 (-t) * γ_g⁻¹ by simp [γ_t, mul_inv_rev, ← hE_inv],
        map_mul, ← map_inv]; simpa only [cuspRepToGL, mul_assoc] using hmatch
    calc diagEmb 𝒜.mat * (diagEmb γ_t)⁻¹ * componentRep P 𝒜.cl
        = diagEmb 𝒜.mat * (diagEmb γ_t⁻¹ * componentRep P 𝒜.cl * u) * u⁻¹ := by
          rw [map_inv]; group
      _ = diagEmb 𝒜.mat * ((diagEmb 𝒜.mat)⁻¹ * componentRep P' 𝒜.cl) * u⁻¹ := by rw [← h1]
      _ = componentRep P' 𝒜.cl * u⁻¹ := by group
  have hu'_int := gl2_integral_inv_entries hu_int hu_det
  have hu'_det : (u⁻¹).det ∈ integralUnits (𝓞 F) F := by rw [map_inv]; exact inv_mem hu_det
  have hw_iff (w : Fin 2 → F) :
      w ᵥ* ((𝒜.mat * γ_t⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈
          polarizationLattice (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) ↔
        w 0 ∈ ((periodIdeal P 𝒜.cl * (periodIdeal P' 𝒜.cl)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            FractionalIdeal (𝓞 F)⁰ F) ∧
        w 1 ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
    let wA : Fin 2 → 𝔸ᶠ[𝓞 F, F] := fun k ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (w k)
    let ϖi : 𝔸ᶠ[𝓞 F, F] := (((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])
    have hvm : (fun k ↦ algebraMap F 𝔸ᶠ[𝓞 F, F]
        ((w ᵥ* ((𝒜.mat * γ_t⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) k)) ᵥ*
          (componentRep P 𝒜.cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        (wA ᵥ* (componentRep P' 𝒜.cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ᵥ*
          ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      have hm : (fun k ↦ algebraMap F 𝔸ᶠ[𝓞 F, F]
          ((w ᵥ* ((𝒜.mat * γ_t⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) k)) =
          wA ᵥ* (diagEmb (𝒜.mat * γ_t⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
        funext k; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, wA]
        rw [map_add, map_mul, map_mul]; rfl
      rw [hm, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul, ← Units.val_mul,
        map_mul, map_inv, hrel]
    rw [mem_polLattice_iff_adelic, hvm]
    have hsm : (∀ i, ϖi * ((wA ᵥ* (componentRep P' 𝒜.cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ᵥ*
        ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i ∈
          integralAdeles (𝓞 F) F) ↔
        ∀ i, ϖi * (wA ᵥ* (componentRep P' 𝒜.cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i ∈
          integralAdeles (𝓞 F) F := by
      have := vecMul_mem_integral_iff hu'_int hu'_det
        (ϖi • (wA ᵥ* (componentRep P' 𝒜.cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])))
      simpa only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul] using this
    rw [hsm, Fin.forall_fin_two]
    have h0 : ϖi * (wA ᵥ* (componentRep P' 𝒜.cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 0 =
        (((P.ϖ 𝒜.cl * (P'.ϖ 𝒜.cl)⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] (w 0) := by
      simp [Matrix.vecMul, dotProduct, componentRep, diagGL, TauCeti.diagGL_apply, wA, ϖi, mul_inv_rev]; ring
    have h1 : ϖi * (wA ᵥ* (componentRep P' 𝒜.cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 =
        ϖi * algebraMap F 𝔸ᶠ[𝓞 F, F] (w 1) := by
      simp [Matrix.vecMul, dotProduct, componentRep, diagGL, TauCeti.diagGL_apply, wA]
    have htf0 : toFractionalIdeal (P.ϖ 𝒜.cl * (P'.ϖ 𝒜.cl)⁻¹) =
        periodIdeal P 𝒜.cl * (periodIdeal P' 𝒜.cl)⁻¹ := by
      rw [map_mul, map_inv, P.toFractionalIdeal_ϖ, P'.toFractionalIdeal_ϖ]; rfl
    have htf1 : toFractionalIdeal (P.ϖ 𝒜.cl) = periodIdeal P 𝒜.cl := P.toFractionalIdeal_ϖ 𝒜.cl
    rw [h0, h1, ← mem_finiteAdelicIdeal_iff _ htf0, algebraMap_mem_finiteAdelicIdeal_iff,
      ← mem_finiteAdelicIdeal_iff _ htf1, algebraMap_mem_finiteAdelicIdeal_iff]
  have hcol0 (v : Fin 2 → F) :
      (v ᵥ* (γ_t : Matrix (Fin 2) (Fin 2) F)) 0 = (v ᵥ* (γ_g : Matrix (Fin 2) (Fin 2) F)) 0 := by
    simp [γ_t, E12_coe, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
  apply Units.ext; rw [hper_ratio, Units.val_mul, ← cuspU1_eq_cuspB]
  let R := ((periodIdeal P 𝒜.cl * (periodIdeal P' 𝒜.cl)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    FractionalIdeal (𝓞 F)⁰ F)
  have hR_per : R * (periodIdeal P' 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) =
      (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [R]
    rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc,
      inv_mul_cancel₀ (periodIdeal P' 𝒜.cl).ne_zero, mul_one]
  let J₀ : FractionalIdeal (𝓞 F)⁰ F := R * spanSingleton (𝓞 F)⁰ ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 0)
  let J₁ : FractionalIdeal (𝓞 F)⁰ F :=
    (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * spanSingleton (𝓞 F)⁰ ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 0)
  have hRHS : R * (cuspU1 P' 𝒜.cl 𝒜.mat : FractionalIdeal (𝓞 F)⁰ F) = J₀ ⊔ J₁ := by
    change R * (spanSingleton (𝓞 F)⁰ _ + spanSingleton (𝓞 F)⁰ _ * _) = J₀ + J₁
    rw [mul_add]; congr 1; dsimp only [J₁]; rw [← hR_per]; ac_rfl
  rw [hRHS]; ext y; rw [mem_cuspU1_iff_exists_vecMul]
  constructor
  · rintro ⟨v, hv, rfl⟩
    let w := v ᵥ* ((γ_t * 𝒜.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
    have hwv : w ᵥ* ((𝒜.mat * γ_t⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = v := by
      simp [w, Matrix.vecMul_vecMul, mul_assoc]
    obtain ⟨hw0, hw1⟩ := (hw_iff w).mp (hwv.symm ▸ hv)
    have hvg : (v ᵥ* (γ_g : Matrix (Fin 2) (Fin 2) F)) 0 =
        (w ᵥ* (𝒜.mat : Matrix (Fin 2) (Fin 2) F)) 0 := by
      rw [← hcol0 v]; simp [w, Matrix.vecMul_vecMul, mul_assoc]
    rw [hvg]; show (w ᵥ* (𝒜.mat : Matrix (Fin 2) (Fin 2) F)) 0 ∈
      (J₀ : Submodule (𝓞 F) F) ⊔ (J₁ : Submodule (𝓞 F) F)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact Submodule.mem_sup.mpr
      ⟨w 0 * _, mul_mem_mul hw0 (mem_spanSingleton_self (𝓞 F)⁰ _),
       w 1 * _, mul_mem_mul hw1 (mem_spanSingleton_self (𝓞 F)⁰ _), rfl⟩
  · intro hy
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ (J₀ : Submodule (𝓞 F) F) ⊔ (J₁ : Submodule (𝓞 F) F) from hy)
    have hy₀' : y₀ ∈ spanSingleton (𝓞 F)⁰ ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 0) * R := by rwa [mul_comm]
    have hy₁' : y₁ ∈ spanSingleton (𝓞 F)⁰ ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 0) *
        (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by rwa [mul_comm]
    obtain ⟨w₀, hw₀, rfl⟩ := mem_singleton_mul.mp hy₀'
    obtain ⟨w₁, hw₁, rfl⟩ := mem_singleton_mul.mp hy₁'
    let w : Fin 2 → F := ![w₀, w₁]
    refine ⟨w ᵥ* ((𝒜.mat * γ_t⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F),
      (hw_iff w).mpr ⟨hw₀, hw₁⟩, ?_⟩
    rw [← hcol0, Matrix.vecMul_vecMul, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
    simp [w, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]


end CuspMatch

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
