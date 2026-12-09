module

public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspOrbit
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Cusp Lattice Splitting and `OGlob` Root-of-Unity Helpers

1. `cuspU1`, `cuspU2`: column fractional ideals `a 𝓞_F + c 𝔟` and `b 𝓞_F + d 𝔟` for `γ : GL (Fin 2) F`.
2. Adelic splitting from `diagEmb γ = componentRep P c * M * diagGL x₁ x₂` (`M ∈ GL₂(Ô)`):
   `mem_cuspU1_iff_exists_vecMul`, `mem_cuspU2_iff_exists_vecMul`,
   `cuspU1_mul_cuspU2_of_evenCusp`, and `div_mem_period_of_evenCusp_c_zero`.
3. Compatibility with `cuspB`, `scalar`, `E12` (`isEvenCuspMat_E12_mul`), cross-orbit relations
   (`cuspU1_of_crossLat`), and `cuspMatch_det_and_cuspU1`.
4. `exists_oGlob_unit_of_pow_eq_one` and `exists_oGlob_unit_exp_pi_I_trace_of_odd` in `M.ιO(M.OGlobˣ)`.
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms
   Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section CuspIdeals

variable {F : Type} [Field F] [NumberField F]

/-- First-column cusp fractional ideal `a 𝓞_F + c · periodIdeal P cl`. -/
def cuspU1 (P : PolarizationData F) (cl : NarrowClassGroup F) (γ : GL (Fin 2) F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    (spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) ⊔
      spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) *
        (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F))
    fun h0 ↦ by
      have ha0 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := spanSingleton_eq_zero_iff.mp (le_antisymm (le_sup_left.trans h0.le) bot_le)
      have hc0 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
        spanSingleton_eq_zero_iff.mp <|
          (mul_eq_zero.mp (le_antisymm (le_sup_right.trans h0.le) bot_le)).resolve_right
            (Units.ne_zero _)
      exact γ.det.ne_zero <| by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, ha0, hc0]; ring

/-- Second-column cusp fractional ideal `b 𝓞_F + d · periodIdeal P cl`. -/
def cuspU2 (P : PolarizationData F) (cl : NarrowClassGroup F) (γ : GL (Fin 2) F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    (spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) ⊔
      spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) *
        (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F))
    fun h0 ↦ by
      have hb0 : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := spanSingleton_eq_zero_iff.mp (le_antisymm (le_sup_left.trans h0.le) bot_le)
      have hd0 : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 :=
        spanSingleton_eq_zero_iff.mp <|
          (mul_eq_zero.mp (le_antisymm (le_sup_right.trans h0.le) bot_le)).resolve_right
            (Units.ne_zero _)
      exact γ.det.ne_zero <| by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb0, hd0]; ring

lemma cuspU1_eq_cuspB (P : PolarizationData F) (𝒜 : CuspRep F) :
    cuspU1 P 𝒜.cl 𝒜.mat = cuspB P 𝒜 :=
  Units.ext rfl

lemma coe_periodIdeal_eq_inv_mul_dual (P : PolarizationData F) (cl : NarrowClassGroup F) :
    (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [periodIdeal, coe_polarizationCoordinateIdeal, dual_eq_mul_inv, inv_one, mul_one]

lemma mem_cuspU1_iff_exists_vecMul (P : PolarizationData F) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (y : F) :
    y ∈ (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∃ v ∈ polarizationLattice (P.t cl : FractionalIdeal (𝓞 F)⁰ F),
        (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) 0 = y := by
  constructor
  · intro hy
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ⊔
        ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) *
          (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) from hy)
    have hy₀' : y₀ ∈ spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) := hy₀
    rw [mem_spanSingleton] at hy₀'; obtain ⟨u₀, rfl⟩ := hy₀'
    obtain ⟨u₁, hu₁, rfl⟩ := mem_singleton_mul.mp (show y₁ ∈ spanSingleton (𝓞 F)⁰ _ * _ from hy₁)
    refine ⟨![algebraMap (𝓞 F) F u₀, u₁],
      mem_polarizationLattice.mpr ⟨(mem_one_iff (𝓞 F)⁰).mpr ⟨u₀, rfl⟩,
        by rwa [← coe_periodIdeal_eq_inv_mul_dual P cl]⟩, ?_⟩
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Algebra.smul_def, mul_comm]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv
    rw [← coe_periodIdeal_eq_inv_mul_dual P cl] at hv1
    obtain ⟨u₀, hu₀⟩ := (mem_one_iff (𝓞 F)⁰).mp hv0
    show (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) 0 ∈
      ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ⊔
        ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) *
          (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact Submodule.mem_sup.mpr
      ⟨v 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0,
        (show v 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ spanSingleton (𝓞 F)⁰ _ by
          rw [mem_spanSingleton]; exact ⟨u₀, by rw [Algebra.smul_def, hu₀]⟩),
        v 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0,
        mem_singleton_mul.mpr ⟨v 1, hv1, mul_comm _ _⟩, rfl⟩

lemma mem_cuspU2_iff_exists_vecMul (P : PolarizationData F) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (z : F) :
    z ∈ (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∃ v ∈ polarizationLattice (P.t cl : FractionalIdeal (𝓞 F)⁰ F),
        (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) 1 = z := by
  constructor
  · intro hz
    obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp
      (show z ∈ ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ⊔
        ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) *
          (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) from hz)
    have hz₀' : z₀ ∈ spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) := hz₀
    rw [mem_spanSingleton] at hz₀'; obtain ⟨u₀, rfl⟩ := hz₀'
    obtain ⟨u₁, hu₁, rfl⟩ := mem_singleton_mul.mp (show z₁ ∈ spanSingleton (𝓞 F)⁰ _ * _ from hz₁)
    refine ⟨![algebraMap (𝓞 F) F u₀, u₁],
      mem_polarizationLattice.mpr ⟨(mem_one_iff (𝓞 F)⁰).mpr ⟨u₀, rfl⟩,
        by rwa [← coe_periodIdeal_eq_inv_mul_dual P cl]⟩, ?_⟩
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Algebra.smul_def, mul_comm]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv
    rw [← coe_periodIdeal_eq_inv_mul_dual P cl] at hv1
    obtain ⟨u₀, hu₀⟩ := (mem_one_iff (𝓞 F)⁰).mp hv0
    show (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) 1 ∈
      ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ⊔
        ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) *
          (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact Submodule.mem_sup.mpr
      ⟨v 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1,
        (show v 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ spanSingleton (𝓞 F)⁰ _ by
          rw [mem_spanSingleton]; exact ⟨u₀, by rw [Algebra.smul_def, hu₀]⟩),
        v 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1,
        mem_singleton_mul.mpr ⟨v 1, hv1, mul_comm _ _⟩, rfl⟩

lemma gl2_integral_inv_entries {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hMint : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hMdet : M.det ∈ integralUnits (𝓞 F) F) :
    ∀ i j, ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
      integralAdeles (𝓞 F) F := by
  have hd_inv : ((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralUnits_iff_val_mem_and_inv_mem.mp hMdet).2
  let d_inv : 𝔸ᶠ[𝓞 F, F] := ((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])
  have hinv_mat : ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      d_inv •
        !![(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1,
           -(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1;
           -(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0,
           (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0] := by
    have hd : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 *
          (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 -
        (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 *
          (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = (M.det : 𝔸ᶠ[𝓞 F, F]) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    have hdi : d_inv * (M.det : 𝔸ᶠ[𝓞 F, F]) = 1 := Units.inv_mul M.det
    have hmul : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (d_inv •
          !![(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1,
             -(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1;
             -(M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0,
             (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0]) = 1 := by
      rw [Matrix.mul_smul]; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdi + d_inv * hd
      · ring
      · ring
      · linear_combination hdi + d_inv * hd
    have hL := congrArg (((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * ·) hmul
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul, Matrix.mul_one] at hL
    exact hL.symm
  intro i j; rw [hinv_mat]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  exacts [mul_mem hd_inv (hMint 1 1), mul_mem hd_inv (neg_mem (hMint 0 1)),
    mul_mem hd_inv (neg_mem (hMint 1 0)), mul_mem hd_inv (hMint 0 0)]

lemma vecMul_mem_integral_iff {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hMint : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hMdet : M.det ∈ integralUnits (𝓞 F) F) (w : Fin 2 → 𝔸ᶠ[𝓞 F, F]) :
    (∀ j, (w ᵥ* (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) j ∈ integralAdeles (𝓞 F) F) ↔
      (∀ i, w i ∈ integralAdeles (𝓞 F) F) := by
  have hfwd : ∀ {A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]},
      (∀ i j, A i j ∈ integralAdeles (𝓞 F) F) → ∀ u : Fin 2 → 𝔸ᶠ[𝓞 F, F],
      (∀ i, u i ∈ integralAdeles (𝓞 F) F) → ∀ j, (u ᵥ* A) j ∈ integralAdeles (𝓞 F) F := by
    intro A hA u hu j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu 0) (hA 0 j)) (mul_mem (hu 1) (hA 1 j))
  constructor
  · intro hw
    have h := hfwd (gl2_integral_inv_entries hMint hMdet) _ hw
    simpa only [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.vecMul_one] using h
  · exact hfwd hMint w

lemma mem_polLattice_iff_adelic (P : PolarizationData F) (cl : NarrowClassGroup F)
    (v : Fin 2 → F) :
    v ∈ polarizationLattice (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∀ i : Fin 2,
        (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          ((fun k ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (v k)) ᵥ*
            (componentRep P cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i ∈
          integralAdeles (𝓞 F) F := by
  have h0 : (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      ((fun k ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (v k)) ᵥ*
        (componentRep P cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 0 =
      algebraMap F 𝔸ᶠ[𝓞 F, F] (v 0) := by
    simp [Matrix.vecMul, dotProduct, componentRep, diagGL, TauCeti.diagGL_apply]
    rw [mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have h1 : (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      ((fun k ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (v k)) ᵥ*
        (componentRep P cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 =
      (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1) := by
    simp [Matrix.vecMul, dotProduct, componentRep, diagGL]
  rw [mem_polarizationLattice, ← coe_periodIdeal_eq_inv_mul_dual P cl, Fin.forall_fin_two, h0, h1]
  have hi0 : v 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔
      algebraMap F 𝔸ᶠ[𝓞 F, F] (v 0) ∈ integralAdeles (𝓞 F) F := by
    have := algebraMap_mem_finiteAdelicIdeal_iff (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (v 0)
    rw [mem_finiteAdelicIdeal_iff (1 : 𝔸ᶠ[𝓞 F, F]ˣ) (map_one _), inv_one, Units.val_one, one_mul] at this
    exact this.symm
  have hi1 : v 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ↔
      (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1) ∈
        integralAdeles (𝓞 F) F := by
    have := algebraMap_mem_finiteAdelicIdeal_iff (periodIdeal P cl) (v 1)
    rw [mem_finiteAdelicIdeal_iff (P.ϖ cl) (show toFractionalIdeal (P.ϖ cl) = periodIdeal P cl from P.toFractionalIdeal_ϖ cl)] at this
    exact this.symm
  exact and_congr hi0 hi1

/-- From an adelic factorization `diagEmb γ = componentRep P cl * M * diagGL x₁ x₂` with `M ∈ GL₂(Ô)`,
`v ↦ v ᵥ* γ` maps `polarizationLattice (P.t cl)` onto `(𝔟 · x₁) ⊕ (𝔟 · x₂)`. -/
theorem vecMul_mem_adelic_split_iff {P : PolarizationData F} {cl : NarrowClassGroup F}
    {γ : GL (Fin 2) F} {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {x₁ x₂ : 𝔸ᶠ[𝓞 F, F]ˣ}
    (hfac : diagEmb γ = componentRep P cl * M * diagGL x₁ x₂)
    (hMint : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hMdet : M.det ∈ integralUnits (𝓞 F) F) (v : Fin 2 → F) :
    v ∈ polarizationLattice (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ↔
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) 0 ∈
        ((periodIdeal P cl * toFractionalIdeal x₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) ∧
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) 1 ∈
        ((periodIdeal P cl * toFractionalIdeal x₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) := by
  let vA : Fin 2 → 𝔸ᶠ[𝓞 F, F] := fun k ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (v k)
  let ϖi : 𝔸ᶠ[𝓞 F, F] := (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])
  let w : Fin 2 → 𝔸ᶠ[𝓞 F, F] :=
    ϖi • (vA ᵥ* (componentRep P cl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))
  have hvm (j : Fin 2) :
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) j) =
        (vA ᵥ* (diagEmb γ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) j := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul, vA]; rfl
  have hfac_v :
      ϖi • (vA ᵥ* (diagEmb γ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) =
        (w ᵥ* (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ᵥ*
          (diagGL x₁ x₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    dsimp only [w]
    rw [Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      hfac, Units.val_mul, Units.val_mul, Matrix.mul_assoc]
  have h0_eq : (((P.ϖ cl * x₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) 0) =
      (w ᵥ* (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 0 := by
    rw [hvm 0, mul_inv_rev, Units.val_mul, mul_assoc]
    have hc := congrFun hfac_v 0
    simp only [Pi.smul_apply, smul_eq_mul, ϖi] at hc
    rw [hc]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, diagGL]
    rw [mul_left_comm, Units.inv_mul, mul_one]
  have h1_eq : (((P.ϖ cl * x₂)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) 1) =
      (w ᵥ* (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 := by
    rw [hvm 1, mul_inv_rev, Units.val_mul, mul_assoc]
    have hc := congrFun hfac_v 1
    simp only [Pi.smul_apply, smul_eq_mul, ϖi] at hc
    rw [hc]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, diagGL]
    rw [mul_left_comm, Units.inv_mul, mul_one]
  have hmem_k (x : 𝔸ᶠ[𝓞 F, F]ˣ) (j : Fin 2)
      (heq : (((P.ϖ cl * x)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) j) =
        (w ᵥ* (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) j) :
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) j ∈
        ((periodIdeal P cl * toFractionalIdeal x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ↔
      (w ᵥ* (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) j ∈ integralAdeles (𝓞 F) F := by
    have := algebraMap_mem_finiteAdelicIdeal_iff (periodIdeal P cl * toFractionalIdeal x)
      ((v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) j)
    rw [mem_finiteAdelicIdeal_iff (P.ϖ cl * x) (by rw [map_mul, P.toFractionalIdeal_ϖ]; rfl), heq] at this
    exact this.symm
  have hmem0 := hmem_k x₁ 0 h0_eq; have hmem1 := hmem_k x₂ 1 h1_eq
  exact (mem_polLattice_iff_adelic P cl v).trans
    ((vecMul_mem_integral_iff hMint hMdet w).symm.trans
      (Fin.forall_fin_two.trans (and_congr hmem0.symm hmem1.symm)))

theorem cuspU1_cuspU2_of_adelic_fac {P : PolarizationData F} {cl : NarrowClassGroup F}
    {γ : GL (Fin 2) F} {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {x₁ x₂ : 𝔸ᶠ[𝓞 F, F]ˣ}
    (hfac : diagEmb γ = componentRep P cl * M * diagGL x₁ x₂)
    (hMint : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hMdet : M.det ∈ integralUnits (𝓞 F) F) :
    cuspU1 P cl γ = periodIdeal P cl * toFractionalIdeal x₁ ∧
    cuspU2 P cl γ = periodIdeal P cl * toFractionalIdeal x₂ ∧
    cuspU1 P cl γ * cuspU2 P cl γ = toPrincipalIdeal (𝓞 F) F γ.det * periodIdeal P cl := by
  have hsplit := vecMul_mem_adelic_split_iff hfac hMint hMdet
  have hU1 : cuspU1 P cl γ = periodIdeal P cl * toFractionalIdeal x₁ := by
    apply Units.ext; ext y
    rw [mem_cuspU1_iff_exists_vecMul]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ((hsplit v).mp hv).1
    · intro hy
      let v : Fin 2 → F := ![y, 0] ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
      have hvγ : v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F) = ![y, 0] := by
        simp [v, Matrix.vecMul_vecMul]
      refine ⟨v, (hsplit v).mpr ?_, by rw [hvγ]; rfl⟩
      rw [hvγ]; exact ⟨hy, zero_mem _⟩
  have hU2 : cuspU2 P cl γ = periodIdeal P cl * toFractionalIdeal x₂ := by
    apply Units.ext; ext z
    rw [mem_cuspU2_iff_exists_vecMul]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ((hsplit v).mp hv).2
    · intro hz
      let v : Fin 2 → F := ![0, z] ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
      have hvγ : v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F) = ![0, z] := by
        simp [v, Matrix.vecMul_vecMul]
      refine ⟨v, (hsplit v).mpr ?_, by rw [hvγ]; rfl⟩
      rw [hvγ]; exact ⟨zero_mem _, hz⟩
  have hdet_u : unitEmbedding (𝓞 F) F γ.det = P.ϖ cl * M.det * (x₁ * x₂) := by
    apply Units.ext
    have hd := congrArg (fun g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (g.det : 𝔸ᶠ[𝓞 F, F])) hfac
    have hL : ((diagEmb γ).det : 𝔸ᶠ[𝓞 F, F]) = (unitEmbedding (𝓞 F) F γ.det : 𝔸ᶠ[𝓞 F, F]) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      change algebraMap F _ _ * algebraMap F _ _ - algebraMap F _ _ * algebraMap F _ _ =
        algebraMap F _ (γ.det : F)
      rw [← map_mul, ← map_mul, ← map_sub, ← Matrix.det_fin_two,
        ← Matrix.GeneralLinearGroup.val_det_apply]
    rw [← hL, hd, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul]
    simp [componentRep, diagGL, TauCeti.det_diagGL]
  have hM_tf : toFractionalIdeal M.det = 1 :=
    MonoidHom.mem_ker.mp ((ker_toFractionalIdeal (R := 𝓞 F) (K := F)).symm ▸ hMdet)
  have htf := congrArg toFractionalIdeal hdet_u
  rw [toFractionalIdeal_unitEmbedding, map_mul, map_mul, map_mul, P.toFractionalIdeal_ϖ,
    hM_tf, mul_one] at htf
  refine ⟨hU1, hU2, ?_⟩
  rw [hU1, hU2, htf]; ac_rfl

theorem cuspU1_mul_cuspU2_of_evenCusp {P : PolarizationData F} {cl : NarrowClassGroup F}
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) :
    cuspU1 P cl γ * cuspU2 P cl γ = toPrincipalIdeal (𝓞 F) F γ.det * periodIdeal P cl := by
  obtain ⟨-, M, x₁, x₂, hfac, hMint, hMdet, -⟩ := hγ
  exact (cuspU1_cuspU2_of_adelic_fac hfac hMint hMdet).2.2

theorem div_mem_period_of_evenCusp_c_zero {P : PolarizationData F} {cl : NarrowClassGroup F}
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈
      (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet : a * d = (γ.det : F) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hc, mul_zero, sub_zero]
  have ha0 : a ≠ 0 := fun h ↦ γ.det.ne_zero (by rw [← hdet, h, zero_mul])
  have hd0 : d ≠ 0 := fun h ↦ γ.det.ne_zero (by rw [← hdet, h, mul_zero])
  have hU1 : (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) = spanSingleton (𝓞 F)⁰ a := by
    change spanSingleton (𝓞 F)⁰ a ⊔ spanSingleton (𝓞 F)⁰ _ * _ = spanSingleton (𝓞 F)⁰ a
    rw [hc, map_zero, zero_mul, sup_eq_left.mpr (FractionalIdeal.zero_le _)]
  have hmul : (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) * (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ (a * d) * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := congrArg Units.val (cuspU1_mul_cuspU2_of_evenCusp hγ)
    simpa [Units.val_mul, coe_toPrincipalIdeal, hdet] using h
  have hU2 : (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ d * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hU1, map_mul, mul_assoc] at hmul
    exact mul_left_cancel₀ (spanSingleton_ne_zero_iff.mpr ha0) hmul
  have hb_mem : b ∈ (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F) :=
    (le_sup_left : spanSingleton (𝓞 F)⁰ b ≤ (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F))
      (mem_spanSingleton_self (𝓞 F)⁰ b)
  rw [hU2] at hb_mem
  obtain ⟨q, hq, hbq⟩ := mem_singleton_mul.mp hb_mem
  change b / d ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)
  rw [hbq, mul_div_cancel_left₀ _ hd0]; exact hq


end CuspIdeals

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
