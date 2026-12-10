module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabRingBridge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Borel Stabilizer Matrix Helpers

Matrix identities and `Gamma P 𝔫 c₀` diagonal-unit / unipotent-translation subgroups used by
`OrbitBorelStabWire.lean`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section Helpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

abbrev unitToF (u : (𝓞 F)ˣ) : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u

abbrev diagUnitGL (a d : (𝓞 F)ˣ) : GL (Fin 2) F := diagGLF (unitToF a) (unitToF d)

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma diagUnitGL_one : diagUnitGL (F := F) 1 1 = 1 := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [diagUnitGL, diagGLF]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma diagUnitGL_mul (a₁ d₁ a₂ d₂ : (𝓞 F)ˣ) :
    diagUnitGL (a₁ * a₂) (d₁ * d₂) = diagUnitGL a₁ d₁ * diagUnitGL a₂ d₂ := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnitGL, diagGLF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_mul]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma diagUnitGL_inv (a d : (𝓞 F)ˣ) :
    diagUnitGL a⁻¹ d⁻¹ = (diagUnitGL a d)⁻¹ :=
  eq_inv_of_mul_eq_one_right
    (by rw [← diagUnitGL_mul, mul_inv_cancel, mul_inv_cancel, diagUnitGL_one])

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma scalarUnitGL_mul_diagUnitGL (r a d : (𝓞 F)ˣ) :
    scalarUnitGL r * diagUnitGL a d = diagUnitGL (r * a) (r * d) := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarUnitGL, scalarGLF_coe, diagUnitGL, diagGLF, Units.val_mul, map_mul,
      Algebra.smul_def, Matrix.algebraMap_matrix_apply]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma diagUnitGL_conj_E12 (a d : (𝓞 F)ˣ) (t : F) :
    diagUnitGL a d * E12 t * (diagUnitGL a d)⁻¹ = E12 ((((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * t) := by
  rw [← diagUnitGL_inv]
  have ha : algebraMap (𝓞 F) F a ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr a.ne_zero
  have hd : algebraMap (𝓞 F) F d ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr d.ne_zero
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnitGL, diagGLF, E12, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul_diagonal, map_mul, mul_comm, mul_left_comm, mul_assoc, ha, hd]

lemma unit_ratio_mem_tp {a d : (𝓞 F)ˣ} (hpos : diagUnitGL a d ∈ GL2Plus F) :
    a * d⁻¹ ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
  rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]
  intro w hw
  have hdet_tp : NumberField.IsTotallyPositive ((diagUnitGL a d).det : F) :=
    mem_GL2Plus_iff.mp hpos
  have hdet_eq : ((diagUnitGL a d).det : F) = algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F d := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simp [diagUnitGL, diagGLF]
  have h1 : 0 < realEmb w (algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F d) :=
    hdet_eq ▸ NumberField.isTotallyPositive_iff.mp hdet_tp w hw
  have hdi_ne : algebraMap (𝓞 F) F (d⁻¹ : (𝓞 F)ˣ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (d⁻¹).ne_zero
  have hsq : 0 < (realEmb w (algebraMap (𝓞 F) F (d⁻¹ : (𝓞 F)ˣ))) ^ 2 :=
    sq_pos_of_ne_zero ((map_ne_zero_iff (realEmb w) (realEmb w).injective).mpr hdi_ne)
  have hrel : (((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) =
      (algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F d) * (algebraMap (𝓞 F) F (d⁻¹ : (𝓞 F)ˣ)) ^ 2 := by
    have hd : algebraMap (𝓞 F) F d * algebraMap (𝓞 F) F (d⁻¹ : (𝓞 F)ˣ) = 1 := by
      exact_mod_cast Units.mul_inv d
    change algebraMap (𝓞 F) F ((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = _
    rw [Units.val_mul, map_mul, sq]
    linear_combination -algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F (d⁻¹ : (𝓞 F)ˣ) * hd
  change 0 < realEmb w ((((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F))
  rw [hrel, map_mul, map_pow]
  exact mul_pos h1 hsq

def gammaDiagUnitGroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g_q : GL (Fin 2) F) : Subgroup (𝓞 F)ˣ where
  carrier := { u | ∃ a d : (𝓞 F)ˣ, u = a * d⁻¹ ∧ g_q * diagUnitGL a d * g_q⁻¹ ∈ Gamma P 𝔫 c₀ }
  one_mem' := ⟨1, 1, by simp, by simp [diagUnitGL_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, d₁, rfl, h₁⟩ ⟨a₂, d₂, rfl, h₂⟩
    refine ⟨a₁ * a₂, d₁ * d₂, by rw [mul_inv_rev]; ac_rfl, ?_⟩
    rw [show g_q * diagUnitGL (a₁ * a₂) (d₁ * d₂) * g_q⁻¹ =
      (g_q * diagUnitGL a₁ d₁ * g_q⁻¹) * (g_q * diagUnitGL a₂ d₂ * g_q⁻¹) by
        rw [diagUnitGL_mul]; group]
    exact mul_mem h₁ h₂
  inv_mem' := by
    rintro _ ⟨a, d, rfl, h⟩
    refine ⟨a⁻¹, d⁻¹, by rw [mul_inv_rev, inv_inv, mul_comm], ?_⟩
    rw [show g_q * diagUnitGL a⁻¹ d⁻¹ * g_q⁻¹ = (g_q * diagUnitGL a d * g_q⁻¹)⁻¹ by
      rw [diagUnitGL_inv]; group]
    exact (Gamma P 𝔫 c₀).inv_mem h

def gammaTransAddGroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g_q : GL (Fin 2) F) : AddSubgroup F where
  carrier := { t | g_q * E12 t * g_q⁻¹ ∈ Gamma P 𝔫 c₀ }
  zero_mem' := by
    have h0 : E12 (0 : F) = 1 := by
      apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [E12]
    change g_q * E12 0 * g_q⁻¹ ∈ Gamma P 𝔫 c₀; simp [h0]
  add_mem' {t₁ t₂} h₁ h₂ := by
    have ha : E12 (t₁ + t₂) = E12 t₁ * E12 t₂ := by
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [E12, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    change g_q * E12 (t₁ + t₂) * g_q⁻¹ ∈ Gamma P 𝔫 c₀
    rw [show g_q * E12 (t₁ + t₂) * g_q⁻¹ = (g_q * E12 t₁ * g_q⁻¹) * (g_q * E12 t₂ * g_q⁻¹) by
      rw [ha]; group]
    exact mul_mem h₁ h₂
  neg_mem' {t} ht := by
    have hn : E12 (-t) = (E12 t)⁻¹ := eq_inv_of_mul_eq_one_right <| by
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [E12, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    change g_q * E12 (-t) * g_q⁻¹ ∈ Gamma P 𝔫 c₀
    rw [show g_q * E12 (-t) * g_q⁻¹ = (g_q * E12 t * g_q⁻¹)⁻¹ by rw [hn]; group]
    exact (Gamma P 𝔫 c₀).inv_mem ht

lemma orbitG0Proj_mk_of_mem_Gamma {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g : GL (Fin 2) F} (hg : g ∈ Gamma P 𝔫 c₀) :
    orbitG0Proj M 𝔫 c₀ (QuotientGroup.mk ⟨g, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hg⟩) = 1 := by
  change diamondOrbitProj P 𝔫 c₀ ⟨g, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hg⟩ = 1
  exact (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ _).mpr ⟨1, one_mem _, g, hg, (one_mul g).symm⟩

lemma orbitActMatchesBorel_congr {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O']
    {Y : Scheme.{0}} {b : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' b) (B : CompletedStalkHFracBundle D)
    (φO : O' →+* ℂ) (hφ : Function.Injective φO)
    {a₁ a₂ : Y ⟶ Y} [IsIso a₁] [IsIso a₂] (ha : a₁ = a₂)
    {hfix₁ : D.section_ ≫ a₁ = D.section_} {hfix₂ : D.section_ ≫ a₂ = D.section_}
    {u : (𝓞 F)ˣ} {hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)} {t : F}
    (hm : orbitActMatchesBorel D B φO hφ a₂ hfix₂ u hu t) :
    orbitActMatchesBorel D B φO hφ a₁ hfix₁ u hu t := by
  cases ha; exact hm

end Helpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
