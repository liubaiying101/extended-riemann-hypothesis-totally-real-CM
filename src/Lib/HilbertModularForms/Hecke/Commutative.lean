module

public import Lib.HilbertModularForms.Analytic.HeckeQExp
public import Lib.HilbertModularForms.Hecke.CosetDecomp
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.TypeStar

/-!
# Commutativity of Hecke operators, diamond operators, and level raising

Proves commutativity of:
* analytic diamond operators `diamond_comm`,
* analytic Hecke and diamond operators `heckeT_comm_diamond`,
* analytic Hecke operators `heckeT` / `heckeU` at all prime ideals on `invariantSubmodule (K1 𝔫)`
  (hence on `ModularForms` and `ModularFormsChar`), via the disjoint-place local coset
  representatives from `CosetDecomp`,
* formal `q`-expansion Hecke operators `heckeQ_comm_end` and their interaction with `levelRaiseQ`
  (`levelRaiseQ_comp`, `levelRaiseQ_comm`, `heckeQ_levelRaiseQ_self`,
  `heckeQ_levelRaiseQ_comm_of_ne`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-! ### Analytic commutativity -/

theorem diamond_comm (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫)) (f : AdelicFn F) :
    diamond 𝔫 𝔞 (diamond 𝔫 𝔟 f) = diamond 𝔫 𝔟 (diamond 𝔫 𝔞 f) := by
  ext z x
  simp only [diamond, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, ← map_mul,
    mul_comm (primeToIdele 𝔫 𝔞)]

theorem heckeT_comm_diamond (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (f : AdelicFn F) :
    heckeT k 𝔫 𝔮 (diamond 𝔫 𝔞 f) = diamond 𝔫 𝔞 (heckeT k 𝔫 𝔮 f) := by
  have := finite_decompQuotient_K1 𝔫 (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)
  have hcent : scalarGL (primeToIdele 𝔫 𝔞) ∈ Subgroup.center (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    rw [Subgroup.mem_center_iff]
    intro x
    ext i j
    simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  rw [heckeT, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, diamond,
    heckeOperator_comm_rightTranslate_central hcent (K1 𝔫) f]

private theorem rightTranslate_comm_of_mul_comm {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (h : g₁ * g₂ = g₂ * g₁) (f : AdelicFn F) :
    rightTranslate g₁ (rightTranslate g₂ f) = rightTranslate g₂ (rightTranslate g₁ f) := by
  ext z x
  simp [rightTranslate, mul_assoc, h]

private theorem heckeT_mem_invariantSubmodule (k : ℤ) {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    heckeT k 𝔫 𝔮 f ∈ invariantSubmodule (K1 𝔫) := by
  have hfin := finite_decompQuotient_K1 𝔫 (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)
  let : Fintype (DoubleCoset.DecompQuotient (K1 𝔫) (K1 𝔫)
      (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)) := Fintype.ofFinite _
  let g := diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1
  refine Submodule.smul_mem _ _ ((Submodule.mem_iInf _).2 fun u ↦ (Submodule.mem_iInf _).2 fun hu ↦ ?_)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  ext z x
  change heckeOperator g (K1 𝔫) f z (x * u) = heckeOperator g (K1 𝔫) f z x
  rw [heckeOperator_apply, heckeOperator_apply]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : K1 𝔫)) _ _ fun v ↦ ?_
  let S := (ConjAct.toConjAct g • K1 𝔫).subgroupOf (K1 𝔫)
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul S (⟨u, hu⟩ * v.out)
  have hmk : (QuotientGroup.mk (s := S) (⟨u, hu⟩ * v.out) :
      DoubleCoset.DecompQuotient (K1 𝔫) (K1 𝔫) g) = (⟨u, hu⟩ : K1 𝔫) • v := by
    change (⟨u, hu⟩ : K1 𝔫) • (QuotientGroup.mk (s := S) v.out :
      DoubleCoset.DecompQuotient (K1 𝔫) (K1 𝔫) g) = _
    rw [QuotientGroup.out_eq']
  rw [hmk] at hn
  have hout : (((⟨u, hu⟩ : K1 𝔫) • v).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      u * (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * n := by
    simpa [Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hn
  have hmul : x * (((((⟨u, hu⟩ : K1 𝔫) • v).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)) =
      (x * u * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)) *
        (g⁻¹ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g) := by
    rw [hout]; group
  have hinv := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hf _)
    (DoubleCoset.conj_mem_of_stabilizer g n)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hinv
  rw [MulAction.toPerm_apply, hmul]
  exact (congrFun (congrFun hinv z) _).symm

/-- Analytic Hecke operators at prime ideals commute on `invariantSubmodule (K1 𝔫)`. -/
theorem heckeT_comm_on_invariant (k : ℤ) {𝔫 𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰}
    (h₁ : 𝔮₁.1.IsPrime) (h₂ : 𝔮₂.1.IsPrime) {f : AdelicFn F}
    (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    heckeT k 𝔫 𝔮₁ (heckeT k 𝔫 𝔮₂ f) = heckeT k 𝔫 𝔮₂ (heckeT k 𝔫 𝔮₁ f) := by
  by_cases h12 : 𝔮₁ = 𝔮₂
  · subst h12; rfl
  have : Finite (𝓞 F ⧸ 𝔮₁.1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔮₁.1
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮₁.2)
  have : Finite (𝓞 F ⧸ 𝔮₂.1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔮₂.1
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮₂.2)
  let : Fintype (𝓞 F ⧸ 𝔮₁.1) := Fintype.ofFinite _
  let : Fintype (𝓞 F ⧸ 𝔮₂.1) := Fintype.ofFinite _
  have hf1 : heckeT k 𝔫 𝔮₁ f ∈ invariantSubmodule (K1 𝔫) := heckeT_mem_invariantSubmodule k hf
  have hf2 : heckeT k 𝔫 𝔮₂ f ∈ invariantSubmodule (K1 𝔫) := heckeT_mem_invariantSubmodule k hf
  have hcc (r₁ : 𝓞 F ⧸ 𝔮₁.1) (r₂ : 𝓞 F ⧸ 𝔮₂.1) :
      rightTranslate (heckeCosetRep 𝔮₁ h₁ r₁) (rightTranslate (heckeCosetRep 𝔮₂ h₂ r₂) f) =
        rightTranslate (heckeCosetRep 𝔮₂ h₂ r₂) (rightTranslate (heckeCosetRep 𝔮₁ h₁ r₁) f) :=
    rightTranslate_comm_of_mul_comm (heckeCosetRep_comm_of_ne h₁ h₂ h12 r₁ r₂) f
  have hci (r₁ : 𝓞 F ⧸ 𝔮₁.1) :
      rightTranslate (heckeCosetRep 𝔮₁ h₁ r₁) (rightTranslate (heckeInfRep 𝔮₂ h₂) f) =
        rightTranslate (heckeInfRep 𝔮₂ h₂) (rightTranslate (heckeCosetRep 𝔮₁ h₁ r₁) f) :=
    rightTranslate_comm_of_mul_comm (heckeCosetRep_comm_heckeInfRep_of_ne h₁ h₂ h12 r₁) f
  have hic (r₂ : 𝓞 F ⧸ 𝔮₂.1) :
      rightTranslate (heckeInfRep 𝔮₁ h₁) (rightTranslate (heckeCosetRep 𝔮₂ h₂ r₂) f) =
        rightTranslate (heckeCosetRep 𝔮₂ h₂ r₂) (rightTranslate (heckeInfRep 𝔮₁ h₁) f) :=
    rightTranslate_comm_of_mul_comm (heckeCosetRep_comm_heckeInfRep_of_ne h₂ h₁ (Ne.symm h12) r₂).symm f
  have hii :
      rightTranslate (heckeInfRep 𝔮₁ h₁) (rightTranslate (heckeInfRep 𝔮₂ h₂) f) =
        rightTranslate (heckeInfRep 𝔮₂ h₂) (rightTranslate (heckeInfRep 𝔮₁ h₁) f) :=
    rightTranslate_comm_of_mul_comm (heckeInfRep_comm_of_ne h₁ h₂ h12) f
  by_cases hd₁ : 𝔮₁.1 ∣ 𝔫.1 <;> by_cases hd₂ : 𝔮₂.1 ∣ 𝔫.1
  · rw [heckeT_eq_sum_of_dvd k h₁ hd₁ hf2, heckeT_eq_sum_of_dvd k h₂ hd₂ hf,
      heckeT_eq_sum_of_dvd k h₂ hd₂ hf1, heckeT_eq_sum_of_dvd k h₁ hd₁ hf]
    simp only [map_smul, map_sum, ← Finset.smul_sum, smul_comm (heckeNormFactor k 𝔮₁)]
    congr 2; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r₂ _ ↦
      Finset.sum_congr rfl fun r₁ _ ↦ hcc r₁ r₂
  · rw [heckeT_eq_sum_of_dvd k h₁ hd₁ hf2, heckeT_eq_sum_of_not_dvd k h₂ hd₂ hf,
      heckeT_eq_sum_of_not_dvd k h₂ hd₂ hf1, heckeT_eq_sum_of_dvd k h₁ hd₁ hf]
    simp only [map_smul, map_add, map_sum, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← smul_add, smul_comm (heckeNormFactor k 𝔮₁)]
    congr 2; congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r₂ _ ↦
        Finset.sum_congr rfl fun r₁ _ ↦ hcc r₁ r₂
    · exact Finset.sum_congr rfl fun r₁ _ ↦ hci r₁
  · rw [heckeT_eq_sum_of_not_dvd k h₁ hd₁ hf2, heckeT_eq_sum_of_dvd k h₂ hd₂ hf,
      heckeT_eq_sum_of_dvd k h₂ hd₂ hf1, heckeT_eq_sum_of_not_dvd k h₁ hd₁ hf]
    simp only [map_smul, map_add, map_sum, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← smul_add, smul_comm (heckeNormFactor k 𝔮₁)]
    congr 2; congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r₂ _ ↦
        Finset.sum_congr rfl fun r₁ _ ↦ hcc r₁ r₂
    · exact Finset.sum_congr rfl fun r₂ _ ↦ hic r₂
  · rw [heckeT_eq_sum_of_not_dvd k h₁ hd₁ hf2, heckeT_eq_sum_of_not_dvd k h₂ hd₂ hf,
      heckeT_eq_sum_of_not_dvd k h₂ hd₂ hf1, heckeT_eq_sum_of_not_dvd k h₁ hd₁ hf]
    simp only [map_smul, map_add, map_sum, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← smul_add, smul_comm (heckeNormFactor k 𝔮₁)]
    congr 2
    rw [show (∑ r₁, ∑ r₂, rightTranslate (heckeCosetRep 𝔮₁ h₁ r₁) (rightTranslate (heckeCosetRep 𝔮₂ h₂ r₂) f)) =
        ∑ r₂, ∑ r₁, rightTranslate (heckeCosetRep 𝔮₂ h₂ r₂) (rightTranslate (heckeCosetRep 𝔮₁ h₁ r₁) f) from by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ hcc r₁ r₂,
      show (∑ r₁, rightTranslate (heckeCosetRep 𝔮₁ h₁ r₁) (rightTranslate (heckeInfRep 𝔮₂ h₂) f)) =
        ∑ r₁, rightTranslate (heckeInfRep 𝔮₂ h₂) (rightTranslate (heckeCosetRep 𝔮₁ h₁ r₁) f) from
        Finset.sum_congr rfl fun r₁ _ ↦ hci r₁,
      show (∑ r₂, rightTranslate (heckeInfRep 𝔮₁ h₁) (rightTranslate (heckeCosetRep 𝔮₂ h₂ r₂) f)) =
        ∑ r₂, rightTranslate (heckeCosetRep 𝔮₂ h₂ r₂) (rightTranslate (heckeInfRep 𝔮₁ h₁) f) from
        Finset.sum_congr rfl fun r₂ _ ↦ hic r₂, hii]
    abel

theorem heckeT_comm_on_ModularForms [NumberField.IsTotallyReal F] {k : ℤ}
    {𝔫 𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰} (h₁ : 𝔮₁.1.IsPrime) (h₂ : 𝔮₂.1.IsPrime)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    heckeT k 𝔫 𝔮₁ (heckeT k 𝔫 𝔮₂ f) = heckeT k 𝔫 𝔮₂ (heckeT k 𝔫 𝔮₁ f) :=
  heckeT_comm_on_invariant k h₁ h₂ hf.1.1.2

theorem heckeT_comm_on_ModularFormsChar [NumberField.IsTotallyReal F] {k : ℤ}
    {𝔫 𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰} (h₁ : 𝔮₁.1.IsPrime) (h₂ : 𝔮₂.1.IsPrime)
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 χ) :
    heckeT k 𝔫 𝔮₁ (heckeT k 𝔫 𝔮₂ f) = heckeT k 𝔫 𝔮₂ (heckeT k 𝔫 𝔮₁ f) :=
  heckeT_comm_on_ModularForms h₁ h₂ hf.1

/-! ### Formal `q`-expansion commutativity (`heckeQ` and `levelRaiseQ`) -/

theorem heckeQ_comm_end {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰}
    (h₁ : 𝔮₁.1.IsPrime) (h₂ : 𝔮₂.1.IsPrime) :
    Commute (heckeQ k 𝔫 ψ 𝔮₁) (heckeQ k 𝔫 ψ 𝔮₂) :=
  LinearMap.ext fun c ↦ heckeQ_comm k 𝔫 ψ h₁ h₂ c

private theorem idealDiv_mul_cancel {𝔮 𝔪 : (Ideal (𝓞 F))⁰} :
    idealDiv (𝔪 * 𝔮) 𝔮 = 𝔪 := by
  have h : 𝔮 * idealDiv (𝔪 * 𝔮) 𝔮 = 𝔮 * 𝔪 :=
    (idealDiv_spec (dvd_mul_left 𝔮.1 𝔪.1)).symm.trans (mul_comm 𝔪 𝔮)
  exact Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔮.2) (congrArg Subtype.val h))

theorem levelRaiseQ_comp {A : Type*} [CommRing A] (𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰)
    (c : QExpansion F A) :
    levelRaiseQ 𝔮₁ (levelRaiseQ 𝔮₂ c) = levelRaiseQ (𝔮₁ * 𝔮₂) c := by
  classical
  ext 𝔞
  · simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]
    by_cases h1 : 𝔮₁.1 ∣ 𝔞.1
    · have hmul : (𝔮₁ * 𝔮₂).1 ∣ 𝔞.1 ↔ 𝔮₂.1 ∣ (idealDiv 𝔞 𝔮₁).1 := by
        conv_lhs => rw [idealDiv_spec h1]
        exact mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero 𝔮₁.2)
      simp only [h1, ↓reduceIte, hmul]
      by_cases h2 : 𝔮₂.1 ∣ (idealDiv 𝔞 𝔮₁).1
      · simp only [h2, ↓reduceIte]
        have heq : (𝔮₁ * 𝔮₂) * idealDiv (idealDiv 𝔞 𝔮₁) 𝔮₂ = (𝔮₁ * 𝔮₂) * idealDiv 𝔞 (𝔮₁ * 𝔮₂) := by
          rw [mul_assoc, ← idealDiv_spec h2, ← idealDiv_spec h1, ← idealDiv_spec (hmul.mpr h2)]
        exact congrArg c.1 (Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero (𝔮₁ * 𝔮₂).2)
          (congrArg Subtype.val heq)))
      · simp [h2]
    · have h12 : ¬ 𝔮₁.1 * 𝔮₂.1 ∣ 𝔞.1 := fun h ↦ h1 (dvd_trans (dvd_mul_right _ _) h)
      simp [h1, h12]
  · simp [levelRaiseQ, QExpansion.const, mul_assoc]

theorem levelRaiseQ_comm {A : Type*} [CommRing A] (𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰) :
    Commute (levelRaiseQ (F := F) (A := A) 𝔮₁) (levelRaiseQ 𝔮₂) :=
  LinearMap.ext fun c ↦ by
    change levelRaiseQ 𝔮₁ (levelRaiseQ 𝔮₂ c) = levelRaiseQ 𝔮₂ (levelRaiseQ 𝔮₁ c)
    rw [levelRaiseQ_comp, levelRaiseQ_comp, mul_comm]

/-- `U_𝔭 (c | 𝔭) = c` whenever `𝔭 ∣ 𝔫`. -/
theorem heckeQ_levelRaiseQ_self {A : Type*} [CommRing A] (k : ℤ) {𝔫 𝔭 : (Ideal (𝓞 F))⁰}
    (h𝔭 : 𝔭.1.IsPrime) (hdvd : 𝔭.1 ∣ 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (c : QExpansion F A) :
    heckeQ k 𝔫 ψ 𝔭 (levelRaiseQ 𝔭 c) = c := by
  classical
  have hnotcop : 𝔭.1 ∉ integralIdealsPrimeTo (narrowRayModulus 𝔫) := fun hmem ↦ by
    have hsup : 𝔭.1 ⊔ 𝔫.1 = ⊤ :=
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hmem)).2
    exact h𝔭.ne_top (by rw [← hsup, sup_eq_left.mpr (Ideal.le_of_dvd hdvd)])
  have hchar : charOnIdeal ψ 𝔭.1 = 0 := charOnIdeal_eq_zero_of_not_coprime ψ hnotcop
  ext 𝔪
  · simp [heckeQ, levelRaiseQ, QExpansion.coeff, hchar, dvd_mul_left, idealDiv_mul_cancel]
  · simp [heckeQ, levelRaiseQ, QExpansion.const, hchar, mul_assoc]

/-- For distinct primes `𝔮 ≠ 𝔭`, `heckeQ` at `𝔮` commutes with `levelRaiseQ 𝔭`. -/
theorem heckeQ_levelRaiseQ_comm_of_ne {A : Type*} [CommRing A] (k : ℤ)
    {𝔫 𝔭 𝔮 : (Ideal (𝓞 F))⁰} (h𝔭 : 𝔭.1.IsPrime) (h𝔮 : 𝔮.1.IsPrime) (hne : 𝔮 ≠ 𝔭)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (c : QExpansion F A) :
    heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔮 (levelRaiseQ 𝔭 c) =
      levelRaiseQ 𝔭 (heckeQ k 𝔫 ψ 𝔮 c) := by
  classical
  have hchar : charOnIdeal (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔮.1 =
      charOnIdeal ψ 𝔮.1 := by
    have hndvd_qp : ¬ 𝔮.1 ∣ 𝔭.1 := fun hd ↦ hne.symm (Subtype.ext ((h𝔭.isMaximal (by
      simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔭.2)).eq_of_le
        h𝔮.ne_top (Ideal.le_of_dvd hd)))
    have hcop_p : IsCoprime 𝔮.1 𝔭.1 := by
      have hmax : 𝔮.1.IsMaximal := h𝔮.isMaximal (by
        simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra htop
      exact hndvd_qp (Ideal.dvd_iff_le.mpr (le_sup_right.trans (hmax.eq_of_le htop le_sup_left).ge))
    have hiff : 𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus (𝔫 * 𝔭)) ↔
        𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
      simp only [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top,
        narrowRayModulus_finitePart, Submonoid.coe_mul, ← Ideal.isCoprime_iff_sup_eq]
      exact ⟨fun h ↦ ⟨h.1, h.2.of_mul_right_left⟩, fun h ↦ ⟨h.1, h.2.mul_right hcop_p⟩⟩
    by_cases hmem : 𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)
    · have hmem' : 𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus (𝔫 * 𝔭)) := hiff.mpr hmem
      simp only [charOnIdeal, hmem, hmem', ↓reduceDIte, MonoidHom.comp_apply]
      congr 2
      rw [classMap_idealClass (narrowRayModulus_dvd_mul 𝔫 𝔭) ⟨𝔮.1, hmem'⟩]
      exact congrArg (idealClass (narrowRayModulus 𝔫))
        (Subtype.ext (coe_integralIdealsPrimeToInclusion _ _))
    · have hmem' : 𝔮.1 ∉ integralIdealsPrimeTo (narrowRayModulus (𝔫 * 𝔭)) := mt hiff.mp hmem
      simp [charOnIdeal, hmem, hmem']
  have hndvd_pq : ¬ 𝔭.1 ∣ 𝔮.1 := fun hd ↦ hne (Subtype.ext ((h𝔮.isMaximal (by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)).eq_of_le
      h𝔭.ne_top (Ideal.le_of_dvd hd)))
  have hndvd_qp : ¬ 𝔮.1 ∣ 𝔭.1 := fun hd ↦ hne.symm (Subtype.ext ((h𝔭.isMaximal (by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔭.2)).eq_of_le
      h𝔮.ne_top (Ideal.le_of_dvd hd)))
  have pd : ∀ {𝔯 : Ideal (𝓞 F)}, 𝔯.IsPrime → ∀ {a b : Ideal (𝓞 F)}, 𝔯 ∣ a * b ↔ 𝔯 ∣ a ∨ 𝔯 ∣ b :=
    fun h𝔯 ↦ by simp only [Ideal.dvd_iff_le]; exact h𝔯.mul_le
  have mc : ∀ {𝔯 a b : (Ideal (𝓞 F))⁰}, 𝔯 * a = 𝔯 * b → a = b := fun {𝔯 _ _} h ↦
    Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔯.2) (congrArg Subtype.val h))
  ext 𝔪
  · have hmp : 𝔭.1 ∣ (𝔪 * 𝔮).1 ↔ 𝔭.1 ∣ 𝔪.1 := by simpa [hndvd_pq] using pd h𝔭 (a := 𝔪.1) (b := 𝔮.1)
    have hqp (hp : 𝔭.1 ∣ 𝔪.1) : 𝔮.1 ∣ (idealDiv 𝔪 𝔭).1 ↔ 𝔮.1 ∣ 𝔪.1 := by
      rw [congrArg Subtype.val (idealDiv_spec hp), Submonoid.coe_mul, pd h𝔮]; simp [hndvd_qp]
    have hpq (hq : 𝔮.1 ∣ 𝔪.1) : 𝔭.1 ∣ (idealDiv 𝔪 𝔮).1 ↔ 𝔭.1 ∣ 𝔪.1 := by
      rw [congrArg Subtype.val (idealDiv_spec hq), Submonoid.coe_mul, pd h𝔭]; simp [hndvd_pq]
    simp only [heckeQ, levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, hchar, hmp]
    by_cases hp : 𝔭.1 ∣ 𝔪.1 <;> by_cases hq : 𝔮.1 ∣ 𝔪.1
    · have ha : idealDiv (𝔪 * 𝔮) 𝔭 = idealDiv 𝔪 𝔭 * 𝔮 :=
        mc (by rw [← idealDiv_spec (hmp.mpr hp), ← mul_assoc, ← idealDiv_spec hp])
      have hb : idealDiv (idealDiv 𝔪 𝔮) 𝔭 = idealDiv (idealDiv 𝔪 𝔭) 𝔮 :=
        mc (𝔯 := 𝔮 * 𝔭) <| by
          rw [mul_assoc, ← idealDiv_spec ((hpq hq).mpr hp), ← idealDiv_spec hq,
            mul_comm 𝔮 𝔭, mul_assoc, ← idealDiv_spec ((hqp hp).mpr hq), ← idealDiv_spec hp]
      simp [hp, hq, (hpq hq).mpr hp, (hqp hp).mpr hq, ha, hb]
    · have ha : idealDiv (𝔪 * 𝔮) 𝔭 = idealDiv 𝔪 𝔭 * 𝔮 :=
        mc (by rw [← idealDiv_spec (hmp.mpr hp), ← mul_assoc, ← idealDiv_spec hp])
      simp [hp, hq, (hqp hp).not.mpr hq, ha]
    · simp [hp, hq, (hpq hq).not.mpr hp]
    · simp [hp, hq]
  · simp [heckeQ, levelRaiseQ, QExpansion.const, hchar, mul_right_comm _ (NarrowClassGroup.mk0 𝔭)]

end Lib.HilbertModularForms
