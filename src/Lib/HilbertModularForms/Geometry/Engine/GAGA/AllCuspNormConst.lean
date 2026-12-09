module

public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# All-Cusps `normConstTerm` Normalization Hub (`AllCuspNormConstPkg`)

Proves `AllCuspNormConstPkg` unconditionally for all cusps `𝒜 : CuspRep F`, relating
`ModularForms k (K1 𝔫)` and `ModularFormsChar k 𝔫 ψ` to `normConstTerm P k 𝔫 f 𝒜`,
`constTermMap P p k 𝔫 f`, `C_pkSpace p k 𝔫 ℂ`, `C_pkChar p k 𝔫 ℂ ψ`, `diamond 𝔫 𝔞`, `qExp P k`,
and `CuspForms k (K1 𝔫)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

section AllCuspNormConst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `constTermMap` maps `ModularFormsChar k 𝔫 ψ` into the `ψ`-isotypic cusp space `C_pkChar`. -/
theorem constTermMap_mem_C_pkChar (P : PolarizationData F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 ψ) :
    constTermMap P p k 𝔫 f ∈ C_pkChar p k 𝔫 ℂ ψ := by
  have hf_mod : f ∈ ModularForms k (K1 𝔫) := (Submodule.mem_inf.mp hf).1
  refine Submodule.mem_inf.mpr ⟨constTermMap_mem_C_pkSpace P p hf_mod, ?_⟩
  rw [Submodule.mem_iInf]
  intro 𝔞
  have hdia := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hf).2 𝔞
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hdia ⊢
  rw [← constTermMap_diamond P p 𝔞 hf_mod, hdia]
  ext g
  classical
  simp only [constTermMap, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P (ModularForms k (K1 𝔫) |>.smul_mem _ hf_mod),
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf_mod]
    unfold adelicNormConstTerm
    have hraw : rawConstTerm 𝔫 ((ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • f) g =
        (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * rawConstTerm 𝔫 f g :=
      rawConstTerm_eq_of_tendsto ((ModularForms k (K1 𝔫)).smul_mem _ hf_mod)
        ((tendsto_rawConstTerm hf_mod g).const_mul _)
    rw [hraw]; ring
  · simp

/-- Exact characterization of `CuspForms k (K1 𝔫)` by vanishing of `normConstTerm` at ALL cusps
`𝒜 : CuspRep F` (not just standard `∞`-cusps). -/
theorem mem_cuspForms_iff_forall_normConstTerm (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    f ∈ CuspForms k (K1 𝔫) ↔ ∀ 𝒜 : CuspRep F, normConstTerm P k 𝔫 f 𝒜 = 0 := by
  rw [mem_CuspForms_iff_rawConstTerm_eq_zero hf]
  refine ⟨fun h 𝒜 ↦ (normConstTerm_eq_zero_iff_rawConstTerm P 𝒜).mpr (h (cuspRepToGL P 𝒜)),
    fun h g ↦ rawConstTerm_eq_zero_of_normConstTerm P hf (S := Set.univ) (fun 𝒜 _ ↦ h 𝒜) trivial⟩

/-- **Unconditional Pillar 4 (`S10`) instance:** complete all-cusps `normConstTerm` normalization
and compatibility hub for `ModularForms k (K1 𝔫)` and `ModularFormsChar k 𝔫 ψ`. -/
theorem allCuspNormConstPkg (P : PolarizationData F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    AllCuspNormConstPkg P p k 𝔫 where
  normConstTerm_eq 𝒜 := normConstTerm_eq_diffNorm_mul_adelicNormConstTerm P 𝒜
  constTermMap_mem_C_pkSpace hf := constTermMap_mem_C_pkSpace P p hf
  constTermMap_mem_C_pkChar hf := constTermMap_mem_C_pkChar P p hf
  constTermMap_diamond := fun 𝔞 {_} hf ↦ constTermMap_diamond P p 𝔞 hf
  constTermMap_infty hf cl := constTermMap_componentRep P p hf cl
  constTermMap_eq_zero_iff hf := constTermMap_eq_zero_iff_forall_normConstTerm P p hf
  mem_cuspForms_iff_forall_normConstTerm hf := mem_cuspForms_iff_forall_normConstTerm P hf

end AllCuspNormConst

end Lib.HilbertModularForms.Geometry.Engine.GAGA
