module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalCover
import Mathlib.Tactic.TypeStar

/-!
# Classical Principal-Level Forms `M_k^{hol}(Γ_𝒫(𝔪), ℂ)` and Adelic Embedding

Defines `GammaPrincipal P 𝔪 c` and `ClassicalPrincipalForms P k 𝔪 c`, constructs the injective
`ℂ`-linear embedding into `ModularForms k (KPrincipal 𝔪)`, and deduces finite-dimensionality of
both spaces from `SturmPrincipalCover.exists_vanishing_trace_bound_principal`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type*} [Field F] [NumberField F]

/-- Principal congruence subgroup `Γ_𝒫(𝔪) = GL₂⁺(F) ∩ g_c K(𝔪) g_c⁻¹` on the component `c`. -/
def GammaPrincipal (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Subgroup (GL (Fin 2) F) :=
  GL2Plus F ⊓ ((KPrincipal 𝔪).map (MulAut.conj (componentRep P c)).toMonoidHom).comap diagEmb

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Classical holomorphic Hilbert modular forms `M_k^{hol}(Γ_𝒫(𝔪), ℂ)` on a single connected
component `c` (corresponding to polarization `𝒫 = P.t c`). -/
def ClassicalPrincipalForms (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Submodule ℂ (HilbertHalfSpace F → ℂ) :=
  (⨅ γ ∈ GammaPrincipal P 𝔪 c, LinearMap.ker (slashLinear k γ - LinearMap.id)) ⊓
    { carrier := {φ | IsHolomorphic φ}
      zero_mem' := isHolomorphic_zero
      add_mem' := fun h₁ h₂ ↦ h₁.add h₂
      smul_mem' := fun a _ h ↦ h.smul a } ⊓
    { carrier := {φ | ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ)}
      zero_mem' := fun γ _ ↦ by
        have h0 : slash k γ (0 : HilbertHalfSpace F → ℂ) = 0 := by ext z; simp [slash]
        rw [h0]; exact isBigO_zero _ _
      add_mem' := fun {φ₁ φ₂} h₁ h₂ γ hγ ↦ by
        have hadd : slash k γ (φ₁ + φ₂) = slash k γ φ₁ + slash k γ φ₂ := (slashLinear k γ).map_add φ₁ φ₂
        rw [hadd]; exact (h₁ γ hγ).add (h₂ γ hγ)
      smul_mem' := fun a {φ} h γ hγ ↦ by
        have hsm : slash k γ (a • φ) = a • slash k γ φ := (slashLinear k γ).map_smul a φ
        rw [hsm]; exact (h γ hγ).const_smul_left a }

/-! ### Main theorems -/

private def principalCosetPred (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (t : GL (Fin 2) F × GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Prop :=
  t.1 ∈ GL2Plus F ∧ t.2 ∈ KPrincipal 𝔪 ∧ g = diagEmb t.1 * componentRep P c * t.2

private def extendPrincipalForm (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (φ : HilbertHalfSpace F → ℂ) : AdelicFn F :=
  fun z g ↦
    open Classical in
    if h : ∃ t, principalCosetPred P 𝔪 c g t then
      slash k (Classical.choose h).1⁻¹ φ z
    else 0

private theorem classicalPrincipalForm_slash_eq {P : PolarizationData F} {k : ℤ}
    {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F} (φ : ClassicalPrincipalForms P k 𝔪 c)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GammaPrincipal P 𝔪 c) :
    slash k γ φ.1 = φ.1 := by
  have h : φ.1 ∈ ⨅ γ ∈ GammaPrincipal P 𝔪 c, LinearMap.ker (slashLinear k γ - LinearMap.id) :=
    φ.2.1.1
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    slashLinear_apply, sub_eq_zero] at h
  exact h γ hγ

private theorem extendPrincipalForm_eq_zero {P : PolarizationData F} {k : ℤ}
    {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F} (φ : HilbertHalfSpace F → ℂ)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : ¬ ∃ t, principalCosetPred P 𝔪 c g t)
    (z : HilbertHalfSpace F) :
    extendPrincipalForm P k 𝔪 c φ z g = 0 := by
  dsimp only [extendPrincipalForm]
  split_ifs
  rfl

private theorem extendPrincipalForm_eq_slash {P : PolarizationData F} {k : ℤ}
    {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F} (φ : HilbertHalfSpace F → ℂ)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : ∃ t, principalCosetPred P 𝔪 c g t) :
    (fun z ↦ extendPrincipalForm P k 𝔪 c φ z g) = slash k (Classical.choose hg).1⁻¹ φ := by
  ext z
  dsimp only [extendPrincipalForm]
  split_ifs
  rfl

private theorem extendPrincipalForm_eq_of_eq_mul (P : PolarizationData F) {k : ℤ}
    {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F} {φ : HilbertHalfSpace F → ℂ}
    (hinv : ∀ γ ∈ GammaPrincipal P 𝔪 c, slash k γ φ = φ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ KPrincipal 𝔪)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : g = diagEmb γ * componentRep P c * u)
    (z : HilbertHalfSpace F) :
    extendPrincipalForm P k 𝔪 c φ z g = slash k γ⁻¹ φ z := by
  classical
  have hex : ∃ t, principalCosetPred P 𝔪 c g t := ⟨(γ, u), hγ, hu, hg⟩
  rw [congr_fun (extendPrincipalForm_eq_slash φ hex) z]
  obtain ⟨ht1, ht2, htg⟩ := Classical.choose_spec hex
  set γ' := (Classical.choose hex).1
  set u' := (Classical.choose hex).2
  have hδ : γ⁻¹ * γ' ∈ GammaPrincipal P 𝔪 c := by
    refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hγ) ht1,
      u * u'⁻¹, Subgroup.mul_mem _ hu (Subgroup.inv_mem _ ht2), ?_⟩
    have h1 : diagEmb γ' * componentRep P c * u' = diagEmb γ * componentRep P c * u :=
      htg.symm.trans hg
    have h2 := congrArg (fun x ↦
      (diagEmb γ)⁻¹ * x * u'⁻¹ * (componentRep P c)⁻¹) h1
    simpa [map_mul, map_inv, mul_assoc, MulAut.conj_apply] using h2.symm
  have hδ1 : (γ⁻¹ * γ')⁻¹ ∈ GL2Plus F := (inv_mem hδ).1
  have hγ'_inv : γ'⁻¹ = (γ⁻¹ * γ')⁻¹ * γ⁻¹ := by group
  rw [hγ'_inv, slash_mul k hδ1 (inv_mem hγ), hinv _ (inv_mem hδ)]

private theorem extendPrincipalForm_mem_ModularForms (P : PolarizationData F) {k : ℤ}
    {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (φ : ClassicalPrincipalForms P k 𝔪 c) :
    extendPrincipalForm P k 𝔪 c φ.1 ∈ ModularForms (F := F) k (KPrincipal 𝔪) := by
  classical
  have hinv : ∀ γ ∈ GammaPrincipal P 𝔪 c, slash k γ φ.1 = φ.1 :=
    fun _ hγ ↦ classicalPrincipalForm_slash_eq φ hγ
  have hhol : IsHolomorphic φ.1 := φ.2.1.2
  have hbdd : ∀ γ ∈ GL2Plus F, slash k γ φ.1 =O[atImInfty] fun _ ↦ (1 : ℂ) := φ.2.2
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.2 fun γ₀ hγ₀ g ↦ ?_,
      mem_invariantSubmodule_iff.2 fun u₀ hu₀ z g ↦ ?_⟩, fun g ↦ ?_⟩, fun g ↦ ?_⟩
  · by_cases hg : ∃ t, principalCosetPred P 𝔪 c g t
    · obtain ⟨⟨γ, u⟩, hγ, hu, rfl⟩ := hg
      have heq₁ : (fun w ↦ extendPrincipalForm P k 𝔪 c φ.1 w
            (diagEmb γ₀ * (diagEmb γ * componentRep P c * u))) =
          slash k (γ₀ * γ)⁻¹ φ.1 := by
        ext w
        refine extendPrincipalForm_eq_of_eq_mul P hinv (mul_mem hγ₀ hγ) hu ?_ w
        rw [map_mul]; simp only [mul_assoc]
      have heq₂ : (fun w ↦ extendPrincipalForm P k 𝔪 c φ.1 w
            (diagEmb γ * componentRep P c * u)) =
          slash k γ⁻¹ φ.1 :=
        funext fun w ↦ extendPrincipalForm_eq_of_eq_mul P hinv hγ hu rfl w
      rw [heq₁, heq₂, mul_inv_rev, slash_mul k (inv_mem hγ) (inv_mem hγ₀),
        ← slash_mul k (inv_mem hγ₀) hγ₀, inv_mul_cancel, slash_one]
    · have hg' : ¬ ∃ t, principalCosetPred P 𝔪 c (diagEmb γ₀ * g) t := by
        rintro ⟨⟨γ, u⟩, hγ, hu, hmul⟩
        refine hg ⟨(γ₀⁻¹ * γ, u), mul_mem (inv_mem hγ₀) hγ, hu, ?_⟩
        have h1 := congrArg (fun x ↦ (diagEmb γ₀)⁻¹ * x) hmul
        simpa [map_mul, map_inv, mul_assoc] using h1
      have h1 : (fun w ↦ extendPrincipalForm P k 𝔪 c φ.1 w (diagEmb γ₀ * g)) = 0 :=
        funext fun w ↦ extendPrincipalForm_eq_zero φ.1 hg' w
      have h2 : (fun w ↦ extendPrincipalForm P k 𝔪 c φ.1 w g) = 0 :=
        funext fun w ↦ extendPrincipalForm_eq_zero φ.1 hg w
      rw [h1, h2]
      ext w; simp [slash]
  · by_cases hg : ∃ t, principalCosetPred P 𝔪 c g t
    · obtain ⟨⟨γ, u⟩, hγ, hu, rfl⟩ := hg
      rw [extendPrincipalForm_eq_of_eq_mul P hinv hγ (mul_mem hu hu₀) (by simp [mul_assoc]) z,
        extendPrincipalForm_eq_of_eq_mul P hinv hγ hu rfl z]
    · have hg' : ¬ ∃ t, principalCosetPred P 𝔪 c (g * u₀) t := by
        rintro ⟨⟨γ, u⟩, hγ, hu, hmul⟩
        refine hg ⟨(γ, u * u₀⁻¹), hγ, mul_mem hu (inv_mem hu₀), ?_⟩
        have h1 := congrArg (fun x ↦ x * u₀⁻¹) hmul
        simpa [mul_assoc] using h1
      rw [extendPrincipalForm_eq_zero φ.1 hg' z, extendPrincipalForm_eq_zero φ.1 hg z]
  · by_cases hg : ∃ t, principalCosetPred P 𝔪 c g t
    · rw [extendPrincipalForm_eq_slash φ.1 hg]
      exact hhol.slash k (inv_mem (Classical.choose_spec hg).1)
    · rw [show (fun z ↦ extendPrincipalForm P k 𝔪 c φ.1 z g) = 0 from
        funext fun z ↦ extendPrincipalForm_eq_zero φ.1 hg z]
      exact isHolomorphic_zero
  · by_cases hg : ∃ t, principalCosetPred P 𝔪 c g t
    · rw [extendPrincipalForm_eq_slash φ.1 hg]
      exact hbdd _ (inv_mem (Classical.choose_spec hg).1)
    · rw [show (fun z ↦ extendPrincipalForm P k 𝔪 c φ.1 z g) = 0 from
        funext fun z ↦ extendPrincipalForm_eq_zero φ.1 hg z]
      exact isBigO_zero _ _

/-- Classical forms on component `c` embed injectively into adelic forms `ModularForms k (K(𝔪))`
by extension on the single double coset `GL₂⁺(F) · g_c · K(𝔪)`. -/
theorem exists_injective_classicalPrincipalForms_to_modularForms (P : PolarizationData F)
    (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    ∃ T : ClassicalPrincipalForms P k 𝔪 c →ₗ[ℂ] ModularForms (F := F) k (KPrincipal 𝔪),
      Function.Injective T := by
  classical
  let T : ClassicalPrincipalForms P k 𝔪 c →ₗ[ℂ] ModularForms (F := F) k (KPrincipal 𝔪) :=
    { toFun := fun φ ↦ ⟨extendPrincipalForm P k 𝔪 c φ.1, extendPrincipalForm_mem_ModularForms P φ⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext <| funext fun z ↦ funext fun g ↦ by
        simp only [extendPrincipalForm, Submodule.coe_add, Pi.add_apply]
        split_ifs with hg
        · exact congr_fun ((slashLinear k (Classical.choose hg).1⁻¹).map_add φ₁.1 φ₂.1) z
        · simp
      map_smul' := fun a φ ↦ Subtype.ext <| funext fun z ↦ funext fun g ↦ by
        simp only [extendPrincipalForm, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with hg
        · exact congr_fun ((slashLinear k (Classical.choose hg).1⁻¹).map_smul a φ.1) z
        · simp }
  refine ⟨T, fun φ₁ φ₂ hT ↦ ?_⟩
  apply Subtype.ext
  ext z
  have heval (φ : ClassicalPrincipalForms P k 𝔪 c) :
      (T φ).1 z (componentRep P c) = φ.1 z := by
    have h1 := extendPrincipalForm_eq_of_eq_mul P
      (fun _ hγ ↦ classicalPrincipalForm_slash_eq φ hγ)
      (one_mem (GL2Plus F)) (one_mem (KPrincipal 𝔪))
      (by simp : componentRep P c = diagEmb 1 * componentRep P c * 1) z
    simpa [T, inv_one, slash_one] using h1
  rw [← heval φ₁, ← heval φ₂, hT]

/-- `M_k(K(𝔪))` is finite-dimensional over `ℂ` for every weight `k : ℤ`. -/
theorem finiteDimensional_modularForms_principal (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (ModularForms (F := F) k (KPrincipal 𝔪)) := by
  classical
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  obtain ⟨H, B, -, hvan⟩ := exists_vanishing_trace_bound_principal P k 𝔪
  let S : H → Type _ := fun h ↦
    {b : F // b ∈ FractionalIdeal.dual ℤ ℚ
        (cuspPeriodIdealPrincipal 𝔪 h.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (b = 0 ∨ NumberField.IsTotallyPositive b) ∧
      ∑ w : InfinitePlace F, realEmb w b ≤ B}
  have : ∀ h : H, Finite (S h) := fun h ↦
    (finite_dual_pos_trace_le (cuspPeriodIdealPrincipal 𝔪 h.1) B).to_subtype
  have : Finite (Σ h : H, S h) := inferInstance
  let ev : ModularForms (F := F) k (KPrincipal 𝔪) →ₗ[ℂ] ((Σ h : H, S h) → ℂ) :=
    { toFun := fun f idx ↦
        fourierCoeff (cuspPeriodIdealPrincipal 𝔪 idx.1.1) (fun z ↦ f.1 z idx.1.1) idx.2.1
      map_add' := fun f g ↦ funext fun idx ↦
        fourierCoeff_add (cuspPeriodIdealPrincipal 𝔪 idx.1.1)
          (f.2.1.2 idx.1.1) (g.2.1.2 idx.1.1) idx.2.1
      map_smul' := fun c f ↦ funext fun idx ↦
        fourierCoeff_smul (cuspPeriodIdealPrincipal 𝔪 idx.1.1) c
          (fun z ↦ f.1 z idx.1.1) idx.2.1 }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    refine hvan f.1 f.2 fun h hh b hb hpos htr ↦ ?_
    exact congr_fun hf ⟨⟨h, hh⟩, ⟨b, hb, hpos, htr⟩⟩
  exact FiniteDimensional.of_injective ev hev

/-- `M_k^{hol}(Γ_𝒫(𝔪), ℂ)` is finite-dimensional over `ℂ` for every weight `k : ℤ`. -/
theorem finiteDimensional_classicalPrincipalForms (P : PolarizationData F) (k : ℤ)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    FiniteDimensional ℂ (ClassicalPrincipalForms P k 𝔪 c) := by
  have := finiteDimensional_modularForms_principal (F := F) k 𝔪
  obtain ⟨T, hT⟩ := exists_injective_classicalPrincipalForms_to_modularForms P k 𝔪 c
  exact FiniteDimensional.of_injective T hT

end TotallyReal

end Lib.HilbertModularForms.Geometry.Compactification
