module

public import Lib.HilbertModularForms.Analytic.PolarizationData
import Mathlib.Tactic.TypeStar

/-!
# Spaces of adelic Hilbert modular forms and cusp forms

Following design decisions H1, H2, and H4:
* The core spaces `ModularForms k K` and `CuspForms k K` are submodules of
  `AdelicFn F := HilbertHalfSpace F → GL₂(𝔸ᶠ) → ℂ`, built structurally via `⨅`, `⊓`, and `ker`
  (zero hand-made closure proofs with `sorry`).
* Boundedness and cuspidality are imposed as `atImInfty` filter conditions for all `g ∈ GL₂(𝔸ᶠ)`,
  covering all cusps of all components without defining non-∞ cusp constant terms.
* Classical components `component P c f := f · (componentRep P c)` and diamond operators
  `diamond 𝔫 𝔞 := rightTranslate (scalarGL (primeToIdele 𝔫 𝔞))` are derived linear maps.

## Main definitions

* `Lib.HilbertModularForms.AdelicFn`: `HilbertHalfSpace F → GL₂(𝔸ᶠ) → ℂ`.
* `Lib.HilbertModularForms.rightTranslate`, `Lib.HilbertModularForms.automorphyDefect`.
* `Lib.HilbertModularForms.ModularForms`, `Lib.HilbertModularForms.CuspForms`.
* `Lib.HilbertModularForms.diamond`.
* `Lib.HilbertModularForms.ModularFormsChar`, `Lib.HilbertModularForms.CuspFormsChar`.
* `Lib.HilbertModularForms.component`, `Lib.HilbertModularForms.mulFn`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Functions `ℍ^F × GL₂(𝔸ᶠ) → ℂ`, the ambient vector space of adelic Hilbert modular forms. -/
abbrev AdelicFn (F : Type*) [Field F] [NumberField F] : Type _ :=
  HilbertHalfSpace F → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ

/-- Right translation `(rightTranslate h f)(z, g) = f(z, g * h)` as a `ℂ`-linear map. -/
def rightTranslate (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : AdelicFn F →ₗ[ℂ] AdelicFn F where
  toFun f z g := f z (g * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The subspace of `K`-right-invariant adelic functions. -/
def invariantSubmodule (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : Submodule ℂ (AdelicFn F) :=
  ⨅ u ∈ K, LinearMap.ker (rightTranslate u - LinearMap.id)

/-- The subspace of adelic functions that are holomorphic on `ℍ^F` for every `g ∈ GL₂(𝔸ᶠ)`. -/
def holomorphicSubmodule : Submodule ℂ (AdelicFn F) where
  carrier := {f | ∀ g, IsHolomorphic (fun z ↦ f z g)}
  zero_mem' _ := isHolomorphic_zero
  add_mem' hf hg g := (hf g).add (hg g)
  smul_mem' c _ hf g := (hf g).smul c

/-- The subspace of adelic functions bounded as `Im z_w → ∞` at all infinite places, for every
`g ∈ GL₂(𝔸ᶠ)`. -/
def boundedAtCuspsSubmodule : Submodule ℂ (AdelicFn F) where
  carrier := {f | ∀ g, (fun z ↦ f z g) =O[atImInfty] (fun _ ↦ (1 : ℂ))}
  zero_mem' _ := isBigO_zero _ _
  add_mem' hf hg g := (hf g).add (hg g)
  smul_mem' c _ hf g := (hf g).const_smul_left c

/-- The subspace of adelic functions tending to `0` along `atImInfty` for every `g ∈ GL₂(𝔸ᶠ)`. -/
def zeroAtCuspsSubmodule : Submodule ℂ (AdelicFn F) where
  carrier := {f | ∀ g, Tendsto (fun z ↦ f z g) atImInfty (𝓝 0)}
  zero_mem' _ := tendsto_const_nhds
  add_mem' hf hg g := by simpa using (hf g).add (hg g)
  smul_mem' c _ hf g := by simpa using (hf g).const_smul c

/-- Diamond operator `S(𝔞)` as central right translation by `scalarGL (primeToIdele 𝔫 𝔞)`
(DK §7.2.2, §7.2.6). -/
def diamond (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  rightTranslate (scalarGL (primeToIdele 𝔫 𝔞))

/-- Restriction of an adelic function to the `c`-component `z ↦ f(z, g_c)`. -/
def component (P : PolarizationData F) (c : NarrowClassGroup F) :
    AdelicFn F →ₗ[ℂ] (HilbertHalfSpace F → ℂ) where
  toFun f z := f z (componentRep P c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise multiplication of adelic functions (weights add). -/
def mulFn (f g : AdelicFn F) : AdelicFn F :=
  fun z h ↦ f z h * g z h

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- The automorphy defect `f ↦ ((z, g) ↦ (f(·, γ g) ∣_k γ)(z) - f(z, g))`. -/
def automorphyDefect (k : ℤ) (γ : GL (Fin 2) F) : AdelicFn F →ₗ[ℂ] AdelicFn F where
  toFun f z g := slash k γ (fun w ↦ f w (diagEmb γ * g)) z - f z g
  map_add' f₁ f₂ := funext fun z ↦ funext fun g ↦ by
    simp only [Pi.add_apply, slash, mul_add]
    ring
  map_smul' c f := funext fun z ↦ funext fun g ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, slash, RingHom.id_apply]
    ring

/-- The subspace of weight-`k` `GL₂⁺(F)`-automorphic adelic functions. -/
def automorphicSubmodule (k : ℤ) : Submodule ℂ (AdelicFn F) :=
  ⨅ γ ∈ GL2Plus F, LinearMap.ker (automorphyDefect k γ)

/-- Space `M_k(K)` of adelic Hilbert modular forms of parallel weight `k` and level `K`
(DK `M_k(𝔫)` for `K = K1 𝔫`, §7.2.1). -/
def ModularForms (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : Submodule ℂ (AdelicFn F) :=
  automorphicSubmodule k ⊓ invariantSubmodule K ⊓ holomorphicSubmodule ⊓ boundedAtCuspsSubmodule

/-- Space `S_k(K)` of adelic Hilbert cusp forms of parallel weight `k` and level `K`. -/
def CuspForms (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : Submodule ℂ (AdelicFn F) :=
  ModularForms k K ⊓ zeroAtCuspsSubmodule

/-- Space `M_k(𝔫, χ)` of Hilbert modular forms of level `𝔫` and nebentypus `χ : G_𝔫^+ →* ℂˣ`
(DK §7.2.6). -/
def ModularFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) : Submodule ℂ (AdelicFn F) :=
  ModularForms k (K1 𝔫) ⊓
    ⨅ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
      LinearMap.ker (diamond 𝔫 𝔞 - (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • LinearMap.id)

/-- Space `S_k(𝔫, χ)` of Hilbert cusp forms of level `𝔫` and nebentypus `χ` (DK §7.2.6). -/
def CuspFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) : Submodule ℂ (AdelicFn F) :=
  ModularFormsChar k 𝔫 χ ⊓ zeroAtCuspsSubmodule

/-! ### Structural inclusions and basic theorems -/

theorem ModularForms_le_holomorphic (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    ModularForms k K ≤ holomorphicSubmodule :=
  inf_le_left.trans inf_le_right

theorem CuspForms_le_ModularForms (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    CuspForms k K ≤ ModularForms k K :=
  inf_le_left

theorem ModularFormsChar_le (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    ModularFormsChar k 𝔫 χ ≤ ModularForms k (K1 𝔫) :=
  inf_le_left

theorem CuspFormsChar_le_ModularFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    CuspFormsChar k 𝔫 χ ≤ ModularFormsChar k 𝔫 χ :=
  inf_le_left

theorem CuspFormsChar_le_CuspForms (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    CuspFormsChar k 𝔫 χ ≤ CuspForms k (K1 𝔫) :=
  inf_le_inf_right _ (ModularFormsChar_le k 𝔫 χ)

theorem mem_automorphicSubmodule_iff {k : ℤ} {f : AdelicFn F} :
    f ∈ automorphicSubmodule k ↔
      ∀ γ ∈ GL2Plus F, ∀ g, slash k γ (fun z ↦ f z (diagEmb γ * g)) = fun z ↦ f z g := by
  simp only [automorphicSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, automorphyDefect,
    LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply, sub_eq_zero]
  exact ⟨fun h γ hγ g z ↦ h γ hγ z g, fun h γ hγ z g ↦ h γ hγ g z⟩

theorem mem_invariantSubmodule_iff {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} {f : AdelicFn F} :
    f ∈ invariantSubmodule K ↔ ∀ u ∈ K, ∀ z g, f z (g * u) = f z g := by
  let _ := ‹NumberField.IsTotallyReal F›
  simp only [invariantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, funext_iff, sub_eq_zero, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk]

theorem ModularForms_antitone (k : ℤ) {K₁ K₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (h : K₁ ≤ K₂) :
    ModularForms k K₂ ≤ ModularForms k K₁ := by
  intro f hf
  refine ⟨⟨⟨hf.1.1.1, mem_invariantSubmodule_iff.mpr fun u hu ↦
    mem_invariantSubmodule_iff.mp hf.1.1.2 u (h hu)⟩, hf.1.2⟩, hf.2⟩

theorem component_slash_eq (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c) :
    slash k γ (component P c f) = component P c f := by
  rcases hγ with ⟨hγ_pos, u, hu, hconj⟩
  have haut := mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ_pos (componentRep P c)
  have hinv := mem_invariantSubmodule_iff.mp hf.1.1.2 u hu
  have heq : (fun z ↦ f z (diagEmb γ * componentRep P c)) = component P c f := by
    funext z
    have hmul : diagEmb γ * componentRep P c = componentRep P c * u := by
      have hconj' : componentRep P c * u * (componentRep P c)⁻¹ = diagEmb γ := hconj
      rw [← hconj', mul_assoc, inv_mul_cancel, mul_one]
    rw [hmul, hinv]
    rfl
  rwa [heq] at haut

theorem component_isHolomorphic (P : PolarizationData F) {k : ℤ}
    {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (c : NarrowClassGroup F)
    {f : AdelicFn F} (hf : f ∈ ModularForms k K) :
    IsHolomorphic (component P c f) :=
  ModularForms_le_holomorphic k K hf (componentRep P c)

theorem component_isBigO (P : PolarizationData F) {k : ℤ}
    {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (c : NarrowClassGroup F)
    {f : AdelicFn F} (hf : f ∈ ModularForms k K) :
    component P c f =O[atImInfty] (fun _ ↦ (1 : ℂ)) :=
  hf.2 (componentRep P c)

theorem component_tendsto_zero (P : PolarizationData F) {k : ℤ}
    {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (c : NarrowClassGroup F)
    {f : AdelicFn F} (hf : f ∈ CuspForms k K) :
    Tendsto (component P c f) atImInfty (𝓝 0) :=
  hf.2 (componentRep P c)

theorem apply_eq_slash_inv_component (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) {c : NarrowClassGroup F}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : g = diagEmb γ * componentRep P c * u)
    (z : HilbertHalfSpace F) :
    f z g = slash k γ⁻¹ (component P c f) z := by
  rw [hg, mem_invariantSubmodule_iff.mp hf.1.1.2 u hu]
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ⁻¹ (inv_mem hγ)
    (diagEmb γ * componentRep P c)) z
  have heq : (fun w ↦ f w (diagEmb γ⁻¹ * (diagEmb γ * componentRep P c))) = component P c f := by
    funext w
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rfl
  rw [heq] at haut
  exact haut.symm

theorem mulFn_mem_ModularForms {k₁ k₂ : ℤ} {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {f g : AdelicFn F} (hf : f ∈ ModularForms k₁ K) (hg : g ∈ ModularForms k₂ K) :
    mulFn f g ∈ ModularForms (k₁ + k₂) K := by
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ h ↦ ?_,
    mem_invariantSubmodule_iff.mpr fun u hu z h ↦ ?_⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · have h1 := mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ h
    have h2 := mem_automorphicSubmodule_iff.mp hg.1.1.1 γ hγ h
    ext z
    change slash (k₁ + k₂) γ (fun w ↦ f w (diagEmb γ * h) * g w (diagEmb γ * h)) z =
      f z h * g z h
    rw [slash_add_weight]
    dsimp only
    rw [congr_fun h1 z, congr_fun h2 z]
  · simp only [mulFn, mem_invariantSubmodule_iff.mp hf.1.1.2 u hu,
      mem_invariantSubmodule_iff.mp hg.1.1.2 u hu]
  · exact (hf.1.2 h).mul (hg.1.2 h)
  · simpa [mulFn] using (hf.2 h).mul (hg.2 h)

theorem mulFn_mem_CuspForms_left {k₁ k₂ : ℤ} {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {f g : AdelicFn F} (hf : f ∈ CuspForms k₁ K) (hg : g ∈ ModularForms k₂ K) :
    mulFn f g ∈ CuspForms (k₁ + k₂) K := by
  refine ⟨mulFn_mem_ModularForms hf.1 hg, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := (hg.2 h).bound
  have hbound : ∀ᶠ z in atImInfty, ‖mulFn f g z h‖ ≤ ‖f z h‖ * (C * ‖(1 : ℂ)‖) := by
    filter_upwards [hC] with z hz
    calc ‖mulFn f g z h‖ = ‖f z h‖ * ‖g z h‖ := norm_mul _ _
      _ ≤ ‖f z h‖ * (C * ‖(1 : ℂ)‖) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa using (hf.2 h).norm.mul_const (C * ‖(1 : ℂ)‖)))

theorem mulFn_mem_ModularFormsChar {k₁ k₂ : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {χ₁ χ₂ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f g : AdelicFn F}
    (hf : f ∈ ModularFormsChar k₁ 𝔫 χ₁) (hg : g ∈ ModularFormsChar k₂ 𝔫 χ₂) :
    mulFn f g ∈ ModularFormsChar (k₁ + k₂) 𝔫 (χ₁ * χ₂) := by
  refine ⟨mulFn_mem_ModularForms hf.1 hg.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  have h1 := (Submodule.mem_iInf _).1 hf.2 𝔞
  have h2 := (Submodule.mem_iInf _).1 hg.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h1 h2 ⊢
  ext z h
  have h1' := congr_fun (congr_fun h1 z) h
  have h2' := congr_fun (congr_fun h2 z) h
  change mulFn f g z (h * scalarGL (primeToIdele 𝔫 𝔞)) =
    ((χ₁ * χ₂) (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * mulFn f g z h
  change f z (h * scalarGL (primeToIdele 𝔫 𝔞)) =
    (χ₁ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * f z h at h1'
  change g z (h * scalarGL (primeToIdele 𝔫 𝔞)) =
    (χ₂ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * g z h at h2'
  simp only [mulFn, MonoidHom.mul_apply, Units.val_mul]
  rw [h1', h2']
  ring

theorem diamond_eq_rightTranslate_scalarGL {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {x : 𝔸ᶠ[𝓞 F, F]ˣ}
    (hx : toFractionalIdeal x = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))
    (hx1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (x : 𝔸ᶠ[𝓞 F, F]) v = 1)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    rightTranslate (scalarGL x) f = diamond 𝔫 𝔞 f := by
  let y := primeToIdele 𝔫 𝔞
  have hy : toFractionalIdeal y = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
    toFractionalIdeal_primeToIdele 𝔫 𝔞
  have hu : y⁻¹ * x ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hy, hx, inv_mul_cancel]
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨((y⁻¹ * x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]),
      (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
    intro v
    rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Units.val_mul, FiniteAdeleRing.sub_apply,
        FiniteAdeleRing.mul_apply, coe_units_inv_apply, FiniteAdeleRing.one_apply]
      rw [primeToIdele_apply_eq_one 𝔫 𝔞 hv, hx1 v hv, inv_one, one_mul, sub_self, mul_zero]
      exact zero_mem _
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff
          (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
        rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
      exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
        (mem_integralAdeles.mp (Subtype.prop _) v)
  have hK1 : scalarGL (y⁻¹ * x) ∈ K1 𝔫 :=
    scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem
  ext z g
  change f z (g * scalarGL x) = f z (g * scalarGL y)
  have hmul : g * scalarGL x = (g * scalarGL y) * scalarGL (y⁻¹ * x) := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
  rw [hmul, mem_invariantSubmodule_iff.mp hf.1.1.2 _ hK1]

end TotallyReal

end Lib.HilbertModularForms
