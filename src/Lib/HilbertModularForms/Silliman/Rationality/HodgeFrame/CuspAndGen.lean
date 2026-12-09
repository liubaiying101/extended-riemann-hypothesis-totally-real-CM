module

public import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFinite
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.AllCuspNormConst
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
public import Lib.HilbertModularForms.Silliman.Rationality.RatModelDescent
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# Proper `O_N`-Generation (`hgens_span`, `hgens_bdd`) & All-Cusps Bridge (`hcusp_fwd`, `hcusp_bwd`)

1. `finite_globalSections_of_isProper_cycAway` & `exists_cycAway_generators_of_isProper`:
   discharges `Module.Finite (CycAway m N) Γ(ℒ_O.obj, ⊤)` and `hgens_span` for ANY proper
   scheme `toBase : Y_O ⟶ Spec (.of (CycAway m N))` and invertible sheaf `ℒ_O` via
   `ProperCohomologyFinite.finite_cohomology_of_isProper` and `cohomologyZeroBaseLinearEquiv`.
2. `qO_natPow_bdd_of_span`: transfers uniform `N^r`-denominator boundedness of `qO` from any
   `O_N`-spanning family (or `O_K`-integral lattice of sections) to any generating set `gens`.
3. `hcusp_fwd_of_constTermMap_inj` & `hcusp_bwd_of_constTermMap` (and their `CuspRep` variants):
   discharges `S3CyclotomicRatModelData.hcusp_fwd` and `hcusp_bwd` against
   `AllCuspNormConst.allCuspNormConstPkg`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits NumberField TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Crystalline
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section ProperCycAwayGeneration

/-- `CycAway m N = Localization.Away (N : 𝓞 (CyclotomicField m ℚ))` is Noetherian. -/
theorem isNoetherianRing_cycAway (m N : ℕ) : IsNoetherianRing (CycAway m N) := by
  let _ : Algebra.FiniteType (𝓞 (CyclotomicField m ℚ)) (CycAway m N) :=
    IsLocalization.finiteType_of_monoid_fg
      (Submonoid.powers (N : 𝓞 (CyclotomicField m ℚ))) (CycAway m N)
  let _ : Algebra.FiniteType ℤ (CycAway m N) :=
    Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType ℤ (𝓞 (CyclotomicField m ℚ))) inferInstance
  exact Algebra.FiniteType.isNoetherianRing ℤ (CycAway m N)

private lemma finite_globalSections_base (R : Type) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{0}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : X.Modules) [L.IsQuasicoherent] [L.IsFiniteType] :
    @Module.Finite R Γ(L, ⊤) _ _ (Scheme.Modules.globalSectionsBaseModule R X L) := by
  have _ : Module.Finite R (Scheme.Modules.Cohomology L 0) :=
    finite_cohomology_of_isProper R L 0
  exact Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv R X L)

/-- For any proper morphism `toBase : Y_O ⟶ Spec (.of (CycAway m N))` and invertible sheaf `ℒ_O`,
global sections `Γ(ℒ_O.obj, ⊤)` form a finitely generated `CycAway m N`-module. -/
theorem finite_globalSections_of_isProper_cycAway {m N : ℕ}
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) [IsProper toBase]
    (ℒ_O : InvertibleSheaf Y_O) :
    let O_N := CycAway m N
    letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
    letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
    Module.Finite O_N Γ(ℒ_O.obj, ⊤) := by
  intro O_N
  let _ : IsNoetherianRing O_N := isNoetherianRing_cycAway m N
  let _ : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
  have _ : IsProper (Y_O ↘ Spec (.of O_N)) := ‹IsProper toBase›
  have hfin0 := finite_globalSections_base O_N ℒ_O.obj
  obtain ⟨S, hS⟩ := hfin0.fg_top
  have hS_sec : ∀ x : Γ(ℒ_O.obj, ⊤), x ∈ @Submodule.span O_N Γ(ℒ_O.obj, ⊤) _ _
      (Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤) (S : Set Γ(ℒ_O.obj, ⊤)) := by
    intro x
    have hx : x ∈ @Submodule.span O_N Γ(ℒ_O.obj, ⊤) _ _
        (Scheme.Modules.globalSectionsBaseModule O_N Y_O ℒ_O.obj) (S : Set Γ(ℒ_O.obj, ⊤)) :=
      hS ▸ Submodule.mem_top
    obtain ⟨f, hf_supp, hf⟩ := (@Submodule.mem_span_finset O_N Γ(ℒ_O.obj, ⊤) _ _
      (Scheme.Modules.globalSectionsBaseModule O_N Y_O ℒ_O.obj) S x).mp hx
    let _ : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
    refine Submodule.mem_span_finset.mpr ⟨f, hf_supp, ?_⟩
    have hsmul (r : O_N) (s : Γ(ℒ_O.obj, ⊤)) :
        @HSMul.hSMul O_N Γ(ℒ_O.obj, ⊤) Γ(ℒ_O.obj, ⊤)
          (@instHSMul _ _ (Scheme.Modules.globalSectionsBaseModule O_N Y_O ℒ_O.obj).toSMul) r s =
        r • s := by
      rw [Scheme.Modules.base_smul_globalSections]
      change (Scheme.Modules.baseRingToGlobalSections O_N Y_O r) • s =
        ((Y_O.baseRingToStructurePresheaf O_N).app (Opposite.op ⊤)).hom r • s
      rw [Scheme.baseRingToStructurePresheaf_app_top]; rfl
    simp_rw [hsmul] at hf
    exact hf
  let _ : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
  exact ⟨⟨S, Submodule.eq_top_iff'.mpr hS_sec⟩⟩

/-- Extracts a finite `CycAway m N`-generating family `gens : Fin d → Γ(ℒ_O.obj, ⊤)`
(`hgens_span`) for any proper `Y_O ⟶ Spec (.of (CycAway m N))` and invertible sheaf `ℒ_O`. -/
theorem exists_cycAway_generators_of_isProper {m N : ℕ}
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) [IsProper toBase]
    (ℒ_O : InvertibleSheaf Y_O) :
    let O_N := CycAway m N
    letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
    letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
    ∃ (d : ℕ) (gens : Fin d → Γ(ℒ_O.obj, ⊤)),
      Submodule.span O_N (Set.range gens) = ⊤ := by
  intro O_N
  let _ : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
  let _ : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
  have hfin : Module.Finite O_N Γ(ℒ_O.obj, ⊤) :=
    finite_globalSections_of_isProper_cycAway toBase ℒ_O
  obtain ⟨S, hS⟩ := hfin.fg_top
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨S.card, fun j ↦ (e.symm j).1, ?_⟩
  have hrange : Set.range (fun j : Fin S.card ↦ (e.symm j).1) = (S : Set Γ(ℒ_O.obj, ⊤)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e.symm j).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  rw [hrange, hS]

private lemma clear_natPow_comp {F : Type} [Field F] [NumberField F]
    {m N : ℕ} [NeZero m]
    {M : Type*} [AddCommGroup M] [Module (CycAway m N) M]
    (d₀ : ℕ) (g₀ : Fin d₀ → M) (q : M →ₗ[CycAway m N] QExpansion F (CycAway m N))
    (hg₀_bdd : ∀ i : Fin d₀, ∃ r : ℕ,
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) a =
          (N : CycAway m N) ^ r * (q (g₀ i)).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) a =
          (N : CycAway m N) ^ r * (q (g₀ i)).2 cl))
    (l : M) (hl : l ∈ Submodule.span (CycAway m N) (Set.range g₀)) :
    ∃ r : ℕ,
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) a =
          (N : CycAway m N) ^ r * (q l).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) a =
          (N : CycAway m N) ^ r * (q l).2 cl) := by
  let K := CyclotomicField m ℚ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (CycAway m N)).mp hl
  have hcr : ∀ j : Fin d₀, ∃ s : ℕ, ∃ a : 𝓞 K,
      algebraMap (𝓞 K) (CycAway m N) a = (N : CycAway m N) ^ s * c j := fun j ↦ by
    obtain ⟨s, a, ha⟩ := IsLocalization.Away.surj (N : 𝓞 K) (c j)
    exact ⟨s, a, by simpa [map_natCast, mul_comm] using ha.symm⟩
  let s_max : ℕ := Finset.univ.sup fun j ↦ (hcr j).choose
  let r_max : ℕ := Finset.univ.sup fun j ↦ (hg₀_bdd j).choose
  have hclear (comp : QExpansion F (CycAway m N) →+ CycAway m N)
      (hcomp_smul : ∀ (a : CycAway m N) x, comp (a • x) = a * comp x)
      (hbd : ∀ j : Fin d₀, ∃ a : 𝓞 K, algebraMap (𝓞 K) (CycAway m N) a =
        (N : CycAway m N) ^ (hg₀_bdd j).choose * comp (q (g₀ j))) :
      ∃ a : 𝓞 K, algebraMap (𝓞 K) (CycAway m N) a =
        (N : CycAway m N) ^ (s_max + r_max) * comp (q l) := by
    refine ⟨∑ j : Fin d₀, (N : 𝓞 K) ^ (s_max - (hcr j).choose) * (hcr j).choose_spec.choose *
        (N : 𝓞 K) ^ (r_max - (hg₀_bdd j).choose) * (hbd j).choose, ?_⟩
    symm
    rw [← hc, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs_le : (hcr j).choose ≤ s_max :=
      Finset.le_sup (f := fun i ↦ (hcr i).choose) (Finset.mem_univ j)
    have hr_le : (hg₀_bdd j).choose ≤ r_max :=
      Finset.le_sup (f := fun i ↦ (hg₀_bdd i).choose) (Finset.mem_univ j)
    have ha1 := (hcr j).choose_spec.choose_spec
    have ha2 := (hbd j).choose_spec
    have hpow1 : (N : CycAway m N) ^ s_max =
        (N : CycAway m N) ^ (s_max - (hcr j).choose) * (N : CycAway m N) ^ (hcr j).choose := by
      rw [← pow_add, Nat.sub_add_cancel hs_le]
    have hpow2 : (N : CycAway m N) ^ r_max =
        (N : CycAway m N) ^ (r_max - (hg₀_bdd j).choose) *
          (N : CycAway m N) ^ (hg₀_bdd j).choose := by
      rw [← pow_add, Nat.sub_add_cancel hr_le]
    rw [q.map_smul, hcomp_smul, pow_add, hpow1, hpow2]
    calc (N : CycAway m N) ^ (s_max - (hcr j).choose) * (N : CycAway m N) ^ (hcr j).choose *
            ((N : CycAway m N) ^ (r_max - (hg₀_bdd j).choose) *
              (N : CycAway m N) ^ (hg₀_bdd j).choose) * (c j * comp (q (g₀ j)))
        = (N : CycAway m N) ^ (s_max - (hcr j).choose) *
              ((N : CycAway m N) ^ (hcr j).choose * c j) *
            (N : CycAway m N) ^ (r_max - (hg₀_bdd j).choose) *
              ((N : CycAway m N) ^ (hg₀_bdd j).choose * comp (q (g₀ j))) := by ring
      _ = (N : CycAway m N) ^ (s_max - (hcr j).choose) *
              algebraMap (𝓞 K) (CycAway m N) (hcr j).choose_spec.choose *
            (N : CycAway m N) ^ (r_max - (hg₀_bdd j).choose) *
              algebraMap (𝓞 K) (CycAway m N) (hbd j).choose := by rw [ha1, ha2]
      _ = algebraMap (𝓞 K) (CycAway m N) ((N : 𝓞 K) ^ (s_max - (hcr j).choose) *
            (hcr j).choose_spec.choose * (N : 𝓞 K) ^ (r_max - (hg₀_bdd j).choose) *
            (hbd j).choose) := by
          simp only [map_mul, map_pow, map_natCast]
  refine ⟨s_max + r_max,
    fun 𝔪 ↦ hclear ⟨⟨fun x ↦ x.1 𝔪, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
      (fun j ↦ (hg₀_bdd j).choose_spec.1 𝔪),
    fun cl ↦ hclear ⟨⟨fun x ↦ x.2 cl, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
      (fun j ↦ (hg₀_bdd j).choose_spec.2 cl)⟩

/-- Transfers uniform `N^r`-denominator boundedness of `qO` from any `O_N`-spanning family `g₀`
to any generating tuple `gens` (such as the one produced by `exists_cycAway_generators_of_isProper`). -/
theorem qO_natPow_bdd_of_span {F : Type} [Field F] [NumberField F]
    {m N : ℕ} [NeZero m] {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N)))
    (ℒ_O : InvertibleSheaf Y_O)
    (qO :
      let O_N := CycAway m N
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      Γ(ℒ_O.obj, ⊤) →ₗ[O_N] QExpansion F O_N)
    {d₀ : ℕ} (g₀ : Fin d₀ → Γ(ℒ_O.obj, ⊤))
    (hg₀_span :
      let O_N := CycAway m N
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      Submodule.span O_N (Set.range g₀) = ⊤)
    (hg₀_bdd : ∀ i : Fin d₀, ∃ r : ℕ,
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (g₀ i)).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (g₀ i)).2 cl))
    {d : ℕ} (gens : Fin d → Γ(ℒ_O.obj, ⊤)) :
    ∀ j : Fin d, ∃ r : ℕ,
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (gens j)).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (gens j)).2 cl) := by
  let _ : Y_O.Over (Spec (.of (CycAway m N))) := ⟨toBase⟩
  let _ : Module (CycAway m N) Γ(ℒ_O.obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (CycAway m N) ℒ_O.obj ⊤
  intro j
  exact clear_natPow_comp d₀ g₀ qO hg₀_bdd (gens j) (hg₀_span ▸ Submodule.mem_top)

end ProperCycAwayGeneration

section AllCuspNormConstBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Discharges `S3CyclotomicRatModelData.hcusp_fwd` and `hcusp_bwd` against
`AllCuspNormConst.allCuspNormConstPkg` from an injective `ℂ`-linear cusp evaluation
`algConst : ℂ ⊗[K] C →ₗ[ℂ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ)` matching
`constTermMap P p k 𝔫 (ofComponents P k 𝔫 (anComp z))`. -/
theorem hcusp_fwd_bwd_of_constTermMap_inj (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {m N : ℕ} [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ]
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    {C : Type} [AddCommGroup C] [Module (CyclotomicField m ℚ) C]
    (cM :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)) →ₗ[K] C)
    (anComp :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ]
        (NarrowClassGroup F → HilbertHalfSpace F → ℂ))
    (anComp_holo : ∀ s c, IsHolomorphic (anComp s c))
    (anComp_gamma : ∀ s c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (anComp s c) = anComp s c)
    (algConst : (ℂ ⊗[CyclotomicField m ℚ] C) →ₗ[ℂ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ))
    (halgConst_inj : Function.Injective algConst)
    (halgConst_eq : ∀ z,
      constTermMap P p k 𝔫 (ofComponents P k 𝔫 (anComp z)) =
        algConst (LinearMap.lTensor ℂ cM z))
    (hker_cusp :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      ∀ x ∈ cM.ker, ofComponents P k 𝔫 (anComp ((1 : ℂ) ⊗ₜ[K] x)) ∈ CuspForms k (K1 𝔫)) :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    (∀ z : ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      (∀ 𝒜 : CuspRep F, normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp z)) 𝒜 = 0) →
        LinearMap.lTensor ℂ cM z = 0) ∧
    (∀ x ∈ cM.ker, ∀ 𝒜 : CuspRep F,
      normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp ((1 : ℂ) ⊗ₜ[K] x))) 𝒜 = 0) := by
  let K := CyclotomicField m ℚ
  let _ := awayIntegersModule N toBase ℒ_O
  have hmod (z : ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) :
      ofComponents P k 𝔫 (anComp z) ∈ ModularForms k (K1 𝔫) :=
    ofComponents_mem_ModularForms P (anComp_gamma z) (anComp_holo z)
      fun c ↦ koecher_isBigO_slash_of_Gamma hF P (anComp_holo z c) (anComp_gamma z c)
  refine ⟨fun z hz ↦ halgConst_inj ?_, fun x hx ↦ ?_⟩
  · rw [map_zero, ← halgConst_eq z]
    exact ((allCuspNormConstPkg P p k 𝔫).constTermMap_eq_zero_iff (hmod z)).mpr fun 𝒜 _ ↦ hz 𝒜
  · exact ((allCuspNormConstPkg P p k 𝔫).mem_cuspForms_iff_forall_normConstTerm
      (hmod _)).mp (hker_cusp x hx)

/-- Pointwise `CuspRep F` variant of `hcusp_fwd_bwd_of_constTermMap_inj` (directly against
`normConstTerm` and `allCuspNormConstPkg.mem_cuspForms_iff_forall_normConstTerm`). -/
theorem hcusp_fwd_bwd_of_cuspEval_inj (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {m N : ℕ} [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ]
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    {C : Type} [AddCommGroup C] [Module (CyclotomicField m ℚ) C]
    (cM :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)) →ₗ[K] C)
    (anComp :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ]
        (NarrowClassGroup F → HilbertHalfSpace F → ℂ))
    (cuspEval : (ℂ ⊗[CyclotomicField m ℚ] C) →ₗ[ℂ] (CuspRep F → ℂ))
    (hcuspEval_inj : Function.Injective cuspEval)
    (hcuspEval_eq : ∀ z (𝒜 : CuspRep F),
      normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp z)) 𝒜 =
        cuspEval (LinearMap.lTensor ℂ cM z) 𝒜) :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    (∀ z : ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      (∀ 𝒜 : CuspRep F, normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp z)) 𝒜 = 0) →
        LinearMap.lTensor ℂ cM z = 0) ∧
    (∀ x ∈ cM.ker, ∀ 𝒜 : CuspRep F,
      normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp ((1 : ℂ) ⊗ₜ[K] x))) 𝒜 = 0) := by
  let K := CyclotomicField m ℚ
  let _ := awayIntegersModule N toBase ℒ_O
  refine ⟨fun z hz ↦ hcuspEval_inj ?_, fun x hx 𝒜 ↦ ?_⟩
  · ext 𝒜; rw [← hcuspEval_eq z 𝒜, hz 𝒜, map_zero]; rfl
  · rw [hcuspEval_eq, LinearMap.lTensor_tmul, LinearMap.mem_ker.mp hx, TensorProduct.tmul_zero,
      map_zero]; rfl

/-- Verifies that vanishing of `normConstTerm` at all cusps characterizes `CuspForms k (K1 𝔫)`
for `ofComponents P k 𝔫 (anComp z)` via `allCuspNormConstPkg`. -/
theorem mem_cuspForms_ofComponents_iff (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : NarrowClassGroup F → HilbertHalfSpace F → ℂ}
    (hholo : ∀ c, IsHolomorphic (φ c))
    (hgamma : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (φ c) = φ c) :
    ofComponents P k 𝔫 φ ∈ CuspForms k (K1 𝔫) ↔
      ∀ 𝒜 : CuspRep F, normConstTerm P k 𝔫 (ofComponents P k 𝔫 φ) 𝒜 = 0 :=
  (allCuspNormConstPkg P p k 𝔫).mem_cuspForms_iff_forall_normConstTerm
    (ofComponents_mem_ModularForms P hgamma hholo
      fun c ↦ koecher_isBigO_slash_of_Gamma hF P (hholo c) (hgamma c))

end AllCuspNormConstBridge

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
