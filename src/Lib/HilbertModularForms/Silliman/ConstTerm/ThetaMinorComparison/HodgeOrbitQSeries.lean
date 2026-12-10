module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AnalyticFrameEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFiniteIndexQSeries
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelChartComplex
import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.TypeStar

/-!
# Finite-Index Stabilizer and Convergent `q`-Series for `evalHodgeRaw` (`HodgeOrbitQSeries`)

1. `exists_finiteIndex_stab_evalHodgeRaw`: for any global section `t` of `H.ω^{⊗ k}` and narrow
   class `c`, the stabilizer of `evalHodgeRaw C k t c` in `Gamma P 𝔫 c` has finite index in
   `GammaPrincipal P 1 c`.
2. `exists_isConvergentQSeries_slash_evalHodgeRaw`: for `2 ≤ [F : ℚ]` and any `g ∈ GL₂⁺(F)`,
   `slash (k : ℤ) g (evalHodgeRaw C k t c)` admits a convergent `q`-expansion.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Complex Filter NumberField TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section HodgeOrbitQSeries

private lemma exists_nonempty_open_subset_of_finite_cover {X ι : Type*} [TopologicalSpace X]
    {U : Set X} {Z : ι → Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hZ_open : ∀ i, IsOpen (U \ Z i)) (s : Finset ι) (hcov : U ⊆ ⋃ i ∈ s, Z i) :
    ∃ i ∈ s, ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ V ⊆ Z i := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x, hx⟩ := hU_ne
    have hmem := hcov hx
    simp at hmem
  | insert a s ha ih =>
    by_cases hsub : U ⊆ Z a
    · exact ⟨a, Finset.mem_insert_self a s, U, Set.Subset.rfl, hU_open, hU_ne, hsub⟩
    · obtain ⟨x, hxU, hxZa⟩ := Set.not_subset.mp hsub
      have hU'_open : IsOpen (U \ Z a) := hZ_open a
      have hU'_ne : (U \ Z a).Nonempty := ⟨x, hxU, hxZa⟩
      have hZ'_open : ∀ i, IsOpen ((U \ Z a) \ Z i) := fun i ↦ by
        have hEq : (U \ Z a) \ Z i = (U \ Z a) ∩ (U \ Z i) := by ext y; simp; tauto
        rw [hEq]
        exact hU'_open.inter (hZ_open i)
      have hcov' : U \ Z a ⊆ ⋃ i ∈ s, Z i := fun y ⟨hyU, hyZa⟩ ↦ by
        have hy := hcov hyU
        simp only [Set.mem_iUnion, Finset.mem_insert] at hy ⊢
        rcases hy with ⟨i, rfl | his, hyi⟩
        · exact absurd hyi hyZa
        · exact ⟨i, his, hyi⟩
      obtain ⟨i, his, V, hVU', hV_open, hV_ne, hV_sub⟩ := ih hU'_open hU'_ne hZ'_open hcov'
      exact ⟨i, Finset.mem_insert_of_mem his, V, hVU'.trans Set.sdiff_subset, hV_open, hV_ne, hV_sub⟩

private lemma exists_H1_slash_inv_evalHodgeRaw
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime]
    {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫}
    {Q : S7QuotientProjModel L} {H : S7HodgeSheafOData L Q} {φO : L.E.O' →+* ℂ}
    (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (t : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) (c : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c) :
    ∃ h : L.H₁,
      slash (k : ℤ) γ⁻¹ (evalHodgeRaw C k t c) =
        evalHodgeRaw C k (linSectionsAct (H.linω.tensorPow k) h.1 t) c := by
  let ψ_t : HilbertHalfSpace F → ℂ := evalHodgeRaw C k t c
  let ψ_h : L.H₁ → HilbertHalfSpace F → ℂ := fun h ↦
    evalHodgeRaw C k (linSectionsAct (H.linω.tensorPow k) h.1 t) c
  let diff : L.H₁ → HilbertHalfSpace F → ℂ := fun h τ ↦ slash (k : ℤ) γ (ψ_h h) τ - ψ_t τ
  have hdiff_hol (h : L.H₁) : IsHolomorphic (diff h) :=
    ((evalHodgeRaw_holo C k _ c).slash (k : ℤ) hγ.1).sub (evalHodgeRaw_holo C k t c)
  have hpt (τ : HilbertHalfSpace F) : ∃ h : L.H₁, diff h τ = 0 := by
    obtain ⟨h, hη, hfib⟩ := C.hgamma₁ c γ hγ τ
    have hraw : ψ_h h (γ • τ) = (automorphyFactor 1 γ τ)⁻¹ ^ k * ψ_t τ := by
      dsimp only [ψ_h, ψ_t]
      rw [evalHodgeRaw_eq_evalViaTriv₁, evalHodgeRaw_eq_evalViaTriv₁]
      exact evalViaTriv₁_linSectionsAct H.linω h.1 hη _ _ _ hfib k t
    have hne : automorphyFactor 1 γ τ ≠ 0 := automorphyFactor_one_ne_zero γ τ
    have hsl : slash (k : ℤ) γ (ψ_h h) τ = ψ_t τ := by
      change automorphyFactor (k : ℤ) γ τ * ψ_h h (γ • τ) = ψ_t τ
      rw [hraw, automorphyFactor_natCast_eq_pow k γ τ, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hne, one_pow, one_mul]
    exact ⟨h, sub_eq_zero.mpr hsl⟩
  let Z : L.H₁ → Set (InfinitePlace F → ℂ) := fun h ↦
    {x ∈ halfSpaceSet F | diff h (fun w ↦ UpperHalfPlane.ofComplex (x w)) = 0}
  have hU_ne : (halfSpaceSet F).Nonempty := ⟨fun _ ↦ Complex.I, fun _ ↦ by simp⟩
  have hZ_open (h : L.H₁) : IsOpen (halfSpaceSet F \ Z h) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxZ⟩
    have hxne : diff h (fun w ↦ UpperHalfPlane.ofComplex (x w)) ≠ 0 := fun h0 ↦ hxZ ⟨hxU, h0⟩
    have hcont := (hdiff_hol h).continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds hxU)
    exact Filter.mem_of_superset
      (Filter.inter_mem (isOpen_halfSpaceSet.mem_nhds hxU) (hcont.eventually_ne hxne))
      fun y ⟨hyU, hyne⟩ ↦ ⟨hyU, fun ⟨_, h0⟩ ↦ hyne h0⟩
  have hcov : halfSpaceSet F ⊆ ⋃ h ∈ (Finset.univ : Finset L.H₁), Z h := fun x hx ↦ by
    obtain ⟨h, hh⟩ := hpt (fun w ↦ UpperHalfPlane.ofComplex (x w))
    exact Set.mem_iUnion₂.mpr ⟨h, Finset.mem_univ h, hx, hh⟩
  obtain ⟨h, _, V, hVU, hV_open, ⟨x₀, hx₀V⟩, hV_sub⟩ :=
    exists_nonempty_open_subset_of_finite_cover isOpen_halfSpaceSet hU_ne hZ_open Finset.univ hcov
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (x₀ w)
  have hτ₀ : (fun w ↦ (τ₀ w : ℂ)) = x₀ := funext fun w ↦ by
    simp [τ₀, UpperHalfPlane.ofComplex_apply_of_im_pos (hVU hx₀V w)]
  have hev : ∀ᶠ x in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      diff h (fun w ↦ UpperHalfPlane.ofComplex (x w)) = 0 := by
    rw [hτ₀]
    exact Filter.mem_of_superset (hV_open.mem_nhds hx₀V) fun x hx ↦ (hV_sub hx).2
  have hzero : diff h = 0 := isHolomorphic_eq_zero_of_eventuallyEq_zero (hdiff_hol h) hev
  have hγ_eq : slash (k : ℤ) γ (ψ_h h) = ψ_t :=
    funext fun τ ↦ sub_eq_zero.mp (congrFun hzero τ)
  refine ⟨h, ?_⟩
  change slash (k : ℤ) γ⁻¹ ψ_t = ψ_h h
  rw [← hγ_eq, ← slash_mul (k : ℤ) hγ.1 ((GL2Plus F).inv_mem hγ.1), mul_inv_cancel, slash_one]

/-- The stabilizer in `Gamma P 𝔫 c` of `evalHodgeRaw C k t c` has finite index in
`GammaPrincipal P 1 c`. -/
theorem exists_finiteIndex_stab_evalHodgeRaw
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime]
    {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫}
    {Q : S7QuotientProjModel L} {H : S7HodgeSheafOData L Q} {φO : L.E.O' →+* ℂ}
    (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (t : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) (c : NarrowClassGroup F) :
    ∃ Γ' : Subgroup (GL (Fin 2) F), Γ' ≤ GammaPrincipal P 1 c ∧
      (Γ'.subgroupOf (GammaPrincipal P 1 c)).FiniteIndex ∧
      ∀ γ ∈ Γ', slash (k : ℤ) γ (evalHodgeRaw C k t c) = evalHodgeRaw C k t c := by
  let ψ_t : HilbertHalfSpace F → ℂ := evalHodgeRaw C k t c
  let ψ_h : L.H₁ → HilbertHalfSpace F → ℂ := fun h ↦
    evalHodgeRaw C k (linSectionsAct (H.linω.tensorPow k) h.1 t) c
  let Γ' : Subgroup (GL (Fin 2) F) :=
    { carrier := {γ | γ ∈ Gamma P 𝔫 c ∧ slash (k : ℤ) γ ψ_t = ψ_t}
      one_mem' := ⟨(Gamma P 𝔫 c).one_mem, slash_one (k : ℤ) ψ_t⟩
      mul_mem' := fun {γ₁ γ₂} h₁ h₂ ↦
        ⟨(Gamma P 𝔫 c).mul_mem h₁.1 h₂.1, by rw [slash_mul (k : ℤ) h₁.1.1 h₂.1.1, h₁.2, h₂.2]⟩
      inv_mem' := fun {γ} hγ ↦
        ⟨(Gamma P 𝔫 c).inv_mem hγ.1, by
          conv_lhs => rw [← hγ.2]
          rw [← slash_mul (k : ℤ) hγ.1.1 ((GL2Plus F).inv_mem hγ.1.1), mul_inv_cancel,
            slash_one]⟩ }
  refine ⟨Γ', fun _ h ↦ gamma_le_gammaPrincipal_one P 𝔫 c h.1, ?_, fun _ h ↦ h.2⟩
  let G₁ : Subgroup (GammaPrincipal P 1 c) := (Gamma P 𝔫 c).subgroupOf (GammaPrincipal P 1 c)
  let H₁ : Subgroup (GammaPrincipal P 1 c) := Γ'.subgroupOf (GammaPrincipal P 1 c)
  have hG₁_fi : G₁.FiniteIndex := by
    have _ := finiteIndex_gammaPrincipal_in_one P 𝔫 c
    exact Subgroup.finiteIndex_of_le
      (H := (GammaPrincipal P 𝔫 c).subgroupOf (GammaPrincipal P 1 c))
      (fun _ h ↦ gammaPrincipal_le_gamma P le_rfl c h)
  have hle : H₁ ≤ G₁ := fun _ hx ↦ hx.1
  let Φ : G₁ → Set.range ψ_h := fun y ↦
    ⟨slash (k : ℤ) y.1.1⁻¹ ψ_t, by
      obtain ⟨h, hh⟩ := exists_H1_slash_inv_evalHodgeRaw C k t c y.2
      exact ⟨h, hh.symm⟩⟩
  have hrel_iff (y₁ y₂ : G₁) :
      (QuotientGroup.leftRel (H₁.subgroupOf G₁)) y₁ y₂ ↔ Φ y₁ = Φ y₂ := by
    rw [QuotientGroup.leftRel_apply]
    change (y₁.1.1⁻¹ * y₂.1.1 ∈ Gamma P 𝔫 c ∧
        slash (k : ℤ) (y₁.1.1⁻¹ * y₂.1.1) ψ_t = ψ_t) ↔
      (⟨slash (k : ℤ) y₁.1.1⁻¹ ψ_t, _⟩ : Set.range ψ_h) = ⟨slash (k : ℤ) y₂.1.1⁻¹ ψ_t, _⟩
    have hmem : y₁.1.1⁻¹ * y₂.1.1 ∈ Gamma P 𝔫 c :=
      (Gamma P 𝔫 c).mul_mem ((Gamma P 𝔫 c).inv_mem y₁.2) y₂.2
    have hy₁_inv : y₁.1.1⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem y₁.2.1
    have hy₂_pos : y₂.1.1 ∈ GL2Plus F := y₂.2.1
    have hy₂_inv : y₂.1.1⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hy₂_pos
    simp only [hmem, true_and, Subtype.mk.injEq]
    constructor
    · intro hsl
      have h1 : slash (k : ℤ) y₂.1.1⁻¹ (slash (k : ℤ) (y₁.1.1⁻¹ * y₂.1.1) ψ_t) =
          slash (k : ℤ) y₂.1.1⁻¹ ψ_t := congrArg (slash (k : ℤ) y₂.1.1⁻¹) hsl
      rw [← slash_mul (k : ℤ) hmem.1 hy₂_inv, mul_inv_cancel_right] at h1
      exact h1
    · intro heq
      rw [slash_mul (k : ℤ) hy₁_inv hy₂_pos, heq, ← slash_mul (k : ℤ) hy₂_inv hy₂_pos,
        inv_mul_cancel, slash_one]
  let Φq : G₁ ⧸ H₁.subgroupOf G₁ → Set.range ψ_h :=
    Quotient.lift Φ fun y₁ y₂ hrel ↦ (hrel_iff y₁ y₂).mp hrel
  have hΦq_inj : Function.Injective Φq := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂' q₁ q₂ (fun y₁ y₂ h ↦ Quotient.sound' ((hrel_iff y₁ y₂).mpr h)) hq
  have : Finite (Set.range ψ_h) := Set.finite_range ψ_h
  have : Finite (G₁ ⧸ H₁.subgroupOf G₁) := Finite.of_injective Φq hΦq_inj
  have hrel_ne : H₁.relIndex G₁ ≠ 0 :=
    (Subgroup.finiteIndex_of_finite_quotient (H := H₁.subgroupOf G₁)).index_ne_zero
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index hle]
  exact mul_ne_zero hrel_ne hG₁_fi.index_ne_zero

/-- For `2 ≤ [F : ℚ]`, any global section `t` of `H.ω^{⊗ k}`, any narrow class `c`, and any cusp
matrix `g ∈ GL₂⁺(F)`, `slash (k : ℤ) g (evalHodgeRaw C k t c)` has a convergent `q`-expansion. -/
theorem exists_isConvergentQSeries_slash_evalHodgeRaw
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime]
    {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫}
    {Q : S7QuotientProjModel L} {H : S7HodgeSheafOData L Q} {φO : L.E.O' →+* ℂ}
    (hF : 2 ≤ Module.finrank ℚ F) (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (t : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) (c : NarrowClassGroup F)
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    ∃ (M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (Qs : FormalQSeries F M_q ℂ),
      IsConvergentQSeries Qs (slash (k : ℤ) g (evalHodgeRaw C k t c)) := by
  obtain ⟨Γ', hΓ'_le, hΓ'_fin, hΓ'_inv⟩ := exists_finiteIndex_stab_evalHodgeRaw C k t c
  exact exists_isConvergentQSeries_of_finiteIndex hF P c hΓ'_le hΓ'_fin
    (evalHodgeRaw_holo C k t c) hΓ'_inv hg

end HodgeOrbitQSeries

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
