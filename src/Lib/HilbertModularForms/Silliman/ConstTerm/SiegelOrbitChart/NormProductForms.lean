module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelAlgebraicRel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Normal-Core Norm-Product Classical Modular Forms (`NormProductForms`)

Given a normal finite-index subgroup `Γ_core ◁ Γ_stab ≤ GL₂⁺(F)`, weight-`w₁` `Γ_core`-modular
forms `Δ₀ ≠ 0` and `N₀ i` whose ratios `N₀ i / Δ₀` are `Γ_stab`-invariant, constructs the
norm-product weight-`([Γ_stab : Γ_core] * w₁)` `Γ_stab`-modular forms:
- `normalCoreNormDelta`: `Δ = ∏_{q ∈ Γ_stab / Γ_core} (Δ₀ |_{w₁} σ q)`
- `normalCoreNormNum`: `N_i = N₀ i * ∏_{q ≠ 1} (Δ₀ |_{w₁} σ q)`
preserving `N_i / Δ = N₀ i / Δ₀` on `{Δ ≠ 0}`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped Matrix nonZeroDivisors NumberField Classical Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section NormProduct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma slash_finset_prod {ι : Type*} (k : ℤ) (γ : GL (Fin 2) F) (_hγ : γ ∈ GL2Plus F)
    (s : Finset ι) (f : ι → HilbertHalfSpace F → ℂ) :
    slash ((s.card : ℤ) * k) γ (fun τ ↦ ∏ i ∈ s, f i τ) =
      fun τ ↦ ∏ i ∈ s, slash k γ (f i) τ := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext τ
    simp [slash, automorphyFactor, detNormFactor]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    have hadd : slash (k + (s.card : ℤ) * k) γ (fun τ ↦ f a τ * ∏ i ∈ s, f i τ) =
        fun τ ↦ slash k γ (f a) τ * slash ((s.card : ℤ) * k) γ (fun τ ↦ ∏ i ∈ s, f i τ) τ := by
      ext τ; unfold slash; rw [automorphyFactor_add]; ring
    have hfun : (fun τ ↦ ∏ i ∈ insert a s, f i τ) = fun τ ↦ f a τ * ∏ i ∈ s, f i τ := by
      ext τ; rw [Finset.prod_insert ha]
    rw [hfun, hadd, ih]
    ext τ; rw [Finset.prod_insert ha]

omit [NumberField.IsTotallyReal F] in
private lemma isHolomorphic_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → HilbertHalfSpace F → ℂ) (hf : ∀ i ∈ s, IsHolomorphic (f i)) :
    IsHolomorphic (fun τ ↦ ∏ i ∈ s, f i τ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isHolomorphic_const (1 : ℂ)
  | @insert a s ha ih =>
    have hfun : (fun τ ↦ ∏ i ∈ insert a s, f i τ) = fun τ ↦ f a τ * ∏ i ∈ s, f i τ := by
      ext τ; rw [Finset.prod_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [NumberField.IsTotallyReal F] in
private lemma isBigO_finset_prod_one {ι : Type*} (s : Finset ι)
    (f : ι → HilbertHalfSpace F → ℂ)
    (hf : ∀ i ∈ s, f i =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    (fun τ ↦ ∏ i ∈ s, f i τ) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isBigO_refl (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) atImInfty
  | @insert a s ha ih =>
    have hfun : (fun τ ↦ ∏ i ∈ insert a s, f i τ) = fun τ ↦ f a τ * ∏ i ∈ s, f i τ := by
      ext τ; rw [Finset.prod_insert ha]
    rw [hfun]
    simpa only [mul_one] using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma subgroupOf_normal_of_conj {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)}
    (hnorm : ∀ g ∈ Γ_stab, ∀ γ ∈ Γ_core, g * γ * g⁻¹ ∈ Γ_core) :
    (Γ_core.subgroupOf Γ_stab).Normal :=
  ⟨fun ⟨n, _⟩ hn ⟨g, hg⟩ ↦ by simpa [Subgroup.mem_subgroupOf] using hnorm g hg n hn⟩

/-- Quotient coset representative in `Γ_stab ⧸ Γ_core.subgroupOf Γ_stab` normalizing `1 ↦ 1`. -/
def normCosetRep {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)}
    [(Γ_core.subgroupOf Γ_stab).Normal]
    (q : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) : GL (Fin 2) F :=
  if q = 1 then 1 else ((Quotient.out q : Γ_stab) : GL (Fin 2) F)

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma normCosetRep_one {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)}
    [(Γ_core.subgroupOf Γ_stab).Normal] :
    normCosetRep (Γ_stab := Γ_stab) (Γ_core := Γ_core) 1 = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma normCosetRep_mem {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)}
    [(Γ_core.subgroupOf Γ_stab).Normal]
    (q : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) :
    normCosetRep q ∈ Γ_stab := by
  dsimp only [normCosetRep]
  split_ifs
  · exact Γ_stab.one_mem
  · exact (Quotient.out q).2

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma normCosetRep_mk {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)}
    [(Γ_core.subgroupOf Γ_stab).Normal]
    (q : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) :
    (QuotientGroup.mk (s := Γ_core.subgroupOf Γ_stab) ⟨normCosetRep q, normCosetRep_mem q⟩) = q := by
  dsimp only [normCosetRep]
  split_ifs with hq
  · subst hq; rfl
  · exact Quotient.out_eq q

/-- Norm-product denominator `Δ = ∏_{q ∈ Γ_stab / Γ_core} (Δ₀ |_{w₁} σ q)`. -/
def normalCoreNormDelta (Γ_stab Γ_core : Subgroup (GL (Fin 2) F))
    [(Γ_core.subgroupOf Γ_stab).Normal]
    [Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)] (w₁ : ℕ) (Δ₀ : HilbertHalfSpace F → ℂ) :
    HilbertHalfSpace F → ℂ :=
  letI : Fintype (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) := Fintype.ofFinite _
  fun τ ↦ ∏ q : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ

/-- Norm-product numerator `N₀ * ∏_{q ≠ 1} (Δ₀ |_{w₁} σ q)`. -/
def normalCoreNormNum (Γ_stab Γ_core : Subgroup (GL (Fin 2) F))
    [(Γ_core.subgroupOf Γ_stab).Normal]
    [Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)] (w₁ : ℕ) (Δ₀ N₀ : HilbertHalfSpace F → ℂ) :
    HilbertHalfSpace F → ℂ :=
  letI : Fintype (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) := Fintype.ofFinite _
  fun τ ↦ N₀ τ * ∏ q ∈ Finset.univ.erase (1 : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab),
    slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ

lemma normalCoreNormDelta_eq_mul_erase (Γ_stab Γ_core : Subgroup (GL (Fin 2) F))
    [(Γ_core.subgroupOf Γ_stab).Normal]
    [Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)] (w₁ : ℕ) (Δ₀ : HilbertHalfSpace F → ℂ)
    (τ : HilbertHalfSpace F) :
    letI : Fintype (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) := Fintype.ofFinite _
    normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀ τ =
      Δ₀ τ * ∏ q ∈ Finset.univ.erase (1 : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab),
        slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ := by
  let _ : Fintype (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) := Fintype.ofFinite _
  dsimp only [normalCoreNormDelta]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)),
    normCosetRep_one, slash_one]

lemma normalCoreNormDelta_ne_zero_imp (Γ_stab Γ_core : Subgroup (GL (Fin 2) F))
    [(Γ_core.subgroupOf Γ_stab).Normal]
    [Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)] {w₁ : ℕ} {Δ₀ : HilbertHalfSpace F → ℂ}
    {τ : HilbertHalfSpace F} (hΔ : normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀ τ ≠ 0) :
    Δ₀ τ ≠ 0 := by
  rw [normalCoreNormDelta_eq_mul_erase] at hΔ
  exact left_ne_zero_of_mul hΔ

lemma normalCoreNormNum_div_delta (Γ_stab Γ_core : Subgroup (GL (Fin 2) F))
    [(Γ_core.subgroupOf Γ_stab).Normal]
    [Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)] (w₁ : ℕ) (Δ₀ N₀ : HilbertHalfSpace F → ℂ)
    {τ : HilbertHalfSpace F} (hΔ : normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀ τ ≠ 0) :
    normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀ τ / normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀ τ =
      N₀ τ / Δ₀ τ := by
  let _ : Fintype (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) := Fintype.ofFinite _
  rw [normalCoreNormDelta_eq_mul_erase] at hΔ ⊢
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul hΔ)

/-- Common weight `Nat.card (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) * w₁` for the norm product. -/
def normalCoreNormWeight (Γ_stab Γ_core : Subgroup (GL (Fin 2) F)) (w₁ : ℕ) : ℕ :=
  Nat.card (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) * w₁

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma normalCoreNormWeight_pos {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)}
    [Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)] {w₁ : ℕ} (hw : 0 < w₁) :
    0 < normalCoreNormWeight Γ_stab Γ_core w₁ :=
  Nat.mul_pos Nat.card_pos hw

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma conj_rep_mul_mem {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)}
    [(Γ_core.subgroupOf Γ_stab).Normal]
    (hnorm : ∀ g ∈ Γ_stab, ∀ γ ∈ Γ_core, g * γ * g⁻¹ ∈ Γ_core)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Γ_stab) (q : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) :
    let q' : Γ_stab ⧸ Γ_core.subgroupOf Γ_stab := q * QuotientGroup.mk ⟨γ, hγ⟩
    normCosetRep q * γ * (normCosetRep q')⁻¹ ∈ Γ_core := by
  intro q'
  let a : Γ_stab := ⟨normCosetRep q, normCosetRep_mem q⟩
  let b : Γ_stab := ⟨normCosetRep q', normCosetRep_mem q'⟩
  have hmk_eq : QuotientGroup.mk (s := Γ_core.subgroupOf Γ_stab) (a * ⟨γ, hγ⟩) =
      QuotientGroup.mk b := by
    rw [QuotientGroup.mk_mul, normCosetRep_mk q, normCosetRep_mk q']
  have hmem1 : (a * ⟨γ, hγ⟩)⁻¹ * b ∈ Γ_core.subgroupOf Γ_stab := QuotientGroup.eq.mp hmk_eq
  have hmem2 : b⁻¹ * (a * ⟨γ, hγ⟩) ∈ Γ_core.subgroupOf Γ_stab := by
    simpa [mul_inv_rev] using (Γ_core.subgroupOf Γ_stab).inv_mem hmem1
  have hmem3 : ((b⁻¹ * (a * ⟨γ, hγ⟩)) : Γ_stab).1 ∈ Γ_core :=
    Subgroup.mem_subgroupOf.mp hmem2
  have hconj := hnorm (b : GL (Fin 2) F) b.2 _ hmem3
  simpa [a, b, mul_assoc] using hconj

/-- `normalCoreNormDelta` is a `ClassicalModularForm Γ_stab (normalCoreNormWeight * ...)`! -/
theorem classicalModularForm_normalCoreNormDelta
    {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)} (hΓ_stab : Γ_stab ≤ GL2Plus F)
    [(Γ_core.subgroupOf Γ_stab).Normal]
    (hnorm : ∀ g ∈ Γ_stab, ∀ γ ∈ Γ_core, g * γ * g⁻¹ ∈ Γ_core)
    [Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)] {w₁ : ℕ} {Δ₀ : HilbertHalfSpace F → ℂ}
    (hΔ₀ : ClassicalModularForm Γ_core (w₁ : ℤ) Δ₀) :
    ClassicalModularForm Γ_stab (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ)
      (normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀) := by
  let _ : Fintype (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) := Fintype.ofFinite _
  have hw_eq : (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) =
      ((Finset.univ : Finset (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)).card : ℤ) * (w₁ : ℤ) := by
    dsimp only [normalCoreNormWeight]; rw [Nat.card_eq_fintype_card, Finset.card_univ]; push_cast; rfl
  refine ⟨?_, fun γ hγ ↦ ?_, fun γ₀ hγ₀ ↦ ?_⟩
  · exact isHolomorphic_finset_prod Finset.univ _ fun q _ ↦
      hΔ₀.1.slash (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q))
  · unfold normalCoreNormDelta
    rw [hw_eq, slash_finset_prod (w₁ : ℤ) γ (hΓ_stab hγ)]
    ext τ
    let e : (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) ≃ (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) :=
      Equiv.mulRight (QuotientGroup.mk ⟨γ, hγ⟩)
    refine Finset.prod_equiv e (by simp) fun q _ ↦ ?_
    let c := normCosetRep q * γ * (normCosetRep (e q))⁻¹
    have hc : c ∈ Γ_core := conj_rep_mul_mem hnorm hγ q
    have hmul_eq : normCosetRep q * γ = c * normCosetRep (e q) := by dsimp only [c]; group
    rw [← slash_mul (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q)) (hΓ_stab hγ), hmul_eq,
      slash_mul (w₁ : ℤ) (show c ∈ GL2Plus F from hΓ_stab (Γ_stab.mul_mem
        (Γ_stab.mul_mem (normCosetRep_mem q) hγ)
        (Γ_stab.inv_mem (normCosetRep_mem (e q))))) (hΓ_stab (normCosetRep_mem (e q))),
      hΔ₀.2.1 c hc]
  · unfold normalCoreNormDelta
    rw [hw_eq, slash_finset_prod (w₁ : ℤ) γ₀ hγ₀]
    refine isBigO_finset_prod_one Finset.univ _ fun q _ ↦ ?_
    rw [← slash_mul (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q)) hγ₀]
    exact hΔ₀.2.2 (normCosetRep q * γ₀) (mul_mem (hΓ_stab (normCosetRep_mem q)) hγ₀)

omit [NumberField.IsTotallyReal F] in
private lemma finset_prod_ne_zero_of_isHolomorphic {ι : Type*} (s : Finset ι)
    (f : ι → HilbertHalfSpace F → ℂ) (hf : ∀ i ∈ s, IsHolomorphic (f i))
    (hne : ∀ i ∈ s, f i ≠ 0) :
    (fun τ ↦ ∏ i ∈ s, f i τ) ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro h0
    simpa using congrFun h0 (fun _ ↦ ⟨Complex.I, by simp⟩)
  | @insert a s ha ih =>
    have hfun : (fun τ ↦ ∏ i ∈ insert a s, f i τ) = fun τ ↦ f a τ * ∏ i ∈ s, f i τ := by
      ext τ; rw [Finset.prod_insert ha]
    rw [hfun]
    intro h0
    rcases mul_eq_zero_of_isHolomorphic (hf a (Finset.mem_insert_self a s))
        (isHolomorphic_finset_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun τ ↦ congrFun h0 τ) with ha0 | hs0
    · exact hne a (Finset.mem_insert_self a s) ha0
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)) hs0

/-- `normalCoreNormNum` is a `ClassicalModularForm Γ_stab (normalCoreNormWeight)` whenever
`Δ₀ ≠ 0` and `N₀ / Δ₀` is `Γ_stab`-invariant. -/
theorem classicalModularForm_normalCoreNormNum
    {Γ_stab Γ_core : Subgroup (GL (Fin 2) F)} (hΓ_stab : Γ_stab ≤ GL2Plus F)
    [(Γ_core.subgroupOf Γ_stab).Normal]
    (hnorm : ∀ g ∈ Γ_stab, ∀ γ ∈ Γ_core, g * γ * g⁻¹ ∈ Γ_core)
    [Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab)] {w₁ : ℕ} {Δ₀ N₀ : HilbertHalfSpace F → ℂ}
    (hΔ₀ : ClassicalModularForm Γ_core (w₁ : ℤ) Δ₀) (hΔ₀_ne : Δ₀ ≠ 0)
    (hN₀ : ClassicalModularForm Γ_core (w₁ : ℤ) N₀)
    (hratio : ∀ γ ∈ Γ_stab, ∀ τ : HilbertHalfSpace F,
      N₀ (γ • τ) * Δ₀ τ = N₀ τ * Δ₀ (γ • τ)) :
    ClassicalModularForm Γ_stab (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ)
      (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) := by
  let _ : Fintype (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) := Fintype.ofFinite _
  let Q := Γ_stab ⧸ Γ_core.subgroupOf Γ_stab
  let s_er : Finset Q := Finset.univ.erase (1 : Q)
  have hcard : 1 + s_er.card = Nat.card Q := by
    rw [Nat.card_eq_fintype_card]; dsimp only [s_er]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : Q)), Finset.card_univ, add_comm]
    exact Nat.sub_add_cancel Fintype.card_pos
  have hw_split : (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) =
      (w₁ : ℤ) + (s_er.card : ℤ) * (w₁ : ℤ) := by
    dsimp only [normalCoreNormWeight]; rw [← hcard]; push_cast; ring
  have hΔ_form := classicalModularForm_normalCoreNormDelta hΓ_stab hnorm hΔ₀
  have hhol_N : IsHolomorphic (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) :=
    hN₀.1.mul (isHolomorphic_finset_prod s_er _ fun q _ ↦
      hΔ₀.1.slash (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q)))
  have hΔ_ne : normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀ ≠ 0 := by
    refine finset_prod_ne_zero_of_isHolomorphic Finset.univ _
      (fun q _ ↦ hΔ₀.1.slash (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q))) fun q _ hq ↦ hΔ₀_ne ?_
    have h1 := congrArg (slash (w₁ : ℤ) (normCosetRep q)⁻¹) hq
    rw [← slash_mul (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q))
      (inv_mem (hΓ_stab (normCosetRep_mem q))), mul_inv_cancel, slash_one] at h1
    exact h1.trans (by ext τ; simp [slash])
  refine ⟨hhol_N, fun γ hγ ↦ ?_, fun γ₀ hγ₀ ↦ ?_⟩
  · have hmul_Δ : ∀ τ,
        (slash (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) γ
          (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) τ -
          normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀ τ) *
        normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀ τ = 0 := by
      intro τ
      have hN_slash : slash (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) γ
          (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) τ =
          slash (w₁ : ℤ) γ N₀ τ *
            ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q * γ) Δ₀ τ := by
        rw [hw_split, show slash ((w₁ : ℤ) + (s_er.card : ℤ) * (w₁ : ℤ)) γ
            (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) τ =
            slash (w₁ : ℤ) γ N₀ τ * slash ((s_er.card : ℤ) * (w₁ : ℤ)) γ
              (fun τ' ↦ ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ') τ by
            unfold normalCoreNormNum slash; rw [automorphyFactor_add]; ring]
        rw [slash_finset_prod (w₁ : ℤ) γ (hΓ_stab hγ)]
        congr 1
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← slash_mul (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q)) (hΓ_stab hγ)]
      have hΔ_slash : slash (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) γ
          (normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀) τ =
          slash (w₁ : ℤ) γ Δ₀ τ *
            ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q * γ) Δ₀ τ := by
        have hΔ_eq : normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀ =
            fun τ' ↦ Δ₀ τ' * ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ' := by
          ext τ'; exact normalCoreNormDelta_eq_mul_erase Γ_stab Γ_core w₁ Δ₀ τ'
        rw [hΔ_eq, hw_split, show slash ((w₁ : ℤ) + (s_er.card : ℤ) * (w₁ : ℤ)) γ
            (fun τ' ↦ Δ₀ τ' * ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ') τ =
            slash (w₁ : ℤ) γ Δ₀ τ * slash ((s_er.card : ℤ) * (w₁ : ℤ)) γ
              (fun τ' ↦ ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ') τ by
            unfold slash; rw [automorphyFactor_add]; ring]
        rw [slash_finset_prod (w₁ : ℤ) γ (hΓ_stab hγ)]
        congr 1
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← slash_mul (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q)) (hΓ_stab hγ)]
      have hΔ_eq_slash : slash (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) γ
          (normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀) τ =
          normalCoreNormDelta Γ_stab Γ_core w₁ Δ₀ τ :=
        congrFun (hΔ_form.2.1 γ hγ) τ
      have hratio_sl : slash (w₁ : ℤ) γ N₀ τ * Δ₀ τ = N₀ τ * slash (w₁ : ℤ) γ Δ₀ τ := by
        unfold slash
        calc automorphyFactor (w₁ : ℤ) γ τ * N₀ (γ • τ) * Δ₀ τ
            = automorphyFactor (w₁ : ℤ) γ τ * (N₀ (γ • τ) * Δ₀ τ) := by ring
          _ = automorphyFactor (w₁ : ℤ) γ τ * (N₀ τ * Δ₀ (γ • τ)) := by rw [hratio γ hγ τ]
          _ = N₀ τ * (automorphyFactor (w₁ : ℤ) γ τ * Δ₀ (γ • τ)) := by ring
      have hΔ_eq1 := normalCoreNormDelta_eq_mul_erase Γ_stab Γ_core w₁ Δ₀ τ
      have hΔ_rhs : Δ₀ τ * ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ =
          slash (w₁ : ℤ) γ Δ₀ τ * ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q * γ) Δ₀ τ := by
        rw [← hΔ_eq1, ← hΔ_eq_slash, hΔ_slash]
      rw [sub_mul, hN_slash, hΔ_eq1]
      dsimp only [normalCoreNormNum, s_er] at hΔ_rhs ⊢
      calc (slash (w₁ : ℤ) γ N₀ τ *
              ∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q * γ) Δ₀ τ) *
              (Δ₀ τ * ∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ) -
            (N₀ τ * ∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ) *
              (Δ₀ τ * ∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ)
          = (slash (w₁ : ℤ) γ N₀ τ *
                ∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q * γ) Δ₀ τ) *
              (Δ₀ τ * ∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ) -
            (N₀ τ * ∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ) *
              (slash (w₁ : ℤ) γ Δ₀ τ *
                ∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q * γ) Δ₀ τ) := by
                rw [hΔ_rhs]
        _ = (slash (w₁ : ℤ) γ N₀ τ * Δ₀ τ - N₀ τ * slash (w₁ : ℤ) γ Δ₀ τ) *
              (∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q * γ) Δ₀ τ) *
              (∏ q ∈ Finset.univ.erase 1, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ) := by ring
        _ = 0 := by rw [hratio_sl, sub_self, zero_mul, zero_mul]
    have hsub_hol : IsHolomorphic (fun τ ↦
        slash (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) γ
          (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) τ -
          normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀ τ) := by
      have h_eq : (fun τ ↦
          slash (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) γ
            (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) τ -
            normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀ τ) =
          slash (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) γ
            (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) +
            (-1 : ℂ) • normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀ := by
        ext τ; simp [sub_eq_add_neg]
      rw [h_eq]
      exact (hhol_N.slash (normalCoreNormWeight Γ_stab Γ_core w₁ : ℤ) (hΓ_stab hγ)).add
        (hhol_N.smul (-1 : ℂ))
    rcases mul_eq_zero_of_isHolomorphic hsub_hol hΔ_form.1 hmul_Δ with hdiff | h0
    · ext τ; exact sub_eq_zero.mp (congrFun hdiff τ)
    · exact absurd h0 hΔ_ne
  · rw [hw_split, show slash ((w₁ : ℤ) + (s_er.card : ℤ) * (w₁ : ℤ)) γ₀
        (normalCoreNormNum Γ_stab Γ_core w₁ Δ₀ N₀) =
        fun τ ↦ slash (w₁ : ℤ) γ₀ N₀ τ * slash ((s_er.card : ℤ) * (w₁ : ℤ)) γ₀
          (fun τ' ↦ ∏ q ∈ s_er, slash (w₁ : ℤ) (normCosetRep q) Δ₀ τ') τ by
      ext τ; unfold normalCoreNormNum slash; rw [automorphyFactor_add]; ring]
    rw [slash_finset_prod (w₁ : ℤ) γ₀ hγ₀]
    simpa only [mul_one] using (hN₀.2.2 γ₀ hγ₀).mul
      (isBigO_finset_prod_one s_er _ fun q _ ↦ by
        rw [← slash_mul (w₁ : ℤ) (hΓ_stab (normCosetRep_mem q)) hγ₀]
        exact hΔ₀.2.2 (normCosetRep q * γ₀) (mul_mem (hΓ_stab (normCosetRep_mem q)) hγ₀))

end NormProduct

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
