module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartCriterion
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Mathlib.Tactic.TypeStar

/-!
# Base-Change Chart Homomorphism & Injectivity for `FormalRingQ0Lat` (`M2b`)

1. `formalRingQ0LatMap`: base-change ring hom `FormalRingQ0Lat ... O₀ →+* FormalRingQ0Lat ... O₁`
   along `ι : O₀ →+* O₁`.
2. `baseChangeChartHom_injective`: if `φ₀ : A →+* FormalRingQ0Lat ... O₀` is injective and `B` is
   a domain spanned over `O₁` by `A`, then any compatible `φ₁ : B →+* FormalRingQ0Lat ... O₁`
   along an injective `ι : O₀ →+* O₁` is injective.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section BaseChangeInjective

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Base-change map on `FormalRingQ0Lat` induced by a ring homomorphism `ι : O₀ →+* O₁`. -/
def formalRingQ0LatMap
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O₀ O₁ : Type*} [CommRing O₀] [CommRing O₁] (ι : O₀ →+* O₁) :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL O₀ →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O₁ where
  toFun f := ⟨formalRingQ0Map M_hi U hU ι f.1, fun ν hν ↦ by
    change ι (f.1.1.coeff ν) = 0
    rw [f.2 ν hν, map_zero]⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- **Base-change chart injectivity:** if `φ₀ : A →+* FormalRingQ0Lat ... O₀` is injective and
`B` is a domain generated over `O₁` by `fA : A →+* B`, then any compatible
`φ₁ : B →+* FormalRingQ0Lat ... O₁` along an injective `ι : O₀ →+* O₁` is injective. -/
theorem baseChangeChartHom_injective
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O₀ O₁ A B : Type*} [CommRing O₀] [IsDomain O₀] [CommRing O₁] [IsDomain O₁]
    [CommRing A] [CommRing B] [IsDomain B]
    (ι : O₀ →+* O₁) (hι : Function.Injective ι)
    (fO₀ : O₀ →+* A) (fA : A →+* B) (fO₁ : O₁ →+* B)
    (hcomm : ∀ r : O₀, fA (fO₀ r) = fO₁ (ι r))
    (hspan : let : Algebra O₁ B := fO₁.toAlgebra
      ∀ b : B, b ∈ Submodule.span O₁ (Set.range fA))
    (φ₀ : A →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O₀) (hφ₀_inj : Function.Injective φ₀)
    (hφ₀_base : ∀ r : O₀, φ₀ (fO₀ r) = FormalRingQ0Lat.constHom O₀ r)
    (φ₁ : B →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O₁)
    (hφ₁_A : ∀ a : A, φ₁ (fA a) = formalRingQ0LatMap ι (φ₀ a))
    (hφ₁_O₁ : ∀ r : O₁, φ₁ (fO₁ r) = FormalRingQ0Lat.constHom O₁ r) :
    Function.Injective φ₁ := by
  let _ : Algebra O₁ B := fO₁.toAlgebra
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨s, c, a, rfl⟩ : ∃ (s : Finset ℕ) (c : ℕ → O₁) (a : ℕ → A),
      b = ∑ k ∈ s, fO₁ (c k) * fA (a k) := by
    have hmem := hspan b
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨g, hg⟩ := hmem
    let e : g.support ≃ Fin g.support.card := Fintype.equivFinOfCardEq (Fintype.card_coe g.support)
    refine ⟨Finset.univ.image (fun i : Fin g.support.card ↦ (i : ℕ)),
      fun n ↦ if h : n < g.support.card then g (e.symm ⟨n, h⟩).1 else 0,
      fun n ↦ if h : n < g.support.card then (e.symm ⟨n, h⟩).1 else 0, ?_⟩
    rw [← hg, Finsupp.sum, Finset.sum_image (fun x _ y _ hxy ↦ Fin.ext hxy)]
    refine Finset.sum_bij (fun x hx ↦ e ⟨x, hx⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective h))
      (fun i _ ↦ ⟨(e.symm i).1, (e.symm i).2, e.apply_symm_apply i⟩)
      fun x hx ↦ ?_
    have hlt : (e ⟨x, hx⟩ : ℕ) < g.support.card := (e ⟨x, hx⟩).2
    have hsym : e.symm ⟨(e ⟨x, hx⟩ : ℕ), hlt⟩ = ⟨x, hx⟩ := by
      simp
    change g x • fA x =
      fO₁ (if h : (e ⟨x, hx⟩ : ℕ) < g.support.card then g (e.symm ⟨_, h⟩).1 else 0) *
      fA (if h : (e ⟨x, hx⟩ : ℕ) < g.support.card then (e.symm ⟨_, h⟩).1 else 0)
    simp only [hlt, ↓reduceDIte, hsym]
    rfl
  -- Work inside `K₁ = FractionRing O₁` as a `K₀ = FractionRing O₀`-vector space.
  let hinj01 : Function.Injective ((algebraMap O₁ (FractionRing O₁)).comp ι) :=
    (IsFractionRing.injective O₁ (FractionRing O₁)).comp hι
  let ιK : FractionRing O₀ →+* FractionRing O₁ := IsFractionRing.lift hinj01
  let _ : Algebra (FractionRing O₀) (FractionRing O₁) := ιK.toAlgebra
  let W : Submodule (FractionRing O₀) (FractionRing O₁) :=
    Submodule.span (FractionRing O₀)
      (s.image (fun k ↦ algebraMap O₁ (FractionRing O₁) (c k)) : Set (FractionRing O₁))
  have _ : Module.Finite (FractionRing O₀) W :=
    Module.Finite.span_of_finite (FractionRing O₀) (Finset.finite_toSet _)
  let bv := Module.Basis.ofVectorSpace (FractionRing O₀) W
  have _ : Finite (Module.Basis.ofVectorSpaceIndex (FractionRing O₀) W) :=
    Module.Finite.finite_basis bv
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (FractionRing O₀) W) := Fintype.ofFinite _
  let I := Module.Basis.ofVectorSpaceIndex (FractionRing O₀) W
  let q (k : ℕ) (j : I) : FractionRing O₀ :=
    if hk : k ∈ s then bv.repr ⟨algebraMap O₁ (FractionRing O₁) (c k),
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))⟩ j else 0
  have hc_exp (k : ℕ) (hk : k ∈ s) :
      algebraMap O₁ (FractionRing O₁) (c k) = ∑ j : I, q k j • (bv j).1 := by
    have h1 := congrArg Subtype.val (bv.sum_repr ⟨algebraMap O₁ (FractionRing O₁) (c k),
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))⟩)
    rw [Submodule.coe_sum] at h1
    dsimp only at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [q, hk, ↓reduceDIte, SetLike.val_smul]
  -- Clear denominators of `q k j ∈ FractionRing O₀` by `d₀ ∈ O₀ \ {0}`.
  have hq_frac (p : s × I) : ∃ num : O₀, ∃ den : O₀⁰,
      algebraMap O₀ (FractionRing O₀) den.1 * q p.1.1 p.2 =
        algebraMap O₀ (FractionRing O₀) num := by
    obtain ⟨num, den, hden, h⟩ := IsFractionRing.div_surjective (A := O₀) (q p.1.1 p.2)
    refine ⟨num, ⟨den, hden⟩, ?_⟩
    rw [← h, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden)]
  choose numq denq hnumq using hq_frac
  let d₀ : O₀ := ∏ p : s × I, (denq p).1
  have hd₀_ne : d₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ nonZeroDivisors.ne_zero (denq p).2
  let r (k : ℕ) (j : I) : O₀ :=
    if hk : k ∈ s then
      (∏ p ∈ Finset.univ.erase (⟨k, hk⟩, j), (denq p).1) * numq (⟨k, hk⟩, j)
    else 0
  have hr_eq (k : ℕ) (hk : k ∈ s) (j : I) :
      algebraMap O₀ (FractionRing O₀) d₀ * q k j = algebraMap O₀ (FractionRing O₀) (r k j) := by
    have hd_split : d₀ = (∏ p ∈ Finset.univ.erase (⟨k, hk⟩, j), (denq p).1) *
        (denq (⟨k, hk⟩, j)).1 := by
      have h := Finset.mul_prod_erase Finset.univ (fun p : s × I ↦ (denq p).1)
        (Finset.mem_univ (⟨k, hk⟩, j))
      rw [mul_comm] at h; exact h.symm
    simp only [r, hk, ↓reduceDIte]
    rw [hd_split, map_mul, mul_assoc, hnumq (⟨k, hk⟩, j), map_mul]
  -- Clear denominators of `(bv j).1 ∈ FractionRing O₁` by `d₁ ∈ O₁ \ {0}`.
  have hbv_frac (j : I) : ∃ num : O₁, ∃ den : O₁⁰,
      algebraMap O₁ (FractionRing O₁) den.1 * (bv j).1 = algebraMap O₁ (FractionRing O₁) num := by
    obtain ⟨num, den, hden, h⟩ := IsFractionRing.div_surjective (A := O₁) (bv j).1
    refine ⟨num, ⟨den, hden⟩, ?_⟩
    rw [← h, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden)]
  choose numv denv hnumv using hbv_frac
  let d₁ : O₁ := ∏ j : I, (denv j).1
  have hd₁_ne : d₁ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (denv j).2
  let w (j : I) : O₁ := (∏ j' ∈ Finset.univ.erase j, (denv j').1) * numv j
  have hw_eq (j : I) :
      algebraMap O₁ (FractionRing O₁) d₁ * (bv j).1 = algebraMap O₁ (FractionRing O₁) (w j) := by
    have hd_split : d₁ = (∏ j' ∈ Finset.univ.erase j, (denv j').1) * (denv j).1 := by
      have h := Finset.mul_prod_erase Finset.univ (fun j' : I ↦ (denv j').1) (Finset.mem_univ j)
      rw [mul_comm] at h; exact h.symm
    rw [hd_split, map_mul, mul_assoc, hnumv j, map_mul]
  have hιK (x : O₀) :
      algebraMap O₁ (FractionRing O₁) (ι x) = ιK (algebraMap O₀ (FractionRing O₀) x) :=
    (IsFractionRing.lift_algebraMap hinj01 x).symm
  -- Identity in `O₁`: `d₁ * ι d₀ * c k = ∑ j, ι (r k j) * w j`.
  have hc_O₁ (k : ℕ) (hk : k ∈ s) :
      d₁ * ι d₀ * c k = ∑ j : I, ι (r k j) * w j := by
    apply IsFractionRing.injective O₁ (FractionRing O₁)
    rw [map_mul, map_mul, hc_exp k hk, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ← hw_eq j, Algebra.smul_def]
    change (algebraMap O₁ (FractionRing O₁) d₁ * algebraMap O₁ (FractionRing O₁) (ι d₀)) *
        (ιK (q k j) * (bv j).1) =
      algebraMap O₁ (FractionRing O₁) (ι (r k j)) *
        (algebraMap O₁ (FractionRing O₁) d₁ * (bv j).1)
    rw [hιK d₀, hιK (r k j), ← hr_eq k hk j, map_mul]
    ring
  -- For each basis index `j`, `∑ k ∈ s, fO₀ (r k j) * a k = 0` in `A`.
  have hA_zero (j : I) : ∑ k ∈ s, fO₀ (r k j) * a k = 0 := by
    apply hφ₀_inj
    rw [map_zero]
    refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))
    have hcoeff_zero : (φ₁ (∑ k ∈ s, fO₁ (c k) * fA (a k))).1.1.coeff ν = 0 := by
      rw [hb]; rfl
    have hcoeff_sum : (φ₁ (∑ k ∈ s, fO₁ (c k) * fA (a k))).1.1.coeff ν =
        ∑ k ∈ s, c k * ι ((φ₀ (a k)).1.1.coeff ν) := by
      rw [map_sum, coeff_finset_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, hφ₁_O₁, hφ₁_A, coeff_constHom_mul]
      rfl
    have hK₁_zero : ∑ j' : I,
        (∑ k ∈ s, algebraMap O₀ (FractionRing O₀) (r k j') *
          algebraMap O₀ (FractionRing O₀) ((φ₀ (a k)).1.1.coeff ν)) • (bv j').1 = 0 := by
      have h0 : algebraMap O₁ (FractionRing O₁) (ι d₀) *
          algebraMap O₁ (FractionRing O₁) (∑ k ∈ s, c k * ι ((φ₀ (a k)).1.1.coeff ν)) = 0 := by
        rw [← hcoeff_sum, hcoeff_zero, map_zero, mul_zero]
      rw [← h0, map_sum, Finset.mul_sum]
      calc ∑ j' : I,
            (∑ k ∈ s, algebraMap O₀ (FractionRing O₀) (r k j') *
              algebraMap O₀ (FractionRing O₀) ((φ₀ (a k)).1.1.coeff ν)) • (bv j').1
          = ∑ k ∈ s, ∑ j' : I,
              (algebraMap O₀ (FractionRing O₀) (r k j') *
                algebraMap O₀ (FractionRing O₀) ((φ₀ (a k)).1.1.coeff ν)) • (bv j').1 := by
            simp_rw [Finset.sum_smul]; exact Finset.sum_comm
        _ = ∑ k ∈ s, algebraMap O₁ (FractionRing O₁) (ι d₀) *
              algebraMap O₁ (FractionRing O₁) (c k * ι ((φ₀ (a k)).1.1.coeff ν)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [map_mul, hc_exp k hk, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hr_eq k hk j', map_mul, hιK d₀,
              hιK ((φ₀ (a k)).1.1.coeff ν)]
            change (ιK (algebraMap O₀ (FractionRing O₀) d₀) * ιK (q k j')) *
                ιK (algebraMap O₀ (FractionRing O₀) ((φ₀ (a k)).1.1.coeff ν)) * (bv j').1 =
              ιK (algebraMap O₀ (FractionRing O₀) d₀) *
                (ιK (q k j') * (bv j').1 *
                  ιK (algebraMap O₀ (FractionRing O₀) ((φ₀ (a k)).1.1.coeff ν)))
            ring
    have hlin := linearIndependent_iff'.mp bv.linearIndependent Finset.univ
      (fun j' ↦ ∑ k ∈ s, algebraMap O₀ (FractionRing O₀) (r k j') *
        algebraMap O₀ (FractionRing O₀) ((φ₀ (a k)).1.1.coeff ν))
      (Subtype.ext (by rw [Submodule.coe_sum, Submodule.coe_zero]; simpa only [SetLike.val_smul] using hK₁_zero))
      j (Finset.mem_univ j)
    have hO₀_zero : ∑ k ∈ s, r k j * (φ₀ (a k)).1.1.coeff ν = 0 := by
      apply IsFractionRing.injective O₀ (FractionRing O₀)
      rw [map_zero, map_sum]
      simpa only [map_mul] using hlin
    change (φ₀ (∑ k ∈ s, fO₀ (r k j) * a k)).1.1.coeff ν = 0
    rw [map_sum, coeff_finset_sum, ← hO₀_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hφ₀_base]
    exact coeff_constHom_mul (r k j) (φ₀ (a k)) ν
  -- Conclude `fO₁ (d₁ * ι d₀) * b = 0`, hence `b = 0` in the domain `B`.
  have hmul0 : fO₁ (d₁ * ι d₀) * ∑ k ∈ s, fO₁ (c k) * fA (a k) = 0 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ s, fO₁ (d₁ * ι d₀) * (fO₁ (c k) * fA (a k))
        = ∑ k ∈ s, fO₁ (d₁ * ι d₀ * c k) * fA (a k) :=
          Finset.sum_congr rfl fun k _ ↦ by simp only [map_mul]; ring
      _ = ∑ k ∈ s, (∑ j : I, fO₁ (ι (r k j)) * fO₁ (w j)) * fA (a k) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hc_O₁ k hk, map_sum]; simp only [map_mul]
      _ = ∑ j : I, fO₁ (w j) * fA (∑ k ∈ s, fO₀ (r k j) * a k) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul fA, hcomm]; ring
      _ = 0 := by simp [hA_zero]
  have hd_ne : fO₁ (d₁ * ι d₀) ≠ 0 := fun h0 ↦ by
    have hconst : FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U) (hU := hU) (hUL := hUL) O₁ (d₁ * ι d₀) = 0 := by
      rw [← hφ₁_O₁, h0, map_zero]
    have hc0 : d₁ * ι d₀ = 0 := by
      have := congrArg (fun f : FormalRingQ0Lat L M_hi hL_hi U hU hUL O₁ ↦
        f.1.1.coeff (PosSupport.zero M_hi)) hconst
      change (if PosSupport.zero M_hi = PosSupport.zero M_hi then d₁ * ι d₀ else 0) = 0 at this
      simpa using this
    exact mul_ne_zero hd₁_ne (fun h ↦ hd₀_ne (hι (h.trans (map_zero ι).symm))) hc0
  exact (mul_eq_zero.mp hmul0).resolve_left hd_ne

end BaseChangeInjective

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
