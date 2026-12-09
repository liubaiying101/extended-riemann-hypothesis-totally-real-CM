module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelMuNCover
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.Algebra.Order.Star.Int

/-!
# CRT Lift and `p`-Part Unit Idele (`MuTorsionApprox`)

Constructs:
1. `crtRep`: CRT lift of `a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ` congruent to `a` mod `(pPartIdeal p 𝔫).1`
   and to `1` mod `(primeToPPartIdeal p 𝔫).1`.
2. `pPartUnitIdele`: finite idele `u_a ∈ integralUnits (𝓞 F) F` supported on primes dividing
   `(pPartIdeal p 𝔫).1`, matching `crtRep p 𝔫 a` at primes dividing `(pPartIdeal p 𝔫).1` and `1`
   elsewhere.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsionApprox

variable {F : Type} [Field F] [NumberField F]

/-- Bezout witness `(x, y)` with `x ∈ (primeToPPartIdeal p 𝔫).1`, `y ∈ (pPartIdeal p 𝔫).1`,
and `x + y = 1`. -/
def crtBezout (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    {xy : 𝓞 F × 𝓞 F //
      xy.1 ∈ (primeToPPartIdeal p 𝔫).1 ∧ xy.2 ∈ (pPartIdeal p 𝔫).1 ∧ xy.1 + xy.2 = 1} :=
  let h := Submodule.mem_sup.mp
    ((Ideal.isCoprime_iff_sup_eq.mp (isCoprime_primeToPPart_pPart p 𝔫)).ge Submodule.mem_top)
  let x := h.choose
  let y := h.choose_spec.2.choose
  ⟨(x, y), h.choose_spec.1, h.choose_spec.2.choose_spec⟩

/-- CRT lift `crtRep p 𝔫 a : 𝓞 F` satisfying `crtRep ≡ a mod (pPartIdeal p 𝔫).1` and
`crtRep ≡ 1 mod (primeToPPartIdeal p 𝔫).1`. -/
def crtRep (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) : 𝓞 F :=
  let xy := (crtBezout p 𝔫).1
  xy.1 * Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) + xy.2

lemma crtRep_mk (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    Ideal.Quotient.mk (pPartIdeal p 𝔫).1 (crtRep p 𝔫 a) = (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) := by
  unfold crtRep
  rcases crtBezout p 𝔫 with ⟨⟨x, y⟩, -, hy, hxy⟩
  dsimp only at hy hxy ⊢
  have hsub : x * Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) + y -
      Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) =
      y * (1 - Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1)) := by
    have hx : x - 1 = -y := by linear_combination hxy
    linear_combination (Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1)) * hx
  have hmem : x * Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) + y -
      Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) ∈ (pPartIdeal p 𝔫).1 := by
    rw [hsub]
    exact (pPartIdeal p 𝔫).1.mul_mem_right _ hy
  have hq := (Ideal.Quotient.eq_zero_iff_mem (I := (pPartIdeal p 𝔫).1)).mpr hmem
  rw [map_sub, sub_eq_zero] at hq
  exact hq.trans (Quotient.out_eq _)

lemma crtRep_sub_one_mem_primeToP (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    crtRep p 𝔫 a - 1 ∈ (primeToPPartIdeal p 𝔫).1 := by
  unfold crtRep
  rcases crtBezout p 𝔫 with ⟨⟨x, y⟩, hx, -, hxy⟩
  dsimp only at hx hxy ⊢
  have hsub : x * Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) + y - 1 =
      x * (Quotient.out (a : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) - 1) := by
    linear_combination hxy
  rw [hsub]
  exact (primeToPPartIdeal p 𝔫).1.mul_mem_right _ hx

lemma mem_ideal_of_mem_primeToP_of_mem_pPart (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    {r : 𝓞 F} (h1 : r ∈ (primeToPPartIdeal p 𝔫).1) (h2 : r ∈ (pPartIdeal p 𝔫).1) :
    r ∈ 𝔫.1 := by
  rcases crtBezout p 𝔫 with ⟨⟨x, y⟩, hx, hy, hxy⟩
  dsimp only at hx hy hxy
  have hfac : 𝔫 = primeToPPartIdeal p 𝔫 * pPartIdeal p 𝔫 :=
    (ideal_eq_primeToP_mul_pPart p 𝔫).1
  have hr : r = x * r + r * y := by
    calc r = r * (x + y) := by rw [hxy, mul_one]
      _ = x * r + r * y := by ring
  rw [hfac, Submonoid.coe_mul, hr]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hx h2) (Ideal.mul_mem_mul h1 hy)

lemma crtRep_mul_sub_mem (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a b : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    crtRep p 𝔫 a * crtRep p 𝔫 b - crtRep p 𝔫 (a * b) ∈ 𝔫.1 := by
  refine mem_ideal_of_mem_primeToP_of_mem_pPart p 𝔫 ?_ ?_
  · have ha := crtRep_sub_one_mem_primeToP p 𝔫 a
    have hb := crtRep_sub_one_mem_primeToP p 𝔫 b
    have hab := crtRep_sub_one_mem_primeToP p 𝔫 (a * b)
    have hmul : crtRep p 𝔫 a * crtRep p 𝔫 b - 1 =
        (crtRep p 𝔫 a - 1) * crtRep p 𝔫 b + (crtRep p 𝔫 b - 1) := by ring
    have hsub : crtRep p 𝔫 a * crtRep p 𝔫 b - crtRep p 𝔫 (a * b) =
        (crtRep p 𝔫 a * crtRep p 𝔫 b - 1) - (crtRep p 𝔫 (a * b) - 1) := by ring
    rw [hsub]
    exact Ideal.sub_mem _ (hmul ▸ Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) hb) hab
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, crtRep_mk, crtRep_mk, crtRep_mk]
    simp

lemma crtRep_one_sub_mem (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    crtRep p 𝔫 1 - 1 ∈ 𝔫.1 := by
  refine mem_ideal_of_mem_primeToP_of_mem_pPart p 𝔫 (crtRep_sub_one_mem_primeToP p 𝔫 1) ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, crtRep_mk]
  simp

lemma mem_primeIdeal_of_mem_support_pPart (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support) :
    (p : 𝓞 F) ∈ v.asIdeal := by
  have hexp : (narrowRayModulus (pPartIdeal p 𝔫)).exponent v ≠ 0 :=
    (Modulus.mem_support_iff_exponent_ne_zero (narrowRayModulus (pPartIdeal p 𝔫)) v).mp hv
  rw [pPartIdeal, narrowRayModulus_exponent_prod_pow] at hexp
  by_contra hp
  simp [hp] at hexp

lemma nat_not_mem_prime_of_coprime (p M_odd : ℕ) [Fact p.Prime]
    (hcop : Nat.Coprime M_odd p) {v : HeightOneSpectrum (𝓞 F)} (hp : (p : 𝓞 F) ∈ v.asIdeal) :
    ¬ v.asIdeal ∣ Ideal.span {(M_odd : 𝓞 F)} := by
  intro hdvd
  have hm : (M_odd : 𝓞 F) ∈ v.asIdeal :=
    (Ideal.dvd_iff_le.mp hdvd) (Ideal.subset_span (Set.mem_singleton _))
  have hbez : (1 : ℤ) = (M_odd : ℤ) * Nat.gcdA M_odd p + (p : ℤ) * Nat.gcdB M_odd p := by
    simpa [Nat.coprime_iff_gcd_eq_one.mp hcop] using Nat.gcd_eq_gcd_ab M_odd p
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    have hcast : (1 : 𝓞 F) =
        (Nat.gcdA M_odd p : 𝓞 F) * (M_odd : 𝓞 F) + (Nat.gcdB M_odd p : 𝓞 F) * (p : 𝓞 F) := by
      have h : (1 : ℤ) = Nat.gcdA M_odd p * (M_odd : ℤ) + Nat.gcdB M_odd p * (p : ℤ) := by
        linarith
      exact_mod_cast h
    rw [hcast]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hp)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

lemma pPartUnitIdele_local_val (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (if v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support then
      algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a) else 1) = 1 := by
  by_cases hv : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support
  · simp only [hv, ↓reduceIte]
    have hdvd : v.asIdeal ∣ (pPartIdeal p 𝔫).1 :=
      (Modulus.mem_support_iff (narrowRayModulus (pPartIdeal p 𝔫)) v).mp hv
    have hab_mem : crtRep p 𝔫 a * crtRep p 𝔫 a⁻¹ - 1 ∈ v.asIdeal := by
      have hmk : Ideal.Quotient.mk (pPartIdeal p 𝔫).1 (crtRep p 𝔫 a * crtRep p 𝔫 a⁻¹ - 1) = 0 := by
        rw [map_sub, map_mul, map_one, crtRep_mk, crtRep_mk]; simp
      exact (Ideal.dvd_iff_le.mp hdvd) ((Ideal.Quotient.eq_zero_iff_mem).mp hmk)
    have hnot : crtRep p 𝔫 a ∉ v.asIdeal := fun ha ↦ by
      have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
        have hsub : (1 : 𝓞 F) = crtRep p 𝔫 a * crtRep p 𝔫 a⁻¹ -
            (crtRep p 𝔫 a * crtRep p 𝔫 a⁻¹ - 1) := by ring
        rw [hsub]
        exact v.asIdeal.sub_mem (v.asIdeal.mul_mem_right _ ha) hab_mem
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hunit : IsUnit (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (crtRep p 𝔫 a)) :=
      (v.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) (crtRep p 𝔫 a)).mpr hnot
    let u_inv : v.adicCompletionIntegers F := ((hunit.unit⁻¹ : (v.adicCompletionIntegers F)ˣ) :
      v.adicCompletionIntegers F)
    have hle : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a)) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (hunit.unit.1.2)
    have hle_inv : Valued.v (u_inv : v.adicCompletion F) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp u_inv.2
    have hprod : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a)) *
        Valued.v (u_inv : v.adicCompletion F) = 1 := by
      rw [← map_mul]
      have heq : (algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a)) *
          (u_inv : v.adicCompletion F) = 1 := by
        change (((hunit.unit : v.adicCompletionIntegers F) * u_inv :
          v.adicCompletionIntegers F) : v.adicCompletion F) = 1
        simp [u_inv]
      rw [heq, map_one]
    by_contra hne
    exact ((mul_le_of_le_one_right zero_le hle_inv).trans_lt
      (lt_of_le_of_ne hle hne)).ne hprod
  · simp [hv]

/-- Finite idele `u_a ∈ integralUnits (𝓞 F) F` equal to `crtRep p 𝔫 a` at primes dividing
`(pPartIdeal p 𝔫).1` and `1` at all other primes. -/
def pPartUnitIdele (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) : 𝔸ᶠ[𝓞 F, F]ˣ :=
  let S := (narrowRayModulus (pPartIdeal p 𝔫)).support
  let f : (v : HeightOneSpectrum (𝓞 F)) → v.adicCompletion F :=
    fun v ↦ if v ∈ S then algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a) else 1
  have hint : ∀ᶠ v in Filter.cofinite, f v ∈ v.adicCompletionIntegers F :=
    Filter.Eventually.of_forall fun v ↦ by
      by_cases hv : v ∈ S
      · simp only [f, hv, ↓reduceIte]
        exact mem_integralAdeles.mp ((integralAdeles (𝓞 F) F).algebraMap_mem (crtRep p 𝔫 a)) v
      · simp [f, hv, one_mem]
  let x : 𝔸ᶠ[𝓞 F, F] := ⟨f, hint⟩
  have hx_val (v : HeightOneSpectrum (𝓞 F)) : Valued.v (f v) = 1 :=
    pPartUnitIdele_local_val p 𝔫 a v
  have hunit : IsUnit x := FiniteAdeleRing.isUnit_iff.mpr
    ⟨fun v h0 ↦ by have := hx_val v; change Valued.v (x v) = 1 at this; rw [h0, map_zero] at this; exact zero_ne_one this,
     Filter.Eventually.of_forall hx_val⟩
  hunit.unit

lemma pPartUnitIdele_mem_integralUnits (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    pPartUnitIdele p 𝔫 a ∈ integralUnits (𝓞 F) F := by
  rw [mem_integralUnits_iff_val_mem_and_inv_mem, mem_integralAdeles, mem_integralAdeles]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · change (if v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support then
      algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a) else 1) ∈ v.adicCompletionIntegers F
    by_cases hv : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support
    · simp only [hv, ↓reduceIte]
      exact mem_integralAdeles.mp ((integralAdeles (𝓞 F) F).algebraMap_mem (crtRep p 𝔫 a)) v
    · simp [hv, one_mem]
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_coe_units_inv_apply]
    have hx : Valued.v ((pPartUnitIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) v) = 1 :=
      pPartUnitIdele_local_val p 𝔫 a v
    rw [hx, inv_one]

lemma pPartUnitIdele_sub_crtRep_mem_completed (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    (⟨(pPartUnitIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]),
        (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartUnitIdele_mem_integralUnits p 𝔫 a)).1⟩ -
      algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (crtRep p 𝔫 a) :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F (pPartIdeal p 𝔫).1 := by
  have hP0 : (pPartIdeal p 𝔫).1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hP0]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F (pPartIdeal p 𝔫))
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v
  rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support
  · have hzero : ((pPartUnitIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) -
        algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (crtRep p 𝔫 a)) v = 0 := by
      change (if v ∈ _ then algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a) else 1) -
          algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a) = 0
      simp [hv]
    change (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
        (((pPartUnitIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) -
          algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (crtRep p 𝔫 a)) v) ∈ v.adicCompletionIntegers F
    rw [hzero, mul_zero]
    exact zero_mem _
  · have hdvd : ¬ v.asIdeal ∣ (pPartIdeal p 𝔫).1 := fun h ↦
      hv ((Modulus.mem_support_iff (narrowRayModulus (pPartIdeal p 𝔫)) v).mpr h)
    have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2)).mpr hdvd
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
      (mem_integralAdeles.mp (sub_mem
        (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartUnitIdele_mem_integralUnits p 𝔫 a)).1
        ((integralAdeles (𝓞 F) F).algebraMap_mem _)) v)

lemma pPartUnitIdele_sub_one_mem_completed_of_disjoint (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) {I : (Ideal (𝓞 F))⁰}
    (hdisj : ∀ v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support, ¬ v.asIdeal ∣ I.1) :
    (⟨(pPartUnitIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]),
        (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartUnitIdele_mem_integralUnits p 𝔫 a)).1⟩ -
      1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F I.1 := by
  have hI0 : I.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero I.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hI0]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F I)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v
  rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v.asIdeal ∣ I.1
  · have hv_not : v ∉ (narrowRayModulus (pPartIdeal p 𝔫)).support := fun hmem ↦
      hdisj v hmem hv
    have h1 : (pPartUnitIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
      change (if v ∈ _ then algebraMap (𝓞 F) (v.adicCompletion F) (crtRep p 𝔫 a) else 1) = 1
      simp [hv_not]
    change (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
        (((pPartUnitIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) - 1) v) ∈ v.adicCompletionIntegers F
    rw [FiniteAdeleRing.sub_apply, h1, FiniteAdeleRing.one_apply, sub_self, mul_zero]
    exact zero_mem _
  · have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero I.2)).mpr hv
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
      (mem_integralAdeles.mp (sub_mem
        (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartUnitIdele_mem_integralUnits p 𝔫 a)).1
        (one_mem _)) v)

end MuTorsionApprox

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
