module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Tactic.Lemma

/-!
# Cardinality bounds and field embedding extension into `ℂ`

Establishes `card_complex_eq_continuum`, `card_dvr_le_continuum` (any DVR with residue field
embedding into `ℂ` has cardinality `≤ continuum`), and `exists_ringHom_field_extending` (any
embedding of a countable subfield `K₀ →+* ℂ` extends to any char-0 field `L` with `#L ≤ 𝔠`).
-/

@[expose] public section

noncomputable section

open scoped Cardinal

namespace Lib.HilbertModularForms

lemma card_complex_eq_continuum : Cardinal.mk ℂ = Cardinal.continuum := by
  have h : ℂ ≃ ℝ × ℝ := Complex.equivRealProdCLM.toEquiv
  rw [Cardinal.mk_congr h, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real,
    Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)]

lemma card_dvr_le_continuum (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (φO : O →+* ℂ) (hker : RingHom.ker φO = IsLocalRing.maximalIdeal O) :
    Cardinal.mk O ≤ Cardinal.continuum := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hm : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  let : Field (O ⧸ IsLocalRing.maximalIdeal O) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal O)
  let ψ : O ⧸ IsLocalRing.maximalIdeal O →+* ℂ :=
    Ideal.Quotient.lift _ φO (fun _ hx ↦ show _ ∈ RingHom.ker φO from hker.symm ▸ hx)
  have hψ_inj : Function.Injective ψ := RingHom.injective ψ
  have hk_le : Cardinal.mk (O ⧸ IsLocalRing.maximalIdeal O) ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_injective hψ_inj).trans_eq card_complex_eq_continuum
  have hpow_le : ∀ n : ℕ, Cardinal.mk (O ⧸ Ideal.span {ϖ ^ n}) ≤ Cardinal.continuum := by
    intro n
    induction n with
    | zero =>
      have : Subsingleton (O ⧸ Ideal.span {ϖ ^ 0}) := by
        rw [pow_zero, Ideal.span_singleton_one, Ideal.Quotient.subsingleton_iff]
      exact (Cardinal.le_one_iff_subsingleton.mpr this).trans
        (le_trans Cardinal.one_lt_aleph0.le Cardinal.aleph0_lt_continuum.le)
    | succ n ih =>
      let s1 : O ⧸ IsLocalRing.maximalIdeal O → O := Quotient.out
      let s2 : O ⧸ Ideal.span {ϖ ^ n} → O := Quotient.out
      let f : (O ⧸ IsLocalRing.maximalIdeal O) × (O ⧸ Ideal.span {ϖ ^ n}) →
          O ⧸ Ideal.span {ϖ ^ (n + 1)} :=
        fun p ↦ Ideal.Quotient.mk _ (s1 p.1 + ϖ * s2 p.2)
      have hf : Function.Surjective f := fun q ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        let a := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) x
        have hdiff : x - s1 a ∈ Ideal.span {ϖ} := by
          rw [← hm, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          have h1 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (s1 a) = a := Quotient.out_eq a
          rw [h1, sub_self]
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hdiff
        let b := Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) y
        have hdiff2 : y - s2 b ∈ Ideal.span {ϖ ^ n} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          have h2 : Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (s2 b) = b := Quotient.out_eq b
          rw [h2, sub_self]
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hdiff2
        refine ⟨(a, b), ?_⟩
        dsimp [f]
        rw [eq_comm, Ideal.Quotient.eq]
        have hcalc : x - (s1 a + ϖ * s2 b) = ϖ ^ (n + 1) * z := by
          calc x - (s1 a + ϖ * s2 b) = (x - s1 a) - ϖ * s2 b := by ring
            _ = ϖ * y - ϖ * s2 b := by rw [hy]
            _ = ϖ * (y - s2 b) := by ring
            _ = ϖ ^ (n + 1) * z := by rw [hz, pow_succ']; ring
        rw [hcalc]
        exact Ideal.mem_span_singleton.mpr ⟨z, rfl⟩
      calc Cardinal.mk (O ⧸ Ideal.span {ϖ ^ (n + 1)})
          ≤ Cardinal.mk ((O ⧸ IsLocalRing.maximalIdeal O) × (O ⧸ Ideal.span {ϖ ^ n})) :=
            Cardinal.mk_le_of_surjective hf
        _ = Cardinal.mk (O ⧸ IsLocalRing.maximalIdeal O) * Cardinal.mk (O ⧸ Ideal.span {ϖ ^ n}) := by
            rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        _ ≤ Cardinal.continuum * Cardinal.continuum := mul_le_mul' hk_le ih
        _ = Cardinal.continuum := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
  let g : O → ∀ n : ℕ, O ⧸ Ideal.span {ϖ ^ n} := fun x n ↦ Ideal.Quotient.mk _ x
  have hg : Function.Injective g := fun x y hxy ↦ by
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨m, u, hmu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hsub hϖ
    have hmem : x - y ∈ Ideal.span {ϖ ^ (m + 1)} := by
      have h0 := congr_fun hxy (m + 1)
      dsimp [g] at h0
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hpow : ϖ ^ m * (u : O) = ϖ ^ m * (ϖ * c) := by
      calc ϖ ^ m * (u : O) = (u : O) * ϖ ^ m := mul_comm _ _
        _ = x - y := hmu.symm
        _ = ϖ ^ (m + 1) * c := hc
        _ = ϖ ^ m * (ϖ * c) := by rw [pow_succ, mul_assoc]
    have h1 : (u : O) = ϖ * c := mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero) hpow
    exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (h1 ▸ u.isUnit))
  calc Cardinal.mk O ≤ Cardinal.mk (∀ n : ℕ, O ⧸ Ideal.span {ϖ ^ n}) :=
        Cardinal.mk_le_of_injective hg
    _ = Cardinal.prod (fun n : ℕ ↦ Cardinal.mk (O ⧸ Ideal.span {ϖ ^ n})) := Cardinal.mk_pi _
    _ ≤ Cardinal.prod (fun _ : ℕ ↦ Cardinal.continuum) := Cardinal.prod_le_prod _ _ hpow_le
    _ = Cardinal.continuum ^ Cardinal.aleph0 := by
        simp only [Cardinal.prod_const, Cardinal.mk_nat, Cardinal.lift_id]
    _ = Cardinal.continuum := by
        rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]

lemma exists_ringHom_field_extending
    {K₀ L : Type} [Field K₀] [Field L] [CharZero L]
    (hK₀ : #K₀ ≤ ℵ₀) (hL : #L ≤ Cardinal.continuum)
    (i : K₀ →+* L) (φ₀ : K₀ →+* ℂ) :
    ∃ φ : L →+* ℂ, φ.comp i = φ₀ := by
  let : Algebra K₀ L := i.toAlgebra
  let : Algebra K₀ ℂ := φ₀.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K₀ L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K₀ ℂ
  have ht_card : #t = Cardinal.continuum := by
    have hc := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      (R := K₀) (v' := ((↑) : t → ℂ)) ht hK₀
      (card_complex_eq_continuum ▸ Cardinal.aleph0_lt_continuum)
    exact hc.symm.trans card_complex_eq_continuum
  have hs_le : #s ≤ #t := (Cardinal.mk_set_le s).trans (hL.trans ht_card.symm.le)
  obtain ⟨f⟩ := (Cardinal.le_def s t).mp hs_le
  let R₀ := Algebra.adjoin K₀ (Set.range ((↑) : s → L))
  let φ_poly : MvPolynomial s K₀ →ₐ[K₀] ℂ := MvPolynomial.aeval fun x : s ↦ (f x).1
  let φ_R₀ : R₀ →ₐ[K₀] ℂ := φ_poly.comp hs.1.aevalEquiv.symm.toAlgHom
  have hφ_poly_inj : Function.Injective φ_poly := ht.1.comp f f.injective
  have hφ_R₀_inj : Function.Injective φ_R₀ :=
    hφ_poly_inj.comp hs.1.aevalEquiv.symm.injective
  let : Algebra R₀ ℂ := φ_R₀.toRingHom.toAlgebra
  have : FaithfulSMul R₀ ℂ := (faithfulSMul_iff_algebraMap_injective R₀ ℂ).mpr hφ_R₀_inj
  have : Algebra.IsAlgebraic R₀ L := hs.isAlgebraic
  let φ : L →ₐ[R₀] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom, RingHom.ext fun x ↦ ?_⟩
  have hx := φ.commutes (algebraMap K₀ R₀ x)
  have hx2 : φ_R₀ (algebraMap K₀ R₀ x) = φ₀ x := φ_R₀.commutes x
  exact hx.trans (by simpa [RingHom.algebraMap_toAlgebra] using hx2)

end Lib.HilbertModularForms
