module

public import Lib.BrumerStark.Galois.DVRClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.Lemma

/-!
# Minimal-Prime Splitting and Uniform DVR Eigensystems

Splits any reduced, finite, `O`-torsion-free `O`-algebra `A` over a finite `ℤ_[ℓ]`-DVR `O` into
its minimal prime factors:
* `minimalPrimes_fractionRingEquiv`: `FractionRing A ≃ₐ[O] ∀ p : minimalPrimes A, FractionRing (A ⧸ p.1)`.
* `finiteDimensional_fractionRing_quot_minimalPrime`: each factor field `FractionRing (A ⧸ p.1)`
  is finite-dimensional over `FractionRing O`.
* `exists_uniform_dvr_eigensystems`: produces one finite `O`-DVR `O'` (with `O ↪ O'`) and an
  injective family `eig : Mbar → (A →ₐ[O] O')` (for `OddGaloisAssembly`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace Lib.BrumerStark.Galois

/-! ### Minimal-prime splitting of reduced finite torsion-free `O`-algebras -/

section MinimalPrimeSplitting

variable {O A : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
  [CommRing A] [IsReduced A] [Algebra O A] [Module.Finite O A] [Module.IsTorsionFree O A]

omit [IsReduced A] in
/-- Every minimal prime `p` of a reduced Noetherian ring `A` has a separator `y ∉ p` lying in
every other minimal prime `q ≠ p`. -/
lemma exists_separator_minimalPrime [IsNoetherianRing A] (p : minimalPrimes A) :
    ∃ y : A, y ∉ p.1 ∧ ∀ q : minimalPrimes A, q ≠ p → y ∈ q.1 := by
  classical
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let S : Finset (Ideal A) := hfin.toFinset.erase p.1
  have hnot_le : ¬ (∏ q ∈ S, q ≤ p.1) := by
    intro hle
    obtain ⟨q, hqS, hqp⟩ := (p.2.1.1.prod_le).mp hle
    have hq_ne : q ≠ p.1 := (Finset.mem_erase.mp hqS).1
    have hq_min : q ∈ minimalPrimes A := hfin.mem_toFinset.mp (Finset.mem_erase.mp hqS).2
    exact hq_ne (le_antisymm hqp (p.2.2 ⟨hq_min.1.1, bot_le⟩ hqp))
  obtain ⟨y, hy_prod, hy_nmem⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  refine ⟨y, hy_nmem, fun q hqp ↦ ?_⟩
  have hqS : q.1 ∈ S := Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hqp, hfin.mem_toFinset.mpr q.2⟩
  exact (Finset.inf_le hqS : S.inf id ≤ q.1) (Ideal.prod_le_inf hy_prod)

/-- In a reduced ring `A`, `⋂ p ∈ minimalPrimes A, p = ⊥`. -/
lemma eq_zero_of_forall_mem_minimalPrimes {a : A} (h : ∀ p : minimalPrimes A, a ∈ p.1) : a = 0 := by
  have hmem : a ∈ sInf (minimalPrimes A) := Ideal.mem_sInf.mpr fun p hp ↦ h ⟨p, hp⟩
  rw [Ideal.sInf_minimalPrimes] at hmem
  exact IsReduced.eq_zero a hmem

/-- Every minimal prime `p` of a reduced Noetherian ring `A` is disjoint from `A⁰`. -/
lemma not_mem_minimalPrime_of_mem_nonZeroDivisors [IsNoetherianRing A] (p : minimalPrimes A)
    {s : A} (hs : s ∈ A⁰) : s ∉ p.1 := by
  intro hsp
  obtain ⟨y, hy_nmem, hy_other⟩ := exists_separator_minimalPrime p
  have hsy : s * y = 0 := eq_zero_of_forall_mem_minimalPrimes fun q ↦ by
    by_cases hqp : q = p
    · rcases hqp with rfl; exact q.1.mul_mem_right y hsp
    · exact q.1.mul_mem_left s (hy_other q hqp)
  exact hy_nmem (((mem_nonZeroDivisors_iff.mp hs).1 y hsy).symm ▸ p.1.zero_mem)

/-- For each minimal prime `p` of a reduced finite `O`-torsion-free `A`, `O → A ⧸ p` is injective. -/
lemma algebraMap_quot_minimalPrime_injective (O : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {A : Type} [CommRing A] [IsReduced A] [Algebra O A] [Module.Finite O A]
    [Module.IsTorsionFree O A] (p : minimalPrimes A) :
    Function.Injective (algebraMap O (A ⧸ p.1)) := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite O A
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hrp : algebraMap O A r ∈ p.1 := Ideal.Quotient.eq_zero_iff_mem.mp hr
  by_contra hr0
  obtain ⟨y, hy_nmem, hy_other⟩ := exists_separator_minimalPrime p
  have hry : r • y = 0 := eq_zero_of_forall_mem_minimalPrimes fun q ↦ by
    rw [Algebra.smul_def]
    by_cases hqp : q = p
    · rcases hqp with rfl; exact q.1.mul_mem_right y hrp
    · exact q.1.mul_mem_left _ (hy_other q hqp)
  exact hy_nmem (((Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance r y hry).resolve_left hr0) ▸
    p.1.zero_mem)

/-- Canonical `FractionRing O →+* FractionRing (A ⧸ p.1)` for a minimal prime `p`. -/
def fracToMinimalPrimeFrac (O : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {A : Type} [CommRing A] [IsReduced A] [Algebra O A] [Module.Finite O A]
    [Module.IsTorsionFree O A] (p : minimalPrimes A) :
    letI : p.1.IsPrime := p.2.1.1
    FractionRing O →+* FractionRing (A ⧸ p.1) :=
  letI : p.1.IsPrime := p.2.1.1
  IsLocalization.lift (M := O⁰) (g := (algebraMap (A ⧸ p.1) (FractionRing (A ⧸ p.1))).comp
    (algebraMap O (A ⧸ p.1))) fun r ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
      nonZeroDivisors.ne_zero r.2 <| algebraMap_quot_minimalPrime_injective O p <|
        IsFractionRing.injective (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (by simpa using h0)

lemma fracToMinimalPrimeFrac_algebraMap (O : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {A : Type} [CommRing A] [IsReduced A] [Algebra O A] [Module.Finite O A]
    [Module.IsTorsionFree O A] (p : minimalPrimes A) (r : O) :
    letI : p.1.IsPrime := p.2.1.1
    fracToMinimalPrimeFrac O p (algebraMap O (FractionRing O) r) =
      algebraMap (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (algebraMap O (A ⧸ p.1) r) := by
  let _ : p.1.IsPrime := p.2.1.1
  exact IsLocalization.lift_eq (M := O⁰) (S := FractionRing O)
    (g := (algebraMap (A ⧸ p.1) (FractionRing (A ⧸ p.1))).comp (algebraMap O (A ⧸ p.1))) _ r

/-- For each minimal prime `p`, `FractionRing (A ⧸ p.1)` is finite-dimensional over `FractionRing O`. -/
theorem finiteDimensional_fractionRing_quot_minimalPrime (O : Type) [CommRing O] [IsDomain O]
    [IsNoetherianRing O] {A : Type} [CommRing A] [IsReduced A] [Algebra O A] [Module.Finite O A]
    [Module.IsTorsionFree O A] (p : minimalPrimes A) :
    letI : p.1.IsPrime := p.2.1.1
    letI : Algebra (FractionRing O) (FractionRing (A ⧸ p.1)) :=
      (fracToMinimalPrimeFrac O p).toAlgebra
    FiniteDimensional (FractionRing O) (FractionRing (A ⧸ p.1)) := by
  classical
  let _ : p.1.IsPrime := p.2.1.1
  let _ : Algebra (FractionRing O) (FractionRing (A ⧸ p.1)) := (fracToMinimalPrimeFrac O p).toAlgebra
  have : IsScalarTower O (FractionRing O) (FractionRing (A ⧸ p.1)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (fracToMinimalPrimeFrac_algebraMap O p r).symm
  have : Module.Finite O (A ⧸ p.1) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ O p.1).toLinearMap Ideal.Quotient.mk_surjective
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := O) (M := A ⧸ p.1)
  let K := FractionRing O; let Kp := FractionRing (A ⧸ p.1)
  let ι : (A ⧸ p.1) →+* Kp := algebraMap (A ⧸ p.1) Kp
  let W : Submodule K Kp := Submodule.span K (S.image ι : Set Kp)
  have hspan : ∀ y : A ⧸ p.1, ι y ∈ W := fun y ↦ by
    refine Submodule.span_induction
      (fun z hz ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem ι hz)))
      (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
      (fun r z _ hz ↦ ?_) (hS ▸ Submodule.mem_top : y ∈ Submodule.span O (S : Set (A ⧸ p.1)))
    rw [Algebra.smul_def, map_mul, show ι (algebraMap O (A ⧸ p.1) r) = algebraMap K Kp (algebraMap O K r) by
      rw [← IsScalarTower.algebraMap_apply O K Kp, ← IsScalarTower.algebraMap_apply O (A ⧸ p.1) Kp],
      ← Algebra.smul_def]
    exact W.smul_mem _ hz
  have hmulW : ∀ x₁ x₂ : Kp, x₁ ∈ W → x₂ ∈ W → x₁ * x₂ ∈ W := fun x₁ x₂ hx₁ hx₂ ↦ by
    refine Submodule.span_induction (fun z₁ hz₁ ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
      (fun r _ _ h1 ↦ by rw [smul_mul_assoc]; exact W.smul_mem r h1) hx₁
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₁) with ⟨s₁, _, rfl⟩
    refine Submodule.span_induction (fun z₂ hz₂ ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
      (fun r _ _ h1 ↦ by rw [mul_smul_comm]; exact W.smul_mem r h1) hx₂
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₂) with ⟨s₂, _, rfl⟩
    rw [← map_mul]; exact hspan (s₁ * s₂)
  refine Module.Finite.of_fg_top ⟨S.image ι, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ p.1) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hιb0 : ι b ≠ 0 := fun h0 ↦ hb0 (IsFractionRing.injective (A ⧸ p.1) Kp (h0.trans (map_zero ι).symm))
  obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := O) b
  have hbK_int : IsIntegral K (ι b) := by
    refine ⟨P.map (algebraMap O K), hP_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq O K Kp,
      IsScalarTower.algebraMap_eq O (A ⧸ p.1) Kp]
    change Polynomial.eval₂ (ι.comp (algebraMap O (A ⧸ p.1))) (ι b) P = 0
    rw [← Polynomial.hom_eval₂ P (algebraMap O (A ⧸ p.1)) ι b, hP_eval, map_zero]
  let Q := minpoly K (ι b)
  have hQ0 : Q.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hbK_int hιb0
  have hsplit : Q = Polynomial.C (Q.coeff 0) + Polynomial.X * Q.divX := by
    have := Polynomial.divX_mul_X_add Q; rw [mul_comm, add_comm] at this; exact this.symm
  have hmul : ι b * Polynomial.aeval (ι b) Q.divX = -(algebraMap K Kp (Q.coeff 0)) := by
    have h1 := congrArg (Polynomial.aeval (ι b)) hsplit
    rw [minpoly.aeval K (ι b), map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hinv_eq : (ι b)⁻¹ = (-(Q.coeff 0)⁻¹) • Polynomial.aeval (ι b) Q.divX := by
    rw [Algebra.smul_def, map_neg, map_inv₀]
    apply mul_left_cancel₀ hιb0
    rw [mul_inv_cancel₀ hιb0, mul_left_comm, hmul, mul_neg, neg_mul, neg_neg,
      inv_mul_cancel₀ (by simp [hQ0])]
  have hadj_le : ∀ z ∈ Algebra.adjoin K ({ι b} : Set Kp), z ∈ W := fun z hz ↦
    Algebra.adjoin_induction
      (fun y hy ↦ by rcases Set.mem_singleton_iff.mp hy with rfl; exact hspan b)
      (fun r ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact W.smul_mem r (by simpa using hspan 1))
      (fun _ _ _ _ h1 h2 ↦ W.add_mem h1 h2) (fun _ _ _ _ h1 h2 ↦ hmulW _ _ h1 h2) hz
  have hinvW : (ι b)⁻¹ ∈ W := by
    rw [hinv_eq]
    exact W.smul_mem _ (hadj_le _ (Polynomial.aeval_mem_adjoin_singleton K _))
  rw [div_eq_mul_inv]
  exact hmulW _ _ (hspan a) hinvW

/-- Canonical `O`-algebra isomorphism
`FractionRing A ≃ₐ[O] ∀ p : minimalPrimes A, FractionRing (A ⧸ p.1)`. -/
def minimalPrimes_fractionRingEquiv (O A : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [CommRing A] [IsReduced A] [Algebra O A] [Module.Finite O A] [Module.IsTorsionFree O A] :
    FractionRing A ≃ₐ[O]
      ∀ p : minimalPrimes A, letI : p.1.IsPrime := p.2.1.1; FractionRing (A ⧸ p.1) := by
  classical
  have : IsNoetherianRing A := IsNoetherianRing.of_finite O A
  letI : Fintype (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  let φ : A →ₐ[O] ∀ p : minimalPrimes A, letI : p.1.IsPrime := p.2.1.1; FractionRing (A ⧸ p.1) :=
    AlgHom.pi fun p ↦
      letI : p.1.IsPrime := p.2.1.1
      (IsScalarTower.toAlgHom O (A ⧸ p.1) (FractionRing (A ⧸ p.1))).comp (Ideal.Quotient.mkₐ O p.1)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    refine eq_zero_of_forall_mem_minimalPrimes fun p ↦ ?_
    let _ : p.1.IsPrime := p.2.1.1
    exact Ideal.Quotient.eq_zero_iff_mem.mp <|
      IsFractionRing.injective (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (by simpa [φ] using congrFun ha p)
  have hφ_unit : ∀ s : A⁰, IsUnit (φ s.1) := fun s ↦ by
    rw [Pi.isUnit_iff]
    intro p
    let _ : p.1.IsPrime := p.2.1.1
    refine isUnit_iff_ne_zero.mpr fun h0 ↦
      not_mem_minimalPrime_of_mem_nonZeroDivisors p s.2 <|
        Ideal.Quotient.eq_zero_iff_mem.mp <|
          IsFractionRing.injective (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (by simpa [φ] using h0)
  let Φ : FractionRing A →ₐ[O]
      ∀ p : minimalPrimes A, letI : p.1.IsPrime := p.2.1.1; FractionRing (A ⧸ p.1) :=
    IsLocalization.liftAlgHom (M := A⁰) (f := φ) hφ_unit
  have hΦ_alg : ∀ x : A, Φ (algebraMap A (FractionRing A) x) = φ x := fun x ↦
    IsLocalization.lift_eq (S := FractionRing A) hφ_unit x
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective A⁰ x
    dsimp only at hx ⊢
    have ha : φ a = 0 := by
      have h1 : Φ (IsLocalization.mk' (FractionRing A) a s) * φ s.1 = φ a := by
        rw [← hΦ_alg s.1, ← map_mul, IsLocalization.mk'_spec (FractionRing A) a s, hΦ_alg]
      rw [hx, zero_mul] at h1; exact h1.symm
    rw [hφ_inj (ha.trans (map_zero φ).symm), IsLocalization.mk'_zero]
  have hΦ_surj : Function.Surjective Φ := by
    intro x
    choose y hy_nmem hy_other using fun p : minimalPrimes A ↦ exists_separator_minimalPrime p
    have hcomp : ∀ p : minimalPrimes A, ∃ a b : A, b ∉ p.1 ∧
        letI : p.1.IsPrime := p.2.1.1
        x p = algebraMap (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (Ideal.Quotient.mk p.1 a) /
          algebraMap (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (Ideal.Quotient.mk p.1 b) := fun p ↦ by
      let _ : p.1.IsPrime := p.2.1.1
      obtain ⟨a', b', hb', hxp⟩ := IsFractionRing.div_surjective (A := A ⧸ p.1) (x p)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
      exact ⟨a, b, fun hbp ↦ nonZeroDivisors.ne_zero hb' (Ideal.Quotient.eq_zero_iff_mem.mpr hbp), hxp.symm⟩
    choose a b hb_nmem hx_eq using hcomp
    let denom : minimalPrimes A → A := fun p ↦ y p * b p + ∑ q ∈ Finset.univ.erase p, y q
    have hdenom_nzd : ∀ p, denom p ∈ A⁰ := fun p ↦ by
      rw [mem_nonZeroDivisors_iff]
      have hmul0 : ∀ z : A, denom p * z = 0 → z = 0 := fun z hz ↦
        eq_zero_of_forall_mem_minimalPrimes fun r ↦ by
          refine (r.2.1.1.mem_or_mem (hz.symm ▸ r.1.zero_mem : denom p * z ∈ r.1)).resolve_left fun hdp ↦ ?_
          by_cases hrp : r = p
          · subst hrp
            have hsum : ∑ q ∈ Finset.univ.erase r, y q ∈ r.1 :=
              Ideal.sum_mem _ fun q hq ↦ hy_other q r (Finset.ne_of_mem_erase hq).symm
            exact (r.2.1.1.mem_or_mem (by simpa [denom] using r.1.sub_mem hdp hsum)).elim (hy_nmem r) (hb_nmem r)
          · have h1 : y p * b p ∈ r.1 := r.1.mul_mem_right _ (hy_other p r hrp)
            have h2 : ∑ q ∈ (Finset.univ.erase p).erase r, y q ∈ r.1 :=
              Ideal.sum_mem _ fun q hq ↦ hy_other q r (Finset.ne_of_mem_erase hq).symm
            have hsplit : ∑ q ∈ Finset.univ.erase p, y q =
                y r + ∑ q ∈ (Finset.univ.erase p).erase r, y q :=
              (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrp, Finset.mem_univ _⟩)).symm
            exact hy_nmem r (by
              have : y r = denom p - y p * b p - ∑ q ∈ (Finset.univ.erase p).erase r, y q := by
                dsimp [denom]; rw [hsplit]; ring
              rw [this]; exact r.1.sub_mem (r.1.sub_mem hdp h1) h2)
      exact ⟨hmul0, fun z hz ↦ hmul0 z (mul_comm z (denom p) ▸ hz)⟩
    refine ⟨∑ p : minimalPrimes A, IsLocalization.mk' (FractionRing A) (y p * a p) ⟨denom p, hdenom_nzd p⟩, ?_⟩
    ext r
    let _ : r.1.IsPrime := r.2.1.1
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ p : minimalPrimes A,
        Φ (IsLocalization.mk' (FractionRing A) (y p * a p) ⟨denom p, hdenom_nzd p⟩) r =
          if p = r then x r else 0 := fun p ↦ by
      have hspec : Φ (IsLocalization.mk' (FractionRing A) (y p * a p) ⟨denom p, hdenom_nzd p⟩) *
          φ (denom p) = φ (y p * a p) := by
        rw [← hΦ_alg (denom p), ← map_mul,
          IsLocalization.mk'_spec (FractionRing A) (y p * a p) ⟨denom p, hdenom_nzd p⟩, hΦ_alg]
      have hspec_r := congrFun hspec r; simp only [Pi.mul_apply] at hspec_r
      have hφ_denom_ne : φ (denom p) r ≠ 0 := fun h0 ↦
        not_mem_minimalPrime_of_mem_nonZeroDivisors r (hdenom_nzd p) <|
          Ideal.Quotient.eq_zero_iff_mem.mp <|
            IsFractionRing.injective (A ⧸ r.1) (FractionRing (A ⧸ r.1)) (by simpa [φ] using h0)
      by_cases hpr : p = r
      · subst hpr; simp only [↓reduceIte]
        have hsum_zero : φ (∑ q ∈ Finset.univ.erase p, y q) p = 0 := by
          rw [map_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun q hq ↦ by
            change algebraMap (A ⧸ p.1) _ (Ideal.Quotient.mk p.1 (y q)) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hy_other q p (Finset.ne_of_mem_erase hq).symm), map_zero]
        have hden_eq : φ (denom p) p = φ (y p) p * φ (b p) p := by
          dsimp [denom]; rw [map_add, Pi.add_apply, hsum_zero, add_zero, map_mul, Pi.mul_apply]
        have hy_ne : φ (y p) p ≠ 0 := fun h0 ↦ hy_nmem p <|
          Ideal.Quotient.eq_zero_iff_mem.mp <|
            IsFractionRing.injective (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (by simpa [φ] using h0)
        have hb_ne : φ (b p) p ≠ 0 := fun h0 ↦ hb_nmem p <|
          Ideal.Quotient.eq_zero_iff_mem.mp <|
            IsFractionRing.injective (A ⧸ p.1) (FractionRing (A ⧸ p.1)) (by simpa [φ] using h0)
        rw [hden_eq, map_mul, Pi.mul_apply] at hspec_r
        rw [hx_eq p]
        change _ = φ (a p) p / φ (b p) p
        rw [eq_div_iff hb_ne]
        exact mul_left_cancel₀ hy_ne (by linear_combination hspec_r)
      · simp only [hpr, ↓reduceIte]
        have hy_zero : φ (y p * a p) r = 0 := by
          change algebraMap (A ⧸ r.1) _ (Ideal.Quotient.mk r.1 (y p * a p)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (r.1.mul_mem_right _ (hy_other p r (Ne.symm hpr))), map_zero]
        rw [hy_zero] at hspec_r; exact (mul_eq_zero.mp hspec_r).resolve_right hφ_denom_ne
    simp [hterm]
  exact AlgEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩

end MinimalPrimeSplitting

/-! ### Uniform DVR closure for a finite family of eigensystems -/

section UniformDVR

/-- Given a reduced finite `O`-torsion-free `O`-algebra `A` over a finite `ℤ_[ℓ]`-DVR `O`,
produces a single finite `O`-DVR `O'` (with `O ↪ O'`) and an injective family of `O`-algebra
homomorphisms `eig : Mbar → (A →ₐ[O] O')`. -/
theorem exists_uniform_dvr_eigensystems (ℓ : ℕ) [Fact ℓ.Prime] (O A : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [CommRing A] [IsReduced A] [Algebra O A] [Module.Finite O A] [Module.IsTorsionFree O A] :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (_ : Algebra O O') (_ : Module.Finite O O'),
      Function.Injective (algebraMap O O') ∧
      ∃ (Mbar : Type) (_ : Fintype Mbar) (eig : Mbar → (A →ₐ[O] O')),
        Function.Injective fun (a : A) (f : Mbar) ↦ eig f a := by
  classical
  have : IsNoetherianRing O := IsNoetherianRing.of_finite ℤ_[ℓ] O
  have : IsNoetherianRing A := IsNoetherianRing.of_finite O A
  have : Fintype (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  let K := FractionRing O
  let Kbar := AlgebraicClosure K
  have hlift : ∀ p : minimalPrimes A,
      ∃ ψ : A ⧸ p.1 →ₐ[O] Kbar, Function.Injective ψ ∧
        FiniteDimensional K (IntermediateField.adjoin K (Set.range ψ)) := fun p ↦ by
    let _ : p.1.IsPrime := p.2.1.1
    let _ : Algebra K (FractionRing (A ⧸ p.1)) := (fracToMinimalPrimeFrac O p).toAlgebra
    have : IsScalarTower O K (FractionRing (A ⧸ p.1)) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (fracToMinimalPrimeFrac_algebraMap O p r).symm
    have : FiniteDimensional K (FractionRing (A ⧸ p.1)) :=
      finiteDimensional_fractionRing_quot_minimalPrime O p
    let e : FractionRing (A ⧸ p.1) →ₐ[K] Kbar := IsAlgClosed.lift
    let ψ : A ⧸ p.1 →ₐ[O] Kbar :=
      (e.restrictScalars O).comp (IsScalarTower.toAlgHom O (A ⧸ p.1) (FractionRing (A ⧸ p.1)))
    have hle : IntermediateField.adjoin K (Set.range ψ) ≤ e.fieldRange :=
      IntermediateField.adjoin_le_iff.mpr fun _ ⟨x, hx⟩ ↦ ⟨algebraMap _ _ x, hx⟩
    have : FiniteDimensional K e.fieldRange := e.equivFieldRange.toLinearEquiv.finiteDimensional
    exact ⟨ψ, e.injective.comp (IsFractionRing.injective (A ⧸ p.1) _),
      FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion hle).injective⟩
  choose ψ hψ_inj hψ_fd using hlift
  let K' : IntermediateField K Kbar := ⨆ p : minimalPrimes A, IntermediateField.adjoin K (Set.range (ψ p))
  have : FiniteDimensional K K' := by
    have hfin_sup : ∀ s : Finset (minimalPrimes A),
        FiniteDimensional K (⨆ p ∈ s, IntermediateField.adjoin K (Set.range (ψ p)) : IntermediateField K Kbar) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [show (⨆ p ∈ (∅ : Finset (minimalPrimes A)), IntermediateField.adjoin K (Set.range (ψ p)) :
          IntermediateField K Kbar) = ⊥ by simp]
        exact (IntermediateField.botEquiv K Kbar).symm.toLinearEquiv.finiteDimensional
      | @insert p s _ ih =>
        rw [Finset.iSup_insert]; have := hψ_fd p; have := ih
        exact IntermediateField.finiteDimensional_sup _ _
    exact (by simp [K'] : (⨆ p ∈ (Finset.univ : Finset (minimalPrimes A)),
      IntermediateField.adjoin K (Set.range (ψ p)) : IntermediateField K Kbar) = K') ▸ hfin_sup Finset.univ
  let _ : Algebra O K' := ((algebraMap K K').comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K K' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O O K' := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hDVR, hfinO, hinjO, _⟩ := integralClosure_isDVR_and_finite ℓ O K'
  let O' := integralClosure O K'
  have hmemK' : ∀ (p : minimalPrimes A) (a : A), ψ p (Ideal.Quotient.mk p.1 a) ∈ K' := fun p a ↦
    (le_iSup (fun q : minimalPrimes A ↦ IntermediateField.adjoin K (Set.range (ψ q))) p)
      (IntermediateField.subset_adjoin K _ ⟨Ideal.Quotient.mk p.1 a, rfl⟩)
  let eig : minimalPrimes A → (A →ₐ[O] O') := fun p ↦
    let fK' : A →ₐ[O] K' :=
      { toFun := fun a ↦ ⟨ψ p (Ideal.Quotient.mk p.1 a), hmemK' p a⟩
        map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp)
        commutes' := fun r ↦ Subtype.ext (by
          change ψ p (Ideal.Quotient.mk p.1 (algebraMap O A r)) = algebraMap K Kbar (algebraMap O K r)
          rw [← Ideal.Quotient.mkₐ_eq_mk O p.1, AlgHom.commutes, AlgHom.commutes]
          exact IsScalarTower.algebraMap_apply O K Kbar r) }
    AlgHom.codRestrict fK' O' fun a ↦ (Algebra.IsIntegral.isIntegral (R := O) a).map fK'
  refine ⟨O', inferInstance, inferInstance, hDVR, inferInstance, hfinO, hinjO,
    minimalPrimes A, inferInstance, eig, fun a b hab ↦ sub_eq_zero.mp <|
      eq_zero_of_forall_mem_minimalPrimes fun p ↦ Ideal.Quotient.eq_zero_iff_mem.mp <| hψ_inj p <| by
        have hp : ψ p (Ideal.Quotient.mk p.1 a) = ψ p (Ideal.Quotient.mk p.1 b) :=
          congrArg (fun z : O' ↦ (z.1 : Kbar)) (congrFun hab p)
        rw [map_sub, map_sub, hp, sub_self, map_zero]⟩

end UniformDVR

end Lib.BrumerStark.Galois
