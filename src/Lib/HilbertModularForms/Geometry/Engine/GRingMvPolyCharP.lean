module

public import TauCeti.RingTheory.RegularLocalRing.GRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.CharP.Frobenius.Localization
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.CofinalLimit
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.RegularLocalRing.Kunz

/-! # Char-`p` Polynomial Rings Are G-Rings via Kunz–Radu (`G3` Step 2)
Proves `IsGRing (MvPolynomial (Fin n) (ZMod p))` by Kunz–Radu and `TauCeti.IsRegularRing.of_flat_frobenius`. -/

@[expose] public section

noncomputable section
open IsLocalRing TauCeti TauCeti.Excellence
open scoped TensorProduct
namespace Lib.HilbertModularForms.Geometry.Engine

/-- Type wrapper equipping a ring `R` with a Frobenius-twisted `Algebra` instance. -/
@[ext] private structure Frob (R : Type*) (p : ℕ) where val : R

private def Frob.equiv (R : Type*) (p : ℕ) : Frob R p ≃ R := ⟨Frob.val, Frob.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance Frob.commRing (R : Type*) (p : ℕ) [CommRing R] : CommRing (Frob R p) := (Frob.equiv R p).commRing
private def Frob.ringEquiv (R : Type*) (p : ℕ) [CommRing R] : Frob R p ≃+* R := (Frob.equiv R p).ringEquiv

@[simp] private lemma Frob.val_one {R : Type*} {p : ℕ} [CommRing R] : (1 : Frob R p).val = 1 := rfl
@[simp] private lemma Frob.val_add {R : Type*} {p : ℕ} [CommRing R] (x y : Frob R p) : (x + y).val = x.val + y.val := rfl
@[simp] private lemma Frob.val_mul {R : Type*} {p : ℕ} [CommRing R] (x y : Frob R p) : (x * y).val = x.val * y.val := rfl
@[simp] private lemma Frob.ringEquiv_apply {R : Type*} {p : ℕ} [CommRing R] (x : Frob R p) : Frob.ringEquiv R p x = x.val := rfl
@[simp] private lemma Frob.ringEquiv_symm_apply {R : Type*} {p : ℕ} [CommRing R] (x : R) : (Frob.ringEquiv R p).symm x = Frob.mk x := rfl

@[instance_reducible]
private def frobAlgebra (R : Type*) (p : ℕ) [CommRing R] [ExpChar R p] : Algebra R (Frob R p) :=
  ((Frob.ringEquiv R p).symm.toRingHom.comp (frobenius R p)).toAlgebra

@[simp] private lemma frobAlgebra_smul_val {R : Type*} {p : ℕ} [CommRing R] [ExpChar R p]
    (r : R) (x : Frob R p) : letI := frobAlgebra R p; (r • x).val = frobenius R p r * x.val := rfl

private def frobBasisMonomial {n p : ℕ} [Fact p.Prime] (e : Fin n → Fin p) :
    MvPolynomial (Fin n) (ZMod p) :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (e i : ℕ)) 1

private lemma frobBasisMonomial_coeff_eq {n p : ℕ} [Fact p.Prime]
    (c : (Fin n → Fin p) → MvPolynomial (Fin n) (ZMod p)) (d : Fin n →₀ ℕ) (e' : Fin n → Fin p) :
    (∑ e : Fin n → Fin p,
        frobenius (MvPolynomial (Fin n) (ZMod p)) p (c e) * frobBasisMonomial e).coeff
      (p • d + Finsupp.equivFunOnFinite.symm fun i ↦ (e' i : ℕ)) = (c e').coeff d := by
  classical
  set r : (Fin n → Fin p) → (Fin n →₀ ℕ) := fun e ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (e i : ℕ)
  have hterm (e : Fin n → Fin p) :
      frobenius (MvPolynomial (Fin n) (ZMod p)) p (c e) * frobBasisMonomial e =
        ∑ k ∈ (c e).support, MvPolynomial.monomial (p • k + r e) ((c e).coeff k) := by
    conv_lhs => rw [(c e).as_sum]
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frobenius_def, MvPolynomial.monomial_pow, ZMod.pow_card, frobBasisMonomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  simp_rw [hterm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have huniq (e : Fin n → Fin p) (k : Fin n →₀ ℕ) : p • k + r e = p • d + r e' ↔ k = d ∧ e = e' := by
    refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    have hi (i : Fin n) : p * k i + (e i : ℕ) = p * d i + (e' i : ℕ) := by
      simpa [r] using congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
    have hpos : 0 < p := (Fact.out : p.Prime).pos
    refine ⟨Finsupp.ext fun i ↦ ?_, funext fun i ↦ Fin.ext ?_⟩
    · have h1 := Nat.div_eq_of_lt (e i).isLt; have h2 := Nat.div_eq_of_lt (e' i).isLt
      simpa [Nat.mul_add_div hpos, h1, h2] using congrArg (· / p) (hi i)
    · have h1 := Nat.mod_eq_of_lt (e i).isLt; have h2 := Nat.mod_eq_of_lt (e' i).isLt
      simpa [h1, h2] using congrArg (· % p) (hi i)
  rw [Finset.sum_eq_single e']
  · have h' (k : Fin n →₀ ℕ) : p • k + r e' = p • d + r e' ↔ k = d := by simpa using huniq e' k
    change (∑ k ∈ (c e').support, if p • k + r e' = p • d + r e' then (c e').coeff k else 0) = (c e').coeff d
    simp_rw [h']; by_cases hd : d ∈ (c e').support <;> simp [hd, MvPolynomial.notMem_support_iff.mp]
  · intro e _ hee; exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((huniq e k).mp h).2 hee
  · intro h; exact absurd (Finset.mem_univ e') h

private def mvPolyFrobLinearEquiv (n p : ℕ) [Fact p.Prime] :
    letI := frobAlgebra (MvPolynomial (Fin n) (ZMod p)) p
    ((Fin n → Fin p) → MvPolynomial (Fin n) (ZMod p)) ≃ₗ[MvPolynomial (Fin n) (ZMod p)]
      Frob (MvPolynomial (Fin n) (ZMod p)) p := by
  let P₀ := MvPolynomial (Fin n) (ZMod p); letI := frobAlgebra P₀ p
  let φ : ((Fin n → Fin p) → P₀) →ₗ[P₀] Frob P₀ p :=
    { toFun c := Frob.mk (∑ e, frobenius P₀ p (c e) * frobBasisMonomial e)
      map_add' _ _ := Frob.ext <| by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := Frob.ext <| by simp [map_mul, Finset.mul_sum, mul_assoc] }
  refine LinearEquiv.ofBijective φ ⟨fun c₁ c₂ h ↦ funext fun e ↦ MvPolynomial.ext _ _ fun d ↦ ?_, fun y ↦ ?_⟩
  · have hv := congrArg Frob.val h; have h₁ := frobBasisMonomial_coeff_eq c₁ d e
    dsimp [φ] at hv; rw [hv] at h₁; exact h₁.symm.trans (frobBasisMonomial_coeff_eq c₂ d e)
  · classical
    let qm (m : Fin n →₀ ℕ) := m.mapRange (· / p) (Nat.zero_div p)
    let em (m : Fin n →₀ ℕ) : Fin n → Fin p := fun i ↦ ⟨m i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
    refine ⟨fun e ↦ ∑ m ∈ y.val.support,
      if em m = e then MvPolynomial.monomial (qm m) (y.val.coeff m) else 0, Frob.ext ?_⟩
    have hsum (e : Fin n → Fin p) :
        frobenius P₀ p (∑ m ∈ y.val.support, if em m = e then
          MvPolynomial.monomial (qm m) (y.val.coeff m) else 0) * frobBasisMonomial e =
        ∑ m ∈ y.val.support, if em m = e then MvPolynomial.monomial m (y.val.coeff m) else 0 := by
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rw [frobenius_def, MvPolynomial.monomial_pow, ZMod.pow_card, frobBasisMonomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
        congr 2; exact Finsupp.ext fun i ↦ by simpa [qm, em, ← hm] using Nat.div_add_mod (m i) p
      · simp
    simp_rw [φ, LinearMap.coe_mk, AddHom.coe_mk, hsum]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact y.val.as_sum.symm

private lemma mvPolyFrobLinearEquiv_val {n p : ℕ} [Fact p.Prime]
    (c : (Fin n → Fin p) → MvPolynomial (Fin n) (ZMod p)) :
    (mvPolyFrobLinearEquiv n p c).val =
      ∑ e, frobenius (MvPolynomial (Fin n) (ZMod p)) p (c e) * frobBasisMonomial e := rfl

private def localizationFrobLinearEquiv (n p : ℕ) [Fact p.Prime]
    (q : Ideal (MvPolynomial (Fin n) (ZMod p))) [q.IsPrime] :
    letI := frobAlgebra (Localization.AtPrime q) p
    ((Fin n → Fin p) → Localization.AtPrime q) ≃ₗ[Localization.AtPrime q]
      Frob (Localization.AtPrime q) p := by
  let P₀ := MvPolynomial (Fin n) (ZMod p); let A₀ := Localization.AtPrime q
  letI := frobAlgebra A₀ p; let φP := mvPolyFrobLinearEquiv n p
  let φ : ((Fin n → Fin p) → A₀) →ₗ[A₀] Frob A₀ p :=
    { toFun c := Frob.mk (∑ e, frobenius A₀ p (c e) * algebraMap P₀ A₀ (frobBasisMonomial e))
      map_add' _ _ := Frob.ext <| by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := Frob.ext <| by simp [map_mul, Finset.mul_sum, mul_assoc] }
  refine LinearEquiv.ofBijective φ ⟨fun c₁ c₂ h ↦ ?_, fun y ↦ ?_⟩
  · have hsub : ∑ e, frobenius A₀ p (c₁ e - c₂ e) * algebraMap P₀ A₀ (frobBasisMonomial e) = 0 := by
      have hv := congrArg Frob.val h; dsimp [φ] at hv
      simpa only [map_sub, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hv
    classical
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset q.primeCompl (Finset.univ.image fun e ↦ c₁ e - c₂ e)
    choose a ha using fun e ↦ hs (c₁ e - c₂ e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    have h0 : algebraMap P₀ A₀ (∑ e, frobenius P₀ p (a e) * frobBasisMonomial e) = 0 := by
      have := congrArg (· * frobenius A₀ p (algebraMap P₀ A₀ s)) hsub
      rw [zero_mul, Finset.sum_mul] at this; rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_mul, (algebraMap P₀ A₀).map_frobenius p (a e), ha e, Algebra.smul_def, map_mul]; ring
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl A₀ _).mp h0
    have ht0 : ∑ e, frobenius P₀ p ((t : P₀) * a e) * frobBasisMonomial e = 0 := by
      have := congrArg ((t : P₀) ^ (p - 1) * ·) ht
      rw [mul_zero, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos, Finset.mul_sum] at this
      rw [← this]; exact Finset.sum_congr rfl fun e _ ↦ by rw [map_mul, frobenius_def, mul_assoc]
    have hzero : φP (fun e ↦ (t : P₀) * a e) = 0 := Frob.ext ((mvPolyFrobLinearEquiv_val _).trans ht0)
    ext e
    have h1 : algebraMap P₀ A₀ (a e) = 0 := (IsLocalization.map_units A₀ t).mul_right_eq_zero.mp <| by
      rw [← map_mul, congrFun (φP.map_eq_zero_iff.mp hzero) e, Pi.zero_apply, map_zero]
    rw [← sub_eq_zero]
    exact (IsLocalization.map_units A₀ s).mul_right_eq_zero.mp (by rw [← Algebra.smul_def, ← ha e, h1])
  · obtain ⟨⟨num, s⟩, hys⟩ := IsLocalization.mk'_surjective q.primeCompl y.val; dsimp only at hys
    obtain ⟨a, ha⟩ := φP.surjective (Frob.mk (num * (s : P₀) ^ (p - 1)))
    have ha' : ∑ e, frobenius P₀ p (a e) * frobBasisMonomial e = num * (s : P₀) ^ (p - 1) :=
      (mvPolyFrobLinearEquiv_val a).symm.trans (congrArg Frob.val ha)
    refine ⟨fun e ↦ IsLocalization.mk' A₀ (a e) s, Frob.ext ?_⟩
    have hs (e) : frobenius A₀ p (IsLocalization.mk' A₀ (a e) s) =
        IsLocalization.mk' A₀ 1 (s ^ p) * algebraMap P₀ A₀ (frobenius P₀ p (a e)) := by
      rw [frobenius_def, ← IsLocalization.mk'_pow, frobenius_def, mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one]
    dsimp [φ]; simp_rw [hs, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum]; rw [ha', ← hys, mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one]
    refine IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap P₀ A₀) ?_)
    simp only [SubmonoidClass.coe_pow]; rw [mul_comm num, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos, mul_comm]

private lemma mem_pow_smul_top_frob_iff {A₀ : Type*} [CommRing A₀] (p : ℕ) [ExpChar A₀ p]
    (I : Ideal A₀) (n : ℕ) (x : Frob A₀ p) :
    let := frobAlgebra A₀ p
    x ∈ (I ^ n • ⊤ : Submodule A₀ (Frob A₀ p)) ↔
      x.val ∈ ((I.map (frobenius A₀ p)) ^ n • ⊤ : Submodule A₀ A₀) := by
  let := frobAlgebra A₀ p; rw [smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
  refine ⟨fun hx ↦ Submodule.smul_induction_on hx
      (fun r hr _ _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)) (fun _ _ ↦ add_mem),
    fun hx ↦ ?_⟩
  have hsmul (r c : A₀) (y : Frob A₀ p) : Frob.mk (c * (r • y).val) = r • Frob.mk (c * y.val) :=
    Frob.ext (by erw [frobAlgebra_smul_val (p := p), frobAlgebra_smul_val (p := p)]; ring)
  have hmul (z) (hz : z ∈ (I ^ n • ⊤ : Submodule A₀ (Frob A₀ p))) (c : A₀) :
      Frob.mk (c * z.val) ∈ (I ^ n • ⊤ : Submodule A₀ (Frob A₀ p)) :=
    Submodule.smul_induction_on hz
      (fun r hr y _ ↦ hsmul r c y ▸ Submodule.smul_mem_smul hr Submodule.mem_top)
      (fun a b ha hb ↦ (Frob.ext (by simp [mul_add]) :
        Frob.mk (c * (a + b).val) = Frob.mk (c * a.val) + Frob.mk (c * b.val)) ▸ add_mem ha hb)
  have hgen (r : A₀) : Frob.mk (frobenius A₀ p r) = r • (1 : Frob A₀ p) :=
    Frob.ext (by erw [frobAlgebra_smul_val (p := p), Frob.val_one, mul_one])
  change Frob.mk x.val ∈ _; rw [Ideal.map] at hx
  exact Submodule.span_induction (fun y ⟨r, hr, hry⟩ ↦ hry ▸ hgen r ▸
      Submodule.smul_mem_smul hr Submodule.mem_top) (Submodule.zero_mem _)
    (fun a b _ _ ha hb ↦ (Frob.ext rfl : Frob.mk (a + b) = Frob.mk a + Frob.mk b) ▸ add_mem ha hb)
    (fun c y _ hy ↦ hmul (Frob.mk y) hy c) hx

private def frobQuotTo {A₀ : Type*} [CommRing A₀] (p : ℕ) [ExpChar A₀ p] (I : Ideal A₀) (m : ℕ) :
    letI := frobAlgebra A₀ p
    (Frob A₀ p ⧸ (I ^ m • ⊤ : Submodule A₀ (Frob A₀ p))) →
      (A₀ ⧸ ((I.map (frobenius A₀ p)) ^ m • ⊤ : Submodule A₀ A₀)) :=
  letI := frobAlgebra A₀ p
  fun z ↦ Quotient.liftOn' z (fun a ↦ Submodule.Quotient.mk a.val) fun a b hab ↦ by
    rw [Submodule.quotientRel_def] at hab; rw [Submodule.Quotient.eq]
    exact (mem_pow_smul_top_frob_iff p I m (a - b)).mp hab

private def adicCompletionFrobAddEquiv {A₀ : Type*} [CommRing A₀] (p : ℕ) [ExpChar A₀ p]
    (I : Ideal A₀) :
    letI := frobAlgebra A₀ p
    AdicCompletion I (Frob A₀ p) ≃+ AdicCompletion (I.map (frobenius A₀ p)) A₀ := by
  letI := frobAlgebra A₀ p; let J := I.map (frobenius A₀ p)
  let qInv (m : ℕ) (z : A₀ ⧸ (J ^ m • ⊤ : Submodule A₀ A₀)) :
      Frob A₀ p ⧸ (I ^ m • ⊤ : Submodule A₀ (Frob A₀ p)) :=
    Quotient.liftOn' z (fun a ↦ Submodule.Quotient.mk (Frob.mk a)) fun a b hab ↦ by
      rw [Submodule.quotientRel_def] at hab; rw [Submodule.Quotient.eq]
      exact (mem_pow_smul_top_frob_iff p I m (Frob.mk a - Frob.mk b)).mpr hab
  refine
    { toFun x := ⟨fun m ↦ frobQuotTo p I m (x.val m), fun {m k} hmk ↦ by
        have h := x.property hmk; obtain ⟨a, ha⟩ := Quotient.exists_rep (x.val k)
        dsimp only at *; rw [← ha] at h ⊢; rw [← h]; rfl⟩
      invFun y := ⟨fun m ↦ qInv m (y.val m), fun {m k} hmk ↦ by
        have h := y.property hmk; obtain ⟨a, ha⟩ := Quotient.exists_rep (y.val k)
        dsimp only at *; rw [← ha] at h ⊢; rw [← h]; rfl⟩
      left_inv x := AdicCompletion.ext fun m ↦ by
        obtain ⟨a, ha⟩ := Quotient.exists_rep (x.val m); dsimp only [frobQuotTo, qInv]
        rw [← ha]; exact (Submodule.Quotient.mk''_eq_mk a).symm
      right_inv y := AdicCompletion.ext fun m ↦ by
        obtain ⟨a, ha⟩ := Quotient.exists_rep (y.val m); dsimp only [frobQuotTo, qInv]
        rw [← ha]; exact (Submodule.Quotient.mk''_eq_mk a).symm
      map_add' x y := AdicCompletion.ext fun m ↦ by
        change frobQuotTo p I m ((x + y).val m) = frobQuotTo p I m (x.val m) + frobQuotTo p I m (y.val m)
        rw [AdicCompletion.val_add_apply]
        exact Quotient.inductionOn₂' (x.val m) (y.val m) fun _ _ ↦ rfl }

@[instance_reducible]
private def frobCompletionAlgebra (A₀ : Type*) [CommRing A₀] (p : ℕ) (I : Ideal A₀) :
    Algebra (Frob A₀ p) (AdicCompletion I A₀) :=
  ((algebraMap A₀ (AdicCompletion I A₀)).comp (Frob.ringEquiv A₀ p).toRingHom).toAlgebra

private def frobTensorCompletionEquiv (n p : ℕ) [Fact p.Prime]
    (q : Ideal (MvPolynomial (Fin n) (ZMod p))) [q.IsPrime] :
    letI := frobAlgebra (Localization.AtPrime q) p
    letI := frobCompletionAlgebra (Localization.AtPrime q) p (maximalIdeal (Localization.AtPrime q))
    Frob (Localization.AtPrime q) p ⊗[Localization.AtPrime q]
      AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) ≃ₐ[
        Frob (Localization.AtPrime q) p]
      AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) := by
  let A₀ := Localization.AtPrime q; letI := frobAlgebra A₀ p
  let 𝔪₀ := maximalIdeal A₀; let Â₀ := AdicCompletion 𝔪₀ A₀
  have : IsNoetherianRing A₀ := IsLocalization.isNoetherianRing q.primeCompl A₀ inferInstance
  have : ExpChar Â₀ p := AdicCompletion.expChar (I := 𝔪₀) p
  letI := frobCompletionAlgebra A₀ p 𝔪₀
  letI : Algebra A₀ (Frob Â₀ p) :=
    ((Frob.ringEquiv Â₀ p).symm.toRingHom.comp ((frobenius Â₀ p).comp (algebraMap A₀ Â₀))).toAlgebra
  letI : Algebra (Frob A₀ p) (Frob Â₀ p) :=
    ((Frob.ringEquiv Â₀ p).symm.toRingHom.comp (algebraMap (Frob A₀ p) Â₀)).toAlgebra
  haveI : IsScalarTower A₀ (Frob A₀ p) (Frob Â₀ p) :=
    .of_algebraMap_eq fun a ↦ Frob.ext ((algebraMap A₀ Â₀).map_frobenius p a).symm
  let f₁ : Frob A₀ p →ₐ[Frob A₀ p] Frob Â₀ p := Algebra.ofId _ _
  let f₂ : Â₀ →ₐ[A₀] Frob Â₀ p :=
    { toRingHom := (Frob.ringEquiv Â₀ p).symm.toRingHom.comp (frobenius Â₀ p), commutes' _ := rfl }
  let Φ : Frob A₀ p ⊗[A₀] Â₀ →ₐ[Frob A₀ p] Â₀ :=
    (AlgEquiv.ofRingEquiv (f := Frob.ringEquiv Â₀ p) fun _ ↦ rfl).toAlgHom.comp
      (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _)
  have : Module.Finite A₀ (Frob A₀ p) := .equiv (localizationFrobLinearEquiv n p q)
  let 𝔧₀ := 𝔪₀.map (frobenius A₀ p)
  have h𝔧𝔪 : ∃ k : ℕ, 𝔧₀ ^ k ≤ 𝔪₀ := ⟨1, by rw [pow_one, Ideal.map_le_iff_le_comap]; exact fun x hx ↦ 𝔪₀.pow_mem_of_mem hx p (Fact.out : p.Prime).pos⟩
  have h𝔪𝔧 : ∃ k : ℕ, 𝔪₀ ^ k ≤ 𝔧₀ := Ideal.exists_pow_le_of_le_radical_of_fg
    (fun x hx ↦ ⟨p, by rw [← frobenius_def]; exact Ideal.mem_map_of_mem _ hx⟩) (IsNoetherian.noetherian 𝔪₀)
  let Ψ := (Algebra.TensorProduct.comm A₀ (Frob A₀ p) Â₀).toLinearEquiv.trans
    ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian 𝔪₀ (Frob A₀ p)).restrictScalars A₀)
  let Θ := adicCompletionFrobAddEquiv p 𝔪₀
  let E := AdicCompletion.equivOfPowLe h𝔧𝔪 h𝔪𝔧
  have hcomp (z : Frob A₀ p ⊗[A₀] Â₀) : E (Θ (Ψ z)) = Φ z := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
    | tmul a b =>
      conv_rhs => rw [← E.apply_symm_apply (Φ (a ⊗ₜ b))]
      refine congrArg E (AdicCompletion.ext_evalₐ fun m ↦ ?_)
      obtain ⟨k, hk⟩ := Ideal.exists_pow_le_pow h𝔪𝔧 m
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ 𝔪₀ (max k m) b)
      have hrm : AdicCompletion.evalₐ 𝔪₀ m b = AdicCompletion.evalₐ 𝔪₀ m (AdicCompletion.of 𝔪₀ A₀ r) := by
        rw [AdicCompletion.evalₐ_of, ← AdicCompletion.factor_evalₐ (le_max_right k m) b, ← hr, Ideal.Quotient.factor_mk]
      have hrk : AdicCompletion.evalₐ 𝔪₀ k b = Ideal.Quotient.mk (𝔪₀ ^ k) r := by
        rw [← AdicCompletion.factor_evalₐ (le_max_left k m) b, ← hr, Ideal.Quotient.factor_mk]
      have hof : Θ (AdicCompletion.of 𝔪₀ A₀ r • AdicCompletion.of 𝔪₀ (Frob A₀ p) a) =
          AdicCompletion.of 𝔧₀ A₀ (frobenius A₀ p r * a.val) := by
        rw [show AdicCompletion.of 𝔪₀ A₀ r • AdicCompletion.of 𝔪₀ (Frob A₀ p) a = AdicCompletion.of 𝔪₀ (Frob A₀ p) (r • a) from by
          change algebraMap A₀ Â₀ r • AdicCompletion.of 𝔪₀ (Frob A₀ p) a = _; rw [algebraMap_smul, ← map_smul]]
        exact AdicCompletion.ext fun _ ↦ rfl
      have hval : (Θ (Ψ (a ⊗ₜ b))).val m = (AdicCompletion.of 𝔧₀ A₀ (frobenius A₀ p r * a.val)).val m := by
        have hΘ (w) : (Θ w).val m = frobQuotTo p 𝔪₀ m (w.val m) := rfl
        rw [show Ψ (a ⊗ₜ b) = b • AdicCompletion.of 𝔪₀ (Frob A₀ p) a from rfl, hΘ,
          AdicCompletion.smul_eval, AdicCompletion.val_smul_eq_evalₐ_smul, hrm,
          ← AdicCompletion.val_smul_eq_evalₐ_smul, ← AdicCompletion.smul_eval, ← hΘ, hof]
      have hlhs : AdicCompletion.evalₐ 𝔧₀ m (Θ (Ψ (a ⊗ₜ b))) = Ideal.Quotient.mk (𝔧₀ ^ m) (frobenius A₀ p r * a.val) := by
        rw [← AdicCompletion.evalₐ_of (I := 𝔧₀) m _, ← AdicCompletion.factor_eval_eq_evalₐ 𝔧₀ _ (le_of_eq (Ideal.mul_top _)),
          ← AdicCompletion.factor_eval_eq_evalₐ 𝔧₀ _ (le_of_eq (Ideal.mul_top _)), AdicCompletion.coe_eval]; dsimp only; rw [hval]
      have hΦ : Φ (a ⊗ₜ b) = algebraMap A₀ Â₀ a.val * b ^ p := by
        change Frob.ringEquiv Â₀ p (Algebra.TensorProduct.lift f₁ f₂ (fun _ _ ↦ Commute.all _ _) (a ⊗ₜ b)) = _
        erw [Algebra.TensorProduct.lift_tmul]; simp [f₁, f₂, frobenius_def]; rfl
      have hrhs : AdicCompletion.evalₐ 𝔧₀ m (E.symm (Φ (a ⊗ₜ b))) = Ideal.Quotient.mk (𝔧₀ ^ m) (frobenius A₀ p r * a.val) := by
        rw [hΦ, AdicCompletion.equivOfPowLe_symm, AdicCompletion.equivOfPowLe_apply,
          AdicCompletion.evalₐ_ofPowLe, map_mul, map_pow, AdicCompletion.algebraMap_apply,
          AdicCompletion.toQuotient_of, AdicCompletion.toQuotient_eq 𝔪₀ _ hk, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hrk, Ideal.Quotient.factor_mk,
          ← map_pow, ← map_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_comm a.val, frobenius_def]
      exact hlhs.trans hrhs.symm
  refine AlgEquiv.ofBijective Φ ⟨fun x y hxy ↦
    Ψ.injective (Θ.injective (E.injective ((hcomp x).trans (hxy.trans (hcomp y).symm)))), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := Ψ.surjective (Θ.symm (E.symm y))
  exact ⟨x, by rw [← hcomp x, hx, AddEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]⟩

private lemma frobTensorCompletionEquiv_tmul (n p : ℕ) [Fact p.Prime]
    (q : Ideal (MvPolynomial (Fin n) (ZMod p))) [q.IsPrime]
    (a : Frob (Localization.AtPrime q) p)
    (b : AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) :
    letI := frobAlgebra (Localization.AtPrime q) p
    letI := frobCompletionAlgebra (Localization.AtPrime q) p (maximalIdeal (Localization.AtPrime q))
    frobTensorCompletionEquiv n p q (a ⊗ₜ b) = algebraMap (Localization.AtPrime q) _ a.val * b ^ p := by
  have : ExpChar (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) p :=
    AdicCompletion.expChar (I := maximalIdeal (Localization.AtPrime q)) p
  rw [← frobenius_def]; rfl

private lemma isNoetherianRing_tensor_of_finite (k L B : Type*) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [CommRing B] [Algebra k B] [IsNoetherianRing B] : IsNoetherianRing (L ⊗[k] B) :=
  have : IsNoetherianRing (B ⊗[k] L) := isNoetherianRing_iff.mpr (isNoetherian_of_tower B inferInstance)
  isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm k B L).toRingEquiv

/-- Every formal fiber of `Localization.AtPrime q` for `MvPolynomial (Fin n) (ZMod p)` is geometrically regular. -/
theorem geometricallyRegular_fiber_adicCompletion_mvPolynomial_zmod (n p : ℕ) [Fact p.Prime]
    (q : Ideal (MvPolynomial (Fin n) (ZMod p))) [q.IsPrime]
    (P : Ideal (Localization.AtPrime q)) [P.IsPrime] :
    GeometricallyRegular P.ResidueField
      (P.Fiber (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) := by
  let A₀ := Localization.AtPrime q; let 𝔪₀ := maximalIdeal A₀; let Â₀ := AdicCompletion 𝔪₀ A₀
  have : IsNoetherianRing A₀ := IsLocalization.isNoetherianRing q.primeCompl A₀ inferInstance
  have : IsNoetherianRing Â₀ := Ideal.isNoetherianRing_adicCompletion 𝔪₀
  have hfibNoeth : IsNoetherianRing (P.Fiber Â₀) := by
    let : Algebra Â₀ (P.Fiber Â₀) := Algebra.TensorProduct.rightAlgebra
    have : IsNoetherianRing (Localization (Algebra.algebraMapSubmonoid Â₀ P.primeCompl)) :=
      IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid Â₀ P.primeCompl) _ inferInstance
    exact isNoetherianRing_of_ringEquiv _ (Ideal.Fiber.algEquivAux₁ P).symm.toRingEquiv
  refine ⟨hfibNoeth, fun L _ _ _ _ ↦ ?_⟩
  let : Algebra A₀ L := ((algebraMap P.ResidueField L).comp (algebraMap A₀ P.ResidueField)).toAlgebra
  have : IsScalarTower A₀ P.ResidueField L := .of_algebraMap_eq fun _ ↦ rfl
  let eFib := Algebra.TensorProduct.cancelBaseChange A₀ P.ResidueField L L Â₀
  have : IsNoetherianRing (L ⊗[A₀] Â₀) :=
    have := isNoetherianRing_tensor_of_finite P.ResidueField L (P.Fiber Â₀)
    isNoetherianRing_of_ringEquiv _ eFib.toRingEquiv
  suffices IsRegularRing (L ⊗[A₀] Â₀) from IsRegularRing.of_ringEquiv eFib.symm.toRingEquiv
  by_cases hsub : Subsingleton (L ⊗[A₀] Â₀)
  · exact isRegularRing_iff.mpr fun J hJ ↦ absurd (Subsingleton.elim J ⊤) hJ.ne_top
  have : Nontrivial (L ⊗[A₀] Â₀) := not_subsingleton_iff_nontrivial.mp hsub
  have : CharP P.ResidueField p := charP_of_ringHom_of_prime (algebraMap A₀ P.ResidueField) p
  have : CharP L p := charP_of_ringHom_of_prime (algebraMap P.ResidueField L) p
  have : CharP (L ⊗[A₀] Â₀) p := charP_of_ringHom_of_prime (algebraMap L (L ⊗[A₀] Â₀)) p
  let := frobAlgebra A₀ p; let := frobCompletionAlgebra A₀ p 𝔪₀
  let : Algebra A₀ (Frob L p) :=
    ((Frob.ringEquiv L p).symm.toRingHom.comp ((frobenius L p).comp (algebraMap A₀ L))).toAlgebra
  let : Algebra (Frob A₀ p) (Frob L p) :=
    ((Frob.ringEquiv L p).symm.toRingHom.comp ((algebraMap A₀ L).comp (Frob.ringEquiv A₀ p).toRingHom)).toAlgebra
  have : IsScalarTower A₀ (Frob A₀ p) (Frob L p) := .of_algebraMap_eq fun a ↦ Frob.ext ((algebraMap A₀ L).map_frobenius p a).symm
  let fL : L →ₐ[A₀] Frob L p := { toRingHom := (Frob.ringEquiv L p).symm.toRingHom.comp (frobenius L p), commutes' _ := rfl }
  let m₁ := Algebra.TensorProduct.map fL (AlgHom.id A₀ Â₀)
  let m₂ := (Algebra.TensorProduct.cancelBaseChange A₀ (Frob A₀ p) (Frob L p) (Frob L p) Â₀).symm
  let m₃ := Algebra.TensorProduct.congr (AlgEquiv.refl : Frob L p ≃ₐ[Frob A₀ p] Frob L p) (frobTensorCompletionEquiv n p q)
  let m₄ : Frob L p ⊗[Frob A₀ p] Â₀ →+* L ⊗[A₀] Â₀ := Algebra.TensorProduct.mapRingHom
    (Frob.ringEquiv A₀ p).toRingHom (Frob.ringEquiv L p).toRingHom (RingHom.id Â₀) (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl)
  let m₄Inv : L ⊗[A₀] Â₀ →+* Frob L p ⊗[Frob A₀ p] Â₀ := Algebra.TensorProduct.mapRingHom
    (Frob.ringEquiv A₀ p).symm.toRingHom (Frob.ringEquiv L p).symm.toRingHom (RingHom.id Â₀) (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl)
  have hm₄ : Function.Bijective m₄ :=
    ⟨Function.LeftInverse.injective (f := m₄) (g := m₄Inv) fun x ↦ by
        induction x using TensorProduct.inductionOn <;> simp_all [map_add, m₄, m₄Inv],
      Function.RightInverse.surjective (f := m₄) (g := m₄Inv) fun x ↦ by
        induction x using TensorProduct.inductionOn <;> simp_all [map_add, m₄, m₄Inv]⟩
  have hm₃ (x : Frob L p) (y) : m₃ (x ⊗ₜ[Frob A₀ p] y) = x ⊗ₜ[Frob A₀ p] frobTensorCompletionEquiv n p q y := rfl
  have hfrob : frobenius (L ⊗[A₀] Â₀) p =
      m₄.comp ((m₃.toRingEquiv.toRingHom.comp m₂.toRingEquiv.toRingHom).comp m₁.toRingHom) := by
    apply Algebra.TensorProduct.ringHom_ext
    · ext l; change (l ⊗ₜ[A₀] (1 : Â₀)) ^ p = m₄ (m₃ (m₂ (m₁ (l ⊗ₜ[A₀] 1))))
      rw [Algebra.TensorProduct.tmul_pow, one_pow, show m₁ (l ⊗ₜ[A₀] 1) = fL l ⊗ₜ[A₀] 1 from rfl,
        show m₂ (fL l ⊗ₜ[A₀] 1) = fL l ⊗ₜ[Frob A₀ p] (1 ⊗ₜ[A₀] 1) from rfl, hm₃, frobTensorCompletionEquiv_tmul,
        Frob.val_one, map_one, one_pow, mul_one, Algebra.TensorProduct.mapRingHom_tmul]; rfl
    · ext b; change ((1 : L) ⊗ₜ[A₀] b) ^ p = m₄ (m₃ (m₂ (m₁ (1 ⊗ₜ[A₀] b))))
      rw [Algebra.TensorProduct.tmul_pow, one_pow, show m₁ (1 ⊗ₜ[A₀] b) = 1 ⊗ₜ[A₀] b from
          by simp [m₁, fL, frobenius_def]; rfl,
        show m₂ (1 ⊗ₜ[A₀] b) = 1 ⊗ₜ[Frob A₀ p] (1 ⊗ₜ[A₀] b) from rfl, hm₃, frobTensorCompletionEquiv_tmul,
        Frob.val_one, map_one, one_mul, Algebra.TensorProduct.mapRingHom_tmul]; rfl
  have hm₁Flat : m₁.Flat := RingHom.Flat.tensorProductMap
    (RingHom.Flat.of_isField (Field.toIsField L) fL.toRingHom) (RingHom.Flat.id Â₀)
  exact TauCeti.IsRegularRing.of_flat_frobenius p (hfrob ▸ hm₁Flat.comp
    ((RingHom.Flat.of_bijective (f := m₂.toRingEquiv.toRingHom) m₂.bijective).comp
      ((RingHom.Flat.of_bijective (f := m₃.toRingEquiv.toRingHom) m₃.bijective).comp (RingHom.Flat.of_bijective hm₄))))

/-- `MvPolynomial (Fin n) (ZMod p)` is a G-ring for every prime `p` and `n : ℕ`. -/
theorem isGRing_mvPolynomial_zmod (n p : ℕ) [Fact p.Prime] :
    IsGRing (MvPolynomial (Fin n) (ZMod p)) :=
  isGRing_iff.mpr ⟨inferInstance, fun q _ P _ ↦
    geometricallyRegular_fiber_adicCompletion_mvPolynomial_zmod n p q P⟩

end Lib.HilbertModularForms.Geometry.Engine
