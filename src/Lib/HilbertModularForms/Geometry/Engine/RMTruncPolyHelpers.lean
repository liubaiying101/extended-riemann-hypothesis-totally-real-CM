module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section
open MvPolynomial
namespace Lib.HilbertModularForms.Geometry.Engine

/-- The truncated polynomial ring `k[X₁, …, X_g] / (X₁^p, …, X_g^p)`. -/
abbrev RMTruncPolyAux (k : Type) [Field k] (g p : ℕ) : Type :=
  MvPolynomial (Fin g) k ⧸
    Ideal.span (Set.range fun i : Fin g ↦ (MvPolynomial.X i : MvPolynomial (Fin g) k) ^ p)

/-- Augmentation `Xᵢ ↦ 0` on `RMTruncPolyAux k g p`. -/
def rmTruncPolyEvalZeroAux (k : Type) [Field k] (g p : ℕ) [Fact p.Prime] :
    RMTruncPolyAux k g p →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (fun _ : Fin g ↦ (0 : k))) fun a ha ↦ by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
    rintro _ ⟨j, rfl⟩
    simp [(Fact.out : p.Prime).ne_zero]


abbrev rmTruncIdeal (k : Type) [Field k] (g p : ℕ) : Ideal (MvPolynomial (Fin g) k) :=
  Ideal.span (Set.range fun i : Fin g ↦ (MvPolynomial.X i : MvPolynomial (Fin g) k) ^ p)

noncomputable def rmTruncPolyProj (k : Type) [Field k] (g p : ℕ)
    (q : MvPolynomial (Fin g) k) : MvPolynomial (Fin g) k :=
  ∑ m ∈ q.support.filter (fun m : Fin g →₀ ℕ ↦ ∀ i, m i < p),
    MvPolynomial.monomial m (q.coeff m)

lemma mk_rmTruncPolyProj {k : Type} [Field k] {g p : ℕ} (q : MvPolynomial (Fin g) k) :
    Ideal.Quotient.mk (rmTruncIdeal k g p) (rmTruncPolyProj k g p q) =
      Ideal.Quotient.mk (rmTruncIdeal k g p) q := by
  rw [eq_comm, Ideal.Quotient.eq]
  have hdiff : q - rmTruncPolyProj k g p q =
      ∑ m ∈ q.support.filter (fun m : Fin g →₀ ℕ ↦ ¬ ∀ i, m i < p),
        MvPolynomial.monomial m (q.coeff m) := by
    rw [sub_eq_iff_eq_add', eq_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).trans q.as_sum.symm
  rw [hdiff]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  obtain ⟨i, hi⟩ := not_forall.mp (Finset.mem_filter.mp hm).2
  have hmul : MvPolynomial.monomial m (q.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i p) (q.coeff m) *
        (MvPolynomial.X i : MvPolynomial (Fin g) k) ^ p := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (q.coeff m)) (Finsupp.ext fun j ↦ ?_)
    by_cases h : j = i
    · subst h; simp [Nat.sub_add_cancel (Nat.le_of_not_lt hi)]
    · simp [h]
  rw [hmul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma coeff_eq_zero_of_mem_rmTruncIdeal {k : Type} [Field k] {g p : ℕ}
    {h : MvPolynomial (Fin g) k} (hh : h ∈ rmTruncIdeal k g p)
    {m : Fin g →₀ ℕ} (hm : ∀ i, m i < p) : h.coeff m = 0 := by
  induction hh using Submodule.span_induction generalizing m with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    dsimp only; rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hjm
    · exact absurd (hjm ▸ hm j) (by simp)
    · rfl
  | zero => rfl
  | add _ _ _ _ hx hy => simp [hx hm, hy hm]
  | smul r a _ ha =>
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hle : x.2 ≤ m := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ le_add_self
    rw [ha fun i ↦ lt_of_le_of_lt (hle i) (hm i), mul_zero]

lemma coeff_rmTruncPolyProj {k : Type} [Field k] {g p : ℕ}
    (q : MvPolynomial (Fin g) k) (m : Fin g →₀ ℕ) :
    (rmTruncPolyProj k g p q).coeff m = if ∀ i, m i < p then q.coeff m else 0 := by
  rw [rmTruncPolyProj, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hm : ∀ i, m i < p
  · by_cases hq : q.coeff m = 0 <;> simp [hm, hq]
  · simp [hm]

lemma rmTruncPoly_basis {k : Type} [Field k] (g p : ℕ) [Fact p.Prime] :
    LinearIndependent k
      (fun a : Fin g → Fin p ↦
        ∏ i : Fin g, (Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.X i)) ^ (a i : ℕ)) ∧
    Submodule.span k (Set.range
      (fun a : Fin g → Fin p ↦
        ∏ i : Fin g, (Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.X i)) ^ (a i : ℕ))) = ⊤ := by
  let μ : (Fin g → Fin p) ↪ (Fin g →₀ ℕ) :=
    ⟨fun a ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (a i : ℕ)), fun a b h ↦ by
      ext i; exact congrArg (fun f : Fin g →₀ ℕ ↦ f i) h⟩
  have hprod (a : Fin g → Fin p) :
      (∏ i : Fin g, (Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.X i)) ^ (a i : ℕ)) =
        Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.monomial (μ a) 1) := by
    simp_rw [← Ideal.Quotient.mkₐ_eq_mk k (rmTruncIdeal k g p), ← map_pow, ← map_prod]
    congr 1; rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hmem : ∑ a : Fin g → Fin p, c a • MvPolynomial.monomial (μ a) (1 : k) ∈ rmTruncIdeal k g p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k (rmTruncIdeal k g p), map_sum]
      simp_rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, ← hprod]
      exact hc
    have hcoeff := coeff_eq_zero_of_mem_rmTruncIdeal hmem (m := μ b) fun i ↦ (b i).isLt
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, μ.injective.eq_iff] using hcoeff
  · refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
    induction f using Quotient.inductionOn with | _ q =>
    change Ideal.Quotient.mk (rmTruncIdeal k g p) q ∈ _
    rw [← mk_rmTruncPolyProj q, rmTruncPolyProj, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    let a : Fin g → Fin p := fun i ↦ ⟨m i, (Finset.mem_filter.mp hm).2 i⟩
    have hma : μ a = m := Finsupp.ext fun _ ↦ rfl
    have hsm : MvPolynomial.monomial m (q.coeff m) = q.coeff m • MvPolynomial.monomial (μ a) 1 := by
      rw [hma, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, ← Ideal.Quotient.mkₐ_eq_mk k (rmTruncIdeal k g p), map_smul,
      Ideal.Quotient.mkₐ_eq_mk, ← hprod a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem exists_rmTruncPolyAux_pderiv_derivation {k : Type} [Field k] {g p : ℕ}
    [Fact p.Prime] [CharP k p] (j : Fin g) :
    ∃ D : Derivation k (RMTruncPolyAux k g p) (RMTruncPolyAux k g p),
      ∀ q : MvPolynomial (Fin g) k,
        D (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (MvPolynomial.pderiv j q) := by
  let f₀ : MvPolynomial (Fin g) k →ₗ[k] RMTruncPolyAux k g p :=
    (Ideal.Quotient.mkₐ k (rmTruncIdeal k g p)).toLinearMap.comp (MvPolynomial.pderiv j).toLinearMap
  have hker : (rmTruncIdeal k g p).restrictScalars k ≤ LinearMap.ker f₀ := by
    intro x hx
    change Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.pderiv j x) = 0
    induction hx using Submodule.span_induction with
    | mem _ h => rcases h with ⟨i, rfl⟩; simp [CharP.cast_eq_zero]
    | zero => simp
    | add a b _ _ ha hb => simp [map_add, ha, hb]
    | smul r a ha₀ ha =>
      rw [smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha₀, ha, mul_zero, zero_mul, add_zero]
  let D_lin : RMTruncPolyAux k g p →ₗ[k] RMTruncPolyAux k g p :=
    Submodule.liftQ ((rmTruncIdeal k g p).restrictScalars k) f₀ hker
  have hmk (x : MvPolynomial (Fin g) k) :
      D_lin (Ideal.Quotient.mk (rmTruncIdeal k g p) x) =
        Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.pderiv j x) := rfl
  refine ⟨⟨D_lin, ?_, ?_⟩, fun q ↦ rfl⟩
  · change Ideal.Quotient.mk _ (MvPolynomial.pderiv j 1) = 0; simp
  · intro a b
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    change D_lin (Ideal.Quotient.mk (rmTruncIdeal k g p) a *
      Ideal.Quotient.mk (rmTruncIdeal k g p) b) =
      Ideal.Quotient.mk (rmTruncIdeal k g p) a •
        D_lin (Ideal.Quotient.mk (rmTruncIdeal k g p) b) +
      Ideal.Quotient.mk (rmTruncIdeal k g p) b •
        D_lin (Ideal.Quotient.mk (rmTruncIdeal k g p) a)
    rw [← map_mul (Ideal.Quotient.mk (rmTruncIdeal k g p)), hmk, hmk, hmk, Derivation.leibniz,
      map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul]

theorem rmTruncPolyAux_eq_zero_of_pderiv_eq_zero {k : Type} [Field k] {g p : ℕ}
    [Fact p.Prime] [CharP k p] (f : RMTruncPolyAux k g p)
    (h0 : rmTruncPolyEvalZeroAux k g p f = 0)
    (hd : ∀ j : Fin g,
      Ideal.Quotient.mk _ (MvPolynomial.pderiv j (Quotient.out f)) = (0 : RMTruncPolyAux k g p)) :
    f = 0 := by
  let q := rmTruncPolyProj k g p (Quotient.out f)
  have hq : Ideal.Quotient.mk (rmTruncIdeal k g p) q = f :=
    (mk_rmTruncPolyProj _).trans (Quotient.out_eq f)
  have hq0 : q.coeff 0 = 0 := by
    have h1 : rmTruncPolyEvalZeroAux k g p (Ideal.Quotient.mk (rmTruncIdeal k g p) q) = 0 := hq ▸ h0
    change MvPolynomial.aeval (fun _ : Fin g ↦ (0 : k)) q = 0 at h1
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_zero, MvPolynomial.constantCoeff_eq] using h1
  have hpderiv (j : Fin g) : MvPolynomial.pderiv j q ∈ rmTruncIdeal k g p := by
    obtain ⟨D, hD⟩ := exists_rmTruncPolyAux_pderiv_derivation (k := k) (g := g) (p := p) j
    have hDf : D (Ideal.Quotient.mk (rmTruncIdeal k g p) (Quotient.out f)) = D f :=
      congrArg D (Quotient.out_eq f)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hD q, hq, ← hDf, hD (Quotient.out f)]
    exact hd j
  have hq_zero : q = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hm : ∀ i, m i < p
    · by_cases hm0 : m = 0
      · exact hm0 ▸ hq0
      · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm0
        let m' := m - Finsupp.single j 1
        have hm'_lt : ∀ i, m' i < p := fun i ↦ lt_of_le_of_lt (Nat.sub_le _ _) (hm i)
        have hadd : m' + Finsupp.single j 1 = m := Finsupp.ext fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp [m', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
          · simp [m', hij]
        have hcd := coeff_eq_zero_of_mem_rmTruncIdeal (hpderiv j) hm'_lt
        rw [MvPolynomial.coeff_pderiv, hadd] at hcd
        have hm'_j : m' j + 1 = m j := by
          simpa using congrArg (fun u : Fin g →₀ ℕ ↦ u j) hadd
        rw [← Nat.cast_add_one, hm'_j] at hcd
        have hcast : ((m j : ℕ) : k) ≠ 0 := by
          rw [ne_eq, CharP.cast_eq_zero_iff k p]
          exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj) (hm j)
        exact (mul_eq_zero.mp hcd).resolve_right hcast
    · simp [q, coeff_rmTruncPolyProj, hm]
  rw [← hq, hq_zero, map_zero]

lemma rmTruncPoly_ker_pow_eq_zero {k : Type} [Field k] {g p : ℕ}
    [Fact p.Prime] [CharP k p] {f : RMTruncPolyAux k g p}
    (hf : rmTruncPolyEvalZeroAux k g p f = 0) : f ^ p = 0 := by
  have : Nontrivial (RMTruncPolyAux k g p) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) (by simpa using congrArg (rmTruncPolyEvalZeroAux k g p) h)⟩⟩
  have : CharP (RMTruncPolyAux k g p) p :=
    charP_of_injective_algebraMap (algebraMap k (RMTruncPolyAux k g p)).injective p
  have : ExpChar (RMTruncPolyAux k g p) p := ExpChar.prime Fact.out
  let J : Ideal (RMTruncPolyAux k g p) :=
    { carrier := {x : RMTruncPolyAux k g p | x ^ p = 0}
      zero_mem' := zero_pow (Fact.out : p.Prime).ne_zero
      add_mem' := fun {a b} ha hb ↦ by rw [Set.mem_ofPred_eq, add_pow_char, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by rw [Set.mem_ofPred_eq, smul_eq_mul, mul_pow, ha, mul_zero] }
  change f ∈ J
  induction f using Quotient.inductionOn with | _ q =>
  change rmTruncPolyEvalZeroAux k g p (Ideal.Quotient.mk (rmTruncIdeal k g p) q) = 0 at hf
  change MvPolynomial.aeval (fun _ : Fin g ↦ (0 : k)) q = 0 at hf
  have hq0 : q.coeff 0 = 0 := by
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_zero, MvPolynomial.constantCoeff_eq] using hf
  change Ideal.Quotient.mk (rmTruncIdeal k g p) q ∈ J
  rw [q.as_sum, map_sum]
  refine J.sum_mem fun m hm ↦ ?_
  have hm0 : m ≠ 0 := fun h ↦ by simp [h, hq0] at hm
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm0
  have hdiv : MvPolynomial.monomial m (q.coeff m) =
      MvPolynomial.X j * MvPolynomial.monomial (m - Finsupp.single j 1) (q.coeff m) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (q.coeff m)) (Finsupp.ext fun i ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp [Nat.add_sub_cancel' (Nat.pos_of_ne_zero hj)]
    · simp [hij]
  rw [hdiv, map_mul]
  refine J.mul_mem_right _ ?_
  change (Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.X j)) ^ p = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨j, rfl⟩

lemma rmTruncPoly_isLocalRing {k : Type} [Field k] (g p : ℕ)
    [Fact p.Prime] [CharP k p] : IsLocalRing (RMTruncPolyAux k g p) := by
  have : Nontrivial (RMTruncPolyAux k g p) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) (by simpa using congrArg (rmTruncPolyEvalZeroAux k g p) h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases ha : rmTruncPolyEvalZeroAux k g p a = 0
  · right; rw [sub_eq_add_neg]
    exact (IsNilpotent.neg ⟨p, rmTruncPoly_ker_pow_eq_zero ha⟩).isUnit_one_add
  · left
    let c := rmTruncPolyEvalZeroAux k g p a
    let u := ((IsUnit.mk0 c ha).map (algebraMap k (RMTruncPolyAux k g p))).unit
    have hnil : IsNilpotent ((u⁻¹ : (RMTruncPolyAux k g p)ˣ) * (a - algebraMap k _ c)) :=
      (Commute.all _ _).isNilpotent_mul_left ⟨p, rmTruncPoly_ker_pow_eq_zero (by
        rw [map_sub, AlgHom.commutes]; simp [c])⟩
    have hu : (u : RMTruncPolyAux k g p) = algebraMap k _ c := rfl
    have heq : a = (u : RMTruncPolyAux k g p) * (1 + ↑u⁻¹ * (a - algebraMap k _ c)) := by
      rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu]; ring
    rw [heq]
    exact u.isUnit.mul hnil.isUnit_one_add

lemma rmTruncPoly_pow_p {k : Type} [Field k] (g p : ℕ)
    [Fact p.Prime] [CharP k p] (x : RMTruncPolyAux k g p) :
    x ^ p = algebraMap k (RMTruncPolyAux k g p) ((rmTruncPolyEvalZeroAux k g p x) ^ p) := by
  have : Nontrivial (RMTruncPolyAux k g p) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) (by simpa using congrArg (rmTruncPolyEvalZeroAux k g p) h)⟩⟩
  have : CharP (RMTruncPolyAux k g p) p :=
    charP_of_injective_algebraMap (algebraMap k (RMTruncPolyAux k g p)).injective p
  have : ExpChar (RMTruncPolyAux k g p) p := ExpChar.prime Fact.out
  let c := rmTruncPolyEvalZeroAux k g p x
  have hxp : (x - algebraMap k _ c) ^ p = 0 :=
    rmTruncPoly_ker_pow_eq_zero (by rw [map_sub, AlgHom.commutes]; simp [c])
  conv_lhs => rw [← add_sub_cancel (algebraMap k _ c) x, add_pow_char, hxp, add_zero, ← map_pow]


end Lib.HilbertModularForms.Geometry.Engine
