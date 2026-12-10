module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
import Lib.General.LinearAlgebra.Eigenvalues
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Linear-algebraic eigensystem transfer from signed trace identities

Given commuting endomorphism families
`(A, A')` and commuting operators `(B, B')` on finite-dimensional `ℂ`-vector spaces `(V, V')`
satisfying `Tr(B · ∏ A_i | V) = Tr(B' · ∏ A'_i | V')` for all finite words `L`, extracts equality
of traces of `(B, B')` on the simultaneous generalized `θ`-eigenspaces and, when `B² = A i₀` has
eigenvalue `μ² ≠ 0` and `-μ` is absent on `V`, produces a nonzero joint eigenvector on `V'` with
exact `(B' ↦ +μ, A' i ↦ θ i)`.
-/

@[expose] public section
noncomputable section

open Module Submodule LinearMap

namespace Lib.HilbertGalois

variable {V V' I : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']

private lemma exists_finite_sep_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (p : I → Submodule ℂ W) :
    ∃ S : Finset I, (⨅ i : I, p i) = ⨅ i ∈ S, p i := by
  classical
  let P (n : ℕ) : Prop := ∃ S : Finset I, finrank ℂ ↥(⨅ i ∈ S, p i) = n
  have hP : ∃ n, P n := ⟨finrank ℂ ↥(⨅ i ∈ (∅ : Finset I), p i), ∅, rfl⟩
  obtain ⟨S, hS⟩ := Nat.find_spec hP
  refine ⟨S, le_antisymm (le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le p i) (le_iInf fun j ↦ ?_)⟩
  have hle : (⨅ i ∈ insert j S, p i) ≤ ⨅ i ∈ S, p i :=
    le_iInf fun i ↦ le_iInf fun hi ↦ iInf_le_of_le i (iInf_le _ (Finset.mem_insert_of_mem hi))
  have heq : (⨅ i ∈ insert j S, p i) = ⨅ i ∈ S, p i := by
    by_contra hne
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    rw [hS] at hlt; exact Nat.find_min hP hlt ⟨insert j S, rfl⟩
  exact heq.symm.le.trans (iInf_le_of_le j (iInf_le _ (Finset.mem_insert_self j S)))

/-- A finite subset `S : Finset I` suffices to cut out the simultaneous generalized `θ`-eigenspace
of commuting families `A, A'` on finite-dimensional `ℂ`-vector spaces `V, V'`. -/
theorem exists_finite_sep_commuting (A : I → End ℂ V) (A' : I → End ℂ V') (θ : I → ℂ) :
    ∃ S : Finset I,
      (⨅ i : I, End.maxGenEigenspace (A i) (θ i)) =
        (⨅ i ∈ S, End.maxGenEigenspace (A i) (θ i)) ∧
      (⨅ i : I, End.maxGenEigenspace (A' i) (θ i)) =
        (⨅ i ∈ S, End.maxGenEigenspace (A' i) (θ i)) := by
  classical
  obtain ⟨S₁, hS₁⟩ := exists_finite_sep_one fun i ↦ End.maxGenEigenspace (A i) (θ i)
  obtain ⟨S₂, hS₂⟩ := exists_finite_sep_one fun i ↦ End.maxGenEigenspace (A' i) (θ i)
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩ <;> refine le_antisymm (le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le _ i) ?_
  · exact (le_iInf fun i ↦ le_iInf fun hi ↦
      iInf_le_of_le i (iInf_le _ (Finset.mem_union_left S₂ hi))).trans hS₁.symm.le
  · exact (le_iInf fun i ↦ le_iInf fun hi ↦
      iInf_le_of_le i (iInf_le _ (Finset.mem_union_right S₁ hi))).trans hS₂.symm.le

section Lagrange
open Polynomial

private lemma lagrange_poly_gen {W : Type*} [AddCommGroup W] [Module ℂ W] (T : End ℂ W)
    {g h u v : Polynomial ℂ} {c : ℂ} {k : ℕ} (hh : g = (X - C c) ^ k * h)
    (hcop_base : IsCoprime (X - C c) h) (huv : u * (X - C c) ^ k + v * h = 1) (hT : aeval T g = 0) :
    (∀ w : W, aeval T (v * h) w ∈ End.maxGenEigenspace T c) ∧
    (∀ w ∈ End.maxGenEigenspace T c, aeval T (v * h) w = w) := by
  have h_one_sub : 1 - v * h = u * (X - C c) ^ k := by linear_combination -huv
  have hX (n : ℕ) : (T - c • (1 : End ℂ W)) ^ n = aeval T ((X - C c) ^ n) := by
    simp [Algebra.algebraMap_eq_smul_one]
  refine ⟨fun w ↦ (End.mem_maxGenEigenspace T c _).2 ⟨k, ?_⟩, fun w hw ↦ ?_⟩
  · rw [hX, ← mul_apply_eq_comp, ← map_mul, show (X - C c) ^ k * (v * h) = v * g by rw [hh]; ring,
      map_mul, hT, mul_zero, LinearMap.zero_apply]
  obtain ⟨N, hN⟩ := (End.mem_maxGenEigenspace T c w).1 hw
  obtain ⟨a, b, hab⟩ := (hcop_base.pow_left : IsCoprime ((X - C c) ^ N) h)
  have hk_w : ((T - c • (1 : End ℂ W)) ^ k) w = 0 := by
    rw [hX k, show (X - C c) ^ k = a * (X - C c) ^ k * (X - C c) ^ N + b * g by
      calc (X - C c) ^ k = (a * (X - C c) ^ N + b * h) * (X - C c) ^ k := by rw [hab, one_mul]
        _ = a * (X - C c) ^ k * (X - C c) ^ N + b * g := by rw [hh]; ring]
    simp [hT, ← hX N, hN]
  exact (sub_eq_zero.1 (by
    rw [show w - aeval T (v * h) w = aeval T (1 - v * h) w by simp, h_one_sub, map_mul,
      mul_apply_eq_comp, ← hX k, hk_w, map_zero])).symm

private lemma exists_lagrange_poly (T₁ : End ℂ V) (T₂ : End ℂ V') (c : ℂ) :
    ∃ p : Polynomial ℂ, (∀ v : V, aeval T₁ p v ∈ End.maxGenEigenspace T₁ c) ∧
      (∀ v ∈ End.maxGenEigenspace T₁ c, aeval T₁ p v = v) ∧
      (∀ v' : V', aeval T₂ p v' ∈ End.maxGenEigenspace T₂ c) ∧
      (∀ v' ∈ End.maxGenEigenspace T₂ c, aeval T₂ p v' = v') := by
  let g := minpoly ℂ T₁ * minpoly ℂ T₂
  have hg_ne : g ≠ 0 := mul_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T₁))
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T₂))
  obtain ⟨h, hh, hndvd⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg_ne c
  have hcop_base : IsCoprime (X - C c) h := by
    have hne0 : h.eval c ≠ 0 := fun hr ↦ hndvd (dvd_iff_isRoot.2 hr)
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (show (h - C (h.eval c)).IsRoot c by simp)
    refine ⟨-(C (h.eval c)⁻¹ * q), C (h.eval c)⁻¹, ?_⟩
    calc -(C (h.eval c)⁻¹ * q) * (X - C c) + C (h.eval c)⁻¹ * h
        = C (h.eval c)⁻¹ * (h - (X - C c) * q) := by ring
      _ = 1 := by
        rw [show h - (X - C c) * q = C (h.eval c) by rw [← hq]; ring,
          ← map_mul, inv_mul_cancel₀ hne0, map_one]
  obtain ⟨u, v, huv⟩ := (hcop_base.pow_left : IsCoprime ((X - C c) ^ g.rootMultiplicity c) h)
  have hg₁ : aeval T₁ g = 0 := by simp [g, minpoly.aeval]
  have hg₂ : aeval T₂ g = 0 := by simp [g, minpoly.aeval]
  exact ⟨v * h, (lagrange_poly_gen T₁ hh hcop_base huv hg₁).1, (lagrange_poly_gen T₁ hh hcop_base huv hg₁).2,
    (lagrange_poly_gen T₂ hh hcop_base huv hg₂).1, (lagrange_poly_gen T₂ hh hcop_base huv hg₂).2⟩

end Lagrange

private lemma commute_aeval_left {R : Type*} [Ring R] [Algebra ℂ R] {x y : R} (h : Commute x y)
    (p : Polynomial ℂ) : Commute (Polynomial.aeval x p) y := by
  induction p using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C]; exact Algebra.commutes c y
  | add p q hp hq => simpa using hp.add_left hq
  | monomial n a hn => simpa [pow_succ, ← mul_assoc] using hn.mul_left h

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
private lemma trace_mul_poly_eq {A : I → End ℂ V} {A' : I → End ℂ V'} (p : Polynomial ℂ) (i : I)
    (C : End ℂ V) (C' : End ℂ V') (hC : ∀ L : List I, LinearMap.trace ℂ V (C * (L.map A).prod) =
      LinearMap.trace ℂ V' (C' * (L.map A').prod)) :
    ∀ L : List I, LinearMap.trace ℂ V (C * Polynomial.aeval (A i) p * (L.map A).prod) =
      LinearMap.trace ℂ V' (C' * Polynomial.aeval (A' i) p * (L.map A').prod) := by
  induction p using Polynomial.induction_on generalizing C C' with
  | C a => intro L; simp [Algebra.algebraMap_eq_smul_one, hC L]
  | add p q hp hq => intro L; simp only [map_add, mul_add, add_mul, hp C C' hC L, hq C C' hC L]
  | monomial n a hn => intro L; simpa [pow_succ, mul_assoc] using hn C C' hC (i :: L)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
private lemma trace_mul_list_aeval_eq {A : I → End ℂ V} {A' : I → End ℂ V'}
    (p : I → Polynomial ℂ) :
    ∀ (l : List I) (C : End ℂ V) (C' : End ℂ V'),
      (∀ L : List I, LinearMap.trace ℂ V (C * (L.map A).prod) =
        LinearMap.trace ℂ V' (C' * (L.map A').prod)) →
      LinearMap.trace ℂ V (C * (l.map fun i ↦ Polynomial.aeval (A i) (p i)).prod) =
        LinearMap.trace ℂ V' (C' * (l.map fun i ↦ Polynomial.aeval (A' i) (p i)).prod)
  | [], C, C', hC => by simpa using hC []
  | i :: l, C, C', hC => by
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact trace_mul_list_aeval_eq p l (C * Polynomial.aeval (A i) (p i))
      (C' * Polynomial.aeval (A' i) (p i)) (trace_mul_poly_eq (p i) i C C' hC)

private lemma list_prod_mem_factor {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : I → End ℂ W) (hf : ∀ i j : I, Commute (f i) (f j)) :
    ∀ (l : List I) {j : I}, j ∈ l → ∃ g : End ℂ W, (l.map f).prod = f j * g
  | [], _, hj => by simp at hj
  | i :: l, j, hj => by
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact ⟨(l.map f).prod, by simp⟩
    · obtain ⟨g, hg⟩ := list_prod_mem_factor f hf l hj
      exact ⟨f i * g, by simp only [List.map_cons, List.prod_cons, hg, ← mul_assoc]; rw [(hf i j).eq]⟩

private lemma list_prod_aeval_apply_eq_self {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : I → End ℂ W) (p : I → Polynomial ℂ) (θ : I → ℂ)
    (hp_id : ∀ i, ∀ v ∈ End.maxGenEigenspace (F i) (θ i), Polynomial.aeval (F i) (p i) v = v)
    {v : W} (hv : v ∈ ⨅ i : I, End.maxGenEigenspace (F i) (θ i)) :
    ∀ m : List I, (m.map fun i ↦ Polynomial.aeval (F i) (p i)).prod v = v
  | [] => by simp
  | i :: m => by
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      list_prod_aeval_apply_eq_self F p θ hp_id hv m]
    exact hp_id i v ((Submodule.mem_iInf _).1 hv i)

private lemma list_prod_aeval_mem_iInf {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : I → End ℂ W) (hF : ∀ i j : I, Commute (F i) (F j)) (p : I → Polynomial ℂ) (θ : I → ℂ)
    {S : Finset I} (hS : (⨅ i : I, End.maxGenEigenspace (F i) (θ i)) =
      ⨅ i ∈ S, End.maxGenEigenspace (F i) (θ i))
    (hp_mem : ∀ i (v : W), Polynomial.aeval (F i) (p i) v ∈ End.maxGenEigenspace (F i) (θ i))
    (v : W) :
    (S.toList.map fun i ↦ Polynomial.aeval (F i) (p i)).prod v ∈
      ⨅ i : I, End.maxGenEigenspace (F i) (θ i) := by
  rw [hS]
  refine (Submodule.mem_iInf _).2 fun j ↦ (Submodule.mem_iInf _).2 fun hj ↦ ?_
  obtain ⟨g, hg⟩ := list_prod_mem_factor (fun i ↦ Polynomial.aeval (F i) (p i))
    (fun i j ↦ (commute_aeval_left (commute_aeval_left (hF i j) (p i)).symm (p j)).symm)
    S.toList (Finset.mem_toList.2 hj)
  rw [hg, mul_apply_eq_comp]; exact hp_mem j (g v)

private lemma trace_restrict_eq {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (U : Submodule ℂ W) (f : End ℂ W) (hf : ∀ v : W, f v ∈ U) :
    LinearMap.trace ℂ U (f.restrict fun v _ ↦ hf v) = LinearMap.trace ℂ W f :=
  (LinearMap.trace_comp_comm' (f.codRestrict U hf) U.subtype).symm

/-- If `Tr(B · ∏_{i ∈ L} A i | V) = Tr(B' · ∏_{i ∈ L} A' i | V')` for every finite word `L`, then
the traces of `B` and `B'` restricted to the simultaneous generalized `θ`-eigenspaces coincide. -/
theorem trace_jointGenEigenspace_eq_of_trace_word_eq
    {A : I → End ℂ V} {A' : I → End ℂ V'} {B : End ℂ V} {B' : End ℂ V'}
    (hA : ∀ i j : I, Commute (A i) (A j))
    (hA' : ∀ i j : I, Commute (A' i) (A' j))
    (hBA : ∀ i : I, Commute B (A i))
    (hBA' : ∀ i : I, Commute B' (A' i))
    (θ : I → ℂ)
    (h_tr : ∀ L : List I,
      LinearMap.trace ℂ V (B * (L.map A).prod) = LinearMap.trace ℂ V' (B' * (L.map A').prod))
    (hV : ∀ v ∈ ⨅ i : I, End.maxGenEigenspace (A i) (θ i),
      B v ∈ ⨅ i : I, End.maxGenEigenspace (A i) (θ i))
    (hV' : ∀ v' ∈ ⨅ i : I, End.maxGenEigenspace (A' i) (θ i),
      B' v' ∈ ⨅ i : I, End.maxGenEigenspace (A' i) (θ i)) :
    LinearMap.trace ℂ (↥(⨅ i : I, End.maxGenEigenspace (A i) (θ i))) (B.restrict hV) =
      LinearMap.trace ℂ (↥(⨅ i : I, End.maxGenEigenspace (A' i) (θ i))) (B'.restrict hV') := by
  classical
  have _ := hBA
  have _ := hBA'
  obtain ⟨S, hS, hS'⟩ := exists_finite_sep_commuting A A' θ
  choose p hp_mem hp_id hp_mem' hp_id' using fun i : I ↦ exists_lagrange_poly (A i) (A' i) (θ i)
  let l := S.toList
  let P : End ℂ V := (l.map fun i ↦ Polynomial.aeval (A i) (p i)).prod
  let P' : End ℂ V' := (l.map fun i ↦ Polynomial.aeval (A' i) (p i)).prod
  have hBP_mem : ∀ v : V, (B * P) v ∈ ⨅ i : I, End.maxGenEigenspace (A i) (θ i) :=
    fun v ↦ hV (P v) (list_prod_aeval_mem_iInf A hA p θ hS hp_mem v)
  have hBP'_mem : ∀ v' : V', (B' * P') v' ∈ ⨅ i : I, End.maxGenEigenspace (A' i) (θ i) :=
    fun v' ↦ hV' (P' v') (list_prod_aeval_mem_iInf A' hA' p θ hS' hp_mem' v')
  have hBP_res : (B * P).restrict (fun v _ ↦ hBP_mem v) = B.restrict hV :=
    LinearMap.ext fun v ↦ Subtype.ext (by simp [P, list_prod_aeval_apply_eq_self A p θ hp_id v.2 l])
  have hBP'_res : (B' * P').restrict (fun v' _ ↦ hBP'_mem v') = B'.restrict hV' :=
    LinearMap.ext fun v' ↦
      Subtype.ext (by simp [P', list_prod_aeval_apply_eq_self A' p θ hp_id' v'.2 l])
  rw [← hBP_res, ← hBP'_res, trace_restrict_eq _ (B * P) hBP_mem,
    trace_restrict_eq _ (B' * P') hBP'_mem]
  exact trace_mul_list_aeval_eq p l B B' h_tr

private lemma trace_restrict_maxGenEigenspace {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (f : End ℂ U) (c : ℂ)
    (hp : ∀ x ∈ End.maxGenEigenspace f c, f x ∈ End.maxGenEigenspace f c) :
    LinearMap.trace ℂ ↥(End.maxGenEigenspace f c) (f.restrict hp) =
      c * finrank ℂ ↥(End.maxGenEigenspace f c) := by
  let b := Module.finBasis ℂ ↥(End.maxGenEigenspace f c)
  choose N hN using fun i ↦ (End.mem_maxGenEigenspace (f.restrict hp) c (b i)).1
    ((End.genEigenspace_restrict f _ ⊤ c hp).ge (b i).2)
  have hnil : IsNilpotent (f.restrict hp - c • 1) := ⟨Finset.univ.sup N,
    b.ext fun i ↦ by rw [← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i)), pow_add,
      mul_apply_eq_comp, hN i, map_zero, LinearMap.zero_apply]⟩
  exact sub_eq_zero.1 (by simpa using isNilpotent_trace_of_isNilpotent hnil)

private lemma trace_eq_mu_mul_finrank_diff {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (f : End ℂ U) {μ : ℂ} (hμ : μ ≠ 0)
    (hf : ∀ x : U, ∃ N : ℕ, ((f ^ 2 - μ ^ 2 • (1 : End ℂ U)) ^ N) x = 0) :
    LinearMap.trace ℂ U f =
      μ * ((finrank ℂ ↥(End.maxGenEigenspace f μ) : ℂ) -
        (finrank ℂ ↥(End.maxGenEigenspace f (-μ)) : ℂ)) := by
  let p := End.maxGenEigenspace f μ
  let q := End.maxGenEigenspace f (-μ)
  have hne : μ ≠ -μ := fun h ↦ hμ ((mul_eq_zero.1 (by linear_combination h : 2 * μ = 0)).resolve_left
    two_ne_zero)
  have hcompl : IsCompl p q := by
    refine ⟨End.disjoint_genEigenspace f hne ⊤ ⊤, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
    obtain ⟨N, hN⟩ := hf x
    have hcop : IsCoprime (Polynomial.X - Polynomial.C μ) (Polynomial.X - Polynomial.C (-μ)) :=
      ⟨-Polynomial.C (2 * μ)⁻¹, Polynomial.C (2 * μ)⁻¹, by
        calc (-Polynomial.C (2 * μ)⁻¹) * (Polynomial.X - Polynomial.C μ) +
              Polynomial.C (2 * μ)⁻¹ * (Polynomial.X - Polynomial.C (-μ))
            = Polynomial.C (2 * μ)⁻¹ * Polynomial.C (2 * μ) := by
              simp only [map_neg, map_mul, map_ofNat]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ), map_one]⟩
    obtain ⟨a, b, hab⟩ := (hcop.pow_left.pow_right :
      IsCoprime ((Polynomial.X - Polynomial.C μ) ^ N) ((Polynomial.X - Polynomial.C (-μ)) ^ N))
    let p₁ := (Polynomial.X - Polynomial.C μ) ^ N
    let p₂ := (Polynomial.X - Polynomial.C (-μ)) ^ N
    have h_factor : Polynomial.aeval f (p₁ * p₂) x = 0 := by
      rw [show p₁ * p₂ = (Polynomial.X ^ 2 - Polynomial.C (μ ^ 2)) ^ N by
        dsimp [p₁, p₂]; rw [← mul_pow]; congr 1; simp only [map_neg, map_pow]; ring]
      simpa [Algebra.algebraMap_eq_smul_one, smul_pow] using hN
    have hmem (s : ℂ) (r q₁ q₂ : Polynomial ℂ) (hq : q₁ = (Polynomial.X - Polynomial.C s) ^ N)
        (hprod : q₁ * (r * q₂) = r * (p₁ * p₂)) :
        Polynomial.aeval f (r * q₂) x ∈ End.maxGenEigenspace f s :=
      (End.mem_maxGenEigenspace f s _).2 ⟨N, by
        rw [show (f - s • (1 : End ℂ U)) ^ N = Polynomial.aeval f q₁ by
          rw [hq]; simp [Algebra.algebraMap_eq_smul_one],
          ← mul_apply_eq_comp, ← map_mul, hprod, map_mul, mul_apply_eq_comp, h_factor, map_zero]⟩
    exact Submodule.mem_sup.2 ⟨_, hmem μ b p₁ p₂ rfl (by ring), _, hmem (-μ) a p₂ p₁ rfl (by ring),
      by rw [← LinearMap.add_apply, ← map_add, add_comm (b * p₂) (a * p₁), hab, map_one]; rfl⟩
  have hp : ∀ x ∈ p, f x ∈ p := fun _ hx ↦ End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx
  have hq : ∀ x ∈ q, f x ∈ q := fun _ hx ↦
    End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) (-μ) hx
  let e := p.prodEquivOfIsCompl q hcompl
  have hconj : e.symm.conj f = (f.restrict hp).prodMap (f.restrict hq) :=
    LinearMap.ext fun z ↦ e.injective (by
      change e (e.symm (f (e z))) = _
      rw [e.apply_symm_apply]
      simp [e, Submodule.coe_prodEquivOfIsCompl'])
  rw [← LinearMap.trace_conj' f e.symm, hconj, LinearMap.trace_prodMap',
    trace_restrict_maxGenEigenspace f μ hp, trace_restrict_maxGenEigenspace f (-μ) hq]
  ring

private lemma exists_joint_eigenvector_of_subspace
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {F : I → End ℂ W} {G : End ℂ W} (hF : ∀ i j : I, Commute (F i) (F j))
    (hGF : ∀ i : I, Commute G (F i)) (θ : I → ℂ) (c : ℂ) {S : Submodule ℂ W}
    (hS_ne : S ≠ ⊥) (hSF : ∀ i, S ≤ End.maxGenEigenspace (F i) (θ i))
    (hSG : S ≤ End.maxGenEigenspace G c)
    (hS : ∀ m : I ⊕ Unit, ∀ x ∈ S, Sum.elim F (fun _ ↦ G) m x ∈ S) :
    ∃ v : W, v ≠ 0 ∧ G v = c • v ∧ ∀ i : I, F i v = θ i • v := by
  let φ : I ⊕ Unit → End ℂ W := Sum.elim F fun _ ↦ G
  have h_comm : ∀ m n : I ⊕ Unit, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x) := by
    rintro (i | ⟨⟩) (j | ⟨⟩) x _
    exacts [LinearMap.congr_fun (hF i j).eq x, LinearMap.congr_fun (hGF i).symm.eq x,
      LinearMap.congr_fun (hGF j).eq x, rfl]
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hS_ne
  obtain ⟨χ, -, x, hxS, hx_ne, hχ⟩ := New.exists_eigenvector_of_commute φ hS h_comm (U := ⊥) bot_ne_top
  have heig : ∀ (T : End ℂ W) (μ₁ μ₂ : ℂ), x ∈ End.maxGenEigenspace T μ₁ → T x = μ₂ • x →
      T x = μ₁ • x := fun T μ₁ μ₂ h1 h2 ↦ by
    have hμ : μ₂ = μ₁ := by_contra fun hne ↦ hx_ne (Submodule.disjoint_def.1
      (End.disjoint_genEigenspace T hne ⊤ ⊤) x
      (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 h2)) h1)
    rwa [← hμ]
  exact ⟨x, hx_ne, heig G c (χ (.inr ())) (hSG hxS) (hχ (.inr ())),
    fun i ↦ heig (F i) (θ i) (χ (.inl i)) (hSF i hxS) (hχ (.inl i))⟩

private lemma exists_joint_eigenvector_of_inf_maxGenEigenspace_ne_bot
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {F : I → End ℂ W} {G : End ℂ W} (hF : ∀ i j : I, Commute (F i) (F j))
    (hGF : ∀ i : I, Commute G (F i)) (θ : I → ℂ) (c : ℂ)
    (h_ne : (⨅ i : I, End.maxGenEigenspace (F i) (θ i)) ⊓ End.maxGenEigenspace G c ≠ ⊥) :
    ∃ v : W, v ≠ 0 ∧ G v = c • v ∧ ∀ i : I, F i v = θ i • v :=
  exists_joint_eigenvector_of_subspace hF hGF θ c h_ne
    (fun i _ hx ↦ (Submodule.mem_iInf _).1 hx.1 i) (fun _ hx ↦ hx.2) (by
      rintro (i | ⟨⟩) x ⟨hxF, hxG⟩
      exacts [⟨New.apply_mem_iInf_maxGenEigenspace_of_commute (hF i) θ x hxF,
        End.mapsTo_maxGenEigenspace_of_comm (hGF i) c hxG⟩,
        ⟨New.apply_mem_iInf_maxGenEigenspace_of_commute hGF θ x hxF,
        End.mapsTo_maxGenEigenspace_of_comm (Commute.refl G) c hxG⟩])

private lemma restrict_sq_sub_nil {W : Type*} [AddCommGroup W] [Module ℂ W]
    {U : Submodule ℂ W} (G : End ℂ W) (hU : ∀ v ∈ U, G v ∈ U) (μ : ℂ)
    (h_mem : ∀ x : U, (x : W) ∈ End.maxGenEigenspace (G ^ 2) (μ ^ 2)) :
    ∀ x : U, ∃ N : ℕ, (((G.restrict hU) ^ 2 - μ ^ 2 • (1 : End ℂ U)) ^ N) x = 0 := fun x ↦ by
  have hU2 : ∀ v ∈ U, (G ^ 2) v ∈ U := fun v hv ↦ hU _ (hU v hv)
  have hsq : (G.restrict hU) ^ 2 = (G ^ 2).restrict hU2 :=
    LinearMap.ext fun y ↦ Subtype.ext (by simp [sq, mul_apply_eq_comp])
  exact (End.mem_maxGenEigenspace ((G.restrict hU) ^ 2) (μ ^ 2) x).1
    (hsq ▸ (End.genEigenspace_restrict (G ^ 2) U ⊤ (μ ^ 2) hU2).ge (h_mem x))

private lemma inf_maxGenEigenspace_ne_bot_of_finrank_pos {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {U : Submodule ℂ W} {G : End ℂ W} (hU : ∀ v ∈ U, G v ∈ U) {c : ℂ}
    (hpos : 0 < finrank ℂ ↥(End.maxGenEigenspace (G.restrict hU) c)) :
    U ⊓ End.maxGenEigenspace G c ≠ ⊥ := by
  have : Nontrivial ↥(End.maxGenEigenspace (G.restrict hU) c) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨⟨v, hvU⟩, hv_eig⟩, hv_ne⟩ := exists_ne (0 : ↥(End.maxGenEigenspace (G.restrict hU) c))
  exact fun hbot ↦ hv_ne (Subtype.ext (Subtype.ext (by
    simpa using (hbot ▸ ⟨hvU, (End.genEigenspace_restrict G U ⊤ c hU).le hv_eig⟩ :
      v ∈ (⊥ : Submodule ℂ W)))))

/-- **Signed eigensystem transfer**: if `B² = A i₀` and `B'² = A' i₀` have generalized eigenvalue
`μ²` (`μ ≠ 0`), `Tr(B · ∏ A_i | V) = Tr(B' · ∏ A'_i | V')` for all words, `V` has a nonzero
joint eigenvector for `(B ↦ +μ, A ↦ θ)`, and `V` has NO nonzero joint eigenvector for
`(B ↦ -μ, A ↦ θ)`, then `V'` has a nonzero joint eigenvector for `(B' ↦ +μ, A' ↦ θ)`. -/
theorem exists_joint_eigenvector_of_signed_trace_eq
    {A : I → End ℂ V} {A' : I → End ℂ V'} {B : End ℂ V} {B' : End ℂ V'}
    (hA : ∀ i j : I, Commute (A i) (A j))
    (hA' : ∀ i j : I, Commute (A' i) (A' j))
    (hBA : ∀ i : I, Commute B (A i))
    (hBA' : ∀ i : I, Commute B' (A' i))
    (θ : I → ℂ) (μ : ℂ) (hμ : μ ≠ 0) (i₀ : I)
    (hsq : A i₀ = B ^ 2) (hsq' : A' i₀ = B' ^ 2) (hθ₀ : θ i₀ = μ ^ 2)
    (h_tr : ∀ L : List I,
      LinearMap.trace ℂ V (B * (L.map A).prod) = LinearMap.trace ℂ V' (B' * (L.map A').prod))
    (h_pos : ∃ v : V, v ≠ 0 ∧ B v = μ • v ∧ ∀ i : I, A i v = θ i • v)
    (h_no_neg : ∀ v : V, (∀ i : I, A i v = θ i • v) → B v = (-μ) • v → v = 0) :
    ∃ v' : V', v' ≠ 0 ∧ B' v' = μ • v' ∧ ∀ i : I, A' i v' = θ i • v' := by
  let W : Submodule ℂ V := ⨅ i : I, End.maxGenEigenspace (A i) (θ i)
  let W' : Submodule ℂ V' := ⨅ i : I, End.maxGenEigenspace (A' i) (θ i)
  have hV : ∀ v ∈ W, B v ∈ W := New.apply_mem_iInf_maxGenEigenspace_of_commute hBA θ
  have hV' : ∀ v' ∈ W', B' v' ∈ W' := New.apply_mem_iInf_maxGenEigenspace_of_commute hBA' θ
  have h_tr_eq := trace_jointGenEigenspace_eq_of_trace_word_eq hA hA' hBA hBA' θ h_tr hV hV'
  rw [trace_eq_mu_mul_finrank_diff (B.restrict hV) hμ (restrict_sq_sub_nil B hV μ fun x ↦
      hsq ▸ hθ₀ ▸ (Submodule.mem_iInf _).1 x.2 i₀),
    trace_eq_mu_mul_finrank_diff (B'.restrict hV') hμ (restrict_sq_sub_nil B' hV' μ fun x' ↦
      hsq' ▸ hθ₀ ▸ (Submodule.mem_iInf _).1 x'.2 i₀)] at h_tr_eq
  have h_diff_eq := mul_left_cancel₀ hμ h_tr_eq
  have h_pos_W : 0 < finrank ℂ ↥(End.maxGenEigenspace (B.restrict hV) μ) := by
    obtain ⟨v, hv_ne, hvB, hvA⟩ := h_pos
    exact Module.finrank_pos_iff.2 ⟨⟨⟨v, (Submodule.mem_iInf _).2 fun i ↦
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hvA i))⟩,
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (Subtype.ext hvB))⟩,
      0, fun h ↦ hv_ne (congrArg Subtype.val (congrArg Subtype.val h))⟩
  have h_neg_W : finrank ℂ ↥(End.maxGenEigenspace (B.restrict hV) (-μ)) = 0 := by_contra fun hpn ↦
    let ⟨v, hv_ne, hvB, hvA⟩ := exists_joint_eigenvector_of_inf_maxGenEigenspace_ne_bot hA hBA θ
      (-μ) (inf_maxGenEigenspace_ne_bot_of_finrank_pos hV (Nat.pos_of_ne_zero hpn))
    hv_ne (h_no_neg v hvA hvB)
  have h_pos_W' : 0 < finrank ℂ ↥(End.maxGenEigenspace (B'.restrict hV') μ) :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      simp only [h_neg_W, h0, Nat.cast_zero, sub_zero, zero_sub] at h_diff_eq
      have hsum : ((finrank ℂ ↥(End.maxGenEigenspace (B.restrict hV) μ) +
          finrank ℂ ↥(End.maxGenEigenspace (B'.restrict hV') (-μ)) : ℕ) : ℂ) = 0 := by
        push_cast; exact eq_neg_iff_add_eq_zero.1 h_diff_eq
      exact (Nat.pos_iff_ne_zero.1 h_pos_W) (by have := Nat.cast_eq_zero.1 hsum; omega)
  exact exists_joint_eigenvector_of_inf_maxGenEigenspace_ne_bot hA' hBA' θ μ
    (inf_maxGenEigenspace_ne_bot_of_finrank_pos hV' h_pos_W')

end Lib.HilbertGalois