module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Abstract Galois Descent Helpers for Tensor Products (`GaloisTensorHelpers`)

Three self-contained lemmas used by `TwistedQExpRange`:
1. `exists_tmul_one_of_forall_congr_refl_eq`: `(A ⊗[k] E)^{1 × Gal(E/k)} = A ⊗ 1`.
2. `exists_eq_map_of_agree_on_fixed`: field homs `φ₁, φ₂ : L →+* M` agreeing on `L^G` (`G` finite)
   satisfy `∀ x, ∃ σ ∈ G, φ₂ x = φ₁ (σ x)`.
3. `exists_diag_fixed_span_tmul_one`: via `Module.Basis.traceDual`, every `a ⊗ 1 ∈ A ⊗[k] E` is a
   finite `E`-linear combination of elements fixed by a diagonal action `σ ↦ α σ ⊗ σ`.
-/

@[expose] public section

noncomputable section

open scoped Matrix TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

/-- If `E / k` is finite Galois and `z ∈ A ⊗[k] E` is fixed by `id ⊗ σ` for every `σ ∈ Gal(E/k)`,
then `z = a ⊗ 1` for some `a ∈ A`. -/
lemma exists_tmul_one_of_forall_congr_refl_eq {k A E : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E]
    (z : A ⊗[k] E)
    (hz : ∀ σ : E ≃ₐ[k] E,
      Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ z = z) :
    ∃ a : A, z = a ⊗ₜ[k] (1 : E) := by
  classical
  let b := Module.Free.chooseBasis k A
  let I := Module.Free.ChooseBasisIndex k A
  let proj (i : I) : A ⊗[k] E →ₗ[k] E :=
    (TensorProduct.lid k E).toLinearMap.comp ((b.coord i).rTensor E)
  have hproj_tmul (i : I) (a : A) (e : E) : proj i (a ⊗ₜ[k] e) = b.repr a i • e := rfl
  have hdecomp : ∀ w : A ⊗[k] E, ∃ s : Finset I,
      (∀ i, i ∉ s → proj i w = 0) ∧ w = ∑ i ∈ s, b i ⊗ₜ[k] proj i w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a e =>
      refine ⟨(b.repr a).support, fun i hi ↦ ?_, ?_⟩
      · rw [hproj_tmul, Finsupp.notMem_support_iff.mp hi, zero_smul]
      · have hsum : ∑ i ∈ (b.repr a).support, b i ⊗ₜ[k] proj i (a ⊗ₜ[k] e) =
            (∑ i ∈ (b.repr a).support, b.repr a i • b i) ⊗ₜ[k] e := by
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hproj_tmul, ← TensorProduct.smul_tmul]
        rw [hsum, show (∑ i ∈ (b.repr a).support, b.repr a i • b i) = a from
          b.linearCombination_repr a]
    | add w₁ w₂ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, hw₁⟩ := ih₁
      obtain ⟨s₂, hs₂, hw₂⟩ := ih₂
      refine ⟨s₁ ∪ s₂, fun i hi ↦ ?_, ?_⟩
      · rw [map_add, hs₁ i (fun h ↦ hi (Finset.mem_union_left _ h)),
          hs₂ i (fun h ↦ hi (Finset.mem_union_right _ h)), add_zero]
      · simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        congr 1
        · conv_lhs => rw [hw₁]
          exact Finset.sum_subset (f := fun i ↦ b i ⊗ₜ[k] proj i w₁) Finset.subset_union_left
            (fun i _ hi ↦ by rw [hs₁ i hi, TensorProduct.tmul_zero])
        · conv_lhs => rw [hw₂]
          exact Finset.sum_subset (f := fun i ↦ b i ⊗ₜ[k] proj i w₂) Finset.subset_union_right
            (fun i _ hi ↦ by rw [hs₂ i hi, TensorProduct.tmul_zero])
  have hproj_σ (i : I) (σ : E ≃ₐ[k] E) (w : A ⊗[k] E) :
      proj i (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ w) = σ (proj i w) := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul a e =>
      have ht : Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ (a ⊗ₜ[k] e) =
          a ⊗ₜ[k] σ e := by
        rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]; rfl
      rw [ht, hproj_tmul, hproj_tmul, map_smul]
  have hfixed (i : I) : ∃ c : k, algebraMap k E c = proj i z := by
    have hmem : proj i z ∈
        IntermediateField.fixedField (IntermediateField.fixingSubgroup (⊥ : IntermediateField k E)) := by
      intro ⟨σ, _⟩
      change σ (proj i z) = proj i z
      rw [← hproj_σ i σ z, hz σ]
    rw [IsGalois.fixedField_fixingSubgroup] at hmem
    exact IntermediateField.mem_bot.mp hmem
  choose c hc using hfixed
  obtain ⟨s, -, hz_eq⟩ := hdecomp z
  refine ⟨∑ i ∈ s, c i • b i, ?_⟩
  rw [hz_eq, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hc i, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]

/-- If two field homs `φ₁, φ₂ : L →+* M` agree on the fixed points of a finite group `G` acting on
`L` by ring automorphisms, then for every `x : L` there exists `σ : G` with `φ₂ x = φ₁ (act σ x)`. -/
lemma exists_eq_map_of_agree_on_fixed {G L M : Type*}
    [Group G] [Fintype G] [Field L] [Field M]
    (act : G →* (L ≃+* L)) (φ₁ φ₂ : L →+* M)
    (hagree : ∀ x : L, (∀ σ : G, act σ x = x) → φ₁ x = φ₂ x)
    (x : L) : ∃ σ : G, φ₂ x = φ₁ (act σ x) := by
  let P : Polynomial L := ∏ σ : G, (Polynomial.X - Polynomial.C (act σ x))
  have hP_inv (τ : G) : P.map (act τ).toRingHom = P := by
    dsimp only [P]
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change Polynomial.X - Polynomial.C (act τ (act σ x)) =
      Polynomial.X - Polynomial.C (act (τ * σ) x)
    rw [map_mul]; rfl
  have hP_map : P.map φ₁ = P.map φ₂ := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    refine hagree (P.coeff n) fun τ ↦ ?_
    have := congrArg (fun Q ↦ Q.coeff n) (hP_inv τ)
    rwa [Polynomial.coeff_map] at this
  have hP_eval : P.eval x = 0 := by
    dsimp only [P]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_one]
    exact sub_self x
  have hev_map : (P.map φ₂).eval (φ₂ x) = φ₂ (P.eval x) := by
    rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow]
  have h0 : ∏ σ : G, (φ₂ x - φ₁ (act σ x)) = 0 := by
    have h1 : (P.map φ₁).eval (φ₂ x) = 0 := by
      rw [hP_map, hev_map, hP_eval, map_zero]
    rw [show (P.map φ₁).eval (φ₂ x) = ∏ σ : G, (φ₂ x - φ₁ (act σ x)) by
      dsimp only [P]
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]] at h1
    exact h1
  obtain ⟨σ, -, hσ⟩ := Finset.prod_eq_zero_iff.mp h0
  exact ⟨σ, sub_eq_zero.mp hσ⟩

/-- Trace-dual basis identity: for a finite Galois extension `E / k` and any `α : Gal(E/k) →* Aut_k(A)`,
every `a ⊗ 1 ∈ A ⊗[k] E` is a finite `E`-linear combination of elements fixed by `σ ↦ α σ ⊗ σ`. -/
lemma exists_diag_fixed_span_tmul_one {k A E : Type}
    [Field k] [CommRing A] [Algebra k A] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E]
    (α : (E ≃ₐ[k] E) →* (A ≃ₐ[k] A)) (a : A) :
    ∃ (n : ℕ) (z : Fin n → A ⊗[k] E) (c : Fin n → E),
      (∀ i (σ : E ≃ₐ[k] E), Algebra.TensorProduct.congr (α σ) σ (z i) = z i) ∧
      a ⊗ₜ[k] (1 : E) = ∑ i, z i * ((1 : A) ⊗ₜ[k] c i) := by
  classical
  let G := E ≃ₐ[k] E
  let _ : Fintype G := AlgEquiv.fintype k E
  let eqv : G ≃ Fin (Module.finrank k E) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_eq_nat_card]
      exact IsGalois.card_aut_eq_finrank k E)
  let e : Module.Basis G k E := (Module.finBasis k E).reindex eqv.symm
  let e' : Module.Basis G k E := e.traceDual
  let P : Matrix G G E := Matrix.of fun i σ ↦ σ (e i)
  let Q : Matrix G G E := Matrix.of fun σ j ↦ σ (e' j)
  have hPQ : P * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc ∑ σ : G, σ (e i) * σ (e' j)
        = ∑ σ : G, σ (e i * e' j) := Finset.sum_congr rfl fun σ _ ↦ (map_mul σ _ _).symm
      _ = algebraMap k E (Algebra.trace k E (e i * e' j)) :=
          (trace_eq_sum_automorphisms (e i * e' j)).symm
      _ = if i = j then 1 else 0 := by
          rw [e.trace_mul_traceDual i j]; split_ifs <;> simp
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have horth (σ : G) : ∑ i : G, σ (e' i) * e i = if σ = 1 then 1 else 0 := by
    have h := congrFun (congrFun hQP σ) (1 : G)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  let zG (i : G) : A ⊗[k] E := ∑ σ : G, (α σ a) ⊗ₜ[k] σ (e' i)
  have hzG_inv (i : G) (τ : G) : Algebra.TensorProduct.congr (α τ) τ (zG i) = zG i := by
    dsimp only [zG]
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change α τ (α σ a) ⊗ₜ[k] τ (σ (e' i)) = α (τ * σ) a ⊗ₜ[k] (τ * σ) (e' i)
    rw [map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  have hzG_sum : ∑ i : G, zG i * ((1 : A) ⊗ₜ[k] e i) = a ⊗ₜ[k] (1 : E) := by
    calc ∑ i : G, zG i * ((1 : A) ⊗ₜ[k] e i)
        = ∑ i : G, ∑ σ : G, (α σ a) ⊗ₜ[k] (σ (e' i) * e i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [zG]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = ∑ σ : G, ∑ i : G, (α σ a) ⊗ₜ[k] (σ (e' i) * e i) := Finset.sum_comm
      _ = ∑ σ : G, (α σ a) ⊗ₜ[k] (if σ = 1 then (1 : E) else 0) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← TensorProduct.tmul_sum, horth σ]
      _ = a ⊗ₜ[k] (1 : E) := by
          rw [Finset.sum_eq_single (1 : G)]
          · simp
          · intro σ _ hσ; simp [hσ]
          · intro h1; exact absurd (Finset.mem_univ _) h1
  refine ⟨Module.finrank k E, fun j ↦ zG (eqv.symm j), fun j ↦ e (eqv.symm j),
    fun j σ ↦ hzG_inv (eqv.symm j) σ, ?_⟩
  rw [← hzG_sum]
  exact (Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl).symm

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
