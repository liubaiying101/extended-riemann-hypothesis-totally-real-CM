module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.TypeStar

/-!
# Restricted-product factorization of weighted torus double-coset sums

Abstract, purely group-theoretic setting: a group `A` with homomorphisms `π i : A →* G i` to local
groups, satisfying the restricted-product conditions

* subgroups `T, K, M ≤ A` are cut out by local subgroups `TL i, KL i, ML i` (`hT`, `hK`, `hM`);
* every family supported on a finite set is realized by an element of `A` (`hreal`);
* every `a : A` has `π i a ∈ KL i` for all but finitely many `i` (`hfinK`).

* `restricted_doubleCoset_sum_factor`: for `T` abelian, `ML i ≤ TL i ⊓ KL i` off a finite set `S`,
  and `f : A → ℂ` bi-invariant, supported on the trivial local double coset off `S` and given by
  `∏ i ∈ S, fL i (π i a)` on `{a | ∀ i ∉ S, π i a ∈ KL i}`, the weighted double-coset sum
  `∑' q : T \ A / K, [M : M ∩ (T ∩ K^q)] f q` factors as the finite product over `i ∈ S` of the
  local weighted sums `∑' q : TL i \ G i / KL i, [ML i : ML i ∩ (TL i ∩ KL i^q)] fL i q`.
-/

@[expose] public section
noncomputable section

open scoped Classical

namespace Lib.HilbertGalois

/-- `b ∈ K^a = a K a⁻¹` iff `a⁻¹ b a ∈ K`. -/
theorem restrictedFactor_mem_map_conj_iff {G : Type*} [Group G] (K : Subgroup G) (a b : G) :
    b ∈ K.map (MulAut.conj a).toMonoidHom ↔ a⁻¹ * b * a ∈ K := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have e : a⁻¹ * (a * k * a⁻¹) * a = k := by group
    simpa [e] using hk
  · intro h
    refine ⟨a⁻¹ * b * a, h, ?_⟩
    change a * (a⁻¹ * b * a) * a⁻¹ = b
    group

/-- For abelian `T`, the stabilizer `T ∩ K^a` depends only on the double coset `T a K`. -/
theorem restrictedFactor_stab_mul_mul {G : Type*} [Group G] (T K : Subgroup G)
    (hT_comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) {t k : G} (ht : t ∈ T) (hk : k ∈ K) (a : G) :
    T ⊓ K.map (MulAut.conj (t * a * k)).toMonoidHom = T ⊓ K.map (MulAut.conj a).toMonoidHom := by
  ext b
  simp only [Subgroup.mem_inf, restrictedFactor_mem_map_conj_iff]
  refine and_congr_right fun hb ↦ ?_
  have hc : t⁻¹ * b * t = b := by rw [mul_assoc, hT_comm b hb t ht, inv_mul_cancel_left]
  have e1 : (t * a * k)⁻¹ * b * (t * a * k) = k⁻¹ * (a⁻¹ * (t⁻¹ * b * t) * a) * k := by group
  rw [e1, hc]
  constructor
  · intro h
    have e2 : k * (k⁻¹ * (a⁻¹ * b * a) * k) * k⁻¹ = a⁻¹ * b * a := by group
    rw [← e2]
    exact K.mul_mem (K.mul_mem hk h) (K.inv_mem hk)
  · intro h
    exact K.mul_mem (K.mul_mem (K.inv_mem hk) h) hk

/-- A finite product of finitely supported `tsum`s is the `tsum` over families of products. -/
theorem restrictedFactor_prod_tsum {J : Type*} [Fintype J] {β : J → Type*} (F : ∀ j, β j → ℂ)
    (hF : ∀ j, (Function.support (F j)).Finite) :
    ∏ j, ∑' b, F j b = ∑' x : ∀ j, β j, ∏ j, F j (x j) := by
  have h1 : ∀ j, ∑' b, F j b = ∑ b ∈ (hF j).toFinset, F j b := fun j ↦
    tsum_eq_sum fun b hb ↦ by simpa using hb
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine (tsum_eq_sum fun x hx ↦ ?_).symm
  rw [Fintype.mem_piFinset, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj)

section Restricted

variable {A : Type*} [Group A] {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  (π : ∀ i, A →* G i) (TL KL ML : ∀ i, Subgroup (G i)) (T K M : Subgroup A)

/-- Global double cosets project to local double cosets. -/
theorem restrictedFactor_mk_map_eq (hT : ∀ a, a ∈ T ↔ ∀ i, π i a ∈ TL i)
    (hK : ∀ a, a ∈ K ↔ ∀ i, π i a ∈ KL i) {a b : A}
    (h : DoubleCoset.mk T K a = DoubleCoset.mk T K b) (i : ι) :
    DoubleCoset.mk (TL i) (KL i) (π i a) = DoubleCoset.mk (TL i) (KL i) (π i b) := by
  obtain ⟨t, ht, k, hk, rfl⟩ := DoubleCoset.eq.mp h
  exact DoubleCoset.eq.mpr ⟨π i t, (hT t).1 ht i, π i k, (hK k).1 hk i, by simp only [map_mul]⟩

/-- Local double-coset relations with trivial components off a finite set `s` lift to a global
double-coset relation. -/
theorem restrictedFactor_exists_doubleCoset_lift (hT : ∀ a, a ∈ T ↔ ∀ i, π i a ∈ TL i)
    (hK : ∀ a, a ∈ K ↔ ∀ i, π i a ∈ KL i)
    (hreal : ∀ (s : Finset ι) (g : ∀ i, G i), ∃ a : A, ∀ i, π i a = if i ∈ s then g i else 1)
    {a b : A} (s : Finset ι) (hloc : ∀ i, ∃ t ∈ TL i, ∃ k ∈ KL i, π i b = t * π i a * k)
    (hout : ∀ i ∉ s, π i a ∈ KL i ∧ π i b ∈ KL i) :
    ∃ t ∈ T, ∃ k ∈ K, b = t * a * k := by
  choose tl htl kl hkl hb using hloc
  obtain ⟨t, ht⟩ := hreal s tl
  refine ⟨t, (hT t).2 fun i ↦ ?_, (t * a)⁻¹ * b, (hK _).2 fun i ↦ ?_, by group⟩
  · rw [ht i]
    split_ifs
    · exact htl i
    · exact (TL i).one_mem
  · rw [map_mul, map_inv, map_mul, ht i]
    split_ifs with hi
    · rw [hb i, inv_mul_cancel_left]
      exact hkl i
    · rw [one_mul]
      exact (KL i).mul_mem ((KL i).inv_mem (hout i hi).1) (hout i hi).2

/-- The global stabilizer `T ∩ K^a` is cut out by the local stabilizers. -/
theorem restrictedFactor_mem_stab_iff (hT : ∀ a, a ∈ T ↔ ∀ i, π i a ∈ TL i)
    (hK : ∀ a, a ∈ K ↔ ∀ i, π i a ∈ KL i) (a b : A) :
    b ∈ T ⊓ K.map (MulAut.conj a).toMonoidHom ↔
      ∀ i, π i b ∈ TL i ⊓ (KL i).map (MulAut.conj (π i a)).toMonoidHom := by
  simp only [Subgroup.mem_inf, restrictedFactor_mem_map_conj_iff, hT, hK, map_mul, map_inv,
    forall_and]

/-- Factorization of the stabilizer index `[M : M ∩ (T ∩ K^a)]` when the local stabilizers
contain `ML i` off `S`. -/
theorem restrictedFactor_card_stab_quot (hT : ∀ a, a ∈ T ↔ ∀ i, π i a ∈ TL i)
    (hK : ∀ a, a ∈ K ↔ ∀ i, π i a ∈ KL i) (hM : ∀ a, a ∈ M ↔ ∀ i, π i a ∈ ML i)
    (hreal : ∀ (s : Finset ι) (g : ∀ i, G i), ∃ a : A, ∀ i, π i a = if i ∈ s then g i else 1)
    (S : Finset ι) (a : A)
    (hoff : ∀ i ∉ S, ML i ≤ TL i ⊓ (KL i).map (MulAut.conj (π i a)).toMonoidHom) :
    Nat.card (M ⧸ (T ⊓ K.map (MulAut.conj a).toMonoidHom).subgroupOf M) =
      ∏ i ∈ S, Nat.card (ML i ⧸
        (TL i ⊓ (KL i).map (MulAut.conj (π i a)).toMonoidHom).subgroupOf (ML i)) := by
  have hπM : ∀ i, ∀ m : M, π i m ∈ ML i := fun i m ↦ (hM m).1 m.2 i
  let φ : M ⧸ (T ⊓ K.map (MulAut.conj a).toMonoidHom).subgroupOf M →
      ∀ i : S, ML i ⧸ (TL i ⊓ (KL i).map (MulAut.conj (π i a)).toMonoidHom).subgroupOf (ML i) :=
    Quotient.lift (fun m i ↦ (QuotientGroup.mk (⟨π i m, hπM i m⟩ : ML i)))
      fun m₁ m₂ h ↦ funext fun i ↦ QuotientGroup.eq.mpr (by
        have h' := QuotientGroup.leftRel_apply.mp h
        rw [Subgroup.mem_subgroupOf] at h' ⊢
        have h'' := (restrictedFactor_mem_stab_iff π TL KL T K hT hK a _).1 h' i
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using h'')
  have hinj : Function.Injective φ := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H m₁ => ?_
    induction y using QuotientGroup.induction_on with | H m₂ => ?_
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_subgroupOf, restrictedFactor_mem_stab_iff π TL KL T K hT hK]
    intro i
    by_cases hi : i ∈ S
    · have h := QuotientGroup.eq.mp (congrFun hxy ⟨i, hi⟩)
      rw [Subgroup.mem_subgroupOf] at h
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using h
    · exact hoff i hi (hπM i _)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨m, hm⟩ := hreal S fun i ↦ if h : i ∈ S then ((y ⟨i, h⟩).out : G i) else 1
    have hmM : m ∈ M := (hM m).2 fun i ↦ by
      rw [hm i]
      split_ifs with hi
      · exact (y ⟨i, hi⟩).out.2
      · exact (ML i).one_mem
    refine ⟨QuotientGroup.mk ⟨m, hmM⟩, funext fun i ↦ ?_⟩
    have e : (⟨π i m, hπM i ⟨m, hmM⟩⟩ : ML i) = (y i).out :=
      Subtype.ext (by
        change π i m = ((y i).out : G i)
        rw [hm i, ite_eq_left i.2, dite_eq_left i.2])
    change QuotientGroup.mk (⟨π i m, hπM i ⟨m, hmM⟩⟩ : ML i) = y i
    rw [e]
    exact Quotient.out_eq (y i)
  rw [Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_pi]
  exact Finset.prod_coe_sort S fun i ↦ Nat.card (ML i ⧸
    (TL i ⊓ (KL i).map (MulAut.conj (π i a)).toMonoidHom).subgroupOf (ML i))

/-- **Restricted-product factorization** of the weighted torus double-coset sum: the global sum
`∑' q : T \ A / K, [M : M ∩ (T ∩ K^q)] f q` equals the product over `i ∈ S` of the local sums
`∑' q : TL i \ G i / KL i, [ML i : ML i ∩ (TL i ∩ KL i^q)] fL i q`. -/
theorem restricted_doubleCoset_sum_factor (hT : ∀ a, a ∈ T ↔ ∀ i, π i a ∈ TL i)
    (hK : ∀ a, a ∈ K ↔ ∀ i, π i a ∈ KL i) (hM : ∀ a, a ∈ M ↔ ∀ i, π i a ∈ ML i)
    (hreal : ∀ (s : Finset ι) (g : ∀ i, G i), ∃ a : A, ∀ i, π i a = if i ∈ s then g i else 1)
    (hfinK : ∀ a : A, {i | π i a ∉ KL i}.Finite)
    (hT_comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (S : Finset ι) (hMoff : ∀ i ∉ S, ML i ≤ TL i ⊓ KL i)
    (fL : ∀ i, G i → ℂ) (f : A → ℂ)
    (hf_T : ∀ t ∈ T, ∀ x : A, f (t * x) = f x) (hf_K : ∀ k ∈ K, ∀ x : A, f (x * k) = f x)
    (hf_supp : ∀ a, f a ≠ 0 → ∀ i ∉ S, ∃ t ∈ TL i, ∃ k ∈ KL i, π i a = t * k)
    (hf_eval : ∀ a, (∀ i ∉ S, π i a ∈ KL i) → f a = ∏ i ∈ S, fL i (π i a))
    (hsuppL : ∀ i ∈ S,
      {q : DoubleCoset.Quotient (TL i : Set (G i)) (KL i : Set (G i)) | fL i q.out ≠ 0}.Finite) :
    ∑' q : DoubleCoset.Quotient (T : Set A) (K : Set A),
        (Nat.card (M ⧸ (T ⊓ K.map (MulAut.conj q.out).toMonoidHom).subgroupOf M) : ℂ) *
          f q.out =
      ∏ i ∈ S, ∑' q : DoubleCoset.Quotient (TL i : Set (G i)) (KL i : Set (G i)),
        (Nat.card (ML i ⧸
          (TL i ⊓ (KL i).map (MulAut.conj q.out).toMonoidHom).subgroupOf (ML i)) : ℂ) *
          fL i q.out := by
  have hrep : ∀ x : (∀ i : S, DoubleCoset.Quotient (TL i : Set (G i)) (KL i : Set (G i))),
      ∃ a : A, (∀ i : S, π i a = (x i).out) ∧ ∀ i ∉ S, π i a = 1 := fun x ↦ by
    obtain ⟨a, ha⟩ := hreal S fun i ↦ if h : i ∈ S then (x ⟨i, h⟩).out else 1
    exact ⟨a, fun i ↦ by rw [ha i, ite_eq_left i.2, dite_eq_left i.2], fun i hi ↦ by rw [ha i, ite_eq_right hi]⟩
  choose rep hrepS hrepO using hrep
  let e : (∀ i : S, DoubleCoset.Quotient (TL i : Set (G i)) (KL i : Set (G i))) →
      DoubleCoset.Quotient (T : Set A) (K : Set A) := fun x ↦ DoubleCoset.mk T K (rep x)
  have he_inj : Function.Injective e := fun x y hxy ↦ funext fun i ↦ by
    have h := restrictedFactor_mk_map_eq π TL KL T K hT hK hxy i
    rwa [hrepS x i, hrepS y i, DoubleCoset.out_eq', DoubleCoset.out_eq'] at h
  have hsupp : Function.support (fun q : DoubleCoset.Quotient (T : Set A) (K : Set A) ↦
      (Nat.card (M ⧸ (T ⊓ K.map (MulAut.conj q.out).toMonoidHom).subgroupOf M) : ℂ) *
        f q.out) ⊆ Set.range e := by
    intro q hq
    have hf : f q.out ≠ 0 := right_ne_zero_of_mul hq
    let x : ∀ i : S, DoubleCoset.Quotient (TL i : Set (G i)) (KL i : Set (G i)) :=
      fun i ↦ DoubleCoset.mk (TL i) (KL i) (π i q.out)
    refine ⟨x, (DoubleCoset.eq.mpr ?_).trans (DoubleCoset.out_eq' q)⟩
    refine restrictedFactor_exists_doubleCoset_lift π TL KL T K hT hK hreal
      (S ∪ (hfinK q.out).toFinset) (fun i ↦ ?_) (fun i hi ↦ ?_)
    · by_cases hi : i ∈ S
      · have hx : x ⟨i, hi⟩ = DoubleCoset.mk (TL i) (KL i) (π i q.out) := rfl
        obtain ⟨t, ht, k, hk, h2⟩ := DoubleCoset.mk_out_eq_mul (TL i) (KL i) (π i q.out)
        refine ⟨t⁻¹, inv_mem ht, k⁻¹, inv_mem hk, ?_⟩
        rw [hrepS x ⟨i, hi⟩, hx, h2]
        group
      · obtain ⟨t, ht, k, hk, h⟩ := hf_supp _ hf i hi
        exact ⟨t, ht, k, hk, by rw [hrepO x i hi, h, mul_one]⟩
    · rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hi
      exact ⟨by rw [hrepO x i hi.1]; exact one_mem _, hi.2⟩
  have hF : ∀ i : S, (Function.support fun q : DoubleCoset.Quotient (TL i : Set (G i))
      (KL i : Set (G i)) ↦ (Nat.card (ML i ⧸
        (TL i ⊓ (KL i).map (MulAut.conj q.out).toMonoidHom).subgroupOf (ML i)) : ℂ) *
          fL i q.out).Finite := fun i ↦
    (hsuppL i i.2).subset fun _ hq ↦ right_ne_zero_of_mul hq
  rw [← Finset.prod_coe_sort, restrictedFactor_prod_tsum _ hF, ← he_inj.tsum_eq hsupp]
  refine tsum_congr fun x ↦ ?_
  obtain ⟨t, ht, k, hk, hout⟩ := DoubleCoset.mk_out_eq_mul T K (rep x)
  have hout' : (e x).out = t * rep x * k := hout
  have hoff : ∀ i ∉ S, ML i ≤ TL i ⊓ (KL i).map (MulAut.conj (π i (rep x))).toMonoidHom :=
    fun i hi m hm ↦ by
      rw [Subgroup.mem_inf, restrictedFactor_mem_map_conj_iff, hrepO x i hi, inv_one, one_mul,
        mul_one]
      exact hMoff i hi hm
  rw [hout', restrictedFactor_stab_mul_mul T K hT_comm ht hk, hf_K k hk, hf_T t ht,
    restrictedFactor_card_stab_quot π TL KL ML T K M hT hK hM hreal S (rep x) hoff,
    hf_eval (rep x) (fun i hi ↦ by rw [hrepO x i hi]; exact one_mem _), Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  refine (Finset.prod_coe_sort S fun i ↦ (Nat.card (ML i ⧸
    (TL i ⊓ (KL i).map (MulAut.conj (π i (rep x))).toMonoidHom).subgroupOf (ML i)) : ℂ) *
      fL i (π i (rep x))).symm.trans (Fintype.prod_congr _ _ fun i ↦ ?_)
  simp only [hrepS x i]

end Restricted

end Lib.HilbertGalois
