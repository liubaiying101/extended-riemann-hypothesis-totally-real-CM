module

public import Lib.HilbertModularForms.Geometry.Engine.GradedInvariantSubalgebra
import Mathlib.Tactic.Lemma

/-!
# Finiteness of Ambient Homogeneous Localization over Invariant Homogeneous Localization

For a commutative Noetherian domain `O` and a finite group `G` acting on a finite set `κ`,
proves `invAway_finite`: for any homogeneous invariant `b` of degree `d`,
`Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)` is a finite module over
`Away (invSubmodule O κ G) b`.
-/

@[expose] public section

noncomputable section

open MvPolynomial HomogeneousLocalization

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section InvAwayFinite

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ]

private lemma mvPolyAction_mem_homogeneous (g : G) {m : ℕ} {p : MvPolynomial κ O}
    (hp : p ∈ homogeneousSubmodule κ O m) :
    letI := mvPolyAction O κ G
    g • p ∈ homogeneousSubmodule κ O m := by
  let := mvPolyAction O κ G
  rw [mvPolyAction_smul_def, ← DirectSum.decompose_of_mem_same (homogeneousSubmodule κ O) hp]
  change MvPolynomial.rename (fun x ↦ g • x)
      ((DirectSum.Decomposition.decompose' (ℳ := homogeneousSubmodule κ O) p m :
        homogeneousSubmodule κ O m) : MvPolynomial κ O) ∈ homogeneousSubmodule κ O m
  rw [MvPolynomial.decomposition.decompose'_apply, MvPolynomial.rename_homogeneousComponent,
    ← MvPolynomial.decomposition.decompose'_apply]
  exact SetLike.coe_mem _

private lemma hom_inv_poly_coeff_mem (m : ℕ) {p : MvPolynomial κ O}
    (hp : p ∈ homogeneousSubmodule κ O m) (s : Finset G) (j : ℕ) :
    letI := mvPolyAction O κ G
    (∏ g ∈ s, (Polynomial.X - Polynomial.C (g • p))).coeff j ∈
      homogeneousSubmodule κ O (if j ≤ s.card then (s.card - j) * m else 0) := by
  let := mvPolyAction O κ G
  classical
  induction s using Finset.induction generalizing j with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Polynomial.coeff_one]
    by_cases hj : j = 0
    · subst hj; simpa using (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one κ O)
    · simp only [hj, ↓reduceIte]
      split_ifs with hle
      · exact False.elim (hj (Nat.le_zero.mp hle))
      · exact Submodule.zero_mem _
  | @insert g s hgs ih =>
    rw [Finset.prod_insert hgs, Finset.card_insert_of_notMem hgs]
    set P := ∏ h ∈ s, (Polynomial.X - Polynomial.C (h • p))
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [zero_le, ↓reduceIte, tsub_zero, Polynomial.coeff_X_mul_zero, zero_sub]
      refine neg_mem ?_
      have h0 := ih 0
      simp only [zero_le, ↓reduceIte, tsub_zero] at h0
      rw [show (s.card + 1) * m = m + s.card * m by rw [add_one_mul, add_comm]]
      exact SetLike.mul_mem_graded (mvPolyAction_mem_homogeneous O κ G g hp) h0
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hdeg : P.natDegree ≤ s.card := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        have hle1 : ∀ h : G, (Polynomial.X - Polynomial.C (h • p)).natDegree ≤ 1 := fun h ↦
          (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
        exact (Finset.sum_le_card_nsmul _ _ 1 fun h _ ↦ hle1 h).trans (by simp)
      rw [Polynomial.coeff_X_mul]
      split_ifs with hle
      · have h1 : j' ≤ s.card := Nat.succ_le_succ_iff.mp hle
        have hP1 := ih j'
        simp only [h1, ↓reduceIte] at hP1
        rw [show s.card + 1 - (j' + 1) = s.card - j' from by omega]
        refine sub_mem hP1 ?_
        by_cases h2 : j' + 1 ≤ s.card
        · have hP2 := ih (j' + 1)
          simp only [h2, ↓reduceIte] at hP2
          rw [show (s.card - j') * m = m + (s.card - (j' + 1)) * m by
            rw [show s.card - j' = 1 + (s.card - (j' + 1)) from by omega, add_mul, one_mul]]
          exact SetLike.mul_mem_graded (mvPolyAction_mem_homogeneous O κ G g hp) hP2
        · have hc0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_le h2))
          rw [hc0, mul_zero]; exact Submodule.zero_mem _
      · have hlt1 : P.natDegree < j' := lt_of_le_of_lt hdeg (by omega)
        have hlt2 : P.natDegree < j' + 1 := lt_of_le_of_lt hdeg (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt1,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt2, mul_zero, sub_zero]
        exact Submodule.zero_mem _

private lemma hom_inv_poly_coeff_invariant [Fintype G] (p : MvPolynomial κ O) (j : ℕ) :
    letI := mvPolyAction O κ G
    (∏ g : G, (Polynomial.X - Polynomial.C (g • p))).coeff j ∈ invSubalgebra O κ G := by
  let := mvPolyAction O κ G
  intro h
  have hmap : Polynomial.map (MulSemiringAction.toRingHom G (MvPolynomial κ O) h)
      (∏ g : G, (Polynomial.X - Polynomial.C (g • p))) =
      ∏ g : G, (Polynomial.X - Polynomial.C (g • p)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun g _ ↦ h * g) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ mul_left_cancel heq) (fun g _ ↦ ⟨h⁻¹ * g, Finset.mem_univ _, by simp⟩)
      fun g _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2; exact (mul_smul h g p).symm
  have hc := congrArg (fun q : Polynomial (MvPolynomial κ O) ↦ q.coeff j) hmap
  simpa [Polynomial.coeff_map] using hc

private lemma loc_mk_eq_invSelf_mul (x : MvPolynomial κ O) (m : ℕ) (r : MvPolynomial κ O) :
    Localization.mk r (⟨x ^ m, m, rfl⟩ : Submonoid.powers x) =
      (IsLocalization.Away.invSelf x) ^ m * algebraMap (MvPolynomial κ O) (Localization.Away x) r := by
  rw [IsLocalization.Away.invSelf, ← Localization.mk_eq_mk', ← Localization.mk_one_eq_algebraMap,
    Localization.mk_pow, Localization.mk_mul, one_pow, one_mul, mul_one]
  congr 1

private lemma invAway_val_algebraMap_mk {d : ℕ} {b : invSubalgebra O κ G}
    (hb : b ∈ invSubmodule O κ G d) {n : ℕ} (x : invSubalgebra O κ G)
    (hx : x ∈ invSubmodule O κ G (n • d)) :
    let _ : Algebra (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
      (Away.map (invGradedVal O κ G) b).toAlgebra
    (algebraMap (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O))
      (Away.mk (invSubmodule O κ G) hb n x hx)).val =
      (IsLocalization.Away.invSelf (b : MvPolynomial κ O)) ^ n *
        algebraMap (MvPolynomial κ O) (Localization.Away (b : MvPolynomial κ O)) x := by
  change (Away.map (invGradedVal O κ G) b (Away.mk (invSubmodule O κ G) hb n x hx)).val = _
  rw [Away.map_mk, Away.val_mk]
  exact loc_mk_eq_invSelf_mul O κ ((invGradedVal O κ G) b) n x

private lemma invAway_isIntegral [Fintype G] {d : ℕ} {b : invSubalgebra O κ G}
    (hb : b ∈ invSubmodule O κ G d) :
    let _ : Algebra (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
      (Away.map (invGradedVal O κ G) b).toAlgebra
    Algebra.IsIntegral (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) := by
  let := mvPolyAction O κ G
  let _ : Algebra (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
    (Away.map (invGradedVal O κ G) b).toAlgebra
  have hmb := (mem_invSubmodule O κ G).mp hb
  refine ⟨fun y ↦ ?_⟩
  rcases subsingleton_or_nontrivial O with hsub | hnt
  · have hz : (0 : Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) = 1 := by
      apply HomogeneousLocalization.val_injective
      simpa using congrArg (algebraMap (MvPolynomial κ O)
        (Localization.Away (b : MvPolynomial κ O)) ∘ MvPolynomial.C) (Subsingleton.elim (0 : O) 1)
    have : Subsingleton (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
      subsingleton_of_zero_eq_one hz
    exact ⟨Polynomial.X, Polynomial.monic_X, Subsingleton.elim _ _⟩
  obtain ⟨k, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule κ O) hmb y
  set P : Polynomial (MvPolynomial κ O) := ∏ g : G, (Polynomial.X - Polynomial.C (g • p))
  have hc_mem (j : ℕ) (hj : j ≤ Fintype.card G) :
      ⟨P.coeff j, hom_inv_poly_coeff_invariant O κ G p j⟩ ∈
        invSubmodule O κ G (((Fintype.card G - j) * k) • d) := by
    rw [mem_invSubmodule, smul_eq_mul, mul_assoc]
    simpa only [Finset.card_univ, hj, ↓reduceIte, smul_eq_mul] using
      hom_inv_poly_coeff_mem O κ G (k • d) hp Finset.univ j
  let coeff_j (j : ℕ) : Away (invSubmodule O κ G) b :=
    if hj : j ≤ Fintype.card G then
      Away.mk (invSubmodule O κ G) hb ((Fintype.card G - j) * k)
        ⟨P.coeff j, hom_inv_poly_coeff_invariant O κ G p j⟩ (hc_mem j hj)
    else 0
  let Q : Polynomial (Away (invSubmodule O κ G) b) :=
    Polynomial.X ^ Fintype.card G +
      ∑ j ∈ Finset.range (Fintype.card G), Polynomial.C (coeff_j j) * Polynomial.X ^ j
  have hQ_monic : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le (Finset.range (Fintype.card G))
      fun j ↦ Polynomial.C (coeff_j j) * Polynomial.X ^ j).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe (Fintype.card G))).mpr fun j hj ↦
      (Polynomial.degree_C_mul_X_pow_le j (coeff_j j)).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  have heval : Polynomial.aeval (Away.mk (homogeneousSubmodule κ O) hmb k p hp) Q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      ← Polynomial.coe_eval₂RingHom, map_sum]
    apply HomogeneousLocalization.val_injective
    let valHom := algebraMap (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O))
      (Localization.Away (b : MvPolynomial κ O))
    rw [HomogeneousLocalization.val_zero, ← HomogeneousLocalization.algebraMap_apply]
    change valHom _ = 0
    rw [map_add, map_sum]
    set invB : Localization.Away (b : MvPolynomial κ O) :=
      IsLocalization.Away.invSelf (b : MvPolynomial κ O)
    have hmk_val : valHom (Away.mk (homogeneousSubmodule κ O) hmb k p hp) =
        invB ^ k * algebraMap (MvPolynomial κ O) (Localization.Away (b : MvPolynomial κ O)) p := by
      change (Away.mk (homogeneousSubmodule κ O) hmb k p hp).val = _
      rw [Away.val_mk]; exact loc_mk_eq_invSelf_mul O κ (b : MvPolynomial κ O) k p
    have hpow_val : valHom ((Away.mk (homogeneousSubmodule κ O) hmb k p hp) ^ Fintype.card G) =
        invB ^ (Fintype.card G * k) *
          algebraMap (MvPolynomial κ O) (Localization.Away (b : MvPolynomial κ O))
            (p ^ Fintype.card G) := by
      rw [map_pow, hmk_val, mul_pow, ← pow_mul, mul_comm k _, map_pow]
    have hterm_val (j : ℕ) (hj : j ∈ Finset.range (Fintype.card G)) :
        valHom ((Polynomial.eval₂RingHom (algebraMap (Away (invSubmodule O κ G) b)
              (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)))
            (Away.mk (homogeneousSubmodule κ O) hmb k p hp))
            (Polynomial.C (coeff_j j) * Polynomial.X ^ j)) =
          invB ^ (Fintype.card G * k) *
            algebraMap (MvPolynomial κ O) (Localization.Away (b : MvPolynomial κ O))
              (P.coeff j * p ^ j) := by
      have hjle : j ≤ Fintype.card G := (Finset.mem_range.mp hj).le
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, HomogeneousLocalization.algebraMap_apply,
        HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
      simp only [coeff_j, hjle, ↓reduceDIte]
      rw [invAway_val_algebraMap_mk O κ G hb, ← HomogeneousLocalization.algebraMap_apply, hmk_val,
        mul_pow, ← pow_mul, ← map_pow]
      rw [mul_mul_mul_comm, ← pow_add, mul_comm k j, ← add_mul, Nat.sub_add_cancel hjle, ← map_mul]
    rw [hpow_val, Finset.sum_congr rfl hterm_val, ← Finset.mul_sum, ← mul_add, ← map_sum,
      ← map_add]
    have hm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hnd : P.natDegree = Fintype.card G := by
      rw [Polynomial.natDegree_prod' _ _ (by simp [Polynomial.monic_X_sub_C])]; simp
    have hpeval : P.eval p = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp [one_smul])
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, ← Polynomial.leadingCoeff,
      hm.leadingCoeff, hnd, one_mul, add_comm] at hpeval
    rw [hpeval, map_zero, mul_zero]
  exact ⟨Q, hQ_monic, heval⟩

private lemma split_finsupp_degree {a b : ℕ} (m : κ →₀ ℕ)
    (hm : m.sum (fun _ n ↦ n) = a + b) :
    ∃ m₁ m₂ : κ →₀ ℕ, m = m₁ + m₂ ∧ m₁.sum (fun _ n ↦ n) = a ∧ m₂.sum (fun _ n ↦ n) = b := by
  classical
  induction a generalizing m with
  | zero => exact ⟨0, m, by simp, by simp, by simpa using hm⟩
  | succ a ih =>
    have hne : m ≠ 0 := fun h0 ↦ by subst h0; rw [Finsupp.sum_zero_index] at hm; omega
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : Finsupp.single i 1 ≤ m := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simpa using Nat.succ_le_of_lt hpos
      · simp [hk]
    have hm_eq : m = Finsupp.single i 1 + (m - Finsupp.single i 1) :=
      (add_tsub_cancel_of_le hle).symm
    have hm'_sum : (m - Finsupp.single i 1).sum (fun _ n ↦ n) = a + b := by
      have hsum := congrArg (fun f : κ →₀ ℕ ↦ f.sum fun _ n ↦ n) hm_eq
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
        hm] at hsum; omega
    obtain ⟨m₁, m₂, hm12, hm1, hm2⟩ := ih (m - Finsupp.single i 1) hm'_sum
    refine ⟨Finsupp.single i 1 + m₁, m₂, by rw [hm_eq, hm12, add_assoc], ?_, hm2⟩
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      hm1, add_comm]

private lemma invAway_finiteType [Fintype κ] {d : ℕ} {b : invSubalgebra O κ G}
    (hb : b ∈ invSubmodule O κ G d) :
    let _ : Algebra (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
      (Away.map (invGradedVal O κ G) b).toAlgebra
    Algebra.FiniteType (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) := by
  classical
  let _ : Algebra (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
    (Away.map (invGradedVal O κ G) b).toAlgebra
  have hmb := (mem_invSubmodule O κ G).mp hb
  let Sd : Finset (κ →₀ ℕ) := ((Fintype.piFinset fun _ : κ ↦ Finset.range (d + 1)).image
    Finsupp.equivFunOnFinite.symm).filter (fun m ↦ m.sum (fun _ n ↦ n) = d)
  have hmon_mem (n : ℕ) (m : κ →₀ ℕ) (hm : m.sum (fun _ e ↦ e) = n) :
      (monomial m (1 : O)) ∈ homogeneousSubmodule κ O n :=
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ hm)
  let T_fin : Finset (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
    Sd.attach.image fun m ↦ Away.mk (homogeneousSubmodule κ O) hmb 1 (monomial m.1 1)
      (by simpa [one_smul] using hmon_mem d m.1 (Finset.mem_filter.mp m.2).2)
  refine ⟨⟨T_fin, top_unique fun z _ ↦ ?_⟩⟩
  obtain ⟨k, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule κ O) hmb z
  have hmon_adjoin (n : ℕ) : ∀ (m : κ →₀ ℕ) (hm : m.sum (fun _ e ↦ e) = n * d),
      Away.mk (homogeneousSubmodule κ O) hmb n (monomial m 1)
        (by simpa [smul_eq_mul] using hmon_mem (n * d) m hm) ∈
      Algebra.adjoin (Away (invSubmodule O κ G) b) (T_fin : Set _) := by
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by
        ext i; simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra hi
        have hpos := Finset.single_le_sum (f := fun k ↦ m k) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi)
        rw [Finsupp.sum] at hm; rw [zero_mul] at hm; omega
      subst hm0
      have h1 : Away.mk (homogeneousSubmodule κ O) hmb 0 (monomial 0 (1 : O))
          (by rw [zero_smul]; exact hmon_mem 0 0 (by simp)) = 1 := by
        apply HomogeneousLocalization.val_injective; simp [Away.val_mk]
      rw [h1]; exact Subalgebra.one_mem _
    | succ n ih =>
      intro m hm
      have hm' : m.sum (fun _ e ↦ e) = (n + 1) * d := hm
      rw [add_one_mul, add_comm] at hm
      obtain ⟨m₁, m₂, hm12, hm1, hm2⟩ := split_finsupp_degree κ m hm
      have hm₁_mem : m₁ ∈ Sd := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨fun i ↦ m₁ i, Fintype.mem_piFinset.mpr fun i ↦ ?_,
          by ext i; simp⟩, hm1⟩
        rw [Finset.mem_range]
        have hle : m₁ i ≤ m₁.sum (fun _ e ↦ e) := by
          by_cases hi : i ∈ m₁.support
          · exact Finset.single_le_sum (f := fun k ↦ m₁ k) (fun _ _ ↦ Nat.zero_le _) hi
          · simp [Finsupp.notMem_support_iff.mp hi]
        omega
      have hp_m : (monomial m (1 : O)) ∈ homogeneousSubmodule κ O ((n + 1) • d) := by
        simpa [smul_eq_mul] using hmon_mem ((n + 1) * d) m hm'
      have hp_m1 : (monomial m₁ (1 : O)) ∈ homogeneousSubmodule κ O (1 • d) := by
        simpa [one_smul] using hmon_mem d m₁ hm1
      have hp_m2 : (monomial m₂ (1 : O)) ∈ homogeneousSubmodule κ O (n • d) := by
        simpa [smul_eq_mul] using hmon_mem (n * d) m₂ hm2
      have hmul : Away.mk (homogeneousSubmodule κ O) hmb (n + 1) (monomial m 1) hp_m =
          Away.mk (homogeneousSubmodule κ O) hmb 1 (monomial m₁ 1) hp_m1 *
          Away.mk (homogeneousSubmodule κ O) hmb n (monomial m₂ 1) hp_m2 := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, Away.val_mk,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, hm12]
        rw [← pow_add, add_comm 1 n, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmul]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin ?_) (ih m₂ hm2)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨m₁, hm₁_mem⟩, Finset.mem_attach _ _, rfl⟩)
  have hC_inv (c : O) : (MvPolynomial.C c : MvPolynomial κ O) ∈ invSubalgebra O κ G := by
    let := mvPolyAction O κ G
    intro g; rw [mvPolyAction_smul_def, rename_C]
  have hm_deg (m : { x // x ∈ p.support }) : m.1.sum (fun _ e ↦ e) = k * d := by
    have hdeg := ((mem_homogeneousSubmodule _ _).mp hp) (Finsupp.mem_support_iff.mp m.2)
    simpa [Finsupp.weight_apply, smul_eq_mul] using hdeg
  have hc_m (m : { x // x ∈ p.support }) :
      ⟨MvPolynomial.C (p.coeff m.1), hC_inv _⟩ ∈ invSubmodule O κ G (0 • d) := by
    simp [mem_invSubmodule]
  have hm_m (m : { x // x ∈ p.support }) :
      monomial m.1 (1 : O) ∈ homogeneousSubmodule κ O (k • d) := by
    simpa [smul_eq_mul] using hmon_mem (k * d) m.1 (hm_deg m)
  have hp_sum : Away.mk (homogeneousSubmodule κ O) hmb k p hp =
      ∑ m ∈ p.support.attach,
        algebraMap (Away (invSubmodule O κ G) b)
          (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O))
          (Away.mk (invSubmodule O κ G) hb 0 ⟨MvPolynomial.C (p.coeff m.1), hC_inv _⟩
            (hc_m m)) *
        Away.mk (homogeneousSubmodule κ O) hmb k (monomial m.1 1) (hm_m m) := by
    apply HomogeneousLocalization.val_injective
    let valHom := algebraMap (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O))
      (Localization.Away (b : MvPolynomial κ O))
    simp only [← HomogeneousLocalization.algebraMap_apply]
    change valHom _ = valHom (∑ m ∈ p.support.attach, _)
    rw [map_sum]
    have hterm (m : { x // x ∈ p.support }) :
        valHom (algebraMap (Away (invSubmodule O κ G) b)
            (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O))
            (Away.mk (invSubmodule O κ G) hb 0 ⟨MvPolynomial.C (p.coeff m.1), hC_inv _⟩
              (hc_m m)) *
          Away.mk (homogeneousSubmodule κ O) hmb k (monomial m.1 1) (hm_m m)) =
          (IsLocalization.Away.invSelf (b : MvPolynomial κ O)) ^ k *
            algebraMap (MvPolynomial κ O) (Localization.Away (b : MvPolynomial κ O))
              (monomial m.1 (p.coeff m.1)) := by
      rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mul,
        invAway_val_algebraMap_mk O κ G hb]
      change _ * (Away.mk (homogeneousSubmodule κ O) hmb k (monomial m.1 1) (hm_m m)).val = _
      rw [Away.val_mk, loc_mk_eq_invSelf_mul, pow_zero, one_mul, mul_left_comm, ← map_mul,
        C_mul_monomial, mul_one]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.mul_sum, ← map_sum,
      Finset.sum_attach p.support (fun m ↦ monomial m (p.coeff m)), ← p.as_sum]
    change (Away.mk (homogeneousSubmodule κ O) hmb k p hp).val = _
    rw [Away.val_mk, loc_mk_eq_invSelf_mul]
  rw [hp_sum]
  exact Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.mul_mem _
    (Subalgebra.algebraMap_mem _ _) (hmon_adjoin k m.1 (hm_deg m))

/-- For any homogeneous invariant `b` of degree `d`, `Away (homogeneousSubmodule κ O) b`
is a finite module over `Away (invSubmodule O κ G) b`. -/
theorem invAway_finite [Fintype κ] [Fintype G] {d : ℕ} {b : invSubalgebra O κ G}
    (hb : b ∈ invSubmodule O κ G d) :
    let _ : Algebra (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
      (Away.map (invGradedVal O κ G) b).toAlgebra
    Module.Finite (Away (invSubmodule O κ G) b)
      (Away (homogeneousSubmodule κ O) (b : MvPolynomial κ O)) :=
  @Algebra.IsIntegral.finite _ _ _ _ ((Away.map (invGradedVal O κ G) b).toAlgebra)
    (invAway_isIntegral O κ G hb) (invAway_finiteType O κ G hb)

end InvAwayFinite

end Lib.HilbertModularForms.Geometry.Engine
