module

public import Lib.HilbertModularForms.Geometry.Engine.GradedInvariantSubalgebra
import Mathlib.RingTheory.MvPolynomial
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Veronese Generators for Graded Invariant Subalgebras

For a commutative Noetherian ring `O` and a finite group `G` acting on a finite set `κ`,
constructs `D > 0`, a finite index type `T`, and generators `gens : T → invSubmodule O κ G D`
such that degree-`k` polynomials in `gens` surject onto `invSubmodule O κ G (k * D)` for all
`k ≥ 1`, and `b ^ D` lies in `Ideal.span (Set.range gens)` for all positive-degree `b`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TauCeti.GradedAlgebra

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section Veronese

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ]

lemma invSubmodule_zero_surj (b : invSubmodule O κ G 0) :
    ∃ c : O, MvPolynomial.C c = ((b : invSubalgebra O κ G) : MvPolynomial κ O) := by
  classical
  refine ⟨((b : invSubalgebra O κ G) : MvPolynomial κ O).coeff 0, ?_⟩
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [coeff_C]
    split_ifs with h0
    · exact False.elim (hm h0.symm)
    · symm
      by_contra hnz
      have hdeg := ((mem_homogeneousSubmodule _ _).mp ((mem_invSubmodule O κ G).mp b.2)) hnz
      have hsum : ∑ x ∈ m.support, m x = 0 := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
      apply hm; ext i
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hi
      have hpos := Finset.single_le_sum (f := fun k ↦ m k) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
      omega

private lemma invSubalgebra_C_mem (c : O) :
    (MvPolynomial.C c : MvPolynomial κ O) ∈ invSubalgebra O κ G := by
  let := mvPolyAction O κ G
  intro g; rw [mvPolyAction_smul_def, rename_C]

lemma invSubmodule_zero_finite : Module.Finite O ↥(invSubmodule O κ G 0) := by
  let f : O →ₗ[O] ↥(invSubmodule O κ G 0) :=
    { toFun := fun c ↦ ⟨⟨MvPolynomial.C c, invSubalgebra_C_mem O κ G c⟩,
        (mem_invSubmodule O κ G).mpr ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_C κ c))⟩
      map_add' := fun a b ↦ by apply Subtype.ext; apply Subtype.ext; simp [map_add]
      map_smul' := fun r a ↦ by
        apply Subtype.ext; apply Subtype.ext
        change MvPolynomial.C (r * a) = r • MvPolynomial.C a
        rw [smul_eq_C_mul, map_mul] }
  refine Module.Finite.of_surjective f fun b ↦ ?_
  obtain ⟨c, hc⟩ := invSubmodule_zero_surj O κ G b
  exact ⟨c, Subtype.ext (Subtype.ext hc)⟩

lemma split_weighted_prod {ι : Type} [Fintype ι] (m : ι → ℕ+) {k : ℕ} (hk : 2 ≤ k)
    (l : ι →₀ ℕ) (hl : ∑ y : ι, (m y : ℕ) * l y = k * ((Fintype.card ι + 1) * ∏ z : ι, (m z : ℕ))) :
    ∃ l₁ l₂ : ι →₀ ℕ, l = l₁ + l₂ ∧
      ∑ y : ι, (m y : ℕ) * l₁ y = (Fintype.card ι + 1) * ∏ z : ι, (m z : ℕ) ∧
      ∑ y : ι, (m y : ℕ) * l₂ y = (k - 1) * ((Fintype.card ι + 1) * ∏ z : ι, (m z : ℕ)) := by
  set P : ℕ := ∏ z : ι, (m z : ℕ)
  set D : ℕ := (Fintype.card ι + 1) * P
  have hstep : ∀ r ≤ Fintype.card ι + 1, ∃ l₁ l₂ : ι →₀ ℕ, l = l₁ + l₂ ∧
      ∑ y : ι, (m y : ℕ) * l₁ y = r * P ∧
      ∑ y : ι, (m y : ℕ) * l₂ y = k * D - r * P := by
    intro r hr
    induction r with
    | zero => exact ⟨0, l, by simp, by simp, by simpa using hl⟩
    | succ r ih =>
      obtain ⟨l₁, l₂, hl12, hw1, hw2⟩ := ih (Nat.le_of_succ_le hr)
      have hP : 0 < P := Finset.prod_pos fun z _ ↦ (m z).pos
      have hgt : Fintype.card ι * P < ∑ y : ι, (m y : ℕ) * l₂ y := by
        have hkD : 2 * D ≤ k * D := Nat.mul_le_mul_right D hk
        have hrP : r * P ≤ Fintype.card ι * P := Nat.mul_le_mul_right P (Nat.lt_succ_iff.mp hr)
        rw [hw2]
        have hD : D = (Fintype.card ι + 1) * P := rfl
        have hsub : Fintype.card ι * P + r * P < k * D := by
          have : k * D ≥ 2 * (Fintype.card ι + 1) * P := by
            calc k * D ≥ 2 * D := hkD
              _ = 2 * ((Fintype.card ι + 1) * P) := rfl
              _ = 2 * (Fintype.card ι + 1) * P := by ring
          nlinarith
        exact Nat.lt_sub_of_add_lt hsub
      have hex : ∃ y₀ : ι, P ≤ (m y₀ : ℕ) * l₂ y₀ := by
        by_contra hno
        push Not at hno
        have hsum_le : ∑ y : ι, (m y : ℕ) * l₂ y ≤ Fintype.card ι * P := by
          calc ∑ y : ι, (m y : ℕ) * l₂ y ≤ ∑ _y : ι, P := Finset.sum_le_sum fun y _ ↦ (hno y).le
            _ = Fintype.card ι * P := by simp
        omega
      obtain ⟨y₀, hy₀⟩ := hex
      have hdvd : (m y₀ : ℕ) ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ y₀)
      let q := P / (m y₀ : ℕ)
      have hq_le : q ≤ l₂ y₀ := (Nat.div_le_iff_le_mul_add_pred (m y₀).pos).mpr (by omega)
      have hmq : (m y₀ : ℕ) * q = P := Nat.mul_div_cancel' hdvd
      let step : ι →₀ ℕ := Finsupp.single y₀ q
      have hstep_le : step ≤ l₂ := fun y ↦ by
        by_cases hy : y = y₀
        · subst hy; simpa [step] using hq_le
        · simp [step, hy]
      refine ⟨l₁ + step, l₂ - step, ?_, ?_, ?_⟩
      · rw [hl12, add_assoc, add_tsub_cancel_of_le hstep_le]
      · simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hw1, step]
        rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ by simp [hy])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [hmq, add_one_mul]
      · have hsum_eq : ∑ y : ι, (m y : ℕ) * l₂ y =
            ∑ y : ι, (m y : ℕ) * (step y + (l₂ - step) y) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          congr 1; exact (add_tsub_cancel_of_le (hstep_le y)).symm
        simp only [mul_add, Finset.sum_add_distrib] at hsum_eq
        have hsP : ∑ y : ι, (m y : ℕ) * step y = P := by
          rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ by simp [step, hy])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          simp [step, hmq]
        rw [hw2, hsP] at hsum_eq
        rw [add_one_mul]
        omega
  obtain ⟨l₁, l₂, hl12, hw1, hw2⟩ := hstep (Fintype.card ι + 1) le_rfl
  refine ⟨l₁, l₂, hl12, hw1, ?_⟩
  rw [hw2, Nat.sub_mul, one_mul]

/-- Veronese degree and finite generating set for `invSubalgebra O κ G`. -/
structure GradedVeroneseData where
  D : ℕ
  hD : 0 < D
  T : Type
  fintypeT : Fintype T
  gens : T → invSubmodule O κ G D
  gradeMul_surj : ∀ k ≥ 1, ∀ b ∈ invSubmodule O κ G (k * D),
    ∃ p ∈ homogeneousSubmodule T O k,
      MvPolynomial.aeval (fun t : T ↦ ((gens t : invSubalgebra O κ G))) p = b
  pow_D_mem_span : ∀ d > 0, ∀ b : invSubalgebra O κ G, b ∈ invSubmodule O κ G d →
    b ^ D ∈ Ideal.span (Set.range fun t : T ↦ (gens t : invSubalgebra O κ G))

/-- Constructs a positive degree `D` and finite `O`-module generators `gens : T → ℬ D`
whose degree-`k` polynomials surject onto `ℬ (k * D)` for every `k ≥ 1`. -/
theorem exists_gradedVeroneseData [IsNoetherianRing O] [Fintype κ] [Finite G] :
    Nonempty (GradedVeroneseData O κ G) := by
  classical
  have : Algebra.FiniteType (invSubmodule O κ G 0) (invSubalgebra O κ G) :=
    TauCeti.GradedAlgebra.finiteType_gradeZero_left (invSubmodule O κ G)
  have : Module.Finite O ↥(invSubmodule O κ G 0) := invSubmodule_zero_finite O κ G
  obtain ⟨s, hs, hdeg⟩ := exists_finset_adjoin_eq_top_and_mem_grade_ne_zero (invSubmodule O κ G)
  choose deg hdeg_ne hdeg_mem using fun y : s ↦ hdeg y.val y.property
  let m : s → ℕ+ := fun y ↦ ⟨deg y, Nat.pos_of_ne_zero (hdeg_ne y)⟩
  let P : ℕ := ∏ z : s, (m z : ℕ)
  let D : ℕ := (Fintype.card s + 1) * P
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos fun z _ ↦ (m z).pos)
  have : Module.Finite O ↥(invSubmodule O κ G D) :=
    moduleFinite_gradedPiece_of_finiteType (invSubmodule O κ G) D
  obtain ⟨s_D, hs_D⟩ := Module.Finite.fg_top (R := O) (M := ↥(invSubmodule O κ G D))
  let T := ↥s_D
  let gens : T → invSubmodule O κ G D := Subtype.val
  let φ : MvPolynomial T O →ₐ[O] invSubalgebra O κ G :=
    MvPolynomial.aeval (fun t : T ↦ (gens t : invSubalgebra O κ G))
  have hprod_one (l : s →₀ ℕ) (hl : ∑ y : s, (m y : ℕ) * l y = D) :
      ∃ p ∈ homogeneousSubmodule T O 1, φ p = l.prod fun y e ↦ (y : invSubalgebra O κ G) ^ e := by
    have hl_mem : (l.prod fun y e ↦ (y : invSubalgebra O κ G) ^ e) ∈ invSubmodule O κ G D := by
      have hw : (∑ y : s, (m y : ℕ) * l y) = l.sum fun y e ↦ e • (m y : ℕ) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [mul_comm]
      rw [← hl, hw]
      exact SetLike.prod_pow_mem_graded (invSubmodule O κ G) (fun y : s ↦ (m y : ℕ))
        (fun y : s ↦ (y : invSubalgebra O κ G)) l fun y _ ↦ hdeg_mem y
    have hspan : (⟨l.prod fun y e ↦ (y : invSubalgebra O κ G) ^ e, hl_mem⟩ :
        invSubmodule O κ G D) ∈ Submodule.span O (s_D : Set _) := by
      rw [hs_D]; trivial
    rw [Submodule.mem_span_set'] at hspan
    obtain ⟨n, r, g, hrg⟩ := hspan
    refine ⟨∑ i : Fin n, MvPolynomial.C (r i) * MvPolynomial.X ⟨(g i).1, (g i).2⟩,
      Submodule.sum_mem _ fun i _ ↦ ?_, ?_⟩
    · exact (mem_homogeneousSubmodule _ _).mpr (by
        simpa using (isHomogeneous_C T (r i)).mul (isHomogeneous_X O ⟨(g i).1, (g i).2⟩))
    · dsimp only [φ]
      simp only [map_sum, map_mul, MvPolynomial.aeval_X]
      have hval := congrArg (fun x : invSubmodule O κ G D ↦ (x : invSubalgebra O κ G)) hrg
      simpa [Algebra.smul_def] using hval
  have hprod_surj (k : ℕ) (hk : 1 ≤ k) : ∀ l : s →₀ ℕ,
      ∑ y : s, (m y : ℕ) * l y = k * D →
      ∃ p ∈ homogeneousSubmodule T O k, φ p = l.prod fun y e ↦ (y : invSubalgebra O κ G) ^ e := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro l hl
      by_cases hk0 : k = 0
      · subst hk0; exact hprod_one l (by simpa using hl)
      · obtain ⟨l₁, l₂, hl12, hw1, hw2⟩ := split_weighted_prod m (by omega) l hl
        obtain ⟨p₁, hp₁, hφ₁⟩ := hprod_one l₁ hw1
        obtain ⟨p₂, hp₂, hφ₂⟩ := ih (Nat.pos_of_ne_zero hk0) l₂ (by simpa [D, P] using hw2)
        refine ⟨p₁ * p₂, ?_, ?_⟩
        · rw [mem_homogeneousSubmodule] at hp₁ hp₂ ⊢
          rw [add_comm k 1]
          exact hp₁.mul hp₂
        · rw [map_mul, hφ₁, hφ₂, hl12]
          exact (Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _).symm
  have hmul_surj : ∀ k ≥ 1, ∀ b ∈ invSubmodule O κ G (k * D),
      ∃ p ∈ homogeneousSubmodule T O k, φ p = b := by
    intro k hk b hb
    have hsp := span_weightedFinsuppAntidiag_eq_gradedPiece (invSubmodule O κ G) hs m hdeg_mem (k * D)
    have hb' : b ∈ Submodule.span (invSubmodule O κ G 0)
        ((fun l : s →₀ ℕ ↦ l.prod fun y e ↦ (y : invSubalgebra O κ G) ^ e) ''
          ((Finset.univ : Finset s).weightedFinsuppAntidiag m (k * D) : Set (s →₀ ℕ))) := by
      have : b ∈ (invSubmodule O κ G (k * D)) := hb
      rw [← hsp] at this
      exact this
    clear hb
    induction hb' using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨l, hl, rfl⟩
      exact hprod_surj k hk l (Finset.mem_coe.mp hl |> Finset.mem_weightedFinsuppAntidiag.mp).2
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨p₁, hp₁, rfl⟩ := ih1
      obtain ⟨p₂, hp₂, rfl⟩ := ih2
      exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, map_add _ _ _⟩
    | smul c x _ ihx =>
      obtain ⟨p, hp, rfl⟩ := ihx
      obtain ⟨c₀, hc₀⟩ := invSubmodule_zero_surj O κ G c
      refine ⟨c₀ • p, Submodule.smul_mem _ c₀ hp, ?_⟩
      rw [map_smul, Algebra.smul_def]
      change algebraMap O (invSubalgebra O κ G) c₀ * φ p = (c : invSubalgebra O κ G) * φ p
      congr 1; apply Subtype.ext; exact hc₀
  refine ⟨⟨D, hD, T, inferInstance, gens, hmul_surj, fun d hd b hb ↦ ?_⟩⟩
  have hpow_mem : b ^ D ∈ invSubmodule O κ G (d * D) := by
    rw [mul_comm, ← smul_eq_mul]; exact SetLike.pow_mem_graded D hb
  obtain ⟨p, hp, hφp⟩ := hmul_surj d hd (b ^ D) hpow_mem
  have hp_irr : p ∈ Ideal.span (Set.range (X : T → MvPolynomial T O)) := by
    rw [← MvPolynomial.irrelevant_eq_span_X, HomogeneousIdeal.toIdeal_irrelevant, RingHom.mem_ker,
      GradedRing.projZeroRingHom_apply]
    have hd0 : ((DirectSum.decompose (homogeneousSubmodule T O) p 0 :
        homogeneousSubmodule T O 0) : MvPolynomial T O) = 0 := by
      rw [DirectSum.decompose_of_mem_ne _ hp hd.ne']
    exact hd0
  have himg := Ideal.mem_map_of_mem φ.toRingHom hp_irr
  rw [Ideal.map_span] at himg
  have hrng : (φ.toRingHom '' Set.range (X : T → MvPolynomial T O)) =
      Set.range (fun t : T ↦ (gens t : invSubalgebra O κ G)) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      exists_exists_eq_and]
    dsimp only [φ]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, (MvPolynomial.aeval_X (fun t : T ↦ (gens t : invSubalgebra O κ G)) t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, MvPolynomial.aeval_X (fun t : T ↦ (gens t : invSubalgebra O κ G)) t⟩
  rw [hrng] at himg
  simpa [φ, hφp] using himg

end Veronese

end Lib.HilbertModularForms.Geometry.Engine
