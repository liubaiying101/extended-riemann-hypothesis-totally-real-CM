module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Invariant.FiniteType
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Graded Invariant Subalgebra of a Polynomial Ring

For a commutative Noetherian domain `O`, a finite group `G` acting on a finite type `κ`, and
`S = MvPolynomial κ O`, constructs the graded invariant subalgebra `B = S^G` with grading
`ℬ n = B ∩ S_n`, proves `B` is finitely generated over `O`, shows that positive-degree invariant
elements generate the radical of the irrelevant ideal of `S`, proves `Away 𝒜 b.1` is finite
over `Away ℬ b`, and constructs a degree `D > 0` with finitely many generators `gens : T_nat → ℬ D`
whose degree-`k` polynomials surject onto `ℬ (k * D)`.
-/

@[expose] public section

noncomputable section

open MvPolynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open TauCeti.MvPolynomial

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section Subalgebra

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ]

/-- Left `MulSemiringAction` of `G` on `MvPolynomial κ O` induced by `g • x` on variables. -/
@[instance_reducible]
def mvPolyAction : MulSemiringAction G (MvPolynomial κ O) where
  smul g p := MvPolynomial.rename (fun x ↦ g • x) p
  one_smul p := by
    change MvPolynomial.rename (fun x ↦ (1 : G) • x) p = p
    rw [show (fun x ↦ (1 : G) • x) = id from funext fun x ↦ one_smul G x,
      MvPolynomial.rename_id]
    rfl
  mul_smul g h p := by
    change MvPolynomial.rename (fun x ↦ (g * h) • x) p =
      MvPolynomial.rename (fun x ↦ g • x) (MvPolynomial.rename (fun x ↦ h • x) p)
    rw [MvPolynomial.rename_rename]
    congr 2; funext x; exact mul_smul g h x
  smul_zero _ := map_zero _
  smul_add _ p q := map_add _ p q
  smul_one _ := map_one _
  smul_mul _ p q := map_mul _ p q

lemma mvPolyAction_smul_def (g : G) (p : MvPolynomial κ O) :
    letI := mvPolyAction O κ G
    g • p = MvPolynomial.rename (fun x ↦ g • x) p := rfl

lemma mvPolyAction_smulCommClass :
    letI := mvPolyAction O κ G
    SMulCommClass G O (MvPolynomial κ O) := by
  let := mvPolyAction O κ G
  refine ⟨fun g c p ↦ ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul', MvPolynomial.algebraMap_eq,
    mvPolyAction_smul_def, rename_C]

/-- The invariant subalgebra `B = (MvPolynomial κ O)^G` over `O`. -/
abbrev invSubalgebra : Subalgebra O (MvPolynomial κ O) :=
  letI := mvPolyAction O κ G
  letI := mvPolyAction_smulCommClass O κ G
  FixedPoints.subalgebra O (MvPolynomial κ O) G

/-- The `n`-th graded piece of `invSubalgebra O κ G`. -/
def invSubmodule (n : ℕ) : Submodule O (invSubalgebra O κ G) where
  carrier := { b | (b : MvPolynomial κ O) ∈ homogeneousSubmodule κ O n }
  add_mem' ha hb := Submodule.add_mem (homogeneousSubmodule κ O n) ha hb
  zero_mem' := Submodule.zero_mem (homogeneousSubmodule κ O n)
  smul_mem' c x hx := by
    change c • (x : MvPolynomial κ O) ∈ homogeneousSubmodule κ O n
    exact Submodule.smul_mem _ c hx

@[simp]
lemma mem_invSubmodule {n : ℕ} {b : invSubalgebra O κ G} :
    b ∈ invSubmodule O κ G n ↔ (b : MvPolynomial κ O) ∈ homogeneousSubmodule κ O n := by
  unfold invSubmodule; rfl

instance instSetLikeGradedMonoidInvSubmodule :
    SetLike.GradedMonoid (invSubmodule O κ G) where
  one_mem := (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one κ O)
  mul_mem := @fun _i _j _x _y hx hy ↦
    (mem_homogeneousSubmodule _ _).mpr (((mem_homogeneousSubmodule _ _).mp hx).mul
      ((mem_homogeneousSubmodule _ _).mp hy))

lemma decompose_inv_mem (b : invSubalgebra O κ G) (n : ℕ) :
    ((DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O) n :
      homogeneousSubmodule κ O n) : MvPolynomial κ O) ∈ invSubalgebra O κ G := by
  let := mvPolyAction O κ G
  intro g
  have hb : g • (b : MvPolynomial κ O) = b := b.2 g
  have hcomp : g • ((DirectSum.decompose (homogeneousSubmodule κ O)
      (b : MvPolynomial κ O) n : homogeneousSubmodule κ O n) : MvPolynomial κ O) =
      ((DirectSum.decompose (homogeneousSubmodule κ O) (g • (b : MvPolynomial κ O)) n :
        homogeneousSubmodule κ O n) : MvPolynomial κ O) := by
    rw [mvPolyAction_smul_def, mvPolyAction_smul_def]
    change MvPolynomial.rename (fun x ↦ g • x)
        ((DirectSum.Decomposition.decompose' (ℳ := homogeneousSubmodule κ O)
          (b : MvPolynomial κ O) n : homogeneousSubmodule κ O n) : MvPolynomial κ O) =
      ((DirectSum.Decomposition.decompose' (ℳ := homogeneousSubmodule κ O)
        (MvPolynomial.rename (fun x ↦ g • x) (b : MvPolynomial κ O)) n :
          homogeneousSubmodule κ O n) : MvPolynomial κ O)
    rw [MvPolynomial.decomposition.decompose'_apply, MvPolynomial.decomposition.decompose'_apply]
    exact MvPolynomial.rename_homogeneousComponent n (b : MvPolynomial κ O)
  rw [hcomp, hb]

section
open Classical

private lemma invDecompose_zero_of_notMem (b : invSubalgebra O κ G) (n : ℕ)
    (hn : n ∉ (DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O)).support) :
    (⟨⟨(DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O) n :
        homogeneousSubmodule κ O n), decompose_inv_mem O κ G b n⟩,
      (DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O) n).2⟩ :
        invSubmodule O κ G n) = 0 := by
  have h0 : DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O) n = 0 :=
    DFinsupp.notMem_support_iff.mp hn
  apply Subtype.ext; apply Subtype.ext
  change ((DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O) n :
    homogeneousSubmodule κ O n) : MvPolynomial κ O) = 0
  simp [h0]

/-- Direct-sum decomposition of `invSubalgebra O κ G` into `invSubmodule O κ G n`. -/
noncomputable instance instDecompositionInvSubmodule :
    DirectSum.Decomposition (invSubmodule O κ G) where
  decompose' b :=
    ∑ n ∈ (DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O)).support,
      DirectSum.of (fun m ↦ invSubmodule O κ G m) n
        ⟨⟨(DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O) n :
            homogeneousSubmodule κ O n), decompose_inv_mem O κ G b n⟩,
          (DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O) n).2⟩
  left_inv b := by
    apply Subtype.ext
    rw [map_sum]
    change (invSubalgebra O κ G).val (∑ n ∈ _, _) = _
    rw [map_sum]
    simpa [DirectSum.coeAddMonoidHom_of] using
      DirectSum.sum_support_decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O)
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [DirectSum.coeAddMonoidHom_of]
      dsimp only
      by_cases hx0 : (x : MvPolynomial κ O) = 0
      · have : x = 0 := Subtype.ext (Subtype.ext hx0)
        subst this
        simp [DFinsupp.support_zero]
      · have hmem : i ∈ (DirectSum.decompose (homogeneousSubmodule κ O)
            ((x : invSubalgebra O κ G) : MvPolynomial κ O)).support := by
          rw [DFinsupp.mem_support_iff]
          intro h0
          exact hx0 (by simpa [h0] using (DirectSum.decompose_of_mem_same
            (homogeneousSubmodule κ O) x.2).symm)
        rw [Finset.sum_eq_single i]
        · congr 1; apply Subtype.ext; apply Subtype.ext
          exact DirectSum.decompose_of_mem_same (homogeneousSubmodule κ O) x.2
        · intro j _ hji
          have hj0 : (DirectSum.decompose (homogeneousSubmodule κ O)
              ((x : invSubalgebra O κ G) : MvPolynomial κ O) j :
                homogeneousSubmodule κ O j) = 0 := by
            rw [DirectSum.decompose_of_mem (homogeneousSubmodule κ O) x.2]
            exact DirectSum.of_eq_of_ne _ _ _ hji
          have hsub0 : (⟨⟨(DirectSum.decompose (homogeneousSubmodule κ O)
              ((x : invSubalgebra O κ G) : MvPolynomial κ O) j :
                homogeneousSubmodule κ O j), decompose_inv_mem O κ G
                  (x : invSubalgebra O κ G) j⟩, (DirectSum.decompose (homogeneousSubmodule κ O)
                    ((x : invSubalgebra O κ G) : MvPolynomial κ O) j).2⟩ :
              invSubmodule O κ G j) = 0 := by
            apply Subtype.ext; apply Subtype.ext
            simp [hj0]
          rw [hsub0, map_zero]
        · intro hnot; exact False.elim (hnot hmem)
    | add d₁ d₂ hd₁ hd₂ =>
      set a := DirectSum.coeAddMonoidHom (invSubmodule O κ G) d₁
      set b := DirectSum.coeAddMonoidHom (invSubmodule O κ G) d₂
      let S := (DirectSum.decompose (homogeneousSubmodule κ O) (a : MvPolynomial κ O)).support ∪
        (DirectSum.decompose (homogeneousSubmodule κ O) (b : MvPolynomial κ O)).support ∪
        (DirectSum.decompose (homogeneousSubmodule κ O) ((a + b : invSubalgebra O κ G) :
          MvPolynomial κ O)).support
      have expand (c : invSubalgebra O κ G)
          (hc : (DirectSum.decompose (homogeneousSubmodule κ O) (c : MvPolynomial κ O)).support ⊆
            S) :
          (∑ n ∈ (DirectSum.decompose (homogeneousSubmodule κ O) (c : MvPolynomial κ O)).support,
            DirectSum.of (fun m ↦ invSubmodule O κ G m) n
              ⟨⟨(DirectSum.decompose (homogeneousSubmodule κ O) (c : MvPolynomial κ O) n :
                  homogeneousSubmodule κ O n), decompose_inv_mem O κ G c n⟩,
                (DirectSum.decompose (homogeneousSubmodule κ O) (c : MvPolynomial κ O) n).2⟩) =
          ∑ n ∈ S, DirectSum.of (fun m ↦ invSubmodule O κ G m) n
            ⟨⟨(DirectSum.decompose (homogeneousSubmodule κ O) (c : MvPolynomial κ O) n :
                homogeneousSubmodule κ O n), decompose_inv_mem O κ G c n⟩,
              (DirectSum.decompose (homogeneousSubmodule κ O) (c : MvPolynomial κ O) n).2⟩ :=
        Finset.sum_subset hc fun n _ hn ↦ by
          rw [invDecompose_zero_of_notMem O κ G c n hn, map_zero]
      rw [map_add]
      change (∑ n ∈ (DirectSum.decompose (homogeneousSubmodule κ O)
          ((a + b : invSubalgebra O κ G) : MvPolynomial κ O)).support, _) = _
      rw [expand (a + b) Finset.subset_union_right, ← hd₁, ← hd₂]
      change _ = (∑ n ∈ (DirectSum.decompose (homogeneousSubmodule κ O)
          (a : MvPolynomial κ O)).support, _) +
        (∑ n ∈ (DirectSum.decompose (homogeneousSubmodule κ O)
          (b : MvPolynomial κ O)).support, _)
      rw [expand a (Finset.subset_union_left.trans Finset.subset_union_left),
        expand b (Finset.subset_union_right.trans Finset.subset_union_left),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← map_add (DirectSum.of (fun m ↦ invSubmodule O κ G m) n)]
      congr 1
      apply Subtype.ext; apply Subtype.ext
      change ((DirectSum.decompose (homogeneousSubmodule κ O)
        ((a : MvPolynomial κ O) + (b : MvPolynomial κ O)) n :
          homogeneousSubmodule κ O n) : MvPolynomial κ O) = _
      rw [DirectSum.decompose_add, DirectSum.add_apply]
      rfl

end

instance instGradedRingInvSubmodule : GradedRing (invSubmodule O κ G) where

/-- The graded ring inclusion `invSubmodule O κ G →+*ᵍ homogeneousSubmodule κ O`. -/
def invGradedVal : invSubmodule O κ G →+*ᵍ homogeneousSubmodule κ O where
  toRingHom := (invSubalgebra O κ G).val.toRingHom
  map_mem hx := by simpa using hx

instance instIsDomainInvSubalgebra [IsDomain O] : IsDomain (invSubalgebra O κ G) :=
  inferInstance

instance instFiniteTypeInvSubalgebra [IsNoetherianRing O] [Fintype κ] [Finite G] :
    Algebra.FiniteType O (invSubalgebra O κ G) :=
  letI := mvPolyAction O κ G
  letI := mvPolyAction_smulCommClass O κ G
  TauCeti.FixedPoints.finiteType_subalgebra O (MvPolynomial κ O) G

end Subalgebra

section IrrelevantRadical

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ] [Fintype G]

omit [Fintype G] in
private lemma inv_poly_coeff_mem (k : κ) (s : Finset G) (j : ℕ) :
    (∏ g ∈ s, (Polynomial.X - Polynomial.C (X (g • k) : MvPolynomial κ O))).coeff j ∈
      homogeneousSubmodule κ O (if j ≤ s.card then s.card - j else 0) := by
  classical
  induction s using Finset.induction generalizing j with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Polynomial.coeff_one]
    by_cases hj : j = 0
    · subst hj
      simpa using (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one κ O)
    · simp only [hj, ↓reduceIte]
      split_ifs with hle
      · exact False.elim (hj (Nat.le_zero.mp hle))
      · exact Submodule.zero_mem _
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg]
    set P := ∏ h ∈ s, (Polynomial.X - Polynomial.C (X (h • k) : MvPolynomial κ O))
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [zero_le, ↓reduceIte, tsub_zero, Polynomial.coeff_X_mul_zero, zero_sub]
      refine neg_mem ?_
      have h0 := ih 0
      simp only [zero_le, ↓reduceIte, tsub_zero] at h0
      rw [Nat.add_comm]
      exact SetLike.mul_mem_graded ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X O (g • k))) h0
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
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
          rw [show s.card - j' = 1 + (s.card - (j' + 1)) from by omega]
          exact SetLike.mul_mem_graded
            ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X O (g • k))) hP2
        · have hgt : s.card < j' + 1 := Nat.lt_of_not_le h2
          have hdeg : P.natDegree ≤ s.card := by
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            have hle1 : ∀ h : G, (Polynomial.X - Polynomial.C (X (h • k) : MvPolynomial κ O)).natDegree ≤ 1 :=
              fun h ↦ (Polynomial.natDegree_sub_le _ _).trans
                (max_le Polynomial.natDegree_X_le (by simp))
            exact (Finset.sum_le_card_nsmul _ _ 1 fun h _ ↦ hle1 h).trans (by simp)
          have hc0 : P.coeff (j' + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)
          rw [hc0, mul_zero]
          exact Submodule.zero_mem _
      · have hgt : s.card + 1 < j' + 1 := Nat.lt_of_not_le hle
        have hdeg : P.natDegree ≤ s.card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have hle1 : ∀ h : G, (Polynomial.X - Polynomial.C (X (h • k) : MvPolynomial κ O)).natDegree ≤ 1 :=
            fun h ↦ (Polynomial.natDegree_sub_le _ _).trans
              (max_le Polynomial.natDegree_X_le (by simp))
          exact (Finset.sum_le_card_nsmul _ _ 1 fun h _ ↦ hle1 h).trans (by simp)
        have hc1 : P.coeff j' = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
        have hc2 : P.coeff (j' + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
        rw [hc1, hc2, mul_zero, sub_zero]
        exact Submodule.zero_mem _

private lemma inv_poly_coeff_invariant (k : κ) (j : ℕ) :
    (∏ g : G, (Polynomial.X - Polynomial.C (X (g • k) : MvPolynomial κ O))).coeff j ∈
      invSubalgebra O κ G := by
  let := mvPolyAction O κ G
  intro h
  have hmap : Polynomial.map (MulSemiringAction.toRingHom G (MvPolynomial κ O) h)
      (∏ g : G, (Polynomial.X - Polynomial.C (X (g • k) : MvPolynomial κ O))) =
      ∏ g : G, (Polynomial.X - Polynomial.C (X (g • k) : MvPolynomial κ O)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun g _ ↦ h * g) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ mul_left_cancel heq) (fun g _ ↦ ⟨h⁻¹ * g, Finset.mem_univ _, by simp⟩)
      fun g _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    change h • (X (g • k) : MvPolynomial κ O) = X ((h * g) • k)
    rw [mvPolyAction_smul_def, rename_X, mul_smul]
  have hc := congrArg (fun p : Polynomial (MvPolynomial κ O) ↦ p.coeff j) hmap
  simpa [Polynomial.coeff_map] using hc

/-- For every variable `k : κ`, `(X k)^|G|` belongs to the ideal of `MvPolynomial κ O` generated
by homogeneous invariants of positive degree. -/
theorem pow_card_X_mem_span_inv_pos (k : κ) :
    (X k : MvPolynomial κ O) ^ Fintype.card G ∈
      Ideal.span { p : MvPolynomial κ O | ∃ b : invSubalgebra O κ G, ∃ d > 0,
        b ∈ invSubmodule O κ G d ∧ (b : MvPolynomial κ O) = p } := by
  classical
  rcases subsingleton_or_nontrivial O with hsub | hnt
  · have : (X k : MvPolynomial κ O) ^ Fintype.card G = 0 := Subsingleton.elim _ _
    rw [this]
    exact Ideal.zero_mem _
  set P : Polynomial (MvPolynomial κ O) :=
    ∏ g : G, (Polynomial.X - Polynomial.C (X (g • k) : MvPolynomial κ O))
  have heval : P.eval (X k : MvPolynomial κ O) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp)
  have hdeg : P.natDegree ≤ Fintype.card G := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp
  have hmonic : P.coeff (Fintype.card G) = 1 := by
    have hm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun g _ ↦ Polynomial.monic_X_sub_C _
    have hnd : P.natDegree = Fintype.card G := by
      rw [Polynomial.natDegree_prod' _ _ (by simp [Polynomial.monic_X_sub_C])]
      simp
    rw [← hnd]
    exact hm.leadingCoeff
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, hmonic,
    one_mul] at heval
  have hpow : (X k : MvPolynomial κ O) ^ Fintype.card G =
      - ∑ j ∈ Finset.range (Fintype.card G), P.coeff j * (X k : MvPolynomial κ O) ^ j :=
    eq_neg_of_add_eq_zero_right heval
  rw [hpow]
  refine Submodule.neg_mem _ (Ideal.sum_mem _ fun j hj ↦ ?_)
  have hjlt : j < Fintype.card G := Finset.mem_range.mp hj
  refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
  refine ⟨⟨P.coeff j, inv_poly_coeff_invariant O κ G k j⟩, Fintype.card G - j,
    Nat.sub_pos_of_lt hjlt, ?_, rfl⟩
  rw [mem_invSubmodule]
  have hm := inv_poly_coeff_mem O κ G k Finset.univ j
  dsimp only [P] at hm ⊢
  simpa only [Finset.card_univ, hjlt.le, ↓reduceIte] using hm

/-- Positive-degree homogeneous invariants cover `Proj (homogeneousSubmodule κ O)`. -/
theorem iSup_basicOpen_inv_eq_top :
    ⨆ i : Σ d : ℕ+, invSubmodule O κ G d,
      Proj.basicOpen (homogeneousSubmodule κ O) (i.2.1 : MvPolynomial κ O) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hcov : ⨆ k : κ, Proj.basicOpen (homogeneousSubmodule κ O) (X k) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_X κ O).le
  obtain ⟨k, hxk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ TopologicalSpace.Opens.mem_top x)
  have hpow_not : (X k : MvPolynomial κ O) ^ Fintype.card G ∉ x.asHomogeneousIdeal :=
    fun hmem ↦ hxk (x.isPrime.mem_of_pow_mem _ hmem)
  have hnot_sub : ¬ ({ p : MvPolynomial κ O | ∃ b : invSubalgebra O κ G, ∃ d > 0,
      b ∈ invSubmodule O κ G d ∧ (b : MvPolynomial κ O) = p } ⊆ (x.asHomogeneousIdeal : Set _)) := by
    intro hsub
    exact hpow_not (Ideal.span_le.mpr hsub (pow_card_X_mem_span_inv_pos O κ G k))
  rw [Set.not_subset] at hnot_sub
  obtain ⟨_, ⟨b, d, hd, hb, rfl⟩, hnot⟩ := hnot_sub
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨d, hd⟩, ⟨b, hb⟩⟩, hnot⟩

end IrrelevantRadical

end Lib.HilbertModularForms.Geometry.Engine
