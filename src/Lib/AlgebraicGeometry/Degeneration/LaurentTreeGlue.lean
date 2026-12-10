module

public import TauCeti.Analysis.Normed.Group.Quotient
public import TauCeti.RingTheory.Affinoid.Continuity
public import TauCeti.RingTheory.Affinoid.LaurentFraction.Basic
public import TauCeti.RingTheory.Affinoid.MaximalSpectrum
public import TauCeti.RingTheory.Affinoid.PowerBounded
public import TauCeti.RingTheory.Affinoid.SupSeminorm
import Mathlib.Tactic.TypeStar

/-!
# Empty-Leaf Detection and Binary Laurent Tree Descent

1. **Empty-leaf detection for unit-ideal covers**: `subsingleton_of_forall_pointNorm_le` and
   `subsingleton_of_norm_lt_one_span_eq_top`.
2. **Inductive binary Laurent refinement & standard-cover descent**: `LaurentCutDescends`,
   `OnLaurentLeaves`, `laurent_cut_induction_on`, `laurent_cut_induction`, and
   `laurent_standardCover_descent`.
3. Re-exports `exists_uniform_laurent_split_eps` and `exists_uniform_laurent_split` from
   `Lib.AlgebraicGeometry.Degeneration.LaurentUniformSplit`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open TauCeti

local notation "L(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → _)
local notation "G(" f ")" => LaurentFraction (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ f)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private theorem pointNorm_sum_lt_one {B : Type*} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (x : MaximalSpectrum B) {ι : Type*} (s : Finset ι)
    (g : ι → B) (hg : ∀ i ∈ s, pointNorm K x (g i) < 1) :
    pointNorm K x (∑ i ∈ s, g i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hB.pointNorm_add_le x (g a) _).trans_lt <|
      max_lt (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Empty-leaf criterion from pointwise norm bounds**: if `T` generates the unit ideal of `A`
and a Bezout relation `∑ t : T, c t * t.1 = 1` satisfies `|φ(t)(x)| ≤ M` and
`|φ(c t)(x)| * M < 1` at every classical point `x` of `B`, then `B` is the zero ring. -/
theorem subsingleton_of_forall_pointNorm_le
    {A : Type*} [CommRing A] [Algebra K A]
    {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) {T : Finset A} (_hspan : Ideal.span (T : Set A) = ⊤)
    (φ : A →ₐ[K] B) {M : ℝ} (_hM : 0 < M)
    (hsmall : ∀ t : T, ∀ x : MaximalSpectrum B, pointNorm K x (φ t.1) ≤ M)
    (hM_small : ∃ c : T → A, (∑ t : T, c t * t.1 = 1) ∧
      ∀ t : T, ∀ x : MaximalSpectrum B, pointNorm K x (φ (c t)) * M < 1) :
    Subsingleton B := by
  rcases subsingleton_or_nontrivial B with hsub | _
  · exact hsub
  obtain ⟨c, hc_sum, hc_lt⟩ := hM_small
  let x : MaximalSpectrum B := Classical.arbitrary _
  have h1 : pointNorm K x (1 : B) < 1 := by
    have hphi : (1 : B) = ∑ t : T, φ (c t) * φ t.1 := by
      simpa only [map_sum, map_mul, map_one] using (congrArg φ hc_sum).symm
    rw [hphi]
    refine pointNorm_sum_lt_one hB x Finset.univ (fun t : T ↦ φ (c t) * φ t.1) fun t _ ↦ ?_
    rw [hB.pointNorm_mul]
    exact (mul_le_mul_of_nonneg_left (hsmall t x) (pointNorm_nonneg _)).trans_lt (hc_lt t x)
  rw [pointNorm_one] at h1
  exact False.elim (lt_irrefl (1 : ℝ) h1)

/-- **Uniform empty-leaf radius for a unit-ideal cover**: given `T : Finset A` generating the
unit ideal, there is a nonzero scalar `r : Kˣ` depending only on `A` and `T` such that any
affinoid `K`-algebra `B` receiving `φ : A →ₐ[K] B` with every `φ(r • t)` power-bounded is
the zero ring. -/
theorem subsingleton_of_norm_lt_one_span_eq_top
    {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) {T : Finset A} (hspan : Ideal.span (T : Set A) = ⊤) :
    ∃ r : Kˣ, ∀ {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
      [CompleteSpace B], IsAffinoidAlgebra K B → ∀ (φ : A →ₐ[K] B),
      (∀ t : T, Huber.IsPowerBounded (φ ((r : K) • t.1))) → Subsingleton B := by
  classical
  have h1 : (1 : A) ∈ Ideal.span (T : Set A) := hspan ▸ Submodule.mem_top
  obtain ⟨g, _, hg_sum⟩ := Submodule.mem_span_finset.mp h1
  let c : T → A := fun t ↦ g t.1
  have hc_sum : ∑ t : T, c t * t.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach T (fun x ↦ g x * x)]
    simpa [smul_eq_mul] using hg_sum
  let C : ℝ := ∑ t : T, ‖c t‖ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC_pos) hϖ1
  let ϖu : Kˣ := Units.mk0 ϖ (norm_pos_iff.mp hϖ0)
  let r : Kˣ := (ϖu ^ k)⁻¹
  refine ⟨r, fun {B} _ _ _ _ hB φ hpb ↦ ?_⟩
  let M : ℝ := ‖((r⁻¹ : Kˣ) : K)‖
  have hM_pos : 0 < M := norm_pos_iff.mpr (Units.ne_zero _)
  have hsmall : ∀ t : T, ∀ x : MaximalSpectrum B, pointNorm K x (φ t.1) ≤ M := fun t x ↦ by
    have hle1 := (hB.isPowerBounded_iff_forall_pointNorm_le_one.mp (hpb t)) x
    rw [map_smul, MaximalSpectrum.pointNorm_smul] at hle1
    have hr0 : 0 < ‖(r : K)‖ := norm_pos_iff.mpr r.ne_zero
    calc pointNorm K x (φ t.1) = ‖(r : K)‖⁻¹ * (‖(r : K)‖ * pointNorm K x (φ t.1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
      _ ≤ ‖(r : K)‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = M := by simp [M]
  have hM_small : ∀ t : T, ∀ x : MaximalSpectrum B, pointNorm K x (φ (c t)) * M < 1 := fun t x ↦ by
    have hpt : pointNorm K x (φ (c t)) < C := by
      calc pointNorm K x (φ (c t)) = pointNorm K (hB.maximalSpectrumComap φ x) (c t) :=
            (hB.pointNorm_maximalSpectrumComap φ x (c t)).symm
        _ ≤ ‖c t‖ := hA.pointNorm_le_norm _ _
        _ ≤ ∑ s : T, ‖c s‖ := Finset.single_le_sum (fun s _ ↦ norm_nonneg (c s)) (Finset.mem_univ t)
        _ < C := lt_add_one _
    have hCM : C * M < 1 := by
      have hM_eq : M = ‖ϖ‖ ^ k := by simp [M, r, ϖu]
      rw [hM_eq, mul_comm]
      exact (lt_div_iff₀ hC_pos).mp (by simpa [one_div] using hk)
    exact (mul_lt_mul_of_pos_right hpt hM_pos).trans hCM
  exact subsingleton_of_forall_pointNorm_le hB hspan φ hM_pos hsmall ⟨c, hc_sum, hM_small⟩

universe u

variable (K) in
/-- Descent hypothesis across every 2-piece Laurent cut for a property `P` of affinoid
`K`-algebras over `A`. -/
abbrev LaurentCutDescends (A : Type u) [CommRing A] [Algebra K A]
    (P : ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B],
      IsAffinoidAlgebra K B → (A →ₐ[K] B) → Prop) : Prop :=
  ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) (g : B),
    (letI := (hB.isRestricted_subring (τ := Fin 1)).isClosed_ideal
      (laurentFractionIdeal (fun _ : Fin 1 ↦ g) (Fin.elim0 : Fin 0 → B))
     P (LaurentFraction (fun _ : Fin 1 ↦ g) (Fin.elim0 : Fin 0 → B))
       (LaurentFraction.isAffinoidAlgebra hB _ _) ((IsScalarTower.toAlgHom K B _).comp φ)) →
    (letI := (hB.isRestricted_subring (τ := Fin 1)).isClosed_ideal
      (laurentFractionIdeal (Fin.elim0 : Fin 0 → B) (fun _ : Fin 1 ↦ g))
     P (LaurentFraction (Fin.elim0 : Fin 0 → B) (fun _ : Fin 1 ↦ g))
       (LaurentFraction.isAffinoidAlgebra hB _ _) ((IsScalarTower.toAlgHom K B _).comp φ)) →
    P B hB φ

variable (K) in
/-- `OnLaurentLeaves K A fs P` asserts that `P` holds on every affinoid `K`-algebra `(B, hB, φ)`
satisfying the binary Laurent leaf condition for every `f ∈ fs`. -/
abbrev OnLaurentLeaves (A : Type u) [CommRing A] [Algebra K A] (fs : List A)
    (P : ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B],
      IsAffinoidAlgebra K B → (A →ₐ[K] B) → Prop) : Prop :=
  ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B),
    (∀ f ∈ fs, Huber.IsPowerBounded (φ f) ∨ (IsUnit (φ f) ∧ Huber.IsPowerBounded (Ring.inverse (φ f)))) →
    P B hB φ

private theorem isPowerBounded_or_unit_map {B : Type u} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B] (hB : IsAffinoidAlgebra K B)
    {C : Type u} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C] [CompleteSpace C]
    (hC : IsAffinoidAlgebra K C) (ψ : B →ₐ[K] C) {x : B}
    (hx : Huber.IsPowerBounded x ∨ (IsUnit x ∧ Huber.IsPowerBounded (Ring.inverse x))) :
    Huber.IsPowerBounded (ψ x) ∨ (IsUnit (ψ x) ∧ Huber.IsPowerBounded (Ring.inverse (ψ x))) := by
  have := hB.isNoetherianRing
  rcases hx with hpb | ⟨hu, hinv⟩
  · exact Or.inl (hC.isPowerBounded_map ψ hpb)
  · refine Or.inr ⟨hu.map ψ, ?_⟩
    rw [← hu.map_ringInverse ψ]
    exact hC.isPowerBounded_map ψ hinv

private theorem laurent_cut_induction_aux {A : Type u} [CommRing A] [Algebra K A]
    (fs : List A) :
    ∀ {P : ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B],
      IsAffinoidAlgebra K B → (A →ₐ[K] B) → Prop},
    LaurentCutDescends K A P → OnLaurentLeaves K A fs P →
    ∀ {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
      (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B), P B hB φ := by
  induction fs with
  | nil =>
    intro P _ hleaves B _ _ _ _ hB φ
    exact hleaves B hB φ (by simp)
  | cons f₀ fs ih =>
    intro P hdesc hleaves B _ _ _ _ hB φ
    let Q : ∀ (C : Type u) [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
        [CompleteSpace C], IsAffinoidAlgebra K C → (A →ₐ[K] C) → Prop :=
      fun C _ _ _ _ _ ψ ↦
        (Huber.IsPowerBounded (ψ f₀) ∨
          (IsUnit (ψ f₀) ∧ Huber.IsPowerBounded (Ring.inverse (ψ f₀)))) → P C ‹_› ψ
    have hQ_desc : LaurentCutDescends K A Q := fun C _ _ _ _ hC ψ g hL hG h0 ↦ by
      have := (hC.isRestricted_subring (τ := Fin 1)).isClosed_ideal
        (laurentFractionIdeal (fun _ : Fin 1 ↦ g) (Fin.elim0 : Fin 0 → C))
      have := (hC.isRestricted_subring (τ := Fin 1)).isClosed_ideal
        (laurentFractionIdeal (Fin.elim0 : Fin 0 → C) (fun _ : Fin 1 ↦ g))
      exact hdesc C hC ψ g
        (hL (isPowerBounded_or_unit_map hC (LaurentFraction.isAffinoidAlgebra hC _ _)
          (IsScalarTower.toAlgHom K C _) h0))
        (hG (isPowerBounded_or_unit_map hC (LaurentFraction.isAffinoidAlgebra hC _ _)
          (IsScalarTower.toAlgHom K C _) h0))
    have hQ_leaves : OnLaurentLeaves K A fs Q := fun C _ _ _ _ hC ψ hfs h0 ↦
      hleaves C hC ψ fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact h0
        · exact hfs f hf'
    have := (hB.isRestricted_subring (τ := Fin 1)).isClosed_ideal
      (laurentFractionIdeal (fun _ : Fin 1 ↦ φ f₀) (Fin.elim0 : Fin 0 → B))
    have := (hB.isRestricted_subring (τ := Fin 1)).isClosed_ideal
      (laurentFractionIdeal (Fin.elim0 : Fin 0 → B) (fun _ : Fin 1 ↦ φ f₀))
    have hL : P (L(φ f₀)) (LaurentFraction.isAffinoidAlgebra hB _ _)
        ((IsScalarTower.toAlgHom K B _).comp φ) :=
      ih hQ_desc hQ_leaves (LaurentFraction.isAffinoidAlgebra hB _ _)
        ((IsScalarTower.toAlgHom K B _).comp φ)
        (Or.inl (LaurentFraction.isPowerBounded_algebraMap (f := fun _ : Fin 1 ↦ φ f₀)
          (g := Fin.elim0) 0))
    have hG : P (G(φ f₀)) (LaurentFraction.isAffinoidAlgebra hB _ _)
        ((IsScalarTower.toAlgHom K B _).comp φ) :=
      ih hQ_desc hQ_leaves (LaurentFraction.isAffinoidAlgebra hB _ _)
        ((IsScalarTower.toAlgHom K B _).comp φ)
        (Or.inr ⟨LaurentFraction.isUnit_algebraMap (f := Fin.elim0)
            (g := fun _ : Fin 1 ↦ φ f₀) 0,
          LaurentFraction.isPowerBounded_inverse_algebraMap (f := Fin.elim0)
            (g := fun _ : Fin 1 ↦ φ f₀) 0⟩)
    exact hdesc B hB φ (φ f₀) hL hG

/-- **Inductive binary Laurent refinement (general base)**: if `P` descends across every 2-piece
Laurent cut and holds on all leaves cut by `fs : List A`, then `P` holds at `(B, hB, φ)`. -/
theorem laurent_cut_induction_on {A : Type u} [CommRing A] [Algebra K A]
    {P : ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B],
      IsAffinoidAlgebra K B → (A →ₐ[K] B) → Prop}
    (hdesc : LaurentCutDescends K A P) (fs : List A) (hleaves : OnLaurentLeaves K A fs P)
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) : P B hB φ :=
  laurent_cut_induction_aux fs hdesc hleaves hB φ

/-- **Inductive binary Laurent refinement**: if `P` descends across every 2-piece Laurent cut
and holds on every leaf of the binary Laurent tree cut by `fs : List A`, then `P A hA (AlgHom.id K A)`
holds. -/
theorem laurent_cut_induction {A : Type u} [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] (hA : IsAffinoidAlgebra K A)
    {P : ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B],
      IsAffinoidAlgebra K B → (A →ₐ[K] B) → Prop}
    (hdesc : LaurentCutDescends K A P) (fs : List A) (hleaves : OnLaurentLeaves K A fs P) :
    P A hA (AlgHom.id K A) :=
  laurent_cut_induction_on hdesc fs hleaves hA (AlgHom.id K A)

private theorem exists_max_isPowerBounded_ratio {A : Type u} {C : Type*} [CommRing C]
    [TopologicalSpace C] (Φ : A → C) (h1 : Huber.IsPowerBounded (1 : C))
    (hmul : ∀ {x y : C}, Huber.IsPowerBounded x → Huber.IsPowerBounded y → Huber.IsPowerBounded (x * y))
    (l : List A) (hl : l ≠ []) (hu : ∀ a ∈ l, IsUnit (Φ a))
    (htot : ∀ a ∈ l, ∀ b ∈ l,
      Huber.IsPowerBounded (Φ a * Ring.inverse (Φ b)) ∨
      Huber.IsPowerBounded (Φ b * Ring.inverse (Φ a))) :
    ∃ m ∈ l, ∀ a ∈ l, Huber.IsPowerBounded (Φ a * Ring.inverse (Φ m)) := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    rcases eq_or_ne t [] with rfl | ht
    · refine ⟨a, List.mem_singleton_self a, fun b hb ↦ ?_⟩
      rw [List.mem_singleton.mp hb, Ring.mul_inverse_cancel _ (hu a (List.mem_singleton_self a))]
      exact h1
    · obtain ⟨m, hm, htm⟩ := ih ht (fun b hb ↦ hu b (List.mem_cons_of_mem a hb))
        (fun x hx y hy ↦ htot x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      rcases htot a List.mem_cons_self m (List.mem_cons_of_mem a hm) with ham | hma
      · refine ⟨m, List.mem_cons_of_mem a hm, fun b hb ↦ ?_⟩
        rcases List.mem_cons.mp hb with hb_eq | hb'
        · exact hb_eq ▸ ham
        · exact htm b hb'
      · refine ⟨a, List.mem_cons_self, fun b hb ↦ ?_⟩
        rcases List.mem_cons.mp hb with hb_eq | hb'
        · rw [hb_eq, Ring.mul_inverse_cancel _ (hu a List.mem_cons_self)]
          exact h1
        · have hprod := hmul (htm b hb') hma
          rwa [mul_assoc, ← mul_assoc (Ring.inverse (Φ m)),
            Ring.inverse_mul_cancel _ (hu m (List.mem_cons_of_mem a hm)), one_mul] at hprod

private theorem ringInverse_eq_of_mul_eq_one {R : Type*} [CommRing R] {x y : R}
    (hx : IsUnit x) (hxy : x * y = 1) : Ring.inverse x = y := by
  rw [← one_mul y, ← Ring.inverse_mul_cancel x hx, mul_assoc, hxy, mul_one]

/-- **Standard-cover descent by iterated 2-piece Laurent cuts**: given `T : Finset A` generating
the unit ideal, if `P` descends across every 2-piece Laurent cut, holds on every subsingleton
affinoid `K`-algebra, and holds whenever `φ` factors through a standard rational domain `R(T / t)`
(`IsUnit (φ t)` and `IsPowerBounded (φ t' * (φ t)⁻¹)` for all `t' ∈ T`), then
`P A hA (AlgHom.id K A)` holds. -/
theorem laurent_standardCover_descent {A : Type u} [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] (hA : IsAffinoidAlgebra K A)
    {P : ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B],
      IsAffinoidAlgebra K B → (A →ₐ[K] B) → Prop}
    (hdesc : LaurentCutDescends K A P)
    (hsub : ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
      [CompleteSpace B] (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B), Subsingleton B → P B hB φ)
    {T : Finset A} (hspan : Ideal.span (T : Set A) = ⊤)
    (hrat : ∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
      [CompleteSpace B] (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) (t : T),
      IsUnit (φ t.1) → (∀ t' ∈ T, Huber.IsPowerBounded (φ t' * Ring.inverse (φ t.1))) → P B hB φ) :
    P A hA (AlgHom.id K A) := by
  classical
  obtain ⟨r, hr⟩ := subsingleton_of_norm_lt_one_span_eq_top hA hspan
  refine laurent_cut_induction hA hdesc (T.toList.map fun t ↦ (r : K) • t) ?_
  intro B _ _ _ _ hB φ hleaf
  by_cases hall : ∀ t : T, Huber.IsPowerBounded (φ ((r : K) • t.1))
  · exact hsub B hB φ (hr hB φ hall)
  · push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
    let S : Finset A := T.filter fun t ↦
      IsUnit (φ ((r : K) • t)) ∧ Huber.IsPowerBounded (Ring.inverse (φ ((r : K) • t)))
    have ht₀_S : t₀.1 ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨t₀.2, ?_⟩
      rcases hleaf ((r : K) • t₀.1) (List.mem_map.mpr ⟨t₀.1, Finset.mem_toList.mpr t₀.2, rfl⟩) with
        hpb | hbu
      · exact False.elim (ht₀ hpb)
      · exact hbu
    have hS_ne : S.Nonempty := ⟨t₀.1, ht₀_S⟩
    have hS_unit : ∀ t ∈ S, IsUnit (φ t) := fun t ht ↦ by
      have hu : IsUnit (φ ((r : K) • t)) := (Finset.mem_filter.mp ht).2.1
      rw [map_smul, Algebra.smul_def] at hu
      exact (IsUnit.mul_iff.mp hu).2
    have hnotS_pb : ∀ t' ∈ T, t' ∉ S → Huber.IsPowerBounded (φ ((r : K) • t')) := fun t' ht' hnt' ↦ by
      rcases hleaf ((r : K) • t') (List.mem_map.mpr ⟨t', Finset.mem_toList.mpr ht', rfl⟩) with hpb | hbu
      · exact hpb
      · exact False.elim (hnt' (Finset.mem_filter.mpr ⟨ht', hbu⟩))
    let PB : ∀ (C : Type u) [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
        [CompleteSpace C], IsAffinoidAlgebra K C → (B →ₐ[K] C) → Prop :=
      fun C _ _ _ _ hC ψ ↦ P C hC (ψ.comp φ)
    have hPB_desc : LaurentCutDescends K B PB := fun C _ _ _ _ hC ψ g hL hG ↦ by
      have := (hC.isRestricted_subring (τ := Fin 1)).isClosed_ideal
        (laurentFractionIdeal (fun _ : Fin 1 ↦ g) (Fin.elim0 : Fin 0 → C))
      have := (hC.isRestricted_subring (τ := Fin 1)).isClosed_ideal
        (laurentFractionIdeal (Fin.elim0 : Fin 0 → C) (fun _ : Fin 1 ↦ g))
      exact hdesc C hC (ψ.comp φ) g (by simpa [PB, AlgHom.comp_assoc] using hL)
        (by simpa [PB, AlgHom.comp_assoc] using hG)
    let ratios : List B := (S.product S).toList.map fun p ↦ φ p.1 * Ring.inverse (φ p.2)
    refine laurent_cut_induction hB hPB_desc ratios fun C _ _ _ _ hC ψ hC_leaf ↦ ?_
    let Φ : A →ₐ[K] C := ψ.comp φ
    have := hB.isNoetherianRing
    have hΦ_unit : ∀ t ∈ S, IsUnit (Φ t) := fun t ht ↦ (hS_unit t ht).map ψ
    have hC_tot : ∀ a ∈ S.toList, ∀ b ∈ S.toList,
        Huber.IsPowerBounded (Φ a * Ring.inverse (Φ b)) ∨
        Huber.IsPowerBounded (Φ b * Ring.inverse (Φ a)) := fun a ha b hb ↦ by
      have ha' := Finset.mem_toList.mp ha
      have hb' := Finset.mem_toList.mp hb
      have hmem : φ a * Ring.inverse (φ b) ∈ ratios :=
        List.mem_map.mpr ⟨(a, b), Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨ha', hb'⟩), rfl⟩
      rcases hC_leaf _ hmem with h1 | ⟨_, h2⟩
      · refine Or.inl ?_
        rwa [map_mul, (hS_unit b hb').map_ringInverse ψ] at h1
      · refine Or.inr ?_
        have hψab : ψ (φ a * Ring.inverse (φ b)) = Φ a * Ring.inverse (Φ b) := by
          rw [map_mul, (hS_unit b hb').map_ringInverse ψ]; rfl
        rw [hψab] at h2
        have hinv : Ring.inverse (Φ a * Ring.inverse (Φ b)) = Φ b * Ring.inverse (Φ a) := by
          refine ringInverse_eq_of_mul_eq_one ((hΦ_unit a ha').mul (hΦ_unit b hb').ringInverse) ?_
          calc (Φ a * Ring.inverse (Φ b)) * (Φ b * Ring.inverse (Φ a))
              = Φ a * (Ring.inverse (Φ b) * Φ b) * Ring.inverse (Φ a) := by ring
            _ = Φ a * 1 * Ring.inverse (Φ a) := by rw [Ring.inverse_mul_cancel _ (hΦ_unit b hb')]
            _ = 1 := by rw [mul_one, Ring.mul_inverse_cancel _ (hΦ_unit a ha')]
        rwa [hinv] at h2
    obtain ⟨t_max, ht_max_list, ht_max_dom⟩ := exists_max_isPowerBounded_ratio Φ
      Huber.isPowerBounded_one (fun hx hy ↦ hx.mul hy) S.toList
      (by simpa [Finset.toList_eq_nil] using hS_ne.ne_empty)
      (fun a ha ↦ hΦ_unit a (Finset.mem_toList.mp ha)) hC_tot
    have ht_max_S : t_max ∈ S := Finset.mem_toList.mp ht_max_list
    have ht_max_T : t_max ∈ T := (Finset.mem_filter.mp ht_max_S).1
    refine hrat C hC Φ ⟨t_max, ht_max_T⟩ (hΦ_unit t_max ht_max_S) fun t' ht' ↦ ?_
    by_cases ht'_S : t' ∈ S
    · exact ht_max_dom t' (Finset.mem_toList.mpr ht'_S)
    · have ht'_pb : Huber.IsPowerBounded (φ ((r : K) • t')) := hnotS_pb t' ht' ht'_S
      have htmax_inv : Huber.IsPowerBounded (Ring.inverse (φ ((r : K) • t_max))) :=
        (Finset.mem_filter.mp ht_max_S).2.2
      have hprod_B : Huber.IsPowerBounded (φ t' * Ring.inverse (φ t_max)) := by
        have hr_unit : IsUnit (algebraMap K B (r : K)) := r.isUnit.map (algebraMap K B)
        have hrt : φ ((r : K) • t_max) = algebraMap K B (r : K) * φ t_max := by
          rw [map_smul, Algebra.smul_def]
        have hinv : Ring.inverse (φ ((r : K) • t_max)) =
            algebraMap K B ((r⁻¹ : Kˣ) : K) * Ring.inverse (φ t_max) := by
          refine ringInverse_eq_of_mul_eq_one (hrt ▸ hr_unit.mul (hS_unit t_max ht_max_S)) ?_
          calc φ ((r : K) • t_max) * (algebraMap K B ((r⁻¹ : Kˣ) : K) * Ring.inverse (φ t_max))
              = (algebraMap K B (r : K) * algebraMap K B ((r⁻¹ : Kˣ) : K)) *
                  (φ t_max * Ring.inverse (φ t_max)) := by rw [hrt]; ring
            _ = 1 := by
                rw [← map_mul, Units.mul_inv, map_one,
                  Ring.mul_inverse_cancel _ (hS_unit t_max ht_max_S), one_mul]
        have heq : φ ((r : K) • t') * Ring.inverse (φ ((r : K) • t_max)) =
            φ t' * Ring.inverse (φ t_max) := by
          rw [map_smul, Algebra.smul_def, hinv]
          calc algebraMap K B (r : K) * φ t' *
                (algebraMap K B ((r⁻¹ : Kˣ) : K) * Ring.inverse (φ t_max))
              = (algebraMap K B (r : K) * algebraMap K B ((r⁻¹ : Kˣ) : K)) *
                  (φ t' * Ring.inverse (φ t_max)) := by ring
            _ = φ t' * Ring.inverse (φ t_max) := by
                rw [← map_mul, Units.mul_inv, map_one, one_mul]
        exact heq ▸ ht'_pb.mul htmax_inv
      have hprod_C := hC.isPowerBounded_map ψ hprod_B
      rwa [map_mul, (hS_unit t_max ht_max_S).map_ringInverse ψ] at hprod_C

end Lib.AlgebraicGeometry.Degeneration
