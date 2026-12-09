module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixDescent
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixLinear
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `q`-Expansion Descent and Span Descent from `ℂ(X₁(N))` to `LOf`

Proves:
- `exists_span_K₀_of_span_ℂ`: descent of linear span from `ℂ` to `K₀ = FractionRing O`
- `exists_descent_of_laurentQExpansion_range`: any element of `FunctionFieldX1 N` whose `q`-expansion
  at `∞` lies in `ιK(K₀)((q))` descends to `LOf O hb hM'4`
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup HahnSeries PowerSeries Subgroup.CompactifiedQuotient
  TauCeti TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section SpanAndDescent

lemma exists_max_linearIndependent_subset {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {d : ℕ} (f : Fin d → V) :
    ∃ s : Finset (Fin d), LinearIndependent K (fun i : s ↦ f i.1) ∧
      ∀ k : Fin d, f k ∈ Submodule.span K (Set.range fun i : s ↦ f i.1) := by
  classical
  let P : Finset (Fin d) → Prop := fun s ↦ LinearIndependent K (fun i : s ↦ f i.1)
  have hne : (Finset.univ.filter P).Nonempty :=
    ⟨∅, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, linearIndependent_empty_type⟩⟩
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card hne
  have hsP : LinearIndependent K (fun i : s ↦ f i.1) := (Finset.mem_filter.mp hs_mem).2
  refine ⟨s, hsP, fun k ↦ ?_⟩
  by_contra hk
  have hks : k ∉ s := fun h ↦ hk (Submodule.subset_span ⟨⟨k, h⟩, rfl⟩)
  let s' := insert k s
  have hli' : LinearIndependent K (fun i : s' ↦ f i.1) := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    let g : Fin d → K := fun x ↦
      if hx : x ∈ s' then (if (⟨x, hx⟩ : s') ∈ t then c ⟨x, hx⟩ else 0) else 0
    have hsum_all : ∑ x ∈ s', g x • f x = 0 := by
      have ht : ∑ x ∈ s', g x • f x = ∑ j : s', (if j ∈ t then c j else 0) • f j.1 := by
        refine (Finset.sum_attach s' (fun x ↦ g x • f x)).symm.trans ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [g, j.2]
      rw [ht]
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      simpa only [Finset.sum_attach] using hc
    rw [Finset.sum_insert hks] at hsum_all
    have hgk : g k = 0 := by
      by_contra hgk0
      have hfk : f k = ∑ x ∈ s, (-(g k)⁻¹ * g x) • f x := by
        have h1 := eq_neg_of_add_eq_zero_left hsum_all
        have h2 := congrArg (fun v : V ↦ (g k)⁻¹ • v) h1
        rw [← mul_smul, inv_mul_cancel₀ hgk0, one_smul, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib] at h2
        refine h2.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
        simp only [smul_smul, neg_mul, ← neg_smul]
      apply hk
      rw [hfk]
      exact Submodule.sum_mem _ fun x hx ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    rw [hgk, zero_smul, zero_add, ← Finset.sum_attach s (fun x ↦ g x • f x)] at hsum_all
    have hgs : ∀ x ∈ s, g x = 0 := fun x hx ↦
      (linearIndependent_iff'.mp hsP) Finset.univ (fun j : s ↦ g j.1) hsum_all ⟨x, hx⟩
        (Finset.mem_univ _)
    have hgi : g i.1 = 0 := by
      rcases Finset.mem_insert.mp i.2 with h | h
      · exact h ▸ hgk
      · exact hgs i.1 h
    simpa [g, i.2, hi] using hgi
  have hcard : s'.card ≤ s.card := hs_max s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli'⟩)
  rw [Finset.card_insert_of_notMem hks] at hcard
  omega

lemma exists_span_K₀_of_span_ℂ
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M')) (h0_inf : IsUnit (1 - ζ))
    (hι_ζ : ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / ↑(2 ^ b * M')))
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)]
    {r : ℕ} (w : Fin r → LOf O hb (by omega : 4 ≤ M'))
    (y : LOf O hb (by omega : 4 ≤ M'))
    (hy : yOneFieldEmb O ιK hb (by omega : 4 ≤ M') hN_eq hN4 y ∈
      Submodule.span ℂ
        (Set.range fun j : Fin r ↦
          yOneFieldEmb O ιK hb (by omega : 4 ≤ M') hN_eq hN4 (w j))) :
    let _ : Algebra (FractionRing O) (LOf O hb (by omega : 4 ≤ M')) :=
      (lOfBaseHom O hb (by omega : 4 ≤ M')).toAlgebra
    y ∈ Submodule.span (FractionRing O) (Set.range w) := by
  intro _
  let K₀ := FractionRing O
  let L := LOf O hb (by omega : 4 ≤ M')
  let φ := yOneFieldEmb O ιK hb (by omega : 4 ≤ M') hN_eq hN4
  obtain ⟨s, hs_li, hs_span⟩ := exists_max_linearIndependent_subset (K := K₀) w
  have hw_span : Submodule.span K₀ (Set.range w) =
      Submodule.span K₀ (Set.range fun i : s ↦ w i.1) := by
    refine le_antisymm ?_ (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩))
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hs_span k
  rw [hw_span]
  by_contra hy_not
  let v : Fin (s.card + 1) → L :=
    Fin.cons y (fun k : Fin s.card ↦ w (s.equivFin.symm k).1)
  have hv_li : LinearIndependent K₀ v := by
    let b' : Fin s.card → L := fun k ↦ w (s.equivFin.symm k).1
    have hb'_li : LinearIndependent K₀ b' :=
      hs_li.comp (s.equivFin.symm) (Equiv.injective _)
    have hy_not' : y ∉ Submodule.span K₀ (Set.range b') := by
      intro hmem; apply hy_not
      have hsp : Submodule.span K₀ (Set.range b') =
          Submodule.span K₀ (Set.range fun i : s ↦ w i.1) := by
        congr 1; ext x; constructor
        · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨s.equivFin i, by simp [b']⟩
      rwa [← hsp]
    rw [linearIndependent_iff']
    intro t c hc j hj
    let c' : Fin (s.card + 1) → K₀ := fun i ↦ if i ∈ t then c i else 0
    have hsum_all : ∑ i : Fin (s.card + 1), c' i • v i = 0 := by
      simpa only [c', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hc
    rw [Fin.sum_univ_succ] at hsum_all
    have hc0 : c' 0 = 0 := by
      by_contra h0
      apply hy_not'
      have hy_eq : y = ∑ k : Fin s.card, (-(c' 0)⁻¹ * c' k.succ) • b' k := by
        have h1 := eq_neg_of_add_eq_zero_left hsum_all
        have h2 := congrArg (fun z : L ↦ (c' 0)⁻¹ • z) h1
        rw [← mul_smul, inv_mul_cancel₀ h0, one_smul, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib] at h2
        refine h2.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
        simp only [smul_smul, neg_mul, ← neg_smul, v, b', Fin.cons_succ]
      rw [hy_eq]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [hc0, zero_smul, zero_add] at hsum_all
    have hck : ∀ k : Fin s.card, c' k.succ = 0 := fun k ↦
      (linearIndependent_iff'.mp hb'_li) Finset.univ (fun k ↦ c' k.succ) hsum_all k (Finset.mem_univ k)
    have hj0 : c' j = 0 := Fin.cases hc0 hck j
    simpa [c', hj] using hj0
  have hφv_li := linearIndependent_yOneFieldEmb O ιK hb hM'5 hM' hϖ hζ h0_inf hι_ζ hN_eq hN4 v hv_li
  have hy_span_ℂ : φ y ∈ Submodule.span ℂ (Set.range fun k : Fin s.card ↦ φ (v k.succ)) := by
    have hsp_w : Submodule.span ℂ (Set.range fun j : Fin r ↦ φ (w j)) ≤
        Submodule.span ℂ (Set.range fun k : Fin s.card ↦ φ (v k.succ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj := hs_span j
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hj
      obtain ⟨c, hc⟩ := hj
      have hφc : φ (w j) = ∑ i ∈ c.support, (ιK (c i)) • φ (w i.1) := by
        rw [← hc, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsm : c i • w i.1 = lOfBaseHom O hb _ (c i) * w i.1 := rfl
        rw [hsm, map_mul, yOneFieldEmb_lOfBaseHom, Algebra.smul_def]
      change φ (w j) ∈ _
      rw [hφc]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨s.equivFin i, by simp [v]⟩
    exact hsp_w hy
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span_ℂ
  obtain ⟨c, hc⟩ := hy_span_ℂ
  have hsum : (1 : ℂ) • φ (v 0) + ∑ k ∈ c.support, (-c k) • φ (v k.succ) = 0 := by
    rw [one_smul]
    change φ y + _ = 0
    rw [← hc, Finsupp.sum]
    simp [neg_smul, Finset.sum_neg_distrib]
  have hc0 : (1 : ℂ) = 0 := by
    let c' : Fin (s.card + 1) → ℂ := Fin.cons 1 (fun k ↦ if k ∈ c.support then -c k else 0)
    have hsum' : ∑ j : Fin (s.card + 1), c' j • φ (v j) = 0 := by
      rw [Fin.sum_univ_succ]
      have h1 : c' 0 • φ (v 0) = (1 : ℂ) • φ (v 0) := rfl
      rw [h1]
      have hsub : ∑ j : Fin s.card, c' j.succ • φ (v j.succ) =
          ∑ k ∈ c.support, (-c k) • φ (v k.succ) := by
        simp only [c', Fin.cons_succ]
        simp_rw [ite_smul, zero_smul]
        rw [Finset.sum_ite_mem Finset.univ c.support, Finset.univ_inter]
      rw [hsub]
      exact hsum
    exact (linearIndependent_iff'.mp hφv_li) Finset.univ c' hsum' 0 (Finset.mem_univ 0)
  exact one_ne_zero hc0

private lemma jUniv_map_emb
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)] :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    have hN4' : 4 ≤ 2 ^ b * M' :=
      Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O hN4'
    yOneFieldEmb O ιK hb hM'4 hN_eq hN4
      ((lOfEquiv O hb hM'4).symm
        (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M')) _
          (jUniv (FractionRing O) (2 ^ b * M')))) =
      ⟨JMeromorphic N, j_mem_fx1 N⟩ := by
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4' : 4 ≤ 2 ^ b * M' :=
    Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
    isIntegral_yOne_fracBase O hN4'
  dsimp only [yOneFieldEmb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [RingEquiv.apply_symm_apply]
  have hcast :
      xOneFieldCast hN_eq.symm
          (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M'))
            (xOneField (FractionRing O) (2 ^ b * M'))
            (jUniv (FractionRing O) (2 ^ b * M'))) =
        algebraMap (yOneBaseRing (FractionRing O) N) (xOneField (FractionRing O) N)
          (jUniv (FractionRing O) N) := by
    subst hN_eq; rfl
  rw [hcast, yOneToFunctionFieldX1_algebraMap, yOneRingToFunctionFieldX1_jUniv]

private lemma mem_adjoin_simple_poly_div {F E : Type*} [Field F] [Field E] [Algebra F E]
    (α : E) {x : E} (hx : x ∈ IntermediateField.adjoin F ({α} : Set E)) :
    ∃ p q : Polynomial F, Polynomial.aeval α q ≠ 0 ∧
      x = Polynomial.aeval α p / Polynomial.aeval α q := by
  let S : IntermediateField F E :=
    { carrier := { y : E | ∃ p q : Polynomial F, Polynomial.aeval α q ≠ 0 ∧
        y = Polynomial.aeval α p / Polynomial.aeval α q }
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : Polynomial.aeval α p = 0
        · refine ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩
      algebraMap_mem' := fun r ↦ ⟨Polynomial.C r, 1, by simp, by simp⟩ }
  have hadj : IntermediateField.adjoin F ({α} : Set E) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, 1, by simp, by simp⟩
  exact hadj hx

end SpanAndDescent

end Lib.HilbertModularForms.Geometry.Classical.X1