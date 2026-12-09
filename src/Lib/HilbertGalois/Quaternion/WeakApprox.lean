module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertModularForms.Analytic.HalfSpace
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Weak approximation and local conic/norm helpers for prescribed ramification

Provides sign-and-uniformizer approximation (`exists_a_ram_params`) and elementary quadratic conic /
norm equivalences over arbitrary fields and local completions.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

universe u

lemma pos_norm_rat_iff_even_neg {F : Type u} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {S : Finset (InfinitePlace F)} {x : F} (hx0 : x ≠ 0)
    (hx : ∀ τ : InfinitePlace F, realEmb τ x < 0 ↔ τ ∈ S) :
    0 < Algebra.norm ℚ x ↔ Even S.card := by
  have h_even {α : Type u} [DecidableEq α] (s : Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
      0 < ∏ i ∈ s, f i ↔ Even (s.filter fun i ↦ f i < 0).card := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have hf' : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.filter_insert]
      split_ifs with hneg
      · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.even_add_one,
          show (0 < f a * ∏ i ∈ s, f i) ↔ ¬ (0 < ∏ i ∈ s, f i) from
            ⟨fun hm hp ↦ by nlinarith, fun hl ↦ mul_pos_of_neg_of_neg hneg
              (lt_of_le_of_ne (not_lt.mp hl) (Finset.prod_ne_zero_iff.mpr hf'))⟩, ih hf']
      · exact (mul_pos_iff_of_pos_left (lt_of_le_of_ne (not_lt.mp hneg)
          (hf a (Finset.mem_insert_self a s)).symm)).trans (ih hf')
  let e : InfinitePlace F ≃ (F →ₐ[ℚ] ℂ) :=
    { toFun := fun τ ↦ (Complex.ofRealHom.comp (realEmb τ)).toRatAlgHom
      invFun := fun σ ↦ InfinitePlace.mk σ.toRingHom
      left_inv := fun τ ↦ by
        ext y; change ‖(realEmb τ y : ℂ)‖ = τ y
        rw [Complex.norm_real, realEmb,
          InfinitePlace.norm_embedding_of_isReal (NumberField.IsTotallyReal.isReal τ)]
      right_inv := fun σ ↦ by
        ext y
        change (realEmb (InfinitePlace.mk σ.toRingHom) y : ℂ) = σ y
        rw [realEmb, InfinitePlace.embedding_of_isReal_apply]
        exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal
          (InfinitePlace.isReal_mk_iff.mp (NumberField.IsTotallyReal.isReal _))) y }
  have h1 : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ σ : F →ₐ[ℚ] ℂ, σ x := by
    simpa [eq_ratCast] using
      (Algebra.norm_eq_prod_embeddings ℚ ℂ x : algebraMap ℚ ℂ (Algebra.norm ℚ x) = _)
  have hprod : (Algebra.norm ℚ x : ℝ) = ∏ τ ∈ (Finset.univ : Finset (InfinitePlace F)), realEmb τ x :=
    Complex.ofReal_injective (by
      rw [Complex.ofReal_ratCast, h1, ← Fintype.prod_equiv e (fun τ ↦ (e τ) x) (fun σ ↦ σ x) fun _ ↦ rfl]
      simp [e, Complex.ofReal_prod])
  rw [show (0 < Algebra.norm ℚ x ↔ 0 < (Algebra.norm ℚ x : ℝ)) from by exact_mod_cast Iff.rfl,
    hprod, h_even _ _ fun τ _ ↦ (map_ne_zero _).mpr hx0,
    show Finset.univ.filter (fun τ : InfinitePlace F ↦ realEmb τ x < 0) = S from by ext τ; simp [hx]]

lemma exists_units_neg_iff_mem_realEmb (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (S_inf : Finset (InfinitePlace F)) :
    ∃ s : Fˣ, ∀ τ : InfinitePlace F, realEmb τ s.val < 0 ↔ τ ∈ S_inf := by
  let target : InfinitePlace F → F := fun τ ↦ if τ ∈ S_inf then -1 else 1
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.mp (InfinitePlace.denseRange_algebraMap_pi F)
    (fun τ ↦ WithAbs.toAbs τ.val (target τ)) 1 one_pos
  have hlt (τ : InfinitePlace F) : |realEmb τ s - realEmb τ (target τ)| < 1 := by
    have h := (dist_pi_lt_iff one_pos).mp hs τ
    rw [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub] at h
    change τ (target τ - s) < 1 at h
    rwa [← InfinitePlace.norm_embedding_of_isReal (NumberField.IsTotallyReal.isReal τ),
      Real.norm_eq_abs, map_sub, abs_sub_comm] at h
  have hsign (τ : InfinitePlace F) : realEmb τ s < 0 ↔ τ ∈ S_inf := by
    have h1 := hlt τ
    by_cases hτ : τ ∈ S_inf
    · simp only [target, hτ, ↓reduceIte, map_neg, map_one, sub_neg_eq_add] at h1
      exact iff_of_true (by linarith [abs_lt.mp h1]) hτ
    · simp only [target, hτ, ↓reduceIte, map_one] at h1
      exact iff_of_false (not_lt.mpr (by linarith [abs_lt.mp h1])) hτ
  have hs0 : s ≠ 0 := fun h0 ↦ by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h1 := hlt τ; simp only [h0, map_zero, zero_sub, abs_neg, target] at h1
    split_ifs at h1 <;> simp at h1
  exact ⟨Units.mk0 s hs0, hsign⟩

lemma exists_a_ram_params (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (S_inf : Finset (InfinitePlace F))
    (S_fin : Finset (New.FinPlace F)) :
    ∃ a : Fˣ, (∀ τ : InfinitePlace F, realEmb τ a.val < 0 ↔ τ ∈ S_inf) ∧
      (∀ v ∈ S_fin, Valued.v (algebraMap F (New.LocField v) a.val - (New.uniformizer v).val) <
        WithZero.exp (-1)) := by
  obtain ⟨s, hs⟩ := exists_units_neg_iff_mem_realEmb F S_inf
  rcases S_fin.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨s, hs, by simp⟩
  let z : New.𝔸f F :=
    ∑ v ∈ S_fin, New.singleAdele v ((New.uniformizer v).val - algebraMap F (New.LocField v) s.val)
  have hz_at (v : New.FinPlace F) (hv : v ∈ S_fin) :
      z v = (New.uniformizer v).val - algebraMap F (New.LocField v) s.val := by
    change New.evalAt v z = _; simp only [z, map_sum, New.evalAt_apply]
    rw [Finset.sum_eq_single v (fun w _ hw ↦ New.singleAdele_of_ne hw.symm _)
      (fun hv' ↦ absurd hv hv'), New.singleAdele_same]
  have h_nhds : {w : New.𝔸f F | ∀ v ∈ S_fin, Valued.v (w v - z v) < WithZero.exp (-1)} ∈ nhds z := by
    rw [show {w : New.𝔸f F | ∀ v ∈ S_fin, Valued.v (w v - z v) < WithZero.exp (-1)} =
        ⋂ v ∈ S_fin, (New.evalAt v) ⁻¹' {x : New.LocField v | Valued.v (x - z v) < WithZero.exp (-1)} by
      ext w; simp]
    exact (S_fin.finite_toSet.isOpen_biInter fun v _ ↦
      ((New.isOpen_v_lt v (WithZero.exp (-1))).preimage
        (continuous_id.sub continuous_const)).preimage (New.continuous_evalAt v)).mem_nhds (by simp)
  obtain ⟨y, hy⟩ := New.denseRange_algebraMap_finAdele.mem_nhds h_nhds
  let n : ℕ := ∏ v ∈ S_fin, v.q
  have hn_gt : 1 < n := lt_of_lt_of_le (New.FinPlace.one_lt_q v₀)
    (Finset.single_le_prod (fun v _ ↦ New.FinPlace.one_le_q v) hv₀)
  have hn_val (v : New.FinPlace F) (hv : v ∈ S_fin) :
      Valued.v (algebraMap F (New.LocField v) (n : F)) ≤ WithZero.exp (-1) := by
    rw [New.v_algebraMap_eq_valuation]
    have hlt : v.valuation F (n : F) < 1 := by
      simpa using (v.valuation_lt_one_iff_mem (K := F) (n : 𝓞 F)).mpr
        (v.asIdeal.mem_of_dvd (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ hv)) (Ideal.absNorm_mem v.asIdeal))
    rcases eq_or_ne (v.valuation F (n : F)) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨d, hd⟩ := WithZero.ne_zero_iff_exists.mp h0; rw [← hd] at hlt ⊢
      exact WithZero.coe_le_coe.mpr (Multiplicative.toAdd_le.mp
        (Int.le_sub_one_of_lt (Multiplicative.toAdd_lt.mpr (WithZero.coe_lt_one.mp hlt))))
  have h_inf_ev (τ : InfinitePlace F) : ∀ᶠ k : ℕ in Filter.atTop,
      realEmb τ (s.val + y / (1 + (n : F) ^ k)) ≠ 0 ∧
      (realEmb τ (s.val + y / (1 + (n : F) ^ k)) < 0 ↔ τ ∈ S_inf) := by
    have htend : Filter.Tendsto (fun k : ℕ ↦ realEmb τ s.val + realEmb τ y / (1 + (n : ℝ) ^ k))
        Filter.atTop (nhds (realEmb τ s.val)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hn_gt : (1 : ℝ) < n))))
    rcases ((map_ne_zero _).mpr s.ne_zero : realEmb τ s.val ≠ 0).lt_or_gt with hneg | hpos
    · filter_upwards [htend.eventually (Iio_mem_nhds hneg)] with k hk
      have hk' : realEmb τ (s.val + y / (1 + (n : F) ^ k)) < 0 := by simpa using hk
      exact ⟨hk'.ne, iff_of_true hk' ((hs τ).mp hneg)⟩
    · filter_upwards [htend.eventually (Ioi_mem_nhds hpos)] with k hk
      have hk' : 0 < realEmb τ (s.val + y / (1 + (n : F) ^ k)) := by simpa using hk
      exact ⟨hk'.ne', iff_of_false hk'.not_gt ((hs τ).not.mp hpos.not_gt)⟩
  have h_fin_ev (v : New.FinPlace F) (hv : v ∈ S_fin) : ∀ᶠ k : ℕ in Filter.atTop,
      Valued.v (algebraMap F (New.LocField v) (s.val + y / (1 + (n : F) ^ k)) -
        (New.uniformizer v).val) < WithZero.exp (-1) := by
    let yv := algebraMap F (New.LocField v) y; let nv := algebraMap F (New.LocField v) (n : F)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Valued.v yv * (WithZero.exp (-1)) ^ m < WithZero.exp (-1) := by
      rcases eq_or_ne (Valued.v yv) 0 with hy0 | hy0
      · exact ⟨1, by simp [hy0]⟩
      · obtain ⟨d, hd⟩ := WithZero.ne_zero_iff_exists.mp hy0
        refine ⟨(Multiplicative.toAdd d).natAbs + 2, ?_⟩; rw [← hd]
        simp only [WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_lt_coe]
        change Multiplicative.toAdd d + ↑((Multiplicative.toAdd d).natAbs + 2) • (-1 : ℤ) < -1
        have hle : Multiplicative.toAdd d ≤ ↑(Multiplicative.toAdd d).natAbs := Int.le_natAbs
        rw [nsmul_eq_mul]; push_cast at hle ⊢; linarith
    filter_upwards [Filter.eventually_ge_atTop (max m 1)] with k hk
    have hnk_lt : Valued.v (nv ^ k) < 1 := by
      rw [map_pow]
      have hlt1 : WithZero.exp (-1) ^ k < (1 : WithZero (Multiplicative ℤ)) ^ k :=
        pow_lt_pow_left₀ (by simp) zero_le (by omega : k ≠ 0)
      rw [one_pow] at hlt1; exact (pow_le_pow_left' (hn_val v hv) k).trans_lt hlt1
    have hdenom : Valued.v (1 + nv ^ k) = 1 := by
      rw [Valued.v.map_add_of_distinct_val (by rw [map_one]; exact hnk_lt.ne'), map_one, max_eq_left hnk_lt.le]
    have hfrac : Valued.v (yv * nv ^ k / (1 + nv ^ k)) < WithZero.exp (-1) := by
      rw [map_div₀, hdenom, div_one, map_mul, map_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left' (hn_val v hv) k) zero_le).trans_lt <|
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le (by simp)
          (le_trans (le_max_left _ _) hk)) zero_le).trans_lt hm
    have hne : (1 : New.LocField v) + nv ^ k ≠ 0 := fun h0 ↦
      one_ne_zero (by have := congrArg Valued.v h0; rwa [hdenom, map_zero] at this)
    have heq : algebraMap F (New.LocField v) (s.val + y / (1 + (n : F) ^ k)) - (New.uniformizer v).val =
        (yv - z v) - yv * nv ^ k / (1 + nv ^ k) := by
      dsimp only [yv, nv] at hne ⊢; rw [hz_at v hv]
      simp only [map_add, map_div₀, map_one, map_pow]; field_simp [hne]; ring
    rw [heq, sub_eq_add_neg]
    exact (Valued.v.map_add _ _).trans_lt (max_lt (hy v hv) (by simpa using hfrac))
  obtain ⟨k, hk_inf, hk_fin⟩ :=
    ((Filter.eventually_all.mpr h_inf_ev).and (S_fin.finite_toSet.eventually_all.mpr h_fin_ev)).exists
  have ha0 : s.val + y / (1 + (n : F) ^ k) ≠ 0 := fun h0 ↦ by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have := (hk_inf τ).1; simp [h0] at this
  exact ⟨Units.mk0 _ ha0, fun τ ↦ (hk_inf τ).2, hk_fin⟩

lemma not_isSquare_of_v_sub_uniformizer_lt {F : Type*} [Field F] [NumberField F]
    (v : New.FinPlace F) {x : New.LocField v}
    (hx : Valued.v (x - (New.uniformizer v).val) < WithZero.exp (-1)) : ¬ IsSquare x := by
  have hvx : Valued.v x = WithZero.exp (-1) := by
    rw [show x = (New.uniformizer v).val + (x - (New.uniformizer v).val) by ring,
      Valued.v.map_add_of_distinct_val (by rw [New.v_uniformizer v]; exact hx.ne'),
      New.v_uniformizer v, max_eq_left hx.le]
  rintro ⟨u, rfl⟩; rw [← sq, map_pow] at hvx
  have hu0 : Valued.v u ≠ 0 := fun h0 ↦
    WithZero.exp_ne_zero (by rw [← hvx, h0, zero_pow two_ne_zero])
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hu0
  rw [← hk, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hvx
  have hlog : (2 : ℤ) * Multiplicative.toAdd k = -1 := by
    simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd hvx
  omega

lemma conic_of_norm_eq {k : Type*} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : k) ≠ 0) {u w : k} (h : u ^ 2 - a * w ^ 2 = b) :
    ∃ x y : k, a * x ^ 2 + b * y ^ 2 = 1 := by
  by_cases hu : u = 0
  · have hw : w ≠ 0 := fun hw ↦ hb (by rw [hu, hw] at h; simpa using h.symm)
    exact ⟨(1 + a⁻¹) / 2, (a⁻¹ - 1) / (2 * w), by rw [← h, hu]; field_simp [ha, hw, h2]; ring⟩
  · exact ⟨w / u, 1 / u, by rw [← h]; field_simp [hu]; ring⟩

lemma norm_eq_of_conic_of_not_isSquare {k : Type*} [Field k] {a b : k}
    (hna : ¬ IsSquare a) {x y : k} (h : a * x ^ 2 + b * y ^ 2 = 1) :
    ∃ u w : k, u ^ 2 - a * w ^ 2 = b := by
  have hy : y ≠ 0 := by
    rintro rfl
    have hx0 : x ≠ 0 := fun hx0 ↦ by simp [hx0] at h
    exact hna ⟨x⁻¹, by field_simp [hx0]; linear_combination h⟩
  exact ⟨y⁻¹, x / y, by field_simp [hy]; linear_combination -h⟩

lemma conic_of_isSquare {k : Type*} [Field k] {a b : k} (ha : a ≠ 0)
    (hsa : IsSquare a) : ∃ x y : k, a * x ^ 2 + b * y ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := hsa
  have hu : u ≠ 0 := fun h0 ↦ ha (by simp [h0])
  exact ⟨u⁻¹, 0, by field_simp [hu]; ring⟩

end Lib.HilbertGalois
