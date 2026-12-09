module

public import Lib.Adelic.Adeles.Basic
import Lib.Adelic.Adeles.IdeleModulus
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Local completion surjectivity and inert/ramified place invariance for quadratic extensions

* `quadratic_minpoly_of_not_isSquare`: minimal polynomial and generation of `E = F(√s)`.
* `surjective_locMap_of_ram_one_q_eq`: if `u` over `v` has `e = 1` and `u.q = v.q`, then
  `New.locMap : LocField v →+* LocField u` is surjective.
* `comap_eq_and_finrank_of_not_isSquare_loc`: for a quadratic Galois extension `E = F(√s)`, if
  `s` is not a square in `LocField (u.below F)`, then `comap τ u = u` and `[LocField u : LocField v] = 2`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F]

/-- Minimal polynomial `X^2 - C s` and `adjoin F {r} = ⊤` for `r^2 = s` with `¬ IsSquare s`. -/
lemma quadratic_minpoly_of_not_isSquare {E : Type} [Field E] [Algebra F E]
    (h2 : Module.finrank F E = 2) {s : F} {r : E} (hr : r ^ 2 = algebraMap F E s)
    (hnsq : ¬ IsSquare s) :
    minpoly F r = X ^ 2 - C s ∧ IntermediateField.adjoin F ({r} : Set E) = ⊤ := by
  have hmin : minpoly F r = X ^ 2 - C s := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ (by simp [hr]) (monic_X_pow_sub_C s two_ne_zero)).symm
    rw [irreducible_iff]
    refine ⟨fun hu ↦ by
      have h0 := natDegree_eq_zero_of_isUnit hu
      have hd2 : (X ^ 2 - C s).natDegree = 2 := by compute_degree!
      rw [h0] at hd2; contradiction, fun A B hAB ↦ by
      by_contra! hnot
      have hA0 : A ≠ 0 := fun h ↦ (monic_X_pow_sub_C s two_ne_zero).ne_zero (by rw [h, zero_mul] at hAB; exact hAB)
      have hB0 : B ≠ 0 := fun h ↦ (monic_X_pow_sub_C s two_ne_zero).ne_zero (by rw [h, mul_zero] at hAB; exact hAB)
      have hdeg : A.natDegree + B.natDegree = 2 := by rw [← natDegree_mul hA0 hB0, ← hAB]; compute_degree!
      have hAd : A.natDegree ≠ 0 := fun h ↦ hnot.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hA0, h]; rfl))
      have hBd : B.natDegree ≠ 0 := fun h ↦ hnot.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hB0, h]; rfl))
      have hA1 : A.natDegree = 1 := by omega
      have hc1 : A.coeff 1 ≠ 0 := by simpa [leadingCoeff, hA1] using leadingCoeff_ne_zero.mpr hA0
      have hAr : A.eval (-A.coeff 0 / A.coeff 1) = 0 := by
        rw [eq_X_add_C_of_natDegree_le_one hA1.le]; simp; field_simp [hc1]; ring
      exact hnsq ⟨-A.coeff 0 / A.coeff 1, by
        have hp0 : (X ^ 2 - C s : F[X]).eval (-A.coeff 0 / A.coeff 1) = 0 := by
          rw [hAB, eval_mul, hAr, zero_mul]
        simp only [eval_sub, eval_pow, eval_X, eval_C] at hp0
        rw [← sq]; exact (sub_eq_zero.mp hp0).symm⟩⟩
  have hint : IsIntegral F r := ⟨X ^ 2 - C s, monic_X_pow_sub_C s two_ne_zero, by simp [hr]⟩
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  exact ⟨hmin, IntermediateField.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    have hfr : Module.finrank F (IntermediateField.adjoin F ({r} : Set E)) = 2 := by
      rw [IntermediateField.adjoin.finrank hint, hmin]; compute_degree!
    have htop : (IntermediateField.adjoin F ({r} : Set E)).toSubalgebra.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        change Module.finrank F (IntermediateField.adjoin F ({r} : Set E)) = _
        exact hfr.trans h2.symm)
    change x ∈ (IntermediateField.adjoin F ({r} : Set E)).toSubalgebra.toSubmodule
    exact htop ▸ Submodule.mem_top⟩⟩

/-- Surjectivity of `New.locMap` when `u` over `v` has ramification index `1` and `u.q = v.q`. -/
lemma surjective_locMap_of_ram_one_q_eq {E : Type} [Field E] [NumberField E] [Algebra F E]
    {u : New.FinPlace E}
    (hram1 : u.asIdeal.ramificationIdx (𝓞 F) = 1)
    (hq : u.q = (u.below F).q) :
    Function.Surjective (New.locMap (algebraMap F E) (u := u.below F) (w := u) rfl) := by
  let v := u.below F
  let ι := New.locMap (algebraMap F E) (u := v) (w := u) rfl
  have _ : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hv_unit_log : ∃ z : New.LocField v, IsUnit (Valued.v (ι z)).log := by
    have hlt : v.asIdeal ^ 2 < v.asIdeal := by
      refine lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) fun heq ↦ ?_
      have hcount : FractionalIdeal.count F v (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) = 1 :=
        FractionalIdeal.count_self F v
      have hc2 := congrArg (fun I : Ideal (𝓞 F) ↦
        FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) heq
      rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, hcount] at hc2
      omega
    obtain ⟨ϖ₀, hϖ₀_mem, hϖ₀_not⟩ := IsConcreteLE.exists_of_lt hlt
    have hϖ₀_ne : ϖ₀ ≠ 0 := fun h0 ↦ hϖ₀_not (h0 ▸ zero_mem _)
    have hv_val : v.valuation F (ϖ₀ : F) = WithZero.exp (-1) := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      have hle1 : v.intValuation ϖ₀ ≤ WithZero.exp (-1) :=
        (v.intValuation_le_pow_iff_mem ϖ₀ 1).mpr (by simpa using hϖ₀_mem)
      have hnot2 : ¬ v.intValuation ϖ₀ ≤ WithZero.exp (-2) :=
        (v.intValuation_le_pow_iff_mem ϖ₀ 2).not.mpr hϖ₀_not
      have hne0 : v.intValuation ϖ₀ ≠ 0 := v.intValuation_ne_zero' ⟨ϖ₀, mem_nonZeroDivisors_of_ne_zero hϖ₀_ne⟩
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← hk] at hle1 hnot2 ⊢
      change WithZero.exp k.toAdd = WithZero.exp (-1)
      have hk1 : k.toAdd ≤ (-1 : ℤ) := WithZero.exp_le_exp.mp hle1
      have hk2 : ¬ k.toAdd ≤ (-2 : ℤ) := fun h ↦ hnot2 (WithZero.exp_le_exp.mpr h)
      congr 1; omega
    refine ⟨algebraMap F (New.LocField v) ϖ₀, ?_⟩
    rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation,
      ← HeightOneSpectrum.valuation_liesOver E v u (ϖ₀ : F), hram1, pow_one, hv_val,
      WithZero.log_exp]
    exact isUnit_neg_one
  have hv_eq (x : New.LocField v) : Valued.v (ι x) = Valued.v x :=
    New.v_locMap_eq_of_isUnit_log _ rfl hv_unit_log x
  have hS_closed : IsClosed (Set.range ι) := by
    refine isSeqClosed_iff_isClosed.mp fun f z hf hz ↦ ?_
    choose a ha using hf
    have hf0 : Filter.Tendsto (fun p : ℕ × ℕ ↦ f p.1 - f p.2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
      simpa using (hz.comp Filter.tendsto_fst).sub (hz.comp Filter.tendsto_snd)
    have hac : CauchySeq a := by
      rw [(Valued.hasBasis_uniformity (New.LocField v) (WithZero (Multiplicative ℤ))).cauchySeq_iff]
      rintro γ -
      obtain ⟨K, hK⟩ := WithZero.exists_exp_neg_natCast_lt
        (by simp : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0)
      have hev := hf0.eventually ((New.isOpen_v_lt u (WithZero.exp (-(K : ℤ)))).mem_nhds (by simp))
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.mp hev
      obtain ⟨N₁, hN1⟩ := Filter.eventually_atTop.mp hA
      obtain ⟨N₂, hN2⟩ := Filter.eventually_atTop.mp hB
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have h : Valued.v (f m - f n) < WithZero.exp (-(K : ℤ)) :=
        hAB (hN1 m (le_trans (le_max_left _ _) hm)) (hN2 n (le_trans (le_max_right _ _) hn))
      change Valued.v.restrict (a n - a m) < γ.val
      rw [Valued.v.restrict_lt_iff_lt_embedding, Valuation.map_sub_swap]
      rw [← ha m, ← ha n, ← map_sub, hv_eq] at h
      exact h.trans hK
    obtain ⟨l, hl⟩ := CompleteSpace.complete hac
    have hz' : Filter.Tendsto (fun n ↦ ι (a n)) Filter.atTop (nhds z) := by rw [funext ha]; exact hz
    exact ⟨l, (tendsto_nhds_unique hz' (((New.continuous_locMap (algebraMap F E) rfl).tendsto l).comp hl)).symm⟩
  let rι : New.LocInt v →+* New.LocInt u :=
    { toFun := fun x ↦ ⟨ι x.1, by change Valued.v (ι x.1) ≤ 1; rw [hv_eq]; exact x.2⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b ↦ Subtype.ext (map_add ι a.1 b.1) }
  have _ : IsLocalHom rι := ⟨fun {a} ha ↦ by
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp ha
    have hv1 : Valued.v (ι a.1) = 1 := by
      have hmul : ι a.1 * y.1 = 1 := congrArg Subtype.val hy
      have h1 := congrArg Valued.v hmul; rw [map_mul, map_one] at h1
      have hle1 : Valued.v (ι a.1) ≤ 1 := by rw [hv_eq]; exact a.2
      exact le_antisymm hle1 (not_lt.mp fun hlt ↦ by
        have hlt1 : Valued.v (ι a.1) * Valued.v y.1 < 1 :=
          (mul_le_mul_of_nonneg_left y.2 zero_le).trans_lt (by simpa using hlt)
        exact hlt1.ne h1)
    have hvan : a.1 ≠ 0 := (Valuation.zero_iff _).not.mp (by rw [← hv_eq, hv1]; exact one_ne_zero)
    exact isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹, by change Valued.v a.1⁻¹ ≤ 1; rw [map_inv₀, ← hv_eq, hv1, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hvan)⟩⟩
  let resMap : New.ResField v →+* New.ResField u := IsLocalRing.ResidueField.map rι
  let _ : Fintype (New.ResField v) := Fintype.ofFinite _
  let _ : Fintype (New.ResField u) := Fintype.ofFinite _
  have hres_bij : Function.Bijective resMap :=
    (Fintype.bijective_iff_injective_and_card resMap).mpr
      ⟨resMap.injective, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, New.card_ResField, New.card_ResField, hq]⟩
  let ϖ : New.LocField v := (New.uniformizer v : New.LocField v)
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v
  have hιϖ : ι ϖ ≠ 0 := (Valuation.zero_iff _).not.mp (by rw [hv_eq, hϖ_val]; exact WithZero.exp_ne_zero)
  have hint_mem : ∀ x : New.LocInt u, x.1 ∈ Set.range ι := fun x ↦ by
    have step : ∀ a : New.LocField u, Valued.v a ≤ 1 →
        ∃ b : New.LocInt v, Valued.v (a - ι b.1) ≤ WithZero.exp (-1) := fun a ha ↦ by
      let a₀ : New.LocInt u := ⟨a, ha⟩
      obtain ⟨b₀, hb₀⟩ := hres_bij.2 (IsLocalRing.residue (New.LocInt u) a₀)
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective b₀
      refine ⟨b, ?_⟩
      have hsub : a₀ - rι b ∈ IsLocalRing.maximalIdeal (New.LocInt u) := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub,
          show IsLocalRing.residue (New.LocInt u) (rι b) = resMap (IsLocalRing.residue (New.LocInt v) b) from rfl,
          hb₀, sub_self]
      have hlt : Valued.v (a - ι b.1) < 1 := by
        have ha_lt : Valued.v (a₀ - rι b).1 < 1 := by
          by_contra! hge
          have heq1 : Valued.v (a₀ - rι b).1 = 1 := le_antisymm (a₀ - rι b).2 hge
          exact ((IsLocalRing.mem_maximalIdeal _).mp hsub) (isUnit_iff_exists_inv.mpr
            ⟨⟨((a₀ - rι b).1)⁻¹, by change Valued.v ((a₀ - rι b).1)⁻¹ ≤ 1; rw [map_inv₀, heq1, inv_one]⟩,
              Subtype.ext (mul_inv_cancel₀ ((Valuation.zero_iff _).not.mp (by rw [heq1]; exact one_ne_zero)))⟩)
        simpa [a₀, rι] using ha_lt
      rcases eq_or_ne (Valued.v (a - ι b.1)) 0 with h0 | h0
      · simp [h0]
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
        rw [← hk] at hlt ⊢
        exact WithZero.coe_le_coe.mpr (Multiplicative.toAdd_le.mp
          (Int.le_sub_one_of_lt (Multiplicative.toAdd_lt.mpr (WithZero.coe_lt_one.mp hlt))))
    have hex_seq : ∃ a : ℕ → New.LocField v,
        ∀ n, Valued.v (x.1 - ι (a n)) ≤ WithZero.exp (-(n : ℤ)) := by
      let P : (n : ℕ) → { a : New.LocField v // Valued.v (x.1 - ι a) ≤ WithZero.exp (-(n : ℤ)) } :=
        Nat.rec ⟨0, by have hx' : Valued.v x.1 ≤ 1 := x.2; simpa using hx'⟩ fun n ⟨an, han⟩ ↦
          let q := (x.1 - ι an) / (ι ϖ) ^ n
          have hq1 : Valued.v q ≤ 1 := by
            rw [map_div₀, map_pow, hv_eq ϖ, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
            exact div_le_one_of_le₀ han zero_le
          let bn := (step q hq1).choose
          ⟨an + bn.1 * ϖ ^ n, by
            have hstep := (step q hq1).choose_spec
            have heq : x.1 - ι (an + bn.1 * ϖ ^ n) = (q - ι bn.1) * (ι ϖ) ^ n := by
              simp only [q, map_add, map_mul, map_pow]; field_simp [pow_ne_zero n hιϖ]; ring
            rw [heq, map_mul, map_pow, hv_eq ϖ, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
            calc Valued.v (q - ι bn.1) * WithZero.exp (-(n : ℤ))
                ≤ WithZero.exp (-1) * WithZero.exp (-(n : ℤ)) := mul_le_mul_of_nonneg_right hstep zero_le
              _ = WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
                  rw [← WithZero.exp_add]; congr 1; push_cast; ring⟩
      exact ⟨fun n ↦ (P n).1, fun n ↦ (P n).2⟩
    obtain ⟨a, hxa⟩ := hex_seq
    have htend : Filter.Tendsto (fun n ↦ ι (a n)) Filter.atTop (nhds x.1) := by
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro s hs
      obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
      obtain ⟨N, hN⟩ := WithZero.exists_exp_neg_natCast_lt
        (by simp : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hγ ?_⟩
      change Valued.v.restrict (ι (a n) - x.1) < γ.val
      rw [Valued.v.restrict_lt_iff_lt_embedding, Valuation.map_sub_swap]
      exact (hxa n).trans_lt ((WithZero.exp_le_exp.mpr (by omega)).trans_lt hN)
    exact hS_closed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ⟨a n, rfl⟩)
  intro y
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Valued.v ((ι ϖ) ^ k * y) ≤ 1 := by
    rcases eq_or_ne (Valued.v y) 0 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp h0
      refine ⟨m.toAdd.natAbs, ?_⟩
      rw [map_mul, map_pow, hv_eq, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one, ← hm,
        show (m : WithZero (Multiplicative ℤ)) = WithZero.exp m.toAdd from rfl, ← WithZero.exp_add]
      change WithZero.exp _ ≤ WithZero.exp 0
      exact WithZero.exp_le_exp.mpr (by omega)
  obtain ⟨b, hb⟩ := hint_mem ⟨(ι ϖ) ^ k * y, hk⟩
  exact ⟨b / ϖ ^ k, by rw [map_div₀, map_pow, hb, mul_div_cancel_left₀ _ (pow_ne_zero k hιϖ)]⟩

/-- In a quadratic Galois extension `E = F(√s)`, if `s` is not a square in `LocField (u.below F)`,
then `u` is fixed by the non-trivial Galois involution `τ` and `[LocField u : LocField v] = 2`. -/
lemma comap_eq_and_finrank_of_not_isSquare_loc {E : Type} [Field E] [NumberField E] [Algebra F E]
    (h2 : Module.finrank F E = 2) [IsGalois F E] (τ : E ≃ₐ[F] E) (hτ_ne : τ ≠ AlgEquiv.refl)
    {s : F} {r : E} (hr : r ^ 2 = algebraMap F E s)
    (u : New.FinPlace E) (hnsq : ¬ IsSquare (algebraMap F (New.LocField (u.below F)) s)) :
    New.FinPlace.comap τ.toRingHom u = u ∧
      (letI : Algebra (New.LocField (u.below F)) (New.LocField u) :=
        (New.locMap (algebraMap F E) rfl).toAlgebra
       Module.finrank (New.LocField (u.below F)) (New.LocField u) = 2) := by
  let v := u.below F
  have hnsqE : ¬ IsSquare s := fun ⟨t, ht⟩ ↦
    hnsq ⟨algebraMap F (New.LocField v) t, by rw [← map_mul, ← ht]⟩
  obtain ⟨hmin, hadj⟩ := quadratic_minpoly_of_not_isSquare F h2 hr hnsqE
  have hcomap : New.FinPlace.comap τ.toRingHom u = u := by
    by_contra hne
    let u' := New.FinPlace.comap τ.toRingHom u
    have hu'_below : u'.below F = v := by
      ext x
      change RingOfIntegers.mapRingHom τ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F E) x) ∈ u.asIdeal ↔ _
      rw [show RingOfIntegers.mapRingHom τ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F E) x) =
        RingOfIntegers.mapRingHom (algebraMap F E) x from Subtype.ext (τ.commutes x)]; rfl
    have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) u
    rw [h2] at hmul
    have hfin : {w : New.FinPlace E | w.below F = v}.Finite :=
      Set.finite_of_ncard_ne_zero (fun h0 ↦ by rw [h0, zero_mul] at hmul; omega)
    have hcard_ge : 2 ≤ {w : New.FinPlace E | w.below F = v}.ncard :=
      (Set.ncard_pair (Ne.symm hne)) ▸ Set.ncard_le_ncard
        (fun w (hw : w = u ∨ w = u') ↦ hw.elim (· ▸ rfl) (· ▸ hu'_below)) hfin
    have hpos : 0 < u.asIdeal.ramificationIdx (𝓞 F) * u.asIdeal.inertiaDeg (𝓞 F) :=
      Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hmul; omega)
    have hef : u.asIdeal.ramificationIdx (𝓞 F) * u.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
    have _ : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have hq : u.q = v.q := by
      have hp := Ideal.absNorm_pow_inertiaDeg v.asIdeal u.asIdeal
      rw [Nat.eq_one_of_mul_eq_one_left hef, pow_one] at hp; exact hp.symm
    obtain ⟨y, hy⟩ := surjective_locMap_of_ram_one_q_eq F
      (Nat.eq_one_of_mul_eq_one_right hef) hq (algebraMap E (New.LocField u) r)
    exact hnsq ⟨y, (New.locMap (algebraMap F E) (w := u) rfl).injective (by
      rw [map_mul, ← sq, hy, ← map_pow, hr, New.locMap_algebraMap])⟩
  refine ⟨hcomap, ?_⟩
  let ι := New.locMap (algebraMap F E) (u := v) (w := u) rfl
  let σ := New.locMap τ.toRingHom hcomap
  let _ : Algebra (New.LocField v) (New.LocField u) := ι.toAlgebra
  have hfin : Module.Finite (New.LocField v) (New.LocField u) :=
    (New.IsPlaceOver.finite_and_localNorm_eq_norm F u).1
  have hτr : τ r = -r := by
    have hsq : (τ r) ^ 2 = r ^ 2 := by rw [← map_pow, hr, τ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2'
    · exfalso; apply hτ_ne; ext x
      have hx : x ∈ IntermediateField.adjoin F ({r} : Set E) := hadj ▸ trivial
      induction hx using IntermediateField.adjoin_induction with
      | mem _ hy => obtain rfl := hy; exact h1
      | algebraMap _ => exact τ.commutes _
      | add _ _ _ _ a b => exact (map_add τ _ _).trans (congrArg₂ _ a b)
      | mul _ _ _ _ a b => exact (map_mul τ _ _).trans (congrArg₂ _ a b)
      | inv _ _ a => exact (map_inv₀ τ _).trans (congrArg _ a)
    · exact h2'
  let ru := algebraMap E (New.LocField u) r
  have hrσ : σ ru = -ru := by
    change New.locMap τ.toRingHom hcomap (algebraMap E (New.LocField u) r) = _
    rw [New.locMap_algebraMap]; exact (congrArg (algebraMap E (New.LocField u)) hτr).trans (map_neg _ r)
  have hgt : 1 < Module.finrank (New.LocField v) (New.LocField u) := by
    by_contra! hle
    have h1 : Module.finrank (New.LocField v) (New.LocField u) = 1 := le_antisymm hle Module.finrank_pos
    let R := Submodule.span (New.LocField v) {(1 : New.LocField u)}
    have hR : R = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton one_ne_zero, h1])
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (hR ▸ Submodule.mem_top : ru ∈ R)
    rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] at hy
    exact hnsq ⟨y, ι.injective (by rw [map_mul, ← sq, hy, ← map_pow, hr, New.locMap_algebraMap])⟩
  have hle2 : Module.finrank (New.LocField v) (New.LocField u) ≤ 2 := by
    let S := Submodule.span (New.LocField v) {1, ru}
    have hle_alg : ∀ x : E, algebraMap E (New.LocField u) x ∈ S := fun x ↦ by
      have hint : IsIntegral F r := ⟨X ^ 2 - C s, monic_X_pow_sub_C s two_ne_zero, by simp [hr]⟩
      let pb := IntermediateField.adjoin.powerBasis hint
      obtain ⟨p, hp_deg, hp_eq⟩ := pb.exists_eq_aeval
        (⟨x, hadj ▸ trivial⟩ : IntermediateField.adjoin F ({r} : Set E))
      have hdim : pb.dim = 2 := by rw [IntermediateField.adjoin.powerBasis_dim, hmin]; compute_degree!
      have hp1 := eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.mp (hdim ▸ hp_deg))
      have h1 : (⟨x, hadj ▸ trivial⟩ : IntermediateField.adjoin F ({r} : Set E)) =
          (C (p.coeff 1) * X + C (p.coeff 0)).aeval pb.gen := hp1 ▸ hp_eq
      have hval := congrArg Subtype.val h1
      have hx_eq : x = algebraMap F E (p.coeff 1) * r + algebraMap F E (p.coeff 0) := by
        have hgen : (pb.gen : E) = r := rfl
        simpa only [map_add, map_mul, aeval_C, aeval_X, IntermediateField.coe_add,
          IntermediateField.coe_mul, SubalgebraClass.coe_algebraMap, hgen, mul_comm r] using hval
      rw [hx_eq, map_add, map_mul, ← New.locMap_algebraMap (algebraMap F E) (u := v) (w := u) rfl,
        ← New.locMap_algebraMap (algebraMap F E) (u := v) (w := u) rfl]
      refine Submodule.add_mem S ?_ ?_
      · change (algebraMap (New.LocField v) (New.LocField u))
          ((algebraMap F (New.LocField v)) (p.coeff 1)) * ru ∈ S
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      · change (algebraMap (New.LocField v) (New.LocField u))
          ((algebraMap F (New.LocField v)) (p.coeff 0)) ∈ S
        rw [← mul_one ((algebraMap (New.LocField v) (New.LocField u)) _), ← Algebra.smul_def]
        exact Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert _ _))
    have hS_closed : IsClosed (S : Set (New.LocField u)) := by
      refine isSeqClosed_iff_isClosed.mp fun f z hf hz ↦ ?_
      have hσι (a : New.LocField v) : σ (ι a) = ι a := congrFun ((v.denseRange_algebraMap F).equalizer
        ((New.continuous_locMap τ.toRingHom hcomap).comp (New.continuous_locMap (algebraMap F E) rfl))
        (New.continuous_locMap (algebraMap F E) rfl) (funext fun c ↦ by
          change σ (ι (algebraMap F (New.LocField v) c)) = ι (algebraMap F (New.LocField v) c)
          rw [New.locMap_algebraMap, New.locMap_algebraMap]; exact congrArg (algebraMap E _) (τ.commutes c))) a
      have hfix (y : New.LocField u) (hy : y ∈ S) : ∃ a b : New.LocField v, y = ι a + ι b * ru ∧ σ y = ι a - ι b * ru := by
        rw [Submodule.mem_span_pair] at hy; obtain ⟨a, b, rfl⟩ := hy
        refine ⟨a, b, by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra], ?_⟩
        simp only [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra, map_add, map_mul, hσι, hrσ]; ring
      choose a b hab using fun n ↦ hfix (f n) (hf n)
      obtain ⟨e, he0, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (w := u) rfl
      have hvσ : ∀ y : New.LocField u, Valued.v (σ y) = Valued.v y := New.v_locMap_eq_of_surjective _ hcomap τ.surjective
      have hcauchy : ∀ (g : ℕ → New.LocField v) (c : New.LocField u), c ≠ 0 →
          (∀ m n, Valued.v (ι (g m - g n)) * Valued.v c ≤ Valued.v (f m - f n)) → CauchySeq g := fun g c hc hle ↦ by
        rw [(Valued.hasBasis_uniformity (New.LocField v) (WithZero (Multiplicative ℤ))).cauchySeq_iff]
        rintro γ -
        have hvc : 0 < Valued.v c := pos_iff_ne_zero.mpr ((Valuation.zero_iff _).not.mpr hc)
        have hγ0 : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val) ≠ 0 := by simp
        obtain ⟨K, hK⟩ := WithZero.exists_exp_neg_natCast_lt (mul_pos (pow_pos (pos_iff_ne_zero.mpr hγ0) e) hvc).ne'
        have hf0 : Filter.Tendsto (fun p : ℕ × ℕ ↦ f p.1 - f p.2) (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
          simpa using (hz.comp Filter.tendsto_fst).sub (hz.comp Filter.tendsto_snd)
        have hev := hf0.eventually ((New.isOpen_v_lt u (WithZero.exp (-(K : ℤ)))).mem_nhds (by simp))
        obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.mp hev
        obtain ⟨N₁, hN1⟩ := Filter.eventually_atTop.mp hA; obtain ⟨N₂, hN2⟩ := Filter.eventually_atTop.mp hB
        refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
        have hfm := (hle m n).trans_lt ((hAB (hN1 m (le_trans (le_max_left _ _) hm))
          (hN2 n (le_trans (le_max_right _ _) hn)) : Valued.v (f m - f n) < _).trans hK)
        rw [he_pow] at hfm; change Valued.v.restrict (g n - g m) < γ.val
        rw [Valued.v.restrict_lt_iff_lt_embedding, Valuation.map_sub_swap]
        exact (pow_lt_pow_iff_left₀ zero_le zero_le he0).mp (lt_of_mul_lt_mul_right' hfm)
      have hru_ne : ru ≠ 0 := fun h0 ↦ hnsqE ⟨0, (algebraMap F E).injective (by
        have hr0 : r = 0 := (algebraMap E (New.LocField u)).injective (by simpa [ru] using h0)
        simp [← hr, hr0])⟩
      have hca : CauchySeq a := hcauchy a 2 two_ne_zero fun m n ↦ by
        have h2a : ι (a m - a n) * 2 = (f m - f n) + σ (f m - f n) := by
          rw [map_sub, map_sub σ, (hab m).2, (hab n).2, (hab m).1, (hab n).1]; ring
        rw [← map_mul, h2a]; exact (Valued.v.map_add_le_max' _ _).trans (max_le le_rfl (hvσ _).le)
      have hcb : CauchySeq b := hcauchy b (2 * ru) (mul_ne_zero two_ne_zero hru_ne) fun m n ↦ by
        have h2b : ι (b m - b n) * (2 * ru) = (f m - f n) - σ (f m - f n) := by
          rw [map_sub, map_sub σ, (hab m).2, (hab n).2, (hab m).1, (hab n).1]; ring
        rw [← map_mul, h2b, sub_eq_add_neg]
        have hneg : Valued.v (-σ (f m - f n)) ≤ Valued.v (f m - f n) := by rw [Valuation.map_neg]; exact (hvσ _).le
        exact (Valued.v.map_add_le_max' _ _).trans (max_le le_rfl hneg)
      obtain ⟨la, hla⟩ := CompleteSpace.complete hca; obtain ⟨lb, hlb⟩ := CompleteSpace.complete hcb
      have htend : Filter.Tendsto f Filter.atTop (nhds (ι la + ι lb * ru)) := by
        rw [show f = fun n ↦ ι (a n) + ι (b n) * ru from funext fun n ↦ (hab n).1]
        exact (((New.continuous_locMap (algebraMap F E) rfl).tendsto la).comp hla).add
          ((((New.continuous_locMap (algebraMap F E) rfl).tendsto lb).comp hlb).mul_const ru)
      rw [tendsto_nhds_unique hz htend]
      exact Submodule.mem_span_pair.mpr ⟨la, lb, by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩
    have hS_eq : S = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hcl : (S : Set (New.LocField u)) = closure (S : Set (New.LocField u)) := hS_closed.closure_eq.symm
      change x ∈ (S : Set (New.LocField u)); rw [hcl]
      exact closure_mono (Set.range_subset_iff.mpr hle_alg) ((u.denseRange_algebraMap E).closure_range ▸ Set.mem_univ x)
    calc Module.finrank (New.LocField v) (New.LocField u)
        = Module.finrank (New.LocField v) S := by rw [hS_eq, finrank_top]
      _ ≤ 2 := (finrank_span_le_card ({1, ru} : Set (New.LocField u))).trans (by
        rw [Set.toFinset_insert, Set.toFinset_singleton]; exact (Finset.card_insert_le _ _).trans (by simp))
  exact le_antisymm hle2 hgt

end Lib.HilbertGalois
