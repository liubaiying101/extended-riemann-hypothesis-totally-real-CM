module

public import Lib.HilbertGalois.Carayol.CarayolSimilOrderAux
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Congruence Hilbert 90 & Neighborhood Bounds for `G'(𝔸_f)`

* `exists_finAdeleCongr_le_open`: every open subgroup of `(𝔸_E^f)ˣ` contains `finAdeleCongr E N`.
* `exists_quatBox_le_open`: every open subgroup of `Dˣ(𝔸_F^f)` contains the `1 + N · (Ô F)⁴` box.
* `exists_hilbert90_finAdele_congr`: local congruence Hilbert 90 — if `star u * u = 1` and
  `u = 1 + 2 L r` (`r ∈ Ô E`, `2 ∣ L`, `d ∣ L`, `L ≠ 0`), then there exists `e ∈ finAdeleCongr E_d L`
  with `star e = u⁻¹ * e`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- Every open subgroup of `(New.𝔸f E)ˣ` contains `finAdeleCongr E N` for some `N ≠ 0`. -/
lemma exists_finAdeleCongr_le_open (E : Type) [Field E] [NumberField E]
    {U : Subgroup (New.𝔸f E)ˣ} (hU : IsOpen (U : Set (New.𝔸f E)ˣ)) :
    ∃ N : ℕ, N ≠ 0 ∧ finAdeleCongr E N ≤ U := by
  obtain ⟨U_prod, hU_prod, hU_eq⟩ := Units.isInducing_embedProduct.isOpen_iff.mp hU
  have h1 : (1, MulOpposite.op (1 : New.𝔸f E)) ∈ U_prod := by
    change Units.embedProduct (New.𝔸f E) 1 ∈ U_prod
    rw [← Set.mem_preimage, hU_eq]; exact U.one_mem
  obtain ⟨U₁, U₂', hU₁, hU₂', h1U₁, h1U₂', hU_sub⟩ :=
    isOpen_prod_iff.mp hU_prod 1 (MulOpposite.op (1 : New.𝔸f E)) h1
  let U₀ : Set (New.𝔸f E) := (fun x : New.𝔸f E ↦ 1 + x) ⁻¹' (U₁ ∩ (MulOpposite.op ⁻¹' U₂'))
  have hU₀ : U₀ ∈ nhds (0 : New.𝔸f E) :=
    ((hU₁.inter (hU₂'.preimage MulOpposite.continuous_op)).preimage
      (continuous_const.add continuous_id)).mem_nhds ⟨by simpa using h1U₁, by simpa using h1U₂'⟩
  obtain ⟨N, hN, hN_mem⟩ := New.mem_nhds_zero_finAdele_iff.mp hU₀
  refine ⟨N, hN, fun e ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ ↦ ?_⟩
  have h1m : 1 + (N : ℤ) • y ∈ U₁ ∩ (MulOpposite.op ⁻¹' U₂') := by
    simpa [U₀, zsmul_eq_mul] using hN_mem y hy
  have h2m : 1 + (N : ℤ) • y' ∈ U₁ ∩ (MulOpposite.op ⁻¹' U₂') := by
    simpa [U₀, zsmul_eq_mul] using hN_mem y' hy'
  have hm1 : e.val ∈ U₁ := hy_eq ▸ h1m.1
  have hm2 : MulOpposite.op e⁻¹.val ∈ U₂' := hy'_eq ▸ h2m.2
  have hmem : Units.embedProduct (New.𝔸f E) e ∈ U_prod := hU_sub ⟨hm1, hm2⟩
  have hpre : e ∈ Units.embedProduct (New.𝔸f E) ⁻¹' U_prod := hmem
  rwa [hU_eq] at hpre

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- Every open subgroup `K ≤ Dˣ(𝔸_F^f)` contains all units with `q - 1, q⁻¹ - 1 ∈ N • (Ô F)⁴`. -/
lemma exists_quatBox_le_open {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    (hK : IsOpen (K : Set D.QuatAdelic)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ q : D.QuatAdelic,
      (∃ y : D.AdelicRing, y.re ∈ New.Ô F ∧ y.imI ∈ New.Ô F ∧ y.imJ ∈ New.Ô F ∧ y.imK ∈ New.Ô F ∧
        q.val = 1 + (N : ℤ) • y) →
      (∃ y' : D.AdelicRing, y'.re ∈ New.Ô F ∧ y'.imI ∈ New.Ô F ∧ y'.imJ ∈ New.Ô F ∧ y'.imK ∈ New.Ô F ∧
        q⁻¹.val = 1 + (N : ℤ) • y') → q ∈ K := by
  obtain ⟨U_prod, hU_prod, hU_eq⟩ := Units.isInducing_embedProduct.isOpen_iff.mp hK
  have h1 : (1, MulOpposite.op (1 : D.AdelicRing)) ∈ U_prod := by
    change Units.embedProduct D.AdelicRing 1 ∈ U_prod
    rw [← Set.mem_preimage, hU_eq]; exact K.one_mem
  obtain ⟨U₁, U₂', hU₁, hU₂', h1U₁, h1U₂', hU_sub⟩ :=
    isOpen_prod_iff.mp hU_prod 1 (MulOpposite.op (1 : D.AdelicRing)) h1
  let eqv := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  have h_symm_cont : Continuous eqv.symm := continuous_induced_rng.mpr <| by
    rw [show ⇑eqv ∘ ⇑eqv.symm = id from funext eqv.apply_symm_apply]; exact continuous_id
  let U_pi : Set (Fin 4 → New.𝔸f F) :=
    (fun v ↦ eqv.symm (eqv 1 + v)) ⁻¹' (U₁ ∩ (MulOpposite.op ⁻¹' U₂'))
  have hU_pi : U_pi ∈ nhds (0 : Fin 4 → New.𝔸f F) :=
    ((hU₁.inter (hU₂'.preimage MulOpposite.continuous_op)).preimage
      (h_symm_cont.comp (continuous_const.add continuous_id))).mem_nhds
      ⟨by change eqv.symm (eqv 1 + 0) ∈ U₁; rwa [add_zero, eqv.symm_apply_apply],
       by change MulOpposite.op (eqv.symm (eqv 1 + 0)) ∈ U₂'; rwa [add_zero, eqv.symm_apply_apply]⟩
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 4 ↦ (New.Ô F : Set (New.𝔸f F))) :=
    isCompact_univ_pi fun _ ↦ New.isCompact_Ô
  obtain ⟨N, hN, hN_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F hcomp hU_pi
  refine ⟨N, hN, fun q ⟨y, hy0, hy1, hy2, hy3, hq1⟩ ⟨y', hy0', hy1', hy2', hy3', hq2⟩ ↦ ?_⟩
  have hbox (z : D.AdelicRing) (h0 : z.re ∈ New.Ô F) (h1 : z.imI ∈ New.Ô F)
      (h2 : z.imJ ∈ New.Ô F) (h3 : z.imK ∈ New.Ô F) :
      1 + (N : ℤ) • z ∈ U₁ ∩ (MulOpposite.op ⁻¹' U₂') := by
    have hm := hN_mem (eqv z) fun i _ ↦ by fin_cases i <;> assumption
    have heq : eqv.symm (eqv 1 + (N : New.𝔸f F) • eqv z) = 1 + (N : ℤ) • z := by
      apply eqv.injective; rw [eqv.apply_symm_apply]; funext i
      fin_cases i <;> simp [eqv, QuaternionAlgebra.equivTuple, zsmul_eq_mul]
    exact heq ▸ hm
  have hmem : Units.embedProduct D.AdelicRing q ∈ U_prod :=
    hU_sub ⟨(hq1 ▸ hbox y hy0 hy1 hy2 hy3).1, (hq2 ▸ hbox y' hy0' hy1' hy2' hy3').2⟩
  have hpre : q ∈ Units.embedProduct D.AdelicRing ⁻¹' U_prod := hmem
  rwa [hU_eq] at hpre

/-- Congruence Hilbert 90 for `(New.𝔸f E_d)ˣ`: if `star u * u = 1` and `u = 1 + 2 L r` (`r ∈ Ô E`,
`2 ∣ L`, `d ∣ L`, `L ≠ 0`), then there exists `e ∈ finAdeleCongr E_d L` with `star e = u⁻¹ * e`. -/
theorem exists_hilbert90_finAdele_congr {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {L : ℕ} (h2L : 2 ∣ L) (hdL : d ∣ L)
    (u : (New.𝔸f (cmCompositum F d))ˣ) (hu : star u.val * u.val = 1)
    {r : New.𝔸f (cmCompositum F d)} (hr : r ∈ New.Ô (cmCompositum F d))
    (hur : u.val = 1 + ((2 * L : ℕ) : ℤ) • r) :
    ∃ e : (New.𝔸f (cmCompositum F d))ˣ, e ∈ finAdeleCongr (cmCompositum F d) L ∧
      star e.val = u⁻¹.val * e.val := by
  classical
  let E := cmCompositum F d
  let ζ := algebraMap E (New.𝔸f E) (sqrtNegDGen F d)
  have hζ_star (w : New.FinPlace E) : New.conjLoc (star_star w) (ζ (star w)) = -ζ w := by
    rw [← New.finAdele_star_apply, New.star_algebraMap_finAdele, cmCompositum_star_sqrtNegDGen,
      map_neg, New.finAdele_neg_apply]
  have hv_nat_le (n : ℕ) (w : New.FinPlace E) : Valued.v (n : New.LocField w) ≤ 1 := by
    simpa using New.mem_Ô.mp (New.coe_mem_Ô (n : 𝓞 E)) w
  have hv_u (w : New.FinPlace E) : Valued.v (u.val w) = 1 := by
    have huO : u.val ∈ New.Ô E := hur ▸ (New.Ô E).add_mem (New.Ô E).one_mem
      ((New.Ô E).toAddSubgroup.zsmul_mem hr _)
    have hle1 : Valued.v (u.val w) ≤ 1 := New.mem_Ô.mp huO w
    have hle2 : Valued.v ((star u.val) w) ≤ 1 := New.mem_Ô.mp (New.star_mem_Ô huO) w
    have h1 : Valued.v ((star u.val) w) * Valued.v (u.val w) = 1 := by
      rw [← map_mul]; change Valued.v ((star u.val * u.val) w) = 1; rw [hu]; simp
    exact le_antisymm hle1 <| by
      have hm := mul_le_mul_left hle2 (Valued.v (u.val w))
      rw [h1, one_mul] at hm; exact hm
  let f (w : New.FinPlace E) : New.LocField w :=
    if Valued.v (L : New.LocField w) < 1 then 1 + (L : New.LocField w) * r w
    else if star w = w then
      if Valued.v (1 + u.val w) = 1 then 1 + u.val w else (1 - u.val w) * ζ w
    else if WellOrderingRel w (star w) then 1 else ((star u.val) w)⁻¹
  have hf_v (w : New.FinPlace E) : Valued.v (f w) = 1 := by
    dsimp only [f]
    by_cases hLt : Valued.v (L : New.LocField w) < 1
    · simp only [hLt, ↓reduceIte]
      have hlr : Valued.v ((L : New.LocField w) * r w) < 1 := by
        rw [map_mul]
        exact (mul_le_mul_right (New.mem_Ô.mp hr w) _).trans_lt (by simpa using hLt)
      rw [Valuation.map_add_of_distinct_val _ (by simpa using hlr.ne'), map_one, max_eq_left hlr.le]
    · simp only [hLt, ↓reduceIte]
      have hL1 : Valued.v (L : New.LocField w) = 1 := le_antisymm (hv_nat_le L w) (le_of_not_gt hLt)
      have hv_dvd {k : ℕ} (hk : k ∣ L) : Valued.v (k : New.LocField w) = 1 := by
        obtain ⟨m, rfl⟩ := hk
        have hmul : Valued.v (k : New.LocField w) * Valued.v (m : New.LocField w) = 1 := by
          rw [← map_mul, ← Nat.cast_mul]; exact hL1
        exact le_antisymm (hv_nat_le k w) <| by
          have hm := mul_le_mul_right (hv_nat_le m w) (Valued.v (k : New.LocField w))
          rw [hmul, mul_one] at hm; exact hm
      have h2v : Valued.v (2 : New.LocField w) = 1 := by simpa using hv_dvd h2L
      have hdv : Valued.v (d : New.LocField w) = 1 := hv_dvd hdL
      have hζv : Valued.v (ζ w) = 1 := by
        have hsq : Valued.v (ζ w) ^ 2 = 1 := by
          rw [← map_pow]; change Valued.v ((ζ ^ 2) w) = 1
          rw [show ζ ^ 2 = algebraMap E (New.𝔸f E) (-(d : E)) by
            dsimp [ζ]; rw [← map_pow, sqrtNegDGen_sq], map_neg, New.finAdele_neg_apply,
            map_natCast, Valuation.map_neg, New.finAdele_natCast_apply]; exact hdv
        exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp hsq
      by_cases hsw : star w = w
      · simp only [hsw, ↓reduceIte]
        by_cases h1 : Valued.v (1 + u.val w) = 1
        · simp [h1]
        · simp only [h1, ↓reduceIte, map_mul, hζv, mul_one]
          have hle1 : Valued.v (1 + u.val w) ≤ 1 :=
            (Valuation.map_add_le_max' _ _ _).trans (max_le (by simp) (hv_u w).le)
          have hle2 : Valued.v (1 - u.val w) ≤ 1 := by
            rw [sub_eq_add_neg]
            exact (Valuation.map_add_le_max' _ _ _).trans (max_le (by simp) (by simpa using (hv_u w).le))
          have hmax : (1 : WithZero (Multiplicative ℤ)) ≤ max (Valued.v (1 + u.val w)) (Valued.v (1 - u.val w)) := by
            rw [← h2v, show (2 : New.LocField w) = (1 + u.val w) + (1 - u.val w) by ring]
            exact Valuation.map_add_le_max' _ _ _
          rcases le_max_iff.mp hmax with ha | hb
          · exact absurd (le_antisymm hle1 ha) h1
          · exact le_antisymm hle2 hb
      · simp only [hsw, ↓reduceIte]; split_ifs
        · simp
        · simp [hv_u (star w)]
  have hf_ne (w : New.FinPlace E) : f w ≠ 0 := fun h0 ↦ by
    have h := hf_v w; rw [h0, map_zero] at h; exact zero_ne_one h
  let e : (New.𝔸f E)ˣ :=
    ⟨⟨f, Filter.Eventually.of_forall fun w ↦ New.mem_LocInt.mpr (hf_v w).le⟩,
     ⟨fun w ↦ (f w)⁻¹, Filter.Eventually.of_forall fun w ↦ New.mem_LocInt.mpr (by simp [hf_v w])⟩,
     DFunLike.ext _ _ fun w ↦ mul_inv_cancel₀ (hf_ne w),
     DFunLike.ext _ _ fun w ↦ inv_mul_cancel₀ (hf_ne w)⟩
  have hcongr_v (g : (New.𝔸f E)ˣ) (hg : ∀ w, Valued.v (g.val w - 1) ≤ Valued.v (L : New.LocField w)) :
      ∃ y ∈ New.Ô E, g.val = 1 + (L : ℤ) • y := by
    obtain ⟨y, hy, hy_eq⟩ := (New.exists_eq_mul_iff_v_le (x := g.val - 1) (c := (L : New.𝔸f E))).mpr fun w ↦ by
      simpa using hg w
    exact ⟨y, hy, by rw [zsmul_eq_mul, Int.cast_natCast, ← hy_eq]; ring⟩
  refine ⟨e, ⟨hcongr_v e fun w ↦ ?_, hcongr_v e⁻¹ fun w ↦ ?_⟩, DFunLike.ext _ _ fun w ↦ ?_⟩
  · change Valued.v (f w - 1) ≤ Valued.v (L : New.LocField w)
    by_cases hLt : Valued.v (L : New.LocField w) < 1
    · simp only [f, hLt, ↓reduceIte, add_sub_cancel_left, map_mul]
      exact (mul_le_mul_right (New.mem_Ô.mp hr w) (Valued.v (L : New.LocField w))).trans_eq (mul_one _)
    · rw [le_antisymm (hv_nat_le L w) (le_of_not_gt hLt), sub_eq_add_neg]
      exact (Valuation.map_add_le_max' _ _ _).trans (max_le (hf_v w).le (by simp))
  · change Valued.v ((f w)⁻¹ - 1) ≤ Valued.v (L : New.LocField w)
    by_cases hLt : Valued.v (L : New.LocField w) < 1
    · have hsub : (f w)⁻¹ - 1 = (f w)⁻¹ * (-(L : New.LocField w) * r w) := by
        have hfw : f w = 1 + (L : New.LocField w) * r w := by simp [f, hLt]
        have := hf_ne w; field_simp; rw [hfw]; ring
      rw [hsub, map_mul, map_inv₀, hf_v w, inv_one, one_mul, map_mul, Valuation.map_neg]
      exact (mul_le_mul_right (New.mem_Ô.mp hr w) (Valued.v (L : New.LocField w))).trans_eq (mul_one _)
    · rw [le_antisymm (hv_nat_le L w) (le_of_not_gt hLt), sub_eq_add_neg]
      exact (Valuation.map_add_le_max' _ _ _).trans (max_le (by simp [hf_v w]) (by simp))
  · change New.conjLoc (star_star w) (f (star w)) = u⁻¹.val w * f w
    rw [(New.idele_inv_apply_and_ne_zero w u).1]
    have hu_conj : New.conjLoc (star_star w) (u.val (star w)) = (u.val w)⁻¹ := by
      rw [← New.finAdele_star_apply]
      have h1 := congrArg (fun x : New.𝔸f E ↦ x w) hu
      exact eq_inv_of_mul_eq_one_left h1
    have hL_st : Valued.v (L : New.LocField (star w)) = Valued.v (L : New.LocField w) := by
      have h1 : New.conjLoc (star_star w) (L : New.LocField (star w)) = (L : New.LocField w) := map_natCast _ _
      rw [← h1, New.v_conjLoc]
    by_cases hLt : Valued.v (L : New.LocField w) < 1
    · have hLt' : Valued.v (L : New.LocField (star w)) < 1 := hL_st.symm ▸ hLt
      have hf2 (v : New.FinPlace E) (hv : Valued.v (L : New.LocField v) < 1) :
          (2 : New.LocField v) * f v = 1 + u.val v := by
        have huv : u.val v = 1 + (2 : New.LocField v) * (L : New.LocField v) * r v := by
          have h := congrArg (New.evalAt v) hur
          rw [map_add, map_one, map_zsmul, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul,
            Nat.cast_ofNat] at h
          simpa only [New.evalAt_apply, mul_assoc] using h
        simp only [f, hv, ↓reduceIte]; rw [huv]; ring
      have hmul2 : (2 : New.LocField w) * New.conjLoc (star_star w) (f (star w)) =
          (2 : New.LocField w) * ((u.val w)⁻¹ * f w) := by
        have h2c : New.conjLoc (star_star w) (2 : New.LocField (star w)) = (2 : New.LocField w) := map_ofNat _ 2
        calc (2 : New.LocField w) * New.conjLoc (star_star w) (f (star w))
            = New.conjLoc (star_star w) ((2 : New.LocField (star w)) * f (star w)) := by rw [map_mul, h2c]
          _ = 1 + (u.val w)⁻¹ := by rw [hf2 (star w) hLt', map_add, map_one, hu_conj]
          _ = (u.val w)⁻¹ * (1 + u.val w) := by
              have hne := (New.idele_inv_apply_and_ne_zero w u).2; field_simp [hne]; ring
          _ = (2 : New.LocField w) * ((u.val w)⁻¹ * f w) := by rw [← hf2 w hLt]; ring
      exact mul_left_cancel₀ (two_ne_zero (α := New.LocField w)) hmul2
    · have hLt' : ¬ Valued.v (L : New.LocField (star w)) < 1 := by rwa [hL_st]
      by_cases hsw : star w = w
      · have hf_sw : f (star w) = if Valued.v (1 + u.val (star w)) = 1 then 1 + u.val (star w)
            else (1 - u.val (star w)) * ζ (star w) := by simp [f, hLt', hsw]
        have hf_w : f w = if Valued.v (1 + u.val w) = 1 then 1 + u.val w
            else (1 - u.val w) * ζ w := by simp [f, hLt, hsw]
        rw [hf_sw, hf_w, show Valued.v (1 + u.val (star w)) = Valued.v (1 + u.val w) by rw [hsw]]
        by_cases h1 : Valued.v (1 + u.val w) = 1
        · simp only [h1, ↓reduceIte, map_add, map_one, hu_conj]
          rw [mul_add, mul_one, inv_mul_cancel₀ (New.idele_inv_apply_and_ne_zero w u).2, add_comm]
        · simp only [h1, ↓reduceIte, map_mul, map_sub, map_one, hu_conj, hζ_star]
          have hne := (New.idele_inv_apply_and_ne_zero w u).2
          field_simp [hne]; ring
      · have hsw' : w ≠ star w := Ne.symm hsw
        by_cases hwo : WellOrderingRel w (star w)
        · have hf_sw : f (star w) = ((star u.val) (star w))⁻¹ := by
            simp [f, hLt', hsw', star_star, asymm hwo]
          have hf_w : f w = 1 := by simp [f, hLt, hsw, hwo]
          rw [hf_sw, hf_w, mul_one, map_inv₀, ← New.finAdele_star_apply, star_star]
        · have hwo' : WellOrderingRel (star w) w :=
            ((trichotomous_of WellOrderingRel w (star w)).resolve_left hwo).resolve_left hsw'
          have hf_sw : f (star w) = 1 := by simp [f, hLt', hsw', star_star, hwo']
          have hf_w : f w = ((star u.val) w)⁻¹ := by simp [f, hLt, hsw, hwo]
          rw [hf_sw, hf_w, map_one]
          have h1 : (star u.val) w * u.val w = 1 := congrArg (fun x : New.𝔸f E ↦ x w) hu
          rw [← mul_inv, mul_comm (u.val w), h1, inv_one]

end Lib.HilbertGalois.Carayol
