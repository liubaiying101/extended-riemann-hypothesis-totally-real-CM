module

public import Lib.Adelic.Adeles.Basic
public import TauCeti.Algebra.Quaternion.NormForm
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Auxiliary Local Norm & Non-Square Lemmas for `CarayolQuatLocalSplit`

Provides:
* `exists_quat_norm_eq_of_isotropic`: an isotropic quaternion algebra over a char-0 field represents every element.
* `exists_goodPlace_quad_norm`: at good finite places (`2, qa, qb ∈ 𝒪_wˣ`), `r² - qa s² = qb` is locally solvable.
* `finPlace_unit_cofinite`: outside finitely many finite places, `z : Fˣ` is a local unit.
* `exists_good_nonSquare_elem`: outside a finite set `S₀`, there exists a good place `v` and `x₀ ∈ 𝒪_v`
  such that `x₀² - c` is a non-square in `LocField v`.
-/

@[expose] public section

noncomputable section

open NumberField Filter Topology Algebra
open scoped Quaternion ValuativeRel

namespace Lib.HilbertGalois.Carayol

section QuatLocalSplitAux

variable {F : Type} [Field F] [NumberField F]

private lemma finPlace_quot_finite' (v : New.FinPlace F) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Nat.finite_of_card_ne_zero (by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot v.ne_bot]
    exact v.q_ne_zero)

/-- An isotropic quaternion algebra `ℍ[K, qa, 0, qb]` over a characteristic-zero field represents
every element `c : K`. -/
lemma exists_quat_norm_eq_of_isotropic {K : Type*} [Field K] [CharZero K]
    (qa qb c : K) (hqa : qa ≠ 0) (hqb : qb ≠ 0) (q₀ : ℍ[K, qa, 0, qb]) (hq₀_ne : q₀ ≠ 0)
    (hq₀ : QuaternionAlgebra.normForm qa 0 qb q₀ = 0) :
    ∃ y : ℍ[K, qa, 0, qb], QuaternionAlgebra.normForm qa 0 qb y = c := by
  have solve_with (v : ℍ[K, qa, 0, qb])
      (hv : q₀.re * v.re - qa * q₀.imI * v.imI - qb * q₀.imJ * v.imJ +
        qa * qb * q₀.imK * v.imK ≠ 0) :
      ∃ y : ℍ[K, qa, 0, qb], QuaternionAlgebra.normForm qa 0 qb y = c := by
    let B := q₀.re * v.re - qa * q₀.imI * v.imI - qb * q₀.imJ * v.imJ + qa * qb * q₀.imK * v.imK
    let t : K := (c - QuaternionAlgebra.normForm qa 0 qb v) / (2 * B)
    refine ⟨t • q₀ + v, ?_⟩
    have hq₀' : q₀.re ^ 2 - qa * q₀.imI ^ 2 - qb * q₀.imJ ^ 2 + qa * qb * q₀.imK ^ 2 = 0 := by
      simpa [QuaternionAlgebra.normForm_apply_coordinates] using hq₀
    have hquad (s : K) : QuaternionAlgebra.normForm qa 0 qb (s • q₀ + v) =
        s ^ 2 * (q₀.re ^ 2 - qa * q₀.imI ^ 2 - qb * q₀.imJ ^ 2 + qa * qb * q₀.imK ^ 2) +
          2 * s * B + QuaternionAlgebra.normForm qa 0 qb v := by
      simp only [QuaternionAlgebra.normForm_apply_coordinates, QuaternionAlgebra.re_add,
        QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.imK_smul, smul_eq_mul, zero_mul, sub_zero, add_zero, B]
      ring
    have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hv
    rw [hquad t, hq₀', mul_zero, zero_add, show 2 * t * B = t * (2 * B) from by ring]
    dsimp [t]; rw [div_mul_cancel₀ _ h2B]; ring
  by_cases h0 : q₀.re ≠ 0
  · exact solve_with 1 (by simpa using h0)
  · by_cases h1 : q₀.imI ≠ 0
    · exact solve_with ⟨0, 1, 0, 0⟩ (by simp [mul_ne_zero hqa h1])
    · by_cases h2 : q₀.imJ ≠ 0
      · exact solve_with ⟨0, 0, 1, 0⟩ (by simp [mul_ne_zero hqb h2])
      · have h3 : q₀.imK ≠ 0 := fun h3' ↦ hq₀_ne (QuaternionAlgebra.ext (not_not.mp h0)
          (not_not.mp h1) (not_not.mp h2) h3')
        exact solve_with ⟨0, 0, 0, 1⟩ (by simp [mul_ne_zero (mul_ne_zero hqa hqb) h3])

/-- At a good finite place (`2, qa, qb` local units), `r ^ 2 - qa * s ^ 2 = qb` is solvable in
`New.LocField w`. -/
lemma exists_goodPlace_quad_norm {K : Type} [Field K] [NumberField K]
    (w : New.FinPlace K) (h2 : Valued.v (2 : New.LocField w) = 1)
    {qaK qbK : (New.LocField w)ˣ}
    (hqa : Valued.v (qaK : New.LocField w) = 1) (hqb : Valued.v (qbK : New.LocField w) = 1) :
    ∃ r s : New.LocField w, r ^ 2 - (qaK : New.LocField w) * s ^ 2 = qbK := by
  classical
  let L_w := New.LocField w
  have : Finite (𝓞 K ⧸ w.asIdeal) := finPlace_quot_finite' w
  have : IsNonarchimedeanLocalField L_w := w.isNonarchimedeanLocalField_adicCompletion
  have hequiv := ValuativeRel.isEquiv (ValuativeRel.valuation L_w) (Valued.v : Valuation L_w (WithZero (Multiplicative ℤ)))
  let mkIntUnit : ∀ {z : L_w}, Valued.v z = 1 → (𝒪[L_w])ˣ := fun {z} hz ↦
    have hz_ne : z ≠ 0 := fun h0 ↦ one_ne_zero (by have := hz; rw [h0, map_zero] at this; exact this.symm)
    ⟨⟨z, hequiv.le_one_iff_le_one.mpr hz.le⟩,
     ⟨z⁻¹, hequiv.le_one_iff_le_one.mpr (by rw [map_inv₀, hz, inv_one])⟩,
     Subtype.ext (mul_inv_cancel₀ hz_ne), Subtype.ext (inv_mul_cancel₀ hz_ne)⟩
  let u2 := mkIntUnit h2; let uqa := mkIntUnit hqa; let uqb := mkIntUnit hqb
  have h2_unit : IsUnit (2 : 𝒪[L_w]) := ⟨u2, Subtype.ext rfl⟩
  let k := 𝓀[L_w]; let _ : Fintype k := Fintype.ofFinite k
  let π : 𝒪[L_w] →+* k := IsLocalRing.residue 𝒪[L_w]
  let qa_bar : kˣ := Units.map π.toMonoidHom uqa
  let qb_bar : kˣ := Units.map π.toMonoidHom uqb
  let S_sq : Finset k := Finset.univ.image (fun x : k ↦ x ^ 2)
  have hcard : Fintype.card k < 2 * S_sq.card := by
    have h0_mem : (0 : k) ∈ S_sq := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by norm_num⟩
    let fib (z : k) : Finset k := Finset.univ.filter (fun x : k ↦ x ^ 2 = z)
    have hfib0 : (fib 0).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff] at ha hb
      exact ha.trans hb.symm
    have hfib_nz (z : k) : (fib z).card ≤ 2 := by
      by_cases hne : (fib z).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀' : x₀ ^ 2 = z := (Finset.mem_filter.mp hx₀).2
        have hsub : fib z ⊆ {x₀, -x₀} := fun x hx ↦ by
          have hx' : x ^ 2 = x₀ ^ 2 := (Finset.mem_filter.mp hx).2.trans hx₀'.symm
          rcases mul_eq_zero.mp (show (x - x₀) * (x + x₀) = 0 by linear_combination hx') with h | h
          · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_iff_add_eq_zero.mpr h)))
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num
    have hsum : Fintype.card k = ∑ z ∈ S_sq, (fib z).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hsum_le : ∑ z ∈ S_sq, (fib z).card ≤ 1 + 2 * (S_sq.card - 1) := by
      rw [← Finset.add_sum_erase S_sq (fun z ↦ (fib z).card) h0_mem]
      refine add_le_add hfib0 ?_
      calc ∑ z ∈ S_sq.erase 0, (fib z).card
          ≤ ∑ _ ∈ S_sq.erase 0, 2 := Finset.sum_le_sum fun z _ ↦ hfib_nz z
        _ = 2 * (S_sq.erase 0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (S_sq.card - 1) := by rw [Finset.card_erase_of_mem h0_mem]
    have hpos : 0 < S_sq.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    omega
  let T : Finset k := S_sq.image (fun y ↦ (qa_bar : k) * y + (qb_bar : k))
  have hT_card : T.card = S_sq.card := Finset.card_image_of_injective S_sq fun y₁ y₂ h ↦
    mul_left_cancel₀ qa_bar.ne_zero (add_right_cancel h)
  have hinter : (S_sq ∩ T).Nonempty := by
    by_contra h0
    have hdisj : Disjoint S_sq T := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h0)
    have hle : (S_sq ∪ T).card ≤ Fintype.card k := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hT_card] at hle; omega
  obtain ⟨z, hz⟩ := hinter
  obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
  obtain ⟨x_bar, -, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨y_bar, hy_sq, hxy⟩ := Finset.mem_image.mp hz2
  obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.mp hy_sq
  obtain ⟨y_int, hy_int⟩ := IsLocalRing.residue_surjective y₀
  have sq_lift (u_int : 𝒪[L_w]ˣ) (w_bar : kˣ) (hw : Units.map π.toMonoidHom u_int = w_bar ^ 2) :
      ∃ s : L_wˣ, (s : L_w) ^ 2 = (u_int : L_w) := by
    obtain ⟨s, hs⟩ := (TauCeti.unitsMap_subtype_mem_range_powMonoidHom_iff h2_unit u_int).mpr
      ⟨w_bar, by rw [powMonoidHom_apply]; exact hw.symm⟩
    exact ⟨s, by simpa [powMonoidHom_apply] using congrArg Units.val hs⟩
  by_cases hx0 : x_bar = 0
  · rw [hx0, zero_pow two_ne_zero] at hxy
    have hy0_ne : y₀ ≠ 0 := fun h ↦ qb_bar.ne_zero (by rw [h, zero_pow two_ne_zero, mul_zero, zero_add] at hxy; exact hxy)
    obtain ⟨s, hs⟩ := sq_lift (-uqb * uqa⁻¹) (Units.mk0 y₀ hy0_ne) (Units.ext <| by
      simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_neg,
        RingHom.toMonoidHom_eq_coe, Units.val_pow_eq_pow_val, Units.val_mk0]
      have h1 : (qa_bar : k) * y₀ ^ 2 = -(qb_bar : k) := eq_neg_of_add_eq_zero_left hxy
      change π (-uqb.val) * π (uqa⁻¹).val = y₀ ^ 2
      have huqa_inv : π (uqa⁻¹).val = (qa_bar : k)⁻¹ := by
        simp [qa_bar]
      have huqb_neg : π (-uqb.val) = -(qb_bar : k) := by rw [map_neg]; rfl
      rw [huqa_inv, huqb_neg]
      field_simp [qa_bar.ne_zero]; linear_combination -h1)
    refine ⟨0, s, ?_⟩
    have hs' : (s : L_w) ^ 2 = -(qbK : L_w) / (qaK : L_w) := by
      simpa [uqb, uqa, mkIntUnit, div_eq_mul_inv] using hs
    rw [hs']; simp [mul_div_cancel₀ _ qaK.ne_zero]
  · let u_val : 𝒪[L_w] := uqa.val * y_int ^ 2 + uqb.val
    have hu_res : π u_val = x_bar ^ 2 := by
      simp only [u_val, map_add, map_mul, map_pow]
      rw [show π y_int = y₀ from hy_int]
      exact hxy
    have hu_unit : IsUnit u_val := by
      by_contra hnu
      exact pow_ne_zero 2 hx0 (hu_res ▸ (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    obtain ⟨s, hs⟩ := sq_lift hu_unit.unit (Units.mk0 x_bar hx0) (Units.ext <| by
      simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, IsUnit.unit_spec,
        Units.val_pow_eq_pow_val, Units.val_mk0]
      exact hu_res)
    refine ⟨s, y_int, ?_⟩
    have hs' : (s : L_w) ^ 2 = (qaK : L_w) * (y_int : L_w) ^ 2 + (qbK : L_w) := by
      simpa [u_val, uqa, uqb, mkIntUnit] using hs
    rw [hs']; ring

/-- Any global unit `z : Fˣ` has valuation `1` outside finitely many finite places. -/
lemma finPlace_unit_cofinite (z : Fˣ) :
    {v : New.FinPlace F | Valued.v (algebraMap F (New.LocField v) (z : F)) ≠ 1}.Finite := by
  have hz : ∀ᶠ v in Filter.cofinite,
      algebraMap F (New.LocField v) (z : F) ∈ (New.LocInt v : Set (New.LocField v)) ∧
      algebraMap F (New.LocField v) ((z⁻¹ : Fˣ) : F) ∈ (New.LocInt v : Set (New.LocField v)) :=
    (algebraMap F (New.𝔸f F) (z : F)).2.and (algebraMap F (New.𝔸f F) ((z⁻¹ : Fˣ) : F)).2
  rw [Filter.eventually_cofinite] at hz
  refine hz.subset fun v hv hmem ↦ hv ?_
  have h1 : Valued.v (algebraMap F (New.LocField v) (z : F)) ≤ 1 :=
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hmem.1
  have h2 : (Valued.v (algebraMap F (New.LocField v) (z : F)))⁻¹ ≤ 1 := by
    rw [← map_inv₀]
    have hm : (algebraMap F (New.LocField v) (z : F))⁻¹ ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v := by
      simpa [New.LocInt] using hmem.2
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hm
  have hv_ne : Valued.v (algebraMap F (New.LocField v) (z : F)) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero_iff _ (algebraMap F (New.LocField v)).injective).mpr z.ne_zero)
  refine le_antisymm h1 ?_
  by_contra! hlt
  exact absurd (mul_lt_one_of_lt_of_le hlt h2) (by rw [mul_inv_cancel₀ hv_ne]; exact lt_irrefl 1)

/-- Outside any finite set `S₀` of finite places, there exists a finite place `v ∉ S₀` and an integral
element `x₀ ∈ New.LocField v` such that `x₀ ^ 2 - c` is a non-square in `New.LocField v`. -/
lemma exists_good_nonSquare_elem (S₀ : Finset (New.FinPlace F)) (c : Fˣ)
    (hc : ∀ v, v ∉ S₀ → Valued.v (algebraMap F (New.LocField v) (c : F)) = 1) :
    ∃ (v : New.FinPlace F) (x₀ : New.LocField v), v ∉ S₀ ∧
      Valued.v x₀ ≤ 1 ∧ ¬ IsSquare (x₀ ^ 2 - algebraMap F (New.LocField v) c) := by
  classical
  obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (max 4 (∏ u ∈ S₀, u.q) + 1)
  have hnu : ¬ IsUnit (p : 𝓞 F) := fun hpu ↦ by
    let u := hpu.unit
    have _ : IsScalarTower ℤ ℚ F := IsScalarTower.of_algebraMap_eq (fun _ ↦ by simp)
    have hint : IsIntegral ℤ ((p : ℚ)⁻¹) := isIntegral_algebraMap_iff.mp <| by
      have heq : algebraMap ℚ F ((p : ℚ)⁻¹) = ((u⁻¹ : (𝓞 F)ˣ).1 : F) := by
        have hpF : (p : F) * ((u⁻¹ : (𝓞 F)ˣ).1 : F) = 1 := by
          have h1 := congrArg (algebraMap (𝓞 F) F)
            (show (p : 𝓞 F) * (u⁻¹ : (𝓞 F)ˣ).val = 1 from by simp [u])
          simpa using h1
        rw [map_inv₀, map_natCast]; exact inv_eq_of_mul_eq_one_right hpF
      rw [heq]; exact (u⁻¹ : (𝓞 F)ˣ).1.2
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hnp : n * (p : ℤ) = 1 := by
      exact_mod_cast show (n : ℚ) * (p : ℚ) = 1 by
        rw [show (n : ℚ) = algebraMap ℤ ℚ n from rfl, hn, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    have hp_dvd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have hle := Int.le_of_dvd zero_lt_one hp_dvd
    omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _
    (fun h ↦ hnu (Ideal.span_singleton_eq_top.mp h) : Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F)) ≠ ⊤)
  have hp_mem : (p : 𝓞 F) ∈ m := hm_le (Ideal.subset_span rfl)
  have hm_ne : m ≠ ⊥ := fun h ↦ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : F) ≠ 0) <| by
    rw [h, Ideal.mem_bot] at hp_mem
    exact congrArg (algebraMap (𝓞 F) F) hp_mem
  let v : New.FinPlace F := ⟨m, hm_max.isPrime, hm_ne⟩
  have hv_not : v ∉ S₀ := fun hvS ↦ by
    have hq_mem : (v.q : 𝓞 F) ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      have hqc : v.q = Nat.card (𝓞 F ⧸ v.asIdeal) := by
        rw [New.FinPlace.q, Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
      have : Finite (𝓞 F ⧸ v.asIdeal) := finPlace_quot_finite' v
      let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
      rw [hqc, Nat.card_eq_fintype_card, ← nsmul_one]; exact card_nsmul_eq_zero
    have hq_le : v.q ≤ ∏ u ∈ S₀, u.q := Nat.le_of_dvd (Finset.prod_pos fun u _ ↦ u.q_pos)
      (Finset.dvd_prod_of_mem _ hvS)
    have hcop : Nat.Coprime p v.q :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt v.q_pos (by omega))
    have hab : (1 : ℤ) = (p : ℤ) * Nat.gcdA p v.q + (v.q : ℤ) * Nat.gcdB p v.q := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p v.q
    have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
      have hab' : (Nat.gcdA p v.q : ℤ) * (p : 𝓞 F) + (Nat.gcdB p v.q : ℤ) * (v.q : 𝓞 F) = 1 := by
        exact_mod_cast (by linarith : (Nat.gcdA p v.q : ℤ) * p + (Nat.gcdB p v.q : ℤ) * v.q = 1)
      rw [← hab']; exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hp_mem) (v.asIdeal.mul_mem_left _ hq_mem)
    exact hm_max.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  let L_v := New.LocField v
  have : Finite (𝓞 F ⧸ v.asIdeal) := finPlace_quot_finite' v
  have : IsNonarchimedeanLocalField L_v := v.isNonarchimedeanLocalField_adicCompletion
  have hequiv := ValuativeRel.isEquiv (ValuativeRel.valuation L_v) (Valued.v : Valuation L_v (WithZero (Multiplicative ℤ)))
  let uc : (𝒪[L_v])ˣ :=
    have hcz : algebraMap F L_v (c : F) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F L_v).injective).mpr c.ne_zero
    ⟨⟨algebraMap F L_v c, hequiv.le_one_iff_le_one.mpr (hc v hv_not).le⟩,
     ⟨(algebraMap F L_v c)⁻¹, hequiv.le_one_iff_le_one.mpr (by rw [map_inv₀, hc v hv_not, inv_one])⟩,
     Subtype.ext (mul_inv_cancel₀ hcz), Subtype.ext (inv_mul_cancel₀ hcz)⟩
  let k := 𝓀[L_v]; let _ : Fintype k := Fintype.ofFinite k
  let π : 𝒪[L_v] →+* k := IsLocalRing.residue 𝒪[L_v]
  have hp_res : (p : k) = 0 := by
    have hp_val : Valued.v (algebraMap F L_v (p : F)) < 1 := by
      change Valued.v (algebraMap F L_v (((p : 𝓞 F) : F))) < 1
      rw [New.v_algebraMap_eq_intValuation]
      exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mpr hp_mem
    have hp_int : (p : 𝒪[L_v]) ∈ IsLocalRing.maximalIdeal 𝒪[L_v] :=
      (IsLocalRing.mem_maximalIdeal _).mpr fun ⟨u, hu⟩ ↦
        ne_of_lt (by simpa using hp_val : Valued.v (p : L_v) < 1) <| by
          have h1 : (p : L_v) = (u : 𝒪[L_v]) := congrArg Subtype.val hu.symm
          rw [h1]; exact hequiv.eq_one_iff_eq_one.mp ((Valuation.integer.integers _).valuation_unit u)
    simpa [π] using (IsLocalRing.residue_eq_zero_iff _).mpr hp_int
  have hord : addOrderOf (1 : k) = p := (hp.eq_one_or_self_of_dvd _
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa [nsmul_one] using hp_res))).resolve_left
    (fun h1 ↦ one_ne_zero (by have h := addOrderOf_nsmul_eq_zero (1 : k); rwa [h1, one_nsmul] at h))
  have hq5 : 5 ≤ Fintype.card k := by
    have hle := Nat.le_of_dvd Fintype.card_pos (hord ▸ addOrderOf_dvd_card)
    omega
  have hk2 : (2 : k) ≠ 0 := fun h2 ↦ by
    have h2dvd : p ∣ 2 := hord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa [nsmul_one] using h2)
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  let cbar : kˣ := Units.map π.toMonoidHom uc
  let S_sq : Finset k := Finset.univ.image (fun x : k ↦ x ^ 2)
  have hex_k : ∃ x_bar : k, x_bar ^ 2 - (cbar : k) ∉ S_sq := by
    by_contra hall; push Not at hall
    let Z0 := Finset.univ.filter (fun x : k ↦ x ^ 2 - (cbar : k) = 0)
    have hZ0 : Z0.card ≤ 2 := by
      by_cases hne : Z0.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀' : x₀ ^ 2 = (cbar : k) := sub_eq_zero.mp (Finset.mem_filter.mp hx₀).2
        have hsub : Z0 ⊆ {x₀, -x₀} := fun x hx ↦ by
          have hx' : x ^ 2 = x₀ ^ 2 := (sub_eq_zero.mp (Finset.mem_filter.mp hx).2).trans hx₀'.symm
          rcases mul_eq_zero.mp (show (x - x₀) * (x + x₀) = 0 by linear_combination hx') with h | h
          · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_iff_add_eq_zero.mpr h)))
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num
    let P_sol := Finset.univ.filter (fun p : k × k ↦ p.1 ^ 2 - p.2 ^ 2 = (cbar : k))
    have hP_le : P_sol.card ≤ Fintype.card k - 1 := by
      let φ : kˣ → k × k := fun u ↦ (((u : k) + (cbar : k) * (u : k)⁻¹) / 2, ((u : k) - (cbar : k) * (u : k)⁻¹) / 2)
      have hsub : P_sol ⊆ Finset.univ.image φ := fun ⟨x, t⟩ hp_mem' ↦ by
        have hxt : x ^ 2 - t ^ 2 = (cbar : k) := (Finset.mem_filter.mp hp_mem').2
        have hxpt_ne : x + t ≠ 0 := fun h0 ↦ cbar.ne_zero (by linear_combination -hxt + (x - t) * h0)
        refine Finset.mem_image.mpr ⟨Units.mk0 (x + t) hxpt_ne, Finset.mem_univ _, Prod.ext ?_ ?_⟩
        · have h1 : (x + t) * (x - t) = (cbar : k) := by linear_combination hxt
          have h2 : (cbar : k) * (x + t)⁻¹ = x - t := by rw [← h1, mul_comm (x + t), mul_assoc, mul_inv_cancel₀ hxpt_ne, mul_one]
          simp only [φ, Units.val_mk0, h2]; field_simp [hk2]; ring
        · have h1 : (x + t) * (x - t) = (cbar : k) := by linear_combination hxt
          have h2 : (cbar : k) * (x + t)⁻¹ = x - t := by rw [← h1, mul_comm (x + t), mul_assoc, mul_inv_cancel₀ hxpt_ne, mul_one]
          simp only [φ, Units.val_mk0, h2]; field_simp [hk2]; ring
      exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp [Fintype.card_units]))
    let G := (Finset.univ \ Z0).sigma (fun x ↦ Finset.univ.filter (fun t : k ↦ t ^ 2 = x ^ 2 - (cbar : k)))
    have hG_ge : 2 * (Fintype.card k - Z0.card) ≤ P_sol.card := by
      have hcard_G : G.card = ∑ x ∈ Finset.univ \ Z0,
          (Finset.univ.filter (fun t : k ↦ t ^ 2 = x ^ 2 - (cbar : k))).card := by simp [G]
      have heach : ∀ x ∈ Finset.univ \ Z0,
          2 ≤ (Finset.univ.filter (fun t : k ↦ t ^ 2 = x ^ 2 - (cbar : k))).card := fun x hx ↦ by
        obtain ⟨t₀, _, ht₀⟩ := Finset.mem_image.mp (hall x)
        have hnz : x ^ 2 - (cbar : k) ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        have ht₀_ne : t₀ ≠ -t₀ := fun h0 ↦ hnz <| by
          have h2t : (2 : k) * t₀ = 0 := by linear_combination h0
          rcases mul_eq_zero.mp h2t with h | h
          · exact absurd h hk2
          · rw [← ht₀, h, zero_pow two_ne_zero]
        have hsub2 : ({t₀, -t₀} : Finset k) ⊆ Finset.univ.filter (fun t : k ↦ t ^ 2 = x ^ 2 - (cbar : k)) := fun t ht ↦ by
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩
          · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [neg_sq]; exact ht₀⟩
        calc 2 = ({t₀, -t₀} : Finset k).card := (Finset.card_pair ht₀_ne).symm
          _ ≤ (Finset.univ.filter (fun t : k ↦ t ^ 2 = x ^ 2 - (cbar : k))).card :=
            Finset.card_le_card hsub2
      have hinj_G : G.card ≤ P_sol.card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, p.2)) (fun p hp' ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_sigma] at hp'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hp'.2]; ring⟩
        · exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
      have hsdiff : (Finset.univ \ Z0).card = Fintype.card k - Z0.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      calc 2 * (Fintype.card k - Z0.card) = ∑ _ ∈ Finset.univ \ Z0, 2 := by rw [Finset.sum_const, smul_eq_mul, hsdiff, mul_comm]
        _ ≤ G.card := hcard_G ▸ Finset.sum_le_sum heach
        _ ≤ P_sol.card := hinj_G
    omega
  obtain ⟨x_bar, hx_bar⟩ := hex_k
  obtain ⟨x_int, hx_int⟩ := IsLocalRing.residue_surjective x_bar
  refine ⟨v, (x_int : L_v), hv_not, hequiv.le_one_iff_le_one.mp x_int.2, fun ⟨y, hy⟩ ↦ ?_⟩
  have hx2_val : Valued.v ((x_int : L_v) ^ 2 - algebraMap F L_v c) = 1 := by
    have hres : π (x_int ^ 2 - uc.val) = x_bar ^ 2 - (cbar : k) := by
      rw [map_sub, map_pow, hx_int]; rfl
    have hnz : x_bar ^ 2 - (cbar : k) ≠ 0 := fun h0 ↦ hx_bar (h0 ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by norm_num⟩)
    have hu : IsUnit (x_int ^ 2 - uc.val) := by
      by_contra hnu
      exact hnz (hres ▸ (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    exact hequiv.eq_one_iff_eq_one.mp ((Valuation.integer.integers _).valuation_unit hu.unit)
  have hy_val : Valued.v y = 1 := by
    have hsq : Valued.v y ^ 2 = 1 := by rw [← map_pow, sq, ← hy]; exact hx2_val
    rcases lt_trichotomy (Valued.v y) 1 with h | h | h
    · have hlt2 : Valued.v y ^ 2 < 1 := pow_lt_one₀ (zero_le : 0 ≤ Valued.v y) h two_ne_zero
      rw [hsq] at hlt2; exact absurd hlt2 (lt_irrefl 1)
    · exact h
    · have hgt2 : 1 < Valued.v y ^ 2 := one_lt_pow₀ h two_ne_zero
      rw [hsq] at hgt2; exact absurd hgt2 (lt_irrefl 1)
  have hy_int : y ∈ 𝒪[L_v] := hequiv.le_one_iff_le_one.mpr hy_val.le
  have hpi : π (⟨y, hy_int⟩ ^ 2) = x_bar ^ 2 - (cbar : k) := by
    have heq_int : (⟨y, hy_int⟩ : 𝒪[L_v]) ^ 2 = x_int ^ 2 - uc.val := Subtype.ext <| by
      simpa [uc, sq] using hy.symm
    rw [heq_int, map_sub, map_pow, hx_int]; rfl
  exact hx_bar (Finset.mem_image.mpr ⟨π ⟨y, hy_int⟩, Finset.mem_univ _, by rw [← hpi, map_pow]⟩)

end QuatLocalSplitAux

end Lib.HilbertGalois.Carayol
