module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux5
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStarMat
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux6
import TauCeti.RingTheory.Valuation.Basic

/-!
# Carayol CM Realization Helpers (Part 7): `proIwahori(w₁)` + Off-`{w₁, star w₁}` Congruence Cover

Proves `carayolNeatK0_contains_proIwahori_congr_off`: using a split sibling `w₂ ≠ w₁, star w₁`
above `w₁.below ℚ`, any scale-1 integral `k` in `proIwahori(w₁)` congruent to `1 (mod M_congr)`
away from `{w₁, star w₁}` lies in `carayolNeatK0`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ProIwahoriCongrOff

theorem carayolNeatK0_contains_proIwahori_congr_off {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (hK_open : IsOpen (K : Set D.QuatAdelic))
    {τ₀ : InfinitePlace F} {wt : QuatWeight F} {f_D : IndefQuatFn D τ₀ wt}
    (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0)
    {ω_D : New.AlgHeckeChar F}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D z g)
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁_star : star w₁ ≠ w₁)
    (p_neat : ℕ) (hp_prime : p_neat.Prime)
    (hp_w1 : (p_neat : 𝓞 F) ∉ (w₁.below F).asIdeal)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K (w₁.below F) φ₁)
    (w₂ : New.FinPlace (cmCompositum F d)) (hw₂_ne : w₂ ≠ w₁) (hsw₂_ne : w₂ ≠ star w₁)
    (hw₂_below : w₂.below ℚ = w₁.below ℚ)
    (φ₂ : D.atFinPlace (w₂.below F) ≃ₐ[New.LocField (w₂.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₂.below F)))
    (hmax₂ : IsMaximalCompactAt D K (w₂.below F) φ₂)
    (hχ_unr_sw1 : ∀ u : (New.LocField (star w₁))ˣ, Valued.v u.val = 1 →
      χ_base.val.1 (New.locIdele (star w₁) u) = 1) :
    ∃ M_congr : ℕ, 0 < M_congr ∧ p_neat ∣ M_congr ∧
      ∀ k : carayolSimilAdelic D d,
        carayolSimilScaleVal k = 1 →
        k.val.val ∈ adelicCarayolOrder 𝒪 d →
        (k⁻¹).val.val ∈ adelicCarayolOrder 𝒪 d →
        carayolLocalMatAt w₁ φ₁ k ∈ New.proIwahori →
        (∀ w : New.FinPlace (cmCompositum F d), w ≠ w₁ → w ≠ star w₁ →
          ∃ y ∈ localCarayolOrder 𝒪 d w,
            carayolEvalAtE D (cmCompositum F d) w k.val.val = 1 + (M_congr : New.LocField w) • y) →
        k ∈ carayolNeatK0 𝒪 K ω_D.val.1 χ_base.val.1 w₁ p_neat := by
  let E := cmCompositum F d
  obtain ⟨⟨M_base, hM_base_pos, hcongr_le⟩, _⟩ :=
    carayolNeatK0_contains_congr_and_isOpen 𝒪 hK_open ω_D.property.1 χ_base.property.1
      w₁ hp_prime.pos
  let p₁ : ℕ := (w₁.below F).q.minFac
  have hp₁_prime : p₁.Prime := Nat.minFac_prime (Nat.ne_of_gt (w₁.below F).one_lt_q)
  let M_congr : ℕ := p_neat * M_base * p₁
  have hM_pos : 0 < M_congr := mul_pos (mul_pos hp_prime.pos hM_base_pos) hp₁_prime.pos
  refine ⟨M_congr, hM_pos, dvd_mul_of_dvd_left (dvd_mul_right p_neat M_base) p₁,
    fun k hk_sc hk_ord hki_ord hk_pro hk_off ↦ ?_⟩
  let M_loc : GL (Fin 2) (New.LocField w₁) := carayolLocalMatAt w₁ φ₁ k
  obtain ⟨M₀, hM₀_mem, hA₀_map⟩ := lift_proIwahori_to_below_intGL w₁ hw₁_star hk_pro
  have hpw₁_E : (p_neat : 𝓞 E) ∉ w₁.asIdeal := fun h ↦ hp_w1 <| Ideal.mem_comap.mpr (by simpa using h)
  have hpsw₁_E : (p_neat : 𝓞 E) ∉ (star w₁).asIdeal := fun h ↦ hpw₁_E <| by
    have hst : star (p_neat : 𝓞 E) = (p_neat : 𝓞 E) := map_natCast (starRingEnd (𝓞 E)) p_neat
    exact hst ▸ (New.mem_star_place (w := w₁) (x := (p_neat : 𝓞 E))).mp h
  let k₁ := carayolSplitUnitElem w₁ hw₁_star (Units.map φ₁.symm.toMonoidHom M₀)
  have hk₁_mem : k₁ ∈ carayolNeatK0 𝒪 K ω_D.val.1 χ_base.val.1 w₁ p_neat :=
    mem_carayolNeatK0_of_splitUnitElem hK_le hfK hf_ne hω χ_base.val.1 w₁ p_neat hw₁_star φ₁ hmax₁
      hpw₁_E hpsw₁_E hχ_unr_sw1 hw₁_star hM₀_mem
  let k_away := k₁⁻¹ * k
  have hk_away_sc : carayolSimilScaleVal k_away = 1 := by
    rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_inv, hk₁_mem.1, hk_sc, inv_one, one_mul]
  have hk_away_ord : k_away.val.val ∈ adelicCarayolOrder 𝒪 d :=
    (adelicCarayolOrder 𝒪 d).mul_mem hk₁_mem.2.2.1 hk_ord
  have hk_away_inv_ord : (k_away⁻¹).val.val ∈ adelicCarayolOrder 𝒪 d := by
    have hinv : (k_away⁻¹).val.val = (k⁻¹).val.val * k₁.val.val := by
      simp [k_away, _root_.mul_inv_rev]
    rw [hinv]; exact (adelicCarayolOrder 𝒪 d).mul_mem hki_ord hk₁_mem.2.1
  have hq_ev (w : New.FinPlace E) (x : (D.atFinPlace (w₁.below F))ˣ) :
      carayolEvalAtE D E w (carayolQuatInclAdelic D E (D.singleQuatUnit (w₁.below F) x)).val =
        carayolLocalQuatIncl D d w (D.evalAt (w.below F) (D.singleQuatUnit (w₁.below F) x)).val :=
    QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
  let x₀ := Units.map φ₁.symm.toMonoidHom M₀
  have hfac₁ := carayolSplitUnitElem_eq_cm_mul_quat w₁ hw₁_star x₀
  have hfac_ev (w : New.FinPlace E) (hsw : w ≠ star w₁) :
      carayolEvalAtE D E w k₁.val.val =
        carayolLocalQuatIncl D d w (D.evalAt (w.below F) (D.singleQuatUnit (w₁.below F) x₀)).val := by
    have hcm : carayolEvalAtE D E w (Units.map (carayolCMInclAdelic D E).toMonoidHom
          (carayolSplitCentralFactor w₁ x₀)).val = 1 :=
      QuaternionAlgebra.ext (New.locIdele_apply_of_ne hsw _) (map_zero _) (map_zero _) (map_zero _)
    have hk := congrArg (fun u : carayolAdelicUnits D E ↦ carayolEvalAtE D E w u.val) hfac₁
    change carayolEvalAtE D E w k₁.val.val =
      carayolEvalAtE D E w (Units.map (carayolCMInclAdelic D E).toMonoidHom
        (carayolSplitCentralFactor w₁ x₀)).val *
      carayolEvalAtE D E w (carayolQuatInclAdelic D E (D.singleQuatUnit (w₁.below F) x₀)).val at hk
    rw [hk, hcm, one_mul, hq_ev]
  have hk₁_w1 : carayolEvalAtE D E w₁ k₁.val.val = carayolEvalAtE D E w₁ k.val.val := by
    have hq_self : (D.evalAt (w₁.below F) (D.singleQuatUnit (w₁.below F) x₀)).val = φ₁.symm M₀.val :=
      QuaternionAlgebra.ext (by change (1 + New.singleAdele (w₁.below F) _ : New.𝔸f F) _ = _; simp [x₀])
        (by change (New.singleAdele (w₁.below F) _ : New.𝔸f F) _ = _; simp [x₀])
        (by change (New.singleAdele (w₁.below F) _ : New.𝔸f F) _ = _; simp [x₀])
        (by change (New.singleAdele (w₁.below F) _ : New.𝔸f F) _ = _; simp [x₀])
    apply (carayolSplitMatIso d w₁ φ₁).injective
    rw [hfac_ev w₁ hw₁_star.symm, hq_self, carayolSplitMatIso_localQuatIncl, φ₁.apply_symm_apply]; exact hA₀_map
  have hk_away_w1 : carayolEvalAtE D E w₁ k_away.val.val = 1 := by
    have heq : (k₁⁻¹ : carayolSimilAdelic D d).val.val * k₁.val.val = 1 := by simp
    change carayolEvalAtE D E w₁ ((k₁⁻¹ : carayolSimilAdelic D d).val.val * k.val.val) = 1
    rw [map_mul, ← hk₁_w1, ← map_mul, heq, map_one]
  have hk₁_off {w : New.FinPlace E} (hw1 : w ≠ w₁) (hsw1 : w ≠ star w₁) :
      carayolEvalAtE D E w k₁.val.val = 1 := by
    have hbel : w.below F ≠ w₁.below F := fun hb ↦ (cmCompositum_places_above_eq_pair hb).elim hw1 hsw1
    have hq_bel : (D.evalAt (w.below F) (D.singleQuatUnit (w₁.below F) x₀)).val = 1 :=
      QuaternionAlgebra.ext
        (by change (1 + New.singleAdele (w₁.below F) _ : New.𝔸f F) _ = _; simp [New.singleAdele_of_ne hbel])
        (by change (New.singleAdele (w₁.below F) _ : New.𝔸f F) _ = _; simp [New.singleAdele_of_ne hbel])
        (by change (New.singleAdele (w₁.below F) _ : New.𝔸f F) _ = _; simp [New.singleAdele_of_ne hbel])
        (by change (New.singleAdele (w₁.below F) _ : New.𝔸f F) _ = _; simp [New.singleAdele_of_ne hbel])
    rw [hfac_ev w hsw1, hq_bel, map_one]
  have hk_away_off {w : New.FinPlace E} (hw1 : w ≠ w₁) (hsw1 : w ≠ star w₁) :
      ∃ y ∈ localCarayolOrder 𝒪 d w,
        carayolEvalAtE D E w k_away.val.val = 1 + (M_congr : New.LocField w) • y := by
    obtain ⟨y, hy, hky⟩ := hk_off w hw1 hsw1
    have hk1i : carayolEvalAtE D E w (k₁⁻¹ : carayolSimilAdelic D d).val.val = 1 := by
      have hm : (k₁⁻¹ : carayolSimilAdelic D d).val.val * k₁.val.val = 1 := by
        simp
      have h := congrArg (carayolEvalAtE D E w) hm
      rw [map_mul, map_one, hk₁_off hw1 hsw1, mul_one] at h; exact h
    refine ⟨y, hy, ?_⟩
    change carayolEvalAtE D E w ((k₁⁻¹ : carayolSimilAdelic D d).val.val * k.val.val) = _
    rw [map_mul, hk1i, one_mul, hky]
  obtain ⟨ε, hε_eq⟩ : ∃ ε : (New.Ô ℚ)ˣ,
      k_away.val.val * carayolStarAdelic k_away.val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
    obtain ⟨c, ε, hc_pos, hrel⟩ := k_away.property
    have hc1 : c = 1 :=
      (rat_pos_mul_unit_Ô_inj hc_pos (carayolSimilScaleVal_pos k_away)
        (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re
          (hrel.symm.trans k_away.property.choose_spec.choose_spec.2)))).trans hk_away_sc
    rw [hc1, map_one, one_mul] at hrel; exact ⟨ε, hrel⟩
  have hp₁_w1F : (p₁ : 𝓞 F) ∈ (w₁.below F).asIdeal := by
    obtain ⟨q_pr, f, -, hq_mem, hq_pr, hqf⟩ := (w₁.below F).asIdeal.exists_prime_and_absNorm_eq_pow
    have hdvd_pow : p₁ ∣ q_pr ^ f := by rw [← hqf]; exact Nat.minFac_dvd _
    exact ((Nat.prime_dvd_prime_iff_eq hp₁_prime hq_pr).mp (hp₁_prime.dvd_of_dvd_pow hdvd_pow)) ▸ hq_mem
  have hp₁_w2 : (p₁ : 𝓞 E) ∈ w₂.asIdeal := by
    have h1 : (p₁ : 𝓞 ℚ) ∈ (w₁.below ℚ).asIdeal := Ideal.mem_comap.mpr (by simpa using hp₁_w1F)
    rw [← hw₂_below] at h1
    simpa using Ideal.mem_comap.mp h1
  have hv_p1_w2 : Valued.v (p₁ : New.LocField w₂) < 1 := by
    rw [show (p₁ : New.LocField w₂) = algebraMap E (New.LocField w₂) ((p₁ : 𝓞 E) : E) by simp,
      New.v_algebraMap_eq_intValuation]
    exact (w₂.intValuation_lt_one_iff_mem _).mpr hp₁_w2
  have hv_M_w2 : Valued.v (M_congr : New.LocField w₂) < 1 := by
    rw [show (M_congr : New.LocField w₂) = (p_neat * M_base : ℕ) * (p₁ : New.LocField w₂) by
      simp [M_congr, mul_assoc], map_mul]
    calc Valued.v ((p_neat * M_base : ℕ) : New.LocField w₂) * Valued.v (p₁ : New.LocField w₂)
        ≤ 1 * Valued.v (p₁ : New.LocField w₂) :=
          mul_le_mul_of_nonneg_right (Valuation.map_natCast_le_one _ _) zero_le
      _ = Valued.v (p₁ : New.LocField w₂) := one_mul _
      _ < 1 := hv_p1_w2
  have hM_ne_w2 : (M_congr : New.LocField w₂) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  obtain ⟨y₂, hy₂, hky₂⟩ := hk_away_off hw₂_ne hsw₂_ne
  obtain ⟨y₂', hy₂', hky₂'⟩ := hk_away_off (fun h ↦ hsw₂_ne (by rw [← h, star_star]))
    (fun h ↦ hw₂_ne (star_injective h))
  let φ₂' := star_place_below_eq w₂ ▸ φ₂
  let M₂ := carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ (carayolEvalAtE D E w₂ k_away.val.val)
  let N₂ := (carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂'
    (carayolEvalAtE D E (star w₂) k_away.val.val)).map (New.conjLoc (star_star w₂))
  let ε_w₂ : New.LocField w₂ := New.evalAt w₂ (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))
  have hM₂_sub (i j) : ((M₂ - 1) i j) / (M_congr : New.LocField w₂) ∈ New.LocInt w₂ := by
    have h1 : M₂ - 1 = (M_congr : New.LocField w₂) • carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ y₂ := by
      rw [← map_one (carayolSplitMatIso (F := F) (D := D) d w₂ φ₂), ← map_sub, hky₂, add_sub_cancel_left,
        map_smul]
    rw [h1, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hM_ne_w2]
    exact (carayolSplitMatIso_localOrder_iff hK_le hmax₂ y₂).mp hy₂ i j
  have hN₂_sub (i j) : ((N₂ - 1) i j) / (M_congr : New.LocField w₂) ∈ New.LocInt w₂ := by
    have hmax_cast : ∀ {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
        {φ : D.atFinPlace u₂ ≃ₐ[New.LocField u₂] Matrix (Fin 2) (Fin 2) (New.LocField u₂)},
        IsMaximalCompactAt D K u₂ φ → IsMaximalCompactAt D K u₁ (h ▸ φ) := by
      rintro u₁ u₂ rfl φ h; exact h
    have hmax₂' : IsMaximalCompactAt D K ((star w₂).below F) φ₂' :=
      hmax_cast (star_place_below_eq w₂) hmax₂
    have hord := (carayolSplitMatIso_localOrder_iff hK_le hmax₂' y₂').mp hy₂' i j
    have h1 : N₂ - 1 = (M_congr : New.LocField w₂) •
        (carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂' y₂').map (New.conjLoc (star_star w₂)) := by
      have hm1 : carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂'
          (carayolEvalAtE D E (star w₂) k_away.val.val) - 1 =
          (M_congr : New.LocField (star w₂)) •
            carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂' y₂' := by
        rw [← map_one (carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂'), ← map_sub, hky₂',
          add_sub_cancel_left, map_smul]
      apply Matrix.ext; intro p q
      rw [Matrix.sub_apply]
      change (New.conjLoc (star_star w₂)) _ - (1 : Matrix (Fin 2) (Fin 2) _) p q = _
      rw [← show (New.conjLoc (star_star w₂)) ((1 : Matrix (Fin 2) (Fin 2) _) p q) =
          (1 : Matrix (Fin 2) (Fin 2) _) p q from by fin_cases p <;> fin_cases q <;> simp,
        ← map_sub]
      change New.conjLoc (star_star w₂) ((carayolSplitMatIso d (star w₂) φ₂'
        (carayolEvalAtE D E (star w₂) k_away.val.val) - 1) p q) = _
      rw [hm1, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]; rfl
    rw [h1, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hM_ne_w2, Matrix.map_apply,
      New.mem_LocInt, New.v_conjLoc]
    exact New.mem_LocInt.mp hord
  have hrel₂ : M₂.det • N₂ = ε_w₂ • M₂ := carayolSimil_mat_star_rel d w₂ φ₂ hε_eq
  have hM₂_00_v1 : Valued.v (M₂ 0 0) = 1 := by
    have hlt : Valued.v (M₂ 0 0 - 1) < 1 := by
      have hd := New.mem_LocInt.mp (hM₂_sub 0 0)
      rw [show M₂ 0 0 - 1 = (M_congr : New.LocField w₂) * ((M₂ 0 0 - 1) / M_congr) by
        field_simp [hM_ne_w2], map_mul]
      exact mul_lt_one_of_lt_of_le hv_M_w2 hd
    have hle : Valued.v (M₂ 0 0) ≤ 1 := by
      rw [show M₂ 0 0 = 1 + (M₂ 0 0 - 1) by ring]; exact Valued.v.map_add_le (by rw [map_one]) hlt.le
    refine le_antisymm hle (not_lt.mp fun hlt2 ↦ ?_)
    have h1 : Valued.v (1 : New.LocField w₂) < 1 := by
      rw [show (1 : New.LocField w₂) = M₂ 0 0 - (M₂ 0 0 - 1) by ring]; exact Valued.v.map_sub_lt hlt2 hlt
    rw [map_one] at h1; exact lt_irrefl _ h1
  have hdiv_w2 : (ε_w₂ - 1) / (M_congr : New.LocField w₂) ∈ New.LocInt w₂ := by
    let O := (New.LocInt w₂).toSubring
    have mem_O {z : New.LocField w₂} (hz : z ∈ New.LocInt w₂) : z ∈ O := hz
    have hmem (z : New.LocField w₂) (hz : z / (M_congr : New.LocField w₂) ∈ O) :
        z ∈ O := by
      have hz2 : z = (M_congr : New.LocField w₂) * (z / M_congr) := by field_simp [hM_ne_w2]
      rw [hz2]; exact O.mul_mem (New.mem_LocInt.mpr hv_M_w2.le) hz
    have hM_int' (i j) : M₂ i j ∈ O := by
      by_cases hij : i = j
      · subst hij; rw [show M₂ i i = 1 + (M₂ i i - 1) by ring]
        exact O.add_mem O.one_mem (hmem _ (mem_O (by simpa using hM₂_sub i i)))
      · exact hmem _ (mem_O (by simpa [Matrix.one_apply_ne hij] using hM₂_sub i j))
    have hN00_int : N₂ 0 0 ∈ O := by
      rw [show N₂ 0 0 = 1 + (N₂ 0 0 - 1) by ring]
      exact O.add_mem O.one_mem (hmem _ (mem_O (by simpa using hN₂_sub 0 0)))
    have hdet_div : (M₂.det - 1) / (M_congr : New.LocField w₂) ∈ O := by
      have hd : (M₂.det - 1) / (M_congr : New.LocField w₂) =
          ((M₂ - 1) 0 0 / M_congr) * M₂ 1 1 + ((M₂ - 1) 1 1 / M_congr) -
            M₂ 0 1 * ((M₂ - 1) 1 0 / M_congr) := by
        rw [Matrix.det_fin_two]; simp; field_simp [hM_ne_w2]; ring
      rw [hd]; exact O.sub_mem (O.add_mem (O.mul_mem (hM₂_sub 0 0) (hM_int' 1 1)) (hM₂_sub 1 1))
        (O.mul_mem (hM_int' 0 1) (hM₂_sub 1 0))
    have h00 := congrFun (congrFun hrel₂ 0) 0
    dsimp only [Matrix.smul_apply, smul_eq_mul] at h00
    have hnum : (M₂ 0 0 * ((ε_w₂ - 1) / M_congr)) =
        ((M₂.det - 1) / M_congr) * N₂ 0 0 + ((N₂ - 1) 0 0 / M_congr) - ((M₂ - 1) 0 0 / M_congr) := by
      have h1 : (N₂ - 1) 0 0 = N₂ 0 0 - 1 := by simp
      have h2 : (M₂ - 1) 0 0 = M₂ 0 0 - 1 := by simp
      rw [h1, h2]; field_simp [hM_ne_w2]; linear_combination -h00
    have hmul_mem : M₂ 0 0 * ((ε_w₂ - 1) / M_congr) ∈ O := by
      rw [hnum]; exact O.sub_mem (O.add_mem (O.mul_mem hdet_div hN00_int) (hN₂_sub 0 0)) (hM₂_sub 0 0)
    refine calc Valued.v ((ε_w₂ - 1) / (M_congr : New.LocField w₂))
        = 1 * Valued.v ((ε_w₂ - 1) / (M_congr : New.LocField w₂)) := (one_mul _).symm
      _ = Valued.v (M₂ 0 0) * Valued.v ((ε_w₂ - 1) / (M_congr : New.LocField w₂)) := by rw [hM₂_00_v1]
      _ = Valued.v (M₂ 0 0 * ((ε_w₂ - 1) / M_congr)) := (map_mul _ _ _).symm
      _ ≤ 1 := New.mem_LocInt.mp hmul_mem
  have hdiv_sw1 : (New.evalAt (star w₁) (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) - 1) /
      (M_congr : New.LocField (star w₁)) ∈ New.LocInt (star w₁) := by
    have heq2 : (ε_w₂ - 1) / (M_congr : New.LocField w₂) =
        New.locMap (algebraMap ℚ E) rfl
          (((ε.val : New.𝔸f ℚ) (w₂.below ℚ) - 1) / (M_congr : New.LocField (w₂.below ℚ))) := by
      rw [map_div₀, map_sub, map_one, map_natCast, ← New.adeleMap_apply (algebraMap ℚ E) rfl]; rfl
    have hdiv_q : ((ε.val : New.𝔸f ℚ) (w₁.below ℚ) - 1) /
        (M_congr : New.LocField (w₁.below ℚ)) ∈ New.LocInt (w₁.below ℚ) := by
      obtain ⟨r2, hr2, hpow2⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) (rfl : w₂.below ℚ = w₂.below ℚ)
      rw [heq2, New.mem_LocInt, hpow2] at hdiv_w2
      have hvq : Valued.v (((ε.val : New.𝔸f ℚ) (w₂.below ℚ) - 1) /
          (M_congr : New.LocField (w₂.below ℚ))) ≤ 1 :=
        (pow_le_one_iff_of_nonneg zero_le hr2).mp hdiv_w2
      have hcast : ∀ (u₁ u₂ : New.FinPlace ℚ), u₁ = u₂ →
          (((ε.val : New.𝔸f ℚ) u₁ - 1) / (M_congr : New.LocField u₁) ∈ New.LocInt u₁) →
          (((ε.val : New.𝔸f ℚ) u₂ - 1) / (M_congr : New.LocField u₂) ∈ New.LocInt u₂) := by
        rintro _ _ rfl h; exact h
      exact hcast _ _ hw₂_below (New.mem_LocInt.mpr hvq)
    have hcast_sw : (star w₁).below ℚ = w₁.below ℚ := by
      ext x
      have hsq : star (RingOfIntegers.mapRingHom (algebraMap ℚ E) x) =
          RingOfIntegers.mapRingHom (algebraMap ℚ E) x :=
        Subtype.ext (by change starRingEnd E (algebraMap ℚ E x.1) = algebraMap ℚ E x.1; simp)
      change RingOfIntegers.mapRingHom (algebraMap ℚ E) x ∈ (star w₁).asIdeal ↔
        RingOfIntegers.mapRingHom (algebraMap ℚ E) x ∈ w₁.asIdeal
      rw [New.mem_star_place, hsq]
    obtain ⟨r1, _, hpow1⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) hcast_sw
    have heq1 : (New.evalAt (star w₁) (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) - 1) /
        (M_congr : New.LocField (star w₁)) =
        New.locMap (algebraMap ℚ E) hcast_sw
          (((ε.val : New.𝔸f ℚ) (w₁.below ℚ) - 1) / (M_congr : New.LocField (w₁.below ℚ))) := by
      rw [map_div₀, map_sub, map_one, map_natCast, ← New.adeleMap_apply (algebraMap ℚ E) hcast_sw]; rfl
    rw [heq1, New.mem_LocInt, hpow1]
    exact pow_le_one₀ zero_le (New.mem_LocInt.mp hdiv_q)
  have hk_away_sw1 : ∃ y ∈ localCarayolOrder 𝒪 d (star w₁),
      carayolEvalAtE D E (star w₁) k_away.val.val = 1 + (M_congr : New.LocField (star w₁)) • y := by
    let φ₁' := star_place_below_eq w₁ ▸ φ₁
    let ε_sw₁ := New.evalAt (star w₁) (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))
    have hrel₁ := carayolSimil_mat_star_rel d w₁ φ₁ hε_eq
    have hM1 : carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
        (carayolEvalAtE D E w₁ k_away.val.val) = 1 := by rw [hk_away_w1, map_one]
    dsimp only at hrel₁
    rw [hM1, Matrix.det_one, one_smul] at hrel₁
    have hσ_eps : New.conjLoc (star_star w₁) ε_sw₁ =
        New.evalAt w₁ (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
      have hst : star (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) =
          New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ) := by
        rw [New.star_eq_adeleMap, New.adeleMap_adeleMap]
        exact congrArg (fun f : ℚ →+* E ↦ New.adeleMap f _) (RingHom.ext fun q ↦ by simp)
      have happ := New.adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp (star_star w₁))
        (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))
      rw [← New.star_eq_adeleMap, hst] at happ
      exact happ.symm
    let M' := carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₁'
      (carayolEvalAtE D E (star w₁) k_away.val.val)
    have hM'_eq : M' = ε_sw₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField (star w₁))) := by
      apply Matrix.ext; intro i j
      apply (New.conjLoc (star_star w₁)).injective
      have h := congrFun (congrFun hrel₁ i) j
      change New.conjLoc (star_star w₁) (M' i j) =
        New.evalAt w₁ (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) *
          (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) i j at h
      rw [h]
      fin_cases i <;> fin_cases j <;> simp [hσ_eps]
    have hev_sw1 : carayolEvalAtE D E (star w₁) k_away.val.val =
        algebraMap (New.LocField (star w₁)) (carayolLocalAlg D E (star w₁)) ε_sw₁ := by
      apply (carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₁').injective
      change M' = _
      rw [hM'_eq, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    let y_sw1 : carayolLocalAlg D E (star w₁) :=
      algebraMap (New.LocField (star w₁)) (carayolLocalAlg D E (star w₁))
        ((ε_sw₁ - 1) / (M_congr : New.LocField (star w₁)))
    have hy_sw1 : y_sw1 ∈ localCarayolOrder 𝒪 d (star w₁) :=
      Subring.subset_closure (Or.inl ⟨⟨_, hdiv_sw1⟩, rfl⟩)
    refine ⟨y_sw1, hy_sw1, ?_⟩
    have hM_ne_sw1 : (M_congr : New.LocField (star w₁)) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hdecomp : ε_sw₁ = 1 + (M_congr : New.LocField (star w₁)) *
        ((ε_sw₁ - 1) / (M_congr : New.LocField (star w₁))) := by field_simp [hM_ne_sw1]; ring
    rw [hev_sw1, hdecomp, map_add, map_one, map_mul, Algebra.smul_def]
  have hk_away_all (w : New.FinPlace E) : ∃ y ∈ localCarayolOrder 𝒪 d w,
      carayolEvalAtE D E w k_away.val.val = 1 + (M_congr : New.LocField w) • y := by
    by_cases hw1 : w = w₁
    · subst hw1; exact ⟨0, (localCarayolOrder 𝒪 d w).zero_mem, by rw [hk_away_w1, smul_zero, add_zero]⟩
    · by_cases hsw1 : w = star w₁
      · subst hsw1; exact hk_away_sw1
      · exact hk_away_off hw1 hsw1
  let uM := (New.isUnit_natCast_finAdele (E := E) hM_pos.ne').unit
  have huM_mul : (M_congr : New.𝔸f E) * uM⁻¹.val = 1 := by
    change uM.val * uM⁻¹.val = 1; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let y_glob : carayolAdelicAlg D E := uM⁻¹.val • (k_away.val.val - 1)
  have hy_glob : y_glob ∈ adelicCarayolOrder 𝒪 d := fun w ↦ by
    obtain ⟨y_w, hy_w, hky_w⟩ := hk_away_all w
    have hM_ne : (M_congr : New.LocField w) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have huM : (uM⁻¹.val : New.𝔸f E) w = (M_congr : New.LocField w)⁻¹ :=
      eq_inv_of_mul_eq_one_right (congrArg (fun a : New.𝔸f E ↦ a w) huM_mul)
    have hsm_ev : carayolEvalAtE D E w (uM⁻¹.val • (k_away.val.val - 1)) =
        (uM⁻¹.val w) • (carayolEvalAtE D E w k_away.val.val - 1) :=
      QuaternionAlgebra.ext rfl rfl rfl rfl
    change carayolEvalAtE D E w (uM⁻¹.val • (k_away.val.val - 1)) ∈ _
    rw [hsm_ev, huM, hky_w, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
    exact hy_w
  have hk_away_eq : k_away.val.val = 1 + (M_congr : ℤ) • y_glob := by
    have hcast_sm : (M_congr : ℤ) • y_glob = (M_congr : New.𝔸f E) • y_glob := by
      ext <;> simp [Algebra.smul_def]
    have h1 : (M_congr : ℤ) • y_glob = k_away.val.val - 1 := by
      rw [hcast_sm]; change (M_congr : New.𝔸f E) • (uM⁻¹.val • (k_away.val.val - 1)) = _
      rw [smul_smul, huM_mul, one_smul]
    rw [h1, add_sub_cancel]
  let y'_glob : carayolAdelicAlg D E := -((k_away⁻¹ : carayolSimilAdelic D d).val.val * y_glob)
  have hy'_glob : y'_glob ∈ adelicCarayolOrder 𝒪 d :=
    (adelicCarayolOrder 𝒪 d).neg_mem ((adelicCarayolOrder 𝒪 d).mul_mem hk_away_inv_ord hy_glob)
  have hki_away_eq : (k_away⁻¹ : carayolSimilAdelic D d).val.val = 1 + (M_congr : ℤ) • y'_glob := by
    have hm : (k_away⁻¹ : carayolSimilAdelic D d).val.val * k_away.val.val = 1 := by simp
    have hsub : k_away.val.val - 1 = (M_congr : ℤ) • y_glob := by rw [hk_away_eq, add_sub_cancel_left]
    calc (k_away⁻¹ : carayolSimilAdelic D d).val.val
        = 1 - (k_away⁻¹ : carayolSimilAdelic D d).val.val * (k_away.val.val - 1) := by
          rw [mul_sub, mul_one, hm]; abel
      _ = 1 + (M_congr : ℤ) • y'_glob := by rw [hsub, mul_smul_comm, sub_eq_add_neg, ← smul_neg]
  have hk_away_base : k_away ∈ carayolCongruenceSimil 𝒪 d (p_neat * M_base) := by
    have hMeq : (M_congr : ℤ) = (p_neat * M_base : ℕ) * (p₁ : ℤ) := by simp [M_congr]
    refine ⟨hk_away_sc, ⟨(p₁ : ℤ) • y_glob, (adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy_glob _,
        by rw [hk_away_eq, hMeq, mul_smul]⟩,
      ⟨(p₁ : ℤ) • y'_glob, (adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy'_glob _, by
        change (k_away⁻¹ : carayolSimilAdelic D d).val.val = _
        rw [hki_away_eq, hMeq, mul_smul]⟩⟩
  have hk_away_mem : k_away ∈ carayolNeatK0 𝒪 K ω_D.val.1 χ_base.val.1 w₁ p_neat :=
    hcongr_le hk_away_base
  rw [(mul_inv_cancel_left k₁ k).symm]
  exact (carayolNeatK0 𝒪 K ω_D.val.1 χ_base.val.1 w₁ p_neat).mul_mem hk₁_mem hk_away_mem

end ProIwahoriCongrOff

end Lib.HilbertGalois.Carayol
