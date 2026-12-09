module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverBase
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeel
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
import Lib.HilbertGalois.Carayol.CarayolSimilFactor

/-!
# Auxiliary Lemmas for Level-Matched `CarayolLevelCoverDatum` (Part 1)

1. `carayolLevelCover_baseQuot_and_M_lev`: proves `M_base_quot = pkg.r ^ pkg.i_cut * Nat.card J₀`
   kills `carayolAdelicDualLat' / ℳ` (and is coprime to `Q`), and produces `M_lev > 0` killing both
   `carayolAdelicDualLat' / ℳ` and all extra torsion vectors `a j`.
2. `carayolCongrLevelStab_mem_of_local_match`: local-membership criterion for `carayolCongrLevelStab`
   at any place `w` coprime to `M_base_quot` and outside `W_congr ∪ star W_congr`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LevelMatchHelpers

/-- `M_base_quot := pkg.r ^ pkg.i_cut * Nat.card J₀` kills `carayolAdelicDualLat' / ℳ` and is coprime
to every `q ∈ Q`; multiplying by `absNorm (span {α_lev})` produces `M_lev` for `hlev_base` and
`hlev_extra`. -/
lemma carayolLevelCover_baseQuot_and_M_lev {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {α_lev : 𝓞 (cmCompositum F d)} (hα_ne : α_lev ≠ 0) {s : ℕ}
    (a : Fin s → carayolAdelicAlg D (cmCompositum F d))
    (ha_tor : ∀ j : Fin s,
      carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (α_lev : cmCompositum F d)) * a j ∈
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) :
    let J₀ := carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
    let M_bq := pkg.r ^ pkg.i_cut * Nat.card J₀
    0 < M_bq ∧ (∀ q ∈ Q, ¬ q ∣ M_bq) ∧
      (∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut),
        M_bq • l ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) ∧
      ∃ M_lev : ℕ, 0 < M_lev ∧
        (∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut),
          M_lev • l ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) ∧
        (∀ j : Fin s, M_lev • a j ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) := by
  let _ := pkg.hfinJ; let _ := pkg.hfinI
  let E := cmCompositum F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let N₁ := pkg.r ^ 2 * pkg.N₀
  let J₀ := carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁
  let I₀ := carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut
  let M_bq := pkg.r ^ pkg.i_cut * Nat.card J₀
  have hr_pos : 0 < pkg.r := by have := pkg.hr3; omega
  have hM_bq_pos : 0 < M_bq := Nat.mul_pos (pow_pos hr_pos _) Nat.card_pos
  have hM_bq_Q : ∀ q ∈ Q, ¬ q ∣ M_bq := fun q hq hdvd ↦ by
    rcases (hQ q hq).dvd_mul.mp hdvd with h1 | h2
    · exact pkg.hQr q hq ((hQ q hq).dvd_of_dvd_pow h1)
    · exact pkg.hQJ q hq h2
  let f₁ := carayolSignedFrameOne hindef d (Classical.choice hindef.1)
  have hform_eq (a' y' : carayolAlg D E) :
      carayolForm pkg.P_pel.α (carayolTwistSkew F D d pkg.P_pel.α) a' y' =
        carayolBetaForm pkg.P_pel.α 1 a' y' := by
    change Algebra.trace ℚ E (quatTrd (a' * (carayolSkewElem F D d * pkg.P_pel.α.val) *
      ((pkg.P_pel.α⁻¹ : _).val * carayolStar y' * pkg.P_pel.α.val))) =
      Algebra.trace ℚ E (quatTrd (a' * carayolSkewElem F D d * 1 * carayolStar y' * pkg.P_pel.α.val))
    congr 2
    have hR : pkg.P_pel.α.val * (pkg.P_pel.α⁻¹ : (carayolAlg D E)ˣ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc a' * (carayolSkewElem F D d * pkg.P_pel.α.val) * ((pkg.P_pel.α⁻¹ : _).val * carayolStar y' * pkg.P_pel.α.val)
        = a' * carayolSkewElem F D d * (pkg.P_pel.α.val * (pkg.P_pel.α⁻¹ : _).val) * carayolStar y' * pkg.P_pel.α.val := by
            simp only [mul_assoc]
      _ = a' * carayolSkewElem F D d * 1 * carayolStar y' * pkg.P_pel.α.val := by rw [hR]
  have hL_m : ∀ y, y ∈ carayolLevelLat 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut ↔
      ((pkg.r ^ pkg.i_cut : ℕ) : ℤ) • y ∈ carayolFrameDualLat 𝒪 d pkg.P_pel.α Q pkg.b N₁ f₁ := fun y ↦ by
    change ((pkg.r : ℤ) ^ pkg.i_cut • y) ∈ carayolBaseDualSet 𝒪 d pkg.P_pel.α Q pkg.b N₁ ↔
      ((pkg.r ^ pkg.i_cut : ℕ) : ℤ) • y ∈ carayolFrameDualSet 𝒪 d pkg.P_pel.α Q pkg.b N₁ f₁
    simp only [Int.natCast_pow, carayolBaseDualSet, carayolFrameDualSet, f₁, carayolSignedFrameOne,
      Set.mem_ofPred_eq, Units.val_one, hform_eq]
  obtain ⟨e_ad, -, -⟩ := carayolFrameLevel_equiv_adelic 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut)
    pkg.compat.hN₁ f₁ (carayolLevelLat 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut) hL_m
  have hI₀_kill (l : I₀) : M_bq • l = 0 := QuotientAddGroup.induction_on l fun ⟨y, hy⟩ ↦ by
    let q : J₀ := QuotientAddGroup.mk ⟨(pkg.r : ℤ) ^ pkg.i_cut • y, hy⟩
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard q
    have hq0 : Nat.card J₀ • q = 0 := by rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hq0_mem : Nat.card J₀ • ((pkg.r : ℤ) ^ pkg.i_cut • y) ∈
        carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b 1 := by
      have h0 : (QuotientAddGroup.mk (Nat.card J₀ • (⟨(pkg.r : ℤ) ^ pkg.i_cut • y, hy⟩ :
          carayolBaseDualLat 𝒪 d pkg.P_pel.α Q pkg.b N₁)) : J₀) = 0 := by
        rw [QuotientAddGroup.mk_nsmul]; exact hq0
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    change M_bq • (QuotientAddGroup.mk ⟨y, hy⟩ : I₀) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change M_bq • y ∈ carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b 1
    rw [show M_bq • y = Nat.card J₀ • ((pkg.r : ℤ) ^ pkg.i_cut • y) by
      dsimp only [M_bq]; rw [mul_comm, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℤ (pkg.r ^ pkg.i_cut),
        Int.natCast_pow, smul_comm]]
    exact hq0_mem
  have hM_bq_kill (l : carayolAdelicAlg D E)
      (hl : l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut)) : M_bq • l ∈ ℳ := by
    let q : carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut) ⧸
        ℳ.comap (carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut)).subtype :=
      QuotientAddGroup.mk ⟨l, hl⟩
    obtain ⟨y_q, hy_q⟩ := e_ad.surjective q
    have hq0 : M_bq • q = 0 := by
      have hy0 : M_bq • y_q = 0 := hI₀_kill y_q
      rw [← hy_q]; change M_bq • e_ad.toAddMonoidHom y_q = 0
      rw [← e_ad.toAddMonoidHom.map_nsmul, hy0, map_zero]
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq0
    exact hq0
  let J_α : Ideal (𝓞 E) := Ideal.span {α_lev}
  have hJ_ne : J_α ≠ ⊥ := fun hbot ↦
    hα_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton α_lev)))
  let m_α : ℕ := Ideal.absNorm J_α
  have hm_α_pos : 0 < m_α := Nat.pos_of_ne_zero fun h0 ↦ hJ_ne (Ideal.absNorm_eq_zero_iff.mp h0)
  obtain ⟨c_α, hc_α⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem J_α)
  have hm_a (j : Fin s) : m_α • a j ∈ ℳ := by
    have heq : m_α • a j =
        carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_α : E)) *
          (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a j) := by
      rw [← mul_assoc, ← map_mul, ← map_mul]
      have hmul_E : (c_α : E) * (α_lev : E) = (m_α : E) := by
        simpa [m_α] using congrArg (algebraMap (𝓞 E) E) ((mul_comm c_α α_lev).trans hc_α.symm)
      rw [hmul_E, map_natCast]
      rcases a j with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic, nsmul_eq_mul]
    rw [heq]; exact carayolSelfDualAdelicLat_cmMul 𝒪 d pkg.P_pel.α Q pkg.b c_α (ha_tor j)
  refine ⟨hM_bq_pos, hM_bq_Q, hM_bq_kill, M_bq * m_α, Nat.mul_pos hM_bq_pos hm_α_pos,
    fun l hl ↦ by rw [mul_nsmul]; exact ℳ.nsmul_mem (hM_bq_kill l hl) m_α,
    fun j ↦ by rw [mul_comm, mul_nsmul]; exact ℳ.nsmul_mem (hm_a j) M_bq⟩

private lemma selfDualLocal_mul_right {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b : ℕ → ℤ}
    (w : New.FinPlace (cmCompositum F d)) {z r : carayolLocalAlg D (cmCompositum F d) w}
    (hz : z ∈ carayolSelfDualLocal 𝒪 d α Q b w) (hr : r ∈ localCarayolOrder 𝒪 d w) :
    z * r ∈ carayolSelfDualLocal 𝒪 d α Q b w := by
  have hz_ad : carayolSingleAdd D d w z ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := fun v ↦ by
    by_cases hv : v = w
    · subst hv; rwa [carayolEvalAtE_singleAdd_same]
    · rw [carayolEvalAtE_singleAdd_ne hv]; exact zero_mem _
  have hr_ad : carayolSingleAdd D d w r ∈ adelicCarayolOrder 𝒪 d := fun v ↦ by
    by_cases hv : v = w
    · subst hv; rwa [carayolEvalAtE_singleAdd_same]
    · rw [carayolEvalAtE_singleAdd_ne hv]; exact zero_mem _
  have hm := carayolSelfDualAdelicLat_mul_right 𝒪 d α Q b hz_ad hr_ad w
  rwa [map_mul, carayolEvalAtE_singleAdd_same, carayolEvalAtE_singleAdd_same] at hm

/-- Local membership criterion for `carayolCongrLevelStab`: if `u` has scale `1`, is integral
(together with `u⁻¹`) at `w`, matches some `k₀ ∈ K₀` at every `w' ∉ {w, star w}`, and `w` avoids
`M_bq` and `W_congr ∪ star W_congr`, then `u ∈ K₀`. -/
lemma carayolCongrLevelStab_mem_of_local_match {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    {N₁ m_b M_bq : ℕ} (hM_bq_pos : 0 < M_bq)
    (hM_bq_kill : ∀ l ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m_b,
      M_bq • l ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    {W_congr : Finset (New.FinPlace (cmCompositum F d))}
    {m : New.FinPlace (cmCompositum F d) → ℕ}
    {hW_not_neg : ∀ w' ∈ W_congr, w' ∉ carayolSplitNegHalf (F := F) d Q b}
    {w : New.FinPlace (cmCompositum F d)}
    (hM_bq_w : (M_bq : 𝓞 (cmCompositum F d)) ∉ w.asIdeal)
    (hw_W : w ∉ W_congr) (hsw_W : star w ∉ W_congr)
    {u : carayolSimilAdelic D d} (hu_sc : carayolSimilScaleVal u = 1)
    (hu_w : carayolEvalAtE D (cmCompositum F d) w u.val.val ∈ localCarayolOrder 𝒪 d w)
    (hui_w : carayolEvalAtE D (cmCompositum F d) w (u⁻¹ : carayolSimilAdelic D d).val.val ∈
      localCarayolOrder 𝒪 d w)
    (h_away : ∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w → w' ≠ star w →
      ∃ k₀ ∈ carayolCongrLevelStab 𝒪 d α Q b N₁ m_b W_congr m hW_not_neg,
        carayolEvalAtE D (cmCompositum F d) w' u.val.val =
          carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) :
    u ∈ carayolCongrLevelStab 𝒪 d α Q b N₁ m_b W_congr m hW_not_neg := by
  let E := cmCompositum F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  obtain ⟨ε, hε_eq⟩ : ∃ ε : (New.Ô ℚ)ˣ,
      u.val.val * carayolStarAdelic u.val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
    obtain ⟨c, ε, hc_pos, hrel⟩ := u.property
    have hc1 : c = 1 :=
      (rat_pos_mul_unit_Ô_inj hc_pos (carayolSimilScaleVal_pos u)
        (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re
          (hrel.symm.trans u.property.choose_spec.choose_spec.2)))).trans hu_sc
    rw [hc1, map_one, one_mul] at hrel; exact ⟨ε, hrel⟩
  have hε_int (w' : New.FinPlace E) (e : (New.Ô ℚ)ˣ) :
      carayolEvalAtE D E w' (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (e.val : New.𝔸f ℚ))) ∈
        localCarayolOrder 𝒪 d w' := by
    have hv : New.evalAt w' (New.finAdeleIncl ℚ E (e.val : New.𝔸f ℚ)) ∈ New.LocInt w' := by
      rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl, New.mem_LocInt]
      obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) (rfl : w'.below ℚ = w'.below ℚ)
      rw [hr]; exact pow_le_one₀ zero_le (New.mem_Ô.mp e.val.2 _)
    exact Subring.subset_closure (Or.inl ⟨⟨_, hv⟩, rfl⟩)
  have hst_eval (z : carayolAdelicAlg D E) :
      carayolEvalAtE D E (star w) (carayolStarAdelic z) = localConjStar w (carayolEvalAtE D E w z) := by
    have hst_at (a : New.𝔸f E) : (star a) (star w) = New.conjLoc (rfl : star w = star w) (a w) :=
      (New.star_eq_adeleMap a).symm ▸ New.adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp rfl) a
    exact QuaternionAlgebra.ext (hst_at z.re) (congrArg Neg.neg (hst_at z.imI))
      (congrArg Neg.neg (hst_at z.imJ)) (congrArg Neg.neg (hst_at z.imK))
  have hu_sw_both : carayolEvalAtE D E (star w) u.val.val ∈ localCarayolOrder 𝒪 d (star w) ∧
      carayolEvalAtE D E (star w) (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d (star w) := by
    have hmul_sw : carayolEvalAtE D E (star w) u.val.val *
        localConjStar w (carayolEvalAtE D E w u.val.val) =
        carayolEvalAtE D E (star w) (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))) := by
      rw [← hst_eval, ← map_mul, hε_eq]
    have h_inv_st : localConjStar w (carayolEvalAtE D E w u.val.val) *
        localConjStar w (carayolEvalAtE D E w (u⁻¹ : carayolSimilAdelic D d).val.val) = 1 := by
      have h3 : carayolStarAdelic u.val.val * carayolStarAdelic (u⁻¹ : carayolSimilAdelic D d).val.val = 1 := by
        rw [← carayolStarAdelic_mul (cmCompositum_star_algebraMap F d),
          show (u⁻¹ : carayolSimilAdelic D d).val.val * u.val.val = 1 from
            congrArg (fun x : carayolSimilAdelic D d ↦ x.val.val) (inv_mul_cancel u)]
        ext <;> simp [carayolStarAdelic]
      have h4 := congrArg (carayolEvalAtE D E (star w)) h3
      rwa [map_mul, map_one, hst_eval, hst_eval] at h4
    have hu_sw_eq : carayolEvalAtE D E (star w) u.val.val =
        carayolEvalAtE D E (star w) (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))) *
          localConjStar w (carayolEvalAtE D E w (u⁻¹ : carayolSimilAdelic D d).val.val) := by
      rw [← hmul_sw, mul_assoc, h_inv_st, mul_one]
    have hui_sw_eq : carayolEvalAtE D E (star w) (u⁻¹ : carayolSimilAdelic D d).val.val =
        localConjStar w (carayolEvalAtE D E w u.val.val) *
          carayolEvalAtE D E (star w) (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
      have hε_mul : carayolEvalAtE D E (star w) (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))) *
          carayolEvalAtE D E (star w) (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul]
        have h1 : (ε.val : New.𝔸f ℚ) * ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1 := by
          exact_mod_cast (show (ε * ε⁻¹ : (New.Ô ℚ)ˣ).val.val = 1 by simp)
        rw [h1, map_one, map_one, map_one]
      have h2 := congrArg (carayolEvalAtE D E (star w) (u⁻¹ : carayolSimilAdelic D d).val.val * ·) hmul_sw
      rw [← mul_assoc, ← map_mul,
        show (u⁻¹ : carayolSimilAdelic D d).val.val * u.val.val = 1 from
          congrArg (fun x : carayolSimilAdelic D d ↦ x.val.val) (inv_mul_cancel u),
        map_one, one_mul] at h2
      have h3 := congrArg (· * carayolEvalAtE D E (star w) (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)))) h2
      rw [mul_assoc, hε_mul, mul_one] at h3
      exact h3.symm
    exact ⟨hu_sw_eq ▸ (localCarayolOrder 𝒪 d (star w)).mul_mem (hε_int (star w) ε)
        (localConjStar_mem_localCarayolOrder 𝒪 d w hui_w),
      hui_sw_eq ▸ (localCarayolOrder 𝒪 d (star w)).mul_mem
        (localConjStar_mem_localCarayolOrder 𝒪 d w hu_w) (hε_int (star w) ε⁻¹)⟩
  have hu_ord : u.val.val ∈ adelicCarayolOrder 𝒪 d ∧
      (u⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
    refine ⟨fun w' ↦ ?_, fun w' ↦ ?_⟩
    · by_cases h1 : w' = w
      · exact h1 ▸ hu_w
      · by_cases h2 : w' = star w
        · exact h2 ▸ hu_sw_both.1
        · obtain ⟨k₀, hk₀, heq⟩ := h_away w' h1 h2
          rw [heq]; exact (carayolLevelStab_mem_adelicCarayolOrder hQ hb hk₀.1).1 w'
    · by_cases h1 : w' = w
      · exact h1 ▸ hui_w
      · by_cases h2 : w' = star w
        · exact h2 ▸ hu_sw_both.2
        · obtain ⟨k₀, hk₀, heq⟩ := h_away w' h1 h2
          have hinv_eq : carayolEvalAtE D E w' (u⁻¹ : carayolSimilAdelic D d).val.val =
              carayolEvalAtE D E w' (k₀⁻¹ : carayolSimilAdelic D d).val.val := by
            have h1' : carayolEvalAtE D E w' (u⁻¹ : _).val.val * carayolEvalAtE D E w' k₀.val.val = 1 := by
              rw [← heq, ← map_mul]; change carayolEvalAtE D E w' ((u⁻¹ * u : carayolSimilAdelic D d).val.val) = 1
              rw [inv_mul_cancel]; exact map_one _
            have h2' := congrArg (· * carayolEvalAtE D E w' (k₀⁻¹ : _).val.val) h1'
            rw [mul_assoc, ← map_mul,
              show k₀.val.val * (k₀⁻¹ : carayolSimilAdelic D d).val.val = 1 from
                congrArg (fun x : carayolSimilAdelic D d ↦ x.val.val) (mul_inv_cancel k₀),
              map_one, mul_one, one_mul] at h2'
            exact h2'
          rw [hinv_eq]; exact (carayolLevelStab_mem_adelicCarayolOrder hQ hb hk₀.1).2 w'
  refine ⟨⟨hu_sc, fun z hz ↦ ⟨carayolSelfDualAdelicLat_mul_right 𝒪 d α Q b hz hu_ord.1,
      carayolSelfDualAdelicLat_mul_right 𝒪 d α Q b hz hu_ord.2⟩, fun l hl w' ↦ ?_⟩, fun w' hw' ↦ ?_⟩
  · by_cases h1 : w' = w ∨ w' = star w
    · have hnot_w' : (M_bq : 𝓞 E) ∉ w'.asIdeal := by
        rcases h1 with rfl | rfl
        · exact hM_bq_w
        · intro hm; exact hM_bq_w (by simpa [New.mem_star_place] using hm)
      have hv1 : Valued.v (M_bq : New.LocField w') = 1 := by simpa using New.v_algebraMap_eq_one hnot_w'
      have hinv_int : (M_bq : New.LocField w')⁻¹ ∈ New.LocInt w' :=
        New.mem_LocInt.mpr (by rw [map_inv₀, hv1, inv_one])
      have hinv_ord : algebraMap (New.LocField w') (carayolLocalAlg D E w') (M_bq : New.LocField w')⁻¹ ∈
          localCarayolOrder 𝒪 d w' := Subring.subset_closure (Or.inl ⟨⟨_, hinv_int⟩, rfl⟩)
      have hMl : carayolEvalAtE D E w' (M_bq • l) ∈ carayolSelfDualLocal 𝒪 d α Q b w' := hM_bq_kill l hl w'
      have hl_mem : carayolEvalAtE D E w' l ∈ carayolSelfDualLocal 𝒪 d α Q b w' := by
        have hmul_eq : carayolEvalAtE D E w' l =
            carayolEvalAtE D E w' (M_bq • l) *
              algebraMap (New.LocField w') (carayolLocalAlg D E w') (M_bq : New.LocField w')⁻¹ := by
          rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (New.LocField w'), Algebra.algebraMap_eq_smul_one,
            mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM_bq_pos.ne'), one_smul]
        rw [hmul_eq]
        exact selfDualLocal_mul_right w' hMl hinv_ord
      rw [map_sub, map_mul]
      exact (carayolSelfDualLocal 𝒪 d α Q b w').sub_mem
        (selfDualLocal_mul_right w' hl_mem (hu_ord.1 w')) hl_mem
    · push Not at h1
      obtain ⟨k₀, hk₀, heq⟩ := h_away w' h1.1 h1.2
      rw [map_sub, map_mul, heq, ← map_mul, ← map_sub]
      exact hk₀.1.2.2 l hl w'
  · have h1 : w' ≠ w := fun h ↦ hw_W (h ▸ hw')
    have h2 : w' ≠ star w := fun h ↦ hsw_W (h ▸ hw')
    obtain ⟨k₀, hk₀, heq⟩ := h_away w' h1 h2
    rw [heq]; exact hk₀.2 w' hw'

end LevelMatchHelpers

end Lib.HilbertGalois.Carayol
