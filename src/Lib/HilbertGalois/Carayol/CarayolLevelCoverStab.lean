module

public import Lib.HilbertGalois.Carayol.CarayolSimilLevelStab
import Mathlib.Tactic.Lemma

/-!
# Blocker B (Part 3a): Extra-Level Stabilizer `K_Y ≤ K_base`

Defines `carayolExtraLevelStab` (`K_Y := K_base ∩ {k | ∀ j : Fin s, a j * k - a j ∈ ℳ}`),
proves `carayolSelfDualAdelicLat_cmMul`, and proves `K_Y` contains an open congruence subgroup
`carayolCongruenceSimil 𝒪 d M_Y`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Right-action stabilizer `K_Y ≤ carayolLevelStab` fixing additional torsion vectors
`a : Fin s → B_𝔸f` modulo `carayolSelfDualAdelicLat`. -/
def carayolExtraLevelStab {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m s : ℕ)
    (a : Fin s → carayolAdelicAlg D (cmCompositum F d)) :
    Subgroup (carayolSimilAdelic D d) where
  carrier := {k | k ∈ carayolLevelStab 𝒪 d α Q b N₁ m ∧
    ∀ j : Fin s, a j * k.val.val - a j ∈ carayolSelfDualAdelicLat 𝒪 d α Q b}
  one_mem' := ⟨(carayolLevelStab 𝒪 d α Q b N₁ m).one_mem, fun j ↦ by
    change a j * 1 - a j ∈ _; rw [mul_one, sub_self]; exact (carayolSelfDualAdelicLat 𝒪 d α Q b).zero_mem⟩
  mul_mem' {k₁ k₂} h₁ h₂ := ⟨(carayolLevelStab 𝒪 d α Q b N₁ m).mul_mem h₁.1 h₂.1, fun j ↦ by
    let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
    have hEq : a j * (k₁ * k₂).val.val - a j =
        (a j * k₁.val.val - a j) * k₂.val.val + (a j * k₂.val.val - a j) := by
      change a j * (k₁.val.val * k₂.val.val) - a j = _
      rw [sub_mul, ← mul_assoc]; abel
    rw [hEq]
    exact ℳ.add_mem (h₂.1.2.1 _ (h₁.2 j)).1 (h₂.2 j)⟩
  inv_mem' {k} hk := ⟨(carayolLevelStab 𝒪 d α Q b N₁ m).inv_mem hk.1, fun j ↦ by
    let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
    have hEq : a j * (k⁻¹ : carayolSimilAdelic D d).val.val - a j =
        -((a j * k.val.val - a j) * (k.val⁻¹ : carayolAdelicUnits D (cmCompositum F d)).val) := by
      change a j * (k.val⁻¹ : _).val - a j = _
      rw [sub_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, neg_sub]
    rw [hEq]
    exact ℳ.neg_mem (hk.1.2.1 _ (hk.2 j)).2⟩

lemma carayolExtraLevelStab_le_base {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m s : ℕ)
    (a : Fin s → carayolAdelicAlg D (cmCompositum F d)) :
    carayolExtraLevelStab 𝒪 d α Q b N₁ m s a ≤ carayolLevelStab 𝒪 d α Q b N₁ m :=
  fun _ hk ↦ hk.1

lemma carayolSelfDualAdelicLat_cmMul {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (c : 𝓞 (cmCompositum F d))
    {u : carayolAdelicAlg D (cmCompositum F d)} (hu : u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let E := cmCompositum F d
  let r₀ : carayolAdelicAlg D E :=
    carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c : E))
  have hr₀ : r₀ ∈ adelicCarayolOrder 𝒪 d := fun w ↦ by
    change algebraMap (New.LocField w) (carayolLocalAlg D E w) (algebraMap E (New.LocField w) (c : E)) ∈
      localCarayolOrder 𝒪 d w
    have hc_int : algebraMap E (New.LocField w) (c : E) =
        algebraMap (New.LocInt w) (New.LocField w) (algebraMap (𝓞 E) (New.LocInt w) c) := rfl
    rw [hc_int]
    exact Subring.subset_closure (Or.inl ⟨algebraMap (𝓞 E) (New.LocInt w) c, rfl⟩)
  have hcomm : r₀ * u = u * r₀ := by
    rcases u with ⟨_, _, _, _⟩; ext <;> simp [r₀, carayolCMInclAdelic] <;> ring
  rw [hcomm]
  exact (carayolCongruenceSimil_open_and_stab 𝒪 d α Q b Nat.one_pos).2.1 u hu r₀ hr₀

/-- If `α_lev • a j ∈ ℳ` for all `j` (`α_lev ≠ 0`), then `carayolExtraLevelStab` contains an open
congruence subgroup `carayolCongruenceSimil 𝒪 d M_Y`. -/
theorem exists_carayolCongruenceSimil_le_extraLevelStab {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ r i_cut s : ℕ)
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, carayolAdelicPairing α u (N₁ • v) = 1)
    [Finite (carayolLevelQuot 𝒪 d α Q b N₁ r i_cut)]
    {α_lev : 𝓞 (cmCompositum F d)} (hα_ne : α_lev ≠ 0)
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    (ha_tor : ∀ j : Fin s,
      carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (α_lev : cmCompositum F d)) * a j ∈
        carayolSelfDualAdelicLat 𝒪 d α Q b) :
    ∃ M_Y : ℕ, 0 < M_Y ∧
      carayolCongruenceSimil 𝒪 d M_Y ≤ carayolExtraLevelStab 𝒪 d α Q b N₁ (r ^ i_cut) s a := by
  let E := cmCompositum F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  let I := carayolLevelQuot 𝒪 d α Q b N₁ r i_cut
  let M_base : ℕ := Nat.card I
  have hM_base_pos : 0 < M_base := Nat.card_pos
  let f₁ := carayolSignedFrameOne hindef d (Classical.choice hindef.1)
  have hform_eq (a' y' : carayolAlg D E) :
      carayolForm α (carayolTwistSkew F D d α) a' y' = carayolBetaForm α 1 a' y' := by
    change Algebra.trace ℚ E (quatTrd (a' * (carayolSkewElem F D d * α.val) *
      ((α⁻¹ : _).val * carayolStar y' * α.val))) =
      Algebra.trace ℚ E (quatTrd (a' * carayolSkewElem F D d * 1 * carayolStar y' * α.val))
    congr 2
    have hR : α.val * (α⁻¹ : (carayolAlg D E)ˣ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc a' * (carayolSkewElem F D d * α.val) * ((α⁻¹ : _).val * carayolStar y' * α.val)
        = a' * carayolSkewElem F D d * (α.val * (α⁻¹ : _).val) * carayolStar y' * α.val := by
            simp only [mul_assoc]
      _ = a' * carayolSkewElem F D d * 1 * carayolStar y' * α.val := by rw [hR]
  have hL_m : ∀ y, y ∈ carayolLevelLat 𝒪 d α Q b N₁ r i_cut ↔
      ((r ^ i_cut : ℕ) : ℤ) • y ∈ carayolFrameDualLat 𝒪 d α Q b N₁ f₁ := fun y ↦ by
    change ((r : ℤ) ^ i_cut • y) ∈ carayolBaseDualSet 𝒪 d α Q b N₁ ↔
      ((r ^ i_cut : ℕ) : ℤ) • y ∈ carayolFrameDualSet 𝒪 d α Q b N₁ f₁
    simp only [Int.natCast_pow, carayolBaseDualSet, carayolFrameDualSet, f₁, carayolSignedFrameOne,
      Set.mem_ofPred_eq, Units.val_one, hform_eq]
  obtain ⟨e_ad, -, -⟩ := carayolFrameLevel_equiv_adelic 𝒪 d α Q b N₁ (r ^ i_cut) hN₁ f₁
    (carayolLevelLat 𝒪 d α Q b N₁ r i_cut) hL_m
  have hM_kill_ad : ∀ w ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ (r ^ i_cut),
      (M_base : ℤ) • w ∈ ℳ := fun w hw ↦ by
    let q : carayolAdelicDualLat' 𝒪 d α Q b N₁ (r ^ i_cut) ⧸
        (carayolSelfDualAdelicLat 𝒪 d α Q b).comap
          (carayolAdelicDualLat' 𝒪 d α Q b N₁ (r ^ i_cut)).subtype :=
      QuotientAddGroup.mk ⟨w, hw⟩
    obtain ⟨y_q, hy_q⟩ := e_ad.surjective q
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard y_q
    have hcard_eq : M_base = Nat.card (carayolLevelLat 𝒪 d α Q b N₁ r i_cut ⧸
        (carayolSelfDualFrameLat 𝒪 d α Q b f₁.x).comap
          (carayolLevelLat 𝒪 d α Q b N₁ r i_cut).subtype) := rfl
    have hy0 : M_base • y_q = 0 := by
      rw [hcard_eq, hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hq0 : M_base • q = 0 := by
      rw [← hy_q]
      change M_base • e_ad.toAddMonoidHom y_q = 0
      rw [← e_ad.toAddMonoidHom.map_nsmul, hy0, map_zero]
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq0
    rw [Nat.cast_smul_eq_nsmul ℤ]; exact hq0
  let J_α : Ideal (𝓞 E) := Ideal.span {α_lev}
  have hJ_ne : J_α ≠ ⊥ := by
    intro hbot
    have hmem : α_lev ∈ (⊥ : Ideal (𝓞 E)) := hbot ▸ Ideal.subset_span (Set.mem_singleton α_lev)
    exact hα_ne (Ideal.mem_bot.mp hmem)
  let m_α : ℕ := Ideal.absNorm J_α
  have hm_α_pos : 0 < m_α := Nat.pos_of_ne_zero (fun h0 ↦ hJ_ne (Ideal.absNorm_eq_zero_iff.mp h0))
  have hm_α_dvd : α_lev ∣ (m_α : 𝓞 E) := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem J_α)
  obtain ⟨c_α, hc_α⟩ := hm_α_dvd
  let M_Y : ℕ := M_base * m_α
  have hMY_pos : 0 < M_Y := Nat.mul_pos hM_base_pos hm_α_pos
  have hMY_kill : ∀ w ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ (r ^ i_cut),
      (M_Y : ℤ) • w ∈ ℳ := fun w hw ↦ by
    rw [show (M_Y : ℤ) • w = (m_α : ℤ) • ((M_base : ℤ) • w) by
      dsimp [M_Y]; rw [mul_comm, mul_smul]]
    exact ℳ.zsmul_mem (hM_kill_ad w hw) (m_α : ℤ)
  refine ⟨M_Y, hMY_pos, fun k hk ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · exact carayolCongruenceSimil_le_carayolLevelStab 𝒪 d α Q b N₁ (r ^ i_cut) M_Y hMY_pos hMY_kill hk
  · obtain ⟨r_ord, hr_ord, hk_eq⟩ := hk.2.1
    have hm_a : (m_α : ℤ) • a j ∈ ℳ := by
      have heq : (m_α : ℤ) • a j =
          carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_α : E)) *
            (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a j) := by
        rw [← mul_assoc, ← map_mul, ← map_mul]
        have hmul_E : (c_α : E) * (α_lev : E) = (m_α : E) := by
          exact_mod_cast (mul_comm c_α α_lev).trans hc_α.symm
        rw [hmul_E, map_natCast]
        rcases a j with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic, zsmul_eq_mul]
      rw [heq]
      exact carayolSelfDualAdelicLat_cmMul 𝒪 d α Q b c_α (ha_tor j)
    have hsub : a j * k.val.val - a j = ((m_α : ℤ) • a j) * ((M_base : ℤ) • r_ord) := by
      rw [hk_eq, mul_add, mul_one, add_sub_cancel_left, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      congr 1; simp [M_Y, mul_comm]
    rw [hsub]
    have hMr : (M_base : ℤ) • r_ord ∈ adelicCarayolOrder 𝒪 d :=
      (adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hr_ord (M_base : ℤ)
    exact (carayolCongruenceSimil_open_and_stab 𝒪 d α Q b Nat.one_pos).2.1 _ hm_a _ hMr

end Lib.HilbertGalois.Carayol
