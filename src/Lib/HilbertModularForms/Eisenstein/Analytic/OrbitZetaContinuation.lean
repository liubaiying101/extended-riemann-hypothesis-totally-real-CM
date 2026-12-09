module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaRayClass
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Lib.Speed
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Meromorphic continuation and uniform residue of `orbitZetaSum`

Proves `exists_orbitZetaSum_continuation_uniform` from `OrbitZetaEulerHelper`, `OrbitZetaRayClass`,
and `orbitZetaSum_subgroup_index`, and deduces `exists_orbitZetaSum_continuation`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma finite_narrowRayClassGroup_char (𝔪 : (Ideal (𝓞 F))⁰) :
    Finite (NarrowRayClassGroup 𝔪 →* ℂˣ) := by
  let _ : Fintype (NarrowRayClassGroup 𝔪) := Fintype.ofFinite _
  let n : ℕ := Fintype.card (NarrowRayClassGroup 𝔪)
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let f : (NarrowRayClassGroup 𝔪 →* ℂˣ) → (NarrowRayClassGroup 𝔪 → rootsOfUnity n ℂ) :=
    fun χ x ↦ ⟨χ x, (_root_.mem_rootsOfUnity n (χ x)).mpr (by rw [← map_pow, pow_card_eq_one, map_one])⟩
  exact Finite.of_injective f fun χ₁ χ₂ h ↦
    DFunLike.ext χ₁ χ₂ fun x ↦ Subtype.ext_iff.mp (congrFun h x)

private lemma norm_eq_one_of_mem_unitsCongruenceSubgroup (𝔪 : (Ideal (𝓞 F))⁰)
    {ε : (𝓞 F)ˣ} (hε : ε ∈ unitsCongruenceSubgroup (narrowRayModulus 𝔪)) :
    Algebra.norm ℚ ((ε : 𝓞 F) : F) = 1 := by
  have hcongr := (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp
    (mem_unitsCongruenceSubgroup.mp hε)).2
  have hpos : ∀ w : InfinitePlace F, 0 < realEmb w ((ε : 𝓞 F) : F) := fun w ↦ by
    simpa [realEmb] using hcongr ⟨w, NumberField.IsTotallyReal.isReal w⟩
      (mem_narrowModulus_infinitePart ⟨w, NumberField.IsTotallyReal.isReal w⟩)
  have hnorm_pos : (0 : ℝ) < (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]
    exact Finset.prod_pos fun w _ ↦ hpos w
  have hnorm_abs : |(Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ)| = 1 := by
    rw [← prod_abs_realEmb]; exact prod_abs_unit ε
  rw [abs_of_pos hnorm_pos] at hnorm_abs
  exact_mod_cast hnorm_abs

omit [NumberField.IsTotallyReal F] in
private lemma sub_one_mem_of_mem_unitsCongruenceSubgroup (𝔪 : (Ideal (𝓞 F))⁰)
    {ε : (𝓞 F)ˣ} (hε : ε ∈ unitsCongruenceSubgroup (narrowRayModulus 𝔪)) :
    (ε : 𝓞 F) - 1 ∈ 𝔪.1 := by
  have hcongr := (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp
    (mem_unitsCongruenceSubgroup.mp hε)).1
  exact (Ideal.mem_congruenceSubgroup_iff_sub_one_mem (a := (ε : 𝓞 F)) rfl).mp hcongr

omit [NumberField.IsTotallyReal F] in
private lemma exists_coprime_decomp (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (v₀ : F) :
    ∃ (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔪 : (Ideal (𝓞 F))⁰),
      I * FractionalIdeal.mk0 F 𝔪 = L ∧
      v₀ ∈ (I : FractionalIdeal (𝓞 F)⁰ F) ∧
      ∀ v ∈ (narrowRayModulus 𝔪).support,
        v₀ ∉ (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) := by
  let J : FractionalIdeal (𝓞 F)⁰ F :=
    (L : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ v₀
  have hJ0 : J ≠ 0 := fun hb ↦ (Units.ne_zero L) (le_bot_iff.mp (le_sup_left.trans hb.le))
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 J hJ0
  have hLI : (L : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) := le_sup_left
  have hle1 : ((L * I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    exact (mul_le_mul_of_nonneg_right hLI (FractionalIdeal.zero_le _)).trans_eq
      (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  obtain ⟨M, hM⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hM0 : M ≠ ⊥ := fun h ↦ Units.ne_zero (L * I⁻¹) (by
    rw [← hM, h, FractionalIdeal.coeIdeal_bot])
  let 𝔪 : (Ideal (𝓞 F))⁰ := ⟨M, mem_nonZeroDivisors_of_ne_zero hM0⟩
  have hIm : I * FractionalIdeal.mk0 F 𝔪 = L := Units.ext <| by
    rw [Units.val_mul, FractionalIdeal.coe_mk0, hM, Units.val_mul,
      mul_comm (L : FractionalIdeal (𝓞 F)⁰ F), ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul]
  refine ⟨I, 𝔪, hIm, (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ v₀ ≤ J)
      (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ v₀),
    fun v hv hmem ↦ ?_⟩
  have hvd : v.asIdeal ∣ 𝔪.1 := (Modulus.mem_support_iff (narrowRayModulus 𝔪) v).mp hv
  have hm_le_v : (FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) := by
    intro x hx
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hx ⊢
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨r, Ideal.le_of_dvd hvd hr, rfl⟩
  have hL_le : (L : FractionalIdeal (𝓞 F)⁰ F) ≤
      (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← hIm, Units.val_mul]
    exact mul_le_mul_of_nonneg_left hm_le_v (FractionalIdeal.zero_le _)
  have hI_le : (I : FractionalIdeal (𝓞 F)⁰ F) ≤
      (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) :=
    sup_le hL_le (FractionalIdeal.spanSingleton_le_iff_mem.mpr hmem)
  have h1_le : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmul := mul_le_mul_of_nonneg_left hI_le
      (FractionalIdeal.zero_le ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    rwa [← Units.val_mul, inv_mul_cancel, Units.val_one,
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hmul
  have h1_mem : (1 : 𝓞 F) ∈ v.asIdeal := by
    have h1' : (algebraMap (𝓞 F) F 1 : F) ∈
        ((v.asIdeal : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [map_one]
      exact h1_le (FractionalIdeal.one_mem_one _)
    obtain ⟨r, hr, hr'⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp h1'
    exact IsFractionRing.injective (𝓞 F) F hr' ▸ hr
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)

private lemma orbitZetaSum_eq_zero_shift (k : ℤ) (U : Subgroup (𝓞 F)ˣ)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {v₀ : F} (hv₀ : v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F))
    (s : ℂ) : orbitZetaSum k U L v₀ s = orbitZetaSum k U L 0 s := by
  classical
  refine tsum_congr fun q ↦ ?_
  have hiff : Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) ↔
      Quotient.out q - 0 ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [sub_zero]
    exact ⟨fun h ↦ by simpa using Submodule.add_mem _ h hv₀,
      fun h ↦ Submodule.sub_mem _ h hv₀⟩
  simp only [hiff]

/-- Meromorphic continuation of `orbitZetaSum k U L v₀ s` to `ℂ \ {(1 - k) / 2}` with at most a
simple pole at `p = (1 - k) / 2` whose residue `c_res` is independent of `v₀` (and `0` when
`Odd k`), via narrow ray class character orthogonality and `eulerDepletedL`. -/
theorem exists_orbitZetaSum_continuation_uniform {k : ℤ} (hk : 1 ≤ k) {U : Subgroup (𝓞 F)ˣ}
    (hU : U.FiniteIndex) (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    let p : ℂ := (1 - (k : ℂ)) / 2
    ∃ c_res : ℂ, (Odd k → c_res = 0) ∧
      ∀ v₀ : F,
        (∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) →
        ∃ Z W : ℂ → ℂ,
          DifferentiableOn ℂ Z ({p}ᶜ) ∧
          DifferentiableAt ℂ W p ∧
          (∀ s : ℂ, s ≠ p → W s = (s - p) * Z s) ∧
          W p = c_res ∧
          ∀ s : ℂ, 1 < 2 * s.re + (k : ℝ) → Z s = orbitZetaSum k U L v₀ s := by
  intro p
  obtain ⟨r₀, hr₀⟩ := exists_eulerDepletedL_continuation (F := F)
  let N_L : ℝ := (FractionalIdeal.absNorm (L : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hNL_pos : 0 < N_L := Rat.cast_pos.mpr
    (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero L))))
  let c_res : ℂ :=
    open Classical in
    if Even k then
      (1 / 2 : ℂ) * (U.index : ℂ) * (N_L : ℂ)⁻¹ *
        ((Nat.card (ClassGroup (𝓞 F)) : ℂ)⁻¹) * r₀
    else 0
  refine ⟨c_res, fun hk_odd ↦ ite_eq_right (Int.not_even_iff_odd.mpr hk_odd), fun v₀ hUL ↦ ?_⟩
  have hdecomp : ∃ (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔪 : (Ideal (𝓞 F))⁰) (v₀' : F),
      I * FractionalIdeal.mk0 F 𝔪 = L ∧
      v₀' ∈ (I : FractionalIdeal (𝓞 F)⁰ F) ∧
      ((𝔪 = 1 ∧ v₀' = 0) ∨ ∀ v ∈ (narrowRayModulus 𝔪).support,
        v₀' ∉ (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀' ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ s : ℂ, orbitZetaSum k U L v₀ s = orbitZetaSum k U L v₀' s) := by
    by_cases hv₀ : v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)
    · refine ⟨L, 1, 0, by simp, FractionalIdeal.zero_mem _, Or.inl ⟨rfl, rfl⟩,
        fun ε _ ↦ by simp [FractionalIdeal.zero_mem], fun s ↦ orbitZetaSum_eq_zero_shift k U L hv₀ s⟩
    · obtain ⟨I, 𝔪, hIm, hv₀I, hcop⟩ := exists_coprime_decomp L v₀
      exact ⟨I, 𝔪, v₀, hIm, hv₀I, Or.inr hcop, hUL, fun _ ↦ rfl⟩
  obtain ⟨I, 𝔪, v₀', hIL, hv₀'I, hcop, hU'L, hOZ_eq⟩ := hdecomp
  classical
  have : Finite (NarrowRayClassGroup 𝔪 →* ℂˣ) := finite_narrowRayClassGroup_char 𝔪
  let : Fintype (NarrowRayClassGroup 𝔪 →* ℂˣ) := Fintype.ofFinite _
  obtain ⟨coeff, hcoeff1, hcharSum⟩ := orbitZetaSum_coprime_eq_charSum hk I 𝔪 hv₀'I hcop
  let Uₘ : Subgroup (𝓞 F)ˣ := unitsCongruenceSubgroup (narrowRayModulus 𝔪)
  let U' : Subgroup (𝓞 F)ˣ := U ⊓ Uₘ
  have hUₘ_fin : Uₘ.FiniteIndex := inferInstance
  have hU'_fin : U'.FiniteIndex := inferInstance
  have hUₘk : ∀ ε ∈ Uₘ, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1 := fun ε hε ↦ by
    rw [norm_eq_one_of_mem_unitsCongruenceSubgroup 𝔪 hε, one_zpow]
  have hUₘL : ∀ ε ∈ Uₘ, (((ε : 𝓞 F) : F) - 1) * v₀' ∈ (L : FractionalIdeal (𝓞 F)⁰ F) :=
    fun ε hε ↦ by
      have hsub : ((ε : 𝓞 F) : F) - 1 ∈
          (FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
        exact ⟨(ε : 𝓞 F) - 1, sub_one_mem_of_mem_unitsCongruenceSubgroup 𝔪 hε, by simp⟩
      rw [← hIL, Units.val_mul, mul_comm]
      exact FractionalIdeal.mul_mem_mul hsub hv₀'I
  have hidx_rel : ((U'.subgroupOf U).index : ℂ) * (U.index : ℂ) =
      ((U'.subgroupOf Uₘ).index : ℂ) * (Uₘ.index : ℂ) := by
    have hnat : (U'.subgroupOf U).index * U.index = (U'.subgroupOf Uₘ).index * Uₘ.index :=
      (U'.relIndex_mul_index (inf_le_left : U' ≤ U)).trans
        (U'.relIndex_mul_index (inf_le_right : U' ≤ Uₘ)).symm
    exact_mod_cast hnat
  have hU_idx_ne : (U.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hUₘ_idx_ne : (Uₘ.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hU'_idx_ne : (U'.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hsubU_ne : ((U'.subgroupOf U).index : ℂ) ≠ 0 := by
    intro h0
    have hmul : ((U'.subgroupOf U).index : ℂ) * (U.index : ℂ) = 0 := by rw [h0, zero_mul]
    have : (U'.index : ℂ) = 0 := by
      rw [← U'.relIndex_mul_index (inf_le_left : U' ≤ U)]; push_cast; exact hmul
    exact hU'_idx_ne this
  let W_χ : (NarrowRayClassGroup 𝔪 →* ℂˣ) → (ℂ → ℂ) := fun χ ↦ (hr₀ 𝔪 χ).2.choose
  have hW_diff : ∀ χ, DifferentiableAt ℂ (W_χ χ) 1 := fun χ ↦ (hr₀ 𝔪 χ).2.choose_spec.1
  have hW_rel : ∀ χ w, w ≠ 1 → W_χ χ w = (w - 1) * eulerDepletedL χ w :=
    fun χ ↦ (hr₀ 𝔪 χ).2.choose_spec.2.1
  have hW_val : ∀ χ, W_χ χ 1 = if χ = 1 then
      r₀ * ∏ v ∈ (narrowRayModulus 𝔪).support, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)
    else 0 := fun χ ↦ (hr₀ 𝔪 χ).2.choose_spec.2.2
  let N_I : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hNI_pos : 0 < N_I := Rat.cast_pos.mpr
    (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))))
  let wfn : ℂ → ℂ := fun s ↦ (k : ℂ) + 2 * s
  have hwfn_diff : Differentiable ℂ wfn :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hwfn_p : wfn p = 1 := by dsimp [wfn, p]; ring
  have hwfn_sub : ∀ s : ℂ, wfn s - 1 = 2 * (s - p) := fun s ↦ by dsimp [wfn, p]; ring
  have hwfn_ne : ∀ s : ℂ, s ≠ p → wfn s ≠ 1 := fun s hs h1 ↦ hs <| by
    have h0 : 2 * (s - p) = 0 := by rw [← hwfn_sub, h1, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)
  have hpow_diff : Differentiable ℂ (fun s : ℂ ↦ (N_I : ℂ) ^ (-wfn s)) :=
    (differentiable_const (N_I : ℂ)).cpow hwfn_diff.neg
      (fun _ ↦ Complex.ofReal_mem_slitPlane.mpr hNI_pos)
  let Z : ℂ → ℂ := fun s ↦
    ((U.index : ℂ) / (Uₘ.index : ℂ)) * ((N_I : ℂ) ^ (-wfn s)) *
      ∑ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, coeff χ * eulerDepletedL χ (wfn s)
  let W : ℂ → ℂ := fun s ↦
    (1 / 2 : ℂ) * ((U.index : ℂ) / (Uₘ.index : ℂ)) * ((N_I : ℂ) ^ (-wfn s)) *
      ∑ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, coeff χ * W_χ χ (wfn s)
  refine ⟨Z, W, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((differentiableOn_const _).mul hpow_diff.differentiableOn).mul ?_
    refine DifferentiableOn.fun_sum fun χ _ ↦ (differentiableOn_const _).mul ?_
    exact (hr₀ 𝔪 χ).1.comp hwfn_diff.differentiableOn fun s hs ↦ hwfn_ne s hs
  · refine ((differentiableAt_const _).mul (hpow_diff p)).mul ?_
    refine DifferentiableAt.fun_sum fun χ _ ↦ (differentiableAt_const _).mul ?_
    exact (hW_diff χ |> fun h ↦ by rw [← hwfn_p] at h; exact h.comp p (hwfn_diff p))
  · intro s hs
    have hsum : ∑ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, coeff χ * W_χ χ (wfn s) =
        2 * (s - p) * ∑ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, coeff χ * eulerDepletedL χ (wfn s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [hW_rel χ (wfn s) (hwfn_ne s hs), hwfn_sub s]
      ring
    dsimp only [W, Z]
    rw [hsum]
    ring
  · have hsum_p : ∑ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, coeff χ * W_χ χ (wfn p) =
        coeff 1 * (r₀ * ∏ v ∈ (narrowRayModulus 𝔪).support,
          ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) := by
      rw [hwfn_p, Finset.sum_eq_single 1
        (fun χ _ hχ ↦ by rw [hW_val χ, ite_eq_right hχ, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ 1) h), hW_val 1, ite_eq_left rfl]
    have hpow_p : (N_I : ℂ) ^ (-wfn p) = (N_I : ℂ)⁻¹ := by rw [hwfn_p, cpow_neg_one]
    dsimp only [W, c_res]
    rw [hsum_p, hpow_p, hcoeff1]
    by_cases hk_even : Even k
    · rw [ite_eq_left hk_even, ite_eq_left hk_even]
      have hcard_ray : (Nat.card (NarrowRayClassGroup 𝔪) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hcard_cl : (Nat.card (ClassGroup (𝓞 F)) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hNI_ne : (N_I : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNI_pos.ne'
      have hNL_ne : (N_L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNL_pos.ne'
      have hNm_ne : (Ideal.absNorm 𝔪.1 : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔪.2)
      have hNL_eq : (N_L : ℂ) = (N_I : ℂ) * (Ideal.absNorm 𝔪.1 : ℂ) := by
        have hq : (FractionalIdeal.absNorm (L : FractionalIdeal (𝓞 F)⁰ F) : ℚ) =
            FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) *
              (Ideal.absNorm 𝔪.1 : ℚ) := by
          rw [← hIL, Units.val_mul, map_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
        dsimp only [N_L, N_I]
        exact_mod_cast hq
      have hcard_eq := card_narrowRayClassGroup_mul_unitIndex 𝔪
      have hprod_eq : (2 : ℂ) ^ Fintype.card (InfinitePlace F) * (Ideal.absNorm 𝔪.1 : ℂ) *
          ∏ v ∈ (narrowRayModulus 𝔪).support, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) =
          (Nat.card (NarrowRayClassGroup 𝔪) : ℂ) * (Uₘ.index : ℂ) /
            (Nat.card (ClassGroup (𝓞 F)) : ℂ) := by
        rw [eq_div_iff hcard_cl, hcard_eq]; ring
      calc (1 / 2 : ℂ) * ((U.index : ℂ) / (Uₘ.index : ℂ)) * (N_I : ℂ)⁻¹ *
            ((2 : ℂ) ^ Fintype.card (InfinitePlace F) / (Nat.card (NarrowRayClassGroup 𝔪) : ℂ) *
              (r₀ * ∏ v ∈ (narrowRayModulus 𝔪).support, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)))
          = (1 / 2 : ℂ) * (U.index : ℂ) * ((N_I : ℂ) * (Ideal.absNorm 𝔪.1 : ℂ))⁻¹ * r₀ *
              ((2 : ℂ) ^ Fintype.card (InfinitePlace F) * (Ideal.absNorm 𝔪.1 : ℂ) *
                ∏ v ∈ (narrowRayModulus 𝔪).support, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) /
              ((Nat.card (NarrowRayClassGroup 𝔪) : ℂ) * (Uₘ.index : ℂ)) := by
            field_simp [hUₘ_idx_ne, hNI_ne, hNm_ne, hcard_ray]
        _ = (1 / 2 : ℂ) * (U.index : ℂ) * (N_L : ℂ)⁻¹ *
              ((Nat.card (ClassGroup (𝓞 F)) : ℂ)⁻¹) * r₀ := by
            rw [← hNL_eq, hprod_eq]
            field_simp [hUₘ_idx_ne, hNL_ne, hcard_ray, hcard_cl]
    · simp [hk_even]
  · intro s hs
    have h1 := orbitZetaSum_subgroup_index (inf_le_left : U' ≤ U) hU'_fin hUk hU'L hs
    have h2 := orbitZetaSum_subgroup_index (inf_le_right : U' ≤ Uₘ) hU'_fin hUₘk hUₘL hs
    have hU_eq : orbitZetaSum k U L v₀' s =
        ((U.index : ℂ) / (Uₘ.index : ℂ)) * orbitZetaSum k Uₘ L v₀' s := by
      have heq : ((U'.subgroupOf U).index : ℂ) * orbitZetaSum k U L v₀' s =
          ((U'.subgroupOf Uₘ).index : ℂ) * orbitZetaSum k Uₘ L v₀' s := h1.symm.trans h2
      have hdiv : orbitZetaSum k U L v₀' s =
          (((U'.subgroupOf Uₘ).index : ℂ) / ((U'.subgroupOf U).index : ℂ)) *
            orbitZetaSum k Uₘ L v₀' s := by
        calc orbitZetaSum k U L v₀' s
            = (((U'.subgroupOf U).index : ℂ)⁻¹) *
                (((U'.subgroupOf U).index : ℂ) * orbitZetaSum k U L v₀' s) := by
              field_simp [hsubU_ne]
          _ = (((U'.subgroupOf U).index : ℂ)⁻¹) *
                (((U'.subgroupOf Uₘ).index : ℂ) * orbitZetaSum k Uₘ L v₀' s) := by rw [heq]
          _ = (((U'.subgroupOf Uₘ).index : ℂ) / ((U'.subgroupOf U).index : ℂ)) *
                orbitZetaSum k Uₘ L v₀' s := by ring
      rw [hdiv]
      congr 1
      field_simp [hsubU_ne, hUₘ_idx_ne]
      exact hidx_rel.symm
    rw [hOZ_eq s, hU_eq, ← hIL, hcharSum s hs, finsum_eq_sum_of_fintype]
    dsimp only [Z, wfn, N_I]
    ring

/-- Meromorphic continuation of `orbitZetaSum` to `ℂ \ {(1 - k) / 2}` with at most a simple pole
at `p = (1 - k) / 2` (witnessed by a holomorphic function `W` at `p` agreeing with `(s - p) * Z s`
for `s ≠ p`). -/
theorem exists_orbitZetaSum_continuation {k : ℤ} (hk : 1 ≤ k) {U : Subgroup (𝓞 F)ˣ}
    (hU : U.FiniteIndex) (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {v₀ : F}
    (hUL : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) :
    let p : ℂ := (1 - (k : ℂ)) / 2
    ∃ Z W : ℂ → ℂ,
      DifferentiableOn ℂ Z ({p}ᶜ) ∧
      DifferentiableAt ℂ W p ∧
      (∀ s : ℂ, s ≠ p → W s = (s - p) * Z s) ∧
      ∀ s : ℂ, 1 < 2 * s.re + (k : ℝ) → Z s = orbitZetaSum k U L v₀ s := by
  obtain ⟨_, _, h⟩ := exists_orbitZetaSum_continuation_uniform hk hU hUk L
  obtain ⟨Z, W, hZ, hW, hWZ, _, hEq⟩ := h v₀ hUL
  exact ⟨Z, W, hZ, hW, hWZ, hEq⟩

end Lib.HilbertModularForms
