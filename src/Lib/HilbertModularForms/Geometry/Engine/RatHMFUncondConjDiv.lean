module

public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondConjBase
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Subspace
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-! # Eleventh-power division and nonzero conjugate forms on `Γ₁(N)` -/
@[expose] public section
noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField UpperHalfPlane
open TauCeti TauCeti.EisensteinSeries Lib.HilbertModularForms
open scoped Manifold MatrixGroups ModularForm Topology

namespace Lib.HilbertModularForms.Geometry.Engine

lemma cuspForm_div_pow11 {N k : ℕ} [NeZero N]
    (g₀ : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (hg₀0 : g₀ ≠ 0)
    (G₁ G₂ : CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 * (k : ℤ)))
    (hrel : (G₁ : ℍ → ℂ) ^ 12 = (G₂ : ℍ → ℂ) * (g₀ : ℍ → ℂ) ^ 132) :
    ∃ G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k, (G : ℍ → ℂ) * (g₀ : ℍ → ℂ) ^ 11 = G₁ := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let g₀C : ℂ → ℂ := fun z ↦ g₀ (ofComplex z)
  let G₁C : ℂ → ℂ := fun z ↦ G₁ (ofComplex z)
  let G₂C : ℂ → ℂ := fun z ↦ G₂ (ofComplex z)
  have hg₀_an : AnalyticOnNhd ℂ g₀C U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp g₀.holo').congr fun z _ ↦ rfl).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hG₁_an : AnalyticOnNhd ℂ G₁C U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp G₁.holo').congr fun z _ ↦ rfl).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hG₂_an : AnalyticOnNhd ℂ G₂C U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp G₂.holo').congr fun z _ ↦ rfl).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hg₀_nz : ∀ z ∈ U, meromorphicOrderAt g₀C z ≠ ⊤ :=
    (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
      (fun z hz ↦ (hg₀_an z hz).meromorphicAt)
      ⟨⟨Complex.I, by simp [U]⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).mp <| by
      by_contra! htop
      exact hg₀0 (DFunLike.ext' <| funext fun τ ↦ by
        simpa only [g₀C, ofComplex_apply_of_im_pos τ.im_pos, FunLike.coe_zero, Pi.zero_apply] using
          ((hg₀_an _ τ.im_pos).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
            continuousAt_const).mp (meromorphicOrderAt_eq_top_iff.mp (htop _ τ.im_pos)) |>.eq_of_nhds)
  let h : ℂ → ℂ := fun z ↦ G₁C z / g₀C z ^ 11
  let H : ℍ → ℂ := fun τ ↦ toMeromorphicNFAt h (τ : ℂ) (τ : ℂ)
  have hh_mero : ∀ z ∈ U, MeromorphicAt h z :=
    fun z hz ↦ (hG₁_an z hz).meromorphicAt.div ((hg₀_an z hz).pow 11).meromorphicAt
  have hh_ev_nz : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, g₀C w ≠ 0 :=
    fun z hz ↦ (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hg₀_an z hz).meromorphicAt).mp
      (hg₀_nz z hz)
  have hh_ord : ∀ z ∈ U, 0 ≤ meromorphicOrderAt h z := fun z hz ↦ by
    have hpow : h ^ 12 =ᶠ[𝓝[≠] z] G₂C := by
      filter_upwards [hh_ev_nz z hz, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)]
        with w hwnz _
      have hg12 := congrFun hrel (ofComplex w)
      simp only [Pi.pow_apply, Pi.mul_apply, h, G₁C, G₂C, g₀C] at hg12 ⊢
      rw [div_pow, ← pow_mul, hg12, mul_div_cancel_right₀ _ (pow_ne_zero _ hwnz)]
    have hge := (hG₂_an z hz).meromorphicOrderAt_nonneg
    rw [← meromorphicOrderAt_congr hpow, meromorphicOrderAt_pow (hh_mero z hz)] at hge
    cases hord : meromorphicOrderAt h z with
    | top => simp
    | coe a =>
      rw [hord] at hge
      exact WithTop.coe_le_coe.mpr (by
        have h12 : (0 : ℤ) ≤ (12 : ℕ) * a :=
          WithTop.coe_le_coe.mp (by simpa [nsmul_eq_mul] using hge)
        omega)
  have hH_mul : ∀ τ : ℍ, H τ * g₀ τ ^ 11 = G₁ τ := fun τ ↦ by
    have hev : toMeromorphicNFAt h (τ : ℂ) * g₀C ^ 11 =ᶠ[𝓝[≠] (τ : ℂ)] G₁C := by
      filter_upwards [(hh_mero _ τ.im_pos).eq_nhdsNE_toMeromorphicNFAt, hh_ev_nz _ τ.im_pos]
        with w hwh hwnz
      simp only [Pi.mul_apply, Pi.pow_apply, h, g₀C, G₁C] at hwh hwnz ⊢
      rw [← hwh, div_mul_cancel₀ _ (pow_ne_zero _ hwnz)]
    have hcont := ((hh_mero _ τ.im_pos).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
      (hh_ord _ τ.im_pos) |>.mul ((hg₀_an _ τ.im_pos).pow 11)).continuousAt
    simpa only [H, g₀C, G₁C, ofComplex_apply_of_im_pos τ.im_pos, Pi.mul_apply, Pi.pow_apply] using
      (hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hG₁_an _ τ.im_pos).continuousAt).mp hev
        |>.eq_of_nhds
  have hH_holo : MDiff H := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    have han :=
      (hh_mero z hz).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (hh_ord z hz)
    have hev : (fun w ↦ H (ofComplex w)) =ᶠ[𝓝 z] toMeromorphicNFAt h z := by
      obtain ⟨V, hVS, hVo, hzV⟩ := mem_nhds_iff.mp (Filter.inter_mem
        (eventually_nhdsWithin_iff.mp (hh_mero z hz).eq_nhdsNE_toMeromorphicNFAt)
        (Filter.inter_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) han.eventually_analyticAt))
      refine Filter.eventually_of_mem (hVo.mem_nhds hzV) fun w hwV ↦
        (eq_or_ne w z).elim (fun h ↦ by subst h; simp only [H, ofComplex_apply_of_im_pos hz])
        fun hwz ↦ ?_
      have hne : h =ᶠ[𝓝[≠] w] toMeromorphicNFAt h z := by
        filter_upwards [nhdsWithin_le_nhds ((hVo.sdiff isClosed_singleton).mem_nhds ⟨hwV, hwz⟩)]
          with u hu
        exact (hVS hu.1).1 hu.2
      simpa only [H, ofComplex_apply_of_im_pos (hVS hwV).2.1] using
        ((toMeromorphicNFAt_eventuallyEq_nhds_congr hne).trans
          (toMeromorphicNFAt_eq_self.mpr (hVS hwV).2.2.meromorphicNFAt).eventuallyEq).eq_of_nhds
    exact (han.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  have hcont_eq {u v : ℍ → ℂ} (hu : MDiff u) (hv : MDiff v)
      (hev : ∀ τ : ℍ, (u ∘ ofComplex) =ᶠ[𝓝[≠] (τ : ℂ)] (v ∘ ofComplex)) : u = v :=
    funext fun τ ↦ by
      simpa only [Function.comp_apply, ofComplex_apply_of_im_pos τ.im_pos] using
        (((UpperHalfPlane.mdifferentiable_iff.mp hu).analyticOnNhd
            isOpen_upperHalfPlaneSet _ τ.im_pos).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
          ((UpperHalfPlane.mdifferentiable_iff.mp hv).analyticOnNhd
            isOpen_upperHalfPlaneSet _ τ.im_pos).continuousAt).mp (hev τ) |>.eq_of_nhds
  have hH_pow12 : H ^ 12 = G₂ := hcont_eq (hH_holo.pow 12) G₂.holo' fun τ ↦ by
    filter_upwards [hh_ev_nz _ τ.im_pos, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)]
      with w hwnz hwU
    have hmul := congrArg (· ^ 12) (hH_mul (ofComplex w))
    have h2 := congrFun hrel (ofComplex w)
    simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply,
      ofComplex_apply_of_im_pos hwU] at hmul h2 ⊢
    rw [mul_pow, ← pow_mul, show 11 * 12 = 132 by norm_num, h2] at hmul
    exact mul_right_cancel₀
      (pow_ne_zero 132 (by simpa only [g₀C, ofComplex_apply_of_im_pos hwU] using hwnz)) hmul
  have hH_slash : ∀ γ ∈ Gamma1 N, H ∣[(k : ℤ)] γ = H := fun γ hγ ↦
    hcont_eq (by rw [ModularForm.SL_slash]; exact hH_holo.slash _ _) hH_holo fun τ ↦ by
      have hprod : (H ∣[(k : ℤ)] γ) * (g₀ : ℍ → ℂ) ^ 11 = G₁ := calc
        (H ∣[(k : ℤ)] γ) * (g₀ : ℍ → ℂ) ^ 11
            = (H ∣[(k : ℤ)] γ) * (((g₀ : ℍ → ℂ) ^ 11) ∣[(11 : ℕ) * (k : ℤ)] γ) := by
              rw [pow_slash_SL, (ModularForm.SL_slash (g₀ : ℍ → ℂ) γ).trans
                (g₀.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγ))]; rfl
        _ = (H * (g₀ : ℍ → ℂ) ^ 11) ∣[12 * (k : ℤ)] γ := by
            rw [show (12 * (k : ℤ)) = k + (11 : ℕ) * k by ring, ModularForm.mul_slash_SL2]
        _ = G₁ := by
            rw [show (H * (g₀ : ℍ → ℂ) ^ 11) = G₁ from funext hH_mul]
            exact (ModularForm.SL_slash (G₁ : ℍ → ℂ) γ).trans
              (G₁.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγ))
      filter_upwards [hh_ev_nz _ τ.im_pos,
        nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)] with w hwnz _
      exact mul_right_cancel₀ (pow_ne_zero 11 hwnz)
        ((congrFun hprod (ofComplex w)).trans (hH_mul (ofComplex w)).symm)
  refine ⟨{ toFun := H
            slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact hH_slash γ hγ
            holo' := hH_holo
            zero_at_cusps' := fun {c} hc ↦ ?_ }, funext hH_mul⟩
  have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
  refine (OnePoint.isZeroAt_iff_forall_SL2Z hc').mpr fun γ hγc ↦ ?_
  have hz12 : IsZeroAtImInfty ((G₂ : ℍ → ℂ) ∣[12 * (k : ℤ)] γ) :=
    (OnePoint.isZeroAt_iff_forall_SL2Z hc').mp (G₂.zero_at_cusps' hc) γ hγc
  rw [← hH_pow12, show (12 : ℤ) * k = ((12 : ℕ) : ℤ) * k by norm_num, pow_slash_SL] at hz12
  refine Metric.tendsto_nhds.mpr fun ε hε ↦
    (Metric.tendsto_nhds.mp hz12.norm (ε ^ 12) (pow_pos hε 12)).mono fun τ hτ ↦ ?_
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), dist_zero_right] using
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num : 12 ≠ 0)).mp
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 12)] using hτ)

lemma exists_nonzero_conj_form {N k : ℕ} [NeZero N]
    (hvalid : (k = 2 ∧ 2 ≤ N) ∨ (Even k ∧ 3 ≤ k) ∨ (Odd k ∧ 3 ≤ k ∧ 3 ≤ N)) (σ : ℂ ≃+* ℂ) :
    ∃ (f₀ g₀ : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (χ₀ : (ZMod N)ˣ →* ℂˣ),
      f₀ ≠ 0 ∧ g₀ ≠ 0 ∧
      qExpansion 1 g₀ = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f₀) ∧
      (∀ e : (ZMod N)ˣ,
        TauCeti.diamondOp k e f₀ = (χ₀ e : ℂ) • f₀ ∧
        TauCeti.diamondOp k e g₀ = (σ (χ₀ e : ℂ)) • g₀) := by
  rcases hvalid with ⟨rfl, hN2⟩ | ⟨hev, _⟩ | ⟨hodd, hk3, hN3⟩
  · let f₀ : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
      ModularForm.restrict (Gamma1_map_le_Gamma0_map N) (correctedE2 N)
    have h0 : (qExpansion 1 f₀).coeff 0 = 1 - (N : ℂ) := by
      change (qExpansion 1 (correctedE2 N)).coeff 0 = _
      simp [qExpansion_coeff_correctedE2]
    have hne : f₀ ≠ 0 := fun h ↦ by
      rw [h, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] at h0
      have hN1 : N = 1 := Nat.cast_injective (R := ℂ)
        (show (N : ℂ) = ((1 : ℕ) : ℂ) by simpa using (sub_eq_zero.mp h0.symm).symm)
      omega
    have hmap : qExpansion 1 f₀ = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f₀) := by
      ext n
      rw [PowerSeries.coeff_map]
      change (qExpansion 1 (correctedE2 N)).coeff n = σ ((qExpansion 1 (correctedE2 N)).coeff n)
      rw [qExpansion_coeff_correctedE2]
      split_ifs <;> simp [map_ofNat]
    have hdia : ∀ e : (ZMod N)ˣ, TauCeti.diamondOp 2 e f₀ = f₀ := fun e ↦ by
      obtain ⟨γ, hγ⟩ := CongruenceSubgroup.Gamma0Map_toHomUnits_surjective (N := N) e
      ext z
      rw [TauCeti.coe_diamondOp 2 e γ hγ f₀]
      exact congrFun ((correctedE2 N).slash_action_eq' _ (Subgroup.mem_map_of_mem _ γ.2)) z
    exact ⟨f₀, f₀, 1, hne, hne, hmap, fun e ↦ ⟨by simp [hdia e], by simp [hdia e]⟩⟩
  · rw [Nat.even_iff] at hev
    obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 4 * a + 6 * b = k := ⟨k / 4 - k % 4 / 2, k % 4 / 2, by omega⟩
    let m : ModularForm 𝒮ℒ k :=
      ModularForm.mcast (by omega : (a : ℤ) * 4 + (b : ℤ) * 6 = k) ((E₄.pow a).mul (E₆.pow b))
    let f₀ : ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
      ModularForm.restrict (Subgroup.map_le_range _ _) m
    have hqm : qExpansion 1 m = qExpansion 1 E₄ ^ a * qExpansion 1 E₆ ^ b := by
      have hcoe : (m : ℍ → ℂ) = (E₄.pow a : ℍ → ℂ) * (E₆.pow b : ℍ → ℂ) := rfl
      rw [hcoe, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    have hm0 : (qExpansion 1 f₀).coeff 0 = 1 := by
      change (qExpansion 1 m).coeff 0 = 1
      rw [hqm, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
        EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
      ring
    have hqZ : qExpansion 1 f₀ = PowerSeries.map (Int.castRingHom ℂ)
        ((1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3) ^ a *
          (1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5) ^ b) := by
      change qExpansion 1 m = _
      rw [hqm, map_mul, map_pow, map_pow, TauCeti.ModularForm.qExpansion_E₄_eq,
        TauCeti.ModularForm.qExpansion_E₆_eq]
    have hmap : qExpansion 1 f₀ = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f₀) := by
      ext n
      rw [PowerSeries.coeff_map, hqZ, PowerSeries.coeff_map]
      simp
    have hdia : ∀ e : (ZMod N)ˣ, TauCeti.diamondOp k e f₀ = f₀ := fun e ↦ by
      obtain ⟨γ, hγ⟩ := CongruenceSubgroup.Gamma0Map_toHomUnits_surjective (N := N) e
      ext z
      rw [TauCeti.coe_diamondOp k e γ hγ f₀]
      exact congrFun (m.slash_action_eq' _ ⟨γ, rfl⟩) z
    exact ⟨f₀, f₀, 1, fun h ↦ by simp [h, UpperHalfPlane.qExpansion_zero] at hm0,
      fun h ↦ by simp [h, UpperHalfPlane.qExpansion_zero] at hm0, hmap,
      fun e ↦ ⟨by simp [hdia e], by simp [hdia e]⟩⟩
  · obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_odd (R := ℂ) hN3
    let u := χ.conductor
    let ψ := χ.primitiveCharacter
    have hu_dvd : u ∣ N := χ.conductor_dvd_level
    have hψ_odd : ψ (-1) = -1 := by
      have := hχ
      rwa [DirichletCharacter.Odd, ← DirichletCharacter.changeLevel_primitiveCharacter χ,
        DirichletCharacter.changeLevel_apply_neg_one hu_dvd] at this
    have hu1 : u ≠ 1 := fun h ↦ by
      have h2 : (-1 : ℂ) = 1 :=
        hψ_odd.symm.trans (by rw [show (-1 : ZMod u) = 1 from by rw [h]; exact Subsingleton.elim _ _, map_one])
      norm_num at h2
    have hk_odd : Odd (k : ℤ) := by exact_mod_cast hodd
    have hpar : ψ (-1) * (1 : DirichletCharacter ℂ 1) (-1) = (-1) ^ (k : ℤ) := by
      rw [hψ_odd, show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one,
        hk_odd.neg_one_zpow]
    let ψ' := ψ.ringHomComp (σ : ℂ →+* ℂ)
    have hpar' : ψ' (-1) * (1 : DirichletCharacter ℂ 1) (-1) = (-1) ^ (k : ℤ) := by
      rw [show ψ' (-1) = -1 by simp [ψ', MulChar.ringHomComp_apply, hψ_odd],
        show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one, hk_odd.neg_one_zpow]
    let a : CharIndex N k := ⟨u, 1, 1, ψ, 1, χ.primitiveCharacter_isPrimitive,
      DirichletCharacter.isPrimitive_one_level_one, hpar, by simpa using hu_dvd⟩
    let a' : CharIndex N k := ⟨u, 1, 1, ψ', 1,
      (DirichletCharacter.isPrimitive_ringHomComp_iff ψ (σ : ℂ →+* ℂ) σ.injective).mpr
        χ.primitiveCharacter_isPrimitive,
      DirichletCharacter.isPrimitive_one_level_one, hpar', by simpa using hu_dvd⟩
    have hk3' : 3 ≤ (k : ℤ) := by exact_mod_cast hk3
    have hmap : qExpansion 1 (a'.form hk3') = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 (a.form hk3')) := by
      ext n
      rw [PowerSeries.coeff_map]
      refine (eq_or_ne n 0).elim (fun h0 ↦ ?_) fun hn ↦ ?_
      · subst h0
        have hc0 {p : DirichletCharacter ℂ u}
            (hp : p (-1) * (1 : DirichletCharacter ℂ 1) (-1) = (-1) ^ (k : ℤ)) :
            (qExpansion 1 (normalizedCharEisensteinSeriesMFRaise p (1 : DirichletCharacter ℂ 1) 1
              hk3' (by simpa using hu_dvd))).coeff 0 = 0 := by
          rw [qExpansion_normalizedCharEisensteinSeriesMFRaise, PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff,
            normalizedCharEisensteinSeriesMF_def, FunLike.coe_smul,
            ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _),
            PowerSeries.coeff_smul, qExpansion_charEisensteinSeriesMF_coeff _ _ hk3' dvd_rfl hp]
          simp [p.map_zero' hu1]
        rw [CharIndex.form_def, CharIndex.form_def, hc0 hpar', hc0 hpar, map_zero]
      · have h1 : ∀ z : ZMod 1, (1 : DirichletCharacter ℂ 1) z = 1 := fun z ↦ by
          rw [Subsingleton.elim z 1, map_one]
        rw [a'.qExpansion_form_coeff hk3' hn, a.qExpansion_form_coeff hk3' hn]
        dsimp only [a, a', ψ']
        simp [DirichletCharacter.twistedDivisorSum_apply, h1]
    have hdia0 : ∀ (b : CharIndex N k) e,
        TauCeti.diamondOp k e (b.form hk3') = (b.nebentypus e : ℂ) • b.form hk3' := fun b e ↦ by
      rw [← TauCeti.diamondOpHom_apply]
      exact (TauCeti.mem_modFormCharSpace_iff k b.nebentypus (b.form hk3')).mp
        (b.form_mem_modFormCharSpace hk3') e
    refine ⟨a.form hk3', a'.form hk3', a.nebentypus, a.form_ne_zero hk3', a'.form_ne_zero hk3',
      hmap, fun e ↦ ⟨hdia0 a e, ?_⟩⟩
    rw [show (σ (a.nebentypus e : ℂ)) = (a'.nebentypus e : ℂ) by
      rw [CharIndex.nebentypus_def, CharIndex.nebentypus_def]
      dsimp only [a, a', ψ']
      simp only [DirichletCharacter.changeLevel_one, mul_one, MulChar.coe_toUnitHom,
        DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.ringHomComp_apply]
      rfl]
    exact hdia0 a' e

end Lib.HilbertModularForms.Geometry.Engine
