module

public import Lib.HilbertModularForms.Newforms.LocalPrincipalSeries
import Lib.HilbertModularForms.Newforms.CasselmanEigenspace
import Lib.HilbertModularForms.Newforms.CasselmanIntertwiningAux
import Lib.HilbertModularForms.Newforms.LocalBorelAvg
import Lib.HilbertModularForms.Newforms.ULevelLowerAux
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Borel eigenfunctional and nonzero `GL₂(F_𝔭)`-equivariant map into `LocalPrincipalSeries`
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Existence of a `B`-equivariant functional `L : localSubrep 𝔭 f →ₗ[ℂ] ℂ` transforming
by `(μ₁, μ₂)` (normalized by `|a/d|_𝔭^{1/2}`) for an eigenform `f ∈ CuspFormsChar k 𝔫 ψ`. -/
theorem exists_borel_eigenfunctional_localSubrep
    {k : ℤ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {α : ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (hU : heckeU k 𝔫 (primeIdeal0 𝔭) f =
      ((α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) • f) :
    let μ₁ := unramifiedLocChar 𝔭 α
    let μ₂ := localCentralChar ψ 𝔭 * μ₁⁻¹
    ∃ L : localSubrep 𝔭 f →ₗ[ℂ] ℂ, L ≠ 0 ∧
      ∀ (a d : (New.LocField 𝔭)ˣ) (b : New.LocField 𝔭) (v : localSubrep 𝔭 f),
        let g := TauCeti.diagGL ![a, d] * Matrix.GeneralLinearGroup.upperRightHom b
        L ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1,
            rightTranslate_mem_localSubrep 𝔭 f g v.2⟩ =
          (μ₁ a : ℂ) * (μ₂ d : ℂ) * ((locAbsVal 𝔭 (a * d⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * L v := by
  let μ₁ := unramifiedLocChar 𝔭 α; let μ₂ := localCentralChar ψ 𝔭 * μ₁⁻¹
  let q : ℕ := Ideal.absNorm 𝔭.asIdeal
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (New.FinPlace.q_pos 𝔭)
  let lam : ℂ := (α : ℂ) * (((q : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
  have hlam0 : lam ≠ 0 := mul_ne_zero (Units.ne_zero α)
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq_pos _).ne')
  obtain ⟨ℓ, hℓ_eig, w₀, hw₀_sub, hw₀_char, hw₀_ne⟩ :=
    exists_heckeU_eigenfunctional_on_level hk h𝔭 hf hf0 heig hU
  let A := localBorelAvg (F := F) 𝔭
  let valAt : ℕ → AdelicFn F → ℂ := fun m v ↦ lam ^ (-(m : ℤ)) * ℓ (downU k 𝔫 𝔭 m (A m v))
  have hAm_sub : ∀ (m : ℕ) {v : AdelicFn F}, v ∈ localSubrep 𝔭 f → A m v ∈ localSubrep 𝔭 f := fun m v hv ↦ by
    have := finite_localB1_quot 𝔭 m; let : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := Fintype.ofFinite _
    change ((Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) : ℂ)⁻¹) •
      (∑ᶠ q : localB1 𝔭 ⧸ localB1Cong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 (q.out : localB1 𝔭).1)) v ∈ _
    rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦ rightTranslate_mem_localSubrep 𝔭 f _ hv)
  have hlam_step : ∀ m : ℕ, lam ^ (-((m + 1 : ℕ) : ℤ)) * lam = lam ^ (-(m : ℤ)) := fun m ↦ by
    rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hlam0, zpow_neg_one]; field_simp [hlam0]
  have hval_succ : ∀ {m : ℕ} (_ : 1 ≤ m) {v : AdelicFn F}, v ∈ localSubrep 𝔭 f →
      (∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v) →
      valAt (m + 1) v = valAt m v := fun {m} hm {v} hv hfix ↦ by
    have hAm_char := localBorelAvg_mem_cuspFormsChar h𝔭 hf hm hv hfix
    dsimp only [valAt]; rw [localBorelAvg_succ_eq m hfix]
    change lam ^ (-((m + 1 : ℕ) : ℤ)) * ℓ (downU k 𝔫 𝔭 m
      (heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭) (A m v))) = _
    rw [show 𝔫 * primeIdeal0 𝔭 ^ (m + 1) = (𝔫 * primeIdeal0 𝔭 ^ m) * primeIdeal0 𝔭 by rw [pow_succ, mul_assoc],
      heckeU_eq_of_dvd (dvd_trans h𝔭 (dvd_mul_right _ _)) (CuspFormsChar_le_CuspForms _ _ _ hAm_char),
      downU_heckeU_comm h𝔭 m hAm_char,
      hℓ_eig _ (downU_mem h𝔭 m (hAm_sub m hv) hAm_char).1 (downU_mem h𝔭 m (hAm_sub m hv) hAm_char).2,
      ← mul_assoc, hlam_step m]
  have hval_ge : ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ ≤ m₂ → ∀ {v : AdelicFn F}, v ∈ localSubrep 𝔭 f →
      (∀ u ∈ localPrincipalCong 𝔭 m₁, rightTranslate (singlePlaceGL 𝔭 u) v = v) →
      valAt m₂ v = valAt m₁ v := fun {m₁ m₂} hm₁ hle {v} hv hfix ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, hval_succ (le_trans hm₁ (Nat.le_add_right m₁ d)) hv
        (fun u hu ↦ hfix u (localPrincipalCong_antitone 𝔭 (Nat.le_add_right m₁ d) hu)), ih (Nat.le_add_right m₁ d)]
  let Lfun : localSubrep 𝔭 f → ℂ := fun v ↦
    valAt (exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) v.2).choose v.1
  have hL_eq : ∀ (v : localSubrep 𝔭 f) {m : ℕ} (hm : 1 ≤ m)
      (hfix : ∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v.1 = v.1),
      Lfun v = valAt m v.1 := fun v {m} hm hfix ↦
    have hsp := (exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) v.2).choose_spec
    (hval_ge hsp.1 (le_max_left _ m) v.2 hsp.2).symm.trans (hval_ge hm (le_max_right _ m) v.2 hfix)
  let L : localSubrep 𝔭 f →ₗ[ℂ] ℂ :=
    { toFun := Lfun
      map_add' := fun u v ↦ by
        obtain ⟨m₁, hm₁, hfix₁⟩ := exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) u.2
        obtain ⟨m₂, hm₂, hfix₂⟩ := exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) v.2
        have hfix₁' : ∀ g ∈ localPrincipalCong 𝔭 (max m₁ m₂), rightTranslate (singlePlaceGL 𝔭 g) u.1 = u.1 :=
          fun g hg ↦ hfix₁ g (localPrincipalCong_antitone 𝔭 (le_max_left _ _) hg)
        have hfix₂' : ∀ g ∈ localPrincipalCong 𝔭 (max m₁ m₂), rightTranslate (singlePlaceGL 𝔭 g) v.1 = v.1 :=
          fun g hg ↦ hfix₂ g (localPrincipalCong_antitone 𝔭 (le_max_right _ _) hg)
        rw [hL_eq (u + v) (le_trans hm₁ (le_max_left _ _)) (fun g hg ↦ by
            change rightTranslate (singlePlaceGL 𝔭 g) (u.1 + v.1) = u.1 + v.1
            rw [map_add, hfix₁' g hg, hfix₂' g hg]),
          hL_eq u (le_trans hm₁ (le_max_left _ _)) hfix₁', hL_eq v (le_trans hm₁ (le_max_left _ _)) hfix₂']
        simp [valAt, map_add, mul_add]
      map_smul' := fun c v ↦ by
        obtain ⟨m, hm, hfix⟩ := exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) v.2
        rw [hL_eq (c • v) hm (fun g hg ↦ by
            change rightTranslate (singlePlaceGL 𝔭 g) (c • v.1) = c • v.1; rw [map_smul, hfix g hg]), hL_eq v hm hfix]
        simp only [valAt, RingHom.id_apply, smul_eq_mul, Submodule.coe_smul, map_smul]; ring }
  refine ⟨L, ?_, ?_⟩
  · intro hL0
    obtain ⟨m, hm, hfix⟩ := exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) hw₀_sub
    have hzero : Lfun ⟨w₀, hw₀_sub⟩ = 0 := LinearMap.congr_fun hL0 ⟨w₀, hw₀_sub⟩
    have hw₀_cusp : w₀ ∈ CuspForms k (K1 (𝔫 * primeIdeal0 𝔭 ^ m)) :=
      ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (dvd_mul_right _ _)))
        (CuspFormsChar_le_CuspForms k 𝔫 ψ hw₀_char).1, hw₀_char.2⟩
    have hpow_ell : ∀ j : ℕ, ℓ ((heckeU k 𝔫 (primeIdeal0 𝔭) ^ j) w₀) = lam ^ j * ℓ w₀ := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hmem : ∀ n : ℕ, (heckeU k 𝔫 (primeIdeal0 𝔭) ^ n) w₀ ∈ localSubrep 𝔭 f ∧
            (heckeU k 𝔫 (primeIdeal0 𝔭) ^ n) w₀ ∈ CuspFormsChar k 𝔫 ψ := fun n ↦ by
          induction n with
          | zero => exact ⟨hw₀_sub, hw₀_char⟩
          | succ n ihn =>
            rw [pow_succ', mul_apply_eq_comp]
            exact ⟨(heckeU_mem_submod_of_inv h𝔭 (⊤ : Submodule ℂ _) (fun _ _ _ ↦ trivial)
              (v := ⟨_, ihn.1⟩) trivial (CuspFormsChar_le_CuspForms k 𝔫 ψ ihn.2).1.1.1.2).1,
              heckeU_mem_CuspFormsChar ihn.2⟩
        rw [pow_succ', mul_apply_eq_comp, hℓ_eig _ (hmem j).1 (hmem j).2, ih]; ring
    rw [hL_eq ⟨w₀, hw₀_sub⟩ hm hfix] at hzero; dsimp only [valAt] at hzero
    rw [localBorelAvg_eq_self_of_mem_cuspForms m hw₀_cusp,
      downU_of_cuspForms h𝔭 m (CuspFormsChar_le_CuspForms k 𝔫 ψ hw₀_char),
      hpow_ell m, zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hlam0), one_mul] at hzero
    exact hw₀_ne hzero
  · have hL_B1 : ∀ (a₀ : (New.LocInt 𝔭)ˣ) (b₀ : New.LocInt 𝔭) (v : localSubrep 𝔭 f),
        L (rSub (TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom a₀, 1] *
          Matrix.GeneralLinearGroup.upperRightHom (b₀ : New.LocField 𝔭)) v) = L v := fun a₀ b₀ v ↦ by
      let g₀ := TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom a₀, 1] *
        Matrix.GeneralLinearGroup.upperRightHom (b₀ : New.LocField 𝔭)
      obtain ⟨m, hm, hfix⟩ := exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) v.2
      have hg₀_inv : g₀⁻¹ ∈ localB1 𝔭 := (localB1 𝔭).inv_mem (diag_mul_upperRight_mem_localB1 𝔭 a₀ b₀)
      have hfix' : ∀ u ∈ localPrincipalCong 𝔭 m,
          rightTranslate (singlePlaceGL 𝔭 u) (rSub g₀ v).1 = (rSub g₀ v).1 := fun u hu ↦ by
        have hconj : g₀⁻¹ * u * g₀ ∈ localPrincipalCong 𝔭 m := by
          simpa using localPrincipalCong_conj_mem_of_mem_localB1 hg₀_inv hu
        rw [rightTranslate_comp, ← map_mul, show u * g₀ = g₀ * (g₀⁻¹ * u * g₀) by group, map_mul,
          ← rightTranslate_comp, hfix _ hconj]
      change Lfun (rSub g₀ v) = Lfun v; rw [hL_eq (rSub g₀ v) hm hfix', hL_eq v hm hfix]
      dsimp only [valAt]; rw [localBorelAvg_rightTranslate_localB1 hm hfix a₀ b₀]
    let c₀ : ℂ := (α : ℂ) * (((q : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
    have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (Units.ne_zero α)
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq_pos _).ne')
    have hL_unif : ∀ v : localSubrep 𝔭 f,
        L (rSub (TauCeti.diagGL ![New.uniformizer 𝔭, 1]) v) = c₀ * L v := fun v ↦ by
      obtain ⟨m, hm, hfix⟩ := exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) v.2
      have hfix' : ∀ u ∈ localPrincipalCong 𝔭 (m + 1),
          rightTranslate (singlePlaceGL 𝔭 u) (rSub (TauCeti.diagGL ![New.uniformizer 𝔭, 1]) v).1 =
            (rSub (TauCeti.diagGL ![New.uniformizer 𝔭, 1]) v).1 := fun u hu ↦ by
        rw [rightTranslate_comp, ← map_mul, show u * TauCeti.diagGL ![New.uniformizer 𝔭, 1] =
          TauCeti.diagGL ![New.uniformizer 𝔭, 1] * ((TauCeti.diagGL ![New.uniformizer 𝔭, 1])⁻¹ *
            u * TauCeti.diagGL ![New.uniformizer 𝔭, 1]) by group, map_mul, ← rightTranslate_comp,
          hfix _ (diagGL_unif_conj_mem hu)]
      have hAm_char := localBorelAvg_mem_cuspFormsChar h𝔭 hf hm v.2 hfix
      let X := heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭) (A m v.1)
      have hX_eq : X = heckeU k (𝔫 * primeIdeal0 𝔭 ^ m) (primeIdeal0 𝔭) (A m v.1) := by
        dsimp only [X]; rw [show 𝔫 * primeIdeal0 𝔭 ^ (m + 1) = (𝔫 * primeIdeal0 𝔭 ^ m) * primeIdeal0 𝔭 by rw [pow_succ, mul_assoc]]
        exact heckeU_eq_of_dvd (dvd_trans h𝔭 (dvd_mul_right _ _)) (CuspFormsChar_le_CuspForms _ _ _ hAm_char)
      have hX_char := hX_eq ▸ heckeU_mem_CuspFormsChar hAm_char
      have hX_sub : X ∈ localSubrep 𝔭 f := hX_eq ▸
        (heckeU_mem_submod_of_inv (dvd_trans h𝔭 (dvd_mul_right _ _)) (⊤ : Submodule ℂ _) (fun _ _ _ ↦ trivial)
          (v := ⟨A m v.1, hAm_sub m v.2⟩) trivial (CuspFormsChar_le_CuspForms _ _ _ hAm_char).1.1.1.2).1
      change Lfun (rSub _ v) = c₀ * Lfun v; rw [hL_eq _ (Nat.le_add_left 1 m) hfix', hL_eq v hm hfix]
      dsimp only [valAt]
      rw [localBorelAvg_diag_uniformizer_eq_heckeU h𝔭 hf hm v.2 hfix, map_smul, map_smul,
        show downU k 𝔫 𝔭 (m + 1) X = downU k 𝔫 𝔭 m (heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭) X) from rfl,
        show 𝔫 * primeIdeal0 𝔭 ^ (m + 1) = (𝔫 * primeIdeal0 𝔭 ^ m) * primeIdeal0 𝔭 by rw [pow_succ, mul_assoc],
        heckeU_eq_of_dvd (dvd_trans h𝔭 (dvd_mul_right _ _)) (CuspFormsChar_le_CuspForms _ _ _ hX_char),
        downU_heckeU_comm h𝔭 m hX_char, hℓ_eig _ (downU_mem h𝔭 m hX_sub hX_char).1 (downU_mem h𝔭 m hX_sub hX_char).2,
        hX_eq, downU_heckeU_comm h𝔭 m hAm_char,
        hℓ_eig _ (downU_mem h𝔭 m (hAm_sub m v.2) hAm_char).1 (downU_mem h𝔭 m (hAm_sub m v.2) hAm_char).2]
      have hqpow : (((q : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * lam = c₀ := by
        dsimp only [lam, c₀]; rw [← mul_assoc, mul_comm (((q : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) (α : ℂ), mul_assoc]
        congr 1; rw [← Complex.ofReal_mul, ← Real.rpow_add hq_pos, show -(k : ℝ) / 2 + ((k : ℝ) - 1) / 2 = -1 / 2 by ring]
      calc lam ^ (-((m + 1 : ℕ) : ℤ)) * ((((q : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (lam * (lam * ℓ (downU k 𝔫 𝔭 m (A m v.1)))))
          = ((((q : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * lam) * ((lam ^ (-((m + 1 : ℕ) : ℤ)) * lam) * ℓ (downU k 𝔫 𝔭 m (A m v.1))) := by ring
        _ = c₀ * (lam ^ (-(m : ℤ)) * ℓ (downU k 𝔫 𝔭 m (A m v.1))) := by rw [hqpow, hlam_step m]
    have hL_unif_zpow := rSub_zpow_eigen L (TauCeti.diagGL ![New.uniformizer 𝔭, 1]) hc₀_ne hL_unif
    have hL_diag1 : ∀ (x : (New.LocField 𝔭)ˣ) (v : localSubrep 𝔭 f),
        L (rSub (TauCeti.diagGL ![x, 1]) v) = (μ₁ x : ℂ) * ((locAbsVal 𝔭 x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * L v := fun x v ↦ by
      let n : ℤ := - WithZero.log (Valued.v (x : New.LocField 𝔭))
      let u₀ : (New.LocField 𝔭)ˣ := x * (New.uniformizer 𝔭) ^ (-n)
      have hv_u₀ : Valued.v (u₀ : New.LocField 𝔭) = 1 := by
        have hx0 : Valued.v (x : New.LocField 𝔭) ≠ 0 := by simp
        rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, v_uniformizer_zpow, ← WithZero.exp_log hx0,
          show WithZero.log (Valued.v (x : New.LocField 𝔭)) = -n by simp [n], ← WithZero.exp_add, neg_neg, add_neg_cancel, WithZero.exp_zero]
      let u₁ : (New.LocInt 𝔭)ˣ :=
        ⟨⟨u₀, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mpr hv_u₀.le⟩,
         ⟨(u₀⁻¹ : (New.LocField 𝔭)ˣ), (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mpr
           (by rw [Units.val_inv_eq_inv_val, map_inv₀, hv_u₀, inv_one])⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
      have hdiag_eq : TauCeti.diagGL ![x, 1] =
          (TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom u₁, 1] *
            Matrix.GeneralLinearGroup.upperRightHom ((0 : New.LocInt 𝔭) : New.LocField 𝔭)) *
          (TauCeti.diagGL ![New.uniformizer 𝔭, 1]) ^ n := by
        have hur0 : Matrix.GeneralLinearGroup.upperRightHom (0 : New.LocField 𝔭) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [ZeroMemClass.coe_zero, hur0, mul_one, diagGL_fst_zpow]
        have hx_eq : ((Units.map (New.LocInt 𝔭).subtype.toMonoidHom u₁ : (New.LocField 𝔭)ˣ) :
            New.LocField 𝔭) * (New.uniformizer 𝔭 : New.LocField 𝔭) ^ n = x := by
          rw [show ((Units.map (New.LocInt 𝔭).subtype.toMonoidHom u₁ : (New.LocField 𝔭)ˣ) :
              New.LocField 𝔭) = u₀ from rfl]
          dsimp only [u₀]
          rw [Units.val_mul, Units.val_zpow_eq_zpow_val, mul_assoc, ← zpow_add₀ (Units.ne_zero _),
            neg_add_cancel, zpow_zero, mul_one]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hx_eq.symm]
      rw [hdiag_eq, rSub_mul, hL_B1 u₁ 0, hL_unif_zpow n v]; congr 1
      have hloc : ((locAbsVal 𝔭 x ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (((q : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) ^ n := by
        dsimp only [locAbsVal]; rw [show WithZero.log (Valued.v (x : New.LocField 𝔭)) = -n by simp [n]]
        rw [← Complex.ofReal_zpow]; congr 1
        rw [← Real.rpow_intCast ((q : ℝ) ^ (-1 / 2 : ℝ)) n, ← Real.rpow_intCast (q : ℝ) (-n),
          ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, show (-n : ℤ) * (1 / 2 : ℝ) = (-1 / 2 : ℝ) * (n : ℤ) by push_cast; ring]
      rw [show (μ₁ x : ℂ) = (α : ℂ) ^ n by simp [μ₁, unramifiedLocChar, n], hloc]; dsimp only [c₀]; rw [mul_zpow]
    have hL_ur : ∀ (b : New.LocField 𝔭) (v : localSubrep 𝔭 f),
        L (rSub (Matrix.GeneralLinearGroup.upperRightHom b) v) = L v := fun b v ↦ by
      have hm_ex : ∃ m : ℕ, Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ m * b) ≤ 1 := by
        by_cases hb1 : Valued.v b ≤ 1
        · exact ⟨0, by simpa using hb1⟩
        · have hb0 : Valued.v b ≠ 0 := fun h0 ↦ hb1 (by simp [h0])
          refine ⟨(WithZero.log (Valued.v b)).toNat, ?_⟩
          rw [map_mul, ← zpow_natCast, v_uniformizer_zpow, ← WithZero.exp_log hb0, ← WithZero.exp_add]
          exact WithZero.exp_le_exp.mpr (by dsimp; omega)
      obtain ⟨m, hm_le⟩ := hm_ex
      let b₀ : New.LocInt 𝔭 := ⟨_, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mpr hm_le⟩
      have hcomm : (TauCeti.diagGL ![New.uniformizer 𝔭, 1]) ^ (m : ℤ) * Matrix.GeneralLinearGroup.upperRightHom b =
          (TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom 1, 1] *
            Matrix.GeneralLinearGroup.upperRightHom (b₀ : New.LocField 𝔭)) *
          (TauCeti.diagGL ![New.uniformizer 𝔭, 1]) ^ (m : ℤ) := by
        rw [diagGL_fst_zpow]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, b₀]
      have heq : c₀ ^ (m : ℤ) * L (rSub (Matrix.GeneralLinearGroup.upperRightHom b) v) = c₀ ^ (m : ℤ) * L v := by
        calc c₀ ^ (m : ℤ) * L (rSub (Matrix.GeneralLinearGroup.upperRightHom b) v)
            = L (rSub ((TauCeti.diagGL ![New.uniformizer 𝔭, 1]) ^ (m : ℤ) *
                Matrix.GeneralLinearGroup.upperRightHom b) v) := by rw [rSub_mul, hL_unif_zpow (m : ℤ)]
          _ = L (rSub ((TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom 1, 1] *
                Matrix.GeneralLinearGroup.upperRightHom (b₀ : New.LocField 𝔭)) *
                (TauCeti.diagGL ![New.uniformizer 𝔭, 1]) ^ (m : ℤ)) v) := by rw [hcomm]
          _ = c₀ ^ (m : ℤ) * L v := by rw [rSub_mul, hL_B1 1 b₀, hL_unif_zpow (m : ℤ)]
      exact mul_left_cancel₀ (zpow_ne_zero (m : ℤ) hc₀_ne) heq
    intro a d b v g
    have hdiag : Matrix.GeneralLinearGroup.scalar (Fin 2) d * TauCeti.diagGL ![a * d⁻¹, 1] =
        TauCeti.diagGL ![a, d] := by
      apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two]
      rw [mul_left_comm (d : New.LocField 𝔭), mul_inv_cancel₀ (Units.ne_zero d), mul_one]
    have hg_eq : g = Matrix.GeneralLinearGroup.scalar (Fin 2) d *
        (TauCeti.diagGL ![a * d⁻¹, 1] * Matrix.GeneralLinearGroup.upperRightHom b) := by
      rw [← mul_assoc, hdiag]
    have hstep1 : rSub g v = (localCentralChar ψ 𝔭 d : ℂ) •
        rSub (TauCeti.diagGL ![a * d⁻¹, 1] * Matrix.GeneralLinearGroup.upperRightHom b) v :=
      Subtype.ext <| by
        rw [hg_eq, rSub_mul]
        dsimp only [rSub]
        exact rightTranslate_singlePlace_scalar_localSubrep 𝔭 hf (rSub _ v).2 d
    change L (rSub g v) = _
    rw [hstep1, L.map_smul, smul_eq_mul, rSub_mul, hL_diag1 (a * d⁻¹), hL_ur b v]
    have hchar : (localCentralChar ψ 𝔭 d : ℂ) * (μ₁ (a * d⁻¹) : ℂ) = (μ₁ a : ℂ) * (μ₂ d : ℂ) := by
      simp only [μ₂, MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]; ring
    rw [← mul_assoc, ← mul_assoc, hchar, mul_assoc]

/-- Lifting the `B`-eigenfunctional `L` to a nonzero `GL₂(F_𝔭)`-equivariant map
`Φ : localSubrep 𝔭 f →ₗ[ℂ] LocalPrincipalSeries 𝔭 μ₁ μ₂`. -/
theorem exists_nonzero_equivariant_map_to_localPrincipalSeries
    {k : ℤ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {α : ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (hU : heckeU k 𝔫 (primeIdeal0 𝔭) f =
      ((α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) • f) :
    let μ₁ := unramifiedLocChar 𝔭 α
    let μ₂ := localCentralChar ψ 𝔭 * μ₁⁻¹
    ∃ Φ : localSubrep 𝔭 f →ₗ[ℂ] LocalPrincipalSeries 𝔭 μ₁ μ₂, Φ ≠ 0 ∧
      ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (v : localSubrep 𝔭 f),
        (Φ ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1,
          rightTranslate_mem_localSubrep 𝔭 f g v.2⟩).1 = fun x ↦ (Φ v).1 (x * g) := by
  let μ₁ := unramifiedLocChar 𝔭 α; let μ₂ := localCentralChar ψ 𝔭 * μ₁⁻¹
  obtain ⟨L, hL0, hLB⟩ := exists_borel_eigenfunctional_localSubrep hk h𝔭 hf hf0 heig hU
  have hmem : ∀ v : localSubrep 𝔭 f,
      (fun x : GL (Fin 2) (New.LocField 𝔭) ↦ L (rSub x v)) ∈ LocalPrincipalSeries 𝔭 μ₁ μ₂ := fun v ↦ by
    obtain ⟨m, -, hfix⟩ := exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) v.2
    refine ⟨⟨localPrincipalCong 𝔭 m, isOpen_localPrincipalCong 𝔭 m, fun u hu g ↦ ?_⟩,
      fun a d b g ↦ by dsimp only; rw [rSub_mul]; exact hLB a d b (rSub g v)⟩
    exact congrArg L (Subtype.ext (by dsimp only; rw [map_mul, ← rightTranslate_comp, hfix u hu]))
  let Φ : localSubrep 𝔭 f →ₗ[ℂ] LocalPrincipalSeries 𝔭 μ₁ μ₂ :=
    { toFun := fun v ↦ ⟨_, hmem v⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun x ↦ by
        have hsum : rSub x (u + v) = rSub x u + rSub x v :=
          Subtype.ext (by change rightTranslate _ (u.1 + v.1) = _; rw [map_add]; rfl)
        change L (rSub x (u + v)) = L (rSub x u) + L (rSub x v); rw [hsum, L.map_add]
      map_smul' := fun c v ↦ Subtype.ext <| funext fun x ↦ by
        have hsm : rSub x (c • v) = c • rSub x v :=
          Subtype.ext (by change rightTranslate _ (c • v.1) = _; rw [map_smul]; rfl)
        change L (rSub x (c • v)) = c * L (rSub x v); rw [hsm, L.map_smul, smul_eq_mul] }
  refine ⟨Φ, ?_, fun g v ↦ funext fun x ↦ ?_⟩
  · intro hΦ0; apply hL0; ext v
    simpa [Φ, rSub_one] using congrArg (fun φ : LocalPrincipalSeries 𝔭 μ₁ μ₂ ↦ φ.1 1) (LinearMap.congr_fun hΦ0 v)
  · change L (rSub x (rSub g v)) = L (rSub (x * g) v); rw [rSub_mul]


end Lib.HilbertModularForms
