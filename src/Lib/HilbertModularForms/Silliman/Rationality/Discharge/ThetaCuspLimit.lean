module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GlobalSubspaceBase
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ModularCuspLimit
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspCompact
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ModSubspaceInvariance
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QSeriesBridge
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspSupport
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.SiegelSubgroupHelpers
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Aut(ℂ/K_glob)` and `Gal(K_glob/ℚ)` Invariance of `cuspSubspace` (`ThetaCuspLimit`)

1. `cuspSubspace` & `cuspSubspace_le_modSubspace`: preimage of `CuspForms (d_glob * W_tot) (K1 𝔫)`
   inside `ℂ ⊗[K_glob] MFull`.
2. `cuspSubspace_ringEquiv`: transfers cusp vanishing across any `σ_ℂ : ℂ ≃+* ℂ` compatible with
   `σ_gal : Gal(K_glob/ℚ)` via `ModularCuspLimit`, `ThetaCuspCompact`, and `galWℂRingHom`.
3. `cuspSubspace_aut` and `cuspSubspace_gal`: direct specializations for `S3M3InvarianceInput.ofAutStable`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TensorProduct UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspSubspaceInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Preimage of `CuspForms (d_glob * W_tot) (K1 𝔫)` inside `ℂ ⊗[K_glob] MFull`. -/
def cuspSubspace (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (hd : 0 < d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    Submodule ℂ (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  { carrier := {z | ∃ f ∈ CuspForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫),
      ∀ cl, (anFullEquiv hF P 𝔫 hd z cl).1 = component P cl f}
    zero_mem' := ⟨0, Submodule.zero_mem _, fun cl ↦ by simp⟩
    add_mem' := by
      rintro _ _ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
      refine ⟨f₁ + f₂, Submodule.add_mem _ hf₁ hf₂, fun cl ↦ ?_⟩
      simp only [map_add, Pi.add_apply, Submodule.coe_add, h₁, h₂]
    smul_mem' := by
      rintro c _ ⟨f, hf, h⟩
      refine ⟨c • f, Submodule.smul_mem _ c hf, fun cl ↦ ?_⟩
      simp only [map_smul, Pi.smul_apply, Submodule.coe_smul, h] }

lemma cuspSubspace_le_modSubspace (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) :
    cuspSubspace hF P 𝔫 hd ≤ modSubspace hF P 𝔫 hd := by
  rintro z ⟨f, hf, h⟩
  exact ⟨f, CuspForms_le_ModularForms _ _ hf, h⟩

theorem cuspSubspace_ringEquiv (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob)
    {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    (z z' : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob)
    (hz : z ∈ cuspSubspace hF P 𝔫 hd)
    (hz' : ∀ cl : NarrowClassGroup F,
      compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z') =
        galCancelLeft (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) σ_ℂ (resGal P 𝔫 cl σ_gal)
          (σ_ℂ_ιO_ext hcompat)
          (compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z))) :
    z' ∈ cuspSubspace hF P 𝔫 hd := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  have hz_mod : z ∈ modSubspace hF P 𝔫 hd := cuspSubspace_le_modSubspace hF P 𝔫 hd hz
  have hz'_mod : z' ∈ modSubspace hF P 𝔫 hd :=
    modSubspace_ringEquiv hF P 𝔫 hd hcompat z z' hz_mod hz'
  obtain ⟨f, hf_cusp, hf_eq⟩ := hz
  obtain ⟨f', hf'_mod, hf'_eq⟩ := hz'_mod
  let W : ℤ := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
  let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  have hcomp_zero : ∀ cl : NarrowClassGroup F, ∀ δ ∈ GL2Plus F,
      Tendsto (slash W δ (component P cl f')) (atImInfty (F := F)) (𝓝 0) := by
    intro cl δ hδ
    let ep := ep_fn P 𝔫 cl
    let _ := extOAlgebraℂ ep
    let D := D_cl P 𝔫 d_glob cl
    let hD := D_cl_pos P 𝔫 hd cl
    let j0 := augE0Idx hF ep
    let _ := y0CAlgebra ep (W_ℂ ep j0.1)
    let σ_ext := resGal P 𝔫 cl σ_gal
    have hcompat_O : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o) :=
      σ_ℂ_ιO_ext hcompat
    let w := compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z)
    let w' := compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z')
    obtain ⟨m_n, c_n, s_n, hw_eq⟩ := exists_fin_tmul_w P 𝔫 cl w
    have hw'_eq : w' = ∑ i : Fin m_n, σ_ℂ (c_n i) ⊗ₜ[O_ext ep] galLExtSec ep D σ_ext (s_n i) := by
      change compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z') = _
      rw [hz' cl]
      change galCancelLeft (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) σ_ℂ (resGal P 𝔫 cl σ_gal)
        hcompat_O w = _
      rw [hw_eq, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ galCancelLeft_tmul ep D σ_ℂ σ_ext hcompat_O _ _
    have hφ_eq (τ : HilbertHalfSpace F) : component P cl f τ = ∑ i : Fin m_n,
        c_n i * (anFun_ℂ ep hD (extBaseSectionC ep D (s_n i).val)).1 τ := by
      have h1 : component P cl f = (compAnRight hF P 𝔫 hd cl w).1 := by
        rw [← hf_eq cl, anFullEquiv_eq_anCompEquiv_projExt]; rfl
      rw [h1, hw_eq, map_sum]; simp only [Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ congrFun (compAnRight_tmul hF P 𝔫 hd cl (c_n i) (s_n i)) τ
    have hφ'_eq (τ : HilbertHalfSpace F) : component P cl f' τ = ∑ i : Fin m_n,
        σ_ℂ (c_n i) * (anFun_ℂ ep hD (extBaseSectionC ep D (galLExtSec ep D σ_ext (s_n i)).val)).1 τ := by
      have h1 : component P cl f' = (compAnRight hF P 𝔫 hd cl w').1 := by
        rw [← hf'_eq cl, anFullEquiv_eq_anCompEquiv_projExt]; rfl
      rw [h1, hw'_eq, map_sum]; simp only [Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦
        congrFun (compAnRight_tmul hF P 𝔫 hd cl (σ_ℂ (c_n i)) (galLExtSec ep D σ_ext (s_n i))) τ
    have hφ_cusp : ∀ γ ∈ GL2Plus F,
        Tendsto (slash W γ (component P cl f)) (atImInfty (F := F)) (𝓝 0) := fun γ hγ ↦ by
      have heq : slash W γ (component P cl f) = fun τ ↦ f τ (diagEmb γ⁻¹ * componentRep P cl * 1) := by
        ext τ
        have ha := (apply_eq_slash_inv_component P (k := W) hf_cusp.1 (c := cl)
          (inv_mem_GL2Plus hγ) (Subgroup.one_mem _) rfl τ).symm
        simpa [inv_inv] using ha
      rw [heq]; exact hf_cusp.2 _
    obtain ⟨L_φ', hL_φ'⟩ := exists_tendsto_slash_atImInfty_of_modularForms hF P hf'_mod cl hδ
    suffices L_φ' = 0 by rwa [← this]
    by_contra hL_ne
    obtain ⟨M_ray, L_ray, hL_ray_ne, _, hL_ray_all⟩ := exists_finite_cusp_limit_rays_ext hF ep
    obtain ⟨ν, c_ray, hc_ray, hL_ray_ν⟩ := hL_ray_all δ hδ
    let τ_seq (n : ℕ) : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I * (n + 1 : ℝ), by simp; positivity⟩
    have hτ_inf : Tendsto τ_seq atTop (atImInfty (F := F)) := by
      rw [atImInfty, tendsto_comap_iff, Filter.tendsto_pi]
      intro w_pl
      simpa [τ_seq] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have h_ev_nz : ∀ᶠ n : ℕ in atTop,
        slash w0 δ (fun τ ↦ rmExtNullCoords ep τ j0.1) (τ_seq n) ≠ 0 := by
      have h_lim := (hL_ray_ν j0.1).comp hτ_inf
      exact (h_lim.eventually_ne (mul_ne_zero hc_ray (hL_ray_ne ν)))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h_ev_nz
    let τ_sh (n : ℕ) : HilbertHalfSpace F := τ_seq (n + N₀)
    have hτ_sh_inf : Tendsto τ_sh atTop (atImInfty (F := F)) :=
      hτ_inf.comp (tendsto_add_atTop_nat N₀)
    let z_sh (n : ℕ) : InfinitePlace F → ℂ := fun w_pl ↦ ((δ • τ_sh n) w_pl : ℂ)
    have hz_sh (n : ℕ) : z_sh n ∈ V_chart ep j0.1 := by
      refine ⟨fun w_pl ↦ ((δ • τ_sh n) w_pl).im_pos, ?_⟩
      have hτ_of : (fun w_pl ↦ UpperHalfPlane.ofComplex (z_sh n w_pl)) = δ • τ_sh n :=
        funext fun w_pl ↦ UpperHalfPlane.ofComplex_apply_of_im_pos _
      rw [hτ_of]
      have hsl := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
      intro h0
      apply hsl
      change automorphyFactor w0 δ (τ_sh n) * (rmExtNullForm ep j0.1).1 (δ • τ_sh n) = 0
      rw [h0, mul_zero]
    let χ_seq (n : ℕ) : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1) →ₐ[ℂ] ℂ :=
      (openHolEvalAlgHom (hz_sh n)).comp (evChart_ext ep j0)
    have hμ : ∀ a : ExtIndex ep,
        Tendsto (fun n ↦ χ_seq n (extRatioA ep j0 a)) atTop (𝓝 (L_ray ν a / L_ray ν j0.1)) := by
      intro a
      have h_eq (n : ℕ) : χ_seq n (extRatioA ep j0 a) =
          slash w0 δ (fun τ ↦ rmExtNullCoords ep τ a) (τ_sh n) /
            slash w0 δ (fun τ ↦ rmExtNullCoords ep τ j0.1) (τ_sh n) := by
        change (evChart_ext ep j0 (extRatioA ep j0 a)).eval (hz_sh n) = _
        have hτ_of : (fun w_pl ↦ UpperHalfPlane.ofComplex (z_sh n w_pl)) = δ • τ_sh n :=
          funext fun w_pl ↦ UpperHalfPlane.ofComplex_apply_of_im_pos _
        rw [extRatioA_eval ep j0 a (hz_sh n), hτ_of]
        exact (mul_div_mul_left _ _ (automorphyFactor_ne_zero_of_gl w0 δ (τ_sh n))).symm
      have hl : Tendsto (fun n ↦ slash w0 δ (fun τ ↦ rmExtNullCoords ep τ a) (τ_sh n) /
            slash w0 δ (fun τ ↦ rmExtNullCoords ep τ j0.1) (τ_sh n)) atTop
          (𝓝 ((c_ray * L_ray ν a) / (c_ray * L_ray ν j0.1))) :=
        ((hL_ray_ν a).comp hτ_sh_inf).div ((hL_ray_ν j0.1).comp hτ_sh_inf)
          (mul_ne_zero hc_ray (hL_ray_ne ν))
      rw [mul_div_mul_left _ _ hc_ray] at hl
      exact hl.congr fun n ↦ (h_eq n).symm
    obtain ⟨ψ_sub, y', hψ_mono, hy'_tend⟩ :=
      exists_subseq_algHom_tendsto_augE0 hF ep χ_seq (fun a ↦ ⟨_, hμ a⟩)
    let r_sum : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1) :=
      ∑ i : Fin m_n, algebraMap ℂ _ (c_n i) *
        extractRatio_ℂ ep D j0 (extBaseSectionC ep D (s_n i).val)
    let r'_sum : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1) :=
      ∑ i : Fin m_n, algebraMap ℂ _ (σ_ℂ (c_n i)) *
        extractRatio_ℂ ep D j0 (extBaseSectionC ep D (galLExtSec ep D σ_ext (s_n i)).val)
    have hr'_ne : y' r'_sum ≠ 0 := by
      have h_sl_eq (n : ℕ) : slash W δ (component P cl f') (τ_sh n) =
          χ_seq n r'_sum * (slash w0 δ (fun τ ↦ rmExtNullCoords ep τ j0.1) (τ_sh n)) ^ D := by
        have hτ_of : (fun w_pl ↦ UpperHalfPlane.ofComplex (z_sh n w_pl)) = δ • τ_sh n :=
          funext fun w_pl ↦ UpperHalfPlane.ofComplex_apply_of_im_pos _
        have h_alg : χ_seq n r'_sum = ∑ i : Fin m_n, σ_ℂ (c_n i) *
            (evChart_ext ep j0 (extractRatio_ℂ ep D j0
              (extBaseSectionC ep D (galLExtSec ep D σ_ext (s_n i)).val))).eval (hz_sh n) := by
          dsimp only [r'_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, AlgHom.commutes]; rfl
        have hφ_pt : component P cl f' (δ • τ_sh n) =
            χ_seq n r'_sum * ((rmExtNullForm ep j0.1).1 (δ • τ_sh n)) ^ D := by
          rw [hφ'_eq, h_alg, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have ha := anFun_ℂ_eq_chart ep hD
            (extBaseSectionC ep D (galLExtSec ep D σ_ext (s_n i)).val) j0 (hz_sh n)
          rw [hτ_of] at ha; rw [ha]; ring
        have hW_eq : W = (D : ℤ) * w0 := by
          have hdw := D_cl_mul_W0 P 𝔫 d_glob cl
          dsimp only [W, w0, W0_val, D]; exact_mod_cast hdw.symm
        have hpow_sl := congrFun (slash_pow w0 δ (fun τ ↦ rmExtNullCoords ep τ j0.1) D) (τ_sh n)
        rw [← hW_eq] at hpow_sl
        change slash W δ (component P cl f') (τ_sh n) = _
        rw [slash, hφ_pt, ← hpow_sl]
        simp only [slash]; change _ = _ * (automorphyFactor W δ (τ_sh n) *
          (rmExtNullForm ep j0.1).1 (δ • τ_sh n) ^ D); ring
      have h_sub_inf := hτ_sh_inf.comp hψ_mono.tendsto_atTop
      have h1 : Tendsto (fun k ↦ slash W δ (component P cl f') (τ_sh (ψ_sub k))) atTop (𝓝 L_φ') :=
        hL_φ'.comp h_sub_inf
      have h2 : Tendsto (fun k ↦ χ_seq (ψ_sub k) r'_sum *
            (slash w0 δ (fun τ ↦ rmExtNullCoords ep τ j0.1) (τ_sh (ψ_sub k))) ^ D) atTop
          (𝓝 (y' r'_sum * (c_ray * L_ray ν j0.1) ^ D)) :=
        (hy'_tend r'_sum).mul (((hL_ray_ν j0.1).comp h_sub_inf).pow D)
      have heq := tendsto_nhds_unique h1 (h2.congr fun k ↦ (h_sl_eq (ψ_sub k)).symm)
      intro h0; rw [h0, zero_mul] at heq; exact hL_ne heq
    let Φ_σ := galWℂRingHom hF ep σ_ℂ σ_ext hcompat_O
    let y : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1) →ₐ[ℂ] ℂ :=
      { toRingHom := σ_ℂ.symm.toRingHom.comp (y'.toRingHom.comp Φ_σ)
        commutes' c := by
          change σ_ℂ.symm (y' (Φ_σ (algebraMap ℂ _ c))) = c
          rw [galWℂRingHom_algebraMap, y'.commutes]
          change σ_ℂ.symm (σ_ℂ c) = c
          exact σ_ℂ.symm_apply_apply c }
    have hΦ_r : Φ_σ r_sum = r'_sum := by
      dsimp only [r_sum, r'_sum, Φ_σ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, galWℂRingHom_algebraMap, galWℂRingHom_extractRatio hF ep hD]; rfl
    have hy_r : y r_sum ≠ 0 := by
      change σ_ℂ.symm (y' (Φ_σ r_sum)) ≠ 0
      rw [hΦ_r]
      exact fun h0 ↦ hr'_ne (σ_ℂ.symm.injective (h0.trans (map_zero _).symm))
    obtain ⟨s₀', H', hH', hL_supp⟩ := exists_properCoset_rmExtNull_cusp_limit ep hδ
      (L_ev := fun s ↦ c_ray * L_ray ν (Sum.inr (Sum.inl s)))
      (fun s ↦ hL_ray_ν (Sum.inr (Sum.inl s)))
    let e_tw := twistRMLevelEquiv ep σ_ext
    let H : AddSubgroup (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :=
      H'.comap e_tw.toAddMonoidHom
    have hH : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      obtain ⟨x, hx⟩ : ∃ x, x ∉ H' := by
        by_contra h_all; push Not at h_all; exact hH'.ne (eq_top_iff.mpr fun x _ ↦ h_all x)
      apply hx
      have hmem : e_tw.symm x ∈ H := by rw [htop]; trivial
      simpa [H] using hmem
    let s₀ := e_tw.symm s₀'
    have hy_ev : ∀ s, s - s₀ ∉ H → y (extRatioA ep j0 (Sum.inr (Sum.inl s))) = 0 := fun s hs ↦ by
      have hs' : e_tw s - s₀' ∉ H' := fun hm ↦ hs <| by
        change e_tw (s - s₀) ∈ H'; rw [map_sub, show e_tw s₀ = s₀' from e_tw.apply_symm_apply s₀']
        exact hm
      have hL0 : L_ray ν (Sum.inr (Sum.inl (e_tw s))) = 0 :=
        (mul_eq_zero.mp (hL_supp (e_tw s) hs')).resolve_left hc_ray
      have hy'_ev : y' (extRatioA ep j0 (galIndexPerm ep σ_ext (Sum.inr (Sum.inl s)))) = 0 := by
        rw [galIndexPerm_ev_eq_twist]
        have ht1 := hy'_tend (extRatioA ep j0 (Sum.inr (Sum.inl (e_tw s))))
        have ht2 := (hμ (Sum.inr (Sum.inl (e_tw s)))).comp hψ_mono.tendsto_atTop
        have heq := tendsto_nhds_unique ht1 ht2
        rw [hL0, zero_div] at heq; exact heq
      change σ_ℂ.symm (y' (Φ_σ (extRatioA ep j0 (Sum.inr (Sum.inl s))))) = 0
      dsimp only [Φ_σ]
      rw [galWℂRingHom_extRatioA, map_mul, hy'_ev, mul_zero, map_zero]
    exact cusp_contr_of_extractRatio_ne_zero hF P 𝔫 hd cl m_n c_n s_n (component P cl f)
      hφ_eq hφ_cusp y hy_r s₀ H hH hy_ev
  refine ⟨f', ⟨hf'_mod, fun g ↦ ?_⟩, hf'_eq⟩
  have heq : (fun z ↦ f' z g) =
      slash W (componentDecomp P 𝔫 g).2.1⁻¹ (component P (componentDecomp P 𝔫 g).1 f') := by
    ext τ
    exact apply_eq_slash_inv_component P hf'_mod (componentDecomp_spec P 𝔫 g).1
      (componentDecomp_spec P 𝔫 g).2.1 (componentDecomp_spec P 𝔫 g).2.2 τ
  rw [heq]
  exact hcomp_zero (componentDecomp P 𝔫 g).1 (componentDecomp P 𝔫 g).2.1⁻¹
    (inv_mem_GL2Plus (componentDecomp_spec P 𝔫 g).1)

theorem cuspSubspace_aut (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
      z ∈ cuspSubspace hF P 𝔫 hd → autTensorAction σ z ∈ cuspSubspace hF P 𝔫 hd := by
  intro σ z hz; let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  exact cuspSubspace_ringEquiv hF P 𝔫 hd (aut_compat_ιK_glob P 𝔫 σ) z (autTensorAction σ z) hz
    (fun cl ↦ compCancelLeft_autTensorAction P 𝔫 d_glob cl σ z)

theorem cuspSubspace_gal (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫 / ℚ)) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ m : MFull P 𝔫 d_glob,
      (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ cuspSubspace hF P 𝔫 hd →
      (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ cuspSubspace hF P 𝔫 hd := by
  intro m hm; let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  obtain ⟨σ_ℂ, hcompat⟩ := exists_ringEquiv_complex_comp_ιK_glob P 𝔫 σ
  exact cuspSubspace_ringEquiv hF P 𝔫 hd hcompat _ _ hm
    (fun cl ↦ compCancelLeft_galLFull_one_tmul P 𝔫 d_glob cl hcompat m)

end CuspSubspaceInvariance

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
