module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMExactStabBwd
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMExactStabFwd
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabArithAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabTwoAdic
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenAbSep
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabCusp
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Direct Cusp-Stabilizer Splitting for `yOrbUnr` (`SplitStabArithmetic`)

Under `hsqf : PrimeToPSquarefreeProp F p 𝔫`, proves `split_upper_tri_mem_stab`: for any
`pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ` and any upper-triangular `γ ∈ pkg.Γ_stab`
(`γ 1 0 = 0`), there exists `v : (𝓞 F)ˣ` with `γ 0 0 / γ 1 1 = (v : F) ^ 2` such that the diagonal
matrix `diagGLF v v⁻¹` lies in `pkg.Γ_stab` (shift `s = 0` at every `p`-unramified cusp `g_q`).
-/

@[expose] public section

noncomputable section

open CategoryTheory FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum IsLocalRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section SplitArith

variable {F : Type} [Field F] [NumberField F]

/-- **Direct Cusp-Stabilizer Splitting Theorem**: under `hsqf : PrimeToPSquarefreeProp F p 𝔫`, for
every upper-triangular `γ ∈ pkg.Γ_stab` (`γ 1 0 = 0`), there exists `v : (𝓞 F)ˣ` with
`γ 0 0 / γ 1 1 = (v : F) ^ 2` and `diagGLF v v⁻¹ ∈ pkg.Γ_stab`. -/
theorem split_upper_tri_mem_stab [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ pkg.Γ_stab)
    (hγ10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ∃ v : (𝓞 F)ˣ,
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 =
        (algebraMap (𝓞 F) F v) ^ 2 ∧
      diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹) ∈ pkg.Γ_stab := by
  classical
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have hγ_G1 := pkg.hle_one hγ
  have hpu_0 : IsPUnramCuspMat P p 𝔫 c₀ C.g_q := isPUnramCuspMat_of_cp C.hg_pos C.cp
  obtain ⟨a_u, d_u, hγ00, hγ11⟩ := upper_tri_diag_units hpu_0 hγ_G1 hγ10
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨τ₀, hτ₀, hfix⟩ := pkg.hstab_fwd γ hγ w₀
  have hconj_det (h : GL (Fin 2) F) : ((h * γ * h⁻¹).det : F) = (γ.det : F) := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have hγ_det_ad : (γ.det : F) = algebraMap (𝓞 F) F a_u * algebraMap (𝓞 F) F d_u := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hγ00, hγ10, hγ11, mul_zero, sub_zero]
  have hstep_k (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) :
      let c_k := orbitClass 𝔫 c₀ k.2
      let h_k := orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q
      ∃ r_k : (𝓞 F)ˣ, (γ.det : F) = (algebraMap (𝓞 F) F r_k) ^ 2 ∧
        let β_k' := scalarUnitGL r_k⁻¹ * (h_k * γ * h_k⁻¹)
        β_k' ∈ GammaPrincipal P (rmLevelIdeal (P.t c_k) (U.G.he c_k).1
          (ne_zero_of_isTotallyPositive (U.G.he c_k).2.1)
          (mul_ne_zero (pow_ne_zero (U.G.i c_k) (U.G.hr c_k).pos.ne')
            (mul_ne_zero (mul_ne_zero (U.G.hr c_k).pos.ne' (U.G.hr c_k).pos.ne') one_ne_zero))) c_k ∧
        β_k' ∈ Gamma P 𝔫 c_k := by
    intro c_k h_k
    have hβ_gp : h_k * γ * h_k⁻¹ ∈ GammaPrincipal P 1 c_k := by
      have heq : h_k * γ * h_k⁻¹ =
          orbitElem U.G 𝔫 c₀ k.1 k.2 * (C.g_q * γ * C.g_q⁻¹) * (orbitElem U.G 𝔫 c₀ k.1 k.2)⁻¹ := by
        dsimp only [h_k]; group
      rw [heq]; exact (orbitElem_conj_mem_gammaPrincipal_one_iff U.G 𝔫 c₀ k _).mpr hγ_G1
    have hh_pos : h_k ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ k.1 k.2) C.hg_pos
    have hsm : (h_k * γ * h_k⁻¹) • (h_k • τ₀) = h_k • (γ • τ₀) := by
      simp only [← gl2_mul_smul]; congr 1; group
    obtain ⟨hηk, hmuk⟩ := hfix k
    obtain ⟨r_k, hr_det, -, hgp_k, -, -, hgam_k⟩ :=
      rm_stab_congruences_of_etaU_eq P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
        (by have := U.G.hr3 c_k; omega) (U.G.i c_k) (U.G.X c_k) w₀ hβ_gp
        (not_isAlgebraic_smul w₀ hh_pos hτ₀) (by rw [hsm]; exact hηk)
    exact ⟨r_k, (hconj_det h_k).symm.trans hr_det, hgp_k, hgam_k 𝔫 fun t ↦ by
      rw [hsm]; exact hmuk t⟩
  obtain ⟨s, hs_det, -, -⟩ := hstep_k (1, 1)
  let v : (𝓞 F)ˣ := s⁻¹ * a_u
  have hsd_eq : s⁻¹ * d_u = v⁻¹ := by
    apply Units.ext; apply IsFractionRing.injective (𝓞 F) F
    have hs2 : algebraMap (𝓞 F) F a_u * algebraMap (𝓞 F) F d_u = (algebraMap (𝓞 F) F s) ^ 2 :=
      hγ_det_ad.symm.trans hs_det
    have hss : algebraMap (𝓞 F) F (s⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F s = 1 := by exact_mod_cast Units.inv_mul s
    have hvv : algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F v = 1 := by exact_mod_cast Units.inv_mul v
    have hv_ne : algebraMap (𝓞 F) F v ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr v.ne_zero
    refine mul_right_cancel₀ hv_ne ?_
    rw [hvv]; simp only [v, Units.val_mul, map_mul]
    linear_combination (algebraMap (𝓞 F) F (s⁻¹ : (𝓞 F)ˣ)) ^ 2 * hs2 +
      (algebraMap (𝓞 F) F (s⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F s + 1) * hss
  have hrat : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 =
      (algebraMap (𝓞 F) F v) ^ 2 := by
    rw [hγ00, hγ11]
    have hd_ne : algebraMap (𝓞 F) F d_u ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr d_u.ne_zero
    refine (div_eq_iff hd_ne).mpr ?_
    have h1 : (v ^ 2 * d_u : (𝓞 F)ˣ) = a_u := by
      have hd_eq : d_u = s * v⁻¹ := by rw [← hsd_eq, mul_inv_cancel_left]
      rw [hd_eq, sq, mul_assoc, mul_left_comm v s v⁻¹, mul_inv_cancel, mul_one]
      dsimp only [v]; rw [mul_comm, mul_inv_cancel_left]
    exact_mod_cast (congrArg Units.val h1).symm
  -- 2-adic congruence `v - v⁻¹ ∈ 2 · 1` via conjugation by all `δ ∈ Gamma P 𝔫 c₀`
  let γ₁ := scalarUnitGL s⁻¹ * γ
  have hγ₁00 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F v := by
    change ((scalarUnitGL s⁻¹ : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) 0 0 = _
    simp [scalarUnitGL, scalarGLF_coe, hγ00, v, map_mul]
  have hγ₁10 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    change ((scalarUnitGL s⁻¹ : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) 1 0 = 0
    simp [scalarUnitGL, scalarGLF_coe, hγ10]
  have hγ₁11 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) := by
    change ((scalarUnitGL s⁻¹ : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) 1 1 = _
    simp [scalarUnitGL, scalarGLF_coe, hγ11, ← hsd_eq, map_mul]
  have hβ₁_gp : C.g_q * γ₁ * C.g_q⁻¹ ∈ GammaPrincipal P 1 c₀ := by
    have heq : C.g_q * γ₁ * C.g_q⁻¹ = scalarUnitGL s⁻¹ * (C.g_q * γ * C.g_q⁻¹) := by
      dsimp only [γ₁, scalarUnitGL]; rw [← mul_assoc, ← scalarGLF_mul_comm]; group
    rw [heq]; exact mul_mem (scalarUnitGL_mem_gammaPrincipal_one P c₀ s⁻¹) hγ_G1
  have hv2 : algebraMap (𝓞 F) F v - algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    refine unit_sub_inv_mem_two_of_theta_conj hsqf (U.G.he c₀) hpu_0 hγ₁00 hγ₁10 hγ₁11 hβ₁_gp fun δ hδ ↦ ?_
    let δs : diamondOrbitSubgroup P 𝔫 c₀ := ⟨δ, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hδ⟩
    let gδ : OrbitG0 U.G 𝔫 c₀ := QuotientGroup.mk δs
    have hmk : (QuotientGroup.mk δs : OrbitG0 U.G 𝔫 c₀) = QuotientGroup.mk (orbitG0Rep U.G 𝔫 c₀ gδ) :=
      (mk_orbitG0Rep U.G 𝔫 c₀ gδ).symm
    have hη_δ : (U.G.X c₀).ηU ((δ * (C.g_q * γ * C.g_q⁻¹) * δ⁻¹) • ((δ * C.g_q) • τ₀)) =
        (U.G.X c₀).ηU ((δ * C.g_q) • τ₀) := by
      have h1 := (etaU_and_torsion_eq_of_mk_eq U.G 𝔫 c₀ hmk 1 (C.g_q • (γ • τ₀))).1
      have h2 := (etaU_and_torsion_eq_of_mk_eq U.G 𝔫 c₀ hmk 1 (C.g_q • τ₀)).1
      have h3 := (hfix (gδ, 1)).1
      have hsm1 : (δ * (C.g_q * γ * C.g_q⁻¹) * δ⁻¹) • ((δ * C.g_q) • τ₀) =
          (orbitRep P 𝔫 c₀ 1 * (δs : GL (Fin 2) F)) • (C.g_q • (γ • τ₀)) := by
        simp only [orbitRep_one, one_mul, δs, ← gl2_mul_smul]; congr 1; group
      have hsm2 : (δ * C.g_q) • τ₀ = (orbitRep P 𝔫 c₀ 1 * (δs : GL (Fin 2) F)) • (C.g_q • τ₀) := by
        simp only [orbitRep_one, one_mul, δs, ← gl2_mul_smul]
      have hsm3 (z : HilbertHalfSpace F) : (orbitRep P 𝔫 c₀ 1 * (orbitG0Rep U.G 𝔫 c₀ gδ : GL (Fin 2) F)) • (C.g_q • z) =
          (orbitElem U.G 𝔫 c₀ gδ 1 * C.g_q) • z := by
        rw [← gl2_mul_smul]; rfl
      rw [hsm1, hsm2]
      have heq_c : orbitClass 𝔫 c₀ 1 = c₀ := orbitClass_one 𝔫 c₀
      rw [hsm3 (γ • τ₀)] at h1; rw [hsm3 τ₀] at h2
      have h123 := h1.trans (h3.trans h2.symm)
      exact Eq.rec (motive := fun c _ ↦ (U.G.X c).ηU _ = (U.G.X c).ηU _) h123 heq_c
    have hδ_gp : δ ∈ GammaPrincipal P 1 c₀ := Gamma_le_GammaPrincipal_one P 𝔫 c₀ hδ
    have hM_gp : δ * (C.g_q * γ * C.g_q⁻¹) * δ⁻¹ ∈ GammaPrincipal P 1 c₀ :=
      mul_mem (mul_mem hδ_gp hγ_G1) (Subgroup.inv_mem _ hδ_gp)
    obtain ⟨rδ, hrδ, -, -, htr0, htr1, -⟩ :=
      rm_stab_congruences_of_etaU_eq P c₀ (U.G.he c₀) odd_one (U.G.hr c₀)
        (by have := U.G.hr3 c₀; omega) (U.G.i c₀) (U.G.X c₀) w₀ hM_gp
        (not_isAlgebraic_smul w₀ (mul_mem hδ.1 C.hg_pos) hτ₀) hη_δ
    have hε2 : (algebraMap (𝓞 F) F (rδ⁻¹ * s : (𝓞 F)ˣ)) ^ 2 = 1 := by
      have h1 : (algebraMap (𝓞 F) F s) ^ 2 = (algebraMap (𝓞 F) F rδ) ^ 2 := by
        rw [← hs_det, ← hrδ, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
          hconj_det C.g_q]
      rw [Units.val_mul, map_mul, mul_pow, h1, ← mul_pow, ← map_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, map_one, one_pow]
    have hmat_eq : scalarUnitGL rδ⁻¹ * (δ * (C.g_q * γ * C.g_q⁻¹) * δ⁻¹) =
        scalarUnitGL (rδ⁻¹ * s) * (δ * (C.g_q * γ₁ * C.g_q⁻¹) * δ⁻¹) := by
      have hsc_mul (u₁ u₂ : (𝓞 F)ˣ) : scalarUnitGL (u₁ * u₂) = scalarUnitGL u₁ * scalarUnitGL u₂ := by
        simp [scalarUnitGL, scalarGLF, map_mul]
      have h1 : C.g_q * γ₁ * C.g_q⁻¹ = scalarUnitGL s⁻¹ * (C.g_q * γ * C.g_q⁻¹) := by
        dsimp only [γ₁, scalarUnitGL]; rw [← mul_assoc, ← scalarGLF_mul_comm]; group
      have h2 : δ * (scalarUnitGL s⁻¹ * (C.g_q * γ * C.g_q⁻¹)) * δ⁻¹ =
          scalarUnitGL s⁻¹ * (δ * (C.g_q * γ * C.g_q⁻¹) * δ⁻¹) := by
        dsimp only [scalarUnitGL]; rw [← mul_assoc, ← scalarGLF_mul_comm]; group
      rw [h1, h2, ← mul_assoc (scalarUnitGL (rδ⁻¹ * s)), ← hsc_mul, mul_inv_cancel_right]
    have hprod_eq (i₁ j₁ i₂ j₂ : Fin 2) :
        ((scalarUnitGL rδ⁻¹ * (δ * (C.g_q * γ * C.g_q⁻¹) * δ⁻¹) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i₁ j₁ *
        ((scalarUnitGL rδ⁻¹ * (δ * (C.g_q * γ * C.g_q⁻¹) * δ⁻¹) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i₂ j₂ =
        ((δ * (C.g_q * γ₁ * C.g_q⁻¹) * δ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i₁ j₁ *
        ((δ * (C.g_q * γ₁ * C.g_q⁻¹) * δ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i₂ j₂ := by
      let m₁ := ((δ * (C.g_q * γ₁ * C.g_q⁻¹) * δ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i₁ j₁
      let m₂ := ((δ * (C.g_q * γ₁ * C.g_q⁻¹) * δ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i₂ j₂
      rw [hmat_eq, Units.val_mul, scalarUnitGL, scalarGLF_coe, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      change (algebraMap (𝓞 F) F (rδ⁻¹ * s : (𝓞 F)ˣ) * m₁) * (algebraMap (𝓞 F) F (rδ⁻¹ * s : (𝓞 F)ˣ) * m₂) = m₁ * m₂
      linear_combination m₁ * m₂ * hε2
    exact ⟨fun u₀ hu₀ ↦ by simpa only [← hprod_eq 0 1 1 1] using htr0 u₀ hu₀,
      fun u₁ hu₁ ↦ by simpa only [← hprod_eq 0 0 1 0] using htr1 u₁ hu₁⟩
  -- Assemble `γ_diag = diagGLF v v⁻¹ ∈ pkg.Γ_stab`
  let γ_diag : GL (Fin 2) F :=
    diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)
  have hfactor (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) :
      let c_k := orbitClass 𝔫 c₀ k.2
      let h_k := orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q
      ∃ ε_k : (𝓞 F)ˣ,
        let β_k := h_k * (scalarUnitGL ε_k * γ_diag) * h_k⁻¹
        β_k ∈ GammaPrincipal P 1 c_k ∧
        ∀ τ : HilbertHalfSpace F,
          (U.G.X c_k).ηU (h_k • (γ_diag • τ)) = (U.G.X c_k).ηU (h_k • τ) ∧
          ∀ t : MuTorsIdx P 𝔫 c_k,
            (((U.G.X c_k).u (h_k • (γ_diag • τ))).expMap
                (rmPeriodMap (h_k • (γ_diag • τ)) ![0, muTorsRep t])).left ≫
                ((U.G.X c_k).toFamily ((U.G.X c_k).ηU (h_k • (γ_diag • τ)))).left =
              (((U.G.X c_k).u (h_k • τ)).expMap (rmPeriodMap (h_k • τ) ![0, muTorsRep t])).left ≫
                ((U.G.X c_k).toFamily ((U.G.X c_k).ηU (h_k • τ))).left := by
    intro c_k h_k
    obtain ⟨r_k, hr_det, hgp_k, hgam_k⟩ := hstep_k k
    let ε_k : (𝓞 F)ˣ := r_k⁻¹ * s
    have hε_sq : ε_k ^ 2 = 1 := by
      apply Units.ext; apply IsFractionRing.injective (𝓞 F) F
      rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, Units.val_mul, map_mul, mul_pow,
        ← hs_det, hr_det, ← mul_pow, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_pow]
    have hε_inv : ε_k⁻¹ = ε_k := inv_eq_of_mul_eq_one_right (by rwa [← sq])
    let u_k : (𝓞 F)ˣ := ε_k * v
    have huk_eq : u_k = r_k⁻¹ * a_u := by dsimp only [u_k, ε_k, v]; group
    have huki_eq : u_k⁻¹ = r_k⁻¹ * d_u := by
      rw [show u_k⁻¹ = ε_k⁻¹ * v⁻¹ by simp [u_k, mul_inv_rev, mul_comm], hε_inv, ← hsd_eq]
      dsimp only [ε_k]; group
    let γ_k := scalarUnitGL r_k⁻¹ * γ
    have hγk_conj : h_k * γ_k * h_k⁻¹ = scalarUnitGL r_k⁻¹ * (h_k * γ * h_k⁻¹) := by
      dsimp only [γ_k, scalarUnitGL]; rw [← mul_assoc, ← scalarGLF_mul_comm]; group
    have hγk00 : (γ_k : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F u_k := by
      change ((scalarUnitGL r_k⁻¹ : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) 0 0 = _
      simp [scalarUnitGL, scalarGLF_coe, hγ00, huk_eq, map_mul]
    have hγk10 : (γ_k : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      change ((scalarUnitGL r_k⁻¹ : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) 1 0 = 0
      simp [scalarUnitGL, scalarGLF_coe, hγ10]
    have hγk11 : (γ_k : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F (u_k⁻¹ : (𝓞 F)ˣ) := by
      change ((scalarUnitGL r_k⁻¹ : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) 1 1 = _
      simp [scalarUnitGL, scalarGLF_coe, hγ11, huki_eq, map_mul]
    have hpu_k := isPUnramCuspMat_factor_of_cp C.cp k
    have huk_𝔨 := unit_sub_one_mem_principal_of_conj hpu_k hγk00 (hγk_conj.symm ▸ hgp_k)
    have huk_𝔫 := unit_sub_one_mem_level_of_conj hsqf hpu_k hγk00 hγk10 hγk11 (hγk_conj.symm ▸ hgam_k)
    have huk_2 : algebraMap (𝓞 F) F u_k - algebraMap (𝓞 F) F (u_k⁻¹ : (𝓞 F)ˣ) ∈
        spanSingleton (𝓞 F)⁰ (2 : F) * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hid : algebraMap (𝓞 F) F u_k - algebraMap (𝓞 F) F (u_k⁻¹ : (𝓞 F)ˣ) =
          algebraMap (𝓞 F) F ε_k * (algebraMap (𝓞 F) F v - algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ)) := by
        have h1 : (u_k⁻¹ : (𝓞 F)ˣ) = ε_k * v⁻¹ := by
          rw [show u_k⁻¹ = ε_k⁻¹ * v⁻¹ by simp [u_k, mul_inv_rev, mul_comm], hε_inv]
        rw [h1]; simp only [u_k, Units.val_mul, map_mul]; ring
      rw [hid, ← Algebra.smul_def]
      exact ((spanSingleton (𝓞 F)⁰ (2 : F) * (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).smul_mem (ε_k : 𝓞 F) hv2
    have hD_eq : scalarUnitGL ε_k * γ_diag =
        diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u_k)
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom u_k⁻¹) := by
      apply Units.ext; ext i j
      have h1 : (u_k⁻¹ : (𝓞 F)ˣ) = ε_k * v⁻¹ := by
        rw [show u_k⁻¹ = ε_k⁻¹ * v⁻¹ by simp [u_k, mul_inv_rev, mul_comm], hε_inv]
      change ((scalarUnitGL ε_k : Matrix (Fin 2) (Fin 2) F) * (γ_diag : Matrix (Fin 2) (Fin 2) F)) i j = _
      fin_cases i <;> fin_cases j <;>
        simp [scalarUnitGL, scalarGLF_coe, γ_diag, diagGLF, u_k, h1, map_mul] <;>
        exact Algebra.smul_def _ _
    obtain ⟨hdet_b, hgp_b, hgam_b, hb2, hc2⟩ := conj_diag_mem_rm_stab hpu_k huk_𝔨 huk_𝔫 huk_2
    refine ⟨ε_k, ?_, fun τ ↦ ?_⟩
    · rw [hD_eq]; exact gammaPrincipal_le_one P _ c_k hgp_b
    · have hsm : (h_k * (scalarUnitGL ε_k * γ_diag) * h_k⁻¹) • (h_k • τ) = h_k • (γ_diag • τ) := by
        have h1 : h_k * (scalarUnitGL ε_k * γ_diag) * h_k⁻¹ * h_k = scalarUnitGL ε_k * (h_k * γ_diag) := by
          rw [inv_mul_cancel_right, ← mul_assoc, scalarUnitGL, ← scalarGLF_mul_comm, mul_assoc]
        rw [← gl2_mul_smul, h1, gl2_mul_smul, scalarUnitGL, scalarGLF_smul, gl2_mul_smul]
      have hinv := etaU_and_muLine_eq_of_rm_stab P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
        (U.G.hr3 c_k) (U.G.hpad c_k) (U.G.i c_k) 𝔫 (U.G.isUnit_card_base c_k) (U.G.X c_k)
        hdet_b hgp_b hgam_b hb2 hc2 (h_k • τ)
      rw [← hD_eq, hsm] at hinv; exact hinv
  have hdiag_G1 : γ_diag ∈ (GammaPrincipal P 1 c₀).comap (MulAut.conj C.g_q).toMonoidHom := by
    obtain ⟨ε₁, hgp₁, -⟩ := hfactor (1, 1)
    let h₁ := orbitElem U.G 𝔫 c₀ 1 1 * C.g_q
    have h1 : h₁ * γ_diag * h₁⁻¹ = scalarUnitGL ε₁⁻¹ * (h₁ * (scalarUnitGL ε₁ * γ_diag) * h₁⁻¹) := by
      have hc : h₁ * (scalarUnitGL ε₁ * γ_diag) * h₁⁻¹ = scalarUnitGL ε₁ * (h₁ * γ_diag * h₁⁻¹) := by
        rw [← mul_assoc, scalarUnitGL, ← scalarGLF_mul_comm]; group
      rw [hc, ← mul_assoc, show scalarUnitGL ε₁⁻¹ * scalarUnitGL ε₁ = 1 by
        simp [scalarUnitGL, scalarGLF], one_mul]
    have hgp₁' : h₁ * γ_diag * h₁⁻¹ ∈ GammaPrincipal P 1 (orbitClass 𝔫 c₀ 1) :=
      h1 ▸ mul_mem (scalarUnitGL_mem_gammaPrincipal_one P _ ε₁⁻¹) hgp₁
    change C.g_q * γ_diag * C.g_q⁻¹ ∈ GammaPrincipal P 1 c₀
    rw [← orbitElem_conj_mem_gammaPrincipal_one_iff U.G 𝔫 c₀ (1, 1)]
    simpa only [h₁, mul_inv_rev, mul_assoc] using hgp₁'
  exact ⟨v, hrat, pkg.hstab_bwd γ_diag hdiag_G1 fun τ k ↦ (hfactor k).choose_spec.2 τ⟩

end SplitArith

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
