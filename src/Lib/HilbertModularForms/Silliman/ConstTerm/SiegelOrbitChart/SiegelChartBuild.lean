module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelChartComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.AugBaseCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartNoether
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartBuildAux
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.GammaCoreIdeal
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.NormProductForms
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartSurj
import Lib.HilbertModularForms.Silliman.Rationality.ComplexGAGAEngine
import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.Rationality.HolomorphicRootBranches
import Mathlib.Tactic.ByContra
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Abstract Assembly of `SiegelChartComplexData` on `Γ_stab` (`SiegelChartBuild`)

`exists_siegelChartComplexData_abstract`: combines `ratioStabilizer`, `NormProductForms`,
`exists_point_surj_poly`, `exists_noetherB_immersion_poly`, and `exists_orbit_refinement_poly`
to build `SiegelChartComplexData Γ_stab B_ℂ` together with cleared-denominator `q`-expansion
compatibility and `Γ_stab`-invariance of `S.η`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric MvPolynomial NumberField NumberField.InfinitePlace Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ChartBuild

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Abstract construction of `SiegelChartComplexData Γ_stab B_ℂ` for `Γ_stab = ratioStabilizer`
inside `GammaPrincipal P 1 c_star`, plus cleared-denominator `q`-expansion compatibility and
`Γ_stab`-invariance of `S.η`. -/
theorem exists_siegelChartComplexData_abstract (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (abc : AugBaseCoords P c_star M_core)
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (hqExpB_inj : Function.Injective qExpB)
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    (nb : NoetherBData P B_ℂ qExpB tb)
    {ι_b : Type} [Fintype ι_b] (b_den : ι_b → B_ℂ) (hb_den_ne : ∀ fg, b_den fg ≠ 0)
    (hsep_G1 : ∀ τ₁ τ₂ (hτ₁ : tb.Δ₀_Fn τ₁ ≠ 0) (hτ₂ : tb.Δ₀_Fn τ₂ ≠ 0),
      (∀ fg, tb.η₀ τ₁ hτ₁ (b_den fg) ≠ 0) → tb.η₀ τ₁ hτ₁ = tb.η₀ τ₂ hτ₂ →
      ∃ γ ∈ GammaPrincipal P 1 c_star, γ • τ₁ = τ₂) :
    ∃ (Γ_stab : Subgroup (GL (Fin 2) F)) (S : SiegelChartComplexData (F := F) Γ_stab B_ℂ),
      GammaPrincipal P M_core c_star ≤ Γ_stab ∧
      Γ_stab ≤ GammaPrincipal P 1 c_star ∧
      (∀ b : B_ℂ, ∃ (N_b D_b : FormalQSeries F M ℂ) (fN_b fD_b : HilbertHalfSpace F → ℂ),
        D_b ≠ 0 ∧ IsConvergentQSeries N_b fN_b ∧ IsConvergentQSeries D_b fD_b ∧
        D_b * qExpB b = N_b ∧ ∀ z, S.Δ z ≠ 0 → fN_b z = fD_b z * S.η z b) ∧
      (∀ γ ∈ Γ_stab, ∀ z, S.Δ z ≠ 0 → S.Δ (γ • z) ≠ 0 ∧ S.η (γ • z) = S.η z) := by
  classical
  let g := Fintype.card (InfinitePlace F)
  let e_g : Fin g ≃ Fin (Module.finrank ℚ F) := finCongr card_infinitePlace_eq_finrank_q
  let G₁ := GammaPrincipal P 1 c_star
  let Γ_core := GammaPrincipal P M_core c_star
  have hG₁_pos : G₁ ≤ GL2Plus F := inf_le_left
  have hcore_G₁ : Γ_core ≤ G₁ := gammaPrincipal_le_one P M_core c_star
  have hnorm_G₁ : ∀ a ∈ G₁, ∀ γ ∈ Γ_core, a * γ * a⁻¹ ∈ Γ_core :=
    fun _ ha _ hγ ↦ conj_mem_gammaPrincipal P M_core c_star ha hγ
  have _ : (Γ_core.subgroupOf G₁).FiniteIndex := finiteIndex_gammaPrincipal_in_one P M_core c_star
  let w_tb : ℕ := 4 * tb.w₁
  have hw_tb : 0 < w_tb := Nat.mul_pos (by decide) tb.hw₁
  let Δ₀_f : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
  have hΔ₀_f_ne : Δ₀_f ≠ 0 := fun h0 ↦ tb.hΔ₀_ne (congrArg Subtype.val h0)
  let N'_f (k : Fin tb.N_gen) : HolomorphicHalfSpaceRing F := ⟨tb.N'_Fn k, (tb.hN'_mod k).1⟩
  let N₀_f (k : Fin g) : HolomorphicHalfSpaceRing F := ⟨nb.N₀_Fn (e_g k), (nb.hN₀_mod (e_g k)).1⟩
  let Γ_stab := ratioStabilizer G₁ hG₁_pos (w_tb : ℤ) N'_f Δ₀_f hΔ₀_f_ne
  have hcore_stab : Γ_core ≤ Γ_stab :=
    le_ratioStabilizer hcore_G₁ (fun k ↦ cmf_to_submod (tb.hN'_mod k)) (cmf_to_submod tb.hΔ₀_mod)
  have hstab_G₁ : Γ_stab ≤ G₁ := ratioStabilizer_le
  have hstab_pos : Γ_stab ≤ GL2Plus F := hstab_G₁.trans hG₁_pos
  have hnorm_stab : ∀ a ∈ Γ_stab, ∀ γ ∈ Γ_core, a * γ * a⁻¹ ∈ Γ_core :=
    fun a ha γ hγ ↦ hnorm_G₁ a (hstab_G₁ ha) γ hγ
  have _ : (Γ_core.subgroupOf Γ_stab).Normal := subgroupOf_normal_of_conj hnorm_stab
  have _ : Finite (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) :=
    finite_quotient_of_le_finiteIndex hstab_G₁
  let w₀ : ℕ := normalCoreNormWeight Γ_stab Γ_core w_tb
  have hw₀ : 0 < w₀ := normalCoreNormWeight_pos hw_tb
  let Δ : HilbertHalfSpace F → ℂ := normalCoreNormDelta Γ_stab Γ_core w_tb tb.Δ₀_Fn
  have hΔ_mod : ClassicalModularForm Γ_stab (w₀ : ℤ) Δ :=
    classicalModularForm_normalCoreNormDelta hstab_pos hnorm_stab tb.hΔ₀_mod
  have hΔ_imp {z} (hz : Δ z ≠ 0) : tb.Δ₀_Fn z ≠ 0 :=
    normalCoreNormDelta_ne_zero_imp Γ_stab Γ_core hz
  have hΔ_ne : Δ ≠ 0 := by
    let _ : Fintype (Γ_stab ⧸ Γ_core.subgroupOf Γ_stab) := Fintype.ofFinite _
    exact (isHolomorphic_prod_ne_zero Finset.univ
      (fun q ↦ slash (w_tb : ℤ) (normCosetRep q) tb.Δ₀_Fn)
      (fun q _ ↦ tb.hΔ₀_mod.1.slash (w_tb : ℤ) (hstab_pos (normCosetRep_mem q)))
      (fun q _ ↦ slash_ne_zero (w_tb : ℤ) (hstab_pos (normCosetRep_mem q)) tb.hΔ₀_ne)).2
  let N (i : Fin (Module.finrank ℚ F)) : HilbertHalfSpace F → ℂ :=
    normalCoreNormNum Γ_stab Γ_core w_tb tb.Δ₀_Fn (nb.N₀_Fn i)
  have hN_mod (i) : ClassicalModularForm Γ_stab (w₀ : ℤ) (N i) :=
    classicalModularForm_normalCoreNormNum hstab_pos hnorm_stab tb.hΔ₀_mod tb.hΔ₀_ne
      (nb.hN₀_mod i) (fun γ hγ τ ↦ ratio_inv_of_noether_coord tb nb (hstab_pos hγ) hγ.2 i τ)
  have hN_div {z} (hz : Δ z ≠ 0) (i) : N i z / Δ z = nb.N₀_Fn i z / tb.Δ₀_Fn z :=
    normalCoreNormNum_div_delta Γ_stab Γ_core w_tb tb.Δ₀_Fn (nb.N₀_Fn i) hz
  obtain ⟨M_cong, hM_cong⟩ := exists_principalLevel_le_gammaPrincipal P M_core c_star
  obtain ⟨τ_base, hτ_base⟩ : ∃ τ, tb.Δ₀_Fn τ ≠ 0 := by by_contra! hall; exact tb.hΔ₀_ne (funext hall)
  let η (z : HilbertHalfSpace F) : B_ℂ →ₐ[ℂ] ℂ :=
    if hz : tb.Δ₀_Fn z ≠ 0 then tb.η₀ z hz else tb.η₀ τ_base hτ_base
  have hη_of_Δ {z} (hz : Δ z ≠ 0) : η z = tb.η₀ z (hΔ_imp hz) := dite_eq_left (hΔ_imp hz)
  have hη_hol (b : B_ℂ) : DifferentiableOn ℂ
      (fun x : InfinitePlace F → ℂ ↦ η (fun v ↦ UpperHalfPlane.ofComplex (x v)) b)
      {x ∈ halfSpaceSet F | Δ (fun v ↦ UpperHalfPlane.ofComplex (x v)) ≠ 0} := by
    obtain ⟨Q, -, hQev⟩ := tb.hη₀_poly b
    let U_Δ := {x ∈ halfSpaceSet F | Δ (fun v ↦ UpperHalfPlane.ofComplex (x v)) ≠ 0}
    let rat : (InfinitePlace F → ℂ) → (Fin tb.N_gen → ℂ) := fun x k ↦
      tb.N'_Fn k (fun v ↦ UpperHalfPlane.ofComplex (x v)) /
        tb.Δ₀_Fn (fun v ↦ UpperHalfPlane.ofComplex (x v))
    have hrat_diff : DifferentiableOn ℂ rat U_Δ := fun x hx ↦
      DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun k ↦
        (((tb.hN'_mod k).1.analyticAt_of_finiteDimensional (isOpen_halfSpaceSet.mem_nhds hx.1)).div
          (tb.hΔ₀_mod.1.analyticAt_of_finiteDimensional (isOpen_halfSpaceSet.mem_nhds hx.1))
          (hΔ_imp hx.2)).differentiableAt)
    have hQ_diff : Differentiable ℂ (fun y : Fin tb.N_gen → ℂ ↦ MvPolynomial.eval y Q) :=
      (mvPoly_eval_contDiff Q).differentiable (by decide)
    refine (hQ_diff.differentiableOn.comp hrat_diff (fun _ _ ↦ Set.mem_univ _)).congr fun x hx ↦ ?_
    rw [hη_of_Δ hx.2, hQev _ (hΔ_imp hx.2)]; rfl
  -- Four bad-locus polynomials on `ℂ[T₁..T_g]`.
  have hΔ_core : (⟨Δ, hΔ_mod.1⟩ : HolomorphicHalfSpaceRing F) ∈
      classicalSubgroupSubmodule Γ_core (w₀ : ℤ) :=
    mem_classicalSubgroupSubmodule_iff.mpr
      (classicalSubgroupForms_anti hcore_stab (w₀ : ℤ)
        (mem_classicalSubgroupSubmodule_iff.mp (cmf_to_submod hΔ_mod)))
  obtain ⟨G_sec, hG_sec, hsec_pt⟩ := exists_point_surj_poly abc hqExpB_inj hqExpB_alg tb nb
    hw₀ ⟨Δ, hΔ_mod.1⟩ hΔ_core (fun h0 ↦ hΔ_ne (congrArg Subtype.val h0)) (fun _ hz ↦ hΔ_imp hz)
  obtain ⟨G_imm, hG_imm, himm⟩ := exists_noetherB_immersion_poly hF hqExpB_inj hqExpB_alg tb nb
  let _ : Algebra (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ := nb.ι_poly.toRingHom.toAlgebra
  have _ : Module.Finite (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ := nb.hfin_poly
  obtain ⟨c_bden, G_bden, hG_bden, hb_den_mul⟩ :=
    exists_mul_eq_algMap_of_isIntegral
      (Algebra.IsIntegral.of_finite (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ)
      (Finset.prod_ne_zero_iff.mpr fun fg _ ↦ hb_den_ne fg)
  obtain ⟨B_orb, hB_orb, horb⟩ := exists_orbit_refinement_poly
    (hasSubpolyGrowth_gammaPrincipal P M_core c_star) hG₁_pos hcore_G₁ hnorm_G₁ hw_tb
    N'_f (fun k ↦ cmf_to_submod (tb.hN'_mod k)) (cmf_to_submod tb.hΔ₀_mod) hΔ₀_f_ne
    N₀_f (fun k ↦ cmf_to_submod (nb.hN₀_mod (e_g k)))
  let G_orb : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ := MvPolynomial.rename e_g B_orb
  have hG_orb : G_orb ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective e_g e_g.injective)).mpr hB_orb
  let G₀ := G_sec * G_imm * G_bden * G_orb
  have hG₀_ne : G₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hG_sec hG_imm) hG_bden) hG_orb
  have hsplit_G₀ {t} (ht : MvPolynomial.eval t G₀ ≠ 0) :
      MvPolynomial.eval t G_sec ≠ 0 ∧ MvPolynomial.eval t G_imm ≠ 0 ∧
      MvPolynomial.eval t G_bden ≠ 0 ∧ MvPolynomial.eval t G_orb ≠ 0 := by
    dsimp only [G₀] at ht; simp only [map_mul, mul_ne_zero_iff] at ht
    exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
  let S : SiegelChartComplexData (F := F) Γ_stab B_ℂ :=
    { hΓ_pos := hstab_pos
      M_cong := M_cong
      hcong_le := fun γ hpos hlev ↦ hcore_stab (hM_cong γ hpos hlev)
      w₀ := w₀
      hw₀ := hw₀
      Δ := Δ
      hΔ := hΔ_mod
      N := N
      hN := hN_mod
      ι_poly := nb.ι_poly
      hι_inj := nb.hι_inj
      hfin_poly := nb.hfin_poly
      η := η
      hη_hol := hη_hol
      hη_coord := fun z hz i ↦ by
        rw [hη_of_Δ hz, nb.hη₀_coord z (hΔ_imp hz) i, hN_div hz i]
      G₀ := G₀
      hG₀_ne := hG₀_ne
      hsection := fun t ht p hp ↦ by
        obtain ⟨ht_sec, ht_imm, -, -⟩ := hsplit_G₀ ht
        obtain ⟨τ₀, hΔτ₀, hητ₀⟩ := hsec_pt t ht_sec p hp
        have hΔ₀τ₀ : tb.Δ₀_Fn τ₀ ≠ 0 := hΔ_imp hΔτ₀
        have ht₀_eq : (fun i ↦ nb.N₀_Fn i τ₀ / tb.Δ₀_Fn τ₀) = t := funext fun i ↦ by
          rw [← nb.hη₀_coord τ₀ hΔ₀τ₀ i, hητ₀, hp (MvPolynomial.X i), MvPolynomial.eval_X]
        have himm₀ := himm τ₀ hΔ₀τ₀ (by rwa [ht₀_eq])
        let U_Δf : Set (Fin g → ℂ) := halfSpaceFinSet F ∩ {z | Δ (halfSpaceOfFin z) ≠ 0}
        have hU_Δf : IsOpen U_Δf :=
          ((continuous_of_holomorphicHalfSpaceRing ⟨Δ, hΔ_mod.1⟩).comp_continuousOn
            continuousOn_halfSpaceOfFin).isOpen_inter_preimage isOpen_halfSpaceFinSet isOpen_ne
        let tFin (z : Fin g → ℂ) (k : Fin g) : ℂ :=
          nb.N₀_Fn (e_g k) (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)
        let t_g : Fin g → ℂ := fun k ↦ t (e_g k)
        obtain ⟨W, hW_nhds, τ', hτ'_0, hτ'_diff, hτ'_prop⟩ :=
          exists_local_holomorphic_inverse_sheets (e := 1) hU_Δf tFin t_g
            (fun _ ↦ finOfHalfSpace τ₀)
            (fun _ ↦ ⟨finOfHalfSpace_mem τ₀, by simpa [halfSpaceOfFin_finOfHalfSpace] using hΔτ₀⟩)
            (fun _ ↦ funext fun k ↦ by
              simp only [tFin, t_g, halfSpaceOfFin_finOfHalfSpace]
              exact congrFun ht₀_eq (e_g k))
            (fun _ ↦ himm₀.1) (fun _ ↦ himm₀.2)
        let L_in : (Fin (Module.finrank ℚ F) → ℂ) →L[ℂ] (Fin g → ℂ) :=
          ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℂ) (e_g k)
        let L_out : (Fin g → ℂ) →L[ℂ] (InfinitePlace F → ℂ) :=
          ContinuousLinearMap.pi fun v ↦
            ContinuousLinearMap.proj (R := ℂ) (Fintype.equivFin (InfinitePlace F) v)
        have hW_pre : L_in ⁻¹' W ∈ 𝓝 t := L_in.continuous.continuousAt.preimage_mem_nhds hW_nhds
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW_pre
        let s : (Fin (Module.finrank ℚ F) → ℂ) → (InfinitePlace F → ℂ) :=
          fun w ↦ L_out (τ' (L_in w) 0)
        have hs_hs (w) : (fun v ↦ UpperHalfPlane.ofComplex (s w v)) = halfSpaceOfFin (τ' (L_in w) 0) :=
          rfl
        refine ⟨ε, s, hε,
          L_out.differentiable.differentiableOn.comp
            ((hτ'_diff 0).comp L_in.differentiable.differentiableOn fun w hw ↦ hball hw)
            (fun _ _ ↦ Set.mem_univ _),
          fun w hw v ↦ (hτ'_prop 0 (L_in w) (hball hw)).1.1 (Fintype.equivFin (InfinitePlace F) v),
          fun w hw ↦ by rw [hs_hs w]; exact (hτ'_prop 0 (L_in w) (hball hw)).1.2,
          fun w hw i ↦ by
            rw [hs_hs w, hN_div (hτ'_prop 0 (L_in w) (hball hw)).1.2 i]
            have hk := congrFun (hτ'_prop 0 (L_in w) (hball hw)).2 (e_g.symm i)
            simpa [tFin, L_in] using hk,
          by rw [hs_hs t, show L_in t = t_g from rfl, hτ'_0 0, halfSpaceOfFin_finOfHalfSpace,
               hη_of_Δ hΔτ₀, hητ₀]⟩
      hsep := fun z₁ z₂ hΔ₁ hΔ₂ hG₁ hη_eq ↦ by
        have h₁ : tb.Δ₀_Fn z₁ ≠ 0 := hΔ_imp hΔ₁
        have h₂ : tb.Δ₀_Fn z₂ ≠ 0 := hΔ_imp hΔ₂
        have hrat₁ : (fun i ↦ N i z₁ / Δ z₁) = fun i ↦ nb.N₀_Fn i z₁ / tb.Δ₀_Fn z₁ :=
          funext (hN_div hΔ₁)
        rw [hrat₁] at hG₁
        obtain ⟨-, -, hGb, hGo⟩ := hsplit_G₀ hG₁
        have hη₀_eq : tb.η₀ z₁ h₁ = tb.η₀ z₂ h₂ := by
          rwa [← hη_of_Δ hΔ₁, ← hη_of_Δ hΔ₂]
        have hb₁ (fg : ι_b) : tb.η₀ z₁ h₁ (b_den fg) ≠ 0 := fun h0 ↦ hGb <| by
          have hm : tb.η₀ z₁ h₁ ((∏ fg, b_den fg) * c_bden) = 0 := by
            rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ fg) h0, zero_mul]
          rw [hb_den_mul] at hm
          have hc : (tb.η₀ z₁ h₁).comp nb.ι_poly =
              MvPolynomial.aeval (fun i ↦ nb.N₀_Fn i z₁ / tb.Δ₀_Fn z₁) :=
            MvPolynomial.algHom_ext fun i ↦ by simpa [MvPolynomial.aeval_X] using nb.hη₀_coord z₁ h₁ i
          exact (AlgHom.congr_fun hc G_bden).symm.trans hm
        have hGo' : MvPolynomial.eval (fun k ↦ (N₀_f k).1 z₁ / Δ₀_f.1 z₁) B_orb ≠ 0 := by
          dsimp only [G_orb] at hGo; rw [MvPolynomial.eval_rename] at hGo; exact hGo
        exact horb z₁ z₂ h₁ h₂ hGo'
          (fun k ↦ by
            have hk := AlgHom.congr_fun hη₀_eq (tb.x_gen k)
            rwa [tb.hη₀_gen z₁ h₁ k, tb.hη₀_gen z₂ h₂ k] at hk)
          (hsep_G1 z₁ z₂ h₁ h₂ hb₁ hη₀_eq) }
  refine ⟨Γ_stab, S, hcore_stab, hstab_G₁, fun b ↦ ?_, fun γ hγ z hz ↦ ?_⟩
  · obtain ⟨Nb, Db, fNb, fDb, hDb, hcN, hcD, hq, hfn⟩ := tb.hqExp_cleared b
    exact ⟨Nb, Db, fNb, fDb, hDb, hcN, hcD, hq, fun z hz ↦ by
      change fNb z = fDb z * η z b; rw [hη_of_Δ hz]; exact hfn z (hΔ_imp hz)⟩
  · change Δ z ≠ 0 at hz
    have hsl : automorphyFactor (w₀ : ℤ) γ z * Δ (γ • z) = Δ z :=
      congrFun (hΔ_mod.2.1 γ hγ) z
    have hγz : Δ (γ • z) ≠ 0 := fun h0 ↦ hz (by rw [← hsl, h0, mul_zero])
    refine ⟨hγz, ?_⟩
    change η (γ • z) = η z
    rw [hη_of_Δ hγz, hη_of_Δ hz]
    exact eta0_eq_of_gen_eq tb (hΔ_imp hγz) (hΔ_imp hz) fun k ↦
      (div_eq_div_iff (hΔ_imp hγz) (hΔ_imp hz)).mpr (hγ.2.apply_smul k z)

end ChartBuild

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
