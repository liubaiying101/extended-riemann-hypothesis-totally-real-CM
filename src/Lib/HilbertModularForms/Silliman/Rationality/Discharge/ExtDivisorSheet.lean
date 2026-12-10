module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDivisorRel
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDivisorSetup
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartNorm
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Integrality
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDensity
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveFormTransfer
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Sheet Lifting for Good `ℂ`-Points on `W_ℂ` (`ExtDivisorSheet`)

Proves `exists_good_section_of_sheetPackage`: on each nonempty chart `W_ℂ ep j.1`, there exists a
nonzero `g_good ∈ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)` such that every `χ : Γ(Y0ℂ, W_ℂ ep j.1) →ₐ[ℂ] ℂ`
with `χ g_good ≠ 0` is evaluation of `evChart_ext ep j` at a point `z_τ ∈ V_chart ep j.1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DivisorSheet

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma homPolyC_ne_zero (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep)
    {Q : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ} (hQ : Q ≠ 0) :
    homPolyC ep j pkg Q ≠ 0 := fun h0 ↦ by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let L := FractionRing (HolomorphicHalfSpaceRing F); let ιH := algebraMap (HolomorphicHalfSpaceRing F) L
  have hQ_ne : MvPolynomial.eval₂ (algebraMap ℂ L) (fun k ↦ ιH (pkg.f_basis k) / ιH pkg.f₀) Q ≠ 0 :=
    fun h ↦ hQ (pkg.hx_indep (h.trans (map_zero _).symm))
  obtain ⟨z₀, hz₀⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j.1).mem_nhds hz₀)
  let G : HolomorphicHalfSpaceRing F := ∑ m ∈ Q.support,
    Q.coeff m • (pkg.f₀ ^ (Q.totalDegree - m.sum fun _ k ↦ k) * ∏ k ∈ m.support, pkg.f_basis k ^ m k)
  have hG_ne : G ≠ 0 := fun hG0 ↦ hQ_ne <| by
    have hL := holHalfSpace_homPoly_frac pkg.f₀ pkg.hf₀_ne pkg.f_basis Q
    change ιH G = _ at hL; rw [hG0, ιH.map_zero] at hL
    exact (mul_eq_zero.mp hL.symm).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ pkg.hf₀_ne))
  obtain ⟨z₁, hz₁_ball, hGf_z₁⟩ := halfSpaceSet_restrict_ne_zero (mul_ne_zero hG_ne pkg.hf₀_ne) hr₀ fun z hz ↦ (hr₀_sub hz).1
  have hz₁ : z₁ ∈ V_chart ep j.1 := hr₀_sub hz₁_ball; let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₁ w)
  have hG_ev : G.1 τ₁ = (rmExtNullForm ep j.1).1 τ₁ ^ Q.totalDegree * (evC_ext ep j.1 (homPolyC ep j pkg Q)).eval hz₁ := by
    rw [homPolyC_eval ep j pkg Q hz₁ (mul_ne_zero_iff.mp hGf_z₁).2, extF0C_eval ep j pkg hz₁, MvPolynomial.eval_eq]
    change halfSpaceEvalAlgHom τ₁ G = _; dsimp only [G]
    rw [map_sum (halfSpaceEvalAlgHom τ₁), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_smul (halfSpaceEvalAlgHom τ₁), map_mul (halfSpaceEvalAlgHom τ₁),
      map_pow (halfSpaceEvalAlgHom τ₁), map_prod (halfSpaceEvalAlgHom τ₁), smul_eq_mul]
    have hp2 : ∏ k ∈ m.support, (halfSpaceEvalAlgHom τ₁) (pkg.f_basis k ^ m k) =
        ∏ k ∈ m.support, (pkg.f_basis k).1 τ₁ ^ m k :=
      Finset.prod_congr rfl fun k _ ↦ map_pow (halfSpaceEvalAlgHom τ₁) _ _
    have hpr : (∏ k ∈ m.support, ((pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁) ^ m k) =
        (∏ k ∈ m.support, (pkg.f_basis k).1 τ₁ ^ m k) / pkg.f₀.1 τ₁ ^ (m.sum fun _ c ↦ c) := by
      rw [Finsupp.sum_of_support_subset _ Finset.Subset.rfl _ (fun _ _ ↦ rfl),
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ div_pow _ _ _
    change Q.coeff m * (pkg.f₀.1 τ₁ ^ _ * ∏ k ∈ m.support, (halfSpaceEvalAlgHom τ₁) (pkg.f_basis k ^ m k)) = _
    rw [hp2, hpr, div_pow]
    dsimp only [τ₁]; field_simp [(mul_ne_zero_iff.mp hGf_z₁).2, hz₁.2]
    conv_rhs => rw [← Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm), pow_add]
    ring
  rw [h0, map_zero, HolomorphicOnOpen.eval_zero hz₁, mul_zero] at hG_ev
  exact (mul_ne_zero_iff.mp hGf_z₁).1 hG_ev

theorem exists_good_section_of_sheetPackage
    (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep) :
    let _ := y0CAlgebra ep (W_ℂ ep j.1)
    ∃ g_good : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1), g_good ≠ 0 ∧
      ∀ χ : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) →ₐ[ℂ] ℂ, χ g_good ≠ 0 →
        ∃ (τ : HilbertHalfSpace F) (hz : (fun w ↦ (τ w : ℂ)) ∈ V_chart ep j.1),
          ∀ u : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1), (evChart_ext ep j u).eval hz = χ u := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1); let _ := y0CAlgebra ep (W_ℂ ep j.1)
  have _ : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have _ : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) := have := j.2
    ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j.1)).isDomain _
  have _ : IsDomain Γ((C_ext_O ep).scheme.left, V_O ep j.1) := instIsDomainVO ep j
  have _ : IsDomain Γ(C_ext_ℂ ep, V_ℂ ep j.1) := (extChartPullbackAlgHom_injective ep j).isDomain _
  have _ : Finite (ExtIndex ep) := ep.instFiniteExt
  have _ : Fintype (ExtIndex ep) := Fintype.ofFinite _
  have _ := finiteType_W_ℂ ep j.1
  obtain ⟨S_A, hS_A⟩ := Algebra.FiniteType.out (R := ℂ) (A := Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1))
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
  choose q_u p_u hq_u hp_u using fun u : S_A ↦ (exists_integral_and_denom_W_ℂ ep j u.1).2
  let q_cond : Γ((C_ext_O ep).scheme.left, V_O ep j.1) := ∏ u : S_A, q_u u
  have hq_cond : q_cond ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ ↦ hq_u u
  let g_cond := (pC_extℂ ep).app (V_O ep j.1) q_cond
  have hg_cond : g_cond ≠ 0 := fun h0 ↦ by
    obtain ⟨z₀, hz₀⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
    obtain ⟨z₁, _, hz₁, hnz⟩ := holomorphic_nz_of_ne_zero_V_O ep j.1 q_cond hq_cond z₀ hz₀ 1 one_pos
    exact hnz (by change (evC_ext ep j.1 g_cond).eval hz₁ = 0; rw [h0, map_zero]; rfl)
  let g_bad := homPolyC ep j pkg (monicDiscriminant pkg.R pkg.e_deg * pkg.B_all)
  have hg_bad : g_bad ≠ 0 := homPolyC_ne_zero ep j pkg pkg.hlifts.1
  let g_D := ∏ a : ExtIndex ep, homPolyC ep j pkg (pkg.D_prim a)
  have hg_D : g_D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦
    homPolyC_ne_zero ep j pkg (pkg.hDN a).1
  have hf0_C : extF0C ep j pkg ≠ 0 := fun h0 ↦ by
    obtain ⟨z₀, hz₀⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j.1).mem_nhds hz₀)
    obtain ⟨z₁, hz₁_b, hf0_z₁⟩ := halfSpaceSet_restrict_ne_zero pkg.hf₀_ne hr₀ fun z hz ↦ (hr₀_sub hz).1
    have h1 := extF0C_eval ep j pkg (hr₀_sub hz₁_b); rw [h0, map_zero] at h1
    exact hf0_z₁ ((div_eq_zero_iff.mp (by simpa using h1.symm)).resolve_right (hr₀_sub hz₁_b).2)
  let g_C := extF0C ep j pkg * g_bad * g_D * g_cond
  let φ_ν := extChartPullbackAlgHom ep j
  refine ⟨φ_ν g_C, fun h0 ↦ ?_, fun χ hχ ↦ ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf0_C hg_bad) hg_D) hg_cond
      (extChartPullbackAlgHom_injective ep j (h0.trans (map_zero φ_ν).symm))
  · let χ_C := χ.comp φ_ν
    have hχ_f0 : χ_C (extF0C ep j pkg) ≠ 0 := fun h0 ↦ hχ <| by
      change χ_C (extF0C ep j pkg * g_bad * g_D * g_cond) = 0; simp [h0]
    have hχ_bad : χ_C g_bad ≠ 0 := fun h0 ↦ hχ <| by
      change χ_C (extF0C ep j pkg * g_bad * g_D * g_cond) = 0; simp [h0]
    have hχ_D : χ_C g_D ≠ 0 := fun h0 ↦ hχ <| by
      change χ_C (extF0C ep j pkg * g_bad * g_D * g_cond) = 0; simp [h0]
    have hχ_cond : χ_C g_cond ≠ 0 := fun h0 ↦ hχ <| by
      change χ_C (extF0C ep j pkg * g_bad * g_D * g_cond) = 0; simp [h0]
    let x := fun k ↦ χ_C (extFkC ep j pkg k) / χ_C (extF0C ep j pkg)
    let α := MvPolynomial.eval (fun a ↦ χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg)) pkg.P_α
    have hx_bad : MvPolynomial.eval x (monicDiscriminant pkg.R pkg.e_deg * pkg.B_all) ≠ 0 := by
      have hb := homPolyC_hom ep j pkg (monicDiscriminant pkg.R pkg.e_deg * pkg.B_all) χ_C hχ_f0
      exact fun h0 ↦ hχ_bad (by rw [hb, h0, mul_zero])
    obtain ⟨αSheet, τSheet, hsplit, hx_sh, -⟩ := pkg.hlifts.2
    have hR0 : (pkg.R.map (MvPolynomial.eval x)).eval α = 0 := extR_hom_annihilates ep j pkg χ_C hχ_f0
    rw [hsplit x hx_bad, Polynomial.eval_prod] at hR0
    obtain ⟨m₀, _, hm₀⟩ := Finset.prod_eq_zero_iff.mp hR0
    have hα_eq : α = αSheet x m₀ := sub_eq_zero.mp (by simpa using hm₀)
    let τ₀ := τSheet x m₀
    have hf0_τ0 : pkg.f₀.1 τ₀ ≠ 0 := (hx_sh x hx_bad m₀ (Classical.arbitrary _)).1
    have hx_τ0 (k) : (pkg.f_basis k).1 τ₀ / pkg.f₀.1 τ₀ = x k := by
      rw [(hx_sh x hx_bad m₀ k).2.1, mul_div_cancel_right₀ _ hf0_τ0]
    have hα_τ0 : pkg.A_prim.1 τ₀ / pkg.f₀.1 τ₀ ^ pkg.m_prim = α := by
      rw [hα_eq]; exact (hx_sh x hx_bad m₀ (Classical.arbitrary _)).2.2
    have hDa_ne (a : ExtIndex ep) : MvPolynomial.eval x (pkg.D_prim a) ≠ 0 := fun h0 ↦ hχ_D <| by
      change χ_C (∏ b : ExtIndex ep, homPolyC ep j pkg (pkg.D_prim b)) = 0
      rw [map_prod]; refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      rw [homPolyC_hom ep j pkg _ χ_C hχ_f0, h0, mul_zero]
    have hrat_τ0 (a : ExtIndex ep) :
        χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg) = (rmExtNullForm ep a).1 τ₀ / pkg.f₀.1 τ₀ := by
      have e1 := extDN_hom_rel ep j pkg a χ_C hχ_f0
      have e2 := eval_ratio_relation_at_halfSpace pkg.hf₀_ne pkg.f_basis (rmExtNullForm ep a)
        pkg.A_prim 1 pkg.m_prim (pkg.D_prim a) (pkg.N_prim a)
        (by simpa only [pow_one] using (pkg.hDN a).2) hf0_τ0
      simp only [pow_one] at e2
      have hx_fun : (fun k ↦ (pkg.f_basis k).1 τ₀ / pkg.f₀.1 τ₀) = x := funext hx_τ0
      rw [hx_fun, hα_τ0] at e2
      exact mul_left_cancel₀ (hDa_ne a) (e1.trans e2.symm)
    let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ₀ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
    have hj_τ0 : (rmExtNullForm ep j.1).1 τ₀ ≠ 0 := by
      have hj1 := hrat_τ0 j.1
      rw [extRatioC_self, map_one] at hj1
      intro hj0; rw [hj0, zero_div] at hj1
      exact one_ne_zero (mul_left_cancel₀ (inv_ne_zero hχ_f0) (by simpa [div_eq_mul_inv] using hj1))
    have hz₀ : z₀ ∈ V_chart ep j.1 := ⟨fun w ↦ (τ₀ w).im_pos, by rwa [hτ_eq]⟩
    refine ⟨τ₀, hz₀, ?_⟩
    have hC_eq : ∀ c : Γ(C_ext_ℂ ep, V_ℂ ep j.1), (evC_ext ep j.1 c).eval hz₀ = χ_C c := fun c ↦ by
      have hc : c ∈ Algebra.adjoin ℂ (Set.range (extRatioC ep j)) :=
        adjoin_extRatioC_eq_top ep j ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc
      · rintro _ ⟨a, rfl⟩
        rw [extRatioC_eval ep j a hz₀, hτ_eq]
        have hmul := congrArg (· * χ_C (extF0C ep j pkg)) (hrat_τ0 a)
        rw [div_mul_cancel₀ _ hχ_f0] at hmul
        have hmulj := congrArg (· * χ_C (extF0C ep j pkg)) (hrat_τ0 j.1)
        rw [extRatioC_self, map_one, div_mul_cancel₀ _ hχ_f0] at hmulj
        calc (rmExtNullForm ep a).1 τ₀ / (rmExtNullForm ep j.1).1 τ₀
            = ((rmExtNullForm ep a).1 τ₀ / (rmExtNullForm ep j.1).1 τ₀) * 1 := (mul_one _).symm
          _ = ((rmExtNullForm ep a).1 τ₀ / (rmExtNullForm ep j.1).1 τ₀) *
                ((rmExtNullForm ep j.1).1 τ₀ / pkg.f₀.1 τ₀ * χ_C (extF0C ep j pkg)) := by rw [← hmulj]
          _ = (rmExtNullForm ep a).1 τ₀ / pkg.f₀.1 τ₀ * χ_C (extF0C ep j pkg) := by
                field_simp [hf0_τ0, hj_τ0]
          _ = χ_C (extRatioC ep j a) := hmul.symm
      · intro r; exact congrArg (fun f : HolomorphicOnOpen F _ ↦ f.eval hz₀) ((evC_ext ep j.1).commutes r) |>.trans (χ_C.commutes r).symm
      · intro a b _ _ ha hb; rw [map_add, HolomorphicOnOpen.eval_add, map_add, ha, hb]
      · intro a b _ _ ha hb; rw [map_mul, HolomorphicOnOpen.eval_mul, map_mul, ha, hb]
    have hA_eq (u : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) :
        (evChart_ext ep j u).eval hz₀ = χ u := by
      have hu : u ∈ Algebra.adjoin ℂ (S_A : Set Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) :=
        hS_A ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
      · intro s hs
        let u₀ : S_A := ⟨s, hs⟩
        let q_rem : Γ((C_ext_O ep).scheme.left, V_O ep j.1) := ∏ v ∈ Finset.univ.erase u₀, q_u v
        have hq_prod : q_rem * q_u u₀ = q_cond :=
          Finset.prod_erase_mul Finset.univ q_u (Finset.mem_univ u₀)
        have hrel_s : φ_ν g_cond * s = φ_ν ((pC_extℂ ep).app (V_O ep j.1) q_rem * p_u u₀) := by
          have hpu := hp_u u₀
          change φ_ν ((pC_extℂ ep).app _ (q_u u₀)) * s = φ_ν (p_u u₀) at hpu
          calc φ_ν g_cond * s = φ_ν ((pC_extℂ ep).app _ (q_rem * q_u u₀)) * s := by rw [hq_prod]
            _ = φ_ν ((pC_extℂ ep).app _ q_rem) * (φ_ν ((pC_extℂ ep).app _ (q_u u₀)) * s) := by
                  rw [map_mul ((pC_extℂ ep).app _).hom, map_mul φ_ν, mul_assoc]
            _ = φ_ν ((pC_extℂ ep).app _ q_rem) * φ_ν (p_u u₀) := by rw [hpu]
            _ = φ_ν ((pC_extℂ ep).app _ q_rem * p_u u₀) := (map_mul φ_ν _ _).symm
        have hev_cond : (evChart_ext ep j (φ_ν g_cond)).eval hz₀ = χ (φ_ν g_cond) := by
          change (evChart_ext ep j (((ν0ℂ ep).appLE _ _ _).hom g_cond)).eval hz₀ = χ_C g_cond
          rw [evChart_ext_comp_ν0ℂ, hC_eq]
        have hev_rhs : (evChart_ext ep j (φ_ν ((pC_extℂ ep).app _ q_rem * p_u u₀))).eval hz₀ =
            χ (φ_ν ((pC_extℂ ep).app _ q_rem * p_u u₀)) := by
          change (evChart_ext ep j (((ν0ℂ ep).appLE _ _ _).hom _)).eval hz₀ = χ_C _
          rw [evChart_ext_comp_ν0ℂ, hC_eq]
        have hev_lhs := congrArg (fun f : HolomorphicOnOpen F _ ↦ f.eval hz₀)
          (congrArg (evChart_ext ep j) hrel_s)
        rw [map_mul (evChart_ext ep j), HolomorphicOnOpen.eval_mul, hev_cond, hev_rhs] at hev_lhs
        have hχ_lhs := congrArg χ hrel_s
        rw [map_mul] at hχ_lhs
        exact mul_left_cancel₀ hχ_cond (hev_lhs.trans hχ_lhs.symm)
      · intro r; exact congrArg (fun f : HolomorphicOnOpen F _ ↦ f.eval hz₀)
          ((evChart_ext ep j).commutes r) |>.trans (χ.commutes r).symm
      · intro a b _ _ ha hb; rw [map_add, HolomorphicOnOpen.eval_add, map_add, ha, hb]
      · intro a b _ _ ha hb; rw [map_mul, HolomorphicOnOpen.eval_mul, map_mul, ha, hb]
    exact hA_eq

end DivisorSheet

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
