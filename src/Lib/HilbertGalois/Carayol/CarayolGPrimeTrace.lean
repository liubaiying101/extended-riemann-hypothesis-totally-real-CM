module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeConj
import Lib.HilbertGalois.Carayol.CarayolGPrimeNeat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Native `G'` Hyperbolic Unfolding to `conjOrbitFundDomain`

Proves `gPrime_hyperbolic_unfold_to_conjOrbitFundDomain` cleanly by factoring out the
subgroup-quotient fundamental-domain unfolding `gPrime_hyperbolic_sum_conj_aux`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimeHyperbolicUnfold

omit [NumberField F] [Algebra F New.Ω] in
lemma gPrime_toGL2Real_injective {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) : Function.Injective (D.toGL2Real τ₀ hsplit) := by
  intro x y hxy
  have h1 := (Classical.choice hsplit).injective (Units.ext_iff.mp hxy)
  have hinj := (realEmb τ₀).injective
  refine Units.ext (QuaternionAlgebra.ext (hinj ?_) (hinj ?_) (hinj ?_) (hinj ?_))
  · exact congrArg QuaternionAlgebra.re h1
  · exact congrArg QuaternionAlgebra.imI h1
  · exact congrArg QuaternionAlgebra.imJ h1
  · exact congrArg QuaternionAlgebra.imK h1

open Classical in
omit [Algebra F New.Ω] in
private lemma gPrime_hyperbolic_sum_conj_aux (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K_D : Subgroup D.QuatAdelic}
    (hKoD : IsOpen (K_D : Set D.QuatAdelic)) (hK_D : K_D ≤ D.adelicOrderUnits 𝒪)
    (q_c : D.QuatAdelic) {H_gp H_sub : Subgroup (GammaBar D τ₀ K_D q_c)}
    [Finite (GammaBar D τ₀ K_D q_c ⧸ H_gp)] (hH_sub_le : H_sub ≤ H_gp)
    {G : UpperHalfPlane → ℂ} (hG_cont : Continuous G)
    (hG_inv_sub : ∀ x : H_sub, ∀ w : UpperHalfPlane, G (barSmul D τ₀ hsplit K_D q_c x.1 w) = G w)
    (hsum_Hgp : Summable fun s : H_gp ⧸ H_sub.subgroupOf H_gp ↦
      ∫ z in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c H_gp,
        ‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)‖) :
    Summable (fun s : GammaBar D τ₀ K_D q_c ⧸ H_sub ↦
      ∫ w in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c,
        ‖G (barSmul D τ₀ hsplit K_D q_c s.out⁻¹ w)‖) ∧
    (∑' s : H_gp ⧸ H_sub.subgroupOf H_gp,
      ∫ z in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c H_gp,
        G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)) =
      ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c H_sub, G w := by
  let G_bar := GammaBar D τ₀ K_D q_c
  let F_D := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c
  let F_c := conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c H_gp
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKoD hK_D q_c
  let _ := Fintype.ofFinite (G_bar ⧸ H_gp)
  have hF_sub := quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c
  have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKoD hK_D q_c).choose_spec.1
  let Φ_sub : (G_bar ⧸ H_gp) × (H_gp ⧸ H_sub.subgroupOf H_gp) → G_bar ⧸ H_sub :=
    fun p ↦ QuotientGroup.mk (p.1.out * p.2.out.1)
  have hΦ_sub_bij : Function.Bijective Φ_sub := by
    refine ⟨fun ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h ↦ ?_, fun r₀ ↦ ?_⟩
    · have hrel : (s₁.out * t₁.out.1)⁻¹ * (s₂.out * t₂.out.1) ∈ H_sub := QuotientGroup.eq.mp h
      have hs : s₁ = s₂ := by
        rw [← QuotientGroup.out_eq' s₁, ← QuotientGroup.out_eq' s₂, QuotientGroup.eq]
        have hmem : s₁.out⁻¹ * s₂.out = t₁.out.1 * ((s₁.out * t₁.out.1)⁻¹ * (s₂.out * t₂.out.1)) * t₂.out.1⁻¹ := by
          group
        rw [hmem]; exact H_gp.mul_mem (H_gp.mul_mem t₁.out.2 (hH_sub_le hrel)) (H_gp.inv_mem t₂.out.2)
      subst hs
      exact Prod.ext rfl (by
        rw [← QuotientGroup.out_eq' t₁, ← QuotientGroup.out_eq' t₂, QuotientGroup.eq]
        exact Subgroup.mem_subgroupOf.mpr (by simpa [mul_assoc] using hrel))
    · let s : G_bar ⧸ H_gp := QuotientGroup.mk r₀.out
      have hs_mem : s.out⁻¹ * r₀.out ∈ H_gp := QuotientGroup.eq.mp (QuotientGroup.out_eq' s)
      let t : H_gp ⧸ H_sub.subgroupOf H_gp := QuotientGroup.mk ⟨s.out⁻¹ * r₀.out, hs_mem⟩
      refine ⟨(s, t), ?_⟩
      change (QuotientGroup.mk (s.out * t.out.1) : G_bar ⧸ H_sub) = r₀
      have ht_rel := QuotientGroup.eq.mp (QuotientGroup.out_eq' t)
      have h1 : (s.out * t.out.1)⁻¹ * r₀.out = (t.out⁻¹ * ⟨s.out⁻¹ * r₀.out, hs_mem⟩ : H_gp).1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
      have hmk_eq : (QuotientGroup.mk (s.out * t.out.1) : G_bar ⧸ H_sub) = QuotientGroup.mk r₀.out :=
        QuotientGroup.eq.mpr (by rw [h1]; exact Subgroup.mem_subgroupOf.mp ht_rel)
      exact hmk_eq.trans (QuotientGroup.out_eq' r₀)
  let eqv_sub := Equiv.ofBijective Φ_sub hΦ_sub_bij
  have hunf (s : H_gp ⧸ H_sub.subgroupOf H_gp) :
      (∫ z in F_c, G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)) =
        ∑ t : G_bar ⧸ H_gp, ∫ w in F_D,
          G (barSmul D τ₀ hsplit K_D q_c (t.out * s.out.1)⁻¹ w) ∧
      (∫ z in F_c, ‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)‖) =
        ∑ t : G_bar ⧸ H_gp, ∫ w in F_D,
          ‖G (barSmul D τ₀ hsplit K_D q_c (t.out * s.out.1)⁻¹ w)‖ := by
    have hs_cont : Continuous (fun z ↦ G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)) :=
      hG_cont.comp (barSmulHomeo D τ₀ hsplit K_D q_c _).continuous
    have hsn_cont : Continuous (fun z ↦ ((‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)‖ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hs_cont.norm
    have h1 := (conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c H_gp
      hs_cont (Summable.of_finite)).2
    have h2 := conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c H_gp
      hsn_cont (Summable.of_finite)
    rw [tsum_fintype] at h1
    refine ⟨h1.trans (Finset.sum_congr rfl fun t _ ↦ setIntegral_congr_fun
        (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c) fun w _ ↦ by
        rw [mul_inv_rev, barSmul_mul]), ?_⟩
    have hre := congrArg Complex.re h2.2
    rw [show (∫ z in F_c, ((‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)‖ : ℝ) : ℂ)).re =
          ∫ z in F_c, ‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)‖ from by
        change Complex.reCLM (∫ z in F_c, _) = _
        rw [← Complex.reCLM.integral_comp_comm h2.1]; rfl] at hre
    rw [tsum_fintype] at hre
    have hrhs : (∑ x : G_bar ⧸ H_gp, ∫ z in F_D,
          ((‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ (barSmul D τ₀ hsplit K_D q_c x.out⁻¹ z))‖ : ℝ) : ℂ)).re =
        ∑ t : G_bar ⧸ H_gp, ∫ w in F_D,
          ‖G (barSmul D τ₀ hsplit K_D q_c (t.out * s.out.1)⁻¹ w)‖ := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hint_r : IntegrableOn (fun z ↦ ‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹
          (barSmul D τ₀ hsplit K_D q_c t.out⁻¹ z))‖) F_D :=
        (((hs_cont.norm.comp (barSmulHomeo D τ₀ hsplit K_D q_c t.out⁻¹).continuous)).continuousOn.integrableOn_compact
          hKc).mono_set hF_sub
      change Complex.re (∫ z in F_D,
          Complex.ofRealCLM ‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹
            (barSmul D τ₀ hsplit K_D q_c t.out⁻¹ z))‖) = _
      rw [Complex.ofRealCLM.integral_comp_comm hint_r]
      dsimp only [Complex.ofRealCLM_apply]; rw [Complex.ofReal_re]
      refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c)
        fun w _ ↦ by rw [← barSmul_mul, ← mul_inv_rev]
    exact hre.trans hrhs
  have hsum_Gbar : Summable fun s : G_bar ⧸ H_sub ↦
      ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c s.out⁻¹ w)‖ := by
    have hpair : Summable fun p : (G_bar ⧸ H_gp) × (H_gp ⧸ H_sub.subgroupOf H_gp) ↦
        ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c (eqv_sub p).out⁻¹ w)‖ := by
      have hval_p (p : (G_bar ⧸ H_gp) × (H_gp ⧸ H_sub.subgroupOf H_gp)) :
          ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c (eqv_sub p).out⁻¹ w)‖ =
            ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c (p.1.out * p.2.out.1)⁻¹ w)‖ := by
        have hrel : (eqv_sub p).out⁻¹ * (p.1.out * p.2.out.1) ∈ H_sub :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' (eqv_sub p))
        let x : H_sub := ⟨(eqv_sub p).out⁻¹ * (p.1.out * p.2.out.1), hrel⟩
        have hx : (eqv_sub p).out⁻¹ = x.1 * (p.1.out * p.2.out.1)⁻¹ := by simp [x]; group
        refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c) fun w _ ↦ ?_
        rw [hx, barSmul_mul]; exact congrArg (‖·‖) (hG_inv_sub x _)
      simp_rw [hval_p]
      have hf2 : Summable fun s : H_gp ⧸ H_sub.subgroupOf H_gp ↦
          ∑ t : G_bar ⧸ H_gp, ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c (t.out * s.out.1)⁻¹ w)‖ :=
        hsum_Hgp.congr fun s ↦ (hunf s).2
      have hg_t (t : G_bar ⧸ H_gp) : Summable fun s : H_gp ⧸ H_sub.subgroupOf H_gp ↦
          ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c (t.out * s.out.1)⁻¹ w)‖ :=
        hf2.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun s ↦
          Finset.single_le_sum (f := fun t' : G_bar ⧸ H_gp ↦
            ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c (t'.out * s.out.1)⁻¹ w)‖)
            (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ t)
      have hslice (t : G_bar ⧸ H_gp) : Summable fun p : (G_bar ⧸ H_gp) × (H_gp ⧸ H_sub.subgroupOf H_gp) ↦
          if p.1 = t then ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c (p.1.out * p.2.out.1)⁻¹ w)‖ else 0 := by
        have hinj : Function.Injective (fun s : H_gp ⧸ H_sub.subgroupOf H_gp ↦ (t, s)) :=
          fun _ _ h ↦ (Prod.ext_iff.mp h).2
        refine (Function.Injective.summable_iff hinj fun ⟨t', s⟩ hne ↦ ?_).mp
          ((hg_t t).congr fun s ↦ by simp)
        have hnt : t' ≠ t := fun h ↦ hne ⟨s, Prod.ext h.symm rfl⟩
        simp [hnt]
      refine (summable_sum fun t (_ : t ∈ Finset.univ) ↦ hslice t).congr fun p ↦ ?_
      simp [Finset.sum_ite_eq]
    exact (eqv_sub.summable_iff (f := fun r : G_bar ⧸ H_sub ↦
      ∫ w in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ w)‖)).mp hpair
  refine ⟨hsum_Gbar, ?_⟩
  have hsum_Gbar_val : Summable fun p : (G_bar ⧸ H_gp) × (H_gp ⧸ H_sub.subgroupOf H_gp) ↦
      ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (p.1.out * p.2.out.1)⁻¹ w) := by
    have hsum_int : Summable fun r : G_bar ⧸ H_sub ↦
        ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ w) :=
      (hsum_Gbar.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_integral_le_integral_norm _).of_norm
    refine ((eqv_sub.summable_iff (f := fun r : G_bar ⧸ H_sub ↦
      ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ w))).mpr hsum_int).congr fun p ↦ ?_
    have hrel : (eqv_sub p).out⁻¹ * (p.1.out * p.2.out.1) ∈ H_sub :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (eqv_sub p))
    let x : H_sub := ⟨(eqv_sub p).out⁻¹ * (p.1.out * p.2.out.1), hrel⟩
    have hx : (eqv_sub p).out⁻¹ = x.1 * (p.1.out * p.2.out.1)⁻¹ := by simp [x]; group
    refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c) fun w _ ↦ ?_
    rw [hx, barSmul_mul]; exact hG_inv_sub x _
  have ht_sum (s : H_gp ⧸ H_sub.subgroupOf H_gp) :
      (∑ t : G_bar ⧸ H_gp, ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (t.out * s.out.1)⁻¹ w)) =
        ∑' t : G_bar ⧸ H_gp, ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (t.out * s.out.1)⁻¹ w) := by
    rw [tsum_fintype]
  rw [tsum_congr fun s ↦ (hunf s).1.trans (ht_sum s)]
  have h_sum_swapped : Summable fun q : (H_gp ⧸ H_sub.subgroupOf H_gp) × (G_bar ⧸ H_gp) ↦
      ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (q.2.out * q.1.out.1)⁻¹ w) :=
    ((Equiv.prodComm (G_bar ⧸ H_gp) (H_gp ⧸ H_sub.subgroupOf H_gp)).summable_iff
      (f := fun q : (H_gp ⧸ H_sub.subgroupOf H_gp) × (G_bar ⧸ H_gp) ↦
        ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (q.2.out * q.1.out.1)⁻¹ w))).mp hsum_Gbar_val
  have h_pair : (∑' s : H_gp ⧸ H_sub.subgroupOf H_gp, ∑' t : G_bar ⧸ H_gp,
      ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (t.out * s.out.1)⁻¹ w)) =
      ∑' q : (H_gp ⧸ H_sub.subgroupOf H_gp) × (G_bar ⧸ H_gp),
        ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (q.2.out * q.1.out.1)⁻¹ w) :=
    (h_sum_swapped.tsum_prod' fun _ ↦ Summable.of_finite).symm
  have hcomm_sum : (∑' p : (G_bar ⧸ H_gp) × (H_gp ⧸ H_sub.subgroupOf H_gp),
      ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (p.1.out * p.2.out.1)⁻¹ w)) =
      ∑' q : (H_gp ⧸ H_sub.subgroupOf H_gp) × (G_bar ⧸ H_gp),
        ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (q.2.out * q.1.out.1)⁻¹ w) :=
    (Equiv.prodComm (G_bar ⧸ H_gp) (H_gp ⧸ H_sub.subgroupOf H_gp)).tsum_eq (fun q ↦
      ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (q.2.out * q.1.out.1)⁻¹ w))
  rw [h_pair, ← hcomm_sum]
  have hprod_eq : (∑' p : (G_bar ⧸ H_gp) × (H_gp ⧸ H_sub.subgroupOf H_gp),
      ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (eqv_sub p).out⁻¹ w)) =
      ∑' p : (G_bar ⧸ H_gp) × (H_gp ⧸ H_sub.subgroupOf H_gp),
        ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c (p.1.out * p.2.out.1)⁻¹ w) := by
    refine tsum_congr fun p ↦ setIntegral_congr_fun
      (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c) fun w _ ↦ ?_
    have hrel : (eqv_sub p).out⁻¹ * (p.1.out * p.2.out.1) ∈ H_sub :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (eqv_sub p))
    let x : H_sub := ⟨(eqv_sub p).out⁻¹ * (p.1.out * p.2.out.1), hrel⟩
    have hx : (eqv_sub p).out⁻¹ = x.1 * (p.1.out * p.2.out.1)⁻¹ := by simp [x]; group
    rw [hx, barSmul_mul]; exact hG_inv_sub x _
  rw [← hprod_eq, eqv_sub.tsum_eq (fun r ↦
    ∫ w in F_D, G (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ w))]
  exact (conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKoD hK_D q_c H_sub
    hG_cont hsum_Gbar).2.symm

open Classical in
lemma gPrime_hyperbolic_unfold_to_conjOrbitFundDomain (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K, ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K I a h (x * u) = gPrimeHeckeWeight D K I a h x)
    (c : G'CurveComponents D d K) (γ₀ : carayolSimilRatPos D d)
    (d₀ : D.plusGroup τ₀) (e₀ : (cmCompositum F d)ˣ)
    (hγ₀ : γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hsum_norm : Summable fun r : G'ConjAct D K c.out ⧸
        MulAction.stabilizer (G'ConjAct D K c.out) γ₀ ↦
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        ‖gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z‖) :
    let K_D := D.adelicOrderUnits 𝒪
    let hKoD := isOpen_adelicOrderUnits D 𝒪
    let q_c := gPrimeQuatFactor c
    let G_bar := GammaBar D τ₀ K_D q_c
    let H_gp := gPrimeSubgroupH τ₀ 𝒪 hNeat c
    let H_sub : Subgroup G_bar :=
      (MulAction.stabilizer (G'ConjAct D K c.out) γ₀).map (gPrimeConjToGammaBar τ₀ 𝒪 hNeat c)
    let G : UpperHalfPlane → ℂ := fun z ↦
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ γ₀ z
    H_sub ≤ H_gp ∧
    H_sub ≤ MulAction.stabilizer G_bar (QuotientGroup.mk d₀ : PlusBar D τ₀ K_D) ∧
    Continuous G ∧
    (∀ x : H_sub, ∀ u : UpperHalfPlane, G (barSmul D τ₀ hsplit K_D q_c x.1 u) = G u) ∧
    Summable (fun s : G_bar ⧸ H_sub ↦
      ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c,
        ‖G (barSmul D τ₀ hsplit K_D q_c s.out⁻¹ u)‖) ∧
    (∑' r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀,
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z) =
      ∫ u in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c H_sub, G u := by
  intro K_D hKoD q_c G_bar H_gp H_sub G
  let Γ_c := G'ConjAct D K c.out
  let H_G := MulAction.stabilizer Γ_c γ₀
  let F_c := gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
  have hG_cont : Continuous G :=
    continuous_const.mul (continuous_gPrimeOrbitalTerm D τ₀ hsplit hw_ge hw_par χ hχ_cen γ₀)
  have h_inj := injective_gPrimeConjToGammaBar τ₀ 𝒪 hNeat c
  have hH_sub_le : H_sub ≤ H_gp := by rintro x ⟨η, _, rfl⟩; exact ⟨η.val, rfl⟩
  let q₀ : PlusBar D τ₀ K_D := QuotientGroup.mk d₀
  let H_D := MulAction.stabilizer G_bar q₀
  have hH_sub_D : H_sub ≤ H_D := by
    rintro x ⟨η, hη, rfl⟩; rw [MulAction.mem_stabilizer_iff]
    obtain ⟨d_η, _, _, hη_d, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η.val
    change gPrimeToGammaBar τ₀ 𝒪 hNeat c η.val • q₀ = q₀
    rw [hη_bar]; apply QuotientGroup.eq.mpr; refine ⟨1, (centralStab _ _).one_mem, ?_⟩
    change η.val.1 * γ₀ * η.val.1⁻¹ = γ₀ at hη
    have hη' : η.val.1 * γ₀ = γ₀ * η.val.1 := mul_inv_eq_iff_eq_mul.mp hη
    have hcomm : d_η.1 * d₀.1 = d₀.1 * d_η.1 := Units.ext (quatMap_diag_inj D d <| by
      have hc := congrArg (fun x : carayolSimilRatPos D d ↦ e₀⁻¹.val • x.1.val) hη'
      change e₀⁻¹.val • (η.val.1.1.val * γ₀.1.val) = e₀⁻¹.val • (γ₀.1.val * η.val.1.1.val) at hc
      rw [hη_d, hγ₀, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, Units.inv_mul,
        one_smul, ← map_mul, ← map_mul, one_smul] at hc
      exact hc)
    change (d_η.1 * d₀.1 * d_η.1⁻¹)⁻¹ * d₀.1 = centralUnit D 1
    rw [hcomm, mul_inv_cancel_right, inv_mul_cancel]; simp [centralUnit]
  let Φ_G : (Γ_c ⧸ H_G) → H_gp ⧸ H_sub.subgroupOf H_gp := fun r ↦
    QuotientGroup.mk ⟨gPrimeConjToGammaBar τ₀ 𝒪 hNeat c r.out, ⟨r.out.val, rfl⟩⟩
  have hΦ_G_bij : Function.Bijective Φ_G := by
    refine ⟨fun r₁ r₂ h ↦ ?_, fun s ↦ ?_⟩
    · have hrel : (⟨gPrimeConjToGammaBar τ₀ 𝒪 hNeat c r₁.out, ⟨r₁.out.val, rfl⟩⟩ : H_gp)⁻¹ *
          ⟨gPrimeConjToGammaBar τ₀ 𝒪 hNeat c r₂.out, ⟨r₂.out.val, rfl⟩⟩ ∈ H_sub.subgroupOf H_gp :=
        QuotientGroup.eq.mp h
      obtain ⟨η, hη, hη_eq⟩ := Subgroup.mem_subgroupOf.mp hrel
      have hmk : gPrimeConjToGammaBar τ₀ 𝒪 hNeat c (r₁.out⁻¹ * r₂.out) =
          gPrimeConjToGammaBar τ₀ 𝒪 hNeat c η := by
        simpa [map_mul, map_inv] using hη_eq.symm
      rw [← QuotientGroup.out_eq' r₁, ← QuotientGroup.out_eq' r₂, QuotientGroup.eq]
      exact (h_inj hmk).symm ▸ hη
    · obtain ⟨η_raw, hη⟩ := s.out.2
      let η : Γ_c := ⟨η_raw⟩
      refine ⟨QuotientGroup.mk η, ?_⟩
      have hrel : (QuotientGroup.mk η : Γ_c ⧸ H_G).out⁻¹ * η ∈ H_G :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk η : Γ_c ⧸ H_G))
      rw [← QuotientGroup.out_eq' s, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      refine ⟨((QuotientGroup.mk η : Γ_c ⧸ H_G).out⁻¹ * η), hrel, ?_⟩
      change gPrimeConjToGammaBar τ₀ 𝒪 hNeat c ((QuotientGroup.mk η : Γ_c ⧸ H_G).out⁻¹ * η) =
        (gPrimeConjToGammaBar τ₀ 𝒪 hNeat c (QuotientGroup.mk η : Γ_c ⧸ H_G).out)⁻¹ * s.out.1
      rw [map_mul, map_inv, show gPrimeConjToGammaBar τ₀ 𝒪 hNeat c η = s.out.1 from hη]
  let eqv_G := Equiv.ofBijective Φ_G hΦ_G_bij
  have hterm_inv_eq (r : Γ_c ⧸ H_G) : ∃ η : H_G,
      (eqv_G r).out.1⁻¹ = gPrimeConjToGammaBar τ₀ 𝒪 hNeat c η.1 * (gPrimeConjToGammaBar τ₀ 𝒪 hNeat c r.out)⁻¹ := by
    have hrel : (eqv_G r).out⁻¹ * ⟨gPrimeConjToGammaBar τ₀ 𝒪 hNeat c r.out, ⟨r.out.val, rfl⟩⟩ ∈
        H_sub.subgroupOf H_gp := QuotientGroup.eq.mp (QuotientGroup.out_eq' (eqv_G r))
    obtain ⟨η, hη, hη_eq⟩ := Subgroup.mem_subgroupOf.mp hrel
    exact ⟨⟨η, hη⟩, by
      calc (eqv_G r).out.1⁻¹ = ((eqv_G r).out.1⁻¹ * gPrimeConjToGammaBar τ₀ 𝒪 hNeat c r.out) *
            (gPrimeConjToGammaBar τ₀ 𝒪 hNeat c r.out)⁻¹ := by group
        _ = _ := by rw [hη_eq]; simp⟩
  have hterm_pt (r : Γ_c ⧸ H_G) (z : UpperHalfPlane) :
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z =
        G (barSmul D τ₀ hsplit K_D q_c (eqv_G r).out.1⁻¹ z) := by
    obtain ⟨η, hη_eq⟩ := hterm_inv_eq r
    rw [gPrimeOrbitalIntegrand_conj_eq D τ₀ hsplit 𝒪 hw_ge hw_par χ hχ_cen hNeat I a h hRight c,
      hη_eq, barSmul_mul]
    obtain ⟨d_η, _, _, hη_d, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η.1.val
    change gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ γ₀
          (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c r.out.val)⁻¹ z) =
      G (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c η.1.val)
          (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c r.out.val)⁻¹ z))
    rw [hη_bar, barSmul_mk]; dsimp only [G]; congr 1
    have hcomm_γ : η.1.val.1 * γ₀ * η.1.val.1⁻¹ = γ₀ := η.2
    conv_rhs => rw [← hcomm_γ]
    exact (gPrimeOrbitalTerm_conj D τ₀ hsplit hw_ge hw_par χ hχ_cen d_η η.1.val.1 hη_d γ₀ _).symm
  have hsum_Hgp : Summable fun s : H_gp ⧸ H_sub.subgroupOf H_gp ↦
      ∫ z in F_c, ‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)‖ :=
    (eqv_G.summable_iff (f := fun s : H_gp ⧸ H_sub.subgroupOf H_gp ↦
      ∫ z in F_c, ‖G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z)‖)).mp (hsum_norm.congr fun r ↦
      setIntegral_congr_fun (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c) fun z _ ↦
        by rw [hterm_pt r z])
  have hG_inv_sub (x : H_sub) (u : UpperHalfPlane) :
      G (barSmul D τ₀ hsplit K_D q_c x.1 u) = G u := by
    obtain ⟨η, hη, hx⟩ := x.2
    obtain ⟨d_η, _, _, hη_d, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η.val
    rw [← hx]; change G (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c η.val) u) = G u
    rw [hη_bar, barSmul_mk]; dsimp only [G]; congr 1
    have hcomm_γ : η.val.1 * γ₀ * η.val.1⁻¹ = γ₀ := hη
    conv_lhs => rw [← hcomm_γ]
    exact gPrimeOrbitalTerm_conj D τ₀ hsplit hw_ge hw_par χ hχ_cen d_η η.val.1 hη_d γ₀ u
  have := finite_quot_gPrimeSubgroupH τ₀ 𝒪 hKo hNeat c
  obtain ⟨hsum_Gbar, hsum_eq_conj⟩ := gPrime_hyperbolic_sum_conj_aux D τ₀ hF hindef hsplit 𝒪 hKoD
    le_rfl q_c hH_sub_le hG_cont hG_inv_sub hsum_Hgp
  refine ⟨hH_sub_le, hH_sub_D, hG_cont, hG_inv_sub, hsum_Gbar, ?_⟩
  rw [tsum_congr fun r ↦ setIntegral_congr_fun (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
      (fun z _ ↦ hterm_pt r z),
    eqv_G.tsum_eq (fun s ↦ ∫ z in F_c, G (barSmul D τ₀ hsplit K_D q_c s.out.1⁻¹ z))]
  exact hsum_eq_conj

end GPrimeHyperbolicUnfold

end Lib.HilbertGalois.Carayol
