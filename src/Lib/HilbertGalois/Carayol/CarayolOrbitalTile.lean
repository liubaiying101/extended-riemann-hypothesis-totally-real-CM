module

public import Lib.HilbertGalois.Carayol.CarayolOrbitalUnfold
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Orbital Fundamental Domain Folding and Tile-Swapping

1. `conjOrbitFundDomain_subgroup_index_mul`: finite-index reduction `H₀ ≤ H ≤ GammaBar`.
2. `integral_conjOrbitFundDomain_finite_stab`: for finite `H`, `∫ z : ℍ, G z = |H| * ∫_{D_H} G`.
3. `integral_conjOrbitFundDomain_eq_tile`: for any `H`-tiling measurable set `S ⊆ ℍ`,
   `∫_{D_H} G = ∫_S G`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section OrbitalTile

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

open Classical in
lemma conjOrbitFundDomain_subgroup_index_mul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    {H₀ H : Subgroup (GammaBar D τ₀ K g)} (hH₀ : H₀ ≤ H) [Finite (H ⧸ H₀.subgroupOf H)]
    {G : UpperHalfPlane → ℂ} (hG_cont : Continuous G)
    (hG_inv : ∀ h : H, ∀ w, G (barSmul D τ₀ hsplit K g h.1 w) = G w)
    (hsum : Summable fun r : GammaBar D τ₀ K g ⧸ H ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖) :
    Summable (fun r : GammaBar D τ₀ K g ⧸ H₀ ↦
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖) ∧
      ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H₀, G w =
        (Nat.card (H ⧸ H₀.subgroupOf H) : ℂ) *
          ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H, G w := by
  let B := H ⧸ H₀.subgroupOf H
  let _ := Fintype.ofFinite B
  let Φ : (GammaBar D τ₀ K g ⧸ H) × B → GammaBar D τ₀ K g ⧸ H₀ :=
    fun p ↦ QuotientGroup.mk (p.1.out * p.2.out.1)
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨fun ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h ↦ ?_, fun r₀ ↦ ?_⟩
    · have hrel : (s₁.out * t₁.out.1)⁻¹ * (s₂.out * t₂.out.1) ∈ H₀ := QuotientGroup.eq.mp h
      have hs : s₁ = s₂ := by
        rw [← QuotientGroup.out_eq' s₁, ← QuotientGroup.out_eq' s₂, QuotientGroup.eq]
        have hmem : s₁.out⁻¹ * s₂.out = t₁.out.1 * ((s₁.out * t₁.out.1)⁻¹ * (s₂.out * t₂.out.1)) * t₂.out.1⁻¹ := by
          group
        rw [hmem]
        exact H.mul_mem (H.mul_mem t₁.out.2 (hH₀ hrel)) (H.inv_mem t₂.out.2)
      subst hs
      have hrel' : (t₁.out.1)⁻¹ * t₂.out.1 ∈ H₀ := by simpa [mul_assoc] using hrel
      have ht : t₁ = t₂ := by
        rw [← QuotientGroup.out_eq' t₁, ← QuotientGroup.out_eq' t₂, QuotientGroup.eq]
        exact Subgroup.mem_subgroupOf.mpr hrel'
      exact Prod.ext rfl ht
    · let s : GammaBar D τ₀ K g ⧸ H := QuotientGroup.mk r₀.out
      have hs_mem : s.out⁻¹ * r₀.out ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' s)
      let t : B := QuotientGroup.mk ⟨s.out⁻¹ * r₀.out, hs_mem⟩
      refine ⟨(s, t), ?_⟩
      dsimp only [Φ]
      rw [← QuotientGroup.out_eq' r₀, QuotientGroup.eq]
      have ht_rel : t.out⁻¹ * ⟨s.out⁻¹ * r₀.out, hs_mem⟩ ∈ H₀.subgroupOf H :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' t)
      have h1 : (s.out * t.out.1)⁻¹ * r₀.out = (t.out⁻¹ * ⟨s.out⁻¹ * r₀.out, hs_mem⟩ : H).1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
      rw [h1]; exact Subgroup.mem_subgroupOf.mp ht_rel
  let eqv := Equiv.ofBijective Φ hΦ_bij
  have hinv_H (p : (GammaBar D τ₀ K g ⧸ H) × B) :
      ∃ h : H, (eqv p).out⁻¹ = h.1 * p.1.out⁻¹ := by
    have hrel : (eqv p).out⁻¹ * (p.1.out * p.2.out.1) ∈ H₀ :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (eqv p))
    have hmem : (eqv p).out⁻¹ * p.1.out ∈ H := by
      have : (eqv p).out⁻¹ * p.1.out = ((eqv p).out⁻¹ * (p.1.out * p.2.out.1)) * p.2.out.1⁻¹ := by group
      rw [this]; exact H.mul_mem (hH₀ hrel) (H.inv_mem p.2.out.2)
    exact ⟨⟨(eqv p).out⁻¹ * p.1.out, hmem⟩, by group⟩
  have hval (φ : UpperHalfPlane → ℂ) (hφ : ∀ h : H, ∀ w, φ (barSmul D τ₀ hsplit K g h.1 w) = φ w)
      (p : (GammaBar D τ₀ K g ⧸ H) × B) :
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          φ (barSmul D τ₀ hsplit K g (eqv p).out⁻¹ z) =
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          φ (barSmul D τ₀ hsplit K g p.1.out⁻¹ z) := by
    obtain ⟨h, hh⟩ := hinv_H p
    refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g)
      fun z _ ↦ ?_
    rw [hh, barSmul_mul, hφ h]
  have hnorm_val (p : (GammaBar D τ₀ K g ⧸ H) × B) :
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          ‖G (barSmul D τ₀ hsplit K g (eqv p).out⁻¹ z)‖ =
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          ‖G (barSmul D τ₀ hsplit K g p.1.out⁻¹ z)‖ := by
    obtain ⟨h, hh⟩ := hinv_H p
    refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g)
      fun z _ ↦ ?_
    rw [hh, barSmul_mul, hG_inv h]
  have hsum_term (b : B) : Summable fun p : (GammaBar D τ₀ K g ⧸ H) × B ↦
      if p.2 = b then ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        ‖G (barSmul D τ₀ hsplit K g p.1.out⁻¹ z)‖ else 0 := by
    have hinj : Function.Injective (fun s : GammaBar D τ₀ K g ⧸ H ↦ (s, b)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hzero : ∀ p ∉ Set.range (fun s : GammaBar D τ₀ K g ⧸ H ↦ (s, b)),
        (if p.2 = b then ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          ‖G (barSmul D τ₀ hsplit K g p.1.out⁻¹ z)‖ else 0) = 0 := by
      intro p hp; rw [ite_eq_right_iff]; intro hpb
      exact False.elim (hp ⟨p.1, Prod.ext rfl hpb.symm⟩)
    exact (Function.Injective.summable_iff hinj hzero).mp (hsum.congr fun s ↦ by simp)
  have hsum' : Summable fun p : (GammaBar D τ₀ K g ⧸ H) × B ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        ‖G (barSmul D τ₀ hsplit K g p.1.out⁻¹ z)‖ :=
    (summable_sum (s := Finset.univ) fun b _ ↦ hsum_term b).congr fun p ↦ by simp
  have hsum_prod : Summable fun p : (GammaBar D τ₀ K g ⧸ H) × B ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        ‖G (barSmul D τ₀ hsplit K g (eqv p).out⁻¹ z)‖ :=
    hsum'.congr fun p ↦ (hnorm_val p).symm
  let eB := ((Equiv.sigmaEquivProd B (GammaBar D τ₀ K g ⧸ H)).trans (Equiv.prodComm _ _))
  have hsum_sig : Summable fun p : Σ _ : B, GammaBar D τ₀ K g ⧸ H ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        ‖G (barSmul D τ₀ hsplit K g p.2.out⁻¹ z)‖ :=
    (eB.summable_iff.mpr hsum').congr fun ⟨t, s⟩ ↦ rfl
  have hsum₀ : Summable fun r : GammaBar D τ₀ K g ⧸ H₀ ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖ := eqv.summable_iff.mp hsum_prod
  refine ⟨hsum₀, ?_⟩
  rw [(conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKo hK g H₀ hG_cont hsum₀).2,
    (conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKo hK g H hG_cont hsum).2]
  have hsumG_prod : Summable fun p : (GammaBar D τ₀ K g ⧸ H) × B ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        G (barSmul D τ₀ hsplit K g (eqv p).out⁻¹ z) :=
    (hsum_prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ norm_integral_le_integral_norm _).of_norm
  let eB := ((Equiv.sigmaEquivProd B (GammaBar D τ₀ K g ⧸ H)).trans (Equiv.prodComm _ _))
  have hsumG_sig : Summable fun p : Σ _ : B, GammaBar D τ₀ K g ⧸ H ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        G (barSmul D τ₀ hsplit K g p.2.out⁻¹ z) := by
    refine (eB.summable_iff.mpr hsumG_prod).congr fun ⟨t, s⟩ ↦ ?_
    exact hval G hG_inv (s, t)
  have hinj (t : B) : Function.Injective (fun s : GammaBar D τ₀ K g ⧸ H ↦
      (⟨t, s⟩ : Σ _ : B, GammaBar D τ₀ K g ⧸ H)) := by
    intro s₁ s₂ h; cases h; rfl
  rw [← eqv.tsum_eq, ← eB.tsum_eq]
  calc ∑' p : Σ _ : B, GammaBar D τ₀ K g ⧸ H,
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          G (barSmul D τ₀ hsplit K g (eqv (eB p)).out⁻¹ z)
      = ∑' p : Σ _ : B, GammaBar D τ₀ K g ⧸ H,
          ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
            G (barSmul D τ₀ hsplit K g p.2.out⁻¹ z) :=
          tsum_congr fun ⟨t, s⟩ ↦ hval G hG_inv (s, t)
    _ = ∑' _ : B, ∑' s : GammaBar D τ₀ K g ⧸ H,
          ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
            G (barSmul D τ₀ hsplit K g s.out⁻¹ z) :=
          Summable.tsum_sigma' (fun t ↦ hsumG_sig.comp_injective (hinj t)) hsumG_sig
    _ = (Nat.card B : ℂ) * ∑' s : GammaBar D τ₀ K g ⧸ H,
          ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
            G (barSmul D τ₀ hsplit K g s.out⁻¹ z) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

lemma integral_conjOrbitFundDomain_finite_stab (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    (H : Subgroup (GammaBar D τ₀ K g)) [Finite H]
    {G : UpperHalfPlane → ℂ} (hG_cont : Continuous G)
    (hG_inv : ∀ h : H, ∀ w, G (barSmul D τ₀ hsplit K g h.1 w) = G w)
    (hsum : Summable fun r : GammaBar D τ₀ K g ⧸ H ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
        ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖) :
    Integrable G ∧
      ∫ z : UpperHalfPlane, G z =
        (Nat.card H : ℂ) * ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H, G w := by
  have hbot : (⊥ : Subgroup (GammaBar D τ₀ K g)) ≤ H := bot_le
  have hsub : (⊥ : Subgroup (GammaBar D τ₀ K g)).subgroupOf H = ⊥ := by
    ext x; simp
  have _ : Finite (H ⧸ (⊥ : Subgroup (GammaBar D τ₀ K g)).subgroupOf H) := by
    rw [hsub]; exact Finite.of_equiv H QuotientGroup.quotientBot.toEquiv.symm
  have hcard : Nat.card (H ⧸ (⊥ : Subgroup (GammaBar D τ₀ K g)).subgroupOf H) = Nat.card H := by
    rw [hsub]; exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
  obtain ⟨hsum₀, hmul₀⟩ := conjOrbitFundDomain_subgroup_index_mul D τ₀ hF hindef hsplit 𝒪 hKo hK g
    hbot hG_cont hG_inv hsum
  let eqvG : (GammaBar D τ₀ K g ⧸ (⊥ : Subgroup (GammaBar D τ₀ K g))) ≃ GammaBar D τ₀ K g :=
    QuotientGroup.quotientBot.toEquiv.trans (Equiv.inv (GammaBar D τ₀ K g))
  have hbot_inv (q : GammaBar D τ₀ K g) : (eqvG.symm q).out⁻¹ = q := by
    have hrel : (eqvG.symm q).out⁻¹ * q⁻¹ ∈ (⊥ : Subgroup (GammaBar D τ₀ K g)) := by
      have : QuotientGroup.mk (eqvG.symm q).out = (QuotientGroup.mk q⁻¹ : GammaBar D τ₀ K g ⧸ ⊥) := by
        rw [QuotientGroup.out_eq']; rfl
      exact QuotientGroup.eq.mp this
    rw [Subgroup.mem_bot] at hrel
    exact (eq_inv_of_mul_eq_one_left hrel).trans (inv_inv q)
  have hsumG : Summable fun q : GammaBar D τ₀ K g ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g, ‖G (barSmul D τ₀ hsplit K g q z)‖ :=
    (eqvG.symm.summable_iff.mpr hsum₀).congr fun q ↦ by simp only [Function.comp_apply, hbot_inv]
  have hF_dom := quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK g
  have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose_spec.1
  have hfin : ∫⁻ z : UpperHalfPlane, ‖G z‖ₑ < ⊤ := by
    rw [lintegral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g]
    have hterm (q : GammaBar D τ₀ K g) :
        ∫⁻ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g, ‖G (barSmul D τ₀ hsplit K g q z)‖ₑ =
          ENNReal.ofReal (∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
            ‖G (barSmul D τ₀ hsplit K g q z)‖) := by
      have hint_q : IntegrableOn (fun z ↦ ‖G (barSmul D τ₀ hsplit K g q z)‖)
          (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g) :=
        (((hG_cont.comp (barSmulHomeo D τ₀ hsplit K g q).continuous).norm).continuousOn.integrableOn_compact
          hKc).mono_set hF_dom
      have h_enorm : ∀ z : UpperHalfPlane,
          ‖G (barSmul D τ₀ hsplit K g q z)‖ₑ = ENNReal.ofReal ‖G (barSmul D τ₀ hsplit K g q z)‖ :=
        fun z ↦ by rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
      simp_rw [h_enorm]
      exact (ofReal_integral_eq_lintegral_ofReal hint_q (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsumG]
    exact ENNReal.ofReal_lt_top
  have hG_int : Integrable G := ⟨hG_cont.aestronglyMeasurable, hfin⟩
  refine ⟨hG_int, ?_⟩
  rw [(integral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g hG_int).2]
  rw [← hcard, ← hmul₀, (conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKo hK g ⊥
    hG_cont hsum₀).2, ← eqvG.symm.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  simp only [hbot_inv]

lemma integral_conjOrbitFundDomain_eq_tile (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    (H₀ : Subgroup (GammaBar D τ₀ K g)) {G : UpperHalfPlane → ℂ} (hG_cont : Continuous G)
    (hG_inv : ∀ h : H₀, ∀ w, G (barSmul D τ₀ hsplit K g h.1 w) = G w)
    (hG_int : IntegrableOn G (conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H₀))
    {S : Set UpperHalfPlane} (hS_meas : MeasurableSet S)
    (hS_disj : Pairwise (Function.onFun Disjoint fun h : H₀ ↦ barSmul D τ₀ hsplit K g h.1 '' S))
    (hS_cov : (⋃ h : H₀, barSmul D τ₀ hsplit K g h.1 '' S) = Set.univ) :
    ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H₀, G w = ∫ u in S, G u := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  have hH₀_cnt : Countable H₀ := inferInstance
  obtain ⟨_, _, hD_meas⟩ := conjOrbitFundDomain_spec D τ₀ hF hindef hsplit 𝒪 hKo hK g H₀
  let D₀ := conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H₀
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g
  let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit K g
  let B (h : H₀) : Set UpperHalfPlane := D₀ ∩ (barSmul D τ₀ hsplit K g h.1 '' S)
  let A (h : H₀) : Set UpperHalfPlane := (barSmul D τ₀ hsplit K g h.1 ⁻¹' D₀) ∩ S
  have hSh_meas (h : H₀) : MeasurableSet (barSmul D τ₀ hsplit K g h.1 '' S) :=
    (barSmulHomeo D τ₀ hsplit K g h.1).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hS_meas
  have hB_meas (h : H₀) : MeasurableSet (B h) := hD_meas.inter (hSh_meas h)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun h₁ h₂ hne ↦
    (hS_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hB_union : (⋃ h : H₀, B h) = D₀ := by
    rw [← Set.inter_iUnion, hS_cov, Set.inter_univ]
  have hA_meas (h : H₀) : MeasurableSet (A h) :=
    ((barSmulHomeo D τ₀ hsplit K g h.1).continuous.measurable hD_meas).inter hS_meas
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun h₁ h₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [A, Set.mem_inter_iff, Set.mem_preimage, D₀, conjOrbitFundDomain,
      Set.mem_iUnion, Set.mem_image, Set.mem_sdiff] at hu1 hu2
    rcases hu1 with ⟨⟨r₁, z₁, ⟨hz₁F, hz₁U⟩, hzu₁⟩, _⟩
    rcases hu2 with ⟨⟨r₂, z₂, ⟨hz₂F, _⟩, hzu₂⟩, _⟩
    have hq := unique_mem_quatFundDomain_of_not_fixed D τ₀ hF hindef hsplit 𝒪 hKo hK g hz₁U
      (q₁ := 1) (q₂ := (h₂.1⁻¹ * r₂.out⁻¹)⁻¹ * (h₁.1⁻¹ * r₁.out⁻¹)) (by simpa using hz₁F) ?_
    · have heq : r₁.out * h₁.1 = r₂.out * h₂.1 := by
        have h' : h₁.1⁻¹ * r₁.out⁻¹ = h₂.1⁻¹ * r₂.out⁻¹ := (inv_mul_eq_one.mp hq.symm).symm
        calc r₁.out * h₁.1 = (h₁.1⁻¹ * r₁.out⁻¹)⁻¹ := by group
          _ = (h₂.1⁻¹ * r₂.out⁻¹)⁻¹ := by rw [h']
          _ = r₂.out * h₂.1 := by group
      have hr : r₁ = r₂ := by
        rw [← QuotientGroup.out_eq' r₁, ← QuotientGroup.out_eq' r₂, QuotientGroup.eq]
        have : r₁.out⁻¹ * r₂.out = h₁.1 * h₂.1⁻¹ :=
          eq_mul_inv_of_mul_eq (by rw [mul_assoc, ← heq]; group)
        rw [this]; exact H₀.mul_mem h₁.2 (H₀.inv_mem h₂.2)
      subst hr
      have : h₁.1 = h₂.1 := mul_left_cancel heq
      exact hne (Subtype.ext this)
    · rw [mul_inv_rev, inv_inv, inv_inv, barSmul_mul]
      have hu1 : u = barSmul D τ₀ hsplit K g (h₁.1⁻¹ * r₁.out⁻¹) z₁ := by
        rw [barSmul_mul, hzu₁, barSmul_inv_smul]
      rw [← hu1, barSmul_mul, ← hzu₂, barSmul_smul_inv]; exact hz₂F
  have hA_union : (⋃ h : H₀, A h) = S \ quatEllipticFixedSet D τ₀ hsplit K g := by
    ext u
    simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_preimage, D₀, conjOrbitFundDomain,
      Set.mem_image, Set.mem_sdiff]
    constructor
    · rintro ⟨h, ⟨r, z, ⟨_, hzU⟩, hz_eq⟩, huS⟩
      refine ⟨huS, fun huU ↦ hzU ?_⟩
      have hz : z = barSmul D τ₀ hsplit K g (r.out * h.1) u := by
        rw [barSmul_mul, ← hz_eq, barSmul_smul_inv]
      rwa [hz, barSmul_mem_quatEllipticFixedSet_iff]
    · rintro ⟨huS, huU⟩
      obtain ⟨q, hqF⟩ := exists_mem_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g u
      let r : GammaBar D τ₀ K g ⧸ H₀ := QuotientGroup.mk q
      have hr_mem : r.out⁻¹ * q ∈ H₀ := QuotientGroup.eq.mp (QuotientGroup.out_eq' r)
      let h : H₀ := ⟨r.out⁻¹ * q, hr_mem⟩
      refine ⟨h, ⟨r, barSmul D τ₀ hsplit K g q u, ⟨hqF, ?_⟩, ?_⟩, huS⟩
      · rwa [barSmul_mem_quatEllipticFixedSet_iff]
      · rw [← barSmul_mul]
  have hpre_eq (h : H₀) : barSmul D τ₀ hsplit K g h.1 ⁻¹' B h = A h := by
    ext u
    simp only [Set.mem_preimage, B, A, Set.mem_inter_iff, Set.mem_image, and_congr_right_iff]
    intro _
    exact ⟨fun ⟨x, hx, heq⟩ ↦ (barSmulHomeo D τ₀ hsplit K g h.1).injective heq ▸ hx,
      fun hu ↦ ⟨u, hu, rfl⟩⟩
  have htile (h : H₀) :
      ∫ w in B h, G w = ∫ u in A h, G u := by
    have he := (barSmulHomeo D τ₀ hsplit K g h.1).toMeasurableEquiv.measurableEmbedding
    have hpre := hpre_eq h
    calc ∫ w in B h, G w
        = ∫ u in A h, G (barSmul D τ₀ hsplit K g h.1 u) := by
            simpa [hpre] using ((measurePreserving_barSmul D τ₀ hsplit K g h.1).setIntegral_preimage_emb
              he G (B h)).symm
      _ = ∫ u in A h, G u := setIntegral_congr_fun (hA_meas h) fun u _ ↦ hG_inv h u
  have htile_norm (h : H₀) :
      ∫⁻ w in B h, ‖G w‖ₑ = ∫⁻ u in A h, ‖G u‖ₑ := by
    have he := (barSmulHomeo D τ₀ hsplit K g h.1).toMeasurableEquiv.measurableEmbedding
    have hpre := hpre_eq h
    calc ∫⁻ w in B h, ‖G w‖ₑ
        = ∫⁻ u in A h, ‖G (barSmul D τ₀ hsplit K g h.1 u)‖ₑ := by
            simpa [hpre] using ((measurePreserving_barSmul D τ₀ hsplit K g h.1).setLIntegral_comp_preimage_emb
              he (fun w ↦ ‖G w‖ₑ) (B h)).symm
      _ = ∫⁻ u in A h, ‖G u‖ₑ := lintegral_congr_ae (ae_restrict_of_forall_mem (hA_meas h) fun u _ ↦ by
            dsimp only; rw [hG_inv h u])
  have hS_int : IntegrableOn G (⋃ h : H₀, A h) := by
    refine ⟨hG_cont.aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    rw [lintegral_iUnion hA_meas hA_disj]
    simp_rw [← htile_norm, ← lintegral_iUnion hB_meas hB_disj, hB_union]
    exact hG_int.2
  have hS_ae : (⋃ h : H₀, A h) =ᵐ[volume] S := by
    rw [hA_union]
    exact MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (fun _ ⟨h, hn⟩ ↦ False.elim (hn h.1)) measure_empty,
       measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩)
         (measure_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK g)⟩
  calc ∫ w in D₀, G w
      = ∫ w in ⋃ h : H₀, B h, G w := by rw [hB_union]
    _ = ∑' h : H₀, ∫ w in B h, G w := integral_iUnion hB_meas hB_disj (hB_union.symm ▸ hG_int)
    _ = ∑' h : H₀, ∫ u in A h, G u := tsum_congr htile
    _ = ∫ u in ⋃ h : H₀, A h, G u := (integral_iUnion hA_meas hA_disj hS_int).symm
    _ = ∫ u in S, G u := setIntegral_congr_set hS_ae

end OrbitalTile

end Lib.HilbertGalois.Carayol
