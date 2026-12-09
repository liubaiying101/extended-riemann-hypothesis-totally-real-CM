module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiBase
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSplit
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiCover
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiLift
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisStarComm

/-!
# Auxiliary Helpers for Multi-Deep-Leg Galois Covers & Split Commutativity

Shared `subst`-safe helpers over `𝒦 = carayolExtraLevelStab` and `carayolDeepSubgroup` used by
`CarayolKugaSatoGalois` and `CarayolKugaSatoGaloisWord`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CommAux

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

local notation "𝓡" => carayolLevelLocRing D d S_bad pkg.r
  (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
local notation "𝒦" => carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
  (pkg.r ^ pkg.i_cut) s a
local notation "ℳ" => carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b

attribute [local instance] finite_quot_carayolDeepSubgroup

lemma carayol_shift_q_leg_stab_scale {N : Subgroup 𝒦} {γ_s γ_leg : carayolSimilAdelic D d}
    (hs_stab : ∀ u ∈ ℳ, u * γ_s.val.val ∈ ℳ) (hl_stab : ∀ u ∈ ℳ, u * γ_leg.val.val ∈ ℳ)
    (hs_sc : ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal γ_s = (μ : ℚ))
    (hl_sc : ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal γ_leg = (μ : ℚ)) (q : 𝒦 ⧸ N) :
    (∀ u ∈ ℳ, u * (γ_s * (q.out.1 * γ_leg)).val.val ∈ ℳ) ∧
    (∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ_s * (q.out.1 * γ_leg)) = (μ : ℚ)) := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have heq : u * (γ_s * (q.out.1 * γ_leg)).val.val = ((u * γ_s.val.val) * q.out.1.val.val) * γ_leg.val.val :=
      carayolAdelicAlg_ext fun _ ↦ by simp only [Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
    rw [heq]; exact hl_stab _ (q.out.2.1.2.1 _ (hs_stab u hu)).1
  · obtain ⟨μ₁, h₁, hs₁⟩ := hs_sc; obtain ⟨μ₂, h₂, hs₂⟩ := hl_sc
    refine ⟨μ₁ * μ₂, Nat.mul_pos h₁ h₂, ?_⟩
    rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, hs₁, q.out.2.1.1, one_mul, hs₂, Nat.cast_mul]

lemma carayol_deep_conj_one_mem {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hdvd : M₁ ∣ M₂)
    {n : 𝒦} (hn : n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM₂)
    {γ : carayolSimilAdelic D d} (hγ : γ = 1) :
    ∃ hmem : γ⁻¹ * n.1 * γ ∈ 𝒦,
      (⟨γ⁻¹ * n.1 * γ, hmem⟩ : 𝒦) ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
        (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM₁ := by
  subst hγ; refine ⟨by rw [inv_one, one_mul, mul_one]; exact n.2, ?_⟩
  have h : (⟨(1 : carayolSimilAdelic D d)⁻¹ * n.1 * 1, by rw [inv_one, one_mul, mul_one]; exact n.2⟩ : 𝒦) = n :=
    Subtype.ext (by dsimp only; rw [inv_one, one_mul, mul_one])
  rw [h]; exact carayolDeepSubgroup_mono pkg hM₁ hM₂ hdvd hn

lemma carayol_deep_conj_deep_eq {M₁ M₁' M_γ M_lev : ℕ} (hM₁ : 0 < M₁) (hM₁' : 0 < M₁')
    (hMeq : M₁' = M₁) (hM_γ : 0 < M_γ) (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    {γ γ₀ : carayolSimilAdelic D d} (hγ : γ = γ₀)
    (hγ_int : (M_γ : ℕ) • γ₀.val.val ∈ adelicCarayolOrder 𝒪 d)
    (hγinv_int : (M_γ : ℕ) • (γ₀⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d)
    {n : 𝒦} (hn : n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos hM₁ (Nat.mul_pos hM_γ hM_γ)) hM_lev)) :
    ∃ hmem : γ⁻¹ * n.1 * γ ∈ 𝒦,
      (⟨γ⁻¹ * n.1 * γ, hmem⟩ : 𝒦) ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
        (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM₁' := by
  subst hγ; subst hMeq
  exact carayolDeepSubgroup_conj_deep pkg hM₁ hM_γ hM_lev hlev_base hlev_extra γ hγ_int hγinv_int hn

private lemma star_bij_aux (sp₁ : CarayolSplitPlaceDatum pkg s a)
    {p₂ f₂ : ℕ} {b₂ : ℤ} (hp₂ : p₂.Prime)
    (hdvd₂ : (p₂ : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b₂ : 𝓞 _)) * (star (carayolHalfInt F d) - (b₂ : 𝓞 _)))
    (hcop₂ : IsCoprime (carayolHalfInt F d - (b₂ : 𝓞 _)) (star (carayolHalfInt F d) - (b₂ : 𝓞 _)))
    {w₂ : New.FinPlace (cmCompositum F d)} (hw : w₂ = star sp₁.w)
    (hs₂ : star w₂ ≠ w₂) [Fintype (CarayolDim1Subspace (w₂.below F))]
    (φ₂ : D.atFinPlace (w₂.below F) ≃ₐ[New.LocField (w₂.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (w₂.below F)))
    (hφw₂ : ∀ z : carayolLocalAlg D (cmCompositum F d) w₂,
      z ∈ localCarayolOrder 𝒪 d w₂ ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ z i j ∈ New.LocInt w₂)
    (hKi₂ : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w₂ → w' ≠ star w₂ →
        ∃ k₀ ∈ 𝒦, carayolEvalAtE D (cmCompositum F d) w' u.val.val = carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) w₂ u.val.val ∈ localCarayolOrder 𝒪 d w₂ →
      carayolEvalAtE D (cmCompositum F d) w₂ (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w₂ → u ∈ 𝒦)
    (hKo₂ : ∀ k ∈ 𝒦, carayolEvalAtE D (cmCompositum F d) w₂ k.val.val ∈ localCarayolOrder 𝒪 d w₂ ∧
      carayolEvalAtE D (cmCompositum F d) w₂ (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w₂) :
    let h₁ := fun L : CarayolDim1Subspace (sp₁.w.below F) ↦
      carayolHeckeIsogElem (f := sp₁.f) sp₁.hp sp₁.hdvd sp₁.hcop sp₁.w sp₁.hstar sp₁.φ_v L.1
    let h₂ := fun L : CarayolDim1Subspace (w₂.below F) ↦
      carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ w₂ hs₂ φ₂ L.1
    ∃ σ : CarayolDim1Subspace (sp₁.w.below F) × CarayolDim1Subspace (w₂.below F) ≃
        CarayolDim1Subspace (w₂.below F) × CarayolDim1Subspace (sp₁.w.below F),
      ∀ p, (h₂ (σ p).1 * h₁ (σ p).2)⁻¹ * (h₁ p.1 * h₂ p.2) ∈ 𝒦 := by
  subst hw
  exact carayolLevelCover_maxCompact_star_bijection (f₁ := sp₁.f) (f₂ := f₂)
    sp₁.hp sp₁.hdvd sp₁.hcop hp₂ hdvd₂ hcop₂ sp₁.w sp₁.hstar sp₁.hw_q sp₁.φ_v sp₁.hφ_w
    hs₂ φ₂ hφw₂ sp₁.hK_in sp₁.hK_out hKi₂ hKo₂

lemma carayol_star_bij_of_datum (sp₁ sp₂ : CarayolSplitPlaceDatum pkg s a) (hw : sp₂.w = star sp₁.w) :
    let h₁ := fun L : CarayolDim1Subspace (sp₁.w.below F) ↦
      carayolHeckeIsogElem (f := sp₁.f) sp₁.hp sp₁.hdvd sp₁.hcop sp₁.w sp₁.hstar sp₁.φ_v L.1
    let h₂ := fun L : CarayolDim1Subspace (sp₂.w.below F) ↦
      carayolHeckeIsogElem (f := sp₂.f) sp₂.hp sp₂.hdvd sp₂.hcop sp₂.w sp₂.hstar sp₂.φ_v L.1
    ∃ σ : CarayolDim1Subspace (sp₁.w.below F) × CarayolDim1Subspace (sp₂.w.below F) ≃
        CarayolDim1Subspace (sp₂.w.below F) × CarayolDim1Subspace (sp₁.w.below F),
      ∀ p, (h₂ (σ p).1 * h₁ (σ p).2)⁻¹ * (h₁ p.1 * h₂ p.2) ∈ 𝒦 := by
  exact star_bij_aux sp₁ sp₂.hp sp₂.hdvd sp₂.hcop hw sp₂.hstar sp₂.φ_v sp₂.hφ_w sp₂.hK_in sp₂.hK_out

lemma carayol_leg_pair_stab_scale {N : Subgroup 𝒦} {A B : Type}
    (fA : A → carayolSimilAdelic D d) (fB : B → carayolSimilAdelic D d)
    (hfA : ∀ a, (∀ u ∈ ℳ, u * (fA a).val.val ∈ ℳ) ∧ ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (fA a) = (μ : ℚ))
    (hfB : ∀ b, (∀ u ∈ ℳ, u * (fB b).val.val ∈ ℳ) ∧ ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (fB b) = (μ : ℚ))
    (p : A × (𝒦 ⧸ N) × B) :
    (∀ u ∈ ℳ, u * (fA p.1 * (p.2.1.out.1 * fB p.2.2)).val.val ∈ ℳ) ∧
    (∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (fA p.1 * (p.2.1.out.1 * fB p.2.2)) = (μ : ℚ)) :=
  carayol_shift_q_leg_stab_scale (hfA p.1).1 (hfB p.2.2).1 (hfA p.1).2 (hfB p.2.2).2 p.2.1

private lemma nl_abs {K : Subgroup (carayolSimilAdelic D d)}
    {N_big N_s1 : Subgroup K} [N_big.Normal] {A B : Type} {legs : B → carayolSimilAdelic D d}
    (hN1_le : N_s1 ≤ carayolLegCore K legs) (γ_pre : A → carayolSimilAdelic D d)
    (hpre : ∀ a (m : K), m ∈ N_big → ∃ hmem : (γ_pre a)⁻¹ * m.1 * γ_pre a ∈ K, (⟨(γ_pre a)⁻¹ * m.1 * γ_pre a, hmem⟩ : K) ∈ N_s1)
    (n : K) (hn : n ∈ N_big) (q : K) (p : A × (K ⧸ N_s1) × B) :
    (q.1 * (γ_pre p.1 * (p.2.1.out.1 * legs p.2.2)))⁻¹ * n.1 * (q.1 * (γ_pre p.1 * (p.2.1.out.1 * legs p.2.2))) ∈ K := by
  have hq := ‹N_big.Normal›.conj_mem n hn q⁻¹
  obtain ⟨hmem, hm⟩ := hpre p.1 _ hq
  have hc := hN1_le hm p.2.1.out p.2.2
  have hq_val : (q⁻¹ * n * (q⁻¹)⁻¹).1 = q.1⁻¹ * n.1 * q.1 := by
    rw [inv_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  have heq : (p.2.1.out.1 * legs p.2.2)⁻¹ * (⟨(γ_pre p.1)⁻¹ * (q⁻¹ * n * (q⁻¹)⁻¹).1 * γ_pre p.1, hmem⟩ : K).1 * (p.2.1.out.1 * legs p.2.2) =
      (q.1 * (γ_pre p.1 * (p.2.1.out.1 * legs p.2.2)))⁻¹ * n.1 * (q.1 * (γ_pre p.1 * (p.2.1.out.1 * legs p.2.2))) := by
    dsimp only; rw [hq_val]; simp only [_root_.mul_inv_rev, mul_assoc]
  rwa [heq] at hc

lemma carayol_legCore_sum_elim {K : Subgroup (carayolSimilAdelic D d)}
    {N_big N_s1 N_s2 : Subgroup K} [N_big.Normal] {A₁ B₁ A₂ B₂ : Type}
    {legs₁ : B₁ → carayolSimilAdelic D d} {legs₂ : B₂ → carayolSimilAdelic D d}
    (hN1_le : N_s1 ≤ carayolLegCore K legs₁) (hN2_le : N_s2 ≤ carayolLegCore K legs₂)
    (γ_pre1 : A₁ → carayolSimilAdelic D d) (γ_pre2 : A₂ → carayolSimilAdelic D d)
    (hpre1 : ∀ a (m : K), m ∈ N_big → ∃ hmem : (γ_pre1 a)⁻¹ * m.1 * γ_pre1 a ∈ K, (⟨(γ_pre1 a)⁻¹ * m.1 * γ_pre1 a, hmem⟩ : K) ∈ N_s1)
    (hpre2 : ∀ a (m : K), m ∈ N_big → ∃ hmem : (γ_pre2 a)⁻¹ * m.1 * γ_pre2 a ∈ K, (⟨(γ_pre2 a)⁻¹ * m.1 * γ_pre2 a, hmem⟩ : K) ∈ N_s2)
    (γ₀_leg : (A₁ × (K ⧸ N_s1) × B₁) ⊕ (A₂ × (K ⧸ N_s2) × B₂) → carayolSimilAdelic D d)
    (hγ : γ₀_leg = Sum.elim (fun p : A₁ × (K ⧸ N_s1) × B₁ ↦ γ_pre1 p.1 * (p.2.1.out.1 * legs₁ p.2.2))
      (fun p : A₂ × (K ⧸ N_s2) × B₂ ↦ γ_pre2 p.1 * (p.2.1.out.1 * legs₂ p.2.2))) :
    N_big ≤ carayolLegCore K γ₀_leg := by
  subst hγ; intro n hn q l
  cases l with
  | inl p => exact nl_abs hN1_le γ_pre1 hpre1 n hn q p
  | inr p => exact nl_abs hN2_le γ_pre2 hpre2 n hn q p

lemma carayol_legCore_one_mem {K : Subgroup (carayolSimilAdelic D d)} {N_b : Subgroup K}
    {I : Type} {legs : I → carayolSimilAdelic D d} (hNl : N_b ≤ carayolLegCore K legs)
    (l : I) (n : K) (hn : n ∈ N_b) : (legs l)⁻¹ * n.1 * legs l ∈ K := by
  have h := hNl hn 1 l
  rwa [show ((1 : K).1 * legs l) = legs l from one_mul _] at h

lemma carayol_deep_le_legCore_of_eq (sp : CarayolSplitPlaceDatum pkg s a) {M_lev M_s : ℕ}
    (hM_lev : 0 < M_lev) (hMs : 0 < M_s) (hMeq : M_s = sp.M_γ * sp.M_γ * M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    {N_s : Subgroup 𝒦} (hNs : N_s = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
      (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hMs) :
    N_s ≤ carayolLegCore 𝒦 sp.legs := by
  subst hNs; subst hMeq; exact sp.deep_le_legCore hM_lev hlev_base hlev_extra

lemma carayol_multiDeep_isGaloisCovering_of_eq (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {I_deep I_leg : Type} [Finite I_deep] [Finite I_leg]
    {N_b : Subgroup 𝒦} [N_b.Normal] [Finite (𝒦 ⧸ N_b)] (hNb : N_b = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
      (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big)
    {M₀_d : I_deep → ℕ} (hM₀_d : ∀ s_d, 0 < M₀_d s_d)
    {γ₀_d : I_deep → carayolSimilAdelic D d} {γ₀_leg : I_leg → carayolSimilAdelic D d}
    (hγ₀d_stab : ∀ s_d, ∀ u ∈ ℳ, u * (γ₀_d s_d).val.val ∈ ℳ)
    (hγ₀d_scale : ∀ s_d, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_d s_d) = (μ : ℚ))
    (hγ₀l_stab : ∀ i, ∀ u ∈ ℳ, u * (γ₀_leg i).val.val ∈ ℳ)
    (hγ₀l_scale : ∀ i, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_leg i) = (μ : ℚ))
    (hNd_le : ∀ s_d, ∀ n ∈ N_b, ∃ hmem : (γ₀_d s_d)⁻¹ * n.1 * γ₀_d s_d ∈ 𝒦,
      (⟨(γ₀_d s_d)⁻¹ * n.1 * γ₀_d s_d, hmem⟩ : 𝒦) ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
        (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) (hM₀_d s_d))
    (hNl_le : N_b ≤ carayolLegCore 𝒦 γ₀_leg)
    (C : CarayolMultiDeepClosure L hR_alg ν hM_big
      (fun p : (𝒦 ⧸ N_b) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 N_b γ₀_d)
      (carayolSimilTowerPairs 𝒦 N_b γ₀_leg)) :
    ∃ deck : (FiniteGrp.of (𝒦 ⧸ N_b)).toGrp →* CategoryTheory.End C.scheme,
      (∀ (κ : 𝒦) (pt : CarayolSimilModuliPoint F D d ν), C.point pt ≫ (deck ⟦κ⟧).asHom = C.point (pt.act κ⁻¹.1)) ∧
      New.Variety.IsGaloisCovering (C.proj none ≫ L.deepToKugaSato ν hM_big) deck := by
  subst hNb
  exact carayolMultiDeepClosure_isGaloisCovering hF2 L hR_alg ν hM_big hK_open hNeat hα_unit
    hM₀_d hγ₀d_stab hγ₀d_scale hγ₀l_stab hγ₀l_scale hNd_le hNl_le C

lemma carayol_multiDeep_liftToDeep_of_eq (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big M_s : ℕ} (hM_big : 0 < M_big) (hM_s hM_s' : 0 < M_s)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {I_deep I_leg I_s : Type} [Finite I_deep] [Finite I_leg] [Finite I_s]
    {N_b N_s : Subgroup 𝒦} [Finite (𝒦 ⧸ N_b)] [Finite (𝒦 ⧸ N_s)]
    (hNb : N_b = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
      (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big)
    (hNs : N_s = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
      (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_s)
    {M₀_d : I_deep → ℕ} (hM₀_d : ∀ s_d, 0 < M₀_d s_d)
    {γ₀_d : I_deep → carayolSimilAdelic D d} {γ₀_leg : I_leg → carayolSimilAdelic D d} {γ_s : I_s → carayolSimilAdelic D d}
    (W' : CarayolMultiDeepClosure L hR_alg ν hM_big (fun p : (𝒦 ⧸ N_b) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 N_b γ₀_d) (carayolSimilTowerPairs 𝒦 N_b γ₀_leg))
    (C : CarayolDeepGraphClosure L hR_alg ν hM_s' (carayolSimilTowerPairs 𝒦 N_s γ_s))
    (γ_shift : carayolSimilAdelic D d) (s_d : I_deep) (hM_eq : M₀_d s_d = M_s) (hγ_d_eq : γ₀_d s_d = γ_shift)
    (j_of : (𝒦 ⧸ N_s) × I_s → I_leg) (hγ_l_eq : ∀ qi, γ₀_leg (j_of qi) = γ_shift * (qi.1.out.1 * γ_s qi.2))
    (hNd_s : ∀ n ∈ N_b, ∃ hmem : γ_shift⁻¹ * n.1 * γ_shift ∈ 𝒦, (⟨γ_shift⁻¹ * n.1 * γ_shift, hmem⟩ : 𝒦) ∈ N_s)
    (hNl_s : ∀ qi, ∀ n ∈ N_b, (γ₀_leg (j_of qi))⁻¹ * n.1 * γ₀_leg (j_of qi) ∈ 𝒦) :
    ∃ f : W'.scheme ⟶ C.scheme, ∀ pt, W'.point pt ≫ f = C.point (pt.act γ_shift) := by
  subst hNb; subst hNs
  have hp : hM_s' = hM_s := Subsingleton.elim _ _; cases hp
  exact carayolMultiDeepClosure_liftToDeep L hR_alg ν hM_big hM_s hM₀_d W' C γ_shift s_d hM_eq hγ_d_eq j_of hγ_l_eq hNd_s hNl_s

end CommAux

end Lib.HilbertGalois.Carayol
