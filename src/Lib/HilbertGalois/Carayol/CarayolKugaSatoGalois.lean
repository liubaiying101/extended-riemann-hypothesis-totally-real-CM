module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSplit
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisCommAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisPerm
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisStarAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal

/-!
# Split-Place Hecke Commutativity from Galois Graph Covers

Exports `CarayolKugaSatoGaloisSplit` together with unconditional correspondence commutativity:
1. `carayol_splitCover_commute_TS`: `Commute T S` within any single split-place cover.
2. `carayol_splitCovers_commute`: pairwise commutativity
   `Commute T₁ T₂ ∧ Commute T₁ S₂ ∧ Commute S₁ T₂ ∧ Commute S₁ S₂` for any two good split places
   `sp₁, sp₂` (`sp₁.w.below F ≠ sp₂.w.below F`, `sp₂.w = star sp₁.w`, or `sp₁ = sp₂`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitCommutativity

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

private lemma splitCover_comm_gen {ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    (hF2 : 2 ≤ Module.finrank ℚ F) (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {M_lev : ℕ} (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    (sp₁ : CarayolSplitPlaceDatum pkg s a) {N₁ : Subgroup 𝒦} [Finite (𝒦 ⧸ N₁)]
    (hN₁ : N₁ = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos sp₁.hM_γ sp₁.hM_γ) hM_lev))
    (C₁ : CarayolDeepGraphClosure L hR_alg ν (Nat.mul_pos (Nat.mul_pos sp₁.hM_γ sp₁.hM_γ) hM_lev)
      (carayolSimilTowerPairs 𝒦 N₁ sp₁.legs))
    (G₁ : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp₁.w)
    (hW₁ : G₁.W = C₁.scheme) (hπ₁ : ∀ pt, C₁.point pt ≫ (eqToHom hW₁.symm ≫ G₁.π₁) = L.datumPt hR_alg ν pt)
    (sp₂ : CarayolSplitPlaceDatum pkg s a) {N₂ : Subgroup 𝒦} [Finite (𝒦 ⧸ N₂)]
    (hN₂ : N₂ = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos sp₂.hM_γ sp₂.hM_γ) hM_lev))
    (C₂ : CarayolDeepGraphClosure L hR_alg ν (Nat.mul_pos (Nat.mul_pos sp₂.hM_γ sp₂.hM_γ) hM_lev)
      (carayolSimilTowerPairs 𝒦 N₂ sp₂.legs))
    (G₂ : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp₂.w)
    (hW₂ : G₂.W = C₂.scheme) (hπ₂ : ∀ pt, C₂.point pt ≫ (eqToHom hW₂.symm ≫ G₂.π₁) = L.datumPt hR_alg ν pt)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (k₁ : ι₁ → CarayolLegIdx (CarayolDim1Subspace (sp₁.w.below F)) Unit)
    (k₂ : ι₂ → CarayolLegIdx (CarayolDim1Subspace (sp₂.w.below F)) Unit)
    (u₁ : ι₁ → (G₁.W ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν))
    (hu₁ : ∀ pt i, C₁.point pt ≫ (eqToHom hW₁.symm ≫ u₁ i) = L.datumPt hR_alg ν (pt.act (sp₁.legs (k₁ i))))
    (u₂ : ι₂ → (G₂.W ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν))
    (hu₂ : ∀ pt j, C₂.point pt ≫ (eqToHom hW₂.symm ≫ u₂ j) = L.datumPt hR_alg ν (pt.act (sp₂.legs (k₂ j))))
    (σ : ι₁ × ι₂ ≃ ι₂ × ι₁)
    (hcross : ∀ p : ι₁ × ι₂,
      (sp₂.legs (k₂ (σ p).1) * sp₁.legs (k₁ (σ p).2))⁻¹ * (sp₁.legs (k₁ p.1) * sp₂.legs (k₂ p.2)) ∈ 𝒦)
    {n : ℕ} {Op₁ Op₂ : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).obj
        (.op (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)))}
    (hOp₁ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G₁.π₁ u₁ Op₁)
    (hOp₂ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G₂.π₁ u₂ Op₂) :
    Commute Op₁ Op₂ := by
  classical
  let M₁ := sp₁.M_γ * sp₁.M_γ * M_lev; let hM₁ := Nat.mul_pos (Nat.mul_pos sp₁.hM_γ sp₁.hM_γ) hM_lev
  let M₂ := sp₂.M_γ * sp₂.M_γ * M_lev; let hM₂ := Nat.mul_pos (Nat.mul_pos sp₂.hM_γ sp₂.hM_γ) hM_lev
  let hM_big := Nat.mul_pos (Nat.mul_pos hM₂ (Nat.mul_pos sp₁.hM_γ sp₁.hM_γ)) hM_lev
  let N_big := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big
  have _ : Finite (𝒦 ⧸ N_big) := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b hM_big
  have _ : N_big.Normal := carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big
  let I_deep := Unit ⊕ Unit ⊕ ι₁ ⊕ ι₂
  let M₀_d : I_deep → ℕ := Sum.elim (fun _ ↦ M₁) (Sum.elim (fun _ ↦ M₂) (Sum.elim (fun _ ↦ M₂) (fun _ ↦ M₁)))
  have hM₀_d : ∀ s_d, 0 < M₀_d s_d :=
    Sum.rec (fun _ ↦ hM₁) (Sum.rec (fun _ ↦ hM₂) (Sum.rec (fun _ ↦ hM₂) (fun _ ↦ hM₁)))
  let γ₀_d : I_deep → carayolSimilAdelic D d :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (Sum.elim (fun i ↦ sp₁.legs (k₁ i)) (fun j ↦ sp₂.legs (k₂ j))))
  let γ_pre1 : Unit ⊕ ι₂ → carayolSimilAdelic D d := Sum.elim (fun _ ↦ 1) (fun j ↦ sp₂.legs (k₂ j))
  let γ_pre2 : Unit ⊕ ι₁ → carayolSimilAdelic D d := Sum.elim (fun _ ↦ 1) (fun i ↦ sp₁.legs (k₁ i))
  let γ₀_leg := Sum.elim
    (fun p : (Unit ⊕ ι₂) × (𝒦 ⧸ N₁) × CarayolLegIdx (CarayolDim1Subspace (sp₁.w.below F)) Unit ↦
      γ_pre1 p.1 * (p.2.1.out.1 * sp₁.legs p.2.2))
    (fun p : (Unit ⊕ ι₁) × (𝒦 ⧸ N₂) × CarayolLegIdx (CarayolDim1Subspace (sp₂.w.below F)) Unit ↦
      γ_pre2 p.1 * (p.2.1.out.1 * sp₂.legs p.2.2))
  have h1_stab : ∀ u ∈ ℳ, u * (1 : carayolSimilAdelic D d).val.val ∈ ℳ := fun u hu ↦ by
    rw [show (1 : carayolSimilAdelic D d).val.val = 1 from rfl, mul_one]; exact hu
  have h1_sc : ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (1 : carayolSimilAdelic D d) = (μ : ℚ) :=
    ⟨1, one_pos, by rw [Nat.cast_one]; exact carayolSimil_scaleVal_one (F := F) (D := D) (d := d)⟩
  have hγ₀d_stab : ∀ s_d, ∀ u ∈ ℳ, u * (γ₀_d s_d).val.val ∈ ℳ :=
    Sum.rec (fun _ ↦ h1_stab) (Sum.rec (fun _ ↦ h1_stab)
      (Sum.rec (fun i ↦ sp₁.legs_stab (k₁ i)) (fun j ↦ sp₂.legs_stab (k₂ j))))
  have hγ₀d_scale : ∀ s_d, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_d s_d) = (μ : ℚ) :=
    Sum.rec (fun _ ↦ h1_sc) (Sum.rec (fun _ ↦ h1_sc)
      (Sum.rec (fun i ↦ sp₁.legs_scale (k₁ i)) (fun j ↦ sp₂.legs_scale (k₂ j))))
  have hpre1_ss : ∀ a', (∀ u ∈ ℳ, u * (γ_pre1 a').val.val ∈ ℳ) ∧ ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ_pre1 a') = (μ : ℚ) :=
    Sum.rec (fun _ ↦ ⟨h1_stab, h1_sc⟩) (fun j ↦ ⟨sp₂.legs_stab (k₂ j), sp₂.legs_scale (k₂ j)⟩)
  have hpre2_ss : ∀ a', (∀ u ∈ ℳ, u * (γ_pre2 a').val.val ∈ ℳ) ∧ ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ_pre2 a') = (μ : ℚ) :=
    Sum.rec (fun _ ↦ ⟨h1_stab, h1_sc⟩) (fun i ↦ ⟨sp₁.legs_stab (k₁ i), sp₁.legs_scale (k₁ i)⟩)
  have hγ₀l_all : ∀ a', (∀ u ∈ ℳ, u * (γ₀_leg a').val.val ∈ ℳ) ∧ ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_leg a') = (μ : ℚ) :=
    Sum.rec
      (carayol_leg_pair_stab_scale γ_pre1 sp₁.legs hpre1_ss (fun idx ↦ ⟨sp₁.legs_stab idx, sp₁.legs_scale idx⟩))
      (carayol_leg_pair_stab_scale γ_pre2 sp₂.legs hpre2_ss (fun idx ↦ ⟨sp₂.legs_stab idx, sp₂.legs_scale idx⟩))
  let hM₁' := Nat.mul_pos (Nat.mul_pos hM₁ (Nat.mul_pos sp₂.hM_γ sp₂.hM_γ)) hM_lev
  have hNd_big_swap : ∀ n ∈ N_big, n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM₁' := fun n hn ↦
    carayolDeepSubgroup_mono pkg hM₁' hM_big ⟨1, by ring⟩ hn
  have hn_shift : ∀ s_d, ∀ n ∈ N_big, ∃ hmem : (γ₀_d s_d)⁻¹ * n.1 * γ₀_d s_d ∈ 𝒦,
      (⟨(γ₀_d s_d)⁻¹ * n.1 * γ₀_d s_d, hmem⟩ : 𝒦) ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
        (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) (hM₀_d s_d) := by
    intro s_d n hn; cases s_d with
    | inl u =>
      exact carayol_deep_conj_one_mem (hM₀_d (.inl u)) hM_big
        ⟨sp₂.M_γ * sp₂.M_γ * M_lev, by change M₂ * (sp₁.M_γ * sp₁.M_γ) * M_lev = M₁ * _; dsimp only [M₁, M₂]; ring⟩ hn rfl
    | inr x => cases x with
      | inl u =>
        exact carayol_deep_conj_one_mem (hM₀_d (.inr (.inl u))) hM_big
          ⟨sp₁.M_γ * sp₁.M_γ * M_lev, by change M₂ * (sp₁.M_γ * sp₁.M_γ) * M_lev = M₂ * _; dsimp only [M₂]; ring⟩ hn rfl
      | inr x => cases x with
        | inl i =>
          exact carayol_deep_conj_deep_eq (M₁ := M₂) (M₁' := M₀_d (.inr (.inr (.inl i))))
            (M_γ := sp₁.M_γ) (M_lev := M_lev) hM₂ (hM₀_d (.inr (.inr (.inl i)))) rfl sp₁.hM_γ hM_lev
            hlev_base hlev_extra (γ := γ₀_d (.inr (.inr (.inl i)))) (γ₀ := sp₁.legs (k₁ i)) rfl
            ((adelicCarayolOrder 𝒪 d).nsmul_mem (sp₁.legs_mem_order _) _) (sp₁.legs_inv_ann _) hn
        | inr j =>
          exact carayol_deep_conj_deep_eq (M₁ := M₁) (M₁' := M₀_d (.inr (.inr (.inr j))))
            (M_γ := sp₂.M_γ) (M_lev := M_lev) hM₁ (hM₀_d (.inr (.inr (.inr j)))) rfl sp₂.hM_γ hM_lev
            hlev_base hlev_extra (γ := γ₀_d (.inr (.inr (.inr j)))) (γ₀ := sp₂.legs (k₂ j)) rfl
            ((adelicCarayolOrder 𝒪 d).nsmul_mem (sp₂.legs_mem_order _) _) (sp₂.legs_inv_ann _) (hNd_big_swap n hn)
  have hN1_le : N₁ ≤ carayolLegCore 𝒦 sp₁.legs :=
    carayol_deep_le_legCore_of_eq sp₁ hM_lev hM₁ rfl hlev_base hlev_extra hN₁
  have hN2_le : N₂ ≤ carayolLegCore 𝒦 sp₂.legs :=
    carayol_deep_le_legCore_of_eq sp₂ hM_lev hM₂ rfl hlev_base hlev_extra hN₂
  have hpre1 : ∀ a' (m : 𝒦), m ∈ N_big → ∃ hmem : (γ_pre1 a')⁻¹ * m.1 * γ_pre1 a' ∈ 𝒦,
      (⟨(γ_pre1 a')⁻¹ * m.1 * γ_pre1 a', hmem⟩ : 𝒦) ∈ N₁ := by
    intro a' m hm; cases a' with
    | inl _ =>
      exact hN₁.symm ▸ carayol_deep_conj_one_mem hM₁ hM_big
        ⟨sp₂.M_γ * sp₂.M_γ * M_lev, by change M₂ * (sp₁.M_γ * sp₁.M_γ) * M_lev = M₁ * _; dsimp only [M₁, M₂]; ring⟩ hm rfl
    | inr j =>
      exact hN₁.symm ▸ carayol_deep_conj_deep_eq (M₁ := M₁) (M₁' := M₁) (M_γ := sp₂.M_γ) (M_lev := M_lev)
        hM₁ hM₁ rfl sp₂.hM_γ hM_lev hlev_base hlev_extra (γ := γ_pre1 (.inr j)) (γ₀ := sp₂.legs (k₂ j)) rfl
        ((adelicCarayolOrder 𝒪 d).nsmul_mem (sp₂.legs_mem_order _) _) (sp₂.legs_inv_ann _) (hNd_big_swap m hm)
  have hpre2 : ∀ a' (m : 𝒦), m ∈ N_big → ∃ hmem : (γ_pre2 a')⁻¹ * m.1 * γ_pre2 a' ∈ 𝒦,
      (⟨(γ_pre2 a')⁻¹ * m.1 * γ_pre2 a', hmem⟩ : 𝒦) ∈ N₂ := by
    intro a' m hm; cases a' with
    | inl _ =>
      exact hN₂.symm ▸ carayol_deep_conj_one_mem hM₂ hM_big
        ⟨sp₁.M_γ * sp₁.M_γ * M_lev, by change M₂ * (sp₁.M_γ * sp₁.M_γ) * M_lev = M₂ * _; dsimp only [M₂]; ring⟩ hm rfl
    | inr i =>
      exact hN₂.symm ▸ carayol_deep_conj_deep_eq (M₁ := M₂) (M₁' := M₂) (M_γ := sp₁.M_γ) (M_lev := M_lev)
        hM₂ hM₂ rfl sp₁.hM_γ hM_lev hlev_base hlev_extra (γ := γ_pre2 (.inr i)) (γ₀ := sp₁.legs (k₁ i)) rfl
        ((adelicCarayolOrder 𝒪 d).nsmul_mem (sp₁.legs_mem_order _) _) (sp₁.legs_inv_ann _) hm
  have hNl_le : N_big ≤ carayolLegCore 𝒦 γ₀_leg :=
    carayol_legCore_sum_elim hN1_le hN2_le γ_pre1 γ_pre2 hpre1 hpre2 γ₀_leg rfl
  let W' : CarayolMultiDeepClosure L hR_alg ν hM_big (fun p : (𝒦 ⧸ N_big) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 N_big γ₀_d) (carayolSimilTowerPairs 𝒦 N_big γ₀_leg) := Nonempty.some inferInstance
  have _ : IsProper W'.scheme.hom := (carayolMultiDeepClosure_isProper_and_projective L hR_alg ν hM_big W').1
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  obtain ⟨deck, -, hG₀⟩ := carayol_multiDeep_isGaloisCovering_of_eq hF2 L hR_alg ν hM_big hK_open hNeat hα_unit
    (N_b := N_big) rfl (M₀_d := M₀_d) hM₀_d (γ₀_d := γ₀_d) (γ₀_leg := γ₀_leg)
    hγ₀d_stab hγ₀d_scale (fun a' ↦ (hγ₀l_all a').1) (fun a' ↦ (hγ₀l_all a').2) hn_shift hNl_le W'
  obtain ⟨q₁, hq₁⟩ := carayol_multiDeep_liftToDeep_of_eq L hR_alg ν hM_big hM₁
    (Nat.mul_pos (Nat.mul_pos sp₁.hM_γ sp₁.hM_γ) hM_lev) (N_b := N_big) (N_s := N₁) rfl hN₁
    (M₀_d := M₀_d) hM₀_d (γ₀_d := γ₀_d) (γ₀_leg := γ₀_leg) W' C₁ 1 (.inl ()) rfl rfl
    (fun qi ↦ .inl (.inl (), qi.1, qi.2)) (fun _ ↦ rfl)
    (fun _ hn ↦ hN₁.symm ▸ carayol_deep_conj_one_mem hM₁ hM_big
      ⟨sp₂.M_γ * sp₂.M_γ * M_lev, by change M₂ * (sp₁.M_γ * sp₁.M_γ) * M_lev = M₁ * _; dsimp only [M₁, M₂]; ring⟩ hn rfl)
    (fun qi n hn ↦ carayol_legCore_one_mem hNl_le (.inl (.inl (), qi.1, qi.2)) n hn)
  obtain ⟨q₂, hq₂⟩ := carayol_multiDeep_liftToDeep_of_eq L hR_alg ν hM_big hM₂
    (Nat.mul_pos (Nat.mul_pos sp₂.hM_γ sp₂.hM_γ) hM_lev) (N_b := N_big) (N_s := N₂) rfl hN₂
    (M₀_d := M₀_d) hM₀_d (γ₀_d := γ₀_d) (γ₀_leg := γ₀_leg) W' C₂ 1 (.inr (.inl ())) rfl rfl
    (fun qi ↦ .inr (.inl (), qi.1, qi.2)) (fun _ ↦ rfl)
    (fun _ hn ↦ hN₂.symm ▸ carayol_deep_conj_one_mem hM₂ hM_big
      ⟨sp₁.M_γ * sp₁.M_γ * M_lev, by change M₂ * (sp₁.M_γ * sp₁.M_γ) * M_lev = M₂ * _; dsimp only [M₂]; ring⟩ hn rfl)
    (fun qi n hn ↦ carayol_legCore_one_mem hNl_le (.inr (.inl (), qi.1, qi.2)) n hn)
  have hf₁ := fun i ↦ carayol_multiDeep_liftToDeep_of_eq L hR_alg ν hM_big hM₂
    (Nat.mul_pos (Nat.mul_pos sp₂.hM_γ sp₂.hM_γ) hM_lev) (N_b := N_big) (N_s := N₂) rfl hN₂
    (M₀_d := M₀_d) hM₀_d (γ₀_d := γ₀_d) (γ₀_leg := γ₀_leg) W' C₂ (sp₁.legs (k₁ i)) (.inr (.inr (.inl i))) rfl rfl
    (fun qi ↦ .inr (.inr i, qi.1, qi.2)) (fun _ ↦ rfl)
    (fun _ hn ↦ hN₂.symm ▸ carayol_deep_conj_deep_eq (M₁ := M₂) (M₁' := M₂) (M_γ := sp₁.M_γ) (M_lev := M_lev)
      hM₂ hM₂ rfl sp₁.hM_γ hM_lev hlev_base hlev_extra (γ := sp₁.legs (k₁ i)) (γ₀ := sp₁.legs (k₁ i)) rfl
      ((adelicCarayolOrder 𝒪 d).nsmul_mem (sp₁.legs_mem_order _) _) (sp₁.legs_inv_ann _) hn)
    (fun qi n hn ↦ carayol_legCore_one_mem hNl_le (.inr (.inr i, qi.1, qi.2)) n hn)
  have hf₂ := fun j ↦ carayol_multiDeep_liftToDeep_of_eq L hR_alg ν hM_big hM₁
    (Nat.mul_pos (Nat.mul_pos sp₁.hM_γ sp₁.hM_γ) hM_lev) (N_b := N_big) (N_s := N₁) rfl hN₁
    (M₀_d := M₀_d) hM₀_d (γ₀_d := γ₀_d) (γ₀_leg := γ₀_leg) W' C₁ (sp₂.legs (k₂ j)) (.inr (.inr (.inr j))) rfl rfl
    (fun qi ↦ .inl (.inr j, qi.1, qi.2)) (fun _ ↦ rfl)
    (fun _ hn ↦ hN₁.symm ▸ carayol_deep_conj_deep_eq (M₁ := M₁) (M₁' := M₁) (M_γ := sp₂.M_γ) (M_lev := M_lev)
      hM₁ hM₁ rfl sp₂.hM_γ hM_lev hlev_base hlev_extra (γ := sp₂.legs (k₂ j)) (γ₀ := sp₂.legs (k₂ j)) rfl
      ((adelicCarayolOrder 𝒪 d).nsmul_mem (sp₂.legs_mem_order _) _) (sp₂.legs_inv_ann _) (hNd_big_swap _ hn))
    (fun qi n hn ↦ carayol_legCore_one_mem hNl_le (.inl (.inr j, qi.1, qi.2)) n hn)
  choose f₁ hf₁_pt using hf₁; choose f₂ hf₂_pt using hf₂
  have hpt0 : ∀ pt, W'.point pt ≫ (W'.proj none ≫ L.deepToKugaSato ν hM_big) = L.datumPt hR_alg ν pt := fun pt ↦
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.deepToKugaSato ν hM_big)
      (W'.point_comp_proj pt none)).trans (L.deepDatumPt_comp_toKugaSato hR_alg ν hM_big pt))
  have hinj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map
      (W'.proj none ≫ L.deepToKugaSato ν hM_big).op).hom :=
    carayol_galoisCover_ellAdicCohom_injective hG₀ n
  refine carayol_correspondenceOperator_comm_of_cover_equiv G₁.π₁ u₁ G₂.π₁ u₂
    (W'.proj none ≫ L.deepToKugaSato ν hM_big) hinj
    (q₁ ≫ eqToHom hW₁.symm) (q₂ ≫ eqToHom hW₂.symm)
    (fun i ↦ f₁ i ≫ eqToHom hW₂.symm) (fun j ↦ f₂ j ≫ eqToHom hW₁.symm) ?_ ?_ ?_ ?_ σ ?_ hOp₁ hOp₂
  · refine W'.isSeparatingFamily.hom_ext fun pt ↦ ?_
    simp only [Category.assoc]
    rw [← Category.assoc (W'.point pt) q₁, hq₁ pt, CarayolSimilModuliPoint.act_one, hπ₁ pt, hpt0 pt]
  · refine W'.isSeparatingFamily.hom_ext fun pt ↦ ?_
    simp only [Category.assoc]
    rw [← Category.assoc (W'.point pt) q₂, hq₂ pt, CarayolSimilModuliPoint.act_one, hπ₂ pt, hpt0 pt]
  · refine fun i ↦ W'.isSeparatingFamily.hom_ext fun pt ↦ ?_
    simp only [Category.assoc]
    rw [← Category.assoc (W'.point pt) q₁, hq₁ pt, CarayolSimilModuliPoint.act_one, hu₁ pt i,
      ← Category.assoc (W'.point pt) (f₁ i), hf₁_pt i pt, hπ₂]
  · refine fun j ↦ W'.isSeparatingFamily.hom_ext fun pt ↦ ?_
    simp only [Category.assoc]
    rw [← Category.assoc (W'.point pt) q₂, hq₂ pt, CarayolSimilModuliPoint.act_one, hu₂ pt j,
      ← Category.assoc (W'.point pt) (f₂ j), hf₂_pt j pt, hπ₁]
  · refine fun p ↦ W'.isSeparatingFamily.hom_ext fun pt ↦ ?_
    simp only [Category.assoc]
    rw [← Category.assoc (W'.point pt) (f₁ p.1), hf₁_pt p.1 pt, hu₂ _ p.2,
      ← Category.assoc (W'.point pt) (f₂ (σ p).1), hf₂_pt (σ p).1 pt, hu₁ _ (σ p).2,
      CarayolSimilModuliPoint.act_mul, CarayolSimilModuliPoint.act_mul]
    have hmul : pt.act (sp₁.legs (k₁ p.1) * sp₂.legs (k₂ p.2)) =
        (pt.act (sp₂.legs (k₂ (σ p).1) * sp₁.legs (k₁ (σ p).2))).act ((⟨_, hcross p⟩ : 𝒦).1) := by
      rw [CarayolSimilModuliPoint.act_mul, mul_inv_cancel_left]
    rw [hmul]; exact L.datumPt_act_mem_KY hR_alg _ (hcross p)

/-- Same-place `Commute T S` within any single split-place cover `G`. -/
theorem carayol_splitCover_commute_TS {ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    (hF2 : 2 ≤ Module.finrank ℚ F) (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {M_lev : ℕ} (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    (sp : CarayolSplitPlaceDatum pkg s a) {N : Subgroup 𝒦} [Finite (𝒦 ⧸ N)]
    (hN : N = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a)
      (Nat.mul_pos (Nat.mul_pos sp.hM_γ sp.hM_γ) hM_lev))
    (C : CarayolDeepGraphClosure L hR_alg ν (Nat.mul_pos (Nat.mul_pos sp.hM_γ sp.hM_γ) hM_lev) (carayolSimilTowerPairs 𝒦 N sp.legs))
    (G : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp.w)
    (hW : G.W = C.scheme) (hπ : ∀ pt, C.point pt ≫ (eqToHom hW.symm ≫ G.π₁) = L.datumPt hR_alg ν pt)
    (huT : ∀ pt (L' : CarayolDim1Subspace (sp.w.below F)), C.point pt ≫ (eqToHom hW.symm ≫ G.uT (carayolSplitDim1Equiv sp.w sp.hw_q L')) =
      L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v L'.1)))
    (huS : ∀ pt, C.point pt ≫ (eqToHom hW.symm ≫ G.uS ()) =
      L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v ⊤)))
    {n : ℕ} {T S : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).obj (.op (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)))}
    (hT : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G.π₁ G.uT T)
    (hS : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G.π₁ G.uS S) : Commute T S := by
  let e := carayolSplitDim1Equiv sp.w sp.hw_q
  refine splitCover_comm_gen hF2 L hR_alg ν hK_open hNeat hα_unit hM_lev hlev_base hlev_extra
    sp hN C G hW hπ sp hN C G hW hπ (fun L' ↦ .inr (.inl (e.symm L'))) (fun _ ↦ .inr (.inr ()))
    G.uT (fun pt L' ↦ by have h := huT pt (e.symm L'); rw [e.apply_symm_apply] at h; exact h)
    G.uS (fun pt _ ↦ huS pt) (Equiv.prodComm _ _) (fun p ↦ by
      change (sp.legs (.inr (.inr ())) * sp.legs (.inr (.inl (e.symm p.1))))⁻¹ * (sp.legs (.inr (.inl (e.symm p.1))) * sp.legs (.inr (.inr ()))) ∈ 𝒦
      dsimp only [CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]
      rw [carayolHeckeIsogElem_top_comm (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v, inv_mul_cancel]; exact Subgroup.one_mem _) hT hS

/-- Pairwise commutativity `(T₁,T₂), (T₁,S₂), (S₁,T₂), (S₁,S₂)` for good split places `sp₁, sp₂`. -/
theorem carayol_splitCovers_commute {ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    (hF2 : 2 ≤ Module.finrank ℚ F) (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {M_lev : ℕ} (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    (sp₁ : CarayolSplitPlaceDatum pkg s a) {N₁ : Subgroup 𝒦} [Finite (𝒦 ⧸ N₁)]
    (hN₁ : N₁ = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos sp₁.hM_γ sp₁.hM_γ) hM_lev))
    (C₁ : CarayolDeepGraphClosure L hR_alg ν (Nat.mul_pos (Nat.mul_pos sp₁.hM_γ sp₁.hM_γ) hM_lev)
      (carayolSimilTowerPairs 𝒦 N₁ sp₁.legs))
    (G₁ : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp₁.w)
    (hW₁ : G₁.W = C₁.scheme) (hπ₁ : ∀ pt, C₁.point pt ≫ (eqToHom hW₁.symm ≫ G₁.π₁) = L.datumPt hR_alg ν pt)
    (huT₁ : ∀ pt (L' : CarayolDim1Subspace (sp₁.w.below F)),
      C₁.point pt ≫ (eqToHom hW₁.symm ≫ G₁.uT (carayolSplitDim1Equiv sp₁.w sp₁.hw_q L')) =
        L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp₁.f) sp₁.hp sp₁.hdvd sp₁.hcop sp₁.w sp₁.hstar sp₁.φ_v L'.1)))
    (huS₁ : ∀ pt, C₁.point pt ≫ (eqToHom hW₁.symm ≫ G₁.uS ()) =
      L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp₁.f) sp₁.hp sp₁.hdvd sp₁.hcop sp₁.w sp₁.hstar sp₁.φ_v ⊤)))
    (sp₂ : CarayolSplitPlaceDatum pkg s a) {N₂ : Subgroup 𝒦} [Finite (𝒦 ⧸ N₂)]
    (hN₂ : N₂ = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos sp₂.hM_γ sp₂.hM_γ) hM_lev))
    (C₂ : CarayolDeepGraphClosure L hR_alg ν (Nat.mul_pos (Nat.mul_pos sp₂.hM_γ sp₂.hM_γ) hM_lev)
      (carayolSimilTowerPairs 𝒦 N₂ sp₂.legs))
    (G₂ : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp₂.w)
    (hW₂ : G₂.W = C₂.scheme) (hπ₂ : ∀ pt, C₂.point pt ≫ (eqToHom hW₂.symm ≫ G₂.π₁) = L.datumPt hR_alg ν pt)
    (huT₂ : ∀ pt (L' : CarayolDim1Subspace (sp₂.w.below F)),
      C₂.point pt ≫ (eqToHom hW₂.symm ≫ G₂.uT (carayolSplitDim1Equiv sp₂.w sp₂.hw_q L')) =
        L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp₂.f) sp₂.hp sp₂.hdvd sp₂.hcop sp₂.w sp₂.hstar sp₂.φ_v L'.1)))
    (huS₂ : ∀ pt, C₂.point pt ≫ (eqToHom hW₂.symm ≫ G₂.uS ()) =
      L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp₂.f) sp₂.hp sp₂.hdvd sp₂.hcop sp₂.w sp₂.hstar sp₂.φ_v ⊤)))
    (hrel : sp₁.w.below F ≠ sp₂.w.below F ∨ sp₂.w = star sp₁.w ∨ sp₁ = sp₂)
    {n : ℕ} {T₁ S₁ T₂ S₂ : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).obj
        (.op (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)))}
    (hT₁ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G₁.π₁ G₁.uT T₁)
    (hS₁ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G₁.π₁ G₁.uS S₁)
    (hT₂ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G₂.π₁ G₂.uT T₂)
    (hS₂ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G₂.π₁ G₂.uS S₂) :
    Commute T₁ T₂ ∧ Commute T₁ S₂ ∧ Commute S₁ T₂ ∧ Commute S₁ S₂ := by
  let e₁ := carayolSplitDim1Equiv sp₁.w sp₁.hw_q; let e₂ := carayolSplitDim1Equiv sp₂.w sp₂.hw_q
  let kT₁ : CarayolDim1Subspace sp₁.w → CarayolLegIdx (CarayolDim1Subspace (sp₁.w.below F)) Unit := fun L' ↦ .inr (.inl (e₁.symm L'))
  let kT₂ : CarayolDim1Subspace sp₂.w → CarayolLegIdx (CarayolDim1Subspace (sp₂.w.below F)) Unit := fun L' ↦ .inr (.inl (e₂.symm L'))
  let kS₁ : Unit → CarayolLegIdx (CarayolDim1Subspace (sp₁.w.below F)) Unit := fun _ ↦ .inr (.inr ())
  let kS₂ : Unit → CarayolLegIdx (CarayolDim1Subspace (sp₂.w.below F)) Unit := fun _ ↦ .inr (.inr ())
  let huT₁' : ∀ pt L', C₁.point pt ≫ (eqToHom hW₁.symm ≫ G₁.uT L') = L.datumPt hR_alg ν (pt.act (sp₁.legs (kT₁ L'))) :=
    fun pt L' ↦ by have h := huT₁ pt (e₁.symm L'); rw [e₁.apply_symm_apply] at h; exact h
  let huT₂' : ∀ pt L', C₂.point pt ≫ (eqToHom hW₂.symm ≫ G₂.uT L') = L.datumPt hR_alg ν (pt.act (sp₂.legs (kT₂ L'))) :=
    fun pt L' ↦ by have h := huT₂ pt (e₂.symm L'); rw [e₂.apply_symm_apply] at h; exact h
  have hTS : Commute T₁ S₂ := splitCover_comm_gen hF2 L hR_alg ν hK_open hNeat hα_unit hM_lev hlev_base
    hlev_extra sp₁ hN₁ C₁ G₁ hW₁ hπ₁ sp₂ hN₂ C₂ G₂ hW₂ hπ₂ kT₁ kS₂ G₁.uT huT₁' G₂.uS (fun pt _ ↦ huS₂ pt)
    (Equiv.prodComm _ _) (fun p ↦ by
      change (sp₂.legs (.inr (.inr ())) * sp₁.legs (.inr (.inl (e₁.symm p.1))))⁻¹ * (sp₁.legs (.inr (.inl (e₁.symm p.1))) * sp₂.legs (.inr (.inr ()))) ∈ 𝒦
      dsimp only [CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]
      rw [carayolHeckeIsogElem_top_comm (f := sp₂.f) sp₂.hp sp₂.hdvd sp₂.hcop sp₂.w sp₂.hstar sp₂.φ_v, inv_mul_cancel]; exact Subgroup.one_mem _) hT₁ hS₂
  have hST : Commute S₁ T₂ := (splitCover_comm_gen hF2 L hR_alg ν hK_open hNeat hα_unit hM_lev hlev_base
    hlev_extra sp₂ hN₂ C₂ G₂ hW₂ hπ₂ sp₁ hN₁ C₁ G₁ hW₁ hπ₁ kT₂ kS₁ G₂.uT huT₂' G₁.uS (fun pt _ ↦ huS₁ pt)
    (Equiv.prodComm _ _) (fun p ↦ by
      change (sp₁.legs (.inr (.inr ())) * sp₂.legs (.inr (.inl (e₂.symm p.1))))⁻¹ * (sp₂.legs (.inr (.inl (e₂.symm p.1))) * sp₁.legs (.inr (.inr ()))) ∈ 𝒦
      dsimp only [CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]
      rw [carayolHeckeIsogElem_top_comm (f := sp₁.f) sp₁.hp sp₁.hdvd sp₁.hcop sp₁.w sp₁.hstar sp₁.φ_v, inv_mul_cancel]; exact Subgroup.one_mem _) hT₂ hS₁).symm
  have hSS : Commute S₁ S₂ := splitCover_comm_gen hF2 L hR_alg ν hK_open hNeat hα_unit hM_lev hlev_base
    hlev_extra sp₁ hN₁ C₁ G₁ hW₁ hπ₁ sp₂ hN₂ C₂ G₂ hW₂ hπ₂ kS₁ kS₂ G₁.uS (fun pt _ ↦ huS₁ pt) G₂.uS (fun pt _ ↦ huS₂ pt)
    (Equiv.prodComm _ _) (fun _ ↦ by
      change (sp₂.legs (.inr (.inr ())) * sp₁.legs (.inr (.inr ())))⁻¹ * (sp₁.legs (.inr (.inr ())) * sp₂.legs (.inr (.inr ()))) ∈ 𝒦
      dsimp only [CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]
      rw [carayolHeckeIsogElem_top_comm (f := sp₂.f) sp₂.hp sp₂.hdvd sp₂.hcop sp₂.w sp₂.hstar sp₂.φ_v, inv_mul_cancel]; exact Subgroup.one_mem _) hS₁ hS₂
  refine ⟨?_, hTS, hST, hSS⟩
  rcases hrel with hne | hst | rfl
  · exact splitCover_comm_gen hF2 L hR_alg ν hK_open hNeat hα_unit hM_lev hlev_base hlev_extra
      sp₁ hN₁ C₁ G₁ hW₁ hπ₁ sp₂ hN₂ C₂ G₂ hW₂ hπ₂ kT₁ kT₂ G₁.uT huT₁' G₂.uT huT₂'
      (Equiv.prodComm _ _) (fun p ↦ by
        change (sp₂.legs (.inr (.inl (e₂.symm p.2))) * sp₁.legs (.inr (.inl (e₁.symm p.1))))⁻¹ * (sp₁.legs (.inr (.inl (e₁.symm p.1))) * sp₂.legs (.inr (.inl (e₂.symm p.2)))) ∈ 𝒦
        dsimp only [CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]
        rw [carayolHeckeIsogElem_comm_of_ne_below sp₁.hp sp₁.hdvd sp₁.hcop sp₁.w sp₁.hstar sp₁.φ_v _ sp₂.hp sp₂.hdvd sp₂.hcop sp₂.w sp₂.hstar sp₂.φ_v _ hne, inv_mul_cancel]
        exact Subgroup.one_mem _) hT₁ hT₂
  · obtain ⟨σ₀, hσ₀⟩ := carayol_star_bij_of_datum sp₁ sp₂ hst
    let σ : CarayolDim1Subspace sp₁.w × CarayolDim1Subspace sp₂.w ≃
        CarayolDim1Subspace sp₂.w × CarayolDim1Subspace sp₁.w :=
      (Equiv.prodCongr e₁.symm e₂.symm).trans (σ₀.trans (Equiv.prodCongr e₂ e₁))
    refine splitCover_comm_gen hF2 L hR_alg ν hK_open hNeat hα_unit hM_lev hlev_base hlev_extra
      sp₁ hN₁ C₁ G₁ hW₁ hπ₁ sp₂ hN₂ C₂ G₂ hW₂ hπ₂ kT₁ kT₂ G₁.uT huT₁' G₂.uT huT₂' σ (fun p ↦ ?_) hT₁ hT₂
    change (sp₂.legs (.inr (.inl (e₂.symm (σ p).1))) * sp₁.legs (.inr (.inl (e₁.symm (σ p).2))))⁻¹ *
      (sp₁.legs (.inr (.inl (e₁.symm p.1))) * sp₂.legs (.inr (.inl (e₂.symm p.2)))) ∈ 𝒦
    simp only [σ, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.symm_apply_apply, CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]
    exact hσ₀ (e₁.symm p.1, e₂.symm p.2)
  · subst hN₁; subst hN₂
    have hT_eq : T₁ = T₂ := carayol_corresp_eq_of_cover_iso hR_alg ν _ sp₁ C₁ C₂ G₁ G₂ hW₁ hπ₁ hW₂ hπ₂
      (fun L' ↦ carayolHeckeIsogElem (f := sp₁.f) sp₁.hp sp₁.hdvd sp₁.hcop sp₁.w sp₁.hstar sp₁.φ_v (e₁.symm L').1)
      G₁.uT huT₁' G₂.uT huT₂' hT₁ hT₂
    rw [hT_eq]

end SplitCommutativity

end Lib.HilbertGalois.Carayol
