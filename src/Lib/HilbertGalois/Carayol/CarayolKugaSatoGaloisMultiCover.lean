module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiBase
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSpecAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisCover
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiSurj
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisNeat
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Multi-Deep-Leg Galois Covering (`CarayolMultiDeepClosure`)

Proves for `C : CarayolMultiDeepClosure`:
1. `carayolMultiDeepClosure_point_eq_iff`: exact `N_big`-orbit criterion on `C.point`.
2. `carayolMultiDeepClosure_isGaloisCovering`: unconditional `IsGaloisCovering` on `W' ⟶ kugaSato ν`
   with deck group `𝒦 ⧸ carayolDeepSubgroup hM_big`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane IsLocalRing
open Limits MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma towerPairs_leg_mem {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)} {N : Subgroup K}
    {I : Type} {γ₀ : I → carayolSimilAdelic D d}
    (hNl : N ≤ carayolLegCore K γ₀) (p : (K ⧸ N) × I) (n : K) (hn : n ∈ N) :
    (carayolSimilTowerPairs K N γ₀ p)⁻¹ * n.1 * carayolSimilTowerPairs K N γ₀ p ∈ K :=
  hNl hn p.1.out p.2

section MultiDeepCover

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
local notation "𝒩" => carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
  (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a)

private lemma mul_conj_cancel (a b t n y : carayolSimilAdelic D d) (h : a * b * n = y) :
    a * (b * t) * (t⁻¹ * n * t) = y * t := by
  rw [← mul_assoc a b t, mul_assoc (a * b) t, mul_assoc t⁻¹ n t,
    mul_inv_cancel_left, ← mul_assoc (a * b) n t, h]

private lemma conj_inv_mul_cancel (a n t : carayolSimilAdelic D d) :
    (1 : carayolSimilAdelic D d) * (a * (n * t)) * (t⁻¹ * n⁻¹ * t) = a * t := by
  rw [one_mul, ← mul_assoc a n t, mul_assoc (a * n) t, mul_assoc t⁻¹ n⁻¹ t,
    mul_inv_cancel_left, mul_assoc a n (n⁻¹ * t), mul_inv_cancel_left]

private lemma canonPeriodLattice_le_mul'' (g t : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (ht : ∀ u ∈ ℳ, u * t.val.val ∈ ℳ) :
    carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b g z ≤
      carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b (g * t) z := by
  dsimp only [carayolCanonPeriodLattice]
  refine Submodule.span_mono (Set.image_mono fun y hy ↦ ?_)
  change carayolDiagEmbE D (cmCompositum F d) y * ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * (g * t).val).val ∈ ℳ
  have h_eq : carayolDiagEmbE D (cmCompositum F d) y * ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * (g * t).val).val =
      (carayolDiagEmbE D (cmCompositum F d) y * ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * g.val).val) * t.val.val :=
    carayolAdelicAlg_ext fun _ ↦ by simp only [Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
  rw [h_eq]; exact ht _ hy

private lemma deepDatumPt_act_conj_eq (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M)
    {x y : CarayolSimilModuliPoint F D d ν} (t : carayolSimilAdelic D d)
    (ht : ∀ u ∈ ℳ, u * t.val.val ∈ ℳ)
    (γ : carayolSimilRatPos D d) (n : carayolSimilAdelic D d)
    (m₀ : carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM)
    (hm₀ : m₀.1.1 = t⁻¹ * n * t)
    (hz : carayolSimilActUHP τ₀ hindef.1 γ x.z = y.z)
    (hg : carayolSimilDiagEmb γ * x.g * n = y.g)
    (hm : ∀ i : Fin ν, y.marked i - carayolCanonRightMul hindef hindef.1 d γ x.z (x.marked i) ∈
      carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b y.g y.z) :
    L.deepDatumPt hR_alg ν hM (x.act t) = L.deepDatumPt hR_alg ν hM (y.act t) := by
  refine (L.deepDatumPt_eq_iff hR_alg ν hM (x.act t) (y.act t)).2 ⟨γ, m₀, hz, ?_, fun i ↦ ?_⟩
  · dsimp only [CarayolSimilModuliPoint.act]
    rw [show m₀.1.1 = t⁻¹ * n * t from hm₀]
    exact mul_conj_cancel (carayolSimilDiagEmb γ) x.g t n y.g hg
  · dsimp only [CarayolSimilModuliPoint.act]
    exact canonPeriodLattice_le_mul'' y.g t y.z ht (hm i)

private lemma datumPt_act_conj_eq (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {x y : CarayolSimilModuliPoint F D d ν} (t : carayolSimilAdelic D d)
    (ht : ∀ u ∈ ℳ, u * t.val.val ∈ ℳ)
    (γ : carayolSimilRatPos D d) (n : carayolSimilAdelic D d)
    (k₀ : 𝒦) (hk₀ : k₀.1 = t⁻¹ * n * t)
    (hz : carayolSimilActUHP τ₀ hindef.1 γ x.z = y.z)
    (hg : carayolSimilDiagEmb γ * x.g * n = y.g)
    (hm : ∀ i : Fin ν, y.marked i - carayolCanonRightMul hindef hindef.1 d γ x.z (x.marked i) ∈
      carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b y.g y.z) :
    L.datumPt hR_alg ν (x.act t) = L.datumPt hR_alg ν (y.act t) := by
  refine (L.datumPt_eq_iff hR_alg (x.act t) (y.act t)).2 ⟨γ, k₀, hz, ?_, fun i ↦ ?_⟩
  · dsimp only [CarayolSimilModuliPoint.act]
    rw [show k₀.1 = t⁻¹ * n * t from hk₀]
    exact mul_conj_cancel (carayolSimilDiagEmb γ) x.g t n y.g hg
  · dsimp only [CarayolSimilModuliPoint.act]
    exact canonPeriodLattice_le_mul'' y.g t y.z ht (hm i)

/-- Orbit equivalence of `C.point` on `CarayolMultiDeepClosure`: `C.point x = C.point y` iff
`L.deepDatumPt ν hM_big x = L.deepDatumPt ν hM_big y`. -/
theorem carayolMultiDeepClosure_point_eq_iff (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    {J_deep J_leg : Type} [Finite J_deep] [Finite J_leg]
    {M_d : J_deep → ℕ} {hM_d : ∀ s, 0 < M_d s}
    {γ_d : J_deep → carayolSimilAdelic D d} {γ_leg : J_leg → carayolSimilAdelic D d}
    (C : CarayolMultiDeepClosure L hR_alg ν hM_big hM_d γ_d γ_leg)
    (hγd_stab : ∀ s_d, ∀ u ∈ ℳ, u * (γ_d s_d).val.val ∈ ℳ)
    (hγl_stab : ∀ j, ∀ u ∈ ℳ, u * (γ_leg j).val.val ∈ ℳ)
    (hNd_conj : ∀ s_d, ∀ n ∈ 𝒩 hM_big,
      ∃ hmem : (γ_d s_d)⁻¹ * n.1 * γ_d s_d ∈ 𝒦, (⟨(γ_d s_d)⁻¹ * n.1 * γ_d s_d, hmem⟩ : 𝒦) ∈ 𝒩 (hM_d s_d))
    (hNl_conj : ∀ j, ∀ n ∈ 𝒩 hM_big, (γ_leg j)⁻¹ * n.1 * γ_leg j ∈ 𝒦)
    (x y : CarayolSimilModuliPoint F D d ν) :
    C.point x = C.point y ↔ L.deepDatumPt hR_alg ν hM_big x = L.deepDatumPt hR_alg ν hM_big y := by
  refine ⟨fun h ↦ (C.point_comp_proj x none).symm.trans ((congrArg (· ≫ C.proj none) h).trans (C.point_comp_proj y none)),
    fun hxy ↦ C.hom_ext fun o ↦ ?_⟩
  obtain ⟨γ, m_n, hz, hg, hm⟩ := (L.deepDatumPt_eq_iff hR_alg ν hM_big x y).1 hxy
  rcases o with _ | s_d | j
  · exact (C.point_comp_proj x none).trans (hxy.trans (C.point_comp_proj y none).symm)
  · rw [C.point_comp_proj x (some (.inl s_d)), C.point_comp_proj y (some (.inl s_d))]; dsimp only [carayolMultiPt]
    obtain ⟨hmem, hn_s⟩ := hNd_conj s_d m_n.1 m_n.2
    exact deepDatumPt_act_conj_eq L hR_alg ν (hM_d s_d) (γ_d s_d) (hγd_stab s_d) γ m_n.1.1 ⟨⟨_, hmem⟩, hn_s⟩ rfl hz hg hm
  · rw [C.point_comp_proj x (some (.inr j)), C.point_comp_proj y (some (.inr j))]; dsimp only [carayolMultiPt]
    exact datumPt_act_conj_eq L hR_alg ν (γ_leg j) (hγl_stab j) γ m_n.1.1 ⟨_, hNl_conj j m_n.1 m_n.2⟩ rfl hz hg hm

private lemma tower_shift_conj {N : Subgroup 𝒦} [N.Normal] (κ : 𝒦) (q : 𝒦 ⧸ N) :
    ∃ n_q ∈ N, (((κ⁻¹ : 𝒦 ⧸ N) * q).out.1) * (κ⁻¹.1 * q.out.1)⁻¹ = n_q.1 ∧
      ∀ γ₀ : carayolSimilAdelic D d, ∃ n'' ∈ N,
        (((κ⁻¹ : 𝒦 ⧸ N) * q).out.1 * γ₀) = κ⁻¹.1 * (q.out.1 * (n''.1 * γ₀)) := by
  have heq : (⟦((κ⁻¹ : 𝒦 ⧸ N) * q).out⟧ : 𝒦 ⧸ N) = ⟦κ⁻¹ * q.out⟧ := by
    rw [Quotient.out_eq]; conv_lhs => rw [← Quotient.out_eq q]
    rw [← QuotientGroup.mk_inv, show ⟦q.out⟧ = (q.out : 𝒦 ⧸ N) from rfl, ← QuotientGroup.mk_mul]
  have hinv := N.inv_mem (QuotientGroup.eq.mp heq)
  rw [_root_.mul_inv_rev, inv_inv] at hinv
  have hq : ((κ⁻¹ : 𝒦 ⧸ N) * q).out * (κ⁻¹ * q.out)⁻¹ ∈ N := Subgroup.Normal.mem_comm inferInstance hinv
  have hn' := ‹N.Normal›.conj_mem _ hq κ
  have hq2 := ‹N.Normal›.conj_mem _ hn' q.out⁻¹
  rw [inv_inv] at hq2
  refine ⟨_, hq, by simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv], fun γ₀ ↦ ⟨_, hq2, ?_⟩⟩
  have hx : ((κ⁻¹ : 𝒦 ⧸ N) * q).out =
      κ⁻¹ * (q.out * (q.out⁻¹ * (κ * (((κ⁻¹ : 𝒦 ⧸ N) * q).out * (κ⁻¹ * q.out)⁻¹) * κ⁻¹) * q.out)) := by
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
    rw [← mul_assoc κ κ⁻¹, mul_inv_cancel, one_mul,
      inv_mul_cancel q.out, mul_one,
      ← mul_assoc q.out q.out⁻¹, mul_inv_cancel, one_mul,
      ← mul_assoc κ⁻¹ κ, inv_mul_cancel, one_mul]
  exact congrArg (fun g : 𝒦 ↦ g.1 * γ₀) hx |>.trans (by simp only [Subgroup.coe_mul, mul_assoc])

private lemma multiDeep_stab_pair {I : Type} {N : Subgroup 𝒦} {γ₀ : I → carayolSimilAdelic D d}
    (hγ₀ : ∀ i, ∀ u ∈ ℳ, u * (γ₀ i).val.val ∈ ℳ) (p : (𝒦 ⧸ N) × I)
    (u : carayolAdelicAlg D (cmCompositum F d)) (hu : u ∈ ℳ) :
    u * (carayolSimilTowerPairs 𝒦 N γ₀ p).val.val ∈ ℳ := by
  have heq : u * (carayolSimilTowerPairs 𝒦 N γ₀ p).val.val =
      (u * p.1.out.1.val.val) * (γ₀ p.2).val.val :=
    carayolAdelicAlg_ext fun _ ↦ by
      simp only [carayolSimilTowerPairs, Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
  rw [heq]; exact hγ₀ p.2 _ (p.1.out.2.1.2.1 u hu).1

private lemma multiDeep_scale_pair {I : Type} {N : Subgroup 𝒦} {γ₀ : I → carayolSimilAdelic D d}
    (hγ₀ : ∀ i, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀ i) = (μ : ℚ)) (p : (𝒦 ⧸ N) × I) :
    ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (carayolSimilTowerPairs 𝒦 N γ₀ p) = (μ : ℚ) := by
  obtain ⟨μ, hμ, hs⟩ := hγ₀ p.2
  exact ⟨μ, hμ, by dsimp only [carayolSimilTowerPairs]; rw [carayolSimilScaleVal_mul, p.1.out.2.1.1, one_mul, hs]⟩

private lemma conj_mem_of_eq {G : Type} [Group G] {K : Subgroup G} {M : Subgroup K}
    {g x : G} (hg : g ∈ K) (hmem : (⟨g, hg⟩ : K) ∈ M) (heq : x = g) :
    ∃ hx : x ∈ K, (⟨x, hx⟩ : K) ∈ M := by
  subst heq; exact ⟨hg, hmem⟩

private lemma multiDeep_conj_mem_deep {I : Type} {M_big : ℕ} (hM_big : 0 < M_big)
    {M₀ : I → ℕ} (hM₀ : ∀ i, 0 < M₀ i) {γ₀ : I → carayolSimilAdelic D d}
    (hNd_le : ∀ i, ∀ n ∈ 𝒩 hM_big, ∃ hmem : (γ₀ i)⁻¹ * n.1 * γ₀ i ∈ 𝒦,
      (⟨(γ₀ i)⁻¹ * n.1 * γ₀ i, hmem⟩ : 𝒦) ∈ 𝒩 (hM₀ i))
    (p : (𝒦 ⧸ 𝒩 hM_big) × I) (n : 𝒦) (hn : n ∈ 𝒩 hM_big) :
    ∃ hmem : (carayolSimilTowerPairs 𝒦 (𝒩 hM_big) γ₀ p)⁻¹ * n.1 *
        carayolSimilTowerPairs 𝒦 (𝒩 hM_big) γ₀ p ∈ 𝒦,
      (⟨(carayolSimilTowerPairs 𝒦 (𝒩 hM_big) γ₀ p)⁻¹ * n.1 *
          carayolSimilTowerPairs 𝒦 (𝒩 hM_big) γ₀ p, hmem⟩ : 𝒦) ∈ 𝒩 (hM₀ p.2) := by
  obtain ⟨hmem, hn_s⟩ := hNd_le p.2 (p.1.out⁻¹ * n * (p.1.out⁻¹)⁻¹)
    ((carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big).conj_mem _ hn p.1.out⁻¹)
  exact conj_mem_of_eq hmem hn_s (by
    simp only [carayolSimilTowerPairs, Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_assoc])

attribute [local instance] finite_quot_carayolDeepSubgroup

private lemma deepDatumPt_act_mul_conj_eq (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt : CarayolSimilModuliPoint F D d ν) (n : 𝒦) (γ₀ : carayolSimilAdelic D d)
    (m₀ : carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM)
    (hm₀ : m₀.1.1 = γ₀⁻¹ * n.1⁻¹ * γ₀) :
    L.deepDatumPt hR_alg ν hM (pt.act (n.1 * γ₀)) = L.deepDatumPt hR_alg ν hM (pt.act γ₀) := by
  refine (L.deepDatumPt_eq_iff hR_alg ν hM (pt.act (n.1 * γ₀)) (pt.act γ₀)).2
    ⟨1, m₀, carayolSimilActUHP_one τ₀ hindef.1 d pt.z, ?_, fun _ ↦ by
      simp only [CarayolSimilModuliPoint.act, carayolCanonRightMul_one, sub_self, Submodule.zero_mem]⟩
  dsimp only [CarayolSimilModuliPoint.act]; rw [map_one, hm₀]; exact conj_inv_mul_cancel pt.g n.1 γ₀

private lemma deepDatumPt_act_inv_self (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt : CarayolSimilModuliPoint F D d ν)
    (m₀ : carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM) :
    L.deepDatumPt hR_alg ν hM (pt.act (m₀.1⁻¹ : 𝒦).1) = L.deepDatumPt hR_alg ν hM pt := by
  refine (L.deepDatumPt_eq_iff hR_alg ν hM (pt.act (m₀.1⁻¹ : 𝒦).1) pt).2 ⟨1, m₀,
    carayolSimilActUHP_one τ₀ hindef.1 d pt.z, ?_, fun _ ↦ by
      simp only [CarayolSimilModuliPoint.act, carayolCanonRightMul_one, sub_self, Submodule.zero_mem]⟩
  dsimp only [CarayolSimilModuliPoint.act]
  rw [map_one, one_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel, mul_one]

private lemma multiDeep_lift (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    {I_deep I_leg : Type} [Finite I_deep] [Finite I_leg]
    {M₀_d : I_deep → ℕ} (hM₀_d : ∀ s_d, 0 < M₀_d s_d)
    {γ₀_d : I_deep → carayolSimilAdelic D d} {γ₀_leg : I_leg → carayolSimilAdelic D d}
    (hNd_le : ∀ s_d, ∀ n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big, ∃ hmem : (γ₀_d s_d)⁻¹ * n.1 * γ₀_d s_d ∈ 𝒦,
        (⟨(γ₀_d s_d)⁻¹ * n.1 * γ₀_d s_d, hmem⟩ : 𝒦) ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
          (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) (hM₀_d s_d))
    (hNl_le : carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big ≤ carayolLegCore 𝒦 γ₀_leg)
    (C : CarayolMultiDeepClosure L hR_alg ν hM_big
      (fun p : (𝒦 ⧸ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big) γ₀_d)
      (carayolSimilTowerPairs 𝒦 (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big) γ₀_leg))
    [IsProper C.scheme.hom] [Countable 𝓡] (κ : 𝒦) :
    ∃ f : C.scheme ⟶ C.scheme, ∀ pt, C.point pt ≫ f = C.point (pt.act κ⁻¹.1) := by
  let N := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big
  let _ : N.Normal := carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big
  have h_stab (pt : CarayolSimilModuliPoint F D d ν) {κ' : 𝒦} :
      L.datumPt hR_alg ν (pt.act κ'.1) = L.datumPt hR_alg ν pt := L.datumPt_act_mem_KY hR_alg pt κ'.2
  have h_deep_d (pt : CarayolSimilModuliPoint F D d ν) (s_d : I_deep) {n : 𝒦} (hn : n ∈ N) :
      L.deepDatumPt hR_alg ν (hM₀_d s_d) (pt.act (n.1 * γ₀_d s_d)) = L.deepDatumPt hR_alg ν (hM₀_d s_d) (pt.act (γ₀_d s_d)) :=
    let ⟨hmem, hn_s⟩ := hNd_le s_d n⁻¹ (N.inv_mem hn)
    deepDatumPt_act_mul_conj_eq L hR_alg ν (hM₀_d s_d) pt n (γ₀_d s_d) ⟨⟨_, hmem⟩, hn_s⟩ rfl
  obtain ⟨f, -, hf⟩ := C.exists_lift (fun pt ↦ pt.act κ⁻¹.1) (fun o ↦ match o with
    | none => (C.proj none : C.scheme ⟶ L.deepFibrePower ν hM_big) ≫ L.deepFibrePowerPerm ν hM_big κ
    | some (.inl (q, s_d)) => (C.proj (some (.inl ((κ⁻¹ : 𝒦 ⧸ N) * q, s_d))) : C.scheme ⟶ L.deepFibrePower ν (hM₀_d s_d))
    | some (.inr (q, j)) => (C.proj (some (.inr ((κ⁻¹ : 𝒦 ⧸ N) * q, j))) : C.scheme ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν))
    fun pt o ↦ by
    rcases o with _ | ⟨q, s_d⟩ | ⟨q, j⟩
    · let proj_none : C.scheme ⟶ L.deepFibrePower ν hM_big := C.proj none
      change C.point pt ≫ proj_none ≫ L.deepFibrePowerPerm ν hM_big κ = L.deepDatumPt hR_alg ν hM_big (pt.act κ⁻¹.1)
      rw [← Category.assoc]
      exact (congrArg (· ≫ L.deepFibrePowerPerm ν hM_big κ) (C.point_comp_proj pt none)).trans
        (L.deepDatumPt_comp_perm hR_alg ν hM_big κ pt)
    · have hcomp := C.point_comp_proj pt (some (.inl ((κ⁻¹ : 𝒦 ⧸ N) * q, s_d)))
      refine hcomp.trans ?_
      dsimp only [carayolMultiPt, carayolSimilTowerPairs]
      obtain ⟨_, _, _, hconj⟩ := tower_shift_conj κ q; obtain ⟨n'', hn'', heq⟩ := hconj (γ₀_d s_d)
      rw [heq, ← CarayolSimilModuliPoint.act_mul _ κ⁻¹.1, ← CarayolSimilModuliPoint.act_mul _ q.out.1]
      change L.deepDatumPt hR_alg ν (hM₀_d s_d) (((pt.act κ⁻¹.1).act q.out.1).act (n''.1 * γ₀_d s_d)) =
        L.deepDatumPt hR_alg ν (hM₀_d s_d) ((pt.act κ⁻¹.1).act (q.out.1 * γ₀_d s_d))
      rw [h_deep_d _ s_d hn'', CarayolSimilModuliPoint.act_mul]
    · have hcomp := C.point_comp_proj pt (some (.inr ((κ⁻¹ : 𝒦 ⧸ N) * q, j)))
      refine hcomp.trans ?_
      dsimp only [carayolMultiPt, carayolSimilTowerPairs]
      obtain ⟨_, _, _, hconj⟩ := tower_shift_conj κ q; obtain ⟨n'', hn'', heq⟩ := hconj (γ₀_leg j)
      rw [heq, ← CarayolSimilModuliPoint.act_mul _ κ⁻¹.1, ← CarayolSimilModuliPoint.act_mul _ q.out.1]
      change L.datumPt hR_alg ν (((pt.act κ⁻¹.1).act q.out.1).act (n''.1 * γ₀_leg j)) =
        L.datumPt hR_alg ν ((pt.act κ⁻¹.1).act (q.out.1 * γ₀_leg j))
      rw [carayolSimil_deep_of_legCore h_stab _ j (hNl_le hn''), CarayolSimilModuliPoint.act_mul]
  exact ⟨f, hf⟩

/-- **Unconditional Galois covering on `CarayolMultiDeepClosure`** over `L.G_Y...kugaSato ν`. -/
theorem carayolMultiDeepClosure_isGaloisCovering (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {I_deep I_leg : Type} [Finite I_deep] [Finite I_leg]
    {M₀_d : I_deep → ℕ} (hM₀_d : ∀ s_d, 0 < M₀_d s_d)
    {γ₀_d : I_deep → carayolSimilAdelic D d} {γ₀_leg : I_leg → carayolSimilAdelic D d}
    (hγ₀d_stab : ∀ s_d, ∀ u ∈ ℳ, u * (γ₀_d s_d).val.val ∈ ℳ)
    (hγ₀d_scale : ∀ s_d, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_d s_d) = (μ : ℚ))
    (hγ₀l_stab : ∀ i, ∀ u ∈ ℳ, u * (γ₀_leg i).val.val ∈ ℳ)
    (hγ₀l_scale : ∀ i, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_leg i) = (μ : ℚ))
    (hNd_le : ∀ s_d, ∀ n ∈ 𝒩 hM_big, ∃ hmem : (γ₀_d s_d)⁻¹ * n.1 * γ₀_d s_d ∈ 𝒦,
      (⟨(γ₀_d s_d)⁻¹ * n.1 * γ₀_d s_d, hmem⟩ : 𝒦) ∈ 𝒩 (hM₀_d s_d))
    (hNl_le : 𝒩 hM_big ≤ carayolLegCore 𝒦 γ₀_leg)
    (C : CarayolMultiDeepClosure L hR_alg ν hM_big
      (fun p : (𝒦 ⧸ 𝒩 hM_big) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 (𝒩 hM_big) γ₀_d)
      (carayolSimilTowerPairs 𝒦 (𝒩 hM_big) γ₀_leg)) :
    let N := 𝒩 hM_big
    letI : Finite (𝒦 ⧸ N) := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b hM_big
    ∃ deck : (FiniteGrp.of (𝒦 ⧸ N)).toGrp →* CategoryTheory.End C.scheme,
      (∀ (κ : 𝒦) (pt : CarayolSimilModuliPoint F D d ν), C.point pt ≫ (deck ⟦κ⟧).asHom = C.point (pt.act κ⁻¹.1)) ∧
      New.Variety.IsGaloisCovering (C.proj none ≫ L.deepToKugaSato ν hM_big) deck := by
  have hγd_stab := fun (p : _ × I_deep) u hu ↦ multiDeep_stab_pair (s := s) (a := a)
    (N := 𝒩 hM_big) hγ₀d_stab p u hu
  have hγl_stab := fun (p : _ × I_leg) u hu ↦ multiDeep_stab_pair (s := s) (a := a)
    (N := 𝒩 hM_big) hγ₀l_stab p u hu
  have hNd_conj := fun p n hn ↦ multiDeep_conj_mem_deep hM_big hM₀_d hNd_le p n hn
  have hNl_conj := towerPairs_leg_mem hNl_le
  have hpt_eq := carayolMultiDeepClosure_point_eq_iff L hR_alg ν hM_big C hγd_stab hγl_stab hNd_conj hNl_conj
  let N := 𝒩 hM_big
  have _ : Finite (𝒦 ⧸ N) := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b hM_big
  have _ : N.Normal := carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big
  have _ : IsProper C.scheme.hom := (carayolMultiDeepClosure_isProper_and_projective L hR_alg ν hM_big C).1
  have _ : Countable 𝓡 := Subtype.countable
  choose lift_fn hlift_fn using fun κ ↦ multiDeep_lift L hR_alg ν hM_big hM₀_d hNd_le hNl_le C κ
  let deck : (FiniteGrp.of (𝒦 ⧸ N)).toGrp →* CategoryTheory.End C.scheme :=
    QuotientGroup.lift N
      { toFun := fun κ ↦ CategoryTheory.End.of (lift_fn κ)
        map_one' := CategoryTheory.End.ext (C.isSeparatingFamily.hom_ext fun pt ↦ by
          change C.point pt ≫ lift_fn 1 = C.point pt ≫ 𝟙 _
          rw [hlift_fn 1 pt, inv_one, Subgroup.coe_one, CarayolSimilModuliPoint.act_one, Category.comp_id])
        map_mul' := fun κ₁ κ₂ ↦ CategoryTheory.End.ext (C.isSeparatingFamily.hom_ext fun pt ↦ by
          change C.point pt ≫ lift_fn (κ₁ * κ₂) = C.point pt ≫ lift_fn κ₂ ≫ lift_fn κ₁
          rw [hlift_fn (κ₁ * κ₂) pt, ← Category.assoc, hlift_fn κ₂ pt, hlift_fn κ₁ _,
            CarayolSimilModuliPoint.act_mul, _root_.mul_inv_rev, Subgroup.coe_mul]) }
      fun κ hκ ↦ CategoryTheory.End.ext (C.isSeparatingFamily.hom_ext fun pt ↦ by
        change C.point pt ≫ lift_fn κ = C.point pt ≫ 𝟙 _
        rw [hlift_fn κ pt, Category.comp_id]
        exact (hpt_eq (pt.act κ⁻¹.1) pt).2 (deepDatumPt_act_inv_self L hR_alg ν hM_big pt ⟨κ, hκ⟩))
  have hdeck (κ : 𝒦) (pt : CarayolSimilModuliPoint F D d ν) :
      C.point pt ≫ (deck ⟦κ⟧).asHom = C.point (pt.act κ⁻¹.1) := hlift_fn κ pt
  let proj_none : C.scheme ⟶ L.deepFibrePower ν hM_big := C.proj none
  let π_deep : C.scheme ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν := proj_none ≫ L.deepToKugaSato ν hM_big
  have hπ_pt (pt : CarayolSimilModuliPoint F D d ν) : C.point pt ≫ π_deep = L.datumPt hR_alg ν pt := by
    dsimp only [π_deep]; rw [← Category.assoc]
    exact (congrArg (· ≫ L.deepToKugaSato ν hM_big) (C.point_comp_proj pt none)).trans
      (L.deepDatumPt_comp_toKugaSato hR_alg ν hM_big pt)
  have h_surj := carayolMultiDeepClosure_point_surjective hF2 L hR_alg ν hM_big hK_open hα_unit
    hγd_stab (multiDeep_scale_pair hγ₀d_scale) hγl_stab (multiDeep_scale_pair hγ₀l_scale) C
  have hinj_alg : ∀ (k : Type) [Field k] [CharZero k] (f : 𝓡 →+* k), Function.Injective f := fun k _ _ f ↦ by
    let _ : Algebra 𝓡 k := f.toAlgebra
    exact ((Algebra.IsAlgebraic.trans ℤ (𝓞 (cmCompositum F d)) (cmCompositum F d)).tower_bot_of_injective
      Subtype.val_injective).injective_tower_top 𝓡 Int.cast_injective
  refine ⟨deck, hdeck, New.Variety.isGaloisCovering_of_complex_points (R := CommRingCat.of 𝓡) hinj_alg ?_ ?_ ?_⟩
  · refine Quotient.ind fun κ ↦ C.isSeparatingFamily.hom_ext fun pt ↦ ?_
    rw [← Category.assoc, hdeck κ pt]
    change C.point (pt.act κ⁻¹.1) ≫ π_deep = C.point pt ≫ π_deep; rw [hπ_pt, hπ_pt]
    exact L.datumPt_act_mem_KY hR_alg pt κ⁻¹.2
  · exact (L.datumPt_isDenseFamily hR_alg ν).surjective _ _ fun pt ↦ congrArg (·.left) (hπ_pt pt)
  · refine h_surj.forall₂.2 fun x y h ↦ ?_
    change C.point x ≫ π_deep = C.point y ≫ π_deep at h; rw [hπ_pt, hπ_pt] at h
    obtain ⟨γ₀, k, hz, hg, hm⟩ := (L.datumPt_eq_iff hR_alg x y).1 h
    have hact_eq : C.point (x.act k.1) = C.point y := by
      rw [hpt_eq, L.deepDatumPt_eq_iff hR_alg ν hM_big]
      refine ⟨γ₀, 1, hz, ?_, fun i ↦ hm i⟩
      simp only [CarayolSimilModuliPoint.act, OneMemClass.coe_one, mul_one, ← hg, mul_assoc]
    refine ⟨⟦k⁻¹⟧, (hdeck k⁻¹ x).trans (by rw [inv_inv]; exact hact_eq), Quotient.ind fun κ' hκ' ↦ ?_⟩
    dsimp only at hκ'; rw [hdeck κ' x] at hκ'
    have hdeep_eq := (hpt_eq _ _).1 (hκ'.trans hact_eq.symm)
    obtain ⟨γ₁, ⟨n, hn⟩, hz₁, hg₁, -⟩ := (L.deepDatumPt_eq_iff hR_alg ν hM_big _ _).1 hdeep_eq
    dsimp only [CarayolSimilModuliPoint.act] at hz₁ hg₁
    change carayolSimilDiagEmb γ₁ * (x.g * κ'⁻¹.1) * n.1 = x.g * k.1 at hg₁
    have hγ₁_K : x.g⁻¹ * carayolSimilDiagEmb γ₁ * x.g ∈ 𝒦 := by
      have heq : x.g⁻¹ * carayolSimilDiagEmb γ₁ * x.g = (k * n⁻¹ * κ').1 := by
        have h2 : carayolSimilDiagEmb γ₁ * x.g = x.g * k.1 * n.1⁻¹ * κ'.1 := by
          rw [← hg₁, show (κ'⁻¹ : 𝒦).1 = (κ'.1)⁻¹ from rfl]; simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
        rw [mul_assoc, h2]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
      exact heq ▸ (k * n⁻¹ * κ').2
    rw [carayol_free_of_neatLevel hindef 𝒪 hNeat x.g γ₁ x.z hγ₁_K hz₁, map_one, one_mul] at hg₁
    have hkn : κ'⁻¹.1 * n.1 = k.1 := mul_left_cancel (by rw [← mul_assoc]; exact hg₁)
    change (⟦κ'⟧ : 𝒦 ⧸ N) = ⟦k⁻¹⟧; rw [QuotientGroup.eq]
    have hk_eq : κ'⁻¹ * k⁻¹ = k * n⁻¹ * k⁻¹ := Subtype.ext (by
      change (κ'⁻¹ : 𝒦).1 * (k⁻¹ : 𝒦).1 = k.1 * n.1⁻¹ * (k⁻¹ : 𝒦).1; rw [eq_mul_inv_of_mul_eq hkn])
    exact hk_eq ▸ ‹N.Normal›.conj_mem _ (N.inv_mem hn) k

end MultiDeepCover

end Lib.HilbertGalois.Carayol